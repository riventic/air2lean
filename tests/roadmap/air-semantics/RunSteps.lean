import Air2Lean.SemRun

/-!
What a step of `simp` costs in a body (`Air2Lean/SemRun.lean`, docs/air-semantics.md §Locals): each instruction once.

`body exit 8` stores a parameter to a register local and has eight blocks with a register local each. `simp` finds the
result in about 200 steps for each block (250 with a branch or a safety check in it, 1400 with a switch), also as a round of a loop, and in
`values` in about 500 for each instruction. `adds` and `throws` are the same for a checked step and a check of the
generated code. Where it visits the rest of a body before it knows the value that the rest
starts with, the steps double with each block, and the limit here stops it. A wrong result has no proof.

`lean --run` prints one `check ok <name>` or `check FAILED <name>` line per check and fails when any check failed.
-/

set_option maxRecDepth 20000

namespace RunSteps

open Air2Lean Air2Lean.Sem Air2Lean.Sem.Cert

-- `u32`, `*u32`, `void`, `noreturn`, `bool`, `error{E}!u32`, `error{E}`.
def types : Array Ty := #[.int false 32, .ptr "one" false 0, .void, .noreturn, .bool, .errorUnion 6 0, .errorSet (some #["E"])]

def layouts : Array Layout := #[{ size := some 4, align := some 4 }, { size := some 8, align := some 8, ptrAlign := some 4 },
  { size := some 0, align := some 1 }, {}, { size := some 1, align := some 1 }, {}, {}]

/-- A block with the local `b + 1`: set to %0, read, and left at `exit`. -/
def block (exit : InstId → List Inst) (b : InstId) : Inst :=
  ⟨b, 2, .block (⟨b + 1, 1, .alloc⟩ :: ⟨b + 2, 2, .store (.inst (b + 1)) (.inst 0)⟩ :: ⟨b + 3, 0, .load (.inst (b + 1))⟩ ::
    exit b).toArray⟩

def br (b : InstId) : List Inst := [⟨b + 4, 3, .br b .void⟩]
/-- Left by a branch on %9. -/
def branch (b : InstId) : List Inst := [⟨b + 5, 3, .condBr (.inst 9) (br b).toArray (br b).toArray⟩]
/-- Left by a switch on %0. -/
def switch (b : InstId) : List Inst :=
  [⟨b + 5, 3, .switchBr (.inst 0) #[{ items := #[.int 0 3], ranges := #[], body := (br b).toArray }] (br b).toArray⟩]

/-- Left by a switch on a constant, whose arms store different values to the block's local. -/
def known (b : InstId) : List Inst :=
  [⟨b + 5, 3, .switchBr (.int 0 3) #[{ items := #[.int 0 3], ranges := #[], body := (⟨b + 6, 2, .store (.inst (b + 1)) (.inst 0)⟩ :: br b).toArray }]
    (⟨b + 7, 2, .store (.inst (b + 1)) (.int 0 5)⟩ :: br b).toArray⟩]

/-- Left if %9 holds, and a panic or an unreachable point if not. -/
def guarded (b : InstId) : List Inst :=
  [⟨b + 5, 3, .condBr (.inst 9) (br b).toArray #[⟨b + 6, 3, .call (.func "debug.FullPanic((function 'defaultPanic')).outOfBounds" true none) #[]⟩, ⟨b + 7, 3, .unreach⟩]⟩]
def reached (b : InstId) : List Inst := [⟨b + 5, 3, .condBr (.inst 9) (br b).toArray #[⟨b + 6, 3, .unreach⟩]⟩]

/-- A local, `n` blocks, and the local's value returned. -/
def body (exit : InstId → List Inst) (n : Nat) : List Inst :=
  ⟨1, 1, .alloc⟩ :: ⟨2, 2, .store (.inst 1) (.inst 0)⟩ :: (List.range n).map (fun k => block exit (100 + 10 * k)) ++
    [⟨3, 0, .load (.inst 1)⟩, ⟨4, 3, .ret (.inst 3)⟩]

def func (exit : InstId → List Inst) (n : Nat) : Func :=
  { dialect := .ofVersion .v0_17_1, name := "f", params := #[0], ret := 0, types, layouts, globals := #[],
    body := (body exit n).toArray }

section
variable (exit : InstId → List Inst) (n : Nat)
theorem func_types : (func exit n).types = types := rfl
theorem func_layouts : (func exit n).layouts = layouts := rfl
theorem func_dialect : (func exit n).dialect = .ofVersion .v0_17_1 := rfl
theorem func_name : (func exit n).name = "f" := rfl

/-- What `f` ends with from a frame, where %0 is the integer `x` and %9 the truth value `c`. -/
def result (call : Oracle) (x : BitVec 32) (c : Bool) (fr : Frame) : Zig.MemM Exit :=
  (execBody { prog := { funcs := #[func exit n] }, func := func exit n, args := [], call } (body exit n)
      (Env.set (Env.set (fun _ => none) 9 4 (.bool c)) 0 0 (.int false 32 x))).run fr >>= fun p => pure p.1
end

def locals (n : Nat) : List InstId := 1 :: (List.range n).map (101 + 10 * ·)

theorem regs {f : Func} {ks : List InstId}
    (h : ks.all (fun k => (flat 9 f.body.toList).map (regFlat f · k 1) == some true) = true) : ∀ k ∈ ks, regAlloc f k 1 = true :=
  fun k hk => regAlloc_flat 9 (eq_of_beq (List.all_eq_true.mp h k hk))

theorem panics : panicOf? "debug.FullPanic((function 'defaultPanic')).outOfBounds" = some .outOfBounds := rfl

attribute [local air_sem] guarded reached panics
attribute [local air_sem] result body block br branch switch known func_types func_layouts func_dialect func_name types layouts
  List.range List.range.loop List.map List.cons_append List.nil_append

/-- `n` checks as the generated code has them, each on the state that the one before leaves. -/
def generated (c : Bool) : Nat → Zig.MM (BitVec 32) (BitVec 32)
  | 0 => get
  | n + 1 => (if c then get else throw .outOfBounds) >>= fun y => set (y ^^^ 1) >>= fun _ => generated c n

def straight : Bool := by
  first
  | have (call : Oracle) (x : BitVec 32) (c : Bool) (fr : Frame) : result br 8 call x c fr = pure (.ret (.int false 32 x)) := by
      have r := regs (f := func br 8) (ks := locals 8) (by decide +kernel)
      simp only [locals, List.range, List.range.loop, List.map, Nat.reduceMul, Nat.reduceAdd, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at r
      simp (maxSteps := 2000) only [air_sem, r]
    exact true
  | exact false

def branches : Bool := by
  first
  | have (call : Oracle) (x : BitVec 32) (c : Bool) (fr : Frame) : result branch 8 call x c fr = pure (.ret (.int false 32 x)) := by
      have r := regs (f := func branch 8) (ks := locals 8) (by decide +kernel)
      simp only [locals, List.range, List.range.loop, List.map, Nat.reduceMul, Nat.reduceAdd, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at r
      simp (maxSteps := 2600) only [air_sem, r]
    exact true
  | exact false

def panic : Bool := by
  first
  | have (call : Oracle) (x : BitVec 32) (c : Bool) (fr : Frame) : result guarded 8 call x c fr =
        if c then pure (.ret (.int false 32 x)) else StateT.lift (throw .outOfBounds) := by
      have r := regs (f := func guarded 8) (ks := locals 8) (by decide +kernel)
      simp only [locals, List.range, List.range.loop, List.map, Nat.reduceMul, Nat.reduceAdd, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at r
      simp (maxSteps := 2400) only [air_sem, r]
      cases c <;> rfl
    exact true
  | exact false

def «unreachable» : Bool := by
  first
  | have (call : Oracle) (x : BitVec 32) (c : Bool) (fr : Frame) : result reached 8 call x c fr =
        if c then pure (.ret (.int false 32 x)) else StateT.lift (throw .illegal) := by
      have r := regs (f := func reached 8) (ks := locals 8) (by decide +kernel)
      simp only [locals, List.range, List.range.loop, List.map, Nat.reduceMul, Nat.reduceAdd, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at r
      simp (maxSteps := 2400) only [air_sem, r]
      cases c <;> rfl
    exact true
  | exact false

def cases : Bool := by
  first
  | have (call : Oracle) (x : BitVec 32) (c : Bool) (fr : Frame) : result switch 8 call x c fr = pure (.ret (.int false 32 x)) := by
      have r := regs (f := func switch 8) (ks := locals 8) (by decide +kernel)
      simp only [locals, List.range, List.range.loop, List.map, Nat.reduceMul, Nat.reduceAdd, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at r
      simp (maxSteps := 13000) only [air_sem, r]
    exact true
  | exact false

def chosen : Bool := by
  first
  | have (call : Oracle) (x : BitVec 32) (c : Bool) (fr : Frame) : result known 8 call x c fr = pure (.ret (.int false 32 x)) := by
      have r := regs (f := func known 8) (ks := locals 8) (by decide +kernel)
      simp only [locals, List.range, List.range.loop, List.map, Nat.reduceMul, Nat.reduceAdd, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at r
      simp (maxSteps := 14000) only [air_sem, r]
    exact true
  | exact false

/-- Ten steps that give a value, each of the one before. -/
def values : Bool := by
  first
  | have (call : Oracle) (x : BitVec 32) (fr : Frame) :
        (execBody { prog := { funcs := #[func br 0] }, func := func br 0, args := [], call }
          [⟨10, 0, .bitcast false (.inst 0)⟩, ⟨11, 0, .bitcast false (.inst 10)⟩, ⟨12, 0, .bitcast false (.inst 11)⟩,
            ⟨13, 0, .bitcast false (.inst 12)⟩, ⟨14, 0, .bitcast false (.inst 13)⟩, ⟨15, 0, .bitcast false (.inst 14)⟩,
            ⟨16, 0, .bitcast false (.inst 15)⟩, ⟨17, 0, .bitcast false (.inst 16)⟩, ⟨18, 0, .bitcast false (.inst 17)⟩,
            ⟨19, 0, .bitcast false (.inst 18)⟩, ⟨20, 3, .ret (.inst 19)⟩]
          (Env.set (fun _ => none) 0 0 (.int false 32 x))).run fr = pure (.ret (.int false 32 x), fr) := by
      simp (maxSteps := 7000) only [air_sem]
    exact true
  | exact false

/-- Ten checked additions, each to the one before: a step over the memory whose value is known in part. -/
def adds : Bool := by
  first
  | have (call : Oracle) (x : BitVec 32) (fr : Frame) (m : Zig.Mem) : ∃ r,
        ((execBody { prog := { funcs := #[func br 0] }, func := func br 0, args := [], call }
          ((List.range 10).map (fun k => ⟨11 + k, 0, .arith .add .checked (.inst (10 + k)) (.int 0 1)⟩) ++ [⟨30, 3, .ret (.inst 20)⟩])
          (Env.set (fun _ => none) 10 0 (.int false 32 x))).run fr).run m = r := by
      simp (maxSteps := 3000) only [air_sem]
      exact ⟨_, rfl⟩
    exact true
  | exact false

def throws : Bool := by
  first
  | have (x : BitVec 32) (c : Bool) (m : Zig.Mem) : ∃ r, ((generated c 10).run x).run m = r := by
      simp (maxSteps := 1200) only [air_sem, generated]
      exact ⟨_, rfl⟩
    exact true
  | exact false

/-- The body as a round of a loop, which has no tick here. -/
def round : Bool := by
  first
  | have (c : Ctx) (h : c.func = func br 8) (t : c.prog.ticked "f" = false) (x : BitVec 32) (fr : Frame) :
        after (lead ((execIteration c (body br 8) (Env.set (fun _ => none) 0 0 (.int false 32 x))).run fr)) (fun e _ => pure e) =
          pure (.ret (.int false 32 x)) := by
      have r := regs (f := func br 8) (ks := locals 8) (by decide +kernel)
      simp only [locals, List.range, List.range.loop, List.map, Nat.reduceMul, Nat.reduceAdd, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at r
      simp (maxSteps := 2000) only [air_sem, r, h, t]
    exact true
  | exact false

def wrong : Bool := by
  first
  | have (call : Oracle) (x : BitVec 32) (c : Bool) (fr : Frame) : result br 8 call x c fr = pure (.ret (.int false 32 (x + 1))) := by
      have r := regs (f := func br 8) (ks := locals 8) (by decide +kernel)
      simp only [locals, List.range, List.range.loop, List.map, Nat.reduceMul, Nat.reduceAdd, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at r
      simp (maxSteps := 3000) only [air_sem, r]
    exact true
  | exact false

/-- `try` on a value that stays unknown: one `match` on it, which `split` then decides. -/
def tries : Bool := by
  first
  | have (call : Oracle) (x : BitVec 32) (e : Except Zig.ErrName (BitVec 32)) (fr : Frame) :
        (execBody { prog := { funcs := #[func br 0] }, func := func br 0, args := [], call }
          [⟨10, 0, .«try» (.inst 8) #[⟨11, 3, .ret (.inst 0)⟩]⟩, ⟨12, 3, .ret (.inst 10)⟩]
          (Env.set (Env.set (fun _ => none) 8 5 (.ofExcept (.int false 32) e)) 0 0 (.int false 32 x))).run fr =
        pure (.ret (.int false 32 (e.toOption.getD x)), fr) := by
      simp only [air_sem]
      split <;> rfl
    exact true
  | exact false

def checks : List (String × Bool) :=
  [("straight", straight), ("branches", branches), ("panic", panic), ("unreachable", «unreachable»), ("cases", cases), ("chosen", chosen), ("values", values), ("adds", adds), ("throws", throws), ("round", round), ("try", tries), ("wrong", !wrong)]

def main : IO UInt32 := do
  for (name, ok) in checks do IO.println s!"check {if ok then "ok" else "FAILED"} {name}"
  let failed := (checks.filter (!·.2)).length
  IO.println s!"checks: {checks.length}, failed: {failed}"
  return if failed == 0 then 0 else 1

end RunSteps

def main : IO UInt32 := RunSteps.main
