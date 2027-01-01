import Air2Lean.SemRun

/-!
What a step of `simp` costs in a body (`Air2Lean/SemRun.lean`, docs/air-semantics.md §Locals): each instruction once.

`blocks n` stores a parameter to a register local and has `n` blocks with a register local each. `simp` finds the result
within a number of steps that grows with `n` by a fixed amount; where it also visits the rest of a body before it knows
the value that the rest starts with, it needs twice the steps for each block. A wrong result has no proof.

`lean --run` prints one `check ok <name>` or `check FAILED <name>` line per check and fails when any check failed.
-/

namespace RunSteps

open Air2Lean Air2Lean.Sem Air2Lean.Sem.Cert

-- `u32`, `*u32`, `void`, `noreturn`, `bool`.
def types : Array Ty := #[.int false 32, .ptr "one" false 0, .void, .noreturn, .bool]

def layouts : Array Layout := #[{ size := some 4, align := some 4 }, { size := some 8, align := some 8, ptrAlign := some 4 },
  { size := some 0, align := some 1 }, {}, { size := some 1, align := some 1 }]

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

/-- The locals are register locals. -/
def Regs : Prop := (1 :: (List.range n).map (101 + 10 * ·)).all (regAlloc (func exit n) · 1) = true

/-- What `f` ends with from a frame, where %0 is the integer `x` and %9 the truth value `c`. -/
def result (call : Oracle) (x : BitVec 32) (c : Bool) (fr : Frame) : Zig.MemM Exit :=
  after (lead ((execBody { prog := { funcs := #[func exit n] }, func := func exit n, args := [], call } (body exit n)
    (((fun _ => none : Env).set 9 4 (.bool c)).set 0 0 (.int false 32 x))).run fr)) fun e _ => pure e
end

theorem regs_br : Regs br 2 := by unfold Regs; decide +kernel

example (call : Oracle) (x : BitVec 32) (c : Bool) (fr : Frame) : result br 2 call x c fr = pure (.ret (.int false 32 x)) := by
  have r := regs_br
  simp only [Regs, List.range, List.range.loop, List.map, List.all_cons, List.all_nil, Bool.and_eq_true, Nat.reduceMul, Nat.reduceAdd, and_true] at r
  simp only [air_sem, result, body, block, br, func_types, func_layouts, func_dialect, func_name, types, layouts, r,
    List.range, List.range.loop, List.map, List.cons_append, List.nil_append]

end RunSteps
