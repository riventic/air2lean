import Air2Lean.SemView

/-!
The pure-function view and the global blocks (V01, `SemView.execFunc_view`'s hypothesis
`GlobalsRo`).

`f() = g` loads the `u8` global `g` through its pointer constant. The view runs it from the
memory `m₀` and must end there (`q.2 = m₀`):

* `g` a `const` (`.constGlobal`): the load records nothing (`check view.global.const.keeps`
  counts the footprint), and `execFunc_view` relates the two runs and ends at `m₀`
  (`const_global_view`). A store through the pointer is illegal behaviour
  (`check view.global.const.store`; its control `check view.global.var.store`, the same store to
  a `var` block, succeeds): the view never writes the block.
* `g` a `var` (`.global`): the load records a read (`Zig.recordAccessIn`), so the view's memory is
  no longer `m₀` (`check view.global.var.records`, the counterexample that makes the kind
  condition of `GlobalsRo` necessary), and the function is outside the theorem
  (`var_global_outside`).
* `fPtr() = p.*` with `p` a `const` that points into a block that is no global of `fPtr` (a `var`
  of another function): the load through the loaded pointer records a read
  (`check view.global.ptr.records`, the counterexample that makes the pointer-byte condition of
  `GlobalsRo` necessary), and the function is outside the theorem (`ptr_out_outside`).

`second(a, b) = first(b)` passes a slice parameter on (`Sem.ViewCall`). A slot that names `a`
instead does not fit the call (`check view.call.slot.other`; its control
`check view.call.slot.own`): the callee's answer would be known for `a` only, and the view under
such answers has no behaviour (`check view.call.slot.view`) where the function returns `b[0]`
(`check view.call.slot.run`).

`lean --run` prints one `check ok <name>` or `check FAILED <name>` line per check and fails when
any check failed.
-/

namespace ViewGlobals

open Air2Lean Air2Lean.Sem

def tU8 : TyId := 0
def tPU8 : TyId := 1
def tNoret : TyId := 2
def tVoid : TyId := 3
def tPPU8 : TyId := 4

def types : Array Ty :=
  #[.int false 8, .ptr "one" true tU8, .noreturn, .void, .ptr "one" true tPU8]

def layouts : Array Layout :=
  #[{ size := some 1, align := some 1 }, { size := some 8, align := some 8, ptrAlign := some 1 }, {},
    { size := some 0, align := some 1 }, { size := some 8, align := some 8, ptrAlign := some 8 }]

/-- The global `g : u8 = 7` (a `const` when `isConst`), in block 0. -/
def g (isConst : Bool) : Global :=
  { name := some "g", ty := tU8, isConst, threadlocal := false, isExtern := false,
    init := some (.int tU8 7), block := some 0 }

def fn (gs : Array Global) (body : Array Inst) : Func :=
  { dialect := .ofVersion .v0_17_1, name := "view.f", params := #[], ret := tU8, types, layouts,
    globals := gs, body }

/-- `f() = g`. -/
def f (isConst : Bool) : Func :=
  fn #[g isConst] #[⟨0, tU8, .load (.ptrConst tPU8 0 0)⟩, ⟨1, tNoret, .ret (.inst 0)⟩]

/-- `g = 9; return 0`. -/
def fStore (isConst : Bool) : Func :=
  fn #[g isConst] #[⟨0, tVoid, .store (.ptrConst tPU8 0 0) (.int tU8 9)⟩, ⟨1, tNoret, .ret (.int tU8 0)⟩]

/-- The memory with `g`'s block of kind `kind`. -/
def m₀ (kind : Zig.BlockKind) : Zig.Mem :=
  { blocks := #[{ bytes := #[.int 7], align := 1, kind, live := true, addr := 4096 }] }

/-- The `const` global `p : *const u8`, in block 0. -/
def p : Global :=
  { name := some "p", ty := tPU8, isConst := true, threadlocal := false, isExtern := false,
    init := none, block := some 0 }

/-- `fPtr() = p.*`. -/
def fPtr : Func :=
  fn #[p] #[⟨0, tPU8, .load (.ptrConst tPPU8 0 0)⟩, ⟨1, tU8, .load (.inst 0)⟩, ⟨2, tNoret, .ret (.inst 1)⟩]

/-- `p` points to byte 0 of block 1, a `var` block of no global of `fPtr`. -/
def q : Zig.Ptr := ⟨some 1, 0⟩

def mPtr : Zig.Mem :=
  { blocks := #[{ bytes := Array.ofFn fun i : Fin 8 => .ptrFrag q i, align := 8, kind := .constGlobal,
                  live := true, addr := 4096 },
                { bytes := #[.int 7], align := 1, kind := .global, live := true, addr := 8192 }] }

def prog : Prog := { funcs := #[] }

def call : Oracle := fun _ _ => StateT.lift Sem.stuck

/-- No slice parameter is viewed. -/
def V : InstId → Option (Array Value) := fun _ => none

/-- The view's run of `f` from `m`: the value, and the number of recorded accesses of the memory
it ends in (`m`'s is 0). -/
def viewRun (f : Func) (m : Zig.Mem) : Option (Except Zig.Error (Value × Nat)) :=
  match ((execFuncV prog call V f []).run m).run with
  | some (.ok (v, m)) => some (.ok (v, m.footprint.size))
  | some (.error e) => some (.error e)
  | none => none

def u8 (n : Nat) : Value := .int false 8 (BitVec.ofNat 8 n)

/-- `second(a, b) = first(b)`, both `[]const u8`. -/
def second : Func :=
  { fn #[] #[⟨0, 5, .arg 0⟩, ⟨1, 5, .arg 1⟩, ⟨2, tU8, .call (.func "first" false) #[.inst 1]⟩,
      ⟨3, tNoret, .ret (.inst 2)⟩] with
    params := #[5, 5], types := types.push (.ptr "slice" true tU8),
    layouts := layouts.push { size := some 16, align := some 8, ptrAlign := some 1 } }

/-- One item each, `a[0] = 7` and `b[0] = 9`. -/
def a : Zig.Slice := ⟨⟨some 0, 0⟩, 1⟩
def b : Zig.Slice := ⟨⟨some 1, 0⟩, 1⟩
def mCall : Zig.Mem :=
  { blocks := #[{ bytes := #[.int 7], align := 1, kind := .constGlobal, live := true, addr := 4096 },
                { bytes := #[.int 9], align := 1, kind := .constGlobal, live := true, addr := 8192 }] }

/-- `first(s) = s[0]`, and its answers for the slice `a` only. -/
def first : Oracle
  | "first", [.slice s] => .int false 8 <$> Zig.load (BitVec 8) 1 s.ptr
  | _, _ => StateT.lift Sem.stuck
def firstOfA : Oracle
  | "first", [.slice s] => if s.ptr.block = a.ptr.block then pure (u8 7) else StateT.lift Sem.stuck
  | _, _ => StateT.lift Sem.stuck

def V₂ : InstId → Option (Array Value)
  | 0 => some #[u8 7]
  | 1 => some #[u8 9]
  | _ => none

def fitsSlot (caller : Nat) : Bool :=
  roInst second V₂ (fun _ => tU8) [⟨"first", [(0, caller)]⟩] ⟨2, tU8, .call (.func "first" false) #[.inst 1]⟩

def value (x : Zig.MemM Value) : Option (Except Zig.Error Value) := (x.run' mCall).run

structure Check where
  name : String
  ok : Bool

def checks : List Check := [
  -- The `const` global: the value, and no access recorded (`const_global_view` proves that the
  -- view ends at `m₀`).
  ⟨"view.global.const.keeps", viewRun (f true) (m₀ .constGlobal) == some (.ok (u8 7, 0))⟩,
  -- A store through the pointer to the `const` global is illegal behaviour.
  ⟨"view.global.const.store", viewRun (fStore true) (m₀ .constGlobal) == some (.error .illegal)⟩,
  -- Its control: the same store to the `var` global succeeds and records the write, so the
  -- block's kind is what makes the store illegal.
  ⟨"view.global.var.store", viewRun (fStore false) (m₀ .global) == some (.ok (u8 0, 1))⟩,
  -- The `var` global: the load records a read, so the view's memory is not `m₀`.
  ⟨"view.global.var.records", viewRun (f false) (m₀ .global) == some (.ok (u8 7, 1))⟩,
  -- A pointer in a `const` global's bytes to a `var` block: its load records a read.
  ⟨"view.global.ptr.records", viewRun fPtr mPtr == some (.ok (u8 7, 1))⟩,
  -- A slot fits only the caller's parameter that the call passes.
  ⟨"view.call.slot.own", fitsSlot 1⟩,
  ⟨"view.call.slot.other", !fitsSlot 0⟩,
  -- With the answers for the other parameter, the view disagrees with the function.
  ⟨"view.call.slot.run", value (execFunc prog first second [.slice a, .slice b]) == some (.ok (u8 9))⟩,
  ⟨"view.call.slot.view", value (execFuncV prog firstOfA V₂ second [.slice a, .slice b]) == none⟩]

/-- `g`'s block holds `const` bytes without pointers. -/
theorem globalsRo_const : GlobalsRo (m₀ .constGlobal) (f true) := by
  rintro b ⟨k, hk⟩
  match k, hk with
  | 0, hk =>
    cases hk
    exact ⟨_, rfl, rfl, fun q i h => by simp [m₀] at h⟩

/-- **A function that reads a global constant is inside the view theorem.** -/
theorem const_global_view :
    RelR (fun (p q : Value × Zig.Mem) => p.1 = q.1 ∧ UpToReads (m₀ .constGlobal) p.2 ∧
        q.2 = m₀ .constGlobal)
      ((execFunc prog call (f true) []).run (m₀ .constGlobal))
      ((execFuncV prog call V (f true) []).run (m₀ .constGlobal)) :=
  execFunc_view prog _ (f true) [] call V (fun _ => 0)
    (by simp only [roBody, Walk.everyBody, Walk.everyInst, roInst, V, f, fn]; decide)
    ⟨by simp, fun _ _ _ _ h => by cases h⟩ (by decide +kernel) globalsRo_const

/-- **A function that reads a `var` global is outside it**: its block is writable. -/
theorem var_global_outside : ¬ GlobalsRo (m₀ .global) (f false) := by
  intro h
  obtain ⟨blk, hb, hk, -⟩ := h 0 ⟨0, rfl⟩
  cases hb
  cases hk

/-- **A function that reads through a pointer out of its globals' blocks is outside it.** -/
theorem ptr_out_outside : ¬ GlobalsRo mPtr fPtr := by
  intro h
  obtain ⟨blk, hb, -, hbs⟩ := h 0 ⟨0, rfl⟩
  cases hb
  obtain ⟨k, hk⟩ := hbs q 0 (by simp [Array.mem_iff_getElem]; exact ⟨0, by decide, rfl⟩) 1 rfl
  match k, hk with
  | 0, hk => cases hk

end ViewGlobals

def main : IO Unit := do
  let mut failed := 0
  for check in ViewGlobals.checks do
    if check.ok then IO.println s!"check ok {check.name}"
    else
      failed := failed + 1
      IO.println s!"check FAILED {check.name}"
  IO.println s!"checks: {ViewGlobals.checks.length}, failed: {failed}"
  if failed != 0 then throw (IO.userError s!"{failed} view-globals checks failed")
