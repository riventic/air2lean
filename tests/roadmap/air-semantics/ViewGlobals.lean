import Air2Lean.SemView

/-!
The pure-function view and the global blocks (V01, `SemView.execFunc_view`'s hypothesis
`GlobalsRo`).

`f() = g` loads the `u8` global `g` through its pointer constant. The view runs it from the
memory `m₀` and must end there (`q.2 = m₀`):

* `g` a `const` (`.constGlobal`): the load records nothing, the view ends at `m₀`, and
  `execFunc_view` relates the two runs (`const_global_view`). A store through the pointer is
  illegal behaviour (`check view.global.const.store`): the view never writes the block.
* `g` a `var` (`.global`): the load records a read (`Zig.recordAccessIn`), so the view's memory is
  no longer `m₀` (`check view.global.var.records`, the counterexample that makes the kind
  condition of `GlobalsRo` necessary), and the function is outside the theorem
  (`var_global_outside`).

`lean --run` prints one `check ok <name>` or `check FAILED <name>` line per check and fails when
any check failed.
-/

namespace ViewGlobals

open Air2Lean Air2Lean.Sem

def tU8 : TyId := 0
def tPU8 : TyId := 1
def tNoret : TyId := 2
def tVoid : TyId := 3

def types : Array Ty := #[.int false 8, .ptr "one" true tU8, .noreturn, .void]

def layouts : Array Layout :=
  #[{ size := some 1, align := some 1 }, { size := some 8, align := some 8, ptrAlign := some 1 }, {},
    { size := some 0, align := some 1 }]

/-- The global `g : u8 = 7` (a `const` when `isConst`), in block 0. -/
def g (isConst : Bool) : Global :=
  { name := some "g", ty := tU8, isConst, threadlocal := false, isExtern := false,
    init := some (.int tU8 7), block := some 0 }

def fn (isConst : Bool) (body : Array Inst) : Func :=
  { dialect := .ofVersion .v0_17_1, name := "view.f", params := #[], ret := tU8, types, layouts,
    globals := #[g isConst], body }

/-- `f() = g`. -/
def f (isConst : Bool) : Func :=
  fn isConst #[⟨0, tU8, .load (.ptrConst tPU8 0 0)⟩, ⟨1, tNoret, .ret (.inst 0)⟩]

/-- `g = 9; return 0`. -/
def fStore (isConst : Bool) : Func :=
  fn isConst #[⟨0, tVoid, .store (.ptrConst tPU8 0 0) (.int tU8 9)⟩, ⟨1, tNoret, .ret (.int tU8 0)⟩]

/-- The memory with `g`'s block of kind `kind`. -/
def m₀ (kind : Zig.BlockKind) : Zig.Mem :=
  { blocks := #[{ bytes := #[.int 7], align := 1, kind, live := true, addr := 4096 }] }

def prog : Prog := { funcs := #[] }

def call : Oracle := fun _ _ => StateT.lift Sem.stuck

/-- No slice parameter is viewed. -/
def V : InstId → Option (Array Value) := fun _ => none

/-- The view's run from `m₀ kind`: the value, and the number of recorded accesses of the memory
it ends in (`m₀`'s is 0). -/
def viewRun (f : Func) (kind : Zig.BlockKind) : Option (Except Zig.Error (Value × Nat)) :=
  match ((execFuncV prog call V f []).run (m₀ kind)).run with
  | some (.ok (v, m)) => some (.ok (v, m.footprint.size))
  | some (.error e) => some (.error e)
  | none => none

def u8 (n : Nat) : Value := .int false 8 (BitVec.ofNat 8 n)

structure Check where
  name : String
  ok : Bool

def checks : List Check := [
  -- The `const` global: the value, and no access recorded (the view ends at `m₀`).
  ⟨"view.global.const.keeps", viewRun (f true) .constGlobal == some (.ok (u8 7, 0))⟩,
  -- A store through the pointer to the `const` global is illegal behaviour.
  ⟨"view.global.const.store", viewRun (fStore true) .constGlobal == some (.error .illegal)⟩,
  -- The `var` global: the load records a read, so the view's memory is not `m₀`.
  ⟨"view.global.var.records", viewRun (f false) .global == some (.ok (u8 7, 1))⟩]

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
    (by simp only [roBody, roNested, roInst, V, f, fn]; decide)
    ⟨by simp, fun _ _ _ _ h => by cases h⟩ (by decide +kernel) globalsRo_const

/-- **A function that reads a `var` global is outside it**: its block is writable. -/
theorem var_global_outside : ¬ GlobalsRo (m₀ .global) (f false) := by
  intro h
  obtain ⟨blk, hb, hk, -⟩ := h 0 ⟨0, rfl⟩
  cases hb
  cases hk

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
