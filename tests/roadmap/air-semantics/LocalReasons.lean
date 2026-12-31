import Air2Lean.Certificate

/-!
Which register locals a certificate has a rule for (`Certificate.localsReason`, docs/air-semantics.md §Locals): the
instructions that set one before it is read (`Certificate.setBy`), an output of an assembly block among them, and the
stores of `undefined`.

`lean --run` prints one `check ok <name>` or `check FAILED <name>` line per check and fails when any check failed.
-/

namespace LocalReasons

open Air2Lean

-- `u32`, `*u32`, `void`, `noreturn`, `P { a: u32, b: u32 }`, `*P`.
def types : Array Ty := #[.int false 32, .ptr "one" false 0, .void, .noreturn,
  .struct "P" "auto" #[("a", 0), ("b", 0)], .ptr "one" false 4]

def layouts : Array Layout :=
  let ptr : Layout := { size := some 8, align := some 8, ptrAlign := some 4 }
  #[{ size := some 4, align := some 4 }, ptr, { size := some 0, align := some 1 }, {},
    { size := some 8, align := some 4, offsets := #[0, 4] }, ptr]

def store (id p : InstId) (v : Val) : Inst := ⟨id, 2, .store (.inst p) v⟩
def undef (id p : InstId) (t : TyId := 0) : Inst := store id p (.undef t)
def load (id p : InstId) : Inst := ⟨id, 0, .load (.inst p)⟩

/-- A block with the outputs `outs`, each a constraint and its place, and the inputs `ins`. -/
def asm (id : InstId) (outs : List (String × InstId)) (ins : List Val := []) : Inst :=
  ⟨id, 2, .asm "" true #[] (outs.map fun (c, p) => AsmOperand.mk c "x" (some (.inst p))).toArray
    (ins.map fun v => AsmOperand.mk "r" "y" (some v)).toArray⟩

/-- The reason for `f(%0: u32)` with the local 1 of the type `u32`, or of `P` with its fields at 2 and 3 (`pair`). -/
def reason (pair : Bool) (body : List Inst) : Option String :=
  let locals : List Inst := if pair then [⟨1, 5, .alloc⟩, ⟨2, 1, .fieldPtr (.inst 1) 0⟩, ⟨3, 1, .fieldPtr (.inst 1) 1⟩]
    else [⟨1, 1, .alloc⟩]
  let f : Func := { dialect := .ofVersion .v0_17_1, name := "f", params := #[0], ret := 0, types, layouts, globals := #[],
                    body := #[⟨0, 0, .arg 0⟩] ++ locals.toArray ++ body.toArray ++ #[⟨99, 3, .ret (.inst 0)⟩] }
  let shape : CertShape := { localsName := "L", exitName := "E", fields := #[], escaping := #[], byteLocals := #[],
                             brT := #[], repT := #[], blockTys := #[], loops := #[], dispatches := #[] }
  match Certificate.localsReason f shape false with
  | .ok () => none
  | .error e => some e

def early : Option String := some "inst 1: a register local read before it is set"
def unset : Option String := some "inst 1: a register local that nothing sets"
def late (id : Nat) : Option String := some s!"inst {id}: `undefined` stored to a register local that is set"

def checks : List (String × Option String × Option String) := [
  ("store", reason false [store 10 1 (.inst 0), load 11 1], none),
  ("asm", reason false [asm 10 [("=r", 1)], load 11 1], none),
  -- `var x: u32 = undefined;` before the block.
  ("undef.asm", reason false [undef 10 1, asm 11 [("=r", 1)], load 12 1], none),
  ("undef.store", reason false [undef 10 1, store 11 1 (.inst 0), load 12 1], none),
  ("undef.read", reason false [undef 10 1, load 11 1], early),
  ("undef.only", reason false [undef 10 1], unset),
  -- A block that reads the local first: its value, or its address.
  ("asm.readwrite", reason false [asm 10 [("+r", 1)]], early),
  ("asm.readwrite.undef", reason false [undef 10 1, asm 11 [("+r", 1)]], early),
  ("asm.readwrite.set", reason false [store 10 1 (.inst 0), asm 11 [("+r", 1)], load 12 1], none),
  -- The generated field keeps its value where the cell has none.
  ("undef.after", reason false [asm 10 [("=r", 1)], undef 11 1, load 12 1], late 11),
  ("undef.after.nested", reason false [store 10 1 (.inst 0),
    ⟨11, 2, .block #[undef 12 1, ⟨13, 3, .br 11 .void⟩]⟩, load 14 1], late 12),
  -- By its fields.
  ("fields.asm", reason true [asm 10 [("=r", 2), ("=r", 3)], load 11 3], none),
  ("fields.mixed", reason true [undef 10 1 4, asm 11 [("=r", 2)], store 12 3 (.inst 0), load 13 2], none),
  ("fields.one", reason true [asm 10 [("=r", 2)], load 11 2], early),
  ("fields.undef.one", reason true [store 10 2 (.inst 0), undef 11 2, store 12 3 (.inst 0), load 13 2], early),
  ("fields.undef.whole", reason true [store 10 2 (.inst 0), undef 11 1 4, store 12 3 (.inst 0), load 13 2], early),
  ("fields.undef.after", reason true [asm 10 [("=r", 2), ("=r", 3)], undef 11 3, load 12 2], late 11)]

def main : IO UInt32 := do
  let mut failed := 0
  for (name, got, want) in checks do
    if got == want then IO.println s!"check ok {name}"
    else
      failed := failed + 1
      IO.println s!"check FAILED {name}"
      IO.println s!"  {got}"
  IO.println s!"checks: {checks.length}, failed: {failed}"
  return if failed == 0 then 0 else 1

end LocalReasons

def main : IO UInt32 := LocalReasons.main
