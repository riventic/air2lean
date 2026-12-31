import Air2Lean.Certificate

/-!
Which read-only copies (`Sem.copyAlloc`) a certificate has a rule for (`Certificate.localsReason`,
docs/air-semantics.md §Locals): every one that the generated code keeps in `Locals`, in a function without a loop.

`lean --run` prints one `check ok <name>` or `check FAILED <name>` line per check and fails when any check failed.
-/

namespace CopyReasons

open Air2Lean

-- `u8`, `[]u8`, `*[]u8`, `*const []u8`, `[*]u8`, `*const [*]u8`, `usize`, `*const usize`, `void`, `noreturn`, `*[*]u8`.
def types : Array Ty := #[.int false 8, .ptr "slice" false 0, .ptr "one" false 1, .ptr "one" true 1, .ptr "many" false 0,
  .ptr "one" true 4, .int false 64, .ptr "one" true 6, .void, .noreturn, .ptr "one" false 4]

def layouts : Array Layout :=
  let ptr (a : Nat) : Layout := { size := some 8, align := some 8, ptrAlign := some a }
  #[{ size := some 1, align := some 1 }, { ptr 1 with size := some 16 }, ptr 8, ptr 8, ptr 1, ptr 8,
    { size := some 8, align := some 8 }, ptr 8, { size := some 0, align := some 1 }, {}, ptr 8]

/-- The reason for `f(%0: []u8)` with the copy `%1` of its parameter, its cast `%3` and then `body`. `escaping`: the
locals that the generated code has as stack blocks. -/
def reason (body : List Inst) (escaping : Array InstId := #[]) : Option String :=
  let copy : Array Inst := #[⟨0, 1, .arg 0⟩, ⟨1, 2, .alloc⟩, ⟨2, 8, .store (.inst 1) (.inst 0)⟩, ⟨3, 3, .bitcast false (.inst 1)⟩]
  let f : Func := { dialect := .ofVersion .v0_17_1, name := "f", params := #[1], ret := 1, types, layouts, globals := #[],
                    body := copy ++ body.toArray ++ #[⟨99, 9, .ret (.inst 0)⟩] }
  let shape : CertShape := { localsName := "L", exitName := "E", fields := #[], escaping, byteLocals := #[],
                             brT := #[], repT := #[], blockTys := #[], loops := #[], dispatches := #[] }
  match Certificate.localsReason f shape false with
  | .ok () => none
  | .error e => some e

/-- `p.ptr`, by an address of the type `t`. -/
def items (t : TyId := 5) : List Inst := [⟨4, t, .sliceFieldPtr false (.inst 3)⟩, ⟨5, 4, .load (.inst 4)⟩]
def length : List Inst := [⟨6, 7, .sliceFieldPtr true (.inst 3)⟩, ⟨7, 6, .load (.inst 6)⟩]
def looped : List Inst := [⟨8, 9, .loop #[⟨9, 9, .«repeat» 8⟩]⟩]

def placed : Option String := some "inst 1: a local that the translator and the semantics place differently"

def checks : List (String × Option String × Option String) := [
  ("copy.whole", reason [⟨4, 1, .load (.inst 3)⟩], none),
  ("copy.items", reason items, none),
  ("copy.parts", reason (items ++ length), none),
  ("copy.loop", reason (items ++ looped), some
    "inst 1: a read-only copy, a value in the semantics and a local of the translator, in a function with a loop"),
  -- One side has a stack block: the generated code for a copy, the semantics for a local whose part is written.
  ("copy.escaping", reason items (escaping := #[1]), placed),
  ("block.items.stored", reason (items 10 ++ [⟨10, 8, .store (.inst 4) (.inst 5)⟩]), placed)]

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

end CopyReasons

def main : IO UInt32 := CopyReasons.main
