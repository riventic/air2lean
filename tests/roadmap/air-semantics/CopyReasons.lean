import Air2Lean.Certificate

/-!
Which read-only copies (`Sem.copyAlloc`) a certificate has a rule for (`Certificate.localsReason`,
docs/air-semantics.md §Locals): every one that the generated code keeps in `Locals`, but in a loop that stores to a copy
from before it. And which locals beside a loop a completeness proof has a state for (`Certificate.completeLoopReason`).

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

def alloc : Inst := ⟨1, 2, .alloc⟩
/-- What fills the copy `%1` of the parameter, and its cast `%3`. -/
def fill : List Inst := [⟨2, 8, .store (.inst 1) (.inst 0)⟩, ⟨3, 3, .bitcast false (.inst 1)⟩]

/-- `check` of `f(%0: []u8)` with the body `body`. `escaping`: the locals that the generated code has as stack blocks; `caps`:
what its loops capture. -/
def reasonOf (body : List Inst) (escaping : Array InstId := #[]) (caps : Array (InstId × String) := #[])
    (check := Certificate.localsReason) : Option String :=
  let f : Func := { dialect := .ofVersion .v0_17_1, name := "f", params := #[1], ret := 1, types, layouts, globals := #[],
                    body := (⟨0, 1, .arg 0⟩ :: body).toArray ++ #[⟨99, 9, .ret (.inst 0)⟩] }
  let shape : CertShape := { localsName := "L", exitName := "E", fields := #[], escaping, byteLocals := #[],
                             brT := #[], repT := #[], blockTys := #[], dispatches := #[],
                             loops := (Certificate.allInsts f.body).filterMap fun i => if Certificate.isLoop i.op then some (i.id, caps) else none }
  match check f shape with
  | .ok () => none
  | .error e => some e

/-- The same with the copy before `body`. -/
def reason (body : List Inst) (escaping : Array InstId := #[]) : Option String := reasonOf (alloc :: fill ++ body) escaping

/-- `p.ptr`, by an address of the type `t`. -/
def items (t : TyId := 5) : List Inst := [⟨4, t, .sliceFieldPtr false (.inst 3)⟩, ⟨5, 4, .load (.inst 4)⟩]
def length : List Inst := [⟨6, 7, .sliceFieldPtr true (.inst 3)⟩, ⟨7, 6, .load (.inst 6)⟩]
def looped (body : List Inst := []) : List Inst := [⟨8, 9, .loop (body ++ [(⟨9, 9, .«repeat» 8⟩ : Inst)]).toArray⟩]

/-- A second loop. -/
def again : Inst := ⟨20, 9, .loop #[⟨21, 9, .«repeat» 20⟩]⟩

/-- The reason in a function with a completeness proof. -/
def complete (body : List Inst) (escaping : Array InstId := #[]) : Option String :=
  reasonOf body escaping (check := Certificate.completeLoopReason)
def noState (id : Nat) : Option String := some s!"inst {id}: a loop with a read-only copy, a stack block of its body, or a stack block and another loop, in a function with a completeness proof"

def placed : Option String := some "inst 1: a local that the translator and the semantics place differently"

def checks : List (String × Option String × Option String) := [
  ("copy.whole", reason [⟨4, 1, .load (.inst 3)⟩], none),
  ("copy.items", reason items, none),
  ("copy.parts", reason (items ++ length), none),
  ("copy.loop.before", reason (items ++ looped), none),
  ("copy.loop.read", reason (looped items), none),
  ("copy.loop.inside", reasonOf (looped (alloc :: fill ++ items)) (caps := #[(0, "p0")]), none),
  -- The next round of the semantics starts without the value.
  ("copy.loop.sets", reasonOf (alloc :: looped (fill ++ items)) (caps := #[(0, "p0")]),
    some "inst 1: a read-only copy that a loop sets and that is allocated before it"),
  ("complete.copy", complete (alloc :: fill ++ looped items), noState 8),
  ("complete.copy.before", complete (alloc :: fill ++ items ++ looped), none),
  ("complete.block.in", complete (looped [alloc]) #[1], noState 8),
  ("complete.block.before", complete (alloc :: looped) #[1], none),
  ("complete.block.twice", complete (alloc :: looped ++ [again]) #[1], noState 8),
  ("complete.twice", complete (looped ++ [again]), none),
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
