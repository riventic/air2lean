
/-! The translations of `fnalign.zig` (`check.sh` appends this file to the fresh translation of each
version and target, namespace `FnAlign`, and gives `main` the target's function alignment): casts to
a pointer to a function with runtime safety off. Every cast gives `.illegal` for an address that
the alignment does not divide and its value for any other; a null operand passes the alignment
check, and the cast's own null rule decides. A failing row raises `illegal-behavior case …`. -/

open Zig FnAlign

namespace FnAlignCases

/-- `none` for a result, the error otherwise. -/
def errOf {α : Type} (x : MemM α) : Option Error :=
  match ((x.run (mem0 .fresh)).map Prod.fst).run with
  | some (.error e) => some e
  | _ => none

def check (name : String) (got : Option Error) (want : Option Error) : IO Unit :=
  unless got == want do
    throw (IO.userError s!"illegal-behavior case {name}: got {repr got}, want {repr want}")

/-- `cast` on a pointer `off` bytes into a fresh 32-byte block of alignment 16. -/
def onPtr (off : Nat) {α : Type} (cast : Ptr → MemM α) : Option Error :=
  errOf (do let p ← alloc .heap 32 16; cast (p.add off))

def cases (align : Nat) : IO Unit := do
  -- (name, the cast on a pointer, the alignment that it asserts, the error of the cast on null).
  let shapes : List (String × (Ptr → MemM Unit) × Nat × Option (Option Error)) := [
    ("ptrToFn", fun p => discard (ptrToFn p), align, none),
    ("optToFn", fun p => discard (optToFn (some p)), align, some (errOf (optToFn none))),
    ("optToOptFn", fun p => discard (optToOptFn (some p)), align, some (errOf (optToOptFn none))),
    ("raiseFn", fun p => discard (raiseFn p), align, none),
    ("ptrToFn1", fun p => discard (ptrToFn1 p), 1, none),
    ("ptrToFn16", fun p => discard (ptrToFn16 p), 16, none)]
  for (name, cast, a, null) in shapes do
    for off in List.range 17 do
      check s!"{name} at {off}" (onPtr off cast) (if off % a == 0 then none else some .illegal)
    if let some got := null then
      check s!"{name} null" got (if name == "optToFn" then some .illegal else none)
  for off in List.range 17 do
    let n := BitVec.ofNat 64 (4096 + off)
    let want := if off % align == 0 then none else some Error.illegal
    check s!"intToFn at {off}" (errOf (intToFn n)) want
    check s!"intToOptFn at {off}" (errOf (intToOptFn n)) want
  check "intToFn zero" (errOf (intToFn 0)) (some .illegal)
  check "intToOptFn zero" (errOf (intToOptFn 0)) none
  -- A function's own address is aligned: the cast back from `*const anyopaque` and the call run.
  let called := (((do callErased (← taken) 41 : MemM (BitVec 32)).run (mem0 .fresh)).map Prod.fst).run
  unless called matches some (.ok 42) do
    throw (IO.userError s!"illegal-behavior case callErased: {(called.map fun r => r.toOption.map BitVec.toNat).getD none}")

end FnAlignCases

def main (args : List String) : IO Unit := do
  let some align := args.head?.bind String.toNat? | throw (IO.userError "usage: the function alignment")
  FnAlignCases.cases align
  IO.println s!"illegal-behavior casts to functions of alignment {align} passed"
