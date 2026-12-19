/-! The translation of `tupleparent.zig` (`check.sh` appends this file to the fresh translation,
namespace `TupleParent`): `@fieldParentPtr` to a tuple (`docs/illegal-behavior.md` row 40). A
tuple has no defined layout, so its parent pointer is checked like an `auto` struct's
(`Zig.checkParent`): around a lone field it is `.illegal`, and it is a value inside a block that
holds the tuple. A failing row raises `illegal-behavior case …`. -/

open Zig TupleParent

namespace TupleCases

/-- `none` for a result, the error otherwise. -/
def errOf {α : Type} (x : MemM α) : Option Error :=
  match ((x.run (mem0 .fresh)).map Prod.fst).run with
  | some (.error e) => some e
  | _ => none

def check (name : String) (got : Option Error) (want : Option Error) : IO Unit :=
  unless got == want do
    throw (IO.userError s!"illegal-behavior case {name}: got {repr got}, want {repr want}")

/-- `tupleParent` of the field pointer `off` bytes into a fresh `size`-byte block of alignment 8. -/
def onBlock (size off : Nat) : Option Error :=
  errOf (do let p ← alloc .heap size 8; discard (tupleParent (p.add off)))

/-- `struct { u32, u64 }` is 16 bytes of alignment 8 and field `"1"` is at offset 8. -/
def cases : IO Unit := do
  check "tupleParent lone field" (onBlock 8 0) (some .illegal)
  check "tupleParent in a parent" (onBlock 32 8) none

end TupleCases

def main : IO Unit := do
  TupleCases.cases
  IO.println "illegal-behavior tuple parent pointers passed"
