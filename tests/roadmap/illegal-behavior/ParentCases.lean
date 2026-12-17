/-! The translation of `parents.zig` (`check.sh` appends this file to each version's fresh
translation, namespace `Parents`): `@fieldParentPtr` to every kind of parent
(`docs/illegal-behavior.md` row 40). A parent with no defined layout (an `auto` struct, an `auto`
union, bare or tagged, a tuple) around a lone field is `.illegal`, and its value inside a block
that holds the parent; an `extern` parent and a packed union are defined arithmetic, a value. A
failing row raises `illegal-behavior case …`. -/

open Zig Parents

namespace ParentCases

/-- `none` for a result, the error otherwise. -/
def errOf {α : Type} (x : MemM α) : Option Error :=
  match ((x.run (mem0 .fresh)).map Prod.fst).run with
  | some (.error e) => some e
  | _ => none

def check (name : String) (got : Option Error) (want : Option Error) : IO Unit :=
  unless got == want do
    throw (IO.userError s!"illegal-behavior case {name}: got {repr got}, want {repr want}")

/-- `parent` of the field pointer `off` bytes into a fresh `size`-byte block of alignment 8. -/
def onBlock (size off : Nat) (parent : Ptr → MemM Ptr) : Option Error :=
  errOf (do let p ← alloc .heap size 8; discard (parent (p.add off)))

def cases : IO Unit := do
  -- No defined layout. Each parent is 16 bytes of alignment 8 (the bare union with its safety
  -- tag), and the field is at offset 0 or 8: a 32-byte block at offset 8 holds the parent; a
  -- lone 8-byte field does not.
  let unchecked : List (String × (Ptr → MemM Ptr)) := [("structParent", structParent),
    ("bareParent", bareParent), ("taggedParent", taggedParent), ("tupleParent", tupleParent)]
  for (name, parent) in unchecked do
    check s!"{name} lone field" (onBlock 8 0 parent) (some .illegal)
    check s!"{name} in a parent" (onBlock 32 8 parent) none
  -- Defined layouts: no check. The `extern` struct's field is at offset 8, so the parent pointer
  -- is in the 12-byte block, which cannot hold the 16-byte parent; a union member is the union.
  check "externStructParent short block" (onBlock 12 8 externStructParent) none
  check "externUnionParent lone field" (onBlock 8 0 externUnionParent) none
  check "packedUnionParent lone field" (onBlock 8 0 packedUnionParent) none

end ParentCases

def main : IO Unit := do
  ParentCases.cases
  IO.println "illegal-behavior parent pointers passed"
