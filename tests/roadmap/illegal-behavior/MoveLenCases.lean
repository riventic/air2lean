/-! The translation of `movelen.zig` (`check.sh` appends this file to the fresh translation of
each version from 0.15.2 on, namespace `MoveLen`): `@memmove` with runtime safety off
(`docs/illegal-behavior.md` row 25). Unequal lengths of two slices are `.illegal`
(`Zig.checkCopyLen`); equal ones copy, also overlapping ones. A failing row raises
`illegal-behavior case …`. The shapes where Sema makes both operands array pointers of a
comptime-known length (`moveToArray`, `moveFromArray`) are an open finding
(docs/architecture-audit/2026-12-17-parent-union-memmove-len.md, 3): not checked here. -/

open Zig MoveLen

namespace MoveLenCases

/-- The error of `move` on a fresh 4-byte block, or `none`. -/
def errOn (move : Ptr → MemM Unit) : Option Error :=
  match (((do let p ← alloc .heap 4 8; move p).run (mem0 .fresh)).map Prod.fst).run with
  | some (.error e) => some e
  | _ => none

def check (name : String) (got : Option Error) (want : Option Error) : IO Unit :=
  unless got == want do
    throw (IO.userError s!"illegal-behavior case {name}: got {repr got}, want {repr want}")

def cases : IO Unit := do
  check "moveSlices 2 from 1" (errOn fun p => moveSlices ⟨p.add 2, 2⟩ ⟨p, 1⟩) (some .illegal)
  check "moveSlices 1 from 2" (errOn fun p => moveSlices ⟨p.add 2, 1⟩ ⟨p, 2⟩) (some .illegal)
  check "moveSlices 2 from 2" (errOn fun p => moveSlices ⟨p.add 2, 2⟩ ⟨p, 2⟩) none
  check "moveSlices overlapping" (errOn fun p => moveSlices ⟨p.add 1, 2⟩ ⟨p, 2⟩) none
  check "moveToMany 2" (errOn fun p => moveToMany (p.add 2) ⟨p, 2⟩) none

end MoveLenCases

def main : IO Unit := do
  MoveLenCases.cases
  IO.println "illegal-behavior move lengths passed"
