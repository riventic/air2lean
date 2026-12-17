/-! The translation of `copylen.zig` (`check.sh` appends this file to each version's fresh
translation, namespace `CopyLen`): `@memcpy` with runtime safety off (`docs/illegal-behavior.md`
row 25). Unequal lengths of two slices are `.illegal`; equal ones copy. A failing row raises
`illegal-behavior case …`. The shapes where Sema makes both operands array pointers of a
comptime-known length (`copyToArray`, `copyFromArray`) are an open finding
(docs/architecture-audit/2026-12-17-parent-union-memmove-len.md, 3): not checked here. -/

open Zig CopyLen

namespace CopyLenCases

/-- The error of `copy` on a fresh 4-byte block, or `none`. -/
def errOn (copy : Ptr → MemM Unit) : Option Error :=
  match (((do let p ← alloc .heap 4 8; copy p).run (mem0 .fresh)).map Prod.fst).run with
  | some (.error e) => some e
  | _ => none

def check (name : String) (got : Option Error) (want : Option Error) : IO Unit :=
  unless got == want do
    throw (IO.userError s!"illegal-behavior case {name}: got {repr got}, want {repr want}")

def cases : IO Unit := do
  -- Bytes 2 and 3 from the first `n` bytes.
  check "copySlices 2 from 1" (errOn fun p => copySlices ⟨p.add 2, 2⟩ ⟨p, 1⟩) (some .illegal)
  check "copySlices 1 from 2" (errOn fun p => copySlices ⟨p.add 2, 1⟩ ⟨p, 2⟩) (some .illegal)
  check "copySlices 2 from 2" (errOn fun p => copySlices ⟨p.add 2, 2⟩ ⟨p, 2⟩) none
  -- A many-item destination has the source's length.
  check "copyToMany 2" (errOn fun p => copyToMany (p.add 2) ⟨p, 2⟩) none

end CopyLenCases

def main : IO Unit := do
  CopyLenCases.cases
  IO.println "illegal-behavior copy lengths passed"
