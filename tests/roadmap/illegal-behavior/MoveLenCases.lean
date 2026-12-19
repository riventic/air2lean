/-! The translation of `movelen.zig` (`check.sh` appends this file to the fresh translation of
each version from 0.15.2 on, namespace `MoveLen`): `@memmove` with runtime safety off
(`docs/illegal-behavior.md` row 25). Unequal lengths are `.illegal`: of two slices
(`Zig.checkCopyLen`), and with one comptime-known length (the patched Sema's `copy_len`
comparison, `if (!ok) unreachable`). Equal ones copy, also overlapping ones. A failing row raises
`illegal-behavior case …`. -/

open Zig MoveLen

namespace MoveLenCases

/-- `move` on a fresh 4-byte block holding `7 9 11 13`: its error, else its bytes 2 and 3. -/
def runOn (move : Ptr → MemM Unit) : Option (Option Error × List (BitVec 8)) :=
  match ((do
      let p ← alloc .heap 4 8
      for i in [0:4] do store 1 (p.add i) (BitVec.ofNat 8 (7 + 2 * i))
      move p
      pure [← load (BitVec 8) 1 (p.add 2), ← load (BitVec 8) 1 (p.add 3)]).run' (mem0 .fresh)).run with
  | some (.error e) => some (some e, [])
  | some (.ok bytes) => some (none, bytes)
  | none => none

/-- The error of `move`, or `none`. -/
def errOn (move : Ptr → MemM Unit) : Option Error :=
  (runOn move).bind (·.1)

def check {α : Type} [BEq α] [Repr α] (name : String) (got want : α) : IO Unit :=
  unless got == want do
    throw (IO.userError s!"illegal-behavior case {name}: got {repr got}, want {repr want}")

/-- Bytes 2 and 3 after a move of bytes 0 and 1 to them. -/
def moved : Option (Option Error × List (BitVec 8)) := some (none, [7, 9])

def cases : IO Unit := do
  check "moveSlices 2 from 1" (errOn fun p => moveSlices ⟨p.add 2, 2⟩ ⟨p, 1⟩) (some .illegal)
  check "moveSlices 1 from 2" (errOn fun p => moveSlices ⟨p.add 2, 1⟩ ⟨p, 2⟩) (some .illegal)
  check "moveSlices 2 from 2" (runOn fun p => moveSlices ⟨p.add 2, 2⟩ ⟨p, 2⟩) moved
  -- Bytes 2 and 3 from bytes 1 and 2: the ranges overlap.
  check "moveSlices overlapping" (runOn fun p => moveSlices ⟨p.add 2, 2⟩ ⟨p.add 1, 2⟩)
    (some (none, [9, 11]))
  -- One comptime-known length (2): the other operand's length must be 2.
  check "moveToArray 2 from 1" (errOn fun p => moveToArray (p.add 2) ⟨p, 1⟩) (some .illegal)
  check "moveToArray 2 from 3" (errOn fun p => moveToArray (p.add 2) ⟨p, 3⟩) (some .illegal)
  check "moveToArray 2 from 2" (runOn fun p => moveToArray (p.add 2) ⟨p, 2⟩) moved
  check "moveFromArray 1 from 2" (errOn fun p => moveFromArray ⟨p.add 2, 1⟩ p) (some .illegal)
  check "moveFromArray 2 from 2" (runOn fun p => moveFromArray ⟨p.add 2, 2⟩ p) moved
  check "moveToMany 2" (runOn fun p => moveToMany (p.add 2) ⟨p, 2⟩) moved

end MoveLenCases

def main : IO Unit := do
  MoveLenCases.cases
  IO.println "illegal-behavior move lengths passed"
