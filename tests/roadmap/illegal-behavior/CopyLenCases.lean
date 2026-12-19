/-! The translation of `copylen.zig` (`check.sh` appends this file to each version's fresh
translation, namespace `CopyLen`): `@memcpy` with runtime safety off (`docs/illegal-behavior.md`
row 25). Unequal lengths are `.illegal`: of two slices (`Zig.memcpy`'s count), and with one
comptime-known length (the patched Sema's `copy_len` comparison, `if (!ok) unreachable`). Equal
ones copy. With safety on (`copyToArraySafe`) Sema's check panics. A failing row raises
`illegal-behavior case …`. -/

open Zig CopyLen

namespace CopyLenCases

/-- `copy` on a fresh 4-byte block holding `7 9 11 13`: its error, else its bytes 2 and 3. -/
def runOn (copy : Ptr → MemM Unit) : Option (Option Error × List (BitVec 8)) :=
  match ((do
      let p ← alloc .heap 4 8
      for i in [0:4] do store 1 (p.add i) (BitVec.ofNat 8 (7 + 2 * i))
      copy p
      pure [← load (BitVec 8) 1 (p.add 2), ← load (BitVec 8) 1 (p.add 3)]).run' (mem0 .fresh)).run with
  | some (.error e) => some (some e, [])
  | some (.ok bytes) => some (none, bytes)
  | none => none

/-- The error of `copy`, or `none`. -/
def errOn (copy : Ptr → MemM Unit) : Option Error :=
  (runOn copy).bind (·.1)

def check {α : Type} [BEq α] [Repr α] (name : String) (got want : α) : IO Unit :=
  unless got == want do
    throw (IO.userError s!"illegal-behavior case {name}: got {repr got}, want {repr want}")

/-- Bytes 2 and 3 after a copy of bytes 0 and 1 to them. -/
def copied : Option (Option Error × List (BitVec 8)) := some (none, [7, 9])

def cases : IO Unit := do
  -- Bytes 2 and 3 from the first `n` bytes.
  check "copySlices 2 from 1" (errOn fun p => copySlices ⟨p.add 2, 2⟩ ⟨p, 1⟩) (some .illegal)
  check "copySlices 1 from 2" (errOn fun p => copySlices ⟨p.add 2, 1⟩ ⟨p, 2⟩) (some .illegal)
  check "copySlices 2 from 2" (runOn fun p => copySlices ⟨p.add 2, 2⟩ ⟨p, 2⟩) copied
  -- One comptime-known length (2): the other operand's length must be 2.
  check "copyToArray 2 from 1" (errOn fun p => copyToArray (p.add 2) ⟨p, 1⟩) (some .illegal)
  check "copyToArray 2 from 3" (errOn fun p => copyToArray (p.add 2) ⟨p, 3⟩) (some .illegal)
  check "copyToArray 2 from 2" (runOn fun p => copyToArray (p.add 2) ⟨p, 2⟩) copied
  check "copyFromArray 1 from 2" (errOn fun p => copyFromArray ⟨p.add 2, 1⟩ p) (some .illegal)
  check "copyFromArray 2 from 2" (runOn fun p => copyFromArray ⟨p.add 2, 2⟩ p) copied
  -- Both comptime-known (`s[0..2]`): legal for a source of two items or more.
  check "copyPrefix 2 of 2" (runOn fun p => copyPrefix (p.add 2) ⟨p, 2⟩) copied
  check "copyPrefix 2 of 4" (runOn fun p => copyPrefix (p.add 2) ⟨p, 4⟩) copied
  -- A many-item destination has the source's length.
  check "copyToMany 2" (runOn fun p => copyToMany (p.add 2) ⟨p, 2⟩) copied
  -- One comptime-known length with safety on: Sema's `copyLenMismatch` check.
  check "copyToArraySafe 2 from 1" (errOn fun p => copyToArraySafe (p.add 2) ⟨p, 1⟩) (some .panic)
  check "copyToArraySafe 2 from 2" (runOn fun p => copyToArraySafe (p.add 2) ⟨p, 2⟩) copied

end CopyLenCases

def main : IO Unit := do
  CopyLenCases.cases
  IO.println "illegal-behavior copy lengths passed"
