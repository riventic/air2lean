/-! The translation of `slicelen.zig` (`check.sh` appends this file to each version's fresh
translation, namespace `SliceLen`): slicing with a comptime-known length and runtime safety off
(`docs/illegal-behavior.md` rows 5, 24 and 15). A slicing past the operand's length, with a
wrong sentinel or of a null C pointer is `.illegal` (the patched Sema's `slice_end`,
`slice_sentinel` and `slice_nonnull` checks); a legal one reads item 1. A failing row raises
`illegal-behavior case …`. -/

open Zig SliceLen

namespace SliceLenCases

/-- `read` on a fresh 4-byte block holding `7 9 last 13`: its error, else its value. -/
def runOn (read : Ptr → MemM (BitVec 8)) (last : Nat := 11) : Option (Option Error × BitVec 8) :=
  match ((do
      let p ← alloc .heap 4 8
      for i in [0:4] do store 1 (p.add i) (BitVec.ofNat 8 (if i = 2 then last else 7 + 2 * i))
      read p).run' (mem0 .fresh)).run with
  | some (.error e) => some (some e, 0)
  | some (.ok v) => some (none, v)
  | none => none

def check {α : Type} [BEq α] [Repr α] (name : String) (got want : α) : IO Unit :=
  unless got == want do
    throw (IO.userError s!"illegal-behavior case {name}: got {repr got}, want {repr want}")

def illegal : Option (Option Error × BitVec 8) := some (some .illegal, 0)
def nine : Option (Option Error × BitVec 8) := some (none, 9)

def cases : IO Unit := do
  -- `s[0..2]`: the slice needs two items.
  check "readPrefix of 1" (runOn fun p => readPrefix ⟨p, 1⟩) illegal
  check "readPrefix of 2" (runOn fun p => readPrefix ⟨p, 2⟩) nine
  check "readPrefix of 4" (runOn fun p => readPrefix ⟨p, 4⟩) nine
  -- `a[i..][0..2]` of a `*const [4]u8`: `i + 2 <= 4`.
  check "readArrayPrefix at 3" (runOn fun p => readArrayPrefix p 3) illegal
  check "readArrayPrefix at 0" (runOn fun p => readArrayPrefix p 0) nine
  check "readArrayPrefix at 2" (runOn fun p => readArrayPrefix p 2) (some (none, 13))
  -- `p[0..2 :0]`: item 2 must be the sentinel 0.
  check "readSentinel 11" (runOn fun p => readSentinel p) illegal
  check "readSentinel 0" (runOn (last := 0) fun p => readSentinel p) nine
  -- `c[0..2]` of a C pointer: not null.
  check "readCPrefix null" (runOn fun _ => readCPrefix Ptr.null) illegal
  check "readCPrefix" (runOn fun p => readCPrefix p) nine
  -- No load here. A missing slice check must be observable even when reading null fails.
  check "cPrefixPtr null" (runOn fun _ => do
    let _ ← cPrefixPtr Ptr.null
    pure 9) illegal
  check "cPrefixPtr preserves base" (runOn fun p => do
    let q ← cPrefixPtr p
    pure (if q == p then 9 else 0)) nine

end SliceLenCases

def main : IO Unit := do
  SliceLenCases.cases
  IO.println "illegal-behavior comptime-length slicing passed"
