import Signed.Gen

/-! X01: the model of `signed.zig` (signed item offsets of C pointers) on the cases of
`signed_native.zig`, in its format, and on the cases that leave the array, which are `.illegal`
(native code has no check, so there is no native row). check.sh evaluates this file on the
translation of each export: it names no version and no `usize` width. A row stands on one line
(check.sh drops the lines about 16-byte items, which name the width, for the one export without
them). -/

open Zig Signed

namespace Signed.Eval

abbrev Out := String

/-- The outcome of `x` from the translation's initial memory. -/
def out (x : MemM (BitVec 32)) : Out :=
  match (x.run' (mem0 .fresh)).run with
  | some (.ok v) => toString v.toNat
  | some (.error .illegal) => "illegal"
  | some (.error e) => s!"error {repr e}"
  | none => "none"

/-- The cases of a root: `k` in `[0, 3, 7]`, every place from 0 to `last`. -/
def row {w : Nat} (f : BitVec w → BitVec w → MemM (BitVec 32)) (last : Nat) : Out :=
  " ".intercalate <| [0, 3, 7].flatMap fun k => (List.range (last + 1)).map fun (place : Nat) =>
    out (f (.ofNat w k) (.ofInt w ((place : Int) - k)))

def row1 {w : Nat} (f : BitVec w → MemM (BitVec 32)) : Out :=
  " ".intercalate <| [1, 2, 3, 4, 5, 6].map fun k => out (f (.ofNat w k))

/-- Leaving the array on either side: one item, and an offset whose product with the item size
wraps to an item of the array (`2 ^ (w - 2)` items of 4 bytes are 0 modulo `2 ^ w`). `last`: the
last place that `f` allows. -/
def leaves {w : Nat} (f : BitVec w → BitVec w → MemM (BitVec 32)) (last : Nat) : Bool :=
  let ill (k : Nat) (d : Int) := out (f (.ofNat w k) (.ofInt w d)) == "illegal"
  ill 0 (-1) && ill 3 (-4) && ill 7 (last - 7 + 1) && ill 3 (last - 3 + 1) &&
    ill 3 (2 ^ (w - 2)) && ill 3 (-2 ^ (w - 2)) && ill 3 (2 ^ (w - 1) - 1) && ill 3 (-2 ^ (w - 1))

#guard leaves read8 7
#guard leaves read16 7
#guard leaves read32 7
#guard leaves read64 7
#guard leaves read96 7
#guard leaves read128 7
#guard leaves write8 7
#guard leaves write16 7
#guard leaves write32 7
#guard leaves write64 7
#guard leaves write96 7
#guard leaves write128 7
#guard leaves step8 8
#guard leaves step16 8
#guard leaves step32 8
#guard leaves step64 8
#guard leaves step96 8
#guard leaves step128 8
#guard out (fixed8 0) == "illegal"
#guard out (fixed32 7) == "illegal"
-- A many-item pointer keeps the unsigned index: item `2 ^ w - 1` leaves the array.
#guard out (many32 2 (-1)) == "illegal"

end Signed.Eval

open Signed.Eval in
/-- The lines of `expected.txt`. -/
def main : IO Unit := do
  IO.println s!"read8: {row read8 7}"
  IO.println s!"read16: {row read16 7}"
  IO.println s!"read32: {row read32 7}"
  IO.println s!"read64: {row read64 7}"
  IO.println s!"read96: {row read96 7}"
  IO.println s!"read128: {row read128 7}"
  IO.println s!"write8: {row write8 7}"
  IO.println s!"write16: {row write16 7}"
  IO.println s!"write32: {row write32 7}"
  IO.println s!"write64: {row write64 7}"
  IO.println s!"write96: {row write96 7}"
  IO.println s!"write128: {row write128 7}"
  IO.println s!"step8: {row step8 8}"
  IO.println s!"step16: {row step16 8}"
  IO.println s!"step32: {row step32 8}"
  IO.println s!"step64: {row step64 8}"
  IO.println s!"step96: {row step96 8}"
  IO.println s!"step128: {row step128 8}"
  IO.println s!"fixed8: {row1 fixed8}"
  IO.println s!"fixed32: {row1 fixed32}"
  IO.println s!"fixed96: {row1 fixed96}"
  IO.println s!"many32: {out (many32 2 0)} {out (many32 2 5)}"
