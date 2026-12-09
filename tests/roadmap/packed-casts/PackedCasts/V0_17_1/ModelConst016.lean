import PackedCasts.V0_17_1.PackedConst016
import PackedCasts.Show

/-! `packed_const016.zig` (Zig 0.16.0 and 0.17.1): packed-union constants as operands. The export
prints such a constant from its backing integer (`@bitCast(@as(T, k))`, `@fromBackingInt(k)`);
the translation's constant is `Zig.Packed.ofBits` of its bits, and `==`, `switch` and a call
take it as any other union value. Kernel-checked results, then `main` prints the lines of
`native016.zig`'s cases (prefixed `c_`). It is written for Zig 0.17.1; the 0.16.0 module is that
one with the version renamed (`check.sh`, `scripts/fixtures.py instance`). -/

open Zig PackedCasts.V0_17_1.PackedConst016 PackedCastsShow

namespace PackedCasts.V0_17_1.ModelConst016

theorem eqConst_ok : (eqConst (Packed.ofBits 0x123#16)).run = some (.ok true) := by decide +kernel
theorem eqConst_ne : (eqConst (Packed.ofBits 0x124#16)).run = some (.ok false) := by decide +kernel
theorem neConstNeg_ok : (neConstNeg (Packed.ofBits 0xFFFE#16)).run = some (.ok false) := by
  decide +kernel
theorem eqExplicit_ok : (eqExplicit (Packed.ofBits 0xFFFE#16)).run = some (.ok true) := by
  decide +kernel
/-- A negative backing literal of a signed 12-bit backing integer: its two's complement bits. -/
theorem eqSigned_ok : (eqSigned (Packed.ofBits 0xFFB#12)).run = some (.ok true) := by
  decide +kernel
theorem eqSignedPos_ok : (eqSignedPos (Packed.ofBits 0x7FF#12)).run = some (.ok true) := by
  decide +kernel
theorem eqWide_ok : (eqWide (Packed.ofBits (BitVec.allOnes 128))).run = some (.ok true) := by
  decide +kernel
/-- The constant `.{ .f = 1.5 }` is the float's bits. -/
theorem eqFloatConst_ok : (eqFloatConst (Packed.ofBits 0x3FC00000#32)).run = some (.ok true) := by
  decide +kernel
theorem eqNarrow_ok : (eqNarrow (Packed.ofBits 7#3)).run = some (.ok true) := by decide +kernel
theorem switchUnion_one : (switchUnion (Packed.ofBits 1#16)).run = some (.ok 1#8) := by
  decide +kernel
theorem switchUnion_neg : (switchUnion (Packed.ofBits 0xFFFF#16)).run = some (.ok 2#8) := by
  decide +kernel
theorem switchUnion_else : (switchUnion (Packed.ofBits 0x55#16)).run = some (.ok 0#8) := by
  decide +kernel
theorem passConst_ok : passConst.run = some (.ok 0xEDCC#16) := by decide +kernel

def main : IO Unit := do
  line "c_eqConst" (eqConst (Packed.ofBits 0x123#16))
  line "c_eqConstNe" (eqConst (Packed.ofBits 0x124#16))
  line "c_neConstNeg" (neConstNeg (Packed.ofBits 0xFFFE#16))
  line "c_eqExplicit" (eqExplicit (Packed.ofBits 0xFFFE#16))
  line "c_eqSigned" (eqSigned (Packed.ofBits 0xFFB#12))
  line "c_eqSignedPos" (eqSignedPos (Packed.ofBits 0x7FF#12))
  line "c_eqWide" (eqWide (Packed.ofBits (BitVec.allOnes 128)))
  line "c_eqFloatConst" (eqFloatConst (Packed.ofBits 0x3FC00000#32))
  line "c_eqNarrow" (eqNarrow (Packed.ofBits 7#3))
  line "c_switchUnion1" (switchUnion (Packed.ofBits 1#16))
  line "c_switchUnion2" (switchUnion (Packed.ofBits 0xFFFF#16))
  line "c_switchUnion0" (switchUnion (Packed.ofBits 0x55#16))
  line "c_passConst" passConst

end PackedCasts.V0_17_1.ModelConst016
