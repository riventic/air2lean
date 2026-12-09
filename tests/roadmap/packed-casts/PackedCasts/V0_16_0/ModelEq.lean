import PackedCasts.V0_16_0.PackedEq
import PackedCasts.Show

/-! `packed_eq.zig` (every version): `==` and `!=` of packed structs compare their bits
(`Zig.Packed.eq?`). A NaN field's bits are undetermined, so a comparison that reads them is
`.unspecified` (native x86_64 makes `0xffc00000`, aarch64 `0x7fc00000`); +0 and -0 differ in their
bits. Kernel-checked results, then `main` prints the lines of `native.zig`'s cases. It is written
for Zig 0.17.1; the modules of 0.16.0, 0.15.2 and 0.14.1 are that one with the version renamed
(`check.sh`, `scripts/fixtures.py instance`). -/

open Zig PackedCasts.V0_16_0.PackedEq PackedCastsShow

namespace PackedCasts.V0_16_0.ModelEq

def f32 (b : Nat) : Zig.F32 := Zig.Float.ofBits (BitVec.ofNat 32 b)

theorem eqFloat_ok : (eqFloat (f32 0x3fc00000)).run = some (.ok true) := by decide +kernel
/-- `0.0 == -0.0` as floats, but not as bits. -/
theorem eqZeros_bits : (eqZeros (f32 0)).run = some (.ok false) := by decide +kernel
/-- The structural reading (`0x7fc00000`, the model's canonical NaN, equals the constant) would
say `true`; x86_64 says `false`. -/
theorem eqNan_unspecified : (eqNan (f32 0)).run = some (.error .unspecified) := by decide +kernel
theorem neNan_unspecified : (neNan (f32 0)).run = some (.error .unspecified) := by decide +kernel
theorem eqUnionNegNan_unspecified : (eqUnionNegNan (f32 0)).run = some (.error .unspecified) := by
  decide +kernel
theorem eqUnionViews_ok : (eqUnionViews 0x3f800000#32).run = some (.ok true) := by decide +kernel
theorem eqInt_ok : (eqInt (Packed.ofBits 0x9A5C#16) (Packed.ofBits 0x9A5C#16)).run = some (.ok true) := by
  decide +kernel
theorem eqInt_ne : (eqInt (Packed.ofBits 0x9A5C#16) (Packed.ofBits 0x1A5C#16)).run = some (.ok false) := by
  decide +kernel

def main : IO Unit := do
  line "eqFloat" (eqFloat (f32 0x3fc00000))
  line "eqZeros" (eqZeros (f32 0))
  line "eqNan" (eqNan (f32 0))
  line "neNan" (neNan (f32 0))
  line "eqUnionNegNan" (eqUnionNegNan (f32 0))
  line "eqUnionViews" (eqUnionViews 0x3f800000#32)
  line "eqInt" (eqInt (Packed.ofBits 0x9A5C#16) (Packed.ofBits 0x9A5C#16))
  line "eqIntNe" (eqInt (Packed.ofBits 0x9A5C#16) (Packed.ofBits 0x1A5C#16))

end PackedCasts.V0_16_0.ModelEq
