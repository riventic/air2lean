import PackedCasts.V0_16_0.PackedEq016
import PackedCasts.Show

/-! `packed_eq016.zig` (Zig 0.16.0 and 0.17.1): `==` of packed unions and `switch` on a packed
struct compare bits (`Zig.Packed.eq?`), as `ModelEq` does. A packed union's bits are its backing
integer's: padding bits of its bytes are not compared. Kernel-checked results, then `main` prints
the lines of `native.zig`'s cases (prefixed `u_`). It is written for Zig 0.17.1; the 0.16.0 module
is that one with the version renamed (`check.sh`, `scripts/fixtures.py instance`). -/

open Zig PackedCasts.V0_16_0.PackedEq016 PackedCastsShow

namespace PackedCasts.V0_16_0.ModelEq016

def f32 (b : Nat) : Zig.F32 := Zig.Float.ofBits (BitVec.ofNat 32 b)

/-- The result of running `f` from the translation's initial memory. -/
def result {α : Type} (f : MemM α) : Option (Except Error α) :=
  ((f.run (mem0 .fresh)).run).map (·.map Prod.fst)

theorem eqUnionNegNan_unspecified : (eqUnionNegNan (f32 0)).run = some (.error .unspecified) := by
  decide +kernel
theorem eqUnionViews_ok : (eqUnionViews 0x3f800000#32 (f32 0x3f800000)).run = some (.ok true) := by
  decide +kernel
/-- The four padding bits of `word` (`0xF123`) are not compared: the structural reading of the
union's bytes would say `false`. -/
theorem eqPadding_ok : result (eqPadding 0x123#12) = some (.ok true) := by decide +kernel
theorem switchNan_unspecified : (switchNan (f32 0)).run = some (.error .unspecified) := by
  decide +kernel
theorem switchFloat_ok : (switchFloat (f32 0x40200000)).run = some (.ok 2#8) := by decide +kernel

def main : IO Unit := do
  line "u_eqUnionNegNan" (eqUnionNegNan (f32 0))
  line "u_eqUnionViews" (eqUnionViews 0x3f800000#32 (f32 0x3f800000))
  lineM "u_eqPadding" (mem0 .fresh) (eqPadding 0x123#12)
  line "u_switchNan" (switchNan (f32 0))
  line "u_switchFloat" (switchFloat (f32 0x40200000))

end PackedCasts.V0_16_0.ModelEq016
