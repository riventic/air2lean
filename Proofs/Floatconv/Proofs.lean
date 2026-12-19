import Proofs.Floatconv.Conv
import Proofs.Floatconv.Gen
import ZigLean.Witness

/-!
# Proofs about `examples/floatconv/floatconv.zig`

Int/float conversions and bit reinterpretation (`docs/floats.md` §Semantics: `@intFromFloat`,
`@floatFromInt`, `@floatCast`, `@bitCast`). The theorems are stated and proved once in
`Proofs/Floatconv/Conv.lean`, over the code of `toByte` and `bits32`. This file proves that the
public translation has that code (`toByte_code`, `bits32_code`) and names the instances;
`Proofs/Floatconv/ConvCases.lean` does the first for each golden case with its own translation.
-/

open Floatconv

/-- The public translation's `toByte` is `@intFromFloat` to `u8` with the safety check. -/
theorem toByte_code : Conv.ToByte toByte := by
  intro x
  unfold toByte
  generalize Zig.Float.toInt false 8 true x = r
  rcases r with _ | _ | _ <;> rfl

/-- The public translation's `bits32` is `@bitCast` to `u32`. -/
theorem bits32_code : Conv.Bits32 bits32 := by
  intro x
  unfold bits32
  generalize Zig.Float.toBits? x = r
  rcases r with _ | _ | _ <;> rfl

theorem toByte_nan (x : Zig.F32) (h : x.isNaN) : toByte x = throw .illegal :=
  Conv.toByte_nan toByte_code x h

theorem bits32_nan (x : Zig.F32) (h : x.isNaN) : bits32 x = throw .unspecified :=
  Conv.bits32_nan bits32_code x h

theorem bits32_ok (x : Zig.F32) (h : ¬ x.isNaN) : bits32 x = pure x.bits :=
  Conv.bits32_ok bits32_code x h

theorem toByte_ok (x : Zig.F32) {q : Rat} (hx : x.toRat? = some q) (hlo : -1 < q) (hhi : q < 256) :
    toByte x = pure (BitVec.ofNat 8 (Zig.truncRat q).toNat) :=
  Conv.toByte_ok toByte_code x hx hlo hhi

theorem toByte_overflow_of_finite (x : Zig.F32) {q : Rat} (hx : x.toRat? = some q) :
    toByte x = throw .overflow ↔ q ≤ -1 ∨ 256 ≤ q :=
  Conv.toByte_overflow_of_finite toByte_code x hx

theorem toByte_overflow_of_inf (x : Zig.F32) (h : x.isInf) : toByte x = throw .overflow :=
  Conv.toByte_overflow_of_inf toByte_code x h

theorem toByte_allowed {x r : Zig.F32} (h : Zig.Float.Allowed x r) : toByte r = toByte x :=
  Conv.toByte_allowed toByte_code h

theorem toByte_allowed_overflow {x r : Zig.F32} (h : Zig.Float.Allowed x r) (hx : x.isInf) :
    toByte r = throw .overflow :=
  Conv.toByte_allowed_overflow toByte_code h hx

theorem toByte_allowed_nan {x r : Zig.F32} (h : Zig.Float.Allowed x r) (hx : x.isNaN) :
    toByte r = throw .illegal :=
  Conv.toByte_allowed_nan toByte_code h hx

/-! ## Non-vacuity witnesses: the IEEE value `1` -/

nonvacuity_witness bits32_ok := ⟨Zig.Float.ofBits 0x3f800000, by decide +kernel, trivial⟩
nonvacuity_witness toByte_ok :=
  ⟨Zig.Float.ofBits 0x3f800000, 1, by decide +kernel, by decide, by decide, trivial⟩
