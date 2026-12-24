import ZigLean.Float.Error
import ZigLean.Float.CompilerRt

/-!
# Rounding error of the `compiler-rt` helper ports

* `fmaRt_error_f32`, `divRt_error_f128`: the ports (`CompilerRt.lean`, `docs/floats.md` groups A, B,
  E–H) for which a bound follows from the IEEE lemmas of `Error.lean`. The other ports stay out of
  scope: see `docs/floats.md` §Numerical bounds.
-/

namespace Zig

/-- **`@mulAdd` on `f32`, `compiler-rt` (`fmaf`).** The port computes the product in `f64`, adds
`c` in `f64` and rounds to `f32`: three roundings. With `|a·b| ≤ B`, `|a·b + c| ≤ A`,
`e₁ = u₆₄·B + η₆₄`, `A₁ = A + e₁`, `e₂ = u₆₄·A₁ + η₆₄` and `A₂ = A₁ + e₂`, the result is
finite and within `e₁ + e₂ + u₃₂·A₂ + η₃₂` of `a·b + c` when `B, A₁ < 2^1023` and
`A₂ < 2^127`. -/
theorem fmaRt_error_f32 {x y z : Float .f32} {a b c B A : Rat} (hx : x.toRat? = some a)
    (hy : y.toRat? = some b) (hz : z.toRat? = some c) (hblo : -B ≤ a * b) (hbhi : a * b ≤ B)
    (hlo : -A ≤ a * b + c) (hhi : a * b + c ≤ A)
    (hovB : B < FloatFmt.f64.overflowBound)
    (hov1 : A + (FloatFmt.f64.unitRoundoff * B + FloatFmt.f64.underflowError) <
      FloatFmt.f64.overflowBound)
    (hov2 : A + (FloatFmt.f64.unitRoundoff * B + FloatFmt.f64.underflowError) +
      (FloatFmt.f64.unitRoundoff * (A + (FloatFmt.f64.unitRoundoff * B +
        FloatFmt.f64.underflowError)) + FloatFmt.f64.underflowError) <
      FloatFmt.f32.overflowBound) :
    ∃ r, (Float.fmaRt x y z).toRat? = some r ∧
      r - (a * b + c) ≤ (FloatFmt.f64.unitRoundoff * B + FloatFmt.f64.underflowError) +
        (FloatFmt.f64.unitRoundoff * (A + (FloatFmt.f64.unitRoundoff * B +
          FloatFmt.f64.underflowError)) + FloatFmt.f64.underflowError) +
        (FloatFmt.f32.unitRoundoff * (A + (FloatFmt.f64.unitRoundoff * B +
          FloatFmt.f64.underflowError) + (FloatFmt.f64.unitRoundoff * (A +
            (FloatFmt.f64.unitRoundoff * B + FloatFmt.f64.underflowError)) +
              FloatFmt.f64.underflowError)) + FloatFmt.f32.underflowError) ∧
      (a * b + c) - r ≤ (FloatFmt.f64.unitRoundoff * B + FloatFmt.f64.underflowError) +
        (FloatFmt.f64.unitRoundoff * (A + (FloatFmt.f64.unitRoundoff * B +
          FloatFmt.f64.underflowError)) + FloatFmt.f64.underflowError) +
        (FloatFmt.f32.unitRoundoff * (A + (FloatFmt.f64.unitRoundoff * B +
          FloatFmt.f64.underflowError) + (FloatFmt.f64.unitRoundoff * (A +
            (FloatFmt.f64.unitRoundoff * B + FloatFmt.f64.underflowError)) +
              FloatFmt.f64.underflowError)) + FloatFmt.f32.underflowError) := by
  have hw {w : Float .f32} {v : Rat} (h : w.toRat? = some v) :
      (Float.conv .f64 w).toRat? = some v :=
    conv_toRat_of_wider (by decide) (by decide) (by decide) h
  have hu := Rat.le_of_lt (FloatFmt.unitRoundoff_pos .f64)
  have hη := Rat.le_of_lt (FloatFmt.underflowError_pos .f64)
  have huB := Rat.mul_nonneg hu (show 0 ≤ B by grind)
  obtain ⟨p, hp, p1, p2⟩ := mul_error (hw hx) (hw hy) hblo hbhi hovB
  obtain ⟨q, hq, q1, q2⟩ := add_error hp (hw hz)
    (A := A + (FloatFmt.f64.unitRoundoff * B + FloatFmt.f64.underflowError))
    (by grind) (by grind) hov1
  have huA := Rat.mul_nonneg hu (show 0 ≤ A + (FloatFmt.f64.unitRoundoff * B +
    FloatFmt.f64.underflowError) by grind)
  obtain ⟨r, hr, r1, r2⟩ := conv_error (fmt2 := .f32) hq (by grind) (by grind) hov2
  exact ⟨r, (rfl : Float.fmaRt x y z = _) ▸ hr, by grind, by grind⟩

/-- **`/` on `f128`, `compiler-rt` before Zig 0.16.0 (`__divtf3`, group A).** The port flushes a
nonzero subnormal quotient to a signed zero, so the error of `div_error` grows by at most the
smallest normal magnitude `2^emin` (`2^-16382`). -/
theorem divRt_error_f128 {x y : Float .f128} {a b A : Rat} (hx : x.toRat? = some a)
    (hy : y.toRat? = some b) (hb : b ≠ 0) (hlo : -A ≤ a / b) (hhi : a / b ≤ A)
    (hov : A < FloatFmt.f128.overflowBound) :
    ∃ r, (Float.divRt x y).toRat? = some r ∧
      r - a / b ≤ FloatFmt.f128.unitRoundoff * A + FloatFmt.f128.underflowError +
        (2 : Rat) ^ FloatFmt.f128.emin ∧
      a / b - r ≤ FloatFmt.f128.unitRoundoff * A + FloatFmt.f128.underflowError +
        (2 : Rat) ^ FloatFmt.f128.emin := by
  obtain ⟨q, hq, e1, e2⟩ := div_error hx hy hb hlo hhi hov
  have hm2 := two_zpow_pos FloatFmt.f128.emin
  obtain ⟨s, m, e, hc, rfl⟩ := exists_finite_of_toRat? hq
  show ∃ r, (match (Float.div x y).classify with
    | .finite s m _ => if m ≠ 0 ∧ m < 2 ^ FloatFmt.f128.fracBits then Float.zero s
        else Float.div x y
    | _ => Float.div x y).toRat? = some r ∧ _
  rw [hc]
  simp only []
  by_cases hsub : m ≠ 0 ∧ m < 2 ^ FloatFmt.f128.fracBits
  · rw [ite_eq_left hsub]
    refine ⟨0, by simp [Float.toRat?, classify_zero, finiteToRat_zero], ?_⟩
    -- The flushed value is subnormal: `|q| < 2^fracBits · 2^(emin - fracBits) = 2^emin`.
    obtain ⟨-, -, hnorm⟩ := classify_finite_range hc
    have he : e = FloatFmt.f128.emin - FloatFmt.f128.fracBits := by
      rcases hnorm with h | h
      · omega
      · exact h
    have hmag : finiteToRat false m e < (2 : Rat) ^ FloatFmt.f128.emin := by
      rw [finiteToRat_false_eq_zpow, he]
      have hlt : (m : Rat) < ((2 ^ FloatFmt.f128.fracBits : Nat) : Rat) :=
        Rat.natCast_lt_natCast.mpr hsub.2
      have h2 : ((2 ^ FloatFmt.f128.fracBits : Nat) : Rat) * (2 : Rat) ^
          (FloatFmt.f128.emin - FloatFmt.f128.fracBits) = (2 : Rat) ^ FloatFmt.f128.emin := by
        push_cast
        rw [← Rat.zpow_natCast, ← Rat.zpow_add (by decide)]
        congr 1
      rw [← h2]
      exact Rat.mul_lt_mul_of_pos_right hlt (two_zpow_pos _)
    have h0 := finiteToRat_nonneg m e
    cases s
    · constructor <;> grind
    · rw [finiteToRat_true_eq] at e1 e2
      constructor <;> grind
  · rw [ite_eq_right hsub]
    exact ⟨_, hq, by grind, by grind⟩

end Zig
