import ZigLean.Float.LibmBound

/-!
# The Hann window over any faithful `@cos`

The numeric argument of `hann.zig`, once for every format whose range has the `u32` integers and for every
routine `f` that has `LibmBound 0 .cos fmt f`. The proofs of each version apply it to their translation.
-/

namespace Zig.LibmClient

variable {fmt : FloatFmt}

/-- What `hann` promises about its result `r` for the sample `i` of `n`, where `τ` is the value of its constant
and `δ = u + η` the rounding error of a number of magnitude at most 1:

* `r` is a number in `[0, 1]`, for every `i`: a window never amplifies;
* `r` is within `3 δ` of `(1 - cos q) / 2` for the angle `q` that the code computes, in terms of each certified
  bound `c` of `cos q`;
* `q` is within `16 δ` of `τ i / n`, for `i ≤ n` and an `n` that the format represents. -/
def HannPost (τ : Rat) (i n : BitVec 32) (r : Float fmt) : Prop :=
  let δ := fmt.unitRoundoff + fmt.underflowError
  ∃ v q, r.toRat? = some v ∧ 0 ≤ v ∧ v ≤ 1 ∧
    (∀ c, CosLe q c → (1 - c) / 2 ≤ v + 3 * δ) ∧ (∀ c, CosGe q c → v ≤ (1 - c) / 2 + 3 * δ) ∧
    (i.toNat ≤ n.toNat → n.toNat ≤ 2 ^ fmt.prec →
      q - τ * (i.toNat / n.toNat) ≤ 16 * δ ∧ τ * (i.toNat / n.toNat) - q ≤ 16 * δ)

private theorem small_errors (fmt : FloatFmt) : 0 ≤ fmt.unitRoundoff ∧ fmt.unitRoundoff ≤ 1 / 64 ∧
    0 ≤ fmt.underflowError ∧ fmt.underflowError ≤ 1 / 64 := by
  refine ⟨Rat.le_of_lt fmt.unitRoundoff_pos, ?_, Rat.le_of_lt fmt.underflowError_pos, ?_⟩ <;>
    cases fmt <;> decide +kernel

/-- A `u32` is a finite number in a format of its range, exact where the precision suffices, and at least 1 if the
integer is not zero. -/
private theorem ofInt_u32 (h32 : 2 ^ 34 < fmt.overflowBound) (x : BitVec 32) :
    ∃ v, (Float.ofInt fmt false x).toRat? = some v ∧ 0 ≤ v ∧ v ≤ 2 ^ 33 ∧ (x ≠ 0 → 1 ≤ v) ∧
      (x.toNat ≤ 2 ^ fmt.prec → v = x.toNat) := by
  obtain ⟨u0, u1, η0, η1⟩ := small_errors fmt
  have hx : ((x.toNat : Rat)) ≤ 2 ^ 32 := by
    have := Rat.natCast_le_natCast.mpr (Nat.le_of_lt x.isLt); push_cast at this; exact this
  have hx0 : (0 : Rat) ≤ x.toNat := Rat.natCast_nonneg
  have e : Float.ofInt fmt false x = Float.roundRat fmt false (x.toNat : Rat) := by
    have := ofInt_eq_roundRat (fmt := fmt) false x
    simp only [Bool.false_eq_true, ↓reduceIte, Rat.intCast_natCast] at this
    rw [this, decide_eq_false (by omega)]
  obtain ⟨v, hv, h1, h2⟩ := roundRat_error fmt (neg := false) (q := (x.toNat : Rat)) (A := 2 ^ 32)
    (fun _ => (decide_eq_false (Rat.not_lt.mpr hx0)).symm) (by grind) hx (by grind)
  have r0 := representable_intCast (fmt := fmt) 0 (by decide)
  have r1 := representable_intCast (fmt := fmt) 1 (by decide)
  refine ⟨v, e ▸ hv, roundRat_mono fmt Rat.le_refl hx0 r0 hv, by grind, fun h => ?_, fun h => ?_⟩
  · refine roundRat_mono fmt (by decide) ?_ r1 hv
    have : 1 ≤ x.toNat := Nat.one_le_iff_ne_zero.mpr fun h' => h (BitVec.eq_of_toNat_eq (by simpa using h'))
    exact_mod_cast Rat.natCast_le_natCast.mpr this
  · have := ofInt_exact fmt false x (by simpa using h)
    simp only [Bool.false_eq_true, ↓reduceIte, Rat.intCast_natCast] at this
    rw [e, hv] at this
    exact Option.some.inj this

/-- The code of `hann`, `half * (one - f (tau * (i / n)))`. -/
theorem hann_post {f : Float fmt → Float fmt} (B : LibmBound 0 .cos fmt f) {one half tau : Float fmt} {τ : Rat}
    (h1 : one.toRat? = some 1) (hh : half.toRat? = some (1 / 2)) (ht : tau.toRat? = some τ) (hτ : 0 ≤ τ ∧ τ ≤ 7)
    (h32 : 2 ^ 38 < fmt.overflowBound) (i : BitVec 32) {n : BitVec 32} (hn : n ≠ 0) :
    HannPost τ i n (Float.mul half (Float.sub one
      (f (Float.mul tau (Float.div (Float.ofInt fmt false i) (Float.ofInt fmt false n)))))) := by
  obtain ⟨u0, u1, η0, η1⟩ := small_errors fmt
  have h2 := two_lt_overflowBound fmt
  obtain ⟨a, ha, a0, a1, _, ae⟩ := ofInt_u32 (fmt := fmt) (by grind) i
  obtain ⟨b, hb, b0, b1, bn, be⟩ := ofInt_u32 (fmt := fmt) (by grind) n
  have b1' := bn hn
  -- the quotient and the angle are finite
  have hab : a / b * b = a := Rat.div_mul_cancel (by grind)
  have hq0 : 0 ≤ a / b := Rat.div_def a b ▸ Rat.mul_nonneg a0 (Rat.le_of_lt (Rat.inv_pos.mpr (by grind)))
  have hq1 : a / b ≤ 2 ^ 33 := by
    have := Rat.mul_nonneg hq0 (show 0 ≤ b - 1 by grind); grind
  obtain ⟨t, ht', t1, t2⟩ := div_error ha hb (by grind) (A := 2 ^ 33) (by grind) hq1 (by grind)
  have hp := mul_abs_le (a := τ) (b := t) (A := 7) (B := 2 ^ 34) (by grind) (by grind)
  obtain ⟨q, hq, q1, q2⟩ := mul_error ht ht' (A := 7 * 2 ^ 34) (by grind) (by grind) (by grind)
  -- the cosine, `1 - cos` and the result, each with its range and its error
  obtain ⟨c, hc, c0, c1⟩ := B.cos_range hq
  obtain ⟨el, eu⟩ := LibmOp.Near.error (B _) hq hc (A := 1) ⟨c0, c1⟩ (by grind)
  have r0 := representable_intCast (fmt := fmt) 0 (by decide)
  have r1 := representable_intCast (fmt := fmt) 1 (by decide)
  have r2 := representable_intCast (fmt := fmt) 2 (by decide)
  obtain ⟨s, hs, s1, s2⟩ := sub_error h1 hc (A := 2) (by grind) (by grind) h2
  obtain ⟨s', hs', s3, s4⟩ := add_between (a := 0) (b := 2) h1 (toRat?_neg hc) (by decide) (by grind) (by grind) h2 r0 r2
  obtain rfl : s' = s := Option.some.inj (hs'.symm.trans hs)
  obtain ⟨v, hv, v0, v1⟩ := mul_between (a := 0) (b := 1) hh hs (by decide +kernel) s3 (by decide) (by grind) (by grind)
    (by grind) r0 r1
  obtain ⟨v', hv', v2, v3⟩ := mul_error hh hs (A := 1) (by grind) (by grind) (by grind)
  obtain rfl : v' = v := Option.some.inj (hv'.symm.trans hv)
  refine ⟨v', q, hv, v0, v1, fun d hd => ?_, fun d hd => ?_, fun hin hnp => ?_⟩
  · have d0 := CosGe.consistent (CosGe.neg_one q) hd
    by_cases d1 : d ≤ 1
    · have := eu d hd d0 d1; grind
    · grind
  · have d1 := CosGe.consistent hd (CosLe.one q)
    by_cases d0 : -1 ≤ d
    · have := el d hd d0 d1; grind
    · grind
  · -- `i` and `n` are exact, and the quotient is at most 1
    obtain rfl := ae (Nat.le_trans hin hnp)
    obtain rfl := be hnp
    have hin' : (i.toNat : Rat) ≤ n.toNat := Rat.natCast_le_natCast.mpr hin
    have hq1 : (i.toNat : Rat) / n.toNat ≤ 1 := by
      refine Rat.le_of_mul_le_mul_right ?_ (show (0 : Rat) < n.toNat by grind)
      rw [hab]; grind
    obtain ⟨t', ht1, t3, t4⟩ := div_error ha hb (by grind) (A := 1) (by grind) hq1 (by grind)
    obtain rfl : t' = t := Option.some.inj (ht1.symm.trans ht')
    obtain ⟨p1, p2⟩ := mul_abs_le (a := τ) (b := t' - i.toNat / n.toNat) (A := 7)
      (B := fmt.unitRoundoff + fmt.underflowError) (by grind) (by grind)
    obtain ⟨p3, p4⟩ := mul_abs_le (a := τ) (b := t') (A := 7) (B := 8 / 7) (by grind) (by grind)
    obtain ⟨q', hq', q3, q4⟩ := mul_error ht ht' (A := 8) (by grind) (by grind) (by grind)
    obtain rfl : q' = q := Option.some.inj (hq'.symm.trans hq)
    have e : τ * (t' - i.toNat / n.toNat) = τ * t' - τ * (i.toNat / n.toNat) := by grind
    rw [e] at p1 p2
    constructor <;> grind

end Zig.LibmClient
