import ZigLean.Float.LibmContract

/-!
# The logistic function over any `@exp` with the contract

The numeric argument of `logistic.zig`, once for every format and every routine `f` that has
`LibmContract .exp fmt f`. `Proofs.lean` applies it to each translation.
-/

namespace Zig.LibmClient

variable {fmt : FloatFmt}

/-- What `logistic` promises about its result `r` at `x`: a NaN only for a NaN, otherwise a finite
number in `[0, 1]`, at least `1/2` for `x ≥ 0` (`+inf` included). -/
def LogisticSpec (x r : Float fmt) : Prop :=
  if x.isNaN then r.isNaN = true else
    ∃ v, r.toRat? = some v ∧ 0 ≤ v ∧ v ≤ 1 ∧ (Float.ge x (Float.zero false) = true → 1 / 2 ≤ v)

private theorem toRat?_zero (s : Bool) : (Float.zero (fmt := fmt) s).toRat? = some 0 := by
  simp [Float.toRat?, classify_zero, finiteToRat_zero]

/-- `1 / (1 + e)` for `e` in `[0, 1]`. -/
private theorem upper {one e : Float fmt} {v : Rat} (h1 : one.toRat? = some 1)
    (he : e.toRat? = some v) (h0 : 0 ≤ v) (hv : v ≤ 1) :
    ∃ r : Rat, (Float.div one (Float.add one e)).toRat? = some r ∧ 1 / 2 ≤ r ∧ r ≤ 1 := by
  have h2 := two_lt_overflowBound fmt
  obtain ⟨s, hs, hs1, hs2⟩ := add_between (a := 1) (b := 2) h1 he (by decide) (by grind)
    (by grind) h2 (representable_intCast 1 (by decide)) (representable_intCast 2 (by decide))
  exact div_between h1 hs (by decide) (by grind) (by grind) (by grind) (by grind) (by grind)
    representable_half (representable_intCast 1 (by decide))

/-- `z / (1 + z)` for `z` in `[0, 1]`. -/
private theorem lower {one e : Float fmt} {v : Rat} (h1 : one.toRat? = some 1)
    (he : e.toRat? = some v) (h0 : 0 ≤ v) (hv : v ≤ 1) :
    ∃ r : Rat, (Float.div e (Float.add one e)).toRat? = some r ∧ 0 ≤ r ∧ r ≤ 1 := by
  have h2 := two_lt_overflowBound fmt
  obtain ⟨s, hs, hs1, hs2⟩ := add_between (a := 1) (b := 2) h1 he (by decide) (by grind)
    (by grind) h2 (representable_intCast 1 (by decide)) (representable_intCast 2 (by decide))
  exact div_between he hs h0 (by grind) (by decide) (by grind) (by grind) (by grind)
    (representable_intCast 0 (by decide)) (representable_intCast 1 (by decide))

/-- The exponential of a number that is not positive, infinite or not. -/
private theorem exp_unit {f : Float fmt → Float fmt} (C : LibmContract .exp fmt f) {x : Float fmt}
    (hx : x.classify = .inf true ∨ ∃ q, x.toRat? = some q ∧ q ≤ 0) :
    ∃ v, (f x).toRat? = some v ∧ 0 ≤ v ∧ v ≤ 1 := by
  rcases hx with hx | ⟨q, hq, hle⟩
  · exact ⟨0, by rw [C.exp_neg_inf hx, toRat?_zero], by decide, by decide⟩
  · exact C.exp_nonpos hq hle

/-- The branch for `x ≥ 0`. -/
theorem logistic_nonneg {f : Float fmt → Float fmt} (C : LibmContract .exp fmt f)
    {one zero x : Float fmt} (h1 : one.toRat? = some 1) (h0 : zero.toRat? = some 0)
    (hx : Float.ge x zero = true) :
    LogisticSpec x (Float.div one (Float.add one (f (Float.neg x)))) := by
  have hn : x.isNaN = false := by
    cases h : x.isNaN with
    | false => rfl
    | true => rw [ge_false_of_isNaN_left h] at hx; exact absurd hx (by decide)
  obtain ⟨v, he, hv0, hv1⟩ := exp_unit C (x := Float.neg x) <| by
    cases hq : x.toRat? with
    | some q =>
      rw [ge_of_toRat hq h0] at hx
      exact Or.inr ⟨-q, toRat?_neg hq, by have := of_decide_eq_true hx; grind⟩
    | none =>
      obtain ⟨sz, mz, ez, hz, _⟩ := exists_finite_of_toRat? h0
      cases hc : x.classify with
      | nan => rw [(isNaN_iff x).mpr hc] at hn; exact absurd hn (by decide)
      | finite s m e => simp [Float.toRat?, hc] at hq
      | inf s =>
        cases s with
        | false => exact Or.inl (by rw [classify_neg, hc]; rfl)
        | true => simp [Float.ge, Float.le, Float.lt, Float.eq, hc, hz] at hx
  obtain ⟨r, hr, hr0, hr1⟩ := upper h1 he hv0 hv1
  simp only [LogisticSpec, hn, Bool.false_eq_true, ↓reduceIte]
  exact ⟨r, hr, by grind, hr1, fun _ => hr0⟩

/-- The branch for `x < 0` and for a NaN. -/
theorem logistic_neg {f : Float fmt → Float fmt} (C : LibmContract .exp fmt f)
    {one zero x : Float fmt} (h1 : one.toRat? = some 1) (h0 : zero.toRat? = some 0)
    (hx : Float.ge x zero = false) :
    LogisticSpec x (Float.div (f x) (Float.add one (f x))) := by
  cases hn : x.isNaN with
  | true =>
    simp only [LogisticSpec, hn, ↓reduceIte]
    exact div_isNaN_left ((C x).nan hn) _
  | false =>
    have hz := toRat?_zero (fmt := fmt) false
    obtain ⟨hle, hge⟩ : (x.classify = .inf true ∨ ∃ q, x.toRat? = some q ∧ q ≤ 0) ∧
        Float.ge x (Float.zero false) = false := by
      obtain ⟨s0, m0, e0, hz0, _⟩ := exists_finite_of_toRat? h0
      obtain ⟨s1, m1, e1, hz1, _⟩ := exists_finite_of_toRat? hz
      cases hq : x.toRat? with
      | some q =>
        rw [ge_of_toRat hq h0] at hx
        exact ⟨Or.inr ⟨q, rfl, by have := of_decide_eq_false hx; grind⟩,
          by rw [ge_of_toRat hq hz]; exact hx⟩
      | none =>
        cases hc : x.classify with
        | nan => rw [(isNaN_iff x).mpr hc] at hn; exact absurd hn (by decide)
        | finite s m e => simp [Float.toRat?, hc] at hq
        | inf s =>
          cases s with
          | false => simp [Float.ge, Float.le, Float.lt, Float.eq, hc, hz0] at hx
          | true => exact ⟨Or.inl rfl, by simp [Float.ge, Float.le, Float.lt, Float.eq, hc, hz1]⟩
    obtain ⟨v, he, hv0, hv1⟩ := exp_unit C hle
    obtain ⟨r, hr, hr0, hr1⟩ := lower h1 he hv0 hv1
    simp only [LogisticSpec, hn, Bool.false_eq_true, ↓reduceIte]
    exact ⟨r, hr, hr0, hr1, fun h => by rw [hge] at h; exact absurd h (by decide)⟩

end Zig.LibmClient
