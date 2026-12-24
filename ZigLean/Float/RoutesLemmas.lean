import ZigLean.Float.Allowed
import ZigLean.Float.RoundTrip
import ZigLean.Float.Routes

/-!
# Lemmas about the routes of a float operation (`ZigLean/Float/Routes.lean`)

What a value of `Float.agree` says, how to get one, and why the lists leave out LLVM's rewrite of a
`@mulAdd` with the addend `-0.0` into a multiplication.
-/

namespace Zig

variable {fmt : FloatFmt}

/-- A value of `Float.agree` is the value of every route, up to a NaN's bits. -/
theorem Float.agree_ok {first : Result (Float fmt)} {rest : List (Result (Float fmt))} {v : Float fmt}
    (h : Float.agree first rest = pure v) :
    first = pure v ∧ ∀ r ∈ rest, ∃ w, r = pure w ∧ Float.Allowed v w := by
  rcases first with _ | (e | x)
  · cases h
  · cases h
  · simp only [Float.agree] at h
    change (if _ then pure x else throw Error.unspecified) = _ at h
    split at h
    · rename_i hall
      cases h
      refine ⟨rfl, fun r hr => ?_⟩
      have hr' := List.all_eq_true.mp hall r hr
      rcases r with _ | (e | w)
      · cases hr'
      · cases hr'
      · refine ⟨w, rfl, ?_⟩
        change (w == v || v.isNaN && w.isNaN) = true at hr'
        unfold Float.Allowed
        split <;> simp_all
        rcases hr' with rfl | hr' <;> assumption
    · cases h

/-- `Float.agree` has the value of the first route if every other route gives the same, up to a
NaN's bits. -/
theorem Float.agree_eq {first : Result (Float fmt)} {rest : List (Result (Float fmt))} {v : Float fmt}
    (hv : first = pure v) (h : ∀ r ∈ rest, ∃ w, r = pure w ∧ Float.Allowed v w) :
    Float.agree first rest = pure v := by
  subst hv
  change (if _ then pure v else throw Error.unspecified) = _
  rw [ite_eq_left]
  refine List.all_eq_true.mpr fun r hr => ?_
  obtain ⟨w, rfl, hw⟩ := h r hr
  change (w == v || v.isNaN && w.isNaN) = true
  unfold Float.Allowed at hw
  split at hw <;> simp_all

/-- Two equal routes are one. -/
theorem Float.agree_self (r : Result (Float fmt)) : Float.agree r [r] = r := by
  rcases r with _ | (e | v)
  · rfl
  · rfl
  · exact Float.agree_eq rfl fun _ h => ⟨v, List.mem_singleton.mp h, .refl v⟩

private theorem neg_of_mul_eq_one {x y : Rat} (h : x * y = 1) (hx : x < 0) : y < 0 := by
  refine Rat.not_le.mp fun hy => ?_
  have h1 := Rat.mul_nonneg (Rat.le_of_lt (Rat.neg_lt_neg hx)) hy
  rw [Rat.neg_mul, h] at h1
  exact absurd h1 (by decide)

/-- A power of two and its exact reciprocal are finite, not zero, and have one sign. -/
private theorem exactReciprocal?_spec {b r : Float fmt} (h : b.exactReciprocal? = some r) :
    ∃ s m e m' e', b.classify = .finite s m e ∧ m ≠ 0 ∧ r.classify = .finite s m' e' ∧ m' ≠ 0 := by
  simp only [Float.exactReciprocal?] at h
  split at h
  · rename_i x y hx hy
    split at h
    · rename_i hxy
      cases h
      unfold Float.toRat? at hx hy
      split at hx <;> cases hx
      rename_i s m e hb
      split at hy <;> cases hy
      rename_i s' m' e' hr
      have hm : m ≠ 0 := by rintro rfl; simp at hxy
      have hm' : m' ≠ 0 := by rintro rfl; simp at hxy
      have hs := finiteToRat_lt_zero_iff s hm e
      have hs' := finiteToRat_lt_zero_iff s' hm' e'
      refine ⟨s, m, e, m', e', hb, hm, ?_, hm'⟩
      have hneg : finiteToRat s m e < 0 ↔ finiteToRat s' m' e' < 0 :=
        ⟨neg_of_mul_eq_one hxy, neg_of_mul_eq_one (by rw [Rat.mul_comm, hxy])⟩
      rw [hr, Bool.eq_iff_iff.mpr ((hs.symm.trans hneg).trans hs')]
    · simp at h
  · simp at h

/-- With a NaN, infinite or zero operand every route of an `f128` division gives the IEEE quotient,
if the helper does (`Float.divRt_eq_div_of_special`, `Float.divRt016_eq_div_of_special`). -/
theorem Float.divRoutes_of_special {helper : Float .f128 → Float .f128 → Float .f128}
    {round : Float .f128 → Float .f128} {a b : Float .f128} (hh : helper a b = Float.div a b)
    (hround : ∀ x y, Float.Allowed x y → Float.Allowed (round x) (round y))
    (h : (∀ s m e, a.classify = .finite s m e → m = 0) ∨
      (∀ s m e, b.classify = .finite s m e → m = 0)) :
    Float.divRoutes helper round a b = pure (round (Float.div a b)) := by
  refine Float.agree_eq (by rw [hh]) fun q hq => ?_
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨_, rfl, .refl _⟩
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    obtain ⟨s, m, e, m', e', hb, hm, hcr, hm'⟩ :=
      exactReciprocal?_spec (Option.mem_toList.mp hr)
    refine ⟨_, rfl, hround _ _ ?_⟩
    have ha := h.resolve_right fun h => hm (h _ _ _ hb)
    cases hca : a.classify with
    | nan =>
      refine .of_isNaN ?_ ?_
      · simp [Float.div, hca]
      · rw [Float.mulRt_of_not_finite (by simp [Float.isFinite, hca])]; simp [Float.mul, hca]
    | inf sa =>
      have : Float.mulRt a r = Float.div a b := by
        rw [Float.mulRt_of_not_finite (by simp [Float.isFinite, hca])]
        simp [Float.mul, Float.div, hca, hb, hcr, hm']
      rw [this]; exact .refl _
    | finite sa ma ea =>
      obtain rfl := ha _ _ _ hca
      have : Float.mulRt a r = Float.div a b := by
        rw [Float.mulRt_of_zero hca hcr (.inl rfl), div_of_finite hca hb hm]
        simp [Rat.div_def, roundRat_zero]
      rw [this]; exact .refl _

/-- A finite `f128` converted to its own format. -/
private theorem conv_f128_self {x : Float .f128} (hx : x.isFinite = true) : Float.conv .f128 x = x := by
  unfold Float.isFinite at hx
  split at hx
  · rename_i s m e hc
    unfold Float.conv
    rw [hc]
    by_cases hm : m = 0
    · subst hm; simp [eq_zero_of_classify hc]
    · have := roundRat_exact hc hm (by simp [Float.isPseudoDenormalF80]) s
      simp_all
  · cases hx

/-- `@mulAdd(a, b, -0.0)` by compiler_rt's `fmaq` is `a * b` by its `__multf3`, of every version. So
LLVM's rewrite of the one into the other is no further route of `Float.fmaRoutes`. The operands are
finite: for the others both are the IEEE result. -/
theorem Float.fmaRt_negZero {a b : Float .f128} (ha : a.isFinite = true) (hb : b.isFinite = true) :
    Float.fmaRt a b (Float.zero true) = Float.mulRt a b ∧
      Float.fmaRt017 a b (Float.zero true) = Float.mulRt a b := by
  obtain ⟨h, h017⟩ := Float.fmaRt_zero_addend a b true (conv_f128_self (by decide))
  rw [h017, and_self]
  rw [conv_f128_self ha, conv_f128_self hb] at h
  rcases h with h | ⟨h0, h⟩
  · exact h
  · unfold Float.isFinite at ha hb
    split at ha
    · rename_i sa ma ea hca
      split at hb
      · rename_i sb mb eb hcb
        rw [h, Float.mulRt_of_zero hca hcb (h0.imp (· _ _ _ hca) (· _ _ _ hcb))]
        generalize (sa != sb) = s
        unfold Float.add
        simp only [classify_zero, finiteToRat_zero, Rat.add_zero, ite_true, roundRat_zero]
        cases s <;> rfl
      · cases hb
    · cases ha

end Zig
