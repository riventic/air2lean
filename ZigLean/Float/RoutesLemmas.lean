import ZigLean.Float.Allowed
import ZigLean.Float.RoundTrip
import ZigLean.Float.Routes

/-!
# Lemmas about the routes of a float operation (`ZigLean/Float/Routes.lean`)

What a value of `Float.agree` says, how to get one, and why the lists leave out LLVM's rewrite of a
`@mulAdd` with the addend `-0.0` into a multiplication. Last, the `f128` `@sqrt` through `f64`.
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

/-! ## compiler_rt's helpers on zero, infinite and NaN operands -/

/-- `__multf3` with a NaN or an infinity is the IEEE product. -/
theorem Float.mulRt_of_not_finite {a b : Float .f128} (h : a.isFinite = false) :
    Float.mulRt a b = Float.mul a b := by
  simp only [Float.mulRt, dite_true, mulF128]
  unfold Float.isFinite at h
  split <;> simp_all

/-- `__multf3` with a zero operand and a finite one: the zero of the product's sign. -/
theorem Float.mulRt_of_zero {a b : Float .f128} {sa sb : Bool} {ma mb : Nat} {ea eb : Int}
    (ha : a.classify = .finite sa ma ea) (hb : b.classify = .finite sb mb eb) (h : ma = 0 ∨ mb = 0) :
    Float.mulRt a b = Float.zero (sa != sb) := by
  simp only [Float.mulRt, dite_true, mulF128, ha, hb]
  rcases h with rfl | rfl <;> simp

/-- `fmaq` with a zero addend: the multiplication helper, plus the zero for an operand that is zero,
infinite or NaN (`Float.fmaRt_negZero`). -/
theorem Float.fmaRt_zero_addend (a b : Float .f128) (s : Bool)
    (hz : (Float.conv .f128 (Float.zero s : Float .f128)) = Float.zero s) :
    let x := Float.conv .f128 a
    let y := Float.conv .f128 b
    (Float.fmaRt a b (Float.zero s) = Float.mulRt x y ∨
        ((∀ sx m e, x.classify = .finite sx m e → m = 0) ∨ ∀ sy m e, y.classify = .finite sy m e → m = 0) ∧
        Float.fmaRt a b (Float.zero s) = Float.add (Float.mulRt x y) (Float.zero s)) ∧
      Float.fmaRt017 a b (Float.zero s) = Float.fmaRt a b (Float.zero s) := by
  have hf : (Float.zero s : Float .f128).isFinite = true := by cases s <;> decide
  have h0 : (Float.zero s : Float .f128).isZero = true := by cases s <;> decide
  intro x y
  simp only [Float.fmaRt, Float.fmaRt017, fmaRtOf, reduceCtorEq, dite_false, dite_true, hz]
  unfold fmaCore
  rw [hf, h0]
  refine ⟨?_, rfl⟩
  split
  · rename_i h
    refine Or.inr ⟨?_, rfl⟩
    simp only [Float.isFinite, Bool.or_eq_true, Bool.not_eq_true'] at h
    rcases h with h | h
    · exact Or.inl fun sx m e hx => by simp [x] at hx; simp [hx] at h
    · exact Or.inr fun sx m e hx => by simp [y] at hx; simp [hx] at h
  · split
    · simp_all
    · split
      · rename_i h
        refine Or.inr ⟨?_, rfl⟩
        simp only [Bool.or_eq_true] at h
        rcases h with h | h
        · refine Or.inl fun sx m e hx => ?_
          simp only [x] at hx
          unfold Float.isZero at h; rw [hx] at h; split at h <;> simp_all
        · refine Or.inr fun sx m e hx => ?_
          simp only [y] at hx
          unfold Float.isZero at h; rw [hx] at h; split at h <;> simp_all
      · exact Or.inl rfl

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

/-! ## `f128` `@sqrt` before Zig 0.16.0

`Float.sqrtF128ViaF64` rounds to `f64`, takes the `f64` root and extends back. On a NaN, an
infinity or a zero that is IEEE `Float.sqrt`. A finite nonzero operand is rounded twice
(once to `f64`), and an operand outside the `f64` range overflows or underflows first; the
definition itself states that case (`docs/floats.md` §Per-version differences). -/

/-- A NaN, infinite or zero operand (no finite class with a nonzero mantissa):
`Float.sqrtF128ViaF64` is IEEE `Float.sqrt`. -/
theorem sqrtF128ViaF64_eq_sqrt_of_special {x : Float .f128}
    (h : ∀ s m e, x.classify = .finite s m e → m = 0) :
    Float.sqrtF128ViaF64 x = Float.sqrt x := by
  have hnan : ∀ {f : FloatFmt}, (Float.nan : Float f).classify = .nan := by
    intro f; cases f <;> decide
  have hinf : ∀ {f : FloatFmt} (s : Bool), (Float.inf s : Float f).classify = .inf s := by
    intro f s; cases f <;> cases s <;> decide
  unfold Float.sqrtF128ViaF64 Float.sqrt Float.sqrt.sqrtCore Float.conv
  generalize hc : x.classify = c at h
  rcases c with _ | s | ⟨s, m, e⟩
  · simp only [hnan]
  · cases s <;> simp only [hinf, hnan, ite_true, ite_false, Bool.false_eq_true]
  · obtain rfl := h s m e rfl
    simp only [finiteToRat_zero, roundRat_zero, classify_zero, ite_true]

/-- `Float.sqrtF128ViaF64` (`f128` before Zig 0.16.0) preserves the same facts: `conv_nonneg`
wraps each `Float.conv` around `sqrt_nonneg_of_sign`'s `f64` step. -/
theorem sqrtF128ViaF64_nonneg_of_sign {x : Float .f128}
    (hnan : x.isNaN = false) (hsign : x.signBit = false) :
    (Float.sqrtF128ViaF64 x).isNaN = false ∧ (Float.sqrtF128ViaF64 x).signBit = false := by
  unfold Float.sqrtF128ViaF64
  have hinner := conv_nonneg (fmt2 := .f64) hnan hsign
  have hroot := sqrt_nonneg_of_sign hinner.1 hinner.2
  exact conv_nonneg hroot.1 hroot.2

end Zig
