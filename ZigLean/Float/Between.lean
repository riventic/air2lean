import ZigLean.Float.Error

/-!
# Results between representable bounds

`ZigLean/Float/Error.lean` bounds how far a rounded result is from the exact value. A client that
needs a range (a probability in `[0, 1]`) needs the other fact about rounding: it does not pass a
representable number. `a` is representable when rounding it gives it back
(`(Float.roundRat fmt false a).toRat? = some a`; `representable_intCast`, `representable_half`).

* `roundRat_between`, `add_between`, `mul_between`, `div_between`: an exact nonnegative result between two
  representable numbers gives a finite float between them.
* `Float.toRat?_of_le_le`: a float between two finite floats is finite.
* `Float.toRat?_range`: the magnitude of every finite float.
-/

namespace Zig

variable {fmt : FloatFmt}

theorem Float.isNaN_false_of_toRat? {x : Float fmt} {q : Rat} (h : x.toRat? = some q) :
    x.isNaN = false := by
  obtain ⟨s, m, e, hc, _⟩ := exists_finite_of_toRat? h
  simp [Float.isNaN, hc]

/-- A float between two finite ones is finite. -/
theorem Float.toRat?_of_le_le {a r b : Float fmt} {p q : Rat} (ha : a.toRat? = some p)
    (hb : b.toRat? = some q) (h1 : Float.le a r = true) (h2 : Float.le r b = true) :
    ∃ v, r.toRat? = some v ∧ p ≤ v ∧ v ≤ q := by
  cases hr : r.toRat? with
  | some v =>
    rw [le_of_toRat ha hr] at h1
    rw [le_of_toRat hr hb] at h2
    exact ⟨v, rfl, of_decide_eq_true h1, of_decide_eq_true h2⟩
  | none =>
    exfalso
    obtain ⟨sa, ma, ea, hac, _⟩ := exists_finite_of_toRat? ha
    obtain ⟨sb, mb, eb, hbc, _⟩ := exists_finite_of_toRat? hb
    unfold Float.toRat? at hr
    cases hc : r.classify with
    | finite s m e => simp [hc] at hr
    | nan => simp [Float.le, Float.lt, Float.eq, hac, hc] at h1
    | inf s =>
      simp [Float.le, Float.lt, Float.eq, hac, hc] at h1
      simp [Float.le, Float.lt, Float.eq, hbc, hc, h1] at h2

theorem Float.le_trans {a b c : Float fmt} (h1 : Float.le a b = true) (h2 : Float.le b c = true) :
    Float.le a c = true := by
  unfold Float.le Float.lt Float.eq at *
  cases ha : a.classify <;> cases hb : b.classify <;> cases hc : c.classify <;>
    simp only [ha, hb, hc] at h1 h2 ⊢ <;> grind

/-- `+inf` is above every number. -/
theorem Float.le_of_inf {a b : Float fmt} (ha : a.isNaN = false) (hb : b.classify = .inf false) :
    Float.le a b = true := by
  unfold Float.le Float.lt Float.eq
  cases hc : a.classify with
  | nan => rw [(isNaN_iff a).mpr hc] at ha; cases ha
  | inf s => cases s <;> simp [hb]
  | finite s m e => simp [hb]

/-- `-inf` is below every number. -/
theorem Float.le_of_neg_inf {a b : Float fmt} (ha : a.classify = .inf true) (hb : b.isNaN = false) :
    Float.le a b = true := by
  unfold Float.le Float.lt Float.eq
  cases hc : b.classify with
  | nan => rw [(isNaN_iff b).mpr hc] at hb; cases hb
  | inf s => cases s <;> simp [ha]
  | finite s m e => simp [ha]

/-! ## Representable numbers -/

/-- Every format represents the integers of magnitude at most 2. -/
theorem representable_intCast (v : Int) (hv : v.natAbs ≤ 2) :
    (Float.roundRat fmt (decide (v < 0)) (v : Rat)).toRat? = some (v : Rat) :=
  roundRat_intCast_toRat fmt v (Nat.le_trans hv (by cases fmt <;> decide))

theorem representable_half : (Float.roundRat fmt false (1 / 2)).toRat? = some (1 / 2) := by
  have h : finiteToRat false 1 (-1) = 1 / 2 := by simp [finiteToRat]
  have := roundRat_finiteToRat_toRat fmt false false (m := 1) (e := -1) (by decide)
    (Nat.one_lt_two_pow (by simp [FloatFmt.prec])) (by cases fmt <;> decide)
    (by cases fmt <;> decide)
  rwa [h] at this

/-- A finite float has magnitude at most `2 ^ (emax + 1)`. -/
theorem Float.toRat?_range {x : Float fmt} {a : Rat} (hx : x.toRat? = some a) :
    -(2 : Rat) ^ (fmt.emax + 1) ≤ a ∧ a ≤ (2 : Rat) ^ (fmt.emax + 1) := by
  obtain ⟨s, m, e, hc, rfl⟩ := exists_finite_of_toRat? hx
  have hm := classify_mantissa_lt hc
  obtain ⟨-, he, -⟩ := classify_finite_range hc
  have h : finiteToRat false m e ≤ (2 : Rat) ^ (fmt.emax + 1) := by
    rw [show (2 : Rat) ^ (fmt.emax + 1) = finiteToRat false (2 ^ fmt.prec) (fmt.emax + 1 - fmt.prec) by
      cases fmt <;> decide +kernel]
    apply finiteToRat_false_le
    exact Nat.mul_le_mul (Nat.le_of_lt hm) (Nat.pow_le_pow_right (by decide) (by omega))
  have h0 := finiteToRat_nonneg m e
  cases s
  · constructor <;> grind
  · rw [finiteToRat_true_eq]; constructor <;> grind

/-- Every format's overflow bound is above 2. -/
theorem two_lt_overflowBound (fmt : FloatFmt) : 2 < fmt.overflowBound := by
  have h : (2 : Rat) ^ (15 : Int) ≤ fmt.overflowBound := by
    unfold FloatFmt.overflowBound
    have hk : fmt.emax = 15 + ((fmt.emax - 15).toNat : Nat) := by cases fmt <;> decide
    rw [hk, Rat.zpow_add (by decide), Rat.zpow_natCast]
    have h1 : ((1 : Nat) : Rat) ≤ ((2 ^ (fmt.emax - 15).toNat : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr Nat.one_le_two_pow
    push_cast at h1
    have := Rat.mul_le_mul_of_nonneg_left h1 (show (0 : Rat) ≤ 2 ^ (15 : Int) by decide)
    grind
  exact Rat.not_le.mp fun hle => absurd (Rat.le_trans h hle) (by decide)

/-! ## Rounding between representable numbers -/

theorem roundRat_between {neg : Bool} {q a b : Rat} (hneg : q ≠ 0 → neg = false) (h0 : 0 ≤ a)
    (haq : a ≤ q) (hqb : q ≤ b) (hov : b < fmt.overflowBound)
    (ha : (Float.roundRat fmt false a).toRat? = some a)
    (hb : (Float.roundRat fmt false b).toRat? = some b) :
    ∃ r, (Float.roundRat fmt neg q).toRat? = some r ∧ a ≤ r ∧ r ≤ b := by
  by_cases hq : q = 0
  · subst hq
    have : a = 0 := Rat.le_antisymm haq h0
    subst this
    exact ⟨0, by simp [Float.toRat?, classify_zero, finiteToRat_zero], Rat.le_refl, hqb⟩
  · rw [hneg hq]
    have hq0 := Rat.le_trans h0 haq
    obtain ⟨r, hr, _⟩ := roundRat_error fmt (neg := false) (q := q) (A := b)
      (fun _ => (decide_eq_false (Rat.not_lt.mpr hq0)).symm) (by grind) hqb hov
    exact ⟨r, hr, roundRat_mono fmt h0 haq ha hr, roundRat_mono fmt hq0 hqb hr hb⟩

/-- A sum of nonnegative numbers between representable bounds. -/
theorem add_between {x y : Float fmt} {u v a b : Rat} (hx : x.toRat? = some u)
    (hy : y.toRat? = some v) (h0 : 0 ≤ a) (hlo : a ≤ u + v) (hhi : u + v ≤ b)
    (hov : b < fmt.overflowBound) (ha : (Float.roundRat fmt false a).toRat? = some a)
    (hb : (Float.roundRat fmt false b).toRat? = some b) :
    ∃ r, (Float.add x y).toRat? = some r ∧ a ≤ r ∧ r ≤ b := by
  obtain ⟨sa, ma, ea, hxc, rfl⟩ := exists_finite_of_toRat? hx
  obtain ⟨sb, mb, eb, hyc, rfl⟩ := exists_finite_of_toRat? hy
  unfold Float.add
  rw [hxc, hyc]
  refine roundRat_between (fun hq => ?_) h0 hlo hhi hov ha hb
  simp only [hq, ↓reduceIte]
  exact decide_eq_false (Rat.not_lt.mpr (Rat.le_trans h0 hlo))

/-- A product of nonnegative numbers between representable bounds. -/
theorem mul_between {x y : Float fmt} {u v a b : Rat} (hx : x.toRat? = some u)
    (hy : y.toRat? = some v) (hu : 0 ≤ u) (hv : 0 ≤ v) (h0 : 0 ≤ a) (hlo : a ≤ u * v)
    (hhi : u * v ≤ b) (hov : b < fmt.overflowBound)
    (ha : (Float.roundRat fmt false a).toRat? = some a)
    (hb : (Float.roundRat fmt false b).toRat? = some b) :
    ∃ r, (Float.mul x y).toRat? = some r ∧ a ≤ r ∧ r ≤ b := by
  obtain ⟨sa, ma, ea, hxc, hxv⟩ := exists_finite_of_toRat? hx
  obtain ⟨sb, mb, eb, hyc, hyv⟩ := exists_finite_of_toRat? hy
  rw [mul_of_finite hxc hyc, hxv, hyv]
  refine roundRat_between (fun hq => ?_) h0 hlo hhi hov ha hb
  have pos {w : Rat} (h : 0 ≤ w) (h' : w ≠ 0) : 0 < w := Rat.lt_of_le_of_ne h (Ne.symm h')
  rw [(finiteToRat_sign_of_pos hxv (pos hu fun h => hq (by rw [h, Rat.zero_mul]))).1,
    (finiteToRat_sign_of_pos hyv (pos hv fun h => hq (by rw [h, Rat.mul_zero]))).1]
  rfl

/-- A quotient of a nonnegative by a positive number between representable bounds, which are given
by their products with the divisor. -/
theorem div_between {x y : Float fmt} {u v a b : Rat} (hx : x.toRat? = some u)
    (hy : y.toRat? = some v) (hu : 0 ≤ u) (hv : 0 < v) (h0 : 0 ≤ a) (hlo : a * v ≤ u)
    (hhi : u ≤ b * v) (hov : b < fmt.overflowBound)
    (ha : (Float.roundRat fmt false a).toRat? = some a)
    (hb : (Float.roundRat fmt false b).toRat? = some b) :
    ∃ r, (Float.div x y).toRat? = some r ∧ a ≤ r ∧ r ≤ b := by
  have he : u / v * v = u := Rat.div_mul_cancel (by grind)
  have hlo' : a ≤ u / v := Rat.le_of_mul_le_mul_right (by rw [he]; exact hlo) hv
  have hhi' : u / v ≤ b := Rat.le_of_mul_le_mul_right (by rw [he]; exact hhi) hv
  obtain ⟨sa, ma, ea, hxc, hxv⟩ := exists_finite_of_toRat? hx
  obtain ⟨sb, mb, eb, hyc, hyv⟩ := exists_finite_of_toRat? hy
  obtain ⟨hsb, hmb⟩ := finiteToRat_sign_of_pos hyv hv
  rw [div_of_finite hxc hyc hmb, hxv, hyv]
  refine roundRat_between (fun hq => ?_) h0 hlo' hhi' hov ha hb
  have hu0 : 0 < u := by
    refine Rat.lt_of_le_of_ne hu fun h => hq ?_
    rw [← h, Rat.div_def, Rat.zero_mul]
  rw [(finiteToRat_sign_of_pos hxv hu0).1, hsb]
  rfl

end Zig
