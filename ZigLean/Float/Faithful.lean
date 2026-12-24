import ZigLean.Float.Between
import ZigLean.Float.CompilerRt
import ZigLean.Float.RoutesLemmas

/-!
# Faithful rounding

`Float.Faithful q r`: no float of the format lies strictly between the exact value `q` and the
result `r` (an infinity is a result beyond the largest finite float). It is what two routines that
round one exact value differently still share: their results are equal or neighbours
(`Float.Faithful.adjacent`), so it is the tolerance of a comparison between two targets, without a
bound on the operands.

* `roundRat_faithful`: one rounding.
* `fma_faithful`, `fmaRt_faithful_f32`, `fmaRt017_faithful_f32`: `@mulAdd` rounded once (`f32`, `f64`,
  `f128`: the aarch64 instruction), and compiler_rt's `fmaf` on `f32` before and from Zig 0.17.1,
  which rounds the sum twice.
* `fmaRt_f32_of_not_finite`: on a NaN or infinite operand all three give one result.
* `fmaRoutes_f32`: a `@mulAdd` on `f32` that a build may compute by either (`Float.fmaRoutes`) has a
  value exactly where `fmaf` gives the result of the single rounding.
-/

namespace Zig

variable {fmt : FloatFmt}

/-- `r` is a faithful rounding of `q`: every float at most `q` is at most `r`, and every float at
least `q` is at least `r`. -/
structure Float.Faithful (q : Rat) (r : Float fmt) : Prop where
  ge : ∀ (c : Float fmt) v, c.toRat? = some v → v ≤ q → Float.le c r = true
  le : ∀ (c : Float fmt) v, c.toRat? = some v → q ≤ v → Float.le r c = true

/-- **Two faithful roundings of one value are equal or neighbours**: no float lies strictly between
them. -/
theorem Float.Faithful.adjacent {q : Rat} {r r' : Float fmt} (h : Float.Faithful q r)
    (h' : Float.Faithful q r') {c : Float fmt} {v : Rat} (hc : c.toRat? = some v) :
    Float.le r c = true ∧ Float.le r' c = true ∨ Float.le c r = true ∧ Float.le c r' = true := by
  rcases Rat.le_total (a := v) (b := q) with hv | hv
  · exact .inr ⟨h.ge c v hc hv, h'.ge c v hc hv⟩
  · exact .inl ⟨h.le c v hc hv, h'.le c v hc hv⟩

/-! ## One rounding -/

/-- `finalizeRounded` overflows: its exponent, after the carry, passes `emax`. -/
private def Overflows (fmt : FloatFmt) (M e0 : Int) : Prop :=
  fmt.emax < (if M = (2 : Int) ^ fmt.prec then e0 + 1 else e0) + (fmt.prec - 1 : Int)

private theorem finalizeRounded_cases (fmt : FloatFmt) (s : Bool) {M e0 : Int}
    (hM : M ≤ 2 ^ fmt.prec) (he_lo : fmt.emin - fmt.fracBits ≤ e0)
    (hnorm : 2 ^ fmt.fracBits ≤ M ∨ e0 = fmt.emin - fmt.fracBits) :
    (Overflows fmt M e0 → Float.finalizeRounded fmt s M e0 = Float.inf s) ∧
      (¬ Overflows fmt M e0 → ∃ r, (Float.finalizeRounded fmt s M e0).toRat? = some r) := by
  have hcast : (((2 ^ fmt.prec : Nat)) : Int) = (2 : Int) ^ fmt.prec := by push_cast; rfl
  have hcastf : (((2 ^ fmt.fracBits : Nat)) : Int) = (2 : Int) ^ fmt.fracBits := by push_cast; rfl
  have hp : (2 : Nat) ^ fmt.prec = 2 ^ fmt.fracBits * 2 ^ 1 := by rw [← Nat.pow_add]; rfl
  have hpf : fmt.prec - 1 = fmt.fracBits := by simp only [FloatFmt.prec]; omega
  unfold Overflows Float.finalizeRounded
  by_cases hc : M = (2 : Int) ^ fmt.prec
  · rw [ite_eq_left hc, ite_eq_left hc]
    simp only []
    refine ⟨fun h => ite_eq_left (by omega), fun h => ?_⟩
    rw [ite_eq_right (by omega), hpf]
    have hcl := classify_encodeFinite fmt s (m := 2 ^ fmt.fracBits) (e := e0 + 1)
      (Nat.two_pow_pos _) (by rw [hp]; have := Nat.two_pow_pos fmt.fracBits; omega)
      (by omega) (by omega) (Or.inl (Nat.le_refl _))
    exact ⟨_, by unfold Float.toRat?; rw [hcl]⟩
  · rw [ite_eq_right hc, ite_eq_right hc]
    simp only []
    refine ⟨fun h => ite_eq_left (by omega), fun h => ?_⟩
    rw [ite_eq_right (by omega)]
    by_cases hM0' : M.toNat = 0
    · rw [hM0']
      unfold Float.encodeFinite
      rw [ite_eq_left rfl]
      exact ⟨_, by unfold Float.toRat?; rw [classify_zero]⟩
    · have hcl := classify_encodeFinite fmt s (m := M.toNat) (e := e0)
        (by omega) (by rw [← hcast] at hM hc; omega) he_lo (by omega)
        (by rw [← hcastf] at hnorm; omega)
      exact ⟨_, by unfold Float.toRat?; rw [hcl]⟩

private theorem num_pos {q : Rat} (hq : 0 < q) : 0 < q.num.toNat := by
  have h1 : 0 ≤ q.num := Rat.num_nonneg.mpr (Rat.le_of_lt hq)
  have h2 : q.num ≠ 0 := fun h => by
    have := Rat.num_eq_zero.mp h; subst this; exact absurd hq (Rat.lt_irrefl)
  omega

/-- A positive value rounds to a finite float or to the infinity of its sign. -/
private theorem round_cases (fmt : FloatFmt) (s : Bool) {q : Rat} (hq : 0 < q) :
    (Overflows fmt (roundMant fmt q.num.toNat q.den) (roundExp fmt q.num.toNat q.den) →
      Float.roundRat fmt s q = Float.inf s) ∧
    (¬ Overflows fmt (roundMant fmt q.num.toNat q.den) (roundExp fmt q.num.toNat q.den) →
      ∃ r, (Float.roundRat fmt s q).toRat? = some r) := by
  have h0 : q ≠ 0 := fun h => by subst h; exact absurd hq Rat.lt_irrefl
  have h := finalizeRounded_cases fmt s (roundMant_le fmt (num_pos hq) q.den_pos)
    (roundExp_lo fmt _ _) (roundMant_norm fmt (num_pos hq) q.den_pos)
  rw [roundRat_eq_finalize fmt s h0, Rat.abs_of_nonneg (Rat.le_of_lt hq)]
  exact h

/-- A smaller value overflows only if the larger one does. -/
private theorem Overflows.mono {q1 q2 : Rat} (h0 : 0 < q1) (h12 : q1 ≤ q2)
    (h : Overflows fmt (roundMant fmt q1.num.toNat q1.den) (roundExp fmt q1.num.toNat q1.den)) :
    Overflows fmt (roundMant fmt q2.num.toNat q2.den) (roundExp fmt q2.num.toNat q2.den) := by
  have h0' : 0 < q2 := Std.lt_of_lt_of_le h0 h12
  have hn1 := num_pos h0
  have hn2 := num_pos h0'
  have hd1 := q1.den_pos
  have hd2 := q2.den_pos
  have hnd : q1.num.toNat * q2.den ≤ q2.num.toNat * q1.den := by
    have h1 := (Rat.le_iff q1 q2).mp h12
    have : ((q1.num.toNat * q2.den : Nat) : Int) ≤ ((q2.num.toNat * q1.den : Nat) : Int) := by
      push_cast
      rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]; exact h1
    exact_mod_cast this
  generalize q1.num.toNat = n1 at *
  generalize q2.num.toNat = n2 at *
  generalize q1.den = d1 at *
  generalize q2.den = d2 at *
  have hL := ilog2_mono hn1 hd1 hn2 hd2 hnd
  have he : roundExp fmt n1 d1 ≤ roundExp fmt n2 d2 := by unfold roundExp; omega
  have hM2 := roundMant_le fmt hn2 hd2
  have hM : roundExp fmt n1 d1 = roundExp fmt n2 d2 → roundMant fmt n1 d1 ≤ roundMant fmt n2 d2 := by
    intro heq
    unfold roundMant
    simp only []
    rw [heq]
    generalize roundExp fmt n2 d2 = E
    apply roundQuot_mono (Nat.mul_pos hd1 (Nat.two_pow_pos _)) (Nat.mul_pos hd2 (Nat.two_pow_pos _))
    calc n1 * 2 ^ (-E).toNat * (d2 * 2 ^ E.toNat) = n1 * d2 * (2 ^ (-E).toNat * 2 ^ E.toNat) := by
          ac_rfl
      _ ≤ n2 * d1 * (2 ^ (-E).toNat * 2 ^ E.toNat) := Nat.mul_le_mul_right _ hnd
      _ = n2 * 2 ^ (-E).toNat * (d1 * 2 ^ E.toNat) := by ac_rfl
  unfold Overflows at h ⊢
  generalize (2 : Int) ^ fmt.prec = P at *
  split at h <;> split <;> omega

private theorem finiteToRat_true (m : Nat) (e : Int) :
    finiteToRat true m e = -finiteToRat false m e := by unfold finiteToRat; simp

private theorem toRat?_inf (s : Bool) : (Float.inf s : Float fmt).toRat? = none := by
  cases fmt <;> cases s <;> decide

/-- The sign flag only negates a finite result. -/
private theorem roundRat_true {q r : Rat} (hq : 0 < q)
    (h : (Float.roundRat fmt false q).toRat? = some r) :
    (Float.roundRat fmt true q).toRat? = some (-r) := by
  have h0 : q ≠ 0 := fun h => by subst h; exact absurd hq Rat.lt_irrefl
  obtain ⟨r', hr'⟩ := (round_cases fmt true hq).2 fun ho => by
    rw [(round_cases fmt false hq).1 ho] at h
    rw [toRat?_inf] at h; cases h
  rw [hr', roundRat_toRat_value fmt true h0 hr', roundRat_toRat_value fmt false h0 h, finiteToRat_true]

private theorem roundRat_neg (s : Bool) (q : Rat) : Float.roundRat fmt s (-q) = Float.roundRat fmt s q := by
  unfold Float.roundRat; rw [Rat.abs_neg]

/-- The value of a float is representable. -/
private theorem representable {c : Float fmt} {v : Rat} (hc : c.toRat? = some v) (hv : 0 < v) :
    (Float.roundRat fmt false v).toRat? = some v := by
  obtain ⟨s, m, e, hcl, rfl⟩ := exists_finite_of_toRat? hc
  obtain ⟨rfl, hm⟩ := finiteToRat_sign_of_pos rfl hv
  rw [(roundRat_toRat_of_classify hcl hm false).1, hc]

private theorem representable_neg {c : Float fmt} {v : Rat} (hc : c.toRat? = some v) (hv : v < 0) :
    (Float.roundRat fmt false (-v)).toRat? = some (-v) := by
  obtain ⟨s, m, e, hcl, rfl⟩ := exists_finite_of_toRat? hc
  have hm : m ≠ 0 := fun h => by subst h; rw [finiteToRat_zero] at hv; exact absurd hv Rat.lt_irrefl
  obtain ⟨he_lo, he_hi, -⟩ := classify_finite_range hcl
  have hs : s = true := by simpa using (finiteToRat_lt_zero_iff s hm e).mp hv
  subst hs
  rw [finiteToRat_true, Rat.neg_neg]
  exact roundRat_finiteToRat_toRat fmt false false (Nat.pos_of_ne_zero hm) (classify_mantissa_lt hcl)
    he_lo he_hi

/-- At most a representable value: a finite result, at most it. -/
private theorem round_le {q v : Rat} (hq : 0 < q) (hqv : q ≤ v)
    (hv : (Float.roundRat fmt false v).toRat? = some v) :
    ∃ r, (Float.roundRat fmt false q).toRat? = some r ∧ r ≤ v := by
  obtain ⟨r, hr⟩ := (round_cases fmt false hq).2 fun ho => by
    rw [(round_cases fmt false (Std.lt_of_lt_of_le hq hqv)).1 (ho.mono hq hqv)] at hv
    rw [toRat?_inf] at hv; cases hv
  exact ⟨r, hr, roundRat_mono fmt (Rat.le_of_lt hq) hqv hr hv⟩

private theorem le_inf {c : Float fmt} {v : Rat} (hc : c.toRat? = some v) :
    Float.le c (Float.inf false) = true ∧ Float.le (Float.inf true) c = true := by
  obtain ⟨s, m, e, hcl, -⟩ := exists_finite_of_toRat? hc
  have h1 : (Float.inf false : Float fmt).classify = .inf false := by cases fmt <;> decide
  have h2 : (Float.inf true : Float fmt).classify = .inf true := by cases fmt <;> decide
  constructor <;> simp [Float.le, Float.lt, Float.eq, hcl, h1, h2]

/-- **One rounding is faithful**, with the sign flag of the exact value (any flag at zero). -/
theorem roundRat_faithful {neg : Bool} {q : Rat} (hneg : q ≠ 0 → neg = decide (q < 0)) :
    Float.Faithful q (Float.roundRat fmt neg q) := by
  by_cases h0 : q = 0
  · subst h0
    have hz : (Float.roundRat fmt neg 0).toRat? = some 0 := by
      simp [Float.toRat?, classify_zero, finiteToRat_zero]
    exact ⟨fun c v hc hv => by rw [le_of_toRat hc hz]; exact decide_eq_true hv,
      fun c v hc hv => by rw [le_of_toRat hz hc]; exact decide_eq_true hv⟩
  rw [hneg h0]
  rcases Rat.le_total (a := 0) (b := q) with hq | hq
  · have hpos : 0 < q := Rat.lt_of_le_of_ne hq (Ne.symm h0)
    rw [decide_eq_false (Rat.not_lt.mpr hq)]
    constructor
    · intro c v hc hv
      by_cases ho : Overflows fmt (roundMant fmt q.num.toNat q.den) (roundExp fmt q.num.toNat q.den)
      · rw [(round_cases fmt false hpos).1 ho]; exact (le_inf hc).1
      obtain ⟨r, hr⟩ := (round_cases fmt false hpos).2 ho
      rw [le_of_toRat hc hr]
      apply decide_eq_true
      by_cases hv0 : 0 < v
      · exact roundRat_mono fmt (Rat.le_of_lt hv0) hv (representable hc hv0) hr
      · refine Rat.le_trans (Rat.not_lt.mp hv0) ?_
        rw [roundRat_toRat_value fmt false h0 hr]; exact finiteToRat_nonneg _ _
    · intro c v hc hv
      obtain ⟨r, hr, hle⟩ := round_le hpos hv (representable hc (Std.lt_of_lt_of_le hpos hv))
      rw [le_of_toRat hr hc]; exact decide_eq_true hle
  · have hq' : q < 0 := Rat.lt_of_le_of_ne hq h0
    have hpos : 0 < -q := by grind
    rw [decide_eq_true hq', ← roundRat_neg]
    constructor
    · intro c v hc hv
      obtain ⟨r, hr, hle⟩ := round_le hpos (show -q ≤ -v by grind) (representable_neg hc (by grind))
      rw [le_of_toRat hc (roundRat_true hpos hr)]; exact decide_eq_true (by grind)
    · intro c v hc hv
      by_cases ho : Overflows fmt (roundMant fmt (-q).num.toNat (-q).den)
          (roundExp fmt (-q).num.toNat (-q).den)
      · rw [(round_cases fmt true hpos).1 ho]; exact (le_inf hc).2
      obtain ⟨r, hr⟩ := (round_cases fmt false hpos).2 ho
      rw [le_of_toRat (roundRat_true hpos hr) hc]
      apply decide_eq_true
      by_cases hv0 : v < 0
      · have := roundRat_mono fmt (q1 := -v) (q2 := -q) (by grind) (by grind) (representable_neg hc hv0) hr
        grind
      · have : 0 ≤ r := by
          rw [roundRat_toRat_value fmt false (fun h => absurd hpos (by rw [h]; exact Rat.lt_irrefl)) hr]
          exact finiteToRat_nonneg _ _
        grind

private theorem sign_eq {s : Bool} {m : Nat} {e : Int} (h : finiteToRat s m e ≠ 0) :
    s = decide (finiteToRat s m e < 0) := by
  have hm : m ≠ 0 := fun hm => h (by rw [hm, finiteToRat_zero])
  have := finiteToRat_lt_zero_iff s hm e
  cases s <;> simp_all

/-- **A second rounding, to a narrower format, stays faithful** to a value that the first result `x`
is on no other side of than any float of the narrower format. -/
theorem conv_faithful {fmt2 : FloatFmt} {x : Float fmt} {q w : Rat} (hx : x.toRat? = some w)
    (hge : ∀ (c : Float fmt2) v, c.toRat? = some v → v ≤ q → v ≤ w)
    (hle : ∀ (c : Float fmt2) v, c.toRat? = some v → q ≤ v → w ≤ v) :
    Float.Faithful q (Float.conv fmt2 x) := by
  obtain ⟨s, m, e, hc, rfl⟩ := exists_finite_of_toRat? hx
  have h : Float.Faithful (finiteToRat s m e) (Float.conv fmt2 x) := by
    unfold Float.conv; rw [hc]; exact roundRat_faithful sign_eq
  exact ⟨fun c v hc hv => h.ge c v hc (hge c v hc hv), fun c v hc hv => h.le c v hc (hle c v hc hv)⟩

/-! ## `@mulAdd` -/

private theorem fma_sum_faithful {sa sb sc : Bool} {ma mb mc : Nat} {q : Rat} :
    Float.Faithful q (Float.roundRat fmt
      (if q = 0 then ((sa != sb) && (ma == 0 || mb == 0)) && (sc && mc == 0) else decide (q < 0)) q) :=
  roundRat_faithful fun h => by simp only [h, ↓reduceIte]

/-- **`@mulAdd` with one rounding** (`f32`, `f64`, `f128`) is faithful to `a·b + c`. -/
theorem fma_faithful (h16 : fmt ≠ .f16) (h80 : fmt ≠ .f80) {x y z : Float fmt} {a b c : Rat}
    (hx : x.toRat? = some a) (hy : y.toRat? = some b) (hz : z.toRat? = some c) :
    Float.Faithful (a * b + c) (Float.fma x y z) := by
  obtain ⟨sa, ma, ea, hxc, rfl⟩ := exists_finite_of_toRat? hx
  obtain ⟨sb, mb, eb, hyc, rfl⟩ := exists_finite_of_toRat? hy
  obtain ⟨sc, mc, ec, hzc, rfl⟩ := exists_finite_of_toRat? hz
  unfold Float.fma
  rw [hxc, hyc, hzc]
  simp only [dite_eq_right h16, dite_eq_right h80]
  exact fma_sum_faithful

private theorem f32_widen {c : Float .f32} {v : Rat} (h : c.toRat? = some v) :
    (Float.conv .f64 c).toRat? = some v :=
  conv_toRat_of_wider (by decide) (by decide) (by decide) h

private theorem finiteToRat_mul (sa sb : Bool) (ma mb : Nat) (ea eb : Int) :
    finiteToRat sa ma ea * finiteToRat sb mb eb = finiteToRat (sa != sb) (ma * mb) (ea + eb) := by
  have h : finiteToRat false ma ea * finiteToRat false mb eb = finiteToRat false (ma * mb) (ea + eb) := by
    rw [finiteToRat_false_eq_zpow, finiteToRat_false_eq_zpow, finiteToRat_false_eq_zpow,
      Rat.zpow_add (by decide), Rat.natCast_mul]
    grind
  cases sa <;> cases sb <;> simp only [finiteToRat_true, bne_self_eq_false, Bool.true_bne, Bool.false_bne,
    Bool.not_false, ← h] <;> grind

/-- The product of two `f32`s is exact in `f64`. -/
private theorem mul_exact {x y : Float .f32} {a b : Rat} (hx : x.toRat? = some a) (hy : y.toRat? = some b) :
    (Float.mul (Float.conv .f64 x) (Float.conv .f64 y)).toRat? = some (a * b) := by
  obtain ⟨sa, ma, ea, hxc, ha⟩ := exists_finite_of_toRat? (f32_widen hx)
  obtain ⟨sb, mb, eb, hyc, hb⟩ := exists_finite_of_toRat? (f32_widen hy)
  obtain ⟨sa', ma', ea', hxc', ha'⟩ := exists_finite_of_toRat? hx
  obtain ⟨sb', mb', eb', hyc', hb'⟩ := exists_finite_of_toRat? hy
  rw [mul_of_finite hxc hyc, ha, hb]
  by_cases h0 : a * b = 0
  · rw [h0]; simp [Float.toRat?, classify_zero, finiteToRat_zero]
  have hma := classify_mantissa_lt hxc'
  have hmb := classify_mantissa_lt hyc'
  obtain ⟨la, ua, -⟩ := classify_finite_range hxc'
  obtain ⟨lb, ub, -⟩ := classify_finite_range hyc'
  simp only [FloatFmt.emin, FloatFmt.emax, FloatFmt.prec, FloatFmt.bias, FloatFmt.fracBits,
    FloatFmt.expBits] at hma hmb la ua lb ub
  have hprod : a * b = finiteToRat (sa' != sb') (ma' * mb') (ea' + eb') := by
    rw [← ha', ← hb', finiteToRat_mul]
  have hm0 : ma' * mb' ≠ 0 := fun h => h0 (by rw [hprod, h, finiteToRat_zero])
  have hlt : ma' * mb' < 2 ^ 48 := Nat.lt_of_lt_of_le (Nat.mul_lt_mul'' hma hmb) (by decide)
  have hs : (sa != sb) = (sa' != sb') := by
    have h1 : (sa != sb) = decide (a * b < 0) := by
      have := sign_eq (s := sa != sb) (m := ma * mb) (e := ea + eb) (by
        rw [← finiteToRat_mul, ha, hb]; exact h0)
      rwa [← finiteToRat_mul, ha, hb] at this
    have h2 : (sa' != sb') = decide (a * b < 0) := by
      have := sign_eq (s := sa' != sb') (m := ma' * mb') (e := ea' + eb') (by rw [← hprod]; exact h0)
      rwa [← hprod] at this
    rw [h1, h2]
  rw [hs, hprod]
  refine roundRat_finiteToRat_toRat .f64 _ _ (Nat.pos_of_ne_zero hm0)
    (Nat.lt_of_lt_of_le hlt (by decide)) ?_ ?_ <;>
    simp only [FloatFmt.emin, FloatFmt.emax, FloatFmt.prec, FloatFmt.bias, FloatFmt.fracBits,
      FloatFmt.expBits] <;> omega

/-- An `f32` has magnitude below `2 ^ 128`. -/
private theorem f32_abs_lt {x : Float .f32} {a : Rat} (hx : x.toRat? = some a) :
    -(2 : Rat) ^ (128 : Int) ≤ a ∧ a ≤ (2 : Rat) ^ (128 : Int) := by
  obtain ⟨s, m, e, hc, rfl⟩ := exists_finite_of_toRat? hx
  have hm := classify_mantissa_lt hc
  obtain ⟨-, he, -⟩ := classify_finite_range hc
  have h : finiteToRat false m e ≤ (2 : Rat) ^ (128 : Int) := by
    have e1 : (2 : Rat) ^ (128 : Int) = finiteToRat false (2 ^ 24) 104 := by decide +kernel
    rw [e1]
    apply finiteToRat_false_le
    simp only [FloatFmt.emax, FloatFmt.prec, FloatFmt.bias, FloatFmt.fracBits, FloatFmt.expBits] at he hm
    refine Nat.mul_le_mul (Nat.le_of_lt hm) (Nat.pow_le_pow_right (by decide) (by omega))
  have h0 := finiteToRat_nonneg m e
  cases s
  · constructor <;> grind
  · rw [finiteToRat_true]; constructor <;> grind

/-- `fmaf`'s `f64` sum: finite, and a faithful rounding of `a·b + c`. -/
private theorem fmaf_sum {x y z : Float .f32} {a b c : Rat} (hx : x.toRat? = some a)
    (hy : y.toRat? = some b) (hz : z.toRat? = some c) :
    ∃ w, (Float.add (Float.mul (Float.conv .f64 x) (Float.conv .f64 y)) (Float.conv .f64 z)).toRat? = some w ∧
      (∀ (d : Float .f32) v, d.toRat? = some v → v ≤ a * b + c → v ≤ w) ∧
      ∀ (d : Float .f32) v, d.toRat? = some v → a * b + c ≤ v → w ≤ v := by
  have hp := mul_exact hx hy
  have hz' := f32_widen hz
  have hab := mul_abs_le (f32_abs_lt hx) (f32_abs_lt hy)
  have hcb := f32_abs_lt hz
  obtain ⟨w, hw, -⟩ := add_error hp hz'
    (A := (2 : Rat) ^ (128 : Int) * (2 : Rat) ^ (128 : Int) + (2 : Rat) ^ (128 : Int))
    (by grind) (by grind) (by decide +kernel)
  obtain ⟨sp, mp, ep, hpc, hpv⟩ := exists_finite_of_toRat? hp
  obtain ⟨sc, mc, ec, hzc, hcv⟩ := exists_finite_of_toRat? hz'
  have hf : Float.Faithful (a * b + c)
      (Float.add (Float.mul (Float.conv .f64 x) (Float.conv .f64 y)) (Float.conv .f64 z)) := by
    unfold Float.add
    rw [hpc, hzc]
    simp only [hpv, hcv]
    exact roundRat_faithful fun h => by simp only [h, ↓reduceIte]
  refine ⟨w, hw, fun d v hd hv => ?_, fun d v hd hv => ?_⟩
  · have := hf.ge _ v (f32_widen hd) hv
    rw [le_of_toRat (f32_widen hd) hw] at this; exact of_decide_eq_true this
  · have := hf.le _ v (f32_widen hd) hv
    rw [le_of_toRat hw (f32_widen hd)] at this; exact of_decide_eq_true this

/-- **compiler_rt's `fmaf` before Zig 0.17.1** rounds the sum to `f64` and then to `f32`, and is
faithful. -/
theorem fmaRt_faithful_f32 {x y z : Float .f32} {a b c : Rat} (hx : x.toRat? = some a)
    (hy : y.toRat? = some b) (hz : z.toRat? = some c) :
    Float.Faithful (a * b + c) (Float.fmaRt x y z) := by
  obtain ⟨w, hw, h1, h2⟩ := fmaf_sum hx hy hz
  exact (rfl : Float.fmaRt x y z = _) ▸ conv_faithful hw h1 h2

/-! ### Zig 0.17.1's correction

When the `f64` sum is an `f32` midpoint it is moved by one `f64` ulp. Every `f32` is at least one
`f64` ulp away from an `f32` midpoint (`midpoint_gap`), so the moved sum is on the same side of every
`f32`. -/

/-- The value `±A · 2 ^ e` by its signed mantissa. -/
private theorem finiteToRat_le_iff {s s' : Bool} {A A' : Nat} {e : Int} :
    finiteToRat s A e ≤ finiteToRat s' A' e ↔
      (if s then -(A : Int) else A) ≤ (if s' then -(A' : Int) else A') := by
  have hv : ∀ (s : Bool) (A : Nat), finiteToRat s A e =
      ((if s then -(A : Int) else A : Int) : Rat) * (2 : Rat) ^ e := by
    intro s A
    cases s
    · simp [finiteToRat_false_eq_zpow, Rat.intCast_natCast]
    · simp [finiteToRat_true, finiteToRat_false_eq_zpow, Rat.neg_mul, Rat.intCast_natCast]
  have hp : (0 : Rat) < (2 : Rat) ^ e := Rat.zpow_pos (by decide)
  rw [hv, hv]
  constructor
  · intro h; exact Rat.intCast_le_intCast.mp (Rat.le_of_mul_le_mul_right h hp)
  · intro h; exact Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr h) (Rat.le_of_lt hp)

/-- In units of `2 ^ -1074`: an `f32` `m · 2 ^ K` and an `f64` `M · 2 ^ T` whose low 29 bits are
`2 ^ 28` are at least one `f64` ulp `2 ^ T` apart. -/
private theorem midpoint_gap {m K M T : Nat} (hm : m < 2 ^ 24) (hK : 925 ≤ K) (hM : M % 2 ^ 29 = 2 ^ 28)
    (hT : T = 0 ∨ 2 ^ 52 ≤ M) : m * 2 ^ K + 2 ^ T ≤ M * 2 ^ T ∨ M * 2 ^ T + 2 ^ T ≤ m * 2 ^ K := by
  by_cases h : T + 29 ≤ K
  · have e : m * 2 ^ K = m * 2 ^ (K - T - 29) * 2 ^ 29 * 2 ^ T := by
      rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]; congr 2; omega
    rw [e]
    generalize m * 2 ^ (K - T - 29) = j
    rcases (by omega : j * 2 ^ 29 + 1 ≤ M ∨ M + 1 ≤ j * 2 ^ 29) with h' | h'
    · left; have := Nat.mul_le_mul_right (2 ^ T) h'; rwa [Nat.add_mul, Nat.one_mul] at this
    · right; have := Nat.mul_le_mul_right (2 ^ T) h'; rwa [Nat.add_mul, Nat.one_mul] at this
  · left
    have h1 : m * 2 ^ K ≤ 2 ^ 52 * 2 ^ T := by
      refine Nat.le_trans (Nat.mul_le_mul (Nat.le_of_lt hm)
        (Nat.pow_le_pow_right (by decide) (by omega : K ≤ 28 + T))) ?_
      rw [Nat.pow_add, ← Nat.mul_assoc]; exact Nat.le_refl _
    have h2 := Nat.mul_le_mul_right (2 ^ T) (show 2 ^ 52 + 1 ≤ M by omega)
    rw [Nat.add_mul, Nat.one_mul] at h2
    omega

private theorem classify_f64 (x : Float .f64) : x.classify =
    if x.bits.toNat / 2 ^ 52 % 2 ^ 11 = 2 ^ 11 - 1 then
      if x.bits.toNat % 2 ^ 52 = 0 then .inf x.bits.msb else .nan
    else if x.bits.toNat / 2 ^ 52 % 2 ^ 11 = 0 then .finite x.bits.msb (x.bits.toNat % 2 ^ 52) (-1074)
    else .finite x.bits.msb (2 ^ 52 + x.bits.toNat % 2 ^ 52)
      (((x.bits.toNat / 2 ^ 52 % 2 ^ 11 : Nat) : Int) - 1075) := by
  have e : ∀ n : Nat, (n : Int) - 1023 - 52 = n - 1075 := by omega
  simp only [Float.classify, FloatFmt.expBits, FloatFmt.fracBits, FloatFmt.bias, FloatFmt.emin,
    Nat.shiftRight_eq_div_pow, Nat.reducePow, Nat.reduceSub, Nat.reduceAdd,
    Int.cast_ofNat_Int, Int.reduceSub, e]
  rfl

/-- The value of a finite `f64` from its bits, in units of `2 ^ -1074`. -/
private theorem toRat?_f64 {u : Nat} (hu : u < 2 ^ 64)
    (he : u / 2 ^ 52 % 2 ^ 11 ≠ 2 ^ 11 - 1) :
    (⟨.ofNat _ u⟩ : Float .f64).toRat? = some (finiteToRat (decide (2 ^ 63 ≤ u))
      ((if u / 2 ^ 52 % 2 ^ 11 = 0 then u % 2 ^ 52 else 2 ^ 52 + u % 2 ^ 52) *
        2 ^ (u / 2 ^ 52 % 2 ^ 11 - 1)) (-1074)) := by
  have hn : (BitVec.ofNat FloatFmt.f64.width u).toNat = u := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hu
  have hs : (BitVec.ofNat FloatFmt.f64.width u).msb = decide (2 ^ 63 ≤ u) := by
    rw [BitVec.msb_eq_decide, hn]; rfl
  unfold Float.toRat?
  rw [classify_f64]
  simp only [hn, hs, ite_eq_right he]
  by_cases h0 : u / 2 ^ 52 % 2 ^ 11 = 0
  · simp only [h0, ↓reduceIte, Nat.zero_sub, Nat.pow_zero, Nat.mul_one]
  · simp only [ite_eq_right h0]
    have := finiteToRat_mul_pow (decide (2 ^ 63 ≤ u)) (2 ^ 52 + u % 2 ^ 52)
      (u / 2 ^ 52 % 2 ^ 11 - 1) (((u / 2 ^ 52 % 2 ^ 11 : Nat) : Int) - 1075)
    rw [show (((u / 2 ^ 52 % 2 ^ 11 : Nat) : Int) - 1075) - ((u / 2 ^ 52 % 2 ^ 11 - 1 : Nat) : Int) = -1074
      by omega] at this
    rw [this]

/-- An `f64` on an `f32` midpoint, moved by one ulp either way, is finite and on the same side of
every `f32`. -/
private theorem midpoint_move {x : Float .f64} {w : Rat} (hx : x.toRat? = some w)
    (hmid : x.bits.toNat % 2 ^ 29 = 2 ^ 28) {u' : Nat}
    (hu' : u' = x.bits.toNat + 1 ∨ u' = x.bits.toNat - 1) :
    ∃ w', (⟨.ofNat _ u'⟩ : Float .f64).toRat? = some w' ∧
      ∀ (d : Float .f32) v, d.toRat? = some v → (v ≤ w → v ≤ w') ∧ (w ≤ v → w' ≤ v) := by
  have hu : x.bits.toNat < 2 ^ 64 := x.bits.isLt
  have he : x.bits.toNat / 2 ^ 52 % 2 ^ 11 ≠ 2 ^ 11 - 1 := by
    intro h
    unfold Float.toRat? at hx
    rw [classify_f64, ite_eq_left h] at hx
    by_cases hf : x.bits.toNat % 2 ^ 52 = 0 <;> simp [hf] at hx
  have ex : (⟨.ofNat _ x.bits.toNat⟩ : Float .f64) = x := by
    show (⟨BitVec.ofNat _ x.bits.toNat⟩ : Float .f64) = x
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have h1 := toRat?_f64 hu he
  rw [ex, hx] at h1
  injection h1 with h1
  generalize x.bits.toNat = u at *
  have hE : u' / 2 ^ 52 % 2 ^ 11 = u / 2 ^ 52 % 2 ^ 11 := by omega
  have hS : decide (2 ^ 63 ≤ u') = decide (2 ^ 63 ≤ u) := by
    apply decide_eq_decide.mpr; omega
  refine ⟨_, toRat?_f64 (by omega) (by rw [hE]; exact he), fun d v hd => ?_⟩
  obtain ⟨sd, m, k, hdc, rfl⟩ := exists_finite_of_toRat? hd
  have hm := classify_mantissa_lt hdc
  obtain ⟨hk, -, -⟩ := classify_finite_range hdc
  simp only [FloatFmt.emin, FloatFmt.prec, FloatFmt.bias, FloatFmt.fracBits, FloatFmt.expBits] at hm hk
  have hd' := finiteToRat_mul_pow sd m (k + 1074).toNat k
  rw [show k - (((k + 1074).toNat : Nat) : Int) = -1074 by omega] at hd'
  rw [h1, ← hd', hE, hS, finiteToRat_le_iff, finiteToRat_le_iff, finiteToRat_le_iff, finiteToRat_le_iff]
  have hg := midpoint_gap (m := m) (K := (k + 1074).toNat)
    (M := if u / 2 ^ 52 % 2 ^ 11 = 0 then u % 2 ^ 52 else 2 ^ 52 + u % 2 ^ 52)
    (T := u / 2 ^ 52 % 2 ^ 11 - 1) hm (by omega) (by split <;> omega) (by split <;> omega)
  have hM : (if u / 2 ^ 52 % 2 ^ 11 = 0 then u' % 2 ^ 52 else 2 ^ 52 + u' % 2 ^ 52) =
        (if u / 2 ^ 52 % 2 ^ 11 = 0 then u % 2 ^ 52 else 2 ^ 52 + u % 2 ^ 52) + 1 ∨
      (if u / 2 ^ 52 % 2 ^ 11 = 0 then u' % 2 ^ 52 else 2 ^ 52 + u' % 2 ^ 52) + 1 =
        (if u / 2 ^ 52 % 2 ^ 11 = 0 then u % 2 ^ 52 else 2 ^ 52 + u % 2 ^ 52) := by
    split <;> omega
  generalize (if u / 2 ^ 52 % 2 ^ 11 = 0 then u' % 2 ^ 52 else 2 ^ 52 + u' % 2 ^ 52) = M' at *
  generalize (if u / 2 ^ 52 % 2 ^ 11 = 0 then u % 2 ^ 52 else 2 ^ 52 + u % 2 ^ 52) = M at *
  generalize u / 2 ^ 52 % 2 ^ 11 - 1 = T at *
  have hV : M' * 2 ^ T = M * 2 ^ T + 2 ^ T ∨ M' * 2 ^ T + 2 ^ T = M * 2 ^ T := by
    rcases hM with h | h
    · left; rw [h, Nat.add_mul, Nat.one_mul]
    · right; rw [← h, Nat.add_mul, Nat.one_mul]
  generalize m * 2 ^ (k + 1074).toNat = C at *
  generalize M' * 2 ^ T = V' at *
  generalize M * 2 ^ T = V at *
  generalize 2 ^ T = X at *
  cases sd <;> cases decide (2 ^ 63 ≤ u) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    constructor <;> intro h <;> omega

/-- `Float.fmaRt017` on `f32`: the `f64` sum rounded to `f32`, or, when the sum's low 29 bits are
`2 ^ 28` (an `f32` midpoint), possibly the sum moved by one `f64` ulp first. -/
theorem Float.fmaRt017_f32 (x y z : Float .f32) {s : Float .f64}
    (hs : Float.add (Float.mul (Float.conv .f64 x) (Float.conv .f64 y)) (Float.conv .f64 z) = s) :
    Float.fmaRt017 x y z = Float.conv .f32 s ∨
      (s.bits.toNat % 2 ^ 29 = 2 ^ 28 ∧ ∃ u', (u' = s.bits.toNat + 1 ∨ u' = s.bits.toNat - 1) ∧
        Float.fmaRt017 x y z = Float.conv .f32 (⟨.ofNat _ u'⟩ : Float .f64)) := by
  show fmaf true x y z = _ ∨ _ ∧ ∃ u', _ ∧ fmaf true x y z = _
  unfold fmaf
  simp only [hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split
  · exact .inl rfl
  · rename_i hc
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hc
    have hb : ∀ (c : Bool) (n : Nat), (if c then n + 1 else n - 1) = n + 1 ∨ (if c then n + 1 else n - 1) = n - 1 :=
      fun c n => by cases c <;> simp
    exact .inr ⟨hc.1.1, _, hb _ _, rfl⟩

/-- **compiler_rt's `fmaf` from Zig 0.17.1** corrects the sum at an `f32` midpoint, and is
faithful. -/
theorem fmaRt017_faithful_f32 {x y z : Float .f32} {a b c : Rat} (hx : x.toRat? = some a)
    (hy : y.toRat? = some b) (hz : z.toRat? = some c) :
    Float.Faithful (a * b + c) (Float.fmaRt017 x y z) := by
  obtain ⟨w, hw, h1, h2⟩ := fmaf_sum hx hy hz
  rcases Float.fmaRt017_f32 x y z rfl with e | ⟨hm, u', hu', e⟩ <;> rw [e]
  · exact conv_faithful hw h1 h2
  · obtain ⟨w', hw', hs⟩ := midpoint_move hw hm hu'
    exact conv_faithful hw' (fun d v hd hv => (hs d v hd).1 (h1 d v hd hv))
      fun d v hd hv => (hs d v hd).2 (h2 d v hd hv)

/-! ## NaN and infinite operands -/

private theorem classify_nan : (Float.nan : Float fmt).classify = .nan := by cases fmt <;> decide

private theorem classify_inf (s : Bool) : (Float.inf s : Float fmt).classify = .inf s := by
  cases fmt <;> cases s <;> decide

/-- `c'` is the class of the `f64` extension of an `f32` value of class `c`. -/
private def Widened : FloatClass → FloatClass → Prop
  | .nan, c' => c' = .nan
  | .inf s, c' => c' = .inf s
  | .finite s m _, c' => ∃ m' e', c' = .finite s m' e' ∧ (m' = 0 ↔ m = 0)

private theorem widened (x : Float .f32) : Widened x.classify (Float.conv .f64 x).classify := by
  unfold Float.conv
  cases hc : x.classify with
  | nan => exact classify_nan
  | inf s => exact classify_inf s
  | finite s m e =>
    simp only
    by_cases hm : m = 0
    · subst hm
      rw [finiteToRat_zero, roundRat_zero]
      exact ⟨_, _, classify_zero s, by simp⟩
    · obtain ⟨lo, hi, -⟩ := classify_finite_range hc
      have hlt := classify_mantissa_lt hc
      simp only [FloatFmt.emin, FloatFmt.emax, FloatFmt.prec, FloatFmt.bias, FloatFmt.fracBits,
        FloatFmt.expBits] at lo hi hlt
      obtain ⟨m', e', h, hv⟩ := roundRat_finiteToRat_classify .f64 s s (Nat.pos_of_ne_zero hm)
        (Nat.lt_of_lt_of_le hlt (by decide)) (e := e)
        (by simp only [FloatFmt.emin, FloatFmt.bias, FloatFmt.fracBits, FloatFmt.expBits]; omega)
        (by simp only [FloatFmt.emax, FloatFmt.prec, FloatFmt.bias, FloatFmt.fracBits, FloatFmt.expBits]; omega)
      refine ⟨m', e', h, fun h0 => ?_, fun h0 => absurd h0 hm⟩
      subst h0
      rw [finiteToRat_zero] at hv
      exact absurd hv.symm (finiteToRat_ne_zero s hm e)

private theorem add_nan_left {a b : Float fmt} (h : a.classify = .nan) : Float.add a b = Float.nan := by
  simp only [Float.add, h]

private theorem add_nan_right {a b : Float fmt} (h : b.classify = .nan) : Float.add a b = Float.nan := by
  unfold Float.add; cases a.classify <;> simp only [h]

private theorem mul_nan_left {a b : Float fmt} (h : a.classify = .nan) : Float.mul a b = Float.nan := by
  simp only [Float.mul, h]

private theorem mul_nan_right {a b : Float fmt} (h : b.classify = .nan) : Float.mul a b = Float.nan := by
  unfold Float.mul; cases a.classify <;> simp only [h]

/-- The sum of an infinity and a value of the given class. -/
private def infPlus (s : Bool) : FloatClass → Float fmt
  | .nan => Float.nan
  | .inf s' => if s == s' then Float.inf s else Float.nan
  | .finite .. => Float.inf s

private theorem add_inf_left {a b : Float fmt} {s : Bool} (h : a.classify = .inf s) :
    Float.add a b = infPlus s b.classify := by
  unfold Float.add; cases b.classify <;> simp only [h, infPlus]

private theorem infPlus_widened (s : Bool) {c c' : FloatClass} (h : Widened c c') :
    ((infPlus s c' : Float .f64) = Float.nan ∧ (infPlus s c : Float .f32) = Float.nan) ∨
      ∃ t, (infPlus s c' : Float .f64) = Float.inf t ∧ (infPlus s c : Float .f32) = Float.inf t := by
  cases c with
  | nan => cases h; exact .inl ⟨rfl, rfl⟩
  | inf t =>
    cases h
    simp only [infPlus]
    split
    · exact .inr ⟨s, rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
  | finite t m e => obtain ⟨_, _, h, -⟩ := h; subst h; exact .inr ⟨s, rfl, rfl⟩

/-- When an operand is a NaN or an infinity, the `f64` product and sum give the special value that
`Float.fma` gives. -/
private theorem fmaf_special {x y z : Float .f32}
    (h : x.toRat? = none ∨ y.toRat? = none ∨ z.toRat? = none) :
    (Float.add (Float.mul (Float.conv .f64 x) (Float.conv .f64 y)) (Float.conv .f64 z) = Float.nan ∧
        Float.fma x y z = Float.nan) ∨
      ∃ s, Float.add (Float.mul (Float.conv .f64 x) (Float.conv .f64 y)) (Float.conv .f64 z) = Float.inf s ∧
        Float.fma x y z = Float.inf s := by
  have hx := widened x
  have hy := widened y
  have hz := widened z
  cases hcx : x.classify with
  | nan =>
    rw [hcx] at hx
    exact .inl ⟨add_nan_left (by rw [mul_nan_left hx]; exact classify_nan), by simp only [Float.fma, hcx]⟩
  | inf sx =>
    rw [hcx] at hx
    cases hcy : y.classify with
    | nan =>
      rw [hcy] at hy
      exact .inl ⟨add_nan_left (by rw [mul_nan_right hy]; exact classify_nan),
        by simp only [Float.fma, hcx, hcy]⟩
    | inf sy =>
      rw [hcy] at hy
      have hm : Float.mul (Float.conv .f64 x) (Float.conv .f64 y) = Float.inf (sx != sy) := by
        rw [Widened] at hx hy; simp only [Float.mul, hx, hy]
      have hf : Float.fma x y z = infPlus (sx != sy) z.classify := by
        unfold Float.fma; rw [hcx, hcy]; cases z.classify <;> rfl
      rw [hm, add_inf_left (classify_inf _), hf]
      exact infPlus_widened _ hz
    | finite sy my ey =>
      rw [hcy] at hy
      obtain ⟨my', ey', hy, h0⟩ := hy
      rw [Widened] at hx
      by_cases hm0 : my = 0
      · refine .inl ⟨add_nan_left (?_ : (Float.mul _ _).classify = _), ?_⟩
        · simp only [Float.mul, hx, hy, h0.mpr hm0, ↓reduceIte]; exact classify_nan
        · unfold Float.fma; rw [hcx, hcy]; cases z.classify <;> simp only [hm0, ↓reduceIte]
      have hm : Float.mul (Float.conv .f64 x) (Float.conv .f64 y) = Float.inf (sx != sy) := by
        simp only [Float.mul, hx, hy, mt h0.mp hm0, ↓reduceIte]
      have hf : Float.fma x y z = infPlus (sx != sy) z.classify := by
        unfold Float.fma; rw [hcx, hcy]; cases z.classify <;> simp only [hm0, ↓reduceIte] <;> rfl
      rw [hm, add_inf_left (classify_inf _), hf]
      exact infPlus_widened _ hz
  | finite sx mx ex =>
    rw [hcx] at hx
    obtain ⟨mx', ex', hx, h0⟩ := hx
    cases hcy : y.classify with
    | nan =>
      rw [hcy] at hy
      exact .inl ⟨add_nan_left (by rw [mul_nan_right hy]; exact classify_nan),
        by simp only [Float.fma, hcx, hcy]⟩
    | inf sy =>
      rw [hcy, Widened] at hy
      by_cases hm0 : mx = 0
      · refine .inl ⟨add_nan_left (?_ : (Float.mul _ _).classify = _), ?_⟩
        · simp only [Float.mul, hx, hy, h0.mpr hm0, ↓reduceIte]; exact classify_nan
        · unfold Float.fma; rw [hcx, hcy]; cases z.classify <;> simp only [hm0, ↓reduceIte]
      have hm : Float.mul (Float.conv .f64 x) (Float.conv .f64 y) = Float.inf (sx != sy) := by
        simp only [Float.mul, hx, hy, mt h0.mp hm0, ↓reduceIte]
      have hf : Float.fma x y z = infPlus (sx != sy) z.classify := by
        unfold Float.fma; rw [hcx, hcy]; cases z.classify <;> simp only [hm0, ↓reduceIte] <;> rfl
      rw [hm, add_inf_left (classify_inf _), hf]
      exact infPlus_widened _ hz
    | finite sy my ey =>
      have hrx : x.toRat? = some (finiteToRat sx mx ex) := by simp only [Float.toRat?, hcx]
      have hry : y.toRat? = some (finiteToRat sy my ey) := by simp only [Float.toRat?, hcy]
      obtain ⟨s, m, e, hp, -⟩ := exists_finite_of_toRat? (mul_exact hrx hry)
      cases hcz : z.classify with
      | nan =>
        rw [hcz] at hz
        exact .inl ⟨add_nan_right hz, by simp only [Float.fma, hcx, hcy, hcz]⟩
      | inf sz =>
        rw [hcz, Widened] at hz
        exact .inr ⟨sz, by simp only [Float.add, hp, hz], by simp only [Float.fma, hcx, hcy, hcz]⟩
      | finite sz mz ez => exact absurd h (by simp [Float.toRat?, hcx, hcy, hcz])

/-- **A NaN or infinite operand leaves no tolerance**: compiler_rt's `fmaf` gives the result of the
fused instruction, before and from Zig 0.17.1. -/
theorem fmaRt_f32_of_not_finite {x y z : Float .f32}
    (h : x.toRat? = none ∨ y.toRat? = none ∨ z.toRat? = none) :
    Float.fmaRt x y z = Float.fma x y z ∧ Float.fmaRt017 x y z = Float.fma x y z := by
  have h1 : Float.fmaRt x y z = Float.conv .f32
      (Float.add (Float.mul (Float.conv .f64 x) (Float.conv .f64 y)) (Float.conv .f64 z)) := rfl
  rcases fmaf_special h with ⟨hs, hf⟩ | ⟨s, hs, hf⟩
  · rw [h1, hs, hf]
    refine ⟨by decide, ?_⟩
    rcases Float.fmaRt017_f32 x y z hs with h2 | ⟨h2, -⟩
    · rw [h2]; decide
    · exact absurd h2 (by decide)
  · rw [h1, hs, hf]
    refine ⟨by cases s <;> decide, ?_⟩
    rcases Float.fmaRt017_f32 x y z hs with h2 | ⟨h2, -⟩
    · rw [h2]; cases s <;> decide
    · exact absurd h2 (by cases s <;> decide)

/-! ## The routes of `@mulAdd` on `f32` -/

/-- A faithful result is a number. -/
theorem Float.Faithful.not_isNaN {q : Rat} {r : Float fmt} (h : Float.Faithful q r) : r.isNaN = false := by
  have h0 : (Float.zero false : Float fmt).toRat? = some 0 := by
    unfold Float.toRat?; rw [classify_zero]; simp [finiteToRat_zero]
  have key : Float.le (Float.zero false) r = true ∨ Float.le r (Float.zero false) = true :=
    (Rat.le_total (a := 0) (b := q)).imp (h.ge _ 0 h0) (h.le _ 0 h0)
  unfold Float.isNaN
  split
  · rename_i hr
    simp [Float.le, Float.lt, Float.eq, hr, classify_zero] at key
  · rfl

theorem Float.mul_comm (a b : Float fmt) : Float.mul a b = Float.mul b a := by
  have hs (s t : Bool) : (s != t) = (t != s) := by cases s <;> cases t <;> rfl
  unfold Float.mul
  cases a.classify <;> cases b.classify <;> simp only [hs, Rat.mul_comm]

/-- compiler_rt's `fmaf` does not see the order of the factors. -/
theorem fmaRt_f32_comm (x y z : Float .f32) :
    Float.fmaRt x y z = Float.fmaRt y x z ∧ Float.fmaRt017 x y z = Float.fmaRt017 y x z := by
  have h (fixed017 : Bool) : fmaf fixed017 x y z = fmaf fixed017 y x z := by
    unfold fmaf; rw [Float.mul_comm]
  exact ⟨h false, h true⟩

/-- `f32` has no intermediate format: `Float.fma` is the single rounding. -/
theorem fmaExact_f32 (x y z : Float .f32) : Float.fmaExact x y z = Float.fma x y z := by
  unfold Float.fmaExact
  split
  · rename_i hx hy hz; unfold Float.fma; rw [hx, hy, hz]; rfl
  · rfl

/-- **`@mulAdd` on `f32` where the build calls `fmaf` or folds** (`Float.fmaRoutes`): the value of the
single rounding where `fmaf` gives it too, and no value elsewhere. -/
theorem fmaRoutes_f32 (x y z : Float .f32) :
    Float.fmaRoutes Float.fmaRtChk [] x y z =
        (if Float.fmaRt x y z = Float.fma x y z then pure (Float.fma x y z) else throw .unspecified) ∧
      Float.fmaRoutes Float.fmaRt017Chk [] x y z =
        (if Float.fmaRt017 x y z = Float.fma x y z then pure (Float.fma x y z) else throw .unspecified) := by
  have agree {v w : Float .f32} (hn : v ≠ w → v.isNaN = false) :
      Float.agree (pure v) [pure v, pure w] = if v = w then pure w else throw .unspecified := by
    split
    · rename_i e; subst e
      exact Float.agree_eq rfl fun r hr => ⟨v, by simpa using hr, .refl v⟩
    · rename_i e
      change (if _ then pure v else throw Error.unspecified) = _
      rw [ite_eq_right]
      simp [Ne.symm e, hn e]
  have finite : (∃ a b c, x.toRat? = some a ∧ y.toRat? = some b ∧ z.toRat? = some c) ∨
      (x.toRat? = none ∨ y.toRat? = none ∨ z.toRat? = none) := by
    cases x.toRat? <;> cases y.toRat? <;> cases z.toRat? <;> simp
  constructor
  · refine Eq.trans ?_ (agree (v := Float.fmaRt x y z) fun hne => ?_)
    · show Float.agree (pure (Float.fmaRt x y z)) [pure (Float.fmaRt y x z), pure (Float.fmaExact x y z)] = _
      rw [← (fmaRt_f32_comm x y z).1, fmaExact_f32]
    · rcases finite with ⟨a, b, c, hx, hy, hz⟩ | h
      · exact (fmaRt_faithful_f32 hx hy hz).not_isNaN
      · exact absurd (fmaRt_f32_of_not_finite h).1 hne
  · refine Eq.trans ?_ (agree (v := Float.fmaRt017 x y z) fun hne => ?_)
    · show Float.agree (pure (Float.fmaRt017 x y z)) [pure (Float.fmaRt017 y x z), pure (Float.fmaExact x y z)] = _
      rw [← (fmaRt_f32_comm x y z).2, fmaExact_f32]
    · rcases finite with ⟨a, b, c, hx, hy, hz⟩ | h
      · exact (fmaRt017_faithful_f32 hx hy hz).not_isNaN
      · exact absurd (fmaRt_f32_of_not_finite h).2 hne

end Zig
