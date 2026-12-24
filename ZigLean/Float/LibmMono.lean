import ZigLean.Float.LibmBound
import ZigLean.Float.TrigMono

/-!
# Monotonicity of a transcendental routine

`LibmMono op fmt f` says that `f` keeps the order of its operands where the exact function is monotone:
`f x ≤ f y` for `x ≤ y` on an interval where `op` rises (`LibmOp.Rises`), `f y ≤ f x` where it falls
(`LibmOp.Falls`). `@exp` and `@exp2` rise everywhere and the logarithms on their domain. `@sin` and `@cos`
are monotone where the derivative is certified to keep its sign, `@tan` where the cosine is.

It is a contract of its own: neither `LibmContract` nor a `LibmBound` gives it.

* **What follows from faithful rounding** (`LibmBound.le_of_separated`): if a float lies between the exact
  values at `x` and `y` (`LibmOp.Separated`), then `LibmBound 0` orders the results. So under `LibmBound 0`
  the contract says something only about pairs without such a float (`LibmBound.mono_iff`): two operands
  whose exact values are between two neighbouring floats, where a faithful routine may take either.
* **One routine, not two calls.** The contract orders the results of one `f`. Two calls of a program can use two
  routines (`LibmImpl.Uses`, premise MTH-02), so `impl.Every op (LibmMono op fmt)` does not order their results.
  `LibmBound.le_of_separated` does: it holds for two faithful routines. An order of all results of all pairs of
  routines would say that the routines agree, and native ones do not (docs/floats.md §Monotonicity).
* `LibmMono.le_of_le`: with `LibmContract`, a monotone exponential or logarithm keeps the order of all
  operands, infinities included.
* `LibmOp.Rises.sin`, `LibmOp.Rises.tan` (`[-3/2, 3/2]`), `LibmOp.Rises.cos` (`[-3, 0]`), `LibmOp.Falls.cos`
  (`[0, 3]`): intervals for a client. Elsewhere it certifies the sign itself.
* `LibmMono.exists`: one routine has `LibmContract`, `LibmBound 0` and `LibmMono`, for every operation and
  format, so the three hypotheses are satisfiable together. It gives the greatest float at most the exact
  value; `LibmOp.Under` says "at most the exact value" without real numbers.
-/

namespace Zig

variable {fmt : FloatFmt}

/-! ## Where an operation is monotone -/

/-- `op` rises on `[p, q]`. For `tan` the cosine keeps one sign on the whole interval, so no pole is in it. -/
def LibmOp.Rises : LibmOp → Rat → Rat → Prop
  | .sin, p, q => ∀ t, p ≤ t → t ≤ q → CosGe t 0
  | .cos, p, q => ∀ t, p ≤ t → t ≤ q → SinLe t 0
  | .tan, p, q => (∀ t, p ≤ t → t ≤ q → TrigCert t fun _ c => 0 < c) ∨
      ∀ t, p ≤ t → t ≤ q → TrigCert t fun _ c => c < 0
  | .exp, _, _ | .exp2, _, _ => True
  | .log, p, _ | .log2, p, _ | .log10, p, _ => 0 ≤ p

/-- `op` falls on `[p, q]`. -/
def LibmOp.Falls : LibmOp → Rat → Rat → Prop
  | .sin, p, q => ∀ t, p ≤ t → t ≤ q → CosLe t 0
  | .cos, p, q => ∀ t, p ≤ t → t ≤ q → SinGe t 0
  | _, _, _ => False

/-- **The monotonicity of a transcendental routine** `f` for `op` in the format `fmt`. -/
def LibmMono (op : LibmOp) (fmt : FloatFmt) (f : Float fmt → Float fmt) : Prop :=
  ∀ x y p q, x.toRat? = some p → y.toRat? = some q → p ≤ q →
    (op.Rises p q → Float.le (f x) (f y) = true) ∧ (op.Falls p q → Float.le (f y) (f x) = true)

/-! ## What faithful rounding gives -/

/-- A float is certified between the exact values at `p` and `q`, the one at `p` below it. -/
def LibmOp.Separated (fmt : FloatFmt) (op : LibmOp) (p q : Rat) : Prop :=
  ∃ (d : Float fmt) (c : Rat), d.toRat? = some c ∧ op.Above p c ∧ op.Below q c

/-- **Faithful routines order the results at two operands with a float between the exact values**, also where the
two calls use different routines `f` and `g`. -/
theorem LibmBound.le_of_separated {op : LibmOp} {f g : Float fmt → Float fmt} (B : LibmBound 0 op fmt f)
    (B' : LibmBound 0 op fmt g) {x y : Float fmt} {p q : Rat} (hx : x.toRat? = some p) (hy : y.toRat? = some q)
    (h : op.Separated fmt p q) : Float.le (f x) (g y) = true := by
  obtain ⟨d, c, hd, h1, h2⟩ := h
  exact Float.le_trans ((LibmOp.Near.zero_iff.mp (B x) p d c hx hd).2 h1)
    ((LibmOp.Near.zero_iff.mp (B' y) q d c hy hd).1 h2)

/-- **Under faithful rounding only the pairs without such a float are left to assume.** -/
theorem LibmBound.mono_iff {op : LibmOp} {f : Float fmt → Float fmt} (B : LibmBound 0 op fmt f) :
    LibmMono op fmt f ↔ ∀ x y p q, x.toRat? = some p → y.toRat? = some q → p ≤ q →
      (op.Rises p q → ¬ op.Separated fmt p q → Float.le (f x) (f y) = true) ∧
        (op.Falls p q → ¬ op.Separated fmt q p → Float.le (f y) (f x) = true) := by
  constructor
  · exact fun M x y p q hx hy hpq => ⟨fun h _ => (M x y p q hx hy hpq).1 h,
      fun h _ => (M x y p q hx hy hpq).2 h⟩
  · intro h x y p q hx hy hpq
    constructor <;> intro hm
    · by_cases hs : op.Separated fmt p q
      · exact B.le_of_separated B hx hy hs
      · exact (h x y p q hx hy hpq).1 hm hs
    · by_cases hs : op.Separated fmt q p
      · exact B.le_of_separated B hy hx hs
      · exact (h x y p q hx hy hpq).2 hm hs

/-! ## Consequences for a client -/

/-- **A monotone exponential or logarithm keeps the order of all operands**, infinities included, where the
result at the smaller one is a number. -/
theorem LibmMono.le_of_le {op : LibmOp} {f : Float fmt → Float fmt} (M : LibmMono op fmt f)
    (C : LibmContract op fmt f) (hop : op.isTrig = false) {x y : Float fmt} (hxy : Float.le x y = true)
    (hr : (f x).isNaN = false) : Float.le (f x) (f y) = true := by
  have inf {z : Float fmt} (h : z.toRat? = none) (hn : z.isNaN = false) : ∃ s, z.classify = .inf s := by
    cases hc : z.classify with
    | nan => rw [(isNaN_iff z).mpr hc] at hn; cases hn
    | inf s => exact ⟨s, rfl⟩
    | finite s m e => simp [Float.toRat?, hc] at h
  have hnx : x.isNaN = false := by
    cases h : x.isNaN with
    | false => rfl
    | true => rw [le_false_of_isNaN_left h] at hxy; cases hxy
  have hny : y.isNaN = false := by
    cases h : y.isNaN with
    | false => rfl
    | true => rw [le_false_of_isNaN_right x h] at hxy; cases hxy
  have hi : (Float.inf false : Float fmt).classify = .inf false := by cases fmt <;> decide
  have h0 : (Float.zero false : Float fmt).toRat? = some 0 := by cases fmt <;> decide +kernel
  -- the result at `+inf`
  have top {z : Float fmt} (h : z.classify = .inf false) : (f z).classify = .inf false := by
    have := (C z).atInf false h
    cases op <;> first | exact absurd hop (by decide) | (rw [show f z = Float.inf false from this]; exact hi)
  cases hy : y.toRat? with
  | none =>
    obtain ⟨s, hs⟩ := inf hy hny
    cases s with
    | false => exact Float.le_of_inf hr (top hs)
    | true =>
      -- `x ≤ -inf`, so `x` is `-inf`
      have hx : x.classify = .inf true := by
        cases hc : x.classify <;> simp_all [Float.le, Float.lt, Float.eq]
      have h1 := (C x).atInf true hx
      have h2 := (C y).atInf true hs
      cases op with
      | sin | cos | tan => exact absurd hop (by decide)
      | exp | exp2 =>
        rw [show f x = Float.zero false from h1, show f y = Float.zero false from h2]
        rw [le_of_toRat h0 h0]; rfl
      | log | log2 | log10 => rw [show (f x).isNaN = true from h1] at hr; cases hr
  | some q =>
    cases hx : x.toRat? with
    | none =>
      obtain ⟨s, hs⟩ := inf hx hnx
      cases s with
      | false =>
        obtain ⟨_, _, _, hc, _⟩ := exists_finite_of_toRat? hy
        simp [Float.le, Float.lt, Float.eq, hs, hc] at hxy
      | true =>
        have h1 := (C x).atInf true hs
        cases op with
        | sin | cos | tan => exact absurd hop (by decide)
        | exp => rw [show f x = Float.zero false from h1]; exact (C y).ge q _ 0 hy h0 (ExpGe.zero q)
        | exp2 => rw [show f x = Float.zero false from h1]; exact (C y).ge q _ 0 hy h0 (.inl Rat.le_refl)
        | log | log2 | log10 => rw [show (f x).isNaN = true from h1] at hr; cases hr
    | some p =>
      rw [le_of_toRat hx hy] at hxy
      refine (M x y p q hx hy (of_decide_eq_true hxy)).1 ?_
      have dom : ¬ op.DomainError p := fun h => by rw [(C x).domain p hx h] at hr; cases hr
      cases op with
      | sin | cos | tan => exact absurd hop (by decide)
      | exp | exp2 => exact trivial
      | log | log2 | log10 => exact Rat.not_lt.mp dom

/-- The square of an operand in `[-a, a]`. -/
private theorem sq_le {a t : Rat} (h1 : -a ≤ t) (h2 : t ≤ a) : ∃ v, t * t = a * a - v ∧ 0 ≤ v :=
  ⟨a * a - t * t, by grind, by
    have := Rat.mul_nonneg (show 0 ≤ a - t by grind) (show 0 ≤ a + t by grind); grind⟩

/-- The cosine is positive on `[-3/2, 3/2]`: with `u = t²` it is at least `(720 - 360 u + 30 u² - u³) / 720`, whose
coefficients in the powers of `9/4 - u` are positive. -/
private theorem cos_pos {t : Rat} (h1 : -(3 / 2) ≤ t) (h2 : t ≤ 3 / 2) : TrigCert t fun _ c => 0 < c := by
  obtain ⟨v, hv, hv0⟩ := sq_le h1 h2
  refine ⟨2, Rat.le_trans (show t * t ≤ 9 / 4 by grind) (by decide +kernel), fun s c hb => ?_⟩
  obtain ⟨u, u0, _, rfl⟩ := hb.cos
  have e : expTerm t (4 * 2) * 40320 = t * t * (t * t) * (t * t * (t * t)) := by
    simp only [expTerm, Rat.div_def]; grind
  have hs : cosSum t 2 * 720 = 720 - 360 * (t * t) + 30 * (t * t * (t * t)) - t * t * (t * t) * (t * t) := by
    simp only [cosSum, expTerm, Rat.div_def]; grind
  have h8 := Rat.mul_nonneg u0 (show 0 ≤ expTerm t (4 * 2) by
    have := Rat.mul_self_nonneg (t * t * (t * t)); grind)
  have v2 := Rat.mul_nonneg hv0 hv0
  have v3 := Rat.mul_nonneg v2 hv0
  rw [hv] at hs
  grind

/-- The sine has the sign of the operand on `[-3, 3]`: with `u = t²` it is at least
`t (5040 - 840 u + 42 u² - u³) / 5040` for `t ≥ 0`, and the coefficients in the powers of `9 - u` are positive. -/
private theorem sin_sign {t : Rat} (h1 : -3 ≤ t) (h2 : t ≤ 3) : TrigCert t fun s _ => ∃ k, 0 ≤ k ∧ s = t * k := by
  obtain ⟨v, hv, hv0⟩ := sq_le h1 h2
  refine ⟨2, Rat.le_trans (show t * t ≤ 9 by grind) (by decide +kernel), fun s c hb => ?_⟩
  obtain ⟨u, u0, _, rfl⟩ := hb.sin
  have e : expTerm t (4 * 2 + 1) = t * (t * t * (t * t) * (t * t * (t * t)) / 362880) := by
    simp only [expTerm, Rat.div_def]; grind
  have hs : sinSum t 2 =
      t * ((5040 - 840 * (t * t) + 42 * (t * t * (t * t)) - t * t * (t * t) * (t * t)) / 5040) := by
    simp only [sinSum, expTerm, Rat.div_def]; grind
  have h8 := Rat.mul_nonneg u0 (Rat.mul_self_nonneg (t * t * (t * t)))
  have v2 := Rat.mul_nonneg hv0 hv0
  have v3 := Rat.mul_nonneg v2 hv0
  refine ⟨(5040 - 840 * (t * t) + 42 * (t * t * (t * t)) - t * t * (t * t) * (t * t)) / 5040 +
    u * (t * t * (t * t) * (t * t * (t * t)) / 362880), ?_, by rw [hs, e, Rat.mul_add]; grind⟩
  rw [hv] at h8 ⊢
  simp only [Rat.div_def]
  grind

/-- The sine rises on `[-3/2, 3/2]`. -/
theorem LibmOp.Rises.sin {p q : Rat} (hp : -(3 / 2) ≤ p) (hq : q ≤ 3 / 2) : LibmOp.sin.Rises p q :=
  fun _ h1 h2 => (cos_pos (Rat.le_trans hp h1) (Rat.le_trans h2 hq)).imp fun _ _ h => Rat.le_of_lt h

/-- The tangent rises on `[-3/2, 3/2]`. -/
theorem LibmOp.Rises.tan {p q : Rat} (hp : -(3 / 2) ≤ p) (hq : q ≤ 3 / 2) : LibmOp.tan.Rises p q :=
  .inl fun _ h1 h2 => cos_pos (Rat.le_trans hp h1) (Rat.le_trans h2 hq)

/-- The cosine rises on `[-3, 0]`. -/
theorem LibmOp.Rises.cos {p q : Rat} (hp : -3 ≤ p) (hq : q ≤ 0) : LibmOp.cos.Rises p q := fun t h1 h2 => by
  refine (sin_sign (t := t) (by grind) (by grind)).imp fun s _ ⟨k, hk, h⟩ => ?_
  have := Rat.mul_nonneg (show 0 ≤ -t by grind) hk
  grind

/-- The cosine falls on `[0, 3]`. -/
theorem LibmOp.Falls.cos {p q : Rat} (hp : 0 ≤ p) (hq : q ≤ 3) : LibmOp.cos.Falls p q := fun t h1 h2 => by
  refine (sin_sign (t := t) (by grind) (by grind)).imp fun s _ ⟨k, hk, h⟩ => ?_
  have := Rat.mul_nonneg (show 0 ≤ t by grind) hk
  grind

/-! ## At most the exact value -/

/-- `b` is at most the exact value at `q`: `Below` without the margin that a certificate needs. -/
def LibmOp.Under : LibmOp → Rat → Rat → Prop
  | .sin, q, b => LimNonneg fun n => sinSum q n - b
  | .cos, q, b => LimNonneg fun n => cosSum q n - b
  | .tan, q, b => LimNonneg fun n => (sinSum q n - b * cosSum q n) * cosSum q n
  | op, q, b => op.Below q b

/-- The sign `σ` of a cosine that a certificate keeps from zero. -/
private theorem cos_sign {q : Rat} {P : Rat → Rat → Prop} (h : TrigCert q P) (hP : ∀ s c, P s c → c ≠ 0) :
    ∃ σ : Rat, (σ = 1 ∨ σ = -1) ∧ (LimPos fun n => σ * cosSum q n) ∧ TrigCert q fun s c => P s c ∧ 0 < σ * c := by
  obtain ⟨σ, μ, hσ, hμ, hc⟩ := (h.imp hP).cos_ne
  exact ⟨σ, hσ, hc.limPos hμ, (h.and hc).imp fun s c h => ⟨h.1, by have := h.2; grind⟩⟩

/-- The sign is the same at each operand of an interval where the tangent rises. -/
private theorem LibmOp.Rises.tan_sign {p q : Rat} (h : LibmOp.tan.Rises p q) :
    ∃ σ : Rat, (σ = 1 ∨ σ = -1) ∧ ∀ t, p ≤ t → t ≤ q → LimPos fun n => σ * cosSum t n := by
  have sign {τ t : Rat} (hτ : τ = 1 ∨ τ = -1) (h : TrigCert t fun _ c => 0 < τ * c) :
      LimPos fun n => τ * cosSum t n := by
    obtain ⟨σ, hσ, hpos, hc⟩ := cos_sign h fun s c h h0 => by
      rw [h0, Rat.mul_zero] at h; exact Rat.lt_irrefl h
    obtain ⟨s, c, h1, h2⟩ := h.common hc
    obtain rfl : τ = σ := by rcases hτ with rfl | rfl <;> rcases hσ with rfl | rfl <;> grind
    exact hpos
  rcases h with h | h
  · exact ⟨1, .inl rfl, fun t h1 h2 => sign (.inl rfl) ((h t h1 h2).imp fun s c h => by grind)⟩
  · exact ⟨-1, .inr rfl, fun t h1 h2 => sign (.inr rfl) ((h t h1 h2).imp fun s c h => by grind)⟩

private theorem tan_bounded (σ q b : Rat) : LimBounded fun n => σ * (sinSum q n - b * cosSum q n) :=
  ((LimBounded.const σ).mul ((trig_bounded q).1.add ((LimBounded.const (-b)).mul (trig_bounded q).2))).congr
    fun n => by grind

private theorem cos_bounded (σ q : Rat) : LimBounded fun n => σ * cosSum q n :=
  (LimBounded.const σ).mul (trig_bounded q).2

theorem LibmOp.Below.under {op : LibmOp} {q b : Rat} (h : op.Below q b) : op.Under q b := by
  cases op with
  | sin =>
    exact ((h.imp (Q := fun s c => 0 ≤ 1 * s + 0 * c + -b) fun s c h => by grind).linear).congr fun n => by grind
  | cos =>
    exact ((h.imp (Q := fun s c => 0 ≤ 0 * s + 1 * c + -b) fun s c h => by grind).linear).congr fun n => by grind
  | tan =>
    obtain ⟨σ, hσ, hpos, hc⟩ := cos_sign h fun s c h => by grind
    have h := (hc.imp (Q := fun s c => 0 ≤ σ * s + -(σ * b) * c + 0) fun s c h => by
      rcases hσ with rfl | rfl <;> grind).linear.congr
        (v := fun n => σ * (sinSum q n - b * cosSum q n)) fun n => by grind
    exact (h.mul hpos.nonneg (tan_bounded σ q b) (cos_bounded σ q)).congr fun n => by
      rcases hσ with rfl | rfl <;> grind
  | exp | exp2 | log | log2 | log10 => exact h

theorem LibmOp.Under.le_above {op : LibmOp} {q b c : Rat} (hb : op.Under q b) (hc : op.Above q c) : b ≤ c := by
  have of_sub (h : LimNonneg fun _ => c - b) : b ≤ c := by have := h.const; grind
  cases op with
  | sin =>
    exact of_sub ((hb.add (hc.imp (Q := fun s k => 0 ≤ -1 * s + 0 * k + c) fun s k h => by grind).linear).congr
      fun n => by grind)
  | cos =>
    exact of_sub ((hb.add (hc.imp (Q := fun s k => 0 ≤ 0 * s + -1 * k + c) fun s k h => by grind).linear).congr
      fun n => by grind)
  | tan =>
    obtain ⟨σ, hσ, hpos, hc⟩ := cos_sign hc fun s c h => by grind
    have h := (hc.imp (Q := fun s k => 0 ≤ -σ * s + σ * c * k + 0) fun s k h => by
      rcases hσ with rfl | rfl <;> grind).linear.congr
        (v := fun n => -σ * (sinSum q n - c * cosSum q n)) fun n => by grind
    exact of_sub (((hb.add (h.mul hpos.nonneg (tan_bounded (-σ) q c) (cos_bounded σ q))).congr
      (v := fun n => σ * cosSum q n * (σ * cosSum q n) * (c - b))
      fun n => by rcases hσ with rfl | rfl <;> grind).cancel (hpos.mul hpos))
  | exp => exact LibmOp.Below.consistent (op := .exp) hb hc
  | exp2 => exact LibmOp.Below.consistent (op := .exp2) hb hc
  | log => exact LibmOp.Below.consistent (op := .log) hb hc
  | log2 => exact LibmOp.Below.consistent (op := .log2) hb hc
  | log10 => exact LibmOp.Below.consistent (op := .log10) hb hc

theorem LibmOp.Under.rises {op : LibmOp} {p q b : Rat} (hb : op.Under p b) (hpq : p ≤ q)
    (h : op.Rises p q) : op.Under q b := by
  cases op with
  | sin =>
    exact (LimNonneg.add hb (trig_rises (α := 1) (β := 0) hpq fun t h1 h2 => (h t h1 h2).imp
      fun s c h => by grind)).congr fun n => by grind
  | cos =>
    exact (LimNonneg.add hb (trig_rises (α := 0) (β := 1) hpq fun t h1 h2 => (h t h1 h2).imp
      fun s c h => by grind)).congr fun n => by grind
  | tan =>
    obtain ⟨σ, hσ, hpos⟩ := h.tan_sign
    have P := hpos p Rat.le_refl hpq
    have Q := hpos q hpq Rat.le_refl
    -- `b ≤ tan p`, times both cosines, and `tan p ≤ tan q`
    have h1 : LimNonneg fun n => σ * (sinSum p n - b * cosSum p n) :=
      (hb.congr (v := fun n => σ * cosSum p n * (σ * (sinSum p n - b * cosSum p n)))
        fun n => by rcases hσ with rfl | rfl <;> grind).cancel P
    have h2 := (h1.mul Q.nonneg (tan_bounded σ p b) (cos_bounded σ q)).add (tan_rises hpq hpos)
    have h3 : LimNonneg fun n => σ * (sinSum q n - b * cosSum q n) :=
      (h2.congr (v := fun n => σ * cosSum p n * (σ * (sinSum q n - b * cosSum q n)))
        fun n => by rcases hσ with rfl | rfl <;> grind).cancel P
    exact (h3.mul Q.nonneg (tan_bounded σ q b) (cos_bounded σ q)).congr fun n => by
      rcases hσ with rfl | rfl <;> grind
  | exp => exact ExpGe.mono_left hb hpq
  | exp2 => exact PowGe.mono_left (by decide) hb hpq
  | log => exact ⟨by have := hb.1; grind, hb.2.mono hpq⟩
  | log2 | log10 => exact PowLe.mono hb hpq

theorem LibmOp.Under.falls {op : LibmOp} {p q b : Rat} (hb : op.Under q b) (hpq : p ≤ q)
    (h : op.Falls p q) : op.Under p b := by
  cases op with
  | sin =>
    exact (LimNonneg.add hb (trig_rises (α := -1) (β := 0) hpq fun t h1 h2 => (h t h1 h2).imp
      fun s c h => by grind)).congr fun n => by grind
  | cos =>
    exact (LimNonneg.add hb (trig_rises (α := 0) (β := -1) hpq fun t h1 h2 => (h t h1 h2).imp
      fun s c h => by grind)).congr fun n => by grind
  | tan | exp | exp2 | log | log2 | log10 => exact h.elim

/-! ## The three contracts have a common implementation -/

/-- The greatest floats at most two exact values are ordered as the values. -/
private theorem floor_le {L L' : Rat → Prop} {r r' : Float fmt} (h : r.IsFloor L) (h' : r'.IsFloor L')
    (hL : ∀ b, L b → L' b) : Float.le r r' = true := by
  obtain ⟨v, hr, hv, _⟩ := h
  obtain ⟨v', hr', _, hmax⟩ := h'
  rw [le_of_toRat hr hr']
  exact decide_eq_true (hv.elim (fun h => hmax r v hr (hL v h)) fun h => h r' v' hr')

/-- At zero the exact values of `sin`, `cos` and `tan` are floats. -/
private theorem under_zero {v : Rat} :
    (LibmOp.sin.Under 0 v ↔ v ≤ 0) ∧ (LibmOp.cos.Under 0 v ↔ v ≤ 1) ∧ (LibmOp.tan.Under 0 v ↔ v ≤ 0) := by
  have ev {u : Nat → Rat} {k : Rat} (h : ∀ n, u (n + 1) = k) : LimNonneg u ↔ 0 ≤ k := by
    constructor
    · intro hu
      refine LimNonneg.const (k := k) fun δ hδ => ?_
      obtain ⟨N, hN⟩ := hu δ hδ
      exact ⟨0, fun _ _ => h N ▸ hN (N + 1) (by omega)⟩
    · intro hk δ hδ
      refine ⟨1, fun n hn => ?_⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [Nat.add_comm, h]; grind
  have s := fun n => (trig_zero (n + 1)).1
  have c := fun n => (trig_zero n).2
  refine ⟨(ev (k := -v) fun n => ?_).trans ?_, (ev (k := 1 - v) fun n => ?_).trans ?_,
    (ev (k := -v) fun n => ?_).trans ?_⟩ <;> grind

/-- The routine of the three contracts at one operand: inside the domain, the greatest float at most the
exact value. -/
private theorem LibmOp.exists_floor (op : LibmOp) (x : Float fmt) : ∃ r, op.Accepts x r ∧ op.Near 0 x r ∧
    ∀ q, x.toRat? = some q → (op = .log ∨ op = .log2 ∨ op = .log10 → 0 < q) → r.IsFloor (op.Under q) := by
  -- where the third part says nothing, any acceptable result
  have other (h : ∀ q, x.toRat? = some q → (op = .log ∨ op = .log2 ∨ op = .log10) ∧ ¬ 0 < q) :
      ∃ r, op.Accepts x r ∧ op.Near 0 x r ∧ ∀ q, x.toRat? = some q →
        (op = .log ∨ op = .log2 ∨ op = .log10 → 0 < q) → r.IsFloor (op.Under q) := by
    obtain ⟨r, hr⟩ := op.exists_accepts x
    refine ⟨r, hr, ?_, fun q hq h0 => absurd (h0 (h q hq).1) (h q hq).2⟩
    exact LibmOp.Near.zero_iff.mpr fun q b c hq hb =>
      LibmOp.Near.zero_iff.mp (hr.near (by rcases (h q hq).1 with rfl | rfl | rfl <;> rfl)) q b c hq hb
  cases hq : x.toRat? with
  | none => rw [← hq]; exact other fun q h => by rw [hq] at h; cases h
  | some q =>
  by_cases hdom : op = .log ∨ op = .log2 ∨ op = .log10 → 0 < q
  · -- a floor with the operation's value at zero
    obtain ⟨r, hr, hz⟩ : ∃ r : Float fmt, r.IsFloor (op.Under q) ∧ (q = 0 → op.AtZero x r) := by
      by_cases h0 : q = 0
      · subst h0
        have h1 := representable_intCast (fmt := fmt) 1 (by decide)
        have floor {r : Float fmt} {v : Rat} (hr : r.toRat? = some v) (h : ∀ w, op.Under 0 w ↔ w ≤ v) :
            r.IsFloor (op.Under 0) := ⟨v, hr, .inl ((h v).mpr Rat.le_refl), fun _ c _ hc => (h c).mp hc⟩
        cases op with
        | sin => exact ⟨x, floor hq fun _ => under_zero.1, fun _ => rfl⟩
        | cos => exact ⟨_, floor h1 fun _ => under_zero.2.1, fun _ => h1⟩
        | tan => exact ⟨x, floor hq fun _ => under_zero.2.2, fun _ => rfl⟩
        | exp | exp2 => exact (Float.IsFloor.exists fmt _).imp fun r hr => ⟨hr, fun _ => trivial⟩
        | log | log2 | log10 => exact absurd (hdom (by simp)) Rat.lt_irrefl
      · exact (Float.IsFloor.exists fmt _).imp fun r hr => ⟨hr, fun h => absurd h h0⟩
    obtain ⟨hge, hle⟩ := hr.between (U := op.Above q) fun _ _ => LibmOp.Under.le_above
    refine ⟨r, ?_, LibmOp.Near.zero_iff.mpr fun q' b c h hb => ?_, fun q' h _ => ?_⟩
    · obtain ⟨_, hv, _⟩ := hr
      refine .of_number hq hv ?_ hz (fun b c hb hc => ?_) fun b c hb hc => ?_
      · cases op <;> simp_all [LibmOp.DomainError] <;> grind
      · exact hge b c hb (LibmOp.Below.under (by cases op <;> first | exact hc.elim | exact hc))
      · exact hle b c hb (by cases op <;> first | exact hc.elim | exact hc)
    · obtain rfl := Option.some.inj (hq.symm.trans h)
      exact ⟨fun hc => hge b c hb hc.under, hle b c hb⟩
    · obtain rfl := Option.some.inj h
      exact hr
  · rw [← hq]
    exact other fun q' h => by rw [hq] at h; cases h; exact ⟨by grind, by grind⟩

/-- **Non-vacuity**: for every operation and format one routine has the contract, the least bound and the
monotonicity. -/
theorem LibmMono.exists (op : LibmOp) (fmt : FloatFmt) :
    ∃ f, LibmContract op fmt f ∧ LibmBound 0 op fmt f ∧ LibmMono op fmt f := by
  have hf := fun x : Float fmt => (op.exists_floor x).choose_spec
  refine ⟨fun x => (op.exists_floor x).choose, fun x => (hf x).1, fun x => (hf x).2.1, ?_⟩
  intro x y p q hx hy hpq
  constructor <;> intro h
  · by_cases hdom : op = .log ∨ op = .log2 ∨ op = .log10 → 0 < p
    · exact floor_le ((hf x).2.2 p hx hdom) ((hf y).2.2 q hy fun h => by have := hdom h; grind)
        fun b hb => hb.rises hpq h
    · -- the pole of a logarithm: `-inf`
      obtain ⟨hop, hp⟩ : (op = .log ∨ op = .log2 ∨ op = .log10) ∧ ¬ 0 < p := by grind
      have h0 : 0 ≤ p := by rcases hop with rfl | rfl | rfl <;> exact h
      obtain rfl : p = 0 := by grind
      have hi : (Float.inf true : Float fmt).classify = .inf true := by cases fmt <;> decide
      refine Float.le_of_neg_inf ?_ ((hf y).1.defined q hy ?_)
      · have := (hf x).1.atZero hx
        rcases hop with rfl | rfl | rfl <;> exact (congrArg _ this).trans hi
      · rcases hop with rfl | rfl | rfl <;> exact Rat.not_lt.mpr hpq
  · have hdom (h' : op = .log ∨ op = .log2 ∨ op = .log10) : False := by
      rcases h' with rfl | rfl | rfl <;> exact h
    exact floor_le ((hf y).2.2 q hy fun h => (hdom h).elim) ((hf x).2.2 p hx fun h => (hdom h).elim)
      fun b hb => hb.falls hpq h

/-- `LibmContract` and `LibmBound 0` have a common implementation. -/
theorem LibmBound.exists (op : LibmOp) (fmt : FloatFmt) :
    ∃ f, LibmContract op fmt f ∧ LibmBound 0 op fmt f :=
  (LibmMono.exists op fmt).imp fun _ h => ⟨h.1, h.2.1⟩

end Zig
