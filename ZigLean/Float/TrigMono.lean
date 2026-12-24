import ZigLean.Float.TrigEnclosure

/-!
# Where `sin`, `cos` and `tan` are monotone

Without real numbers, "`sin p ≤ sin q`" is a statement about the partial sums: `LimNonneg u` says that the
sequence `u` is at least `-δ` from some term on, for every `δ > 0`, so its limit is not negative. A
certificate (`TrigCert`) gives such statements (`TrigCert.linear`, `TrigCert.limPos`), and they give back the
order of two rational numbers (`LimNonneg.const`).

* `trig_rises`: `α sin + β cos` rises on `[p, q]` if its derivative `α cos - β sin` is certified not to be
  negative at every rational of `[p, q]`. `sin`, `-sin`, `cos` and `-cos` are its instances.
* `tan_rises`: `tan p ≤ tan q` if the cosine is certified to have one sign on `[p, q]`, in the form
  `sin p cos q ≤ sin q cos p`. The condition at each rational alone (`cos t ≠ 0`) would hold across a
  pole too, because `π / 2` is not rational.

Both go in steps of at most `1`, where the addition formula `trig_add` gives the difference and the sine of
the step is not negative.
-/

namespace Zig

/-! ## Limits of sequences of rationals -/

/-- `0 ≤ lim u`. -/
def LimNonneg (u : Nat → Rat) : Prop := ∀ δ : Rat, 0 < δ → ∃ N, ∀ n, N ≤ n → -δ ≤ u n

/-- `0 < lim u`: the terms keep a distance from zero. -/
def LimPos (u : Nat → Rat) : Prop := ∃ μ : Rat, 0 < μ ∧ ∃ N, ∀ n, N ≤ n → μ ≤ u n

/-- The terms are bounded from some term on. -/
def LimBounded (u : Nat → Rat) : Prop := ∃ B : Rat, 0 ≤ B ∧ ∃ N, ∀ n, N ≤ n → -B ≤ u n ∧ u n ≤ B

/-- `lim u = 0`. -/
def LimZero (u : Nat → Rat) : Prop := ∀ δ : Rat, 0 < δ → ∃ N, ∀ n, N ≤ n → -δ ≤ u n ∧ u n ≤ δ

variable {u v : Nat → Rat}

private theorem abs_bounds (x : Rat) : -x.abs ≤ x ∧ x ≤ x.abs := by
  rcases Rat.le_total (a := 0) (b := x) with h | h
  · rw [Rat.abs_of_nonneg h]; constructor <;> grind
  · rw [Rat.abs_of_nonpos h]; constructor <;> grind

/-- A share of `δ` for each of `K` units. -/
private theorem exists_share {δ K : Rat} (hδ : 0 < δ) (hK : 0 < K) : ∃ d, 0 < d ∧ d * K = δ :=
  ⟨δ / K, by rw [Rat.div_def]; exact Rat.mul_pos hδ (Rat.inv_pos.mpr hK), Rat.div_mul_cancel (by grind)⟩

theorem LimNonneg.const {k : Rat} (h : LimNonneg fun _ => k) : 0 ≤ k := by
  refine Rat.not_lt.mp fun hk => ?_
  obtain ⟨N, hN⟩ := h (-k / 2) (by grind)
  have := hN N (Nat.le_refl N)
  grind

theorem LimNonneg.congr (h : LimNonneg u) (he : ∀ n, u n = v n) : LimNonneg v :=
  (funext he : u = v) ▸ h

theorem LimNonneg.of_nonneg (h : ∀ n, 0 ≤ u n) : LimNonneg u :=
  fun δ hδ => ⟨0, fun n _ => by have := h n; grind⟩

theorem LimNonneg.add (hu : LimNonneg u) (hv : LimNonneg v) : LimNonneg fun n => u n + v n := by
  intro δ hδ
  obtain ⟨M, hM⟩ := hu (δ / 2) (by grind)
  obtain ⟨N, hN⟩ := hv (δ / 2) (by grind)
  exact ⟨M + N, fun n hn => by have := hM n (by omega); have := hN n (by omega); grind⟩

theorem LimZero.mul_const (h : LimZero u) (k : Rat) : LimZero fun n => k * u n := by
  intro δ hδ
  obtain ⟨d, hd, e⟩ := exists_share (K := k.abs + 1) hδ (by have := Rat.abs_nonneg (x := k); grind)
  obtain ⟨N, hN⟩ := h d hd
  refine ⟨N, fun n hn => ?_⟩
  have := mul_abs_le (abs_bounds k) (hN n hn)
  constructor <;> grind

theorem LimZero.nonneg (h : LimZero u) : LimNonneg u := fun δ hδ =>
  let ⟨N, hN⟩ := h δ hδ
  ⟨N, fun n hn => (hN n hn).1⟩

theorem LimBounded.const (k : Rat) : LimBounded fun _ => k :=
  ⟨k.abs, Rat.abs_nonneg, 0, fun _ _ => abs_bounds k⟩

theorem LimBounded.congr (h : LimBounded u) (he : ∀ n, u n = v n) : LimBounded v :=
  (funext he : u = v) ▸ h

theorem LimBounded.add(hu : LimBounded u) (hv : LimBounded v) : LimBounded fun n => u n + v n := by
  obtain ⟨A, hA, M, hM⟩ := hu
  obtain ⟨B, hB, N, hN⟩ := hv
  exact ⟨A + B, by grind, M + N, fun n hn => by
    have := hM n (by omega); have := hN n (by omega); constructor <;> grind⟩

theorem LimBounded.mul (hu : LimBounded u) (hv : LimBounded v) : LimBounded fun n => u n * v n := by
  obtain ⟨A, hA, M, hM⟩ := hu
  obtain ⟨B, hB, N, hN⟩ := hv
  exact ⟨A * B, Rat.mul_nonneg hA hB, M + N, fun n hn => mul_abs_le (hM n (by omega)) (hN n (by omega))⟩

theorem LimNonneg.mul (hu : LimNonneg u) (hv : LimNonneg v) (bu : LimBounded u) (bv : LimBounded v) :
    LimNonneg fun n => u n * v n := by
  intro δ hδ
  obtain ⟨A, hA, M, hM⟩ := bu
  obtain ⟨B, hB, N, hN⟩ := bv
  obtain ⟨d, hd, e⟩ := exists_share (K := A + B + 1) hδ (by grind)
  obtain ⟨M', hM'⟩ := hu d hd
  obtain ⟨N', hN'⟩ := hv d hd
  refine ⟨M + N + M' + N', fun n hn => ?_⟩
  have a1 := hM n (by omega)
  have b1 := hN n (by omega)
  have a2 := hM' n (by omega)
  have b2 := hN' n (by omega)
  show -δ ≤ u n * v n
  generalize u n = x at *
  generalize v n = y at *
  have dA := Rat.mul_nonneg (Rat.le_of_lt hd) hA
  have dB := Rat.mul_nonneg (Rat.le_of_lt hd) hB
  rcases Rat.le_total (a := 0) (b := x) with hx | hx <;> rcases Rat.le_total (a := 0) (b := y) with hy | hy
  · have := Rat.mul_nonneg hx hy; grind
  · have := Rat.mul_nonneg hx (show 0 ≤ y + d by grind)
    have := Rat.mul_nonneg (Rat.le_of_lt hd) (show 0 ≤ A - x by grind)
    grind
  · have := Rat.mul_nonneg hy (show 0 ≤ x + d by grind)
    have := Rat.mul_nonneg (Rat.le_of_lt hd) (show 0 ≤ B - y by grind)
    grind
  · have := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -y by grind); grind

theorem LimPos.nonneg (h : LimPos u) : LimNonneg u := fun δ hδ =>
  let ⟨_, hμ, N, hN⟩ := h
  ⟨N, fun n hn => by have := hN n hn; grind⟩

theorem LimPos.mul (hu : LimPos u) (hv : LimPos v) : LimPos fun n => u n * v n := by
  obtain ⟨a, ha, M, hM⟩ := hu
  obtain ⟨b, hb, N, hN⟩ := hv
  refine ⟨a * b, Rat.mul_pos ha hb, M + N, fun n hn => ?_⟩
  have h1 := hM n (by omega)
  have h2 := hN n (by omega)
  have := Rat.mul_nonneg (show 0 ≤ u n - a by grind) (show 0 ≤ v n by grind)
  have := Rat.mul_nonneg (Rat.le_of_lt ha) (show 0 ≤ v n - b by grind)
  grind

/-- A positive factor can be cancelled. -/
theorem LimNonneg.cancel (h : LimNonneg fun n => u n * v n) (hu : LimPos u) : LimNonneg v := by
  obtain ⟨μ, hμ, M, hM⟩ := hu
  intro δ hδ
  obtain ⟨N, hN⟩ := h (μ * δ) (Rat.mul_pos hμ hδ)
  refine ⟨M + N, fun n hn => ?_⟩
  have h1 := hM n (by omega)
  have h2 := hN n (by omega)
  refine Rat.not_lt.mp fun hlt => ?_
  have := Rat.mul_nonneg (show 0 ≤ u n - μ by grind) (show 0 ≤ -v n by grind)
  have := Rat.mul_pos hμ (show 0 < -δ - v n by grind)
  grind

/-! ## The partial sums in the limit -/

theorem trig_bounded (q : Rat) : LimBounded (sinSum q) ∧ LimBounded (cosSum q) := by
  obtain ⟨N, hN⟩ := trig_norm q (δ := 1) (by decide)
  have h := fun n hn => trig_range (by decide) (hN n hn)
  exact ⟨⟨1 + 1, by decide +kernel, N, fun n hn => (h n hn).1⟩, ⟨1 + 1, by decide +kernel, N, fun n hn => (h n hn).2⟩⟩

/-- A linear property of a certificate holds in the limit. -/
theorem TrigCert.linear {q α β γ : Rat} (h : TrigCert q fun s c => 0 ≤ α * s + β * c + γ) :
    LimNonneg fun n => α * sinSum q n + β * cosSum q n + γ := by
  intro δ hδ
  obtain ⟨d, hd, e⟩ := exists_share (K := α.abs + β.abs + 1) hδ (by
    have := Rat.abs_nonneg (x := α); have := Rat.abs_nonneg (x := β); grind)
  obtain ⟨N, hN⟩ := h.near hd
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨s, c, hP, hs, hc⟩ := hN n hn
  have m1 := (mul_abs_le (abs_bounds α) hs).2
  have m2 := (mul_abs_le (abs_bounds β) hc).2
  grind

/-- A cosine with a certified sign and distance from zero. -/
theorem TrigCert.limPos {q σ μ : Rat} (hμ : 0 < μ) (h : TrigCert q fun _ c => μ ≤ σ * c) :
    LimPos fun n => σ * cosSum q n := by
  have h := (h.imp (Q := fun s c => 0 ≤ 0 * s + σ * c + -μ) fun s c hc => by grind).linear
  obtain ⟨N, hN⟩ := h (μ / 2) (by grind)
  exact ⟨μ / 2, by grind, N, fun n hn => by have := hN n hn; grind⟩

/-- The sine of a step in `[0, 1]` is not negative. -/
theorem sin_step {h : Rat} (h0 : 0 ≤ h) (h1 : h ≤ 1) : LimNonneg (sinSum h) := by
  have hh := (mul_abs_le (a := h) (b := h) (A := 1) (B := 1) (by grind) (by grind)).2
  have c : TrigCert h fun s c => 0 ≤ 1 * s + 0 * c + 0 := by
    refine ⟨0, Rat.le_trans hh (by decide +kernel), fun s c hb => ?_⟩
    obtain ⟨t, t0, _, rfl⟩ := hb.sin
    have e : expTerm h (4 * 0 + 1) = h := by simp only [expTerm, Rat.div_def]; grind
    have := Rat.mul_nonneg t0 h0
    rw [e, sinSum]; grind
  exact c.linear.congr fun n => by grind

/-- `P` holds of `p` and `q` if it holds of the ends of every short interval in `[p, q]` and is
transitive there. -/
private theorem interval_steps {p q : Rat} (hpq : p ≤ q) {P : Rat → Rat → Prop}
    (step : ∀ a b, p ≤ a → a ≤ b → b ≤ q → b - a ≤ 1 → P a b)
    (trans : ∀ a b c, p ≤ a → a ≤ b → b ≤ c → c ≤ q → P a b → P b c → P a c) : P p q := by
  obtain ⟨K, _, hK⟩ := ExpIndex.exists (q - p)
  have : ∀ K : Nat, ∀ b, p ≤ b → b ≤ q → b - p ≤ K → P p b := by
    intro K
    induction K with
    | zero => exact fun b h1 h2 h3 => step p b Rat.le_refl h1 h2 (by grind)
    | succ K ih =>
      intro b h1 h2 h3
      push_cast at h3
      by_cases hb : b - p ≤ 1
      · exact step p b Rat.le_refl h1 h2 hb
      · exact trans p (b - 1) b Rat.le_refl (by grind) (by grind) h2
          (ih (b - 1) (by grind) (by grind) (by grind)) (step (b - 1) b (by grind) (by grind) h2 (by grind))
  exact this K q hpq Rat.le_refl (Rat.le_of_lt hK)

/-- **`α sin + β cos` rises where its derivative is certified not to be negative.** -/
theorem trig_rises {α β p q : Rat} (hpq : p ≤ q)
    (h : ∀ t, p ≤ t → t ≤ q → TrigCert t fun s c => 0 ≤ α * c - β * s) :
    LimNonneg fun n => α * sinSum q n + β * cosSum q n - (α * sinSum p n + β * cosSum p n) := by
  refine interval_steps hpq (P := fun a b => LimNonneg fun n =>
    α * sinSum b n + β * cosSum b n - (α * sinSum a n + β * cosSum a n)) ?_ ?_
  · intro a b ha hab hb h1
    -- `b = m + d` and `a = m - d`
    have hd : (b - a) / 2 * 2 = b - a := Rat.div_mul_cancel (by decide)
    obtain ⟨d, m, rfl, rfl⟩ : ∃ d m, b = m + d ∧ a = m + -d := ⟨(b - a) / 2, (a + b) / 2, by grind, by grind⟩
    have hs := sin_step (h := d) (by grind) (by grind)
    have hm := ((h m (by grind) (by grind)).imp
      (Q := fun s c => 0 ≤ -β * s + α * c + 0) fun s c h => by grind).linear
    have b1 := trig_bounded m
    have prod := hm.mul hs
      ((((LimBounded.const (-β)).mul b1.1).add ((LimBounded.const α).mul b1.2)).add (.const 0)) (trig_bounded d).1
    have z1 : LimZero _ := fun δ hδ => (trig_add m d hδ).imp fun _ h n hn => (h n hn).1
    have z2 : LimZero _ := fun δ hδ => (trig_add m d hδ).imp fun _ h n hn => (h n hn).2
    have z3 : LimZero _ := fun δ hδ => (trig_add m (-d) hδ).imp fun _ h n hn => (h n hn).1
    have z4 : LimZero _ := fun δ hδ => (trig_add m (-d) hδ).imp fun _ h n hn => (h n hn).2
    refine ((((((prod.add prod).add (z1.mul_const (-β)).nonneg).add (z2.mul_const (-α)).nonneg).add
      (z3.mul_const β).nonneg).add (z4.mul_const α).nonneg)).congr fun n => ?_
    simp only [trig_neg]
    grind
  · intro a b c _ _ _ _ h1 h2
    exact (h1.add h2).congr fun n => by grind

/-- **A tangent rises where the cosine has one certified sign**: `tan p ≤ tan q`, without the
divisions. -/
theorem tan_rises {σ p q : Rat} (hpq : p ≤ q)
    (h : ∀ t, p ≤ t → t ≤ q → LimPos fun n => σ * cosSum t n) :
    LimNonneg fun n => sinSum q n * cosSum p n - cosSum q n * sinSum p n := by
  refine interval_steps hpq (P := fun a b => LimNonneg fun n =>
    sinSum b n * cosSum a n - cosSum b n * sinSum a n) ?_ ?_
  · intro a b _ hab _ h1
    have z : LimZero _ := fun δ hδ => (trig_add b (-a) hδ).imp fun _ h n hn => (h n hn).2
    refine ((sin_step (h := b + -a) (by grind) (by grind)).add z.nonneg).congr fun n => ?_
    simp only [trig_neg]
    grind
  · intro a b c ha hab hbc hc h1 h2
    have bd {x y : Rat} : LimBounded fun n => sinSum x n * cosSum y n - cosSum x n * sinSum y n :=
      (((trig_bounded x).1.mul (trig_bounded y).2).add
        ((LimBounded.const (-1)).mul ((trig_bounded x).2.mul (trig_bounded y).1))).congr fun n => by grind
    have bσ (x : Rat) : LimBounded fun n => σ * cosSum x n := (LimBounded.const σ).mul (trig_bounded x).2
    have pa := (h a ha (by grind)).nonneg.mul h2 (bσ a) bd
    have pc := (h c (by grind) hc).nonneg.mul h1 (bσ c) bd
    exact ((pa.add pc).congr (v := fun n => σ * cosSum b n * (sinSum c n * cosSum a n - cosSum c n * sinSum a n))
      fun n => by grind).cancel (h b (by grind) (by grind))

end Zig
