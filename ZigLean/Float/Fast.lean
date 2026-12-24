import ZigLean.Float.Error

/-!
# The permitted results of fast-math arithmetic (F03)

`@setFloatMode(.optimized)` lets the compiler reassociate, commute and contract `+ - *` and negation
over a whole connected region of flagged operations (docs/research/F03.md §What the flags permit).
So a flagged value is not one float: it is the expression it computes, an `FExpr` over the region's
**leaves** (the floats that no flagged operation made), and `Permitted e r` says which floats `r` a
use of it may see.

* `FExpr.real` is the exact value, `abs` the same expression over the leaves' magnitudes, `abs1` over
  `max |x| 1`, and `size` the number of roundings.
* `Permitted e r`: `r` is finite and `|r - real e| ≤ err e` with
  `err e = ((1 + u)^n - 1)·abs e + (1 + u)^n·((1 + η)^n - 1)·abs1 e`, `n = size e` (`err_eq`). The
  first part is the relative error of `n` roundings. The second is the underflow error: about `n·η`,
  scaled by the factors that an underflowed product meets later (`abs1`). A term without the leaves
  excludes the strict result (docs/architecture-audit/2026-12-08-f03-envelope.md, E1). The sign of a
  zero is free.
* `Fits e`: the leaves are finite and no association overflows. `abs e` does not bound a partial
  product (`(a·b)·c` with `a = b = 2^1000`, `c = 2^-1000`), `abs1 e` bounds all of them.
* `Evaluates e n r`: `r` is a result of evaluating `e` with IEEE operations of any format schedule,
  each product that feeds a sum fused or not, with at most `n` roundings on a path. The sign of
  every intermediate zero is free.
* `Rewrites e e'`: `e'` has the exact value of `e` and no larger magnitudes. It holds for
  association, commutation, the laws of negation and distribution, in both directions and at every
  place of an expression.

**Soundness**, `permitted_of_evaluates`: an evaluation of any `e'` with `Rewrites e e'` and no more
roundings on a path than `e` has operations gives a `Permitted` result of `e`. `Rearranged` is the
instance that the flags name: every evaluation of every association, commutation and contraction
(`Rearranged.permitted`); the strict result is one (`permitted_eval`).

These are theorems about IEEE evaluations. That a compiler produces one of them is the proposed premise
MTH-09, not accepted yet (`ZigLean/Float/FastOps.lean`, Open premise).
-/

namespace Zig

/-- What a region of flagged operations computes, over the floats that enter it. -/
inductive FExpr (fmt : FloatFmt) where
  /-- A float that no flagged operation made: a parameter, a load, a constant, a strict result. -/
  | leaf (x : Float fmt)
  | add (a b : FExpr fmt)
  | sub (a b : FExpr fmt)
  | mul (a b : FExpr fmt)
  | neg (a : FExpr fmt)
  deriving DecidableEq, Repr

namespace FExpr

variable {fmt : FloatFmt}

instance : Inhabited (FExpr fmt) := ⟨.leaf default⟩

/-- The value of a leaf; `0` for NaN and infinity, which `finite` excludes. -/
def leafVal (x : Float fmt) : Rat := x.toRat?.getD 0

/-- `max |v| 1`: the factor by which a leaf can scale an earlier underflow error. -/
def weight (v : Rat) : Rat := if v.abs ≤ 1 then 1 else v.abs

/-- The exact value. -/
def real : FExpr fmt → Rat
  | leaf x => leafVal x
  | add a b => a.real + b.real
  | sub a b => a.real - b.real
  | mul a b => a.real * b.real
  | neg a => -a.real

/-- The sum of the magnitudes of the monomials: the same expression over `|x|`. -/
def abs : FExpr fmt → Rat
  | leaf x => (leafVal x).abs
  | add a b | sub a b => a.abs + b.abs
  | mul a b => a.abs * b.abs
  | neg a => a.abs

/-- The same expression over `max |x| 1`. It is at least the `abs1` of every partial result of every
association, and at least 1. -/
def abs1 : FExpr fmt → Rat
  | leaf x => weight (leafVal x)
  | add a b | sub a b => a.abs1 + b.abs1
  | mul a b => a.abs1 * b.abs1
  | neg a => a.abs1

/-- The number of operations that round. -/
def size : FExpr fmt → Nat
  | leaf _ => 0
  | add a b | sub a b | mul a b => a.size + b.size + 1
  | neg a => a.size

/-- Every leaf is finite. -/
def finite : FExpr fmt → Bool
  | leaf x => x.isFinite
  | add a b | sub a b | mul a b => a.finite && b.finite
  | neg a => a.finite

/-- The strict IEEE result, operation by operation as written. -/
def eval : FExpr fmt → Float fmt
  | leaf x => x
  | add a b => a.eval.add b.eval
  | sub a b => a.eval.sub b.eval
  | mul a b => a.eval.mul b.eval
  | neg a => a.eval.neg

/-! ## The envelope -/

/-- A bound for the magnitude after `n` roundings of a value with magnitude sum `S` and weighted sum
`T`: `(1 + u)^n·(S + ((1 + η)^n - 1)·T)`. -/
def grow (u η : Rat) (n : Nat) (S T : Rat) : Rat := (1 + u) ^ n * (S + ((1 + η) ^ n - 1) * T)

/-- The error bound of the envelope. -/
def err (e : FExpr fmt) : Rat :=
  grow fmt.unitRoundoff fmt.underflowError e.size e.abs e.abs1 - e.abs

/-- `r` is a permitted result of the expression `e`. -/
def Permitted (e : FExpr fmt) (r : Float fmt) : Prop :=
  ∃ q, r.toRat? = some q ∧ q - e.real ≤ e.err ∧ e.real - q ≤ e.err

instance (e : FExpr fmt) (r : Float fmt) : Decidable (e.Permitted r) :=
  match h : r.toRat? with
  | none => isFalse fun ⟨_, hq, _⟩ => by rw [h] at hq; cases hq
  | some q =>
    if hb : q - e.real ≤ e.err ∧ e.real - q ≤ e.err then isTrue ⟨q, h, hb⟩
    else isFalse fun ⟨q', hq, hb'⟩ => by rw [h] at hq; cases hq; exact hb hb'

/-- The bound of every intermediate result of every association with at most `n` roundings on a
path stays below the overflow threshold; without a rounding there is nothing to bound. -/
def NoOverflow (fmt : FloatFmt) (n : Nat) (T : Rat) : Prop :=
  n = 0 ∨ ((1 + fmt.unitRoundoff) * (1 + fmt.underflowError)) ^ n * T < fmt.overflowBound

instance (n : Nat) (T : Rat) : Decidable (NoOverflow fmt n T) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- The leaves are finite and no association overflows. -/
def Fits (e : FExpr fmt) : Prop := e.finite = true ∧ NoOverflow fmt e.size e.abs1

instance (e : FExpr fmt) : Decidable e.Fits := inferInstanceAs (Decidable (_ ∧ _))

/-! ## Arithmetic of the envelope -/

private theorem abs_bounds (v : Rat) : 0 ≤ v.abs ∧ -v.abs ≤ v ∧ v ≤ v.abs := by
  rcases Rat.le_total (a := 0) (b := v) with h | h
  · rw [Rat.abs_of_nonneg h]; grind
  · rw [Rat.abs_of_nonpos h]; grind

theorem weight_bounds (v : Rat) : v.abs ≤ weight v ∧ 1 ≤ weight v := by
  unfold weight
  split <;> grind

theorem one_le_pow {ρ : Rat} (hρ : 1 ≤ ρ) (k : Nat) : 1 ≤ ρ ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Rat.pow_succ]
    have := Rat.mul_le_mul_of_nonneg_left hρ (Rat.le_trans (by decide) ih)
    grind

private theorem pow_le_pow {ρ : Rat} (hρ : 1 ≤ ρ) {k n : Nat} (h : k ≤ n) : ρ ^ k ≤ ρ ^ n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Lean.Grind.Semiring.pow_add]
  have := Rat.mul_le_mul_of_nonneg_left (one_le_pow hρ j) (Rat.le_trans (by decide) (one_le_pow hρ k))
  grind

private theorem lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c := by grind

private theorem mul_le_mul' {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) (hc : 0 ≤ c) (hb : 0 ≤ b) :
    a * c ≤ b * d :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h1 hc) (Rat.mul_le_mul_of_nonneg_left h2 hb)

section
variable {u η : Rat} (hu : 0 ≤ u) (hη : 0 ≤ η)
include hu hη

private theorem grow_mono {n m : Nat} {S S' T T' : Rat} (hnm : n ≤ m) (hS : 0 ≤ S) (hSS : S ≤ S')
    (hT : 0 ≤ T) (hTT : T ≤ T') : grow u η n S T ≤ grow u η m S' T' := by
  have g1 := one_le_pow (ρ := 1 + u) (by grind) n
  have g2 := pow_le_pow (ρ := 1 + u) (by grind) hnm
  have h1 := one_le_pow (ρ := 1 + η) (by grind) n
  have h2 := pow_le_pow (ρ := 1 + η) (by grind) hnm
  have h3 := mul_le_mul' (a := (1 + η) ^ n - 1) (b := (1 + η) ^ m - 1) (by grind) hTT hT (by grind)
  have h4 : 0 ≤ ((1 + η) ^ n - 1) * T := Rat.mul_nonneg (by grind) hT
  exact mul_le_mul' g2 (by grind) (by grind) (by grind)

private theorem le_grow {n : Nat} {S T : Rat} (hS : 0 ≤ S) (hT : 0 ≤ T) : S ≤ grow u η n S T := by
  have := grow_mono hu hη (Nat.zero_le n) hS Rat.le_refl hT Rat.le_refl
  simp only [grow, Rat.pow_zero] at this ⊢
  grind

/-- Two results that meet in a sum. -/
private theorem grow_add {n m : Nat} {Sa Ta Sb Tb : Rat} (hSa : 0 ≤ Sa) (hTa : 0 ≤ Ta) (hSb : 0 ≤ Sb)
    (hTb : 0 ≤ Tb) :
    grow u η n Sa Ta + grow u η m Sb Tb ≤ grow u η (Max.max n m) (Sa + Sb) (Ta + Tb) := by
  have h1 := grow_mono hu hη (Nat.le_max_left n m) hSa Rat.le_refl hTa Rat.le_refl
  have h2 := grow_mono hu hη (Nat.le_max_right n m) hSb Rat.le_refl hTb Rat.le_refl
  unfold grow at *
  grind

/-- Two results that meet in a product: the relative errors add up, and each underflow error is
scaled by the other factor. -/
private theorem grow_mul {n m : Nat} {Sa Ta Sb Tb : Rat} (hSa : 0 ≤ Sa) (hSTa : Sa ≤ Ta) (hSb : 0 ≤ Sb)
    (hSTb : Sb ≤ Tb) :
    grow u η n Sa Ta * grow u η m Sb Tb ≤ grow u η (n + m) (Sa * Sb) (Ta * Tb) := by
  have g1 := one_le_pow (ρ := 1 + u) (by grind) n
  have g2 := one_le_pow (ρ := 1 + u) (by grind) m
  have h1 := one_le_pow (ρ := 1 + η) (by grind) n
  have h2 := one_le_pow (ρ := 1 + η) (by grind) m
  unfold grow
  rw [Lean.Grind.Semiring.pow_add, Lean.Grind.Semiring.pow_add]
  generalize (1 + u) ^ n = G at *
  generalize (1 + u) ^ m = G' at *
  generalize hH : (1 + η) ^ n = H at *
  generalize hH' : (1 + η) ^ m = H' at *
  have hG : 0 ≤ G * G' := Rat.mul_nonneg (by grind) (by grind)
  -- `(Sa + h·Ta)·(Sb + h'·Tb) ≤ Sa·Sb + (h + h' + h·h')·Ta·Tb`.
  have k1 := Rat.mul_le_mul_of_nonneg_left (mul_le_mul' hSTa (Rat.le_refl (a := Tb)) (by grind) (by grind))
    (show 0 ≤ H' - 1 by grind)
  have k2 := Rat.mul_le_mul_of_nonneg_left (mul_le_mul' (Rat.le_refl (a := Ta)) hSTb hSb (by grind))
    (show 0 ≤ H - 1 by grind)
  have k3 : (Sa + (H - 1) * Ta) * (Sb + (H' - 1) * Tb) ≤ Sa * Sb + (H * H' - 1) * (Ta * Tb) := by grind
  have := Rat.mul_le_mul_of_nonneg_left k3 hG
  grind

/-- One more rounding. -/
private theorem grow_round {n : Nat} {S T : Rat} (hT : 1 ≤ T) :
    (1 + u) * grow u η n S T + η ≤ grow u η (n + 1) S T := by
  have g := one_le_pow (ρ := 1 + u) (by grind) (n + 1)
  have h := one_le_pow (ρ := 1 + η) (by grind) n
  have k1 := mul_le_mul' (mul_le_mul' g h (by decide) (by grind)) hT (by decide)
    (Rat.mul_nonneg (by grind) (by grind))
  have k2 := Rat.mul_le_mul_of_nonneg_right k1 hη
  unfold grow
  rw [Rat.pow_succ (1 + η)]
  rw [Rat.pow_succ] at k2 ⊢
  grind

omit hη in
private theorem grow_le_overflow {n : Nat} {S T : Rat} (hST : S ≤ T) :
    grow u η n S T ≤ ((1 + u) * (1 + η)) ^ n * T := by
  have g := one_le_pow (ρ := 1 + u) (by grind) n
  have := Rat.mul_le_mul_of_nonneg_left
    (show S + ((1 + η) ^ n - 1) * T ≤ (1 + η) ^ n * T by grind) (show 0 ≤ (1 + u) ^ n by grind)
  rw [Lean.Grind.CommSemiring.mul_pow]
  unfold grow
  grind

end

/-! ## The structural sums -/

theorem abs_nonneg (e : FExpr fmt) : 0 ≤ e.abs := by
  induction e with
  | leaf x => exact (abs_bounds _).1
  | add a b ha hb | sub a b ha hb => simp only [abs]; grind
  | mul a b ha hb => exact Rat.mul_nonneg ha hb
  | neg a ha => exact ha

theorem real_bounds (e : FExpr fmt) : -e.abs ≤ e.real ∧ e.real ≤ e.abs := by
  induction e with
  | leaf x => exact (abs_bounds _).2
  | add a b ha hb | sub a b ha hb => simp only [abs, real]; grind
  | mul a b ha hb => exact mul_abs_le ha hb
  | neg a ha => simp only [abs, real]; grind

theorem abs1_bounds (e : FExpr fmt) : e.abs ≤ e.abs1 ∧ 1 ≤ e.abs1 := by
  induction e with
  | leaf x => exact weight_bounds _
  | add a b ha hb | sub a b ha hb => simp only [abs, abs1]; grind
  | mul a b ha hb =>
    exact ⟨mul_le_mul' ha.1 hb.1 b.abs_nonneg (by grind),
      by have := mul_le_mul' ha.2 hb.2 (by decide) (by grind); simp only [abs1]; grind⟩
  | neg a ha => exact ha

theorem abs1_nonneg (e : FExpr fmt) : 0 ≤ e.abs1 := Rat.le_trans (by decide) e.abs1_bounds.2

/-- The error bound, its relative and its underflow part. -/
theorem err_eq (e : FExpr fmt) : e.err = ((1 + fmt.unitRoundoff) ^ e.size - 1) * e.abs +
    (1 + fmt.unitRoundoff) ^ e.size * ((1 + fmt.underflowError) ^ e.size - 1) * e.abs1 := by
  unfold err grow
  grind

/-- `(1 + x)^n ≤ 1 / (1 - n·x)`: the usual form of an accumulated relative error. -/
theorem one_add_pow_le {x : Rat} (hx : 0 ≤ x) {n : Nat} (hn : n * x < 1) :
    (1 + x) ^ n ≤ 1 / (1 - n * x) := by
  have key : ∀ k : Nat, k ≤ n → (1 + x) ^ k * (1 - k * x) ≤ 1 := by
    intro k
    induction k with
    | zero => intro _; simp only [Rat.pow_zero]; grind
    | succ k ih =>
      intro hk
      have h1 := one_le_pow (ρ := 1 + x) (by grind) k
      have h2 := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ (1 + x) ^ k by grind)
        (Rat.natCast_nonneg (a := k + 1))) (Rat.mul_nonneg hx hx)
      have := ih (by omega)
      rw [Rat.pow_succ]
      push_cast at h2 ⊢
      grind
  have hpos : 0 < 1 - n * x := by grind
  have := Rat.mul_le_mul_of_nonneg_right (key n (Nat.le_refl _)) (Rat.le_of_lt (Rat.inv_pos.mpr hpos))
  rw [Rat.mul_assoc, Rat.mul_inv_cancel _ (by grind)] at this
  rw [Rat.div_def]
  grind

/-- The error bound with `γ = n·u / (1 - n·u)`: at most `γ·abs e` plus the underflow part
`(1 + γ)·γ'·abs1 e`, `γ' = n·η / (1 - n·η)`. -/
theorem err_le (e : FExpr fmt) (hu : e.size * fmt.unitRoundoff < 1)
    (hη : e.size * fmt.underflowError < 1) :
    e.err ≤ (1 / (1 - e.size * fmt.unitRoundoff) - 1) * e.abs +
      1 / (1 - e.size * fmt.unitRoundoff) * (1 / (1 - e.size * fmt.underflowError) - 1) * e.abs1 := by
  have h1 := one_add_pow_le (Rat.le_of_lt (FloatFmt.unitRoundoff_pos fmt)) hu
  have h2 := one_add_pow_le (Rat.le_of_lt (FloatFmt.underflowError_pos fmt)) hη
  have g1 := one_le_pow (ρ := 1 + fmt.unitRoundoff) (by have := FloatFmt.unitRoundoff_pos fmt; grind) e.size
  have g2 := one_le_pow (ρ := 1 + fmt.underflowError)
    (by have := FloatFmt.underflowError_pos fmt; grind) e.size
  rw [err_eq]
  have h3 := Rat.mul_le_mul_of_nonneg_right h1 e.abs_nonneg
  have h4 := Rat.mul_le_mul_of_nonneg_right (mul_le_mul' h1
    (show (1 + fmt.underflowError) ^ e.size - 1 ≤ 1 / (1 - e.size * fmt.underflowError) - 1 by grind)
    (by grind) (by grind)) e.abs1_nonneg
  grind

/-- A path with fewer roundings and smaller sums overflows less. -/
private theorem NoOverflow.mono {n m : Nat} {T T' : Rat} (h : NoOverflow fmt m T') (hnm : n ≤ m)
    (hT : 0 ≤ T) (hTT : T ≤ T') : NoOverflow fmt n T := by
  have hu := FloatFmt.unitRoundoff_pos fmt
  have hη := FloatFmt.underflowError_pos fmt
  have hρ : 1 ≤ (1 + fmt.unitRoundoff) * (1 + fmt.underflowError) := by
    have := Rat.mul_pos hu hη
    grind
  rcases h with h | h
  · exact .inl (by omega)
  · refine .inr (lt_of_le_of_lt (mul_le_mul' (pow_le_pow hρ hnm) hTT hT ?_) h)
    exact Rat.le_trans (by decide) (one_le_pow hρ m)

/-- A factor's weighted sum is at most the product's. -/
private theorem le_mul_abs1 (a b : FExpr fmt) : a.abs1 ≤ a.abs1 * b.abs1 ∧ b.abs1 ≤ a.abs1 * b.abs1 := by
  have ha := a.abs1_bounds.2
  have hb := b.abs1_bounds.2
  have h1 := Rat.mul_le_mul_of_nonneg_left hb (show 0 ≤ a.abs1 by grind)
  have h2 := Rat.mul_le_mul_of_nonneg_right ha (show 0 ≤ b.abs1 by grind)
  grind

/-- A part of an expression that fits also fits. -/
theorem Fits.of_le {e e' : FExpr fmt} (h : e.Fits) (hf : e'.finite = true) (hn : e'.size ≤ e.size)
    (hT : e'.abs1 ≤ e.abs1) : e'.Fits := ⟨hf, h.2.mono hn e'.abs1_nonneg hT⟩

theorem Fits.add {a b : FExpr fmt} (h : (FExpr.add a b).Fits) : a.Fits ∧ b.Fits := by
  have hf := h.1
  simp only [finite, Bool.and_eq_true] at hf
  have ha := a.abs1_nonneg
  have hb := b.abs1_nonneg
  exact ⟨h.of_le hf.1 (by simp only [size]; omega) (by simp only [abs1]; grind),
    h.of_le hf.2 (by simp only [size]; omega) (by simp only [abs1]; grind)⟩

theorem Fits.sub {a b : FExpr fmt} (h : (FExpr.sub a b).Fits) : a.Fits ∧ b.Fits := Fits.add h

theorem Fits.mul {a b : FExpr fmt} (h : (FExpr.mul a b).Fits) : a.Fits ∧ b.Fits := by
  have hf := h.1
  simp only [finite, Bool.and_eq_true] at hf
  exact ⟨h.of_le hf.1 (by simp only [size]; omega) (le_mul_abs1 a b).1,
    h.of_le hf.2 (by simp only [size]; omega) (le_mul_abs1 a b).2⟩

/-! ## Evaluations -/

/-- `r` is a result of evaluating `e` with IEEE operations, with at most `n` roundings on the way of
a leaf into `r`. A product that feeds a sum may be fused into it (LLVM's `contract`), with either
fused operation of the targets (`Float.fma`, `Float.fmaFused`). It counts as the two operations it
replaces: `f16` and `f80` have targets that round it twice. `same` makes the sign of every zero free
(`nsz`); it also covers an operation that changes no value (`x + 0`, `x·1`). -/
inductive Evaluates : FExpr fmt → Nat → Float fmt → Prop where
  | leaf (x : Float fmt) : Evaluates (leaf x) 0 x
  | add {a b n m x y} : Evaluates a n x → Evaluates b m y →
      Evaluates (add a b) (Max.max n m + 1) (x.add y)
  | sub {a b n m x y} : Evaluates a n x → Evaluates b m y →
      Evaluates (sub a b) (Max.max n m + 1) (x.sub y)
  | mul {a b n m x y} : Evaluates a n x → Evaluates b m y → Evaluates (mul a b) (n + m + 1) (x.mul y)
  | neg {a n x} : Evaluates a n x → Evaluates (neg a) n x.neg
  | fma {a b c n m k x y z} : Evaluates a n x → Evaluates b m y → Evaluates c k z →
      Evaluates (.add (.mul a b) c) (Max.max (n + m) k + 2) (x.fma y z)
  | fmaFused {a b c n m k x y z} : Evaluates a n x → Evaluates b m y → Evaluates c k z →
      Evaluates (.add (.mul a b) c) (Max.max (n + m) k + 2) (x.fmaFused y z)
  | same {e n r r'} : Evaluates e n r → r'.toRat? = r.toRat? → Evaluates e n r'

/-- No path of an evaluation has more roundings than the expression has operations. -/
theorem Evaluates.count_le {e : FExpr fmt} {n : Nat} {r : Float fmt} (h : Evaluates e n r) :
    n ≤ e.size := by
  induction h with
  | leaf => exact Nat.le_refl _
  | neg _ ih | same _ _ ih => exact ih
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | mul _ _ ih1 ih2 => simp only [size]; omega
  | fma _ _ _ ih1 ih2 ih3 | fmaFused _ _ _ ih1 ih2 ih3 => simp only [size]; omega

/-- Adding a zero leaves an evaluation as it is: the start value of a vectorized reduction's
other lanes. -/
theorem Evaluates.add_zero {e : FExpr fmt} {n : Nat} {x z : Float fmt} {q : Rat} (h : Evaluates e n x)
    (hx : x.toRat? = some q) (hz : z.toRat? = some 0) : Evaluates e n (x.add z) := by
  refine h.same ?_
  obtain ⟨sa, ma, ea, hxc, rfl⟩ := exists_finite_of_toRat? hx
  obtain ⟨sb, mb, eb, hzc, h0⟩ := exists_finite_of_toRat? hz
  unfold Float.add
  rw [hxc, hzc]
  dsimp only
  rw [h0, Rat.add_zero, hx]
  by_cases hm : ma = 0
  · simp only [hm, finiteToRat_zero, roundRat_zero]
    simp [Float.toRat?, classify_zero, finiteToRat_zero]
  · have hne := finiteToRat_ne_zero sa hm ea
    have hs := finiteToRat_lt_zero_iff sa hm ea
    simp only [hne, ite_false, show decide (finiteToRat sa ma ea < 0) = sa by cases sa <;> simp_all]
    exact (roundRat_toRat_of_classify hxc hm sa).1.trans hx

/-- The strict result is an evaluation. -/
theorem evaluates_eval (e : FExpr fmt) : ∃ n, Evaluates e n e.eval := by
  induction e with
  | leaf x => exact ⟨_, .leaf x⟩
  | add a b ha hb => exact ⟨_, .add ha.choose_spec hb.choose_spec⟩
  | sub a b ha hb => exact ⟨_, .sub ha.choose_spec hb.choose_spec⟩
  | mul a b ha hb => exact ⟨_, .mul ha.choose_spec hb.choose_spec⟩
  | neg a ha => exact ⟨_, .neg ha.choose_spec⟩

/-- One rounding (or two, for a fused operation) of a value that is within the envelope. -/
private theorem round_step {r : Float fmt} {q v S T X : Rat} {n : Nat}
    (hr : ∃ w, r.toRat? = some w ∧ w - q ≤ fmt.unitRoundoff * X + fmt.underflowError ∧
      q - w ≤ fmt.unitRoundoff * X + fmt.underflowError)
    (hq : q - v ≤ X - S ∧ v - q ≤ X - S)
    (hX : X ≤ grow fmt.unitRoundoff fmt.underflowError n S T) (hT : 1 ≤ T) :
    ∃ w, r.toRat? = some w ∧
      w - v ≤ grow fmt.unitRoundoff fmt.underflowError (n + 1) S T - S ∧
      v - w ≤ grow fmt.unitRoundoff fmt.underflowError (n + 1) S T - S := by
  have hu := Rat.le_of_lt (FloatFmt.unitRoundoff_pos fmt)
  have hη := Rat.le_of_lt (FloatFmt.underflowError_pos fmt)
  obtain ⟨w, hw, h1, h2⟩ := hr
  have h3 := grow_round hu hη (n := n) (S := S) hT
  have h4 := Rat.mul_le_mul_of_nonneg_left hX (show 0 ≤ 1 + fmt.unitRoundoff by grind)
  exact ⟨w, hw, by grind, by grind⟩

/-- `Float.fmaFused` on `f16` rounds the exact value once. -/
private theorem fmaFused_error_f16 {x y z : Float .f16} {a b c A : Rat} (hx : x.toRat? = some a)
    (hy : y.toRat? = some b) (hz : z.toRat? = some c) (hlo : -A ≤ a * b + c) (hhi : a * b + c ≤ A)
    (hov : A < FloatFmt.f16.overflowBound) :
    ∃ r, (x.fmaFused y z).toRat? = some r ∧
      r - (a * b + c) ≤ FloatFmt.f16.unitRoundoff * A + FloatFmt.f16.underflowError ∧
      (a * b + c) - r ≤ FloatFmt.f16.unitRoundoff * A + FloatFmt.f16.underflowError := by
  obtain ⟨sa, ma, ea, hxc, rfl⟩ := exists_finite_of_toRat? hx
  obtain ⟨sb, mb, eb, hyc, rfl⟩ := exists_finite_of_toRat? hy
  obtain ⟨sc, mc, ec, hzc, rfl⟩ := exists_finite_of_toRat? hz
  unfold Float.fmaFused
  rw [hxc, hyc, hzc]
  exact roundRat_error .f16 (fun hq => by simp only [hq, ↓reduceIte]) hlo hhi hov

/-- One rounding stays below two. -/
private theorem two_steps {r : Float fmt} {q v S T X : Rat} {n : Nat}
    (hr : ∃ w, r.toRat? = some w ∧ w - q ≤ fmt.unitRoundoff * X + fmt.underflowError ∧
      q - w ≤ fmt.unitRoundoff * X + fmt.underflowError)
    (hq : q - v ≤ X - S ∧ v - q ≤ X - S)
    (hX : X ≤ grow fmt.unitRoundoff fmt.underflowError n S T) (hS : 0 ≤ S) (hT : 1 ≤ T) :
    ∃ w, r.toRat? = some w ∧
      w - v ≤ grow fmt.unitRoundoff fmt.underflowError (n + 2) S T - S ∧
      v - w ≤ grow fmt.unitRoundoff fmt.underflowError (n + 2) S T - S := by
  have hu := Rat.le_of_lt (FloatFmt.unitRoundoff_pos fmt)
  have hη := Rat.le_of_lt (FloatFmt.underflowError_pos fmt)
  obtain ⟨w, hw, h1, h2⟩ := round_step hr hq hX hT
  have := grow_mono hu hη (show n + 1 ≤ n + 2 by omega) hS Rat.le_refl
    (Rat.le_trans (by decide) hT) Rat.le_refl
  exact ⟨w, hw, by grind, by grind⟩

/-- Two roundings, the first to a wider format with the constants `u'` and `η'`. -/
private theorem two_steps_wide {r : Float fmt} {q v S T X u' η' : Rat} {n : Nat}
    (hu' : u' ≤ fmt.unitRoundoff) (hη' : η' ≤ fmt.underflowError) (hX0 : 0 ≤ X)
    (hr : ∃ w, r.toRat? = some w ∧
      w - q ≤ (u' * X + η') + (fmt.unitRoundoff * (X + (u' * X + η')) + fmt.underflowError) ∧
      q - w ≤ (u' * X + η') + (fmt.unitRoundoff * (X + (u' * X + η')) + fmt.underflowError))
    (hq : q - v ≤ X - S ∧ v - q ≤ X - S)
    (hX : X ≤ grow fmt.unitRoundoff fmt.underflowError n S T) (hT : 1 ≤ T) :
    ∃ w, r.toRat? = some w ∧
      w - v ≤ grow fmt.unitRoundoff fmt.underflowError (n + 2) S T - S ∧
      v - w ≤ grow fmt.unitRoundoff fmt.underflowError (n + 2) S T - S := by
  have hu := Rat.le_of_lt (FloatFmt.unitRoundoff_pos fmt)
  have hη := Rat.le_of_lt (FloatFmt.underflowError_pos fmt)
  obtain ⟨w, hw, h1, h2⟩ := hr
  have h3 := grow_round hu hη (n := n) (S := S) hT
  have h4 := grow_round hu hη (n := n + 1) (S := S) hT
  have h5 := Rat.mul_le_mul_of_nonneg_left hX (show 0 ≤ 1 + fmt.unitRoundoff by grind)
  have h6 := Rat.mul_le_mul_of_nonneg_right hu' hX0
  have h7 : X + (u' * X + η') ≤ grow fmt.unitRoundoff fmt.underflowError (n + 1) S T := by grind
  have h8 := Rat.mul_le_mul_of_nonneg_left h7 (show 0 ≤ 1 + fmt.unitRoundoff by grind)
  exact ⟨w, hw, by grind, by grind⟩

/-- The exact product of two results within their envelopes. -/
private theorem mul_exact_bounds {u η Sa Ta Sb Tb a b qa qb : Rat} {n m : Nat} (hu : 0 ≤ u)
    (hη : 0 ≤ η) (hSa : 0 ≤ Sa) (hSTa : Sa ≤ Ta) (hSb : 0 ≤ Sb) (hSTb : Sb ≤ Tb)
    (ha : -Sa ≤ a ∧ a ≤ Sa) (hb : -Sb ≤ b ∧ b ≤ Sb)
    (hqa : qa - a ≤ grow u η n Sa Ta - Sa ∧ a - qa ≤ grow u η n Sa Ta - Sa)
    (hqb : qb - b ≤ grow u η m Sb Tb - Sb ∧ b - qb ≤ grow u η m Sb Tb - Sb) :
    (-(grow u η n Sa Ta * grow u η m Sb Tb) ≤ qa * qb ∧ qa * qb ≤ grow u η n Sa Ta * grow u η m Sb Tb) ∧
      (qa * qb - a * b ≤ grow u η n Sa Ta * grow u η m Sb Tb - Sa * Sb ∧
        a * b - qa * qb ≤ grow u η n Sa Ta * grow u η m Sb Tb - Sa * Sb) ∧
      grow u η n Sa Ta * grow u η m Sb Tb ≤ grow u η (n + m) (Sa * Sb) (Ta * Tb) := by
  have h1 := mul_abs_le (a := qa) (b := qb) (A := grow u η n Sa Ta) (B := grow u η m Sb Tb)
    (by grind) (by grind)
  have h2 := mul_sub_mul_le (a := qa) (b := qb) (a' := a) (b' := b) (A := grow u η n Sa Ta) (B' := Sb)
    (δa := grow u η n Sa Ta - Sa) (δb := grow u η m Sb Tb - Sb)
    (by grind) hb (by grind) (by grind)
  exact ⟨h1, by grind, grow_mul hu hη hSa hSTa hSb hSTb⟩

/-- What `NoOverflow` gives for the exact value before a rounding. -/
private theorem NoOverflow.lt {n k : Nat} {X S T : Rat} (h : NoOverflow fmt n T) (hn : n ≠ 0)
    (hk : k ≤ n) (hS : 0 ≤ S) (hST : S ≤ T)
    (hX : X ≤ grow fmt.unitRoundoff fmt.underflowError k S T) : X < fmt.overflowBound := by
  have hu := Rat.le_of_lt (FloatFmt.unitRoundoff_pos fmt)
  have hη := Rat.le_of_lt (FloatFmt.underflowError_pos fmt)
  have hT := Rat.le_trans hS hST
  have h1 := grow_mono hu hη hk hS Rat.le_refl hT Rat.le_refl
  have h2 := grow_le_overflow (η := fmt.underflowError) hu (n := n) hST
  have h3 := h.resolve_left hn
  exact lt_of_le_of_lt (Rat.le_trans hX (Rat.le_trans h1 h2)) h3

/-- A fused operation of three results within their envelopes. -/
private theorem fma_step {x y z : Float fmt} {a b c v S T X : Rat} {n : Nat}
    (hx : x.toRat? = some a) (hy : y.toRat? = some b) (hz : z.toRat? = some c)
    (hq : a * b + c - v ≤ X - S ∧ v - (a * b + c) ≤ X - S) (hv : -S ≤ v ∧ v ≤ S)
    (hX : X ≤ grow fmt.unitRoundoff fmt.underflowError n S T) (hS : 0 ≤ S) (hST : S ≤ T) (hT : 1 ≤ T)
    (hov : NoOverflow fmt (n + 2) T) (r : Float fmt) (hr : r = x.fma y z ∨ r = x.fmaFused y z) :
    ∃ w, r.toRat? = some w ∧
      w - v ≤ grow fmt.unitRoundoff fmt.underflowError (n + 2) S T - S ∧
      v - w ≤ grow fmt.unitRoundoff fmt.underflowError (n + 2) S T - S := by
  have hu := Rat.le_of_lt (FloatFmt.unitRoundoff_pos fmt)
  have hη := Rat.le_of_lt (FloatFmt.underflowError_pos fmt)
  have h3 := grow_round hu hη (n := n) (S := S) hT
  have h5 := Rat.mul_le_mul_of_nonneg_left hX (show 0 ≤ 1 + fmt.unitRoundoff by grind)
  have hX0 : 0 ≤ X := by grind
  -- Both roundings stay below the overflow threshold.
  have hov2 : (1 + fmt.unitRoundoff) * X + fmt.underflowError < fmt.overflowBound :=
    hov.lt (k := n + 1) (by omega) (by omega) hS hST (by grind)
  have hov1 : X < fmt.overflowBound := by
    have := Rat.mul_nonneg hu hX0
    grind
  have wide : ∀ mid : FloatFmt, mid.unitRoundoff ≤ fmt.unitRoundoff →
      mid.underflowError ≤ fmt.underflowError →
      X + (mid.unitRoundoff * X + mid.underflowError) < fmt.overflowBound := fun mid h1 h2 => by
    have := Rat.mul_le_mul_of_nonneg_right h1 hX0
    grind
  have one : ∀ {r : Float fmt}, (∃ w, r.toRat? = some w ∧
      w - (a * b + c) ≤ fmt.unitRoundoff * X + fmt.underflowError ∧
      (a * b + c) - w ≤ fmt.unitRoundoff * X + fmt.underflowError) → _ :=
    fun h => two_steps h hq hX hS hT
  have hfma : ∃ w, (x.fma y z).toRat? = some w ∧
      w - v ≤ grow fmt.unitRoundoff fmt.underflowError (n + 2) S T - S ∧
      v - w ≤ grow fmt.unitRoundoff fmt.underflowError (n + 2) S T - S := by
    by_cases h16 : fmt = .f16
    · subst h16
      have h1 : FloatFmt.f32.unitRoundoff ≤ FloatFmt.f16.unitRoundoff := by decide +kernel
      have h2 : FloatFmt.f32.underflowError ≤ FloatFmt.f16.underflowError := by decide +kernel
      have h4 : FloatFmt.f16.overflowBound ≤ FloatFmt.f32.overflowBound := by decide +kernel
      exact two_steps_wide h1 h2 hX0 (fma_error_f16 hx hy hz (by grind) (by grind) (by grind)
        (wide .f32 h1 h2)) hq hX hT
    by_cases h80 : fmt = .f80
    · subst h80
      have h1 : FloatFmt.f128.unitRoundoff ≤ FloatFmt.f80.unitRoundoff := by decide +kernel
      have h2 : FloatFmt.f128.underflowError ≤ FloatFmt.f80.underflowError := by decide +kernel
      have h4 : FloatFmt.f80.overflowBound ≤ FloatFmt.f128.overflowBound := by decide +kernel
      exact two_steps_wide h1 h2 hX0 (fma_error_f80 hx hy hz (by grind) (by grind) (by grind)
        (wide .f128 h1 h2)) hq hX hT
    · exact one (fma_error h16 h80 hx hy hz (by grind) (by grind) hov1)
  rcases hr with rfl | rfl
  · exact hfma
  · by_cases h16 : fmt = .f16
    · subst h16
      exact one (fmaFused_error_f16 hx hy hz (by grind) (by grind) hov1)
    · have : x.fmaFused y z = x.fma y z := by cases fmt <;> first | rfl | exact absurd rfl h16
      rw [this]
      exact hfma

/-- **Every evaluation stays within the envelope of its own rounding count.** -/
theorem Evaluates.error {e : FExpr fmt} {n : Nat} {r : Float fmt} (h : Evaluates e n r)
    (hf : e.finite = true) (hov : NoOverflow fmt n e.abs1) :
    ∃ q, r.toRat? = some q ∧
      q - e.real ≤ grow fmt.unitRoundoff fmt.underflowError n e.abs e.abs1 - e.abs ∧
      e.real - q ≤ grow fmt.unitRoundoff fmt.underflowError n e.abs e.abs1 - e.abs := by
  have hu := Rat.le_of_lt (FloatFmt.unitRoundoff_pos fmt)
  have hη := Rat.le_of_lt (FloatFmt.underflowError_pos fmt)
  induction h with
  | leaf x =>
    obtain ⟨q, hq⟩ : ∃ q, x.toRat? = some q := by
      unfold finite Float.isFinite at hf
      unfold Float.toRat?
      split at hf <;> simp_all
    refine ⟨q, hq, ?_, ?_⟩ <;> simp only [real, abs, leafVal, hq, grow, Option.getD_some] <;> grind
  | neg _ ih =>
    obtain ⟨q, hq, h1, h2⟩ := ih hf hov
    exact ⟨-q, toRat?_neg hq, by simp only [real, abs, abs1]; grind, by simp only [real, abs, abs1]; grind⟩
  | same _ hr ih => rw [hr]; exact ih hf hov
  | @add a b n m x y _ _ iha ihb =>
    simp only [finite, Bool.and_eq_true] at hf
    simp only [abs1] at hov
    have a0 := a.abs_nonneg; have a1 := a.abs1_bounds; have ar := a.real_bounds
    have b0 := b.abs_nonneg; have b1 := b.abs1_bounds; have br := b.real_bounds
    obtain ⟨qa, hqa, a2, a3⟩ := iha hf.1 (hov.mono (by omega) (by grind) (by grind))
    obtain ⟨qb, hqb, b2, b3⟩ := ihb hf.2 (hov.mono (by omega) (by grind) (by grind))
    have hX := grow_add hu hη (n := n) (m := m) a0 (Rat.le_trans a0 a1.1) b0 (Rat.le_trans b0 b1.1)
    simp only [real, abs, abs1]
    exact round_step (add_error hqa hqb (by grind) (by grind)
      (hov.lt (by omega) (by omega) (by grind) (by grind) hX)) (by grind) hX (by grind)
  | @sub a b n m x y _ _ iha ihb =>
    simp only [finite, Bool.and_eq_true] at hf
    simp only [abs1] at hov
    have a0 := a.abs_nonneg; have a1 := a.abs1_bounds; have ar := a.real_bounds
    have b0 := b.abs_nonneg; have b1 := b.abs1_bounds; have br := b.real_bounds
    obtain ⟨qa, hqa, a2, a3⟩ := iha hf.1 (hov.mono (by omega) (by grind) (by grind))
    obtain ⟨qb, hqb, b2, b3⟩ := ihb hf.2 (hov.mono (by omega) (by grind) (by grind))
    have hX := grow_add hu hη (n := n) (m := m) a0 (Rat.le_trans a0 a1.1) b0 (Rat.le_trans b0 b1.1)
    simp only [real, abs, abs1]
    exact round_step (sub_error hqa hqb (by grind) (by grind)
      (hov.lt (by omega) (by omega) (by grind) (by grind) hX)) (by grind) hX (by grind)
  | @mul a b n m x y _ _ iha ihb =>
    simp only [finite, Bool.and_eq_true] at hf
    simp only [abs1] at hov
    obtain ⟨qa, hqa, a2⟩ := iha hf.1 (hov.mono (by omega) a.abs1_nonneg (le_mul_abs1 a b).1)
    obtain ⟨qb, hqb, b2⟩ := ihb hf.2 (hov.mono (by omega) b.abs1_nonneg (le_mul_abs1 a b).2)
    obtain ⟨h1, h2, h3⟩ := mul_exact_bounds hu hη a.abs_nonneg a.abs1_bounds.1 b.abs_nonneg
      b.abs1_bounds.1 a.real_bounds b.real_bounds a2 b2
    have h4 := (FExpr.mul a b).abs1_bounds
    exact round_step (mul_error hqa hqb h1.1 h1.2
      (hov.lt (by omega) (by omega) (FExpr.mul a b).abs_nonneg h4.1 h3)) h2 h3 h4.2
  | @fma a b c n m k x y z _ _ _ iha ihb ihc | @fmaFused a b c n m k x y z _ _ _ iha ihb ihc =>
    simp only [finite, Bool.and_eq_true] at hf
    have h4 := (FExpr.mul a b).abs1_bounds
    have h0 := (FExpr.mul a b).abs_nonneg
    have hr := (FExpr.mul a b).real_bounds
    have c0 := c.abs_nonneg; have c1 := c.abs1_bounds; have cr := c.real_bounds
    have hab : (FExpr.mul a b).abs1 ≤ (FExpr.add (.mul a b) c).abs1 := by simp only [abs1] at *; grind
    have hc : c.abs1 ≤ (FExpr.add (.mul a b) c).abs1 := by simp only [abs1] at *; grind
    obtain ⟨qa, hqa, a2⟩ := iha hf.1.1 (hov.mono (by omega) a.abs1_nonneg
      (Rat.le_trans (le_mul_abs1 a b).1 hab))
    obtain ⟨qb, hqb, b2⟩ := ihb hf.1.2 (hov.mono (by omega) b.abs1_nonneg
      (Rat.le_trans (le_mul_abs1 a b).2 hab))
    obtain ⟨qc, hqc, c2, c3⟩ := ihc hf.2 (hov.mono (by omega) c.abs1_nonneg hc)
    obtain ⟨h1, h2, h3⟩ := mul_exact_bounds hu hη a.abs_nonneg a.abs1_bounds.1 b.abs_nonneg
      b.abs1_bounds.1 a.real_bounds b.real_bounds a2 b2
    simp only [abs, abs1, real] at h0 h4 hr hov ⊢
    have hX := grow_add hu hη (n := n + m) (m := k) h0 (Rat.le_trans h0 h4.1) c0 (Rat.le_trans c0 c1.1)
    exact fma_step hqa hqb hqc (X := grow fmt.unitRoundoff fmt.underflowError n a.abs a.abs1 *
        grow fmt.unitRoundoff fmt.underflowError m b.abs b.abs1 +
        grow fmt.unitRoundoff fmt.underflowError k c.abs c.abs1)
      (by grind) (by grind) (Rat.le_trans (by grind) hX) (by grind) (by grind) (by grind) hov _
      (by first | exact .inl rfl | exact .inr rfl)

/-! ## Rewrites -/

/-- `e'` computes the same real value over finite leaves, with no larger magnitudes. The laws of a
commutative ring have this property (below) unless they add terms that cancel. -/
structure Rewrites (e e' : FExpr fmt) : Prop where
  finite : e.finite = true → e'.finite = true
  real : e'.real = e.real
  abs : e'.abs ≤ e.abs
  abs1 : e'.abs1 ≤ e.abs1

namespace Rewrites

variable {a a' b b' c : FExpr fmt}

theorem refl (e : FExpr fmt) : Rewrites e e := ⟨id, rfl, Rat.le_refl, Rat.le_refl⟩

theorem trans (h : Rewrites a b) (h' : Rewrites b c) : Rewrites a c :=
  ⟨h'.finite ∘ h.finite, h'.real.trans h.real, Rat.le_trans h'.abs h.abs, Rat.le_trans h'.abs1 h.abs1⟩

theorem add (ha : Rewrites a a') (hb : Rewrites b b') : Rewrites (.add a b) (.add a' b') := by
  obtain ⟨h1, h2, h3, h4⟩ := ha
  obtain ⟨k1, k2, k3, k4⟩ := hb
  constructor <;> simp only [FExpr.finite, FExpr.real, FExpr.abs, FExpr.abs1, Bool.and_eq_true] <;> grind

theorem sub (ha : Rewrites a a') (hb : Rewrites b b') : Rewrites (.sub a b) (.sub a' b') := by
  obtain ⟨h1, h2, h3, h4⟩ := ha
  obtain ⟨k1, k2, k3, k4⟩ := hb
  constructor <;> simp only [FExpr.finite, FExpr.real, FExpr.abs, FExpr.abs1, Bool.and_eq_true] <;> grind

theorem mul (ha : Rewrites a a') (hb : Rewrites b b') : Rewrites (.mul a b) (.mul a' b') := by
  refine ⟨?_, ?_, mul_le_mul' ha.abs hb.abs b'.abs_nonneg a.abs_nonneg,
    mul_le_mul' ha.abs1 hb.abs1 b'.abs1_nonneg a.abs1_nonneg⟩
  · simp only [FExpr.finite, Bool.and_eq_true]; exact fun h => ⟨ha.finite h.1, hb.finite h.2⟩
  · simp only [FExpr.real, ha.real, hb.real]

theorem neg (ha : Rewrites a a') : Rewrites (.neg a) (.neg a') :=
  ⟨ha.finite, congrArg (- ·) ha.real, ha.abs, ha.abs1⟩

/-- `a·(b + c)` and `a·b + a·c`. -/
theorem distrib (a b c : FExpr fmt) : Rewrites (.mul a (.add b c)) (.add (.mul a b) (.mul a c)) := by
  constructor <;> simp only [FExpr.finite, FExpr.real, FExpr.abs, FExpr.abs1, Bool.and_eq_true] <;> grind

/-- `a·b + a·c` and `a·(b + c)`. -/
theorem factor (a b c : FExpr fmt) : Rewrites (.add (.mul a b) (.mul a c)) (.mul a (.add b c)) := by
  constructor <;> simp only [FExpr.finite, FExpr.real, FExpr.abs, FExpr.abs1, Bool.and_eq_true] <;> grind

end Rewrites

/-- Association, commutation and the laws of negation, at every place of an expression. -/
inductive Rearranged : FExpr fmt → FExpr fmt → Prop where
  | refl (e) : Rearranged e e
  | symm {a b} : Rearranged a b → Rearranged b a
  | trans {a b c} : Rearranged a b → Rearranged b c → Rearranged a c
  | add {a a' b b'} : Rearranged a a' → Rearranged b b' → Rearranged (add a b) (add a' b')
  | mul {a a' b b'} : Rearranged a a' → Rearranged b b' → Rearranged (mul a b) (mul a' b')
  | neg {a a'} : Rearranged a a' → Rearranged (neg a) (neg a')
  | addComm (a b) : Rearranged (.add a b) (.add b a)
  | addAssoc (a b c) : Rearranged (.add (.add a b) c) (.add a (.add b c))
  | mulComm (a b) : Rearranged (.mul a b) (.mul b a)
  | mulAssoc (a b c) : Rearranged (.mul (.mul a b) c) (.mul a (.mul b c))
  | subNeg (a b) : Rearranged (.sub a b) (.add a (.neg b))
  | negNeg (a) : Rearranged (.neg (.neg a)) a
  | negAdd (a b) : Rearranged (.neg (.add a b)) (.add (.neg a) (.neg b))
  | negMul (a b) : Rearranged (.neg (.mul a b)) (.mul (.neg a) b)

/-- A rearrangement keeps every sum of the envelope and the number of operations. -/
theorem Rearranged.sums {e e' : FExpr fmt} (h : Rearranged e e') : e'.finite = e.finite ∧
    e'.real = e.real ∧ e'.abs = e.abs ∧ e'.abs1 = e.abs1 ∧ e'.size = e.size := by
  induction h with
  | refl => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | symm _ ih => exact ⟨ih.1.symm, ih.2.1.symm, ih.2.2.1.symm, ih.2.2.2.1.symm, ih.2.2.2.2.symm⟩
  | trans _ _ h1 h2 => exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
      h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.trans h1.2.2.2.2⟩
  | _ => simp only [finite, real, abs, abs1, size]; grind

theorem Rearranged.rewrites {e e' : FExpr fmt} (h : Rearranged e e') : Rewrites e e' := by
  obtain ⟨h1, h2, h3, h4, -⟩ := h.sums
  exact ⟨fun h => h1.trans h, h2, by rw [h3]; exact Rat.le_refl, by rw [h4]; exact Rat.le_refl⟩

/-! ## Soundness -/

/-- The envelope's error grows with the count and the sums. -/
private theorem grow_sub_mono {u η : Rat} (hu : 0 ≤ u) (hη : 0 ≤ η) {n m : Nat} {S S' T T' : Rat}
    (hnm : n ≤ m) (hS : 0 ≤ S) (hSS : S ≤ S') (hT : 0 ≤ T) (hTT : T ≤ T') :
    grow u η n S T - S ≤ grow u η m S' T' - S' := by
  have h1 := grow_mono hu hη hnm hS Rat.le_refl hT hTT
  have h2 := Rat.mul_nonneg (show 0 ≤ S' - S by grind)
    (show 0 ≤ (1 + u) ^ m - 1 by have := one_le_pow (ρ := 1 + u) (by grind) m; grind)
  unfold grow at *
  grind

/-- **Soundness of the envelope.** A result of evaluating any rewritten form of `e` is a permitted
result of `e`, if no path has more roundings than `e` has operations. -/
theorem permitted_of_evaluates {e e' : FExpr fmt} {n : Nat} {r : Float fmt} (hfit : e.Fits)
    (hrw : Rewrites e e') (h : Evaluates e' n r) (hn : n ≤ e.size) : e.Permitted r := by
  obtain ⟨q, hq, h1, h2⟩ := h.error (hrw.finite hfit.1) (hfit.2.mono hn e'.abs1_nonneg hrw.abs1)
  have h3 := grow_sub_mono (Rat.le_of_lt (FloatFmt.unitRoundoff_pos fmt))
    (Rat.le_of_lt (FloatFmt.underflowError_pos fmt)) hn e'.abs_nonneg hrw.abs e'.abs1_nonneg hrw.abs1
  have hr := hrw.real
  unfold Permitted err
  exact ⟨q, hq, by grind, by grind⟩

/-- **What the flags name**: every evaluation of every association, commutation and contraction. -/
theorem Rearranged.permitted {e e' : FExpr fmt} {n : Nat} {r : Float fmt} (hfit : e.Fits)
    (hrw : Rearranged e e') (h : Evaluates e' n r) : e.Permitted r :=
  permitted_of_evaluates hfit hrw.rewrites h (hrw.sums.2.2.2.2 ▸ h.count_le)

/-- The strict result is permitted. -/
theorem permitted_eval {e : FExpr fmt} (hfit : e.Fits) : e.Permitted e.eval :=
  have ⟨_, h⟩ := e.evaluates_eval
  (Rearranged.refl e).permitted hfit h

end FExpr

end Zig
