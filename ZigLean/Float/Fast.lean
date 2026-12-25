import ZigLean.Float.Error

/-!
# The permitted results of fast-math arithmetic (F03)

`@setFloatMode(.optimized)` lets the compiler reassociate, commute and contract `+ - *` and negation, and
replace a quotient by a product with a reciprocal, over a whole connected region of flagged operations
(docs/research/F03.md §What the flags permit). So a flagged value is not one float: it is the expression
it computes, an `FExpr` over the region's **leaves**, and `Permitted e r` says which floats `r` a use of it
may see. A leaf is a float that no float operation of the program made: LLVM asks only the last operation
of a pattern for its flags, so a strict operation below a flagged one is rewritten too
(docs/architecture-audit/2026-12-08-f03-envelope.md, E4).

* `FExpr.real` is the exact value, `abs` the same expression over the leaves' magnitudes, `abs1` over
  `max |x| 1`, and `size` the number of roundings.
* `Permitted e r`: `r` is finite and `|r - real e| ≤ err e` with
  `err e = ((1 + u)^n - 1)·abs e + (1 + u)^n·((1 + η)^n - 1)·abs1 e`, `n = size e` (`err_eq`). The
  first part is the relative error of `n` roundings. The second is the underflow error: about `n·η`,
  scaled by the factors that an underflowed product meets later (`abs1`). A term without the leaves
  excludes the strict result (docs/architecture-audit/2026-12-08-f03-envelope.md, E1). The sign of a
  zero is free.
* `Fits e`: the leaves are finite, no divisor is zero, no association overflows, and no divisor can lose
  more than half of its value (`Conditioned`). `abs e` does not bound a partial product (`(a·b)·c` with
  `a = b = 2^1000`, `c = 2^-1000`), `abs1 e` bounds all of them, and the products of divisors with their
  inverse squares: `x / y / z` with `y = z = 2^600` has no overflow as written, but `y·z` does.
* `Evaluates e n r`: `r` is a result of evaluating `e` with IEEE operations of any format schedule,
  each product that feeds a sum fused or not, each quotient divided or estimated (`Quotient`), with at
  most `n` roundings on a path. The sign of every intermediate zero is free.
* `Rewrites e e'`: `e'` has the exact value of `e` and no larger magnitudes. It holds for
  association, commutation, the laws of negation, distribution, the merge and the cancellation of
  quotients and the product with a reciprocal, at every place of an expression.

**Soundness**, `permitted_of_evaluates`: an evaluation of any `e'` with `Rewrites e e'` and no more
roundings on a path than `e` has operations gives a `Permitted` result of `e`. `permitted_of_flags` is the
instance that the flags name: merge or cancel quotients (`Simplified`), make any quotient a product with its
reciprocal (`Reciprocal`), then evaluate any association, commutation and contraction (`Rearranged`). The
strict result is one (`permitted_eval`).

These are theorems about IEEE evaluations. That a compiler produces one of them is the proposed premise
MTH-09, not accepted yet (`ZigLean/Float/FastOps.lean`, Open premise).
-/

namespace Zig

/-- The roundings that the error of one flagged quotient counts as. A division instruction rounds once.
For `f32` and `f16` LLVM may use a reciprocal estimate instead: on x86_64 an `fdiv fast <4 x float>`
is `rcpps` and one Newton step, whose error is below five roundings (`FExpr.newton_quotient`). A vectorized
loop gets it too, so the source does not tell. x86_64 divides `f16` in `f32` and rounds again: less than two
roundings of `f16`, but the format has the same reserve. -/
def FloatFmt.quotRoundings : FloatFmt → Nat
  | .f16 | .f32 => 5
  | .f64 | .f80 | .f128 => 1

/-- What a region of flagged operations computes, over the floats that enter it. -/
inductive FExpr (fmt : FloatFmt) where
  /-- A float that no flagged operation made: a parameter, a load, a constant. A strict result is not
  a leaf that the compiler respects (docs/architecture-audit/2026-12-08-f03-envelope.md, E4). -/
  | leaf (x : Float fmt)
  | add (a b : FExpr fmt)
  | sub (a b : FExpr fmt)
  | mul (a b : FExpr fmt)
  | neg (a : FExpr fmt)
  | div (a b : FExpr fmt)
  deriving DecidableEq, Repr

namespace FExpr

variable {fmt : FloatFmt}

instance : Inhabited (FExpr fmt) := ⟨.leaf default⟩

/-- The value of a leaf; `0` for NaN and infinity, which `finite` excludes. -/
def leafVal (x : Float fmt) : Rat := x.toRat?.getD 0

/-- `max |v| 1`: the factor by which a leaf can scale an earlier underflow error. -/
def weight (v : Rat) : Rat := if v.abs ≤ 1 then 1 else v.abs

/-- `1 / |v|`. The value 1 for `v = 0` is arbitrary: a zero divisor is not `finite`. -/
def recip (v : Rat) : Rat := if v = 0 then 1 else v.abs⁻¹

/-- The exact value. -/
def real : FExpr fmt → Rat
  | leaf x => leafVal x
  | add a b => a.real + b.real
  | sub a b => a.real - b.real
  | mul a b => a.real * b.real
  | neg a => -a.real
  | div a b => a.real * b.real⁻¹

/-- The sum of the magnitudes of the monomials: the same expression over `|x|`. A divisor counts as
`abs b / b²`, that is `1 / |b|` times its condition number `abs b / |b|`: this is the factor by which a
relative error of its monomials changes the quotient. -/
def abs : FExpr fmt → Rat
  | leaf x => (leafVal x).abs
  | add a b | sub a b => a.abs + b.abs
  | mul a b => a.abs * b.abs
  | neg a => a.abs
  | div a b => a.abs * (b.abs * (recip b.real * recip b.real))

/-- The same expression over `max |x| 1`. It is at least the `abs1` of every partial result of every
association, and at least 1. A leaf divisor `y` counts as `4·max |y| (1 / y²)`: divisors may be multiplied
first (`x / y / z` as `x / (y·z)`), which must neither overflow nor lose the small product to an
underflow, whose error meets `1 / (y·z)²`. The factor 4 keeps `1 / y` a normal number, which a reciprocal
estimate needs. -/
def abs1 : FExpr fmt → Rat
  | leaf x => weight (leafVal x)
  | add a b | sub a b => a.abs1 + b.abs1
  | mul a b => a.abs1 * b.abs1
  | neg a => a.abs1
  | div a b => a.abs1 * (4 * (b.abs1 * b.abs1 * b.abs1) * (recip b.real * recip b.real))

/-- A bound for the product of the condition numbers `abs b / |b|` of the divisors that can meet in one
quotient. Each is 1 unless the divisor contains a sum. -/
def cond : FExpr fmt → Rat
  | leaf _ => 1
  | add a b | sub a b => if a.cond ≤ b.cond then b.cond else a.cond
  | mul a b => a.cond * b.cond
  | neg a => a.cond
  | div a b => a.cond * (b.cond * (b.abs * recip b.real))

/-- Does the expression contain a division? -/
def divides : FExpr fmt → Bool
  | leaf _ => false
  | add a b | sub a b | mul a b => a.divides || b.divides
  | neg a => a.divides
  | div _ _ => true

/-- A bound for the roundings on a path. A quotient counts `quotRoundings`, and one more for the
product with a reciprocal (`arcp`). An error of the divisor counts twice: `1 / (1 - u) ≤ (1 + u)²`. -/
def size : FExpr fmt → Nat
  | leaf _ => 0
  | add a b | sub a b | mul a b => a.size + b.size + 1
  | neg a => a.size
  | div a b => a.size + 2 * b.size + fmt.quotRoundings + 1

/-- Every leaf is finite and no divisor is zero. -/
def finite : FExpr fmt → Bool
  | leaf x => x.isFinite
  | add a b | sub a b | mul a b => a.finite && b.finite
  | neg a => a.finite
  | div a b => a.finite && b.finite && decide (b.real ≠ 0)

/-- The strict IEEE result, operation by operation as written. -/
def eval : FExpr fmt → Float fmt
  | leaf x => x
  | add a b => a.eval.add b.eval
  | sub a b => a.eval.sub b.eval
  | mul a b => a.eval.mul b.eval
  | neg a => a.eval.neg
  | div a b => a.eval.div b.eval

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

/-- With at most `n` roundings on a path, every divisor of every association keeps an error of at most
half its magnitude, so none can be zero or change its sign. -/
def Conditioned (n : Nat) (e : FExpr fmt) : Prop :=
  e.divides = false ∨ grow fmt.unitRoundoff fmt.underflowError n e.cond e.abs1 - e.cond ≤ 1 / 2

instance (n : Nat) (e : FExpr fmt) : Decidable (Conditioned n e) := inferInstanceAs (Decidable (_ ∨ _))

/-- The leaves are finite, no association overflows, and no divisor is zero or can round to zero. -/
def Fits (e : FExpr fmt) : Prop :=
  e.finite = true ∧ NoOverflow fmt e.size e.abs1 ∧ Conditioned e.size e

instance (e : FExpr fmt) : Decidable e.Fits := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-! ## Arithmetic of the envelope -/

private theorem abs_bounds (v : Rat) : 0 ≤ v.abs ∧ -v.abs ≤ v ∧ v ≤ v.abs := by
  rcases Rat.le_total (a := 0) (b := v) with h | h
  · rw [Rat.abs_of_nonneg h]; grind
  · rw [Rat.abs_of_nonpos h]; grind

theorem recip_pos (v : Rat) : 0 < recip v := by
  unfold recip
  split
  · decide
  · next h => exact Rat.inv_pos.mpr (Rat.abs_pos_iff.mpr h)

theorem abs_mul_recip {v : Rat} (h : v ≠ 0) : v.abs * recip v = 1 := by
  unfold recip
  rw [ite_eq_right h]
  exact Rat.mul_inv_cancel _ (fun h0 => h (Rat.abs_eq_zero_iff.mp h0))

private theorem inv_eq (v : Rat) : v⁻¹ = v * (recip v * recip v) := by
  by_cases h : v = 0
  · subst h; decide +kernel
  · have h1 := abs_mul_recip h
    have h2 := Rat.mul_inv_cancel v h
    rcases Rat.le_total (a := 0) (b := v) with hv | hv
    · rw [Rat.abs_of_nonneg hv] at h1; grind
    · rw [Rat.abs_of_nonpos hv] at h1; grind

private theorem inv_bounds (v : Rat) : -recip v ≤ v⁻¹ ∧ v⁻¹ ≤ recip v := by
  by_cases h : v = 0
  · subst h; decide +kernel
  · have h1 := abs_mul_recip h
    have h2 := recip_pos v
    have h3 := Rat.le_of_lt (Rat.mul_pos h2 h2)
    obtain ⟨-, b1, b2⟩ := abs_bounds v
    have k1 := Rat.mul_le_mul_of_nonneg_right b1 h3
    have k2 := Rat.mul_le_mul_of_nonneg_right b2 h3
    have e : v.abs * (recip v * recip v) = recip v := by rw [← Rat.mul_assoc, h1, Rat.one_mul]
    rw [inv_eq]
    grind

private theorem recip_mul {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) : recip (a * b) = recip a * recip b := by
  have h1 := abs_mul_recip ha
  have h2 := abs_mul_recip hb
  have h3 := abs_mul_recip (v := a * b) (by grind)
  rw [rat_abs_mul] at h3
  grind

private theorem recip_inv {a : Rat} (ha : a ≠ 0) : recip a⁻¹ = a.abs := by
  have h0 := Rat.mul_inv_cancel a ha
  have h3 := abs_mul_recip (v := a⁻¹) (by grind)
  have h2 : a.abs * (a⁻¹).abs = 1 := by rw [← rat_abs_mul, h0]; decide +kernel
  grind

private theorem recip_neg (a : Rat) : recip (-a) = recip a := by
  unfold recip
  rw [Rat.abs_neg]
  simp only [show (-a = 0) = (a = 0) by grind]

/-- The inverse of a computed value `q` whose error `E` is at most half of the magnitude of `b`. -/
private theorem inv_perturbed {b q E : Rat} (hb : b ≠ 0) (h : q - b ≤ E ∧ b - q ≤ E)
    (hE : E * recip b ≤ 1 / 2) :
    q ≠ 0 ∧ (q⁻¹ - b⁻¹ ≤ 2 * E * (recip b * recip b) ∧ b⁻¹ - q⁻¹ ≤ 2 * E * (recip b * recip b)) ∧
      recip q ≤ 2 * recip b := by
  have hρ := recip_pos b
  have h1 := abs_mul_recip hb
  obtain ⟨b0, b1, b2⟩ := abs_bounds b
  obtain ⟨q0, q1, q2⟩ := abs_bounds q
  have hEb : 2 * E ≤ b.abs := by
    have := Rat.mul_le_mul_of_nonneg_right hE b0
    rw [Rat.mul_assoc, Rat.mul_comm (recip b), h1, Rat.mul_one] at this
    grind
  have hb0: 0 < b.abs := Rat.abs_pos_iff.mpr hb
  have hbcase : b = b.abs ∨ b = -b.abs := by
    rcases Rat.le_total (a := 0) (b := b) with hs | hs
    · exact .inl (Rat.abs_of_nonneg hs).symm
    · exact .inr (by rw [Rat.abs_of_nonpos hs]; grind)
  have hqabs : b.abs ≤ 2 * q.abs := by grind
  have hq : q ≠ 0 := fun h0 => by
    have : q.abs = 0 := Rat.abs_eq_zero_iff.mpr h0
    grind
  have hq1 := abs_mul_recip hq
  have hσ := recip_pos q
  have hr : recip q ≤ 2 * recip b := by
    have h2 := Rat.mul_le_mul_of_nonneg_right hqabs (Rat.le_of_lt (Rat.mul_pos hρ hσ))
    have e1 : b.abs * (recip b * recip q) = recip q := by rw [← Rat.mul_assoc, h1, Rat.one_mul]
    have e2 : 2 * q.abs * (recip b * recip q) = 2 * recip b * (q.abs * recip q) := by grind
    rw [e1, e2, hq1, Rat.mul_one] at h2
    exact h2
  refine ⟨hq, ?_, hr⟩
  have ib := inv_bounds b
  have iq := inv_bounds q
  have p1 := mul_abs_le (a := b⁻¹) (b := q⁻¹) (A := recip b) (B := 2 * recip b) ib (by grind)
  have p2 := mul_abs_le (a := b - q) (b := b⁻¹ * q⁻¹) (A := E) (B := recip b * (2 * recip b)) (by grind) p1
  have e : q⁻¹ - b⁻¹ = (b - q) * (b⁻¹ * q⁻¹) := by
    have := Rat.mul_inv_cancel q hq
    have := Rat.mul_inv_cancel b hb
    grind
  grind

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

private theorem le_of_eq {a b : Rat} (h : a = b) : a ≤ b := h ▸ Rat.le_refl

private theorem max_mul (x y : Rat) {k : Rat} (hk : 0 ≤ k) :
    (if x ≤ y then y else x) * k = if x * k ≤ y * k then y * k else x * k := by
  have h1 : x ≤ y → x * k ≤ y * k := fun h => Rat.mul_le_mul_of_nonneg_right h hk
  have h2 : ¬ x ≤ y → y * k ≤ x * k := fun h => Rat.mul_le_mul_of_nonneg_right (by grind) hk
  grind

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

/-- `k` more roundings, whose underflow errors are at most `η·T` each. -/
private theorem grow_rounds {n : Nat} {S T : Rat} (hT : 0 ≤ T) (k : Nat) :
    (1 + u) ^ k * grow u η n S T + k * (η * T) ≤ grow u η (n + k) S T := by
  induction k with
  | zero => simp only [Rat.pow_zero, Nat.add_zero]; grind
  | succ k ih =>
    have g := one_le_pow (ρ := 1 + u) (by grind) (n + k + 1)
    have h := one_le_pow (ρ := 1 + η) (by grind) (n + k)
    have hηT := Rat.mul_nonneg hη hT
    have k1 := Rat.mul_le_mul_of_nonneg_right (mul_le_mul' g h (by decide) (by grind)) hηT
    have k2 := Rat.mul_le_mul_of_nonneg_left ih (show 0 ≤ 1 + u by grind)
    have k3 := Rat.mul_nonneg hu (Rat.mul_nonneg (Rat.natCast_nonneg (a := k)) hηT)
    have k4 : (1 + u) * grow u η (n + k) S T + η * T ≤ grow u η (n + k + 1) S T := by
      unfold grow
      rw [Rat.pow_succ (1 + η)]
      rw [Rat.pow_succ] at k1 ⊢
      grind
    rw [Rat.pow_succ, show n + (k + 1) = n + k + 1 by omega]
    push_cast
    grind

/-- One more rounding. -/
private theorem grow_round {n : Nat} {S T : Rat} (hT : 1 ≤ T) :
    (1 + u) * grow u η n S T + η ≤ grow u η (n + 1) S T := by
  have h1 := grow_rounds hu hη (n := n) (S := S) (T := T) (by grind) 1
  have h2 := Rat.mul_le_mul_of_nonneg_left hT hη
  rw [show ((1 : Nat) : Rat) = 1 from rfl] at h1
  rw [show (1 + u) ^ 1 = 1 + u by rw [Rat.pow_succ, Rat.pow_zero]; grind] at h1
  grind

/-- Twice an error is an error after twice as many roundings: what an inverse needs. -/
private theorem grow_twice {m : Nat} {S T T' : Rat} (hS : 0 ≤ S) (hT : 0 ≤ T) (hTT : T ≤ T') :
    2 * (grow u η m S T - S) ≤ grow u η (2 * m) S T' - S := by
  have h0 := grow_mono hu hη (Nat.le_refl (2 * m)) hS Rat.le_refl hT hTT
  have g := one_le_pow (ρ := 1 + u) (by grind) m
  have h := one_le_pow (ρ := 1 + η) (by grind) m
  suffices h1 : 2 * (grow u η m S T - S) ≤ grow u η (2 * m) S T - S by grind
  unfold grow
  rw [Nat.two_mul, Lean.Grind.Semiring.pow_add, Lean.Grind.Semiring.pow_add]
  generalize (1 + u) ^ m = G at *
  generalize (1 + η) ^ m = H at *
  have k1 := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ G - 1 by grind) (show 0 ≤ G - 1 by grind)) hS
  have k2 : 0 ≤ (H - 1) * T := Rat.mul_nonneg (by grind) hT
  have k3 := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ G by grind) (show 0 ≤ G - 1 by grind)) k2
  have k4 := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ G by grind) (show 0 ≤ G by grind))
    (Rat.mul_nonneg (show 0 ≤ H - 1 by grind) k2)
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

/-- `1 / b²`, as the sums of a quotient use it. -/
private theorem sq_nonneg (r : Rat) : 0 ≤ recip r * recip r :=
  Rat.le_of_lt (Rat.mul_pos (recip_pos r) (recip_pos r))

theorem abs_nonneg (e : FExpr fmt) : 0 ≤ e.abs := by
  induction e with
  | leaf x => exact (abs_bounds _).1
  | add a b ha hb | sub a b ha hb => simp only [abs]; grind
  | mul a b ha hb => exact Rat.mul_nonneg ha hb
  | neg a ha => exact ha
  | div a b ha hb => exact Rat.mul_nonneg ha (Rat.mul_nonneg hb (sq_nonneg _))

theorem real_bounds (e : FExpr fmt) : -e.abs ≤ e.real ∧ e.real ≤ e.abs := by
  induction e with
  | leaf x => exact (abs_bounds _).2
  | add a b ha hb | sub a b ha hb => simp only [abs, real]; grind
  | mul a b ha hb => exact mul_abs_le ha hb
  | neg a ha => simp only [abs, real]; grind
  | div a b ha hb =>
    have h1 := Rat.mul_le_mul_of_nonneg_right hb.1 (sq_nonneg b.real)
    have h2 := Rat.mul_le_mul_of_nonneg_right hb.2 (sq_nonneg b.real)
    refine mul_abs_le ha ?_
    rw [inv_eq]
    grind

/-- What the weighted sum `T` of a divisor `b` with the magnitude sum `S` gives: the factor of `abs1`
bounds `1`, `T`, the factor of `abs`, the relative underflow error `T / |b|` and `2 / |b|`. -/
private theorem divisor_bounds {b S T : Rat} (hb : b.abs ≤ S) (hST : S ≤ T) (hT : 1 ≤ T) :
    1 ≤ 4 * (T * T * T) * (recip b * recip b) ∧ T ≤ 4 * (T * T * T) * (recip b * recip b) ∧
      T * (recip b * recip b) ≤ 4 * (T * T * T) * (recip b * recip b) ∧
      T * recip b ≤ 4 * (T * T * T) * (recip b * recip b) ∧
      2 * recip b ≤ 4 * (T * T * T) * (recip b * recip b) := by
  have hρ := recip_pos b
  generalize hr : recip b = ρ at *
  -- `1 ≤ T·ρ`.
  have h1 : 1 ≤ T * ρ := by
    by_cases h : b = 0
    · subst h; rw [← hr, show recip 0 = 1 by decide +kernel]; grind
    · have := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans hb hST) (Rat.le_of_lt hρ)
      rw [← hr, abs_mul_recip h] at this
      rw [← hr]; exact this
  have hT0 : 0 ≤ T := by grind
  have hρ0 := Rat.le_of_lt hρ
  -- `T·ρ ≤ (T·ρ)²`, then one more factor `T`.
  have h2 := Rat.mul_le_mul_of_nonneg_left h1 (Rat.mul_nonneg hT0 hρ0)
  have h3 := Rat.mul_le_mul_of_nonneg_left h2 hT0
  have h4 := Rat.mul_le_mul_of_nonneg_left h1 hT0
  have h5 := Rat.mul_le_mul_of_nonneg_right hT (Rat.mul_nonneg hT0 hρ0)
  have h6 := Rat.mul_le_mul_of_nonneg_right hT hρ0
  have h7 := Rat.mul_le_mul_of_nonneg_right (mul_le_mul' hT hT (by decide) hT0)
    (Rat.mul_nonneg hT0 (Rat.mul_nonneg hρ0 hρ0))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

private theorem abs_le {v S : Rat} (h : -S ≤ v ∧ v ≤ S) : v.abs ≤ S := by
  rcases Rat.le_total (a := 0) (b := v) with h0 | h0
  · rw [Rat.abs_of_nonneg h0]; exact h.2
  · rw [Rat.abs_of_nonpos h0]; grind

theorem abs1_bounds (e : FExpr fmt) : e.abs ≤ e.abs1 ∧ 1 ≤ e.abs1 := by
  induction e with
  | leaf x => exact weight_bounds _
  | add a b ha hb | sub a b ha hb => simp only [abs, abs1]; grind
  | mul a b ha hb =>
    exact ⟨mul_le_mul' ha.1 hb.1 b.abs_nonneg (by grind),
      by have := mul_le_mul' ha.2 hb.2 (by decide) (by grind); simp only [abs1]; grind⟩
  | neg a ha => exact ha
  | div a b ha hb =>
    obtain ⟨h1, -, h3, -, -⟩ := divisor_bounds (abs_le b.real_bounds) hb.1 hb.2
    have h4 := Rat.mul_le_mul_of_nonneg_right hb.1 (sq_nonneg b.real)
    exact ⟨mul_le_mul' ha.1 (Rat.le_trans h4 h3) (Rat.mul_nonneg b.abs_nonneg (sq_nonneg _)) (by grind),
      by have := mul_le_mul' ha.2 h1 (by decide) (by grind); simp only [abs1]; grind⟩

/-- Each divisor's condition number is at least 1. -/
theorem cond_bounds (e : FExpr fmt) (h : e.finite = true) : 1 ≤ e.cond := by
  induction e with
  | leaf x => exact Rat.le_refl
  | add a b ha hb | sub a b ha hb =>
    simp only [finite, Bool.and_eq_true] at h
    simp only [cond]
    split
    · exact hb h.2
    · exact ha h.1
  | mul a b ha hb =>
    simp only [finite, Bool.and_eq_true] at h
    have := mul_le_mul' (ha h.1) (hb h.2) (by decide) (Rat.le_trans (by decide) (ha h.1))
    simp only [cond]; grind
  | neg a ha => exact ha h
  | div a b ha hb =>
    simp only [finite, Bool.and_eq_true, decide_eq_true_eq] at h
    have h1 := Rat.mul_le_mul_of_nonneg_right (abs_le b.real_bounds) (Rat.le_of_lt (recip_pos b.real))
    rw [abs_mul_recip h.2] at h1
    have h2 := mul_le_mul' (hb h.1.2) h1 (by decide) (Rat.le_trans (by decide) (hb h.1.2))
    rw [Rat.one_mul] at h2
    have h3 := mul_le_mul' (ha h.1.1) h2 (by decide) (Rat.le_trans (by decide) (ha h.1.1))
    simp only [cond]; grind

private theorem cond_nonneg {e : FExpr fmt} (h : e.finite = true) : 0 ≤ e.cond :=
  Rat.le_trans (by decide) (e.cond_bounds h)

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

/-- The envelope's error grows with the count and the sums. -/
private theorem grow_sub_mono {u η : Rat} (hu : 0 ≤ u) (hη : 0 ≤ η) {n m : Nat} {S S' T T' : Rat}
    (hnm : n ≤ m) (hS : 0 ≤ S) (hSS : S ≤ S') (hT : 0 ≤ T) (hTT : T ≤ T') :
    grow u η n S T - S ≤ grow u η m S' T' - S' := by
  have h1 := grow_mono hu hη hnm hS Rat.le_refl hT hTT
  have h2 := Rat.mul_nonneg (show 0 ≤ S' - S by grind)
    (show 0 ≤ (1 + u) ^ m - 1 by have := one_le_pow (ρ := 1 + u) (by grind) m; grind)
  unfold grow at *
  grind

/-- `e'` is no harder to evaluate than `e`: what a part and a rewritten form have in common. -/
structure Smaller (e e' : FExpr fmt) : Prop where
  abs1 : e'.abs1 ≤ e.abs1
  cond : e'.cond ≤ e.cond
  divides : e.divides = false → e'.divides = false

theorem Smaller.trans {a b c : FExpr fmt} (h : Smaller a b) (h' : Smaller b c) : Smaller a c :=
  ⟨Rat.le_trans h'.abs1 h.abs1, Rat.le_trans h'.cond h.cond, h'.divides ∘ h.divides⟩

private theorem Conditioned.mono {n m : Nat} {e e' : FExpr fmt} (h : Conditioned m e)
    (hf : e'.finite = true) (hnm : n ≤ m) (hs : Smaller e e') : Conditioned n e' :=
  h.imp hs.divides fun h => Rat.le_trans (grow_sub_mono (Rat.le_of_lt (FloatFmt.unitRoundoff_pos fmt))
    (Rat.le_of_lt (FloatFmt.underflowError_pos fmt)) hnm (Rat.le_trans (by decide) (e'.cond_bounds hf))
    hs.cond e'.abs1_nonneg hs.abs1) h

/-- A part of an expression that fits also fits. -/
theorem Fits.of_le {e e' : FExpr fmt} (h : e.Fits) (hf : e'.finite = true) (hn : e'.size ≤ e.size)
    (hs : Smaller e e') : e'.Fits :=
  ⟨hf, h.2.1.mono hn e'.abs1_nonneg hs.abs1, h.2.2.mono hf hn hs⟩

private theorem Smaller.add (a b : FExpr fmt) : Smaller (.add a b) a ∧ Smaller (.add a b) b := by
  have ha := a.abs1_nonneg
  have hb := b.abs1_nonneg
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
    simp only [FExpr.abs1, FExpr.cond, FExpr.divides, Bool.or_eq_false_iff] <;> grind

private theorem Smaller.sub (a b : FExpr fmt) : Smaller (.sub a b) a ∧ Smaller (.sub a b) b :=
  have ⟨h1, h2⟩ := Smaller.add a b
  ⟨⟨h1.1, h1.2, h1.3⟩, ⟨h2.1, h2.2, h2.3⟩⟩

private theorem le_mul_of_one_le {x y : Rat} (hx : 1 ≤ x) (hy : 1 ≤ y) : x ≤ x * y ∧ y ≤ x * y := by
  have h1 := Rat.mul_le_mul_of_nonneg_left hy (show 0 ≤ x by grind)
  have h2 := Rat.mul_le_mul_of_nonneg_right hx (show 0 ≤ y by grind)
  grind

private theorem Smaller.mul {a b : FExpr fmt} (ha : a.finite = true) (hb : b.finite = true) :
    Smaller (.mul a b) a ∧ Smaller (.mul a b) b := by
  have h1 := le_mul_of_one_le a.abs1_bounds.2 b.abs1_bounds.2
  have h2 := le_mul_of_one_le (a.cond_bounds ha) (b.cond_bounds hb)
  refine ⟨⟨h1.1, h2.1, ?_⟩, ⟨h1.2, h2.2, ?_⟩⟩ <;>
    simp only [FExpr.divides, Bool.or_eq_false_iff] <;> grind

private theorem Smaller.div {a b : FExpr fmt} (ha : a.finite = true) (hb : b.finite = true)
    (h0 : b.real ≠ 0) : Smaller (.div a b) a ∧ Smaller (.div a b) b ∧
      b.abs * recip b.real ≤ (FExpr.div a b).cond := by
  obtain ⟨h1, h2, -, -, -⟩ := divisor_bounds (abs_le b.real_bounds) b.abs1_bounds.1 b.abs1_bounds.2
  have h3 := le_mul_of_one_le a.abs1_bounds.2 h1
  have h4 := Rat.mul_le_mul_of_nonneg_right (abs_le b.real_bounds) (Rat.le_of_lt (recip_pos b.real))
  rw [abs_mul_recip h0] at h4
  have h5 := le_mul_of_one_le (b.cond_bounds hb) h4
  have h6 := le_mul_of_one_le (a.cond_bounds ha) (Rat.le_trans h4 h5.2)
  exact ⟨⟨h3.1, h6.1, fun h => by cases h⟩, ⟨Rat.le_trans h2 h3.2, Rat.le_trans h5.1 h6.2, fun h => by cases h⟩,
    Rat.le_trans h5.2 h6.2⟩

theorem Fits.add {a b : FExpr fmt} (h : (FExpr.add a b).Fits) : a.Fits ∧ b.Fits := by
  have hf := h.1
  simp only [finite, Bool.and_eq_true] at hf
  exact ⟨h.of_le hf.1 (by simp only [size]; omega) (Smaller.add a b).1,
    h.of_le hf.2 (by simp only [size]; omega) (Smaller.add a b).2⟩

theorem Fits.sub {a b : FExpr fmt} (h : (FExpr.sub a b).Fits) : a.Fits ∧ b.Fits := Fits.add h

theorem Fits.mul {a b : FExpr fmt} (h : (FExpr.mul a b).Fits) : a.Fits ∧ b.Fits := by
  have hf := h.1
  simp only [finite, Bool.and_eq_true] at hf
  have hs := Smaller.mul hf.1 hf.2
  exact ⟨h.of_le hf.1 (by simp only [size]; omega) hs.1, h.of_le hf.2 (by simp only [size]; omega) hs.2⟩

theorem Fits.div {a b : FExpr fmt} (h : (FExpr.div a b).Fits) : a.Fits ∧ b.Fits := by
  have hf := h.1
  simp only [finite, Bool.and_eq_true, decide_eq_true_eq] at hf
  have hs := Smaller.div hf.1.1 hf.1.2 hf.2
  exact ⟨h.of_le hf.1.1 (by simp only [size]; omega) hs.1,
    h.of_le hf.1.2 (by simp only [size]; omega) hs.2.1⟩

/-! ## Evaluations -/

/-- `w` is a computed quotient of `p` and `q`: within `quotRoundings` relative errors, and as many
underflow errors, each scaled by `1 / |q|` if that is more than 1. A division instruction gives one
(`Evaluates.div` needs no hypothesis for it), a reciprocal estimate with a Newton step another
(`newton_quotient`). -/
def QuotientError (fmt : FloatFmt) (p q w : Rat) : Prop :=
  (w - p * q⁻¹).abs ≤ ((1 + fmt.unitRoundoff) ^ fmt.quotRoundings - 1) * (p * q⁻¹).abs +
    fmt.quotRoundings * (fmt.underflowError * (if recip q ≤ 1 then 1 else recip q))

/-- `QuotientError` for floats. -/
def Quotient (x y r : Float fmt) : Prop :=
  ∃ p q w, x.toRat? = some p ∧ y.toRat? = some q ∧ r.toRat? = some w ∧ QuotientError fmt p q w

private theorem abs_mul_le {x y X Y : Rat} (hx : x.abs ≤ X) (hy : y.abs ≤ Y) : (x * y).abs ≤ X * Y := by
  have hx' := abs_bounds x
  have hy' := abs_bounds y
  exact abs_le (mul_abs_le (by grind) (by grind))

/-- **An estimate `e` of `1 / q` with one Newton step gives a computed quotient** in `f32`, in LLVM's order:
`q₀ = p·e`, `t = q·q₀`, `r = p - t`, `s = e·r`, `w = q₀ + s`. The bound `3/2·2^-12` for the estimate is the
one that the x86 manuals state for `rcpps`. Each step may round once or, where it is fused into the next
one, not at all. The estimate's error enters squared (`2.25·u`); two roundings meet the quotient itself. -/
theorem newton_quotient {p q e q₀ t r s w : Rat} (hq : q ≠ 0) (he : (e * q - 1).abs ≤ 3 / 8192)
    (h₀ : (q₀ - p * e).abs ≤ FloatFmt.f32.unitRoundoff * (p * e).abs + FloatFmt.f32.underflowError)
    (ht : (t - q * q₀).abs ≤ FloatFmt.f32.unitRoundoff * (q * q₀).abs + FloatFmt.f32.underflowError)
    (hr : (r - (p - t)).abs ≤ FloatFmt.f32.unitRoundoff * (p - t).abs + FloatFmt.f32.underflowError)
    (hs : (s - e * r).abs ≤ FloatFmt.f32.unitRoundoff * (e * r).abs + FloatFmt.f32.underflowError)
    (hw : (w - (q₀ + s)).abs ≤ FloatFmt.f32.unitRoundoff * (q₀ + s).abs + FloatFmt.f32.underflowError) :
    QuotientError .f32 p q w := by
  unfold QuotientError
  have hη := FloatFmt.underflowError_pos .f32
  generalize FloatFmt.f32.underflowError = η at *
  have hu : FloatFmt.f32.unitRoundoff = 1 / 16777216 := by decide +kernel
  have hu5 : 5 / 16777216 ≤ (1 + (1 : Rat) / 16777216) ^ 5 - 1 := by decide +kernel
  simp only [hu] at h₀ ht hr hs hw ⊢
  -- Everything is taken relative to `q`: `H` bounds `η` and `η / |q|`.
  have hρ := recip_pos q
  have hqi := Rat.mul_inv_cancel q hq
  have hqa : (q⁻¹).abs = recip q := by
    have h1 := abs_mul_recip hq
    have h2 : q.abs * (q⁻¹).abs = 1 := by rw [← rat_abs_mul, hqi]; decide +kernel
    grind
  obtain ⟨H, hH⟩ : ∃ H, H = η * (if recip q ≤ 1 then 1 else recip q) := ⟨_, rfl⟩
  have hH1 : η ≤ H := by
    rw [hH]; split
    · grind
    · have := Rat.mul_le_mul_of_nonneg_left (show 1 ≤ recip q by grind) (Rat.le_of_lt hη); grind
  have hH2 : η * recip q ≤ H := by
    rw [hH]; split
    · next h => exact Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt hη)
    · exact Rat.le_refl
  have scale : ∀ {x y : Rat}, x.abs ≤ 1 / 16777216 * y.abs + η →
      (x * q⁻¹).abs ≤ 1 / 16777216 * (y * q⁻¹).abs + H := by
    intro x y h
    rw [rat_abs_mul, rat_abs_mul, hqa]
    have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hρ)
    grind
  have ht := scale ht
  have hr := scale hr
  rw [← hH]
  clear hH hH2 scale hqa hρ
  -- `a = p / q`, `c = e·q`, and the values over `q`.
  obtain ⟨a, ha⟩ : ∃ a, a = p * q⁻¹ := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = e * q := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = t * q⁻¹ := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = r * q⁻¹ := ⟨_, rfl⟩
  have k1 : p * e = a * c := by grind
  have k2 : (t - q * q₀) * q⁻¹ = T - q₀ := by grind
  have k3 : q * q₀ * q⁻¹ = q₀ := by grind
  have k4 : (r - (p - t)) * q⁻¹ = R - (a - T) := by grind
  have k5 : (p - t) * q⁻¹ = a - T := by grind
  have k6 : e * r = c * R := by grind
  rw [k1] at h₀; rw [k2, k3] at ht; rw [k4, k5] at hr; rw [k6] at hs; rw [← hc] at he
  rw [← ha]
  clear k1 k2 k3 k4 k5 k6 ha hc hT hR hqi hq
  have ba := abs_bounds a
  have bc := abs_bounds (c - 1)
  have hc1 : c.abs ≤ 8195 / 8192 := abs_le (by grind)
  -- The first quotient, the residual and the correction.
  have m1 := abs_mul_le (Rat.le_refl (a := a.abs)) hc1
  have m2 := abs_mul_le (Rat.le_refl (a := a.abs)) he
  have b1 := abs_bounds (q₀ - a * c)
  have b2 := abs_bounds (a * c)
  have b3 := abs_bounds (a * (c - 1))
  have hx : (a - q₀).abs ≤ 3 / 8192 * a.abs + 1 / 16777216 * (8195 / 8192 * a.abs) + H := abs_le (by grind)
  have hq0 : q₀.abs ≤ 8196 / 8192 * a.abs + H := abs_le (by grind)
  have b4 := abs_bounds (T - q₀)
  have b5 := abs_bounds (a - q₀)
  have hg : (a - T).abs ≤ 4 / 8192 * a.abs + 3 * H := abs_le (by grind)
  have b6 := abs_bounds (R - (a - T))
  have b7 := abs_bounds (a - T)
  have hR : R.abs ≤ 5 / 8192 * a.abs + 5 * H := abs_le (by grind)
  have u0 : (0 : Rat) ≤ 1 / 16777216 := by decide +kernel
  have m3 := abs_mul_le hc1 hR
  have m4 := abs_mul_le he hx
  have m5 := abs_mul_le hc1 (Rat.le_trans ht (Rat.add_le_add_right.mpr (Rat.mul_le_mul_of_nonneg_left hq0 u0)))
  have m6 := abs_mul_le hc1 (Rat.le_trans hr (Rat.add_le_add_right.mpr (Rat.mul_le_mul_of_nonneg_left hg u0)))
  have b8 := abs_bounds (c * (T - q₀))
  have b9 := abs_bounds (c * (R - (a - T)))
  have b10 := abs_bounds ((c - 1) * (a - q₀))
  have b11 := abs_bounds (s - c * R)
  have key : q₀ + s - a = (c - 1) * (a - q₀) - c * (T - q₀) + c * (R - (a - T)) + (s - c * R) := by grind
  have hz : (q₀ + s).abs ≤ 8200 / 8192 * a.abs + 5 * H := abs_le (by grind)
  have b12 := abs_bounds (w - (q₀ + s))
  have h5 := Rat.mul_le_mul_of_nonneg_right hu5 ba.1
  simp only [FloatFmt.quotRoundings]
  refine abs_le ⟨?_, ?_⟩ <;> push_cast <;> grind

/-- `r` is a result of evaluating `e` with IEEE operations, with at most `n` roundings on the way of
a leaf into `r`. A product that feeds a sum may be fused into it (LLVM's `contract`), rounded through the
wider format (`Float.fma` on `f16` and `f80`) or once (`Float.fmaExact`). It counts as the two operations
it replaces, which covers both. A quotient may be estimated (`quot`). `same` makes the sign of every zero
free (`nsz`); it also covers an operation that changes no value (`x + 0`, `x·1`). -/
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
  | fmaExact {a b c n m k x y z} : Evaluates a n x → Evaluates b m y → Evaluates c k z →
      Evaluates (.add (.mul a b) c) (Max.max (n + m) k + 2) (x.fmaExact y z)
  | div {a b n m x y} : Evaluates a n x → Evaluates b m y → Evaluates (div a b) (n + 2 * m + 1) (x.div y)
  | quot {a b n m x y r} : Evaluates a n x → Evaluates b m y → Quotient x y r →
      Evaluates (div a b) (n + 2 * m + fmt.quotRoundings) r
  | same {e n r r'} : Evaluates e n r → r'.toRat? = r.toRat? → Evaluates e n r'

theorem _root_.Zig.FloatFmt.quotRoundings_pos (fmt : FloatFmt) : 1 ≤ fmt.quotRoundings := by
  cases fmt <;> decide

/-- `size` without the reserve of one rounding per quotient, which a product with a reciprocal uses. -/
def work : FExpr fmt → Nat
  | leaf _ => 0
  | add a b | sub a b | mul a b => a.work + b.work + 1
  | neg a => a.work
  | div a b => a.work + 2 * b.work + fmt.quotRoundings

theorem work_le_size (e : FExpr fmt) : e.work ≤ e.size := by
  induction e <;> simp only [work, size] <;> omega

/-- No path of an evaluation has more roundings than the expression has operations. -/
theorem Evaluates.count_le {e : FExpr fmt} {n : Nat} {r : Float fmt} (h : Evaluates e n r) :
    n ≤ e.work := by
  have := fmt.quotRoundings_pos
  induction h with
  | leaf => exact Nat.le_refl _
  | neg _ ih | same _ _ ih => exact ih
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | mul _ _ ih1 ih2 | div _ _ ih1 ih2 | quot _ _ _ ih1 ih2 =>
    simp only [work]; omega
  | fma _ _ _ ih1 ih2 ih3 | fmaExact _ _ _ ih1 ih2 ih3 => simp only [work]; omega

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
  | div a b ha hb => exact ⟨_, .div ha.choose_spec hb.choose_spec⟩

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

/-- `Float.fmaExact` rounds the exact value once. -/
private theorem fmaExact_error {x y z : Float fmt} {a b c A : Rat} (hx : x.toRat? = some a)
    (hy : y.toRat? = some b) (hz : z.toRat? = some c) (hlo : -A ≤ a * b + c) (hhi : a * b + c ≤ A)
    (hov : A < fmt.overflowBound) :
    ∃ r, (x.fmaExact y z).toRat? = some r ∧
      r - (a * b + c) ≤ fmt.unitRoundoff * A + fmt.underflowError ∧
      (a * b + c) - r ≤ fmt.unitRoundoff * A + fmt.underflowError := by
  obtain ⟨sa, ma, ea, hxc, rfl⟩ := exists_finite_of_toRat? hx
  obtain ⟨sb, mb, eb, hyc, rfl⟩ := exists_finite_of_toRat? hy
  obtain ⟨sc, mc, ec, hzc, rfl⟩ := exists_finite_of_toRat? hz
  unfold Float.fmaExact
  rw [hxc, hyc, hzc]
  exact roundRat_error fmt (fun hq => by simp only [hq, ↓reduceIte]) hlo hhi hov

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
    (hov : NoOverflow fmt (n + 2) T) (r : Float fmt) (hr : r = x.fma y z ∨ r = x.fmaExact y z) :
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
  rcases hr with rfl | rfl
  · by_cases h16 : fmt = .f16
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
  · exact one (fmaExact_error hx hy hz (by grind) (by grind) hov1)

/-- A computed quotient of two results within their envelopes. The first conjunct is the exact quotient's
bound, with the count `n + 2·m`; the last one bounds the scale of a quotient's underflow error. -/
private theorem quotient_bounds {u η Sa Ta Sb Tb a b qa qb K T : Rat} {n m N : Nat} (hu : 0 ≤ u)
    (hη : 0 ≤ η) (hSa : 0 ≤ Sa) (hTa : 1 ≤ Ta) (hSTa : Sa ≤ Ta) (hSb : 0 ≤ Sb) (hTb : 1 ≤ Tb)
    (hSTb : Sb ≤ Tb) (ha : -Sa ≤ a ∧ a ≤ Sa) (hb : -Sb ≤ b ∧ b ≤ Sb) (hb0 : b ≠ 0)
    (hqa : qa - a ≤ grow u η n Sa Ta - Sa ∧ a - qa ≤ grow u η n Sa Ta - Sa)
    (hqb : qb - b ≤ grow u η m Sb Tb - Sb ∧ b - qb ≤ grow u η m Sb Tb - Sb)
    (hmN : m ≤ N) (hK : Sb * recip b ≤ K) (hT : Tb * recip b ≤ T)
    (hc : grow u η N K T - K ≤ 1 / 2) :
    ∃ X, (-X ≤ qa * qb⁻¹ ∧ qa * qb⁻¹ ≤ X) ∧
      (qa * qb⁻¹ - a * b⁻¹ ≤ X - Sa * (Sb * (recip b * recip b)) ∧
        a * b⁻¹ - qa * qb⁻¹ ≤ X - Sa * (Sb * (recip b * recip b))) ∧
      X ≤ grow u η (n + 2 * m) (Sa * (Sb * (recip b * recip b)))
        (Ta * (4 * (Tb * Tb * Tb) * (recip b * recip b))) ∧
      qb ≠ 0 ∧ (if recip qb ≤ 1 then 1 else recip qb) ≤ Ta * (4 * (Tb * Tb * Tb) * (recip b * recip b)) := by
  have hρ := recip_pos b
  obtain ⟨d1, d2, d3, -, d4⟩ := divisor_bounds (abs_le hb) hSTb hTb
  -- The divisor's error is at most half of its magnitude.
  have hE : (grow u η m Sb Tb - Sb) * recip b ≤ 1 / 2 := by
    have h1 := grow_sub_mono hu hη hmN (Rat.mul_nonneg hSb (Rat.le_of_lt hρ)) hK
      (Rat.mul_nonneg (show 0 ≤ Tb by grind) (Rat.le_of_lt hρ)) hT
    have h2 : (grow u η m Sb Tb - Sb) * recip b =
      grow u η m (Sb * recip b) (Tb * recip b) - Sb * recip b := by unfold grow; grind
    grind
  obtain ⟨q0, hinv, hr⟩ := inv_perturbed hb0 hqb hE
  -- Its inverse has twice the count.
  have h0 := sq_nonneg b
  have h3 := grow_twice hu hη (m := m) (Rat.mul_nonneg hSb h0)
    (Rat.mul_nonneg (show 0 ≤ Tb by grind) h0) d3
  have h4 : 2 * (grow u η m Sb Tb - Sb) * (recip b * recip b) =
      2 * (grow u η m (Sb * (recip b * recip b)) (Tb * (recip b * recip b)) - Sb * (recip b * recip b)) := by
    unfold grow; grind
  have hbi : -(Sb * (recip b * recip b)) ≤ b⁻¹ ∧ b⁻¹ ≤ Sb * (recip b * recip b) := by
    have k1 := Rat.mul_le_mul_of_nonneg_right hb.1 h0
    have k2 := Rat.mul_le_mul_of_nonneg_right hb.2 h0
    rw [inv_eq]
    grind
  have h5 := Rat.mul_le_mul_of_nonneg_right hSTb h0
  obtain ⟨p1, p2, p3⟩ := mul_exact_bounds hu hη hSa hSTa (Rat.mul_nonneg hSb h0) (Rat.le_trans h5 d3) ha hbi
    hqa (show qb⁻¹ - b⁻¹ ≤ grow u η (2 * m) (Sb * (recip b * recip b))
        (4 * (Tb * Tb * Tb) * (recip b * recip b)) - Sb * (recip b * recip b) ∧ _ from ⟨by grind, by grind⟩)
  refine ⟨_, p1, p2, p3, q0, ?_⟩
  have h6 := (le_mul_of_one_le hTa d1).2
  split
  · exact Rat.le_trans d1 h6
  · exact Rat.le_trans hr (Rat.le_trans d4 h6)

/-- `k` relative errors and `k` scaled underflow errors on top of a value within the envelope. -/
private theorem rounds_step {q v w S T X W : Rat} {n k : Nat}
    (hw : (w - q).abs ≤ ((1 + fmt.unitRoundoff) ^ k - 1) * q.abs + k * (fmt.underflowError * W))
    (hqX : -X ≤ q ∧ q ≤ X) (hq : q - v ≤ X - S ∧ v - q ≤ X - S)
    (hX : X ≤ grow fmt.unitRoundoff fmt.underflowError n S T) (hT : 0 ≤ T) (hW : W ≤ T) :
    w - v ≤ grow fmt.unitRoundoff fmt.underflowError (n + k) S T - S ∧
      v - w ≤ grow fmt.unitRoundoff fmt.underflowError (n + k) S T - S := by
  have hu := Rat.le_of_lt (FloatFmt.unitRoundoff_pos fmt)
  have hη := Rat.le_of_lt (FloatFmt.underflowError_pos fmt)
  have h1 := grow_rounds hu hη (n := n) (S := S) hT k
  have g := one_le_pow (ρ := 1 + fmt.unitRoundoff) (by grind) k
  have h2 := Rat.mul_le_mul_of_nonneg_left hX (show 0 ≤ (1 + fmt.unitRoundoff) ^ k by grind)
  have h3 := Rat.mul_le_mul_of_nonneg_left (abs_le hqX) (show 0 ≤ (1 + fmt.unitRoundoff) ^ k - 1 by grind)
  have h4 := Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_left hW hη)
    (Rat.natCast_nonneg (a := k))
  obtain ⟨-, b1, b2⟩ := abs_bounds (w - q)
  exact ⟨by grind, by grind⟩

/-- **Every evaluation stays within the envelope of its own rounding count.** -/
theorem Evaluates.error {e : FExpr fmt} {n : Nat} {r : Float fmt} (h : Evaluates e n r)
    (hf : e.finite = true) (hov : NoOverflow fmt n e.abs1) (hc : Conditioned n e) :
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
    obtain ⟨q, hq, h1, h2⟩ := ih hf hov hc
    exact ⟨-q, toRat?_neg hq, by simp only [real, abs, abs1]; grind, by simp only [real, abs, abs1]; grind⟩
  | same _ hr ih => rw [hr]; exact ih hf hov hc
  | @add a b n m x y _ _ iha ihb =>
    simp only [finite, Bool.and_eq_true] at hf
    simp only [abs1] at hov
    have a0 := a.abs_nonneg; have a1 := a.abs1_bounds; have ar := a.real_bounds
    have b0 := b.abs_nonneg; have b1 := b.abs1_bounds; have br := b.real_bounds
    obtain ⟨qa, hqa, a2, a3⟩ := iha hf.1 (hov.mono (by omega) (by grind) (by grind))
      (hc.mono hf.1 (by omega) (Smaller.add a b).1)
    obtain ⟨qb, hqb, b2, b3⟩ := ihb hf.2 (hov.mono (by omega) (by grind) (by grind))
      (hc.mono hf.2 (by omega) (Smaller.add a b).2)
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
      (hc.mono hf.1 (by omega) (Smaller.sub a b).1)
    obtain ⟨qb, hqb, b2, b3⟩ := ihb hf.2 (hov.mono (by omega) (by grind) (by grind))
      (hc.mono hf.2 (by omega) (Smaller.sub a b).2)
    have hX := grow_add hu hη (n := n) (m := m) a0 (Rat.le_trans a0 a1.1) b0 (Rat.le_trans b0 b1.1)
    simp only [real, abs, abs1]
    exact round_step (sub_error hqa hqb (by grind) (by grind)
      (hov.lt (by omega) (by omega) (by grind) (by grind) hX)) (by grind) hX (by grind)
  | @mul a b n m x y _ _ iha ihb =>
    simp only [finite, Bool.and_eq_true] at hf
    simp only [abs1] at hov
    have hs := Smaller.mul hf.1 hf.2
    obtain ⟨qa, hqa, a2⟩ := iha hf.1 (hov.mono (by omega) a.abs1_nonneg hs.1.abs1)
      (hc.mono hf.1 (by omega) hs.1)
    obtain ⟨qb, hqb, b2⟩ := ihb hf.2 (hov.mono (by omega) b.abs1_nonneg hs.2.abs1)
      (hc.mono hf.2 (by omega) hs.2)
    obtain ⟨h1, h2, h3⟩ := mul_exact_bounds hu hη a.abs_nonneg a.abs1_bounds.1 b.abs_nonneg
      b.abs1_bounds.1 a.real_bounds b.real_bounds a2 b2
    have h4 := (FExpr.mul a b).abs1_bounds
    exact round_step (mul_error hqa hqb h1.1 h1.2
      (hov.lt (by omega) (by omega) (FExpr.mul a b).abs_nonneg h4.1 h3)) h2 h3 h4.2
  | @fma a b c n m k x y z _ _ _ iha ihb ihc | @fmaExact a b c n m k x y z _ _ _ iha ihb ihc =>
    simp only [finite, Bool.and_eq_true] at hf
    have h4 := (FExpr.mul a b).abs1_bounds
    have h0 := (FExpr.mul a b).abs_nonneg
    have hr := (FExpr.mul a b).real_bounds
    have c0 := c.abs_nonneg; have c1 := c.abs1_bounds; have cr := c.real_bounds
    obtain ⟨hab, hsc⟩ := Smaller.add (.mul a b) c
    have hs := Smaller.mul hf.1.1 hf.1.2
    have hsa := hab.trans hs.1
    have hsb := hab.trans hs.2
    obtain ⟨qa, hqa, a2⟩ := iha hf.1.1 (hov.mono (by omega) a.abs1_nonneg hsa.abs1)
      (hc.mono hf.1.1 (by omega) hsa)
    obtain ⟨qb, hqb, b2⟩ := ihb hf.1.2 (hov.mono (by omega) b.abs1_nonneg hsb.abs1)
      (hc.mono hf.1.2 (by omega) hsb)
    obtain ⟨qc, hqc, c2, c3⟩ := ihc hf.2 (hov.mono (by omega) c.abs1_nonneg hsc.abs1)
      (hc.mono hf.2 (by omega) hsc)
    obtain ⟨h1, h2, h3⟩ := mul_exact_bounds hu hη a.abs_nonneg a.abs1_bounds.1 b.abs_nonneg
      b.abs1_bounds.1 a.real_bounds b.real_bounds a2 b2
    simp only [abs, abs1, real] at h0 h4 hr hov ⊢
    have hX := grow_add hu hη (n := n + m) (m := k) h0 (Rat.le_trans h0 h4.1) c0 (Rat.le_trans c0 c1.1)
    exact fma_step hqa hqb hqc (X := grow fmt.unitRoundoff fmt.underflowError n a.abs a.abs1 *
        grow fmt.unitRoundoff fmt.underflowError m b.abs b.abs1 +
        grow fmt.unitRoundoff fmt.underflowError k c.abs c.abs1)
      (by grind) (by grind) (Rat.le_trans (by grind) hX) (by grind) (by grind) (by grind) hov _
      (by first | exact .inl rfl | exact .inr rfl)
  | @div a b n m x y _ _ iha ihb | @quot a b n m x y r _ _ hquot iha ihb =>
    simp only [finite, Bool.and_eq_true, decide_eq_true_eq] at hf
    have hk := fmt.quotRoundings_pos
    obtain ⟨hsa, hsb, hκ⟩ := Smaller.div hf.1.1 hf.1.2 hf.2
    obtain ⟨qa, hqa, a2⟩ := iha hf.1.1 (hov.mono (by omega) a.abs1_nonneg hsa.abs1)
      (hc.mono hf.1.1 (by omega) hsa)
    obtain ⟨qb, hqb, b2⟩ := ihb hf.1.2 (hov.mono (by omega) b.abs1_nonneg hsb.abs1)
      (hc.mono hf.1.2 (by omega) hsb)
    have hR : b.abs1 * recip b.real ≤ (FExpr.div a b).abs1 := by
      obtain ⟨d1, -, -, d4, -⟩ := divisor_bounds (abs_le b.real_bounds) b.abs1_bounds.1 b.abs1_bounds.2
      exact Rat.le_trans d4 (le_mul_of_one_le a.abs1_bounds.2 d1).2
    obtain ⟨X, h1, h2, h3, h0, hW⟩ := quotient_bounds hu hη a.abs_nonneg a.abs1_bounds.2 a.abs1_bounds.1
      b.abs_nonneg b.abs1_bounds.2 b.abs1_bounds.1 a.real_bounds b.real_bounds hf.2 a2 b2
      (by omega) hκ hR (hc.resolve_left (by simp [divides]))
    have h4 := (FExpr.div a b).abs1_bounds
    first
      | -- Any computed quotient.
        obtain ⟨p, q, w, hp, hq, hr, hw⟩ := hquot
        rw [hqa] at hp; rw [hqb] at hq
        cases hp; cases hq
        exact ⟨w, hr, rounds_step hw h1 h2 h3 (Rat.le_trans (by decide) h4.2) hW⟩
      | -- An IEEE division.
        have hd := div_error hqa hqb h0 (by rw [Rat.div_def]; exact h1.1) (by rw [Rat.div_def]; exact h1.2)
          (hov.lt (by omega) (Nat.le_succ (n + 2 * m)) (FExpr.div a b).abs_nonneg h4.1 h3)
        rw [Rat.div_def] at hd
        exact round_step hd h2 h3 h4.2

/-! ## Rewrites -/

/-- `e'` computes the real value of `e` over finite leaves and nonzero divisors, with no larger
magnitudes. The laws of a field have this property (below) unless they add terms that cancel. -/
structure Rewrites (e e' : FExpr fmt) : Prop where
  finite : e'.finite = true
  real : e'.real = e.real
  abs : e'.abs ≤ e.abs
  smaller : Smaller e e'

namespace Rewrites

variable {a a' b b' c : FExpr fmt}

theorem refl {e : FExpr fmt} (h : e.finite = true) : Rewrites e e :=
  ⟨h, rfl, Rat.le_refl, Rat.le_refl, Rat.le_refl, id⟩

theorem trans (h : Rewrites a b) (h' : Rewrites b c) : Rewrites a c :=
  ⟨h'.finite, h'.real.trans h.real, Rat.le_trans h'.abs h.abs, h.smaller.trans h'.smaller⟩

theorem add (ha : Rewrites a a') (hb : Rewrites b b') : Rewrites (.add a b) (.add a' b') := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ha
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := hb
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [FExpr.finite, FExpr.real, FExpr.abs, FExpr.abs1, FExpr.cond,
    FExpr.divides, Bool.and_eq_true, Bool.or_eq_false_iff] <;> grind

theorem sub (ha : Rewrites a a') (hb : Rewrites b b') : Rewrites (.sub a b) (.sub a' b') := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ha
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := hb
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [FExpr.finite, FExpr.real, FExpr.abs, FExpr.abs1, FExpr.cond,
    FExpr.divides, Bool.and_eq_true, Bool.or_eq_false_iff] <;> grind

theorem mul (ha : Rewrites a a') (hb : Rewrites b b') : Rewrites (.mul a b) (.mul a' b') := by
  have ca := Rat.le_trans (cond_nonneg ha.finite) ha.smaller.cond
  have cb := cond_nonneg hb.finite
  refine ⟨?_, ?_, mul_le_mul' ha.abs hb.abs b'.abs_nonneg a.abs_nonneg,
    mul_le_mul' ha.smaller.abs1 hb.smaller.abs1 b'.abs1_nonneg a.abs1_nonneg,
    mul_le_mul' ha.smaller.cond hb.smaller.cond cb ca, ?_⟩
  · simp only [FExpr.finite, Bool.and_eq_true]; exact ⟨ha.finite, hb.finite⟩
  · simp only [FExpr.real, ha.real, hb.real]
  · simp only [FExpr.divides, Bool.or_eq_false_iff]
    exact fun h => ⟨ha.smaller.divides h.1, hb.smaller.divides h.2⟩

theorem neg (ha : Rewrites a a') : Rewrites (.neg a) (.neg a') :=
  ⟨ha.finite, congrArg (- ·) ha.real, ha.abs, ha.smaller.abs1, ha.smaller.cond, ha.smaller.divides⟩

theorem div (ha : Rewrites a a') (hb : Rewrites b b') (h0 : b.real ≠ 0) :
    Rewrites (.div a b) (.div a' b') := by
  have ca := Rat.le_trans (cond_nonneg ha.finite) ha.smaller.cond
  have cb' := cond_nonneg hb.finite
  have cb := Rat.le_trans cb' hb.smaller.cond
  have hρ := Rat.le_of_lt (recip_pos b.real)
  have hq := sq_nonneg b.real
  have t0 := b'.abs1_nonneg
  have t := hb.smaller.abs1
  have t2 := mul_le_mul' t t t0 (Rat.le_trans t0 t)
  have t3 := mul_le_mul' t2 t t0 (Rat.mul_nonneg (Rat.le_trans t0 t) (Rat.le_trans t0 t))
  have hS := Rat.mul_le_mul_of_nonneg_right hb.abs hq
  have hκ := Rat.mul_le_mul_of_nonneg_right hb.abs hρ
  refine ⟨?_, ?_, ?_, ?_, ?_, fun h => by cases h⟩
  · simp only [FExpr.finite, Bool.and_eq_true, decide_eq_true_eq, hb.real]
    exact ⟨⟨ha.finite, hb.finite⟩, h0⟩
  · simp only [FExpr.real, ha.real, hb.real]
  · simp only [FExpr.abs, hb.real]
    exact mul_le_mul' ha.abs hS (Rat.mul_nonneg b'.abs_nonneg hq) a.abs_nonneg
  · simp only [FExpr.abs1, hb.real]
    exact mul_le_mul' ha.smaller.abs1 (Rat.mul_le_mul_of_nonneg_right (by grind) hq)
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.mul_nonneg t0 t0) t0)) hq) a.abs1_nonneg
  · simp only [FExpr.cond, hb.real]
    exact mul_le_mul' ha.smaller.cond (mul_le_mul' hb.smaller.cond hκ (Rat.mul_nonneg b'.abs_nonneg hρ) cb)
      (Rat.mul_nonneg cb' (Rat.mul_nonneg b'.abs_nonneg hρ)) ca

/-- `a·(b + c)` and `a·b + a·c`. -/
theorem distrib {a b c : FExpr fmt} (h : (FExpr.mul a (.add b c)).finite = true) :
    Rewrites (.mul a (.add b c)) (.add (.mul a b) (.mul a c)) := by
  simp only [FExpr.finite, Bool.and_eq_true] at h
  have ca := cond_nonneg h.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [FExpr.finite, FExpr.real, FExpr.abs, FExpr.abs1, FExpr.cond,
    FExpr.divides, Bool.and_eq_true, Bool.or_eq_false_iff]
  case refine_5 => simp only [Rat.mul_comm a.cond, max_mul _ _ ca]; exact Rat.le_refl
  all_goals grind

/-- `a·b + a·c` and `a·(b + c)`. -/
theorem factor {a b c : FExpr fmt} (h : (FExpr.add (.mul a b) (.mul a c)).finite = true) :
    Rewrites (.add (.mul a b) (.mul a c)) (.mul a (.add b c)) := by
  simp only [FExpr.finite, Bool.and_eq_true] at h
  have ca := cond_nonneg h.1.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [FExpr.finite, FExpr.real, FExpr.abs, FExpr.abs1, FExpr.cond,
    FExpr.divides, Bool.and_eq_true, Bool.or_eq_false_iff]
  case refine_5 => simp only [Rat.mul_comm a.cond, max_mul _ _ ca]; exact Rat.le_refl
  all_goals grind

end Rewrites

/-- Association, commutation and the laws of negation, at every place of an expression. A quotient
associates with a product on its left. -/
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
  | div {a a' b b'} : Rearranged a a' → Rearranged b b' → Rearranged (div a b) (div a' b')
  | mulDiv (a b c) : Rearranged (.div (.mul a b) c) (.mul a (.div b c))
  | negDiv (a b) : Rearranged (.neg (.div a b)) (.div (.neg a) b)
  | divNeg (a b) : Rearranged (.div a (.neg b)) (.neg (.div a b))

/-- What a rearrangement keeps. -/
structure SameSums (e e' : FExpr fmt) : Prop where
  finite : e'.finite = e.finite
  real : e'.real = e.real
  abs : e'.abs = e.abs
  abs1 : e'.abs1 = e.abs1
  cond : e'.cond = e.cond
  divides : e'.divides = e.divides
  size : e'.size = e.size
  work : e'.work = e.work

/-- A rearrangement keeps every sum of the envelope and the number of operations. -/
theorem Rearranged.sums {e e' : FExpr fmt} (h : Rearranged e e') : SameSums e e' := by
  induction h with
  | refl => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | symm _ h => exact ⟨h.1.symm, h.2.symm, h.3.symm, h.4.symm, h.5.symm, h.6.symm, h.7.symm, h.8.symm⟩
  | trans _ _ h h' => exact ⟨h'.1.trans h.1, h'.2.trans h.2, h'.3.trans h.3, h'.4.trans h.4,
      h'.5.trans h.5, h'.6.trans h.6, h'.7.trans h.7, h'.8.trans h.8⟩
  | add _ _ h h' | mul _ _ h h' | div _ _ h h' =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩ := h'
    constructor <;> simp only [FExpr.finite, FExpr.real, FExpr.abs, FExpr.abs1, FExpr.cond, FExpr.divides,
      FExpr.size, FExpr.work, *]
  | neg _ h => exact ⟨h.1, congrArg (- ·) h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩
  | divNeg a b =>
    constructor <;> simp only [FExpr.finite, FExpr.real, FExpr.abs, FExpr.abs1, FExpr.cond, FExpr.divides,
      FExpr.size, FExpr.work, recip_neg]
    · simp only [show (-b.real ≠ 0) = (b.real ≠ 0) by grind]
    · rw [show (-b.real)⁻¹ = -b.real⁻¹ by grind]; grind
  | _ => constructor <;> simp only [FExpr.finite, FExpr.real, FExpr.abs, FExpr.abs1, FExpr.cond,
      FExpr.divides, FExpr.size, FExpr.work] <;> grind

theorem Rearranged.rewrites {e e' : FExpr fmt} (h : Rearranged e e') (hf : e.finite = true) :
    Rewrites e e' := by
  have h := h.sums
  exact ⟨h.finite.trans hf, h.real, by rw [h.abs]; exact Rat.le_refl, by rw [h.abs1]; exact Rat.le_refl,
    by rw [h.cond]; exact Rat.le_refl, fun h' => h.divides.trans h'⟩

/-- The constant 1. -/
def one : FExpr fmt := .leaf (Float.roundRat fmt false 1)

private theorem one_sums : (one : FExpr fmt).finite = true ∧ (one : FExpr fmt).real = 1 ∧
    (one : FExpr fmt).abs = 1 ∧ (one : FExpr fmt).abs1 = 1 ∧ (one : FExpr fmt).cond = 1 ∧
    (one : FExpr fmt).divides = false := by
  cases fmt <;> decide +kernel

/-- The rules for quotients that take operations away: one division for two, and cancellation. -/
inductive Simplified : FExpr fmt → FExpr fmt → Prop where
  | rearranged {a b} : Rearranged a b → Simplified a b
  | trans {a b c} : Simplified a b → Simplified b c → Simplified a c
  | add {a a' b b'} : Simplified a a' → Simplified b b' → Simplified (add a b) (add a' b')
  | sub {a a' b b'} : Simplified a a' → Simplified b b' → Simplified (sub a b) (sub a' b')
  | mul {a a' b b'} : Simplified a a' → Simplified b b' → Simplified (mul a b) (mul a' b')
  | neg {a a'} : Simplified a a' → Simplified (neg a) (neg a')
  | div {a a' b b'} : Simplified a a' → Simplified b b' → Simplified (div a b) (div a' b')
  /-- `a / b / c` as `a / (b·c)`. -/
  | divDiv (a b c) : Simplified (.div (.div a b) c) (.div a (.mul b c))
  /-- `a / (b / c)` as `a·c / b`. -/
  | divQuot (a b c) : Simplified (.div a (.div b c)) (.div (.mul a c) b)
  /-- `a / c + b / c` as `(a + b) / c`. -/
  | addDiv (a b c) : Simplified (.add (.div a c) (.div b c)) (.div (.add a b) c)
  /-- `a·b / b` as `a`. -/
  | cancel (a b) : Simplified (.div (.mul a b) b) a
  /-- `b / (a·b)` as `1 / a`. -/
  | cancelDivisor (a b) : Simplified (.div b (.mul a b)) (.div one a)
  | self (a) : Simplified (.div a a) one

/-- `arcp`: any quotient as a product with the reciprocal, at every place of an expression. -/
inductive Reciprocal : FExpr fmt → FExpr fmt → Prop where
  | refl (e) : Reciprocal e e
  | add {a a' b b'} : Reciprocal a a' → Reciprocal b b' → Reciprocal (add a b) (add a' b')
  | sub {a a' b b'} : Reciprocal a a' → Reciprocal b b' → Reciprocal (sub a b) (sub a' b')
  | mul {a a' b b'} : Reciprocal a a' → Reciprocal b b' → Reciprocal (mul a b) (mul a' b')
  | neg {a a'} : Reciprocal a a' → Reciprocal (neg a) (neg a')
  | div {a a' b b'} : Reciprocal a a' → Reciprocal b b' → Reciprocal (div a b) (div a' b')
  | recip {a a' b b'} : Reciprocal a a' → Reciprocal b b' →
      Reciprocal (div a b) (mul a' (div one b'))

theorem Reciprocal.rewrites {e e' : FExpr fmt} (h : Reciprocal e e') (hf : e.finite = true) :
    Rewrites e e' := by
  induction h with
  | refl => exact .refl hf
  | neg _ ih => exact (ih hf).neg
  | add _ _ iha ihb => simp only [FExpr.finite, Bool.and_eq_true] at hf; exact (iha hf.1).add (ihb hf.2)
  | sub _ _ iha ihb => simp only [FExpr.finite, Bool.and_eq_true] at hf; exact (iha hf.1).sub (ihb hf.2)
  | mul _ _ iha ihb => simp only [FExpr.finite, Bool.and_eq_true] at hf; exact (iha hf.1).mul (ihb hf.2)
  | div _ _ iha ihb =>
    simp only [FExpr.finite, Bool.and_eq_true, decide_eq_true_eq] at hf
    exact (iha hf.1.1).div (ihb hf.1.2) hf.2
  | @recip a a' b b' _ _ iha ihb =>
    simp only [FExpr.finite, Bool.and_eq_true, decide_eq_true_eq] at hf
    have h := (iha hf.1.1).div (ihb hf.1.2) hf.2
    have hf' := h.finite
    simp only [FExpr.finite, Bool.and_eq_true, decide_eq_true_eq] at hf'
    obtain ⟨o1, o2, o3, o4, o5, -⟩ := one_sums (fmt := fmt)
    refine h.trans ⟨?_, ?_, ?_, ?_, ?_, fun h => by cases h⟩ <;>
      simp only [FExpr.finite, FExpr.real, FExpr.abs, FExpr.abs1, FExpr.cond, o1, o2, o3, o4, o5,
        Bool.and_eq_true, decide_eq_true_eq, Rat.one_mul]
    · exact ⟨hf'.1.1, ⟨trivial, hf'.1.2⟩, hf'.2⟩
    all_goals exact Rat.le_refl

theorem Reciprocal.work_le {e e' : FExpr fmt} (h : Reciprocal e e') : e'.work ≤ e.size := by
  induction h with
  | refl => exact work_le_size _
  | _ => simp only [FExpr.work, FExpr.size, one] at *; omega

private theorem one_le_mul {x y : Rat} (hx : 1 ≤ x) (hy : 1 ≤ y) : 1 ≤ x * y :=
  Rat.le_trans hx (le_mul_of_one_le hx hy).1

private theorem le_mul_right {x y : Rat} (hx : 0 ≤ x) (hy : 1 ≤ y) : x ≤ x * y := by
  have := Rat.mul_le_mul_of_nonneg_left hy hx
  grind

private theorem cube_nonneg (b : FExpr fmt) :
    0 ≤ 4 * (b.abs1 * b.abs1 * b.abs1) * (recip b.real * recip b.real) :=
  Rat.mul_nonneg (Rat.mul_nonneg (by decide)
    (Rat.mul_nonneg (Rat.mul_nonneg b.abs1_nonneg b.abs1_nonneg) b.abs1_nonneg)) (sq_nonneg _)

/-- The condition number of a nonzero divisor, and its weighted form. -/
private theorem divisor_ge (b : FExpr fmt) (h : b.real ≠ 0) :
    1 ≤ b.abs * recip b.real ∧ 1 ≤ b.abs1 * recip b.real := by
  have hρ := Rat.le_of_lt (recip_pos b.real)
  have h1 := Rat.mul_le_mul_of_nonneg_right (abs_le b.real_bounds) hρ
  rw [abs_mul_recip h] at h1
  exact ⟨h1, Rat.le_trans h1 (Rat.mul_le_mul_of_nonneg_right b.abs1_bounds.1 hρ)⟩

theorem Simplified.size_le {e e' : FExpr fmt} (h : Simplified e e') : e'.size ≤ e.size := by
  have := fmt.quotRoundings_pos
  induction h with
  | rearranged h => exact Nat.le_of_eq h.sums.size
  | trans _ _ h h' => exact Nat.le_trans h' h
  | _ => simp only [FExpr.size, one] at *; omega

theorem Simplified.rewrites {e e' : FExpr fmt} (h : Simplified e e') (hf : e.finite = true) :
    Rewrites e e' := by
  induction h with
  | rearranged h => exact h.rewrites hf
  | trans _ _ iha ihb => exact (iha hf).trans (ihb (iha hf).finite)
  | neg _ ih => exact (ih hf).neg
  | add _ _ iha ihb => simp only [FExpr.finite, Bool.and_eq_true] at hf; exact (iha hf.1).add (ihb hf.2)
  | sub _ _ iha ihb => simp only [FExpr.finite, Bool.and_eq_true] at hf; exact (iha hf.1).sub (ihb hf.2)
  | mul _ _ iha ihb => simp only [FExpr.finite, Bool.and_eq_true] at hf; exact (iha hf.1).mul (ihb hf.2)
  | div _ _ iha ihb =>
    simp only [FExpr.finite, Bool.and_eq_true, decide_eq_true_eq] at hf
    exact (iha hf.1.1).div (ihb hf.1.2) hf.2
  | divDiv a b c =>
    simp only [FExpr.finite, Bool.and_eq_true, decide_eq_true_eq] at hf
    obtain ⟨⟨⟨⟨ha, hb⟩, b0⟩, hc⟩, c0⟩ := hf
    have hT := Rat.mul_nonneg (Rat.mul_nonneg a.abs1_nonneg (cube_nonneg b)) (cube_nonneg c)
    refine ⟨?_, ?_, ?_, ?_, ?_, fun h => by cases h⟩ <;> simp only [FExpr.finite, FExpr.real, FExpr.abs,
      FExpr.abs1, FExpr.cond, recip_mul b0 c0, Bool.and_eq_true]
    · exact ⟨⟨ha, hb, hc⟩, by grind⟩
    all_goals grind
  | divQuot a b c =>
    simp only [FExpr.finite, Bool.and_eq_true, decide_eq_true_eq] at hf
    obtain ⟨⟨ha, ⟨hb, hc⟩, c0⟩, bc0⟩ := hf
    simp only [FExpr.real] at bc0
    have b0 : b.real ≠ 0 := fun h => bc0 (by rw [h, Rat.zero_mul])
    have c0' : c.real⁻¹ ≠ 0 := fun h => bc0 (by rw [h, Rat.mul_zero])
    have hc1 := abs_mul_recip c0
    obtain ⟨sc, tc⟩ := divisor_ge c c0
    have h2 := one_le_mul sc sc
    have h3 := one_le_mul (one_le_mul tc tc) (one_le_mul tc tc)
    have h4 := one_le_mul (one_le_mul c.abs1_bounds.2 c.abs1_bounds.2)
      (one_le_mul c.abs1_bounds.2 c.abs1_bounds.2)
    have hK := Rat.mul_nonneg (Rat.mul_nonneg (cond_nonneg ha) (cond_nonneg hc))
      (Rat.mul_nonneg (cond_nonneg hb) (Rat.mul_nonneg b.abs_nonneg (Rat.le_of_lt (recip_pos b.real))))
    have hT := Rat.mul_nonneg (Rat.mul_nonneg a.abs1_nonneg c.abs1_nonneg) (cube_nonneg b)
    refine ⟨?_, ?_, ?_, ?_, ?_, fun h => by cases h⟩ <;> simp only [FExpr.finite, FExpr.real, FExpr.abs,
      FExpr.abs1, FExpr.cond, recip_mul b0 c0', recip_inv c0, Bool.and_eq_true, decide_eq_true_eq]
    · exact ⟨⟨⟨ha, hc⟩, hb⟩, b0⟩
    · grind
    · refine le_of_eq ?_
      generalize recip c.real = ρ at *
      generalize c.real.abs = γ at *
      grind
    -- The factor `|c|·(1 / |c|) = 1` appears once more on the left.
    · have h5 := le_mul_right hT (one_le_mul h3 h4)
      have h6 := Rat.le_trans h5 (le_mul_right (Rat.le_trans hT h5)
        (show 1 ≤ 64 * (c.real.abs * recip c.real * (c.real.abs * recip c.real)) by rw [hc1]; decide +kernel))
      clear h5 hc1
      grind
    · have h5 := le_mul_right hK h2
      have h6 := Rat.le_trans h5 (le_mul_right (Rat.le_trans hK h5)
        (show 1 ≤ c.real.abs * recip c.real by rw [hc1]; exact Rat.le_refl))
      clear h5 hc1
      grind
  | addDiv a b c =>
    simp only [FExpr.finite, Bool.and_eq_true, decide_eq_true_eq] at hf
    obtain ⟨⟨⟨ha, hc⟩, c0⟩, ⟨hb, -⟩, -⟩ := hf
    have hK := Rat.mul_nonneg (cond_nonneg hc)
      (Rat.mul_nonneg c.abs_nonneg (Rat.le_of_lt (recip_pos c.real)))
    refine ⟨?_, ?_, ?_, ?_, ?_, fun h => by cases h⟩ <;> simp only [FExpr.finite, FExpr.real, FExpr.abs,
      FExpr.abs1, FExpr.cond, Bool.and_eq_true, decide_eq_true_eq]
    · exact ⟨⟨⟨ha, hb⟩, hc⟩, c0⟩
    · grind
    · grind
    · grind
    · exact le_of_eq (max_mul _ _ hK)
  | cancel a b =>
    simp only [FExpr.finite, Bool.and_eq_true, decide_eq_true_eq] at hf
    obtain ⟨⟨⟨ha, hb⟩, -⟩, b0⟩ := hf
    obtain ⟨sb, tb⟩ := divisor_ge b b0
    have kb := b.cond_bounds hb
    refine ⟨ha, ?_, ?_, ?_, ?_, fun h => by cases h⟩ <;> simp only [FExpr.real, FExpr.abs, FExpr.abs1,
      FExpr.cond]
    · have := Rat.mul_inv_cancel _ b0; grind
    · have := le_mul_right a.abs_nonneg (one_le_mul sb sb); grind
    · have h1 := one_le_mul (one_le_mul b.abs1_bounds.2 b.abs1_bounds.2) (one_le_mul tb tb)
      have h2 := le_mul_right a.abs1_nonneg h1
      have h3 := Rat.mul_nonneg a.abs1_nonneg (Rat.le_trans (by decide) h1)
      grind
    · have := le_mul_right (cond_nonneg ha) (one_le_mul (one_le_mul kb kb) sb); grind
  | cancelDivisor a b =>
    simp only [FExpr.finite, Bool.and_eq_true, decide_eq_true_eq] at hf
    obtain ⟨⟨hb, ha, -⟩, ab0⟩ := hf
    simp only [FExpr.real] at ab0
    have a0 : a.real ≠ 0 := fun h => ab0 (by rw [h, Rat.zero_mul])
    have b0 : b.real ≠ 0 := fun h => ab0 (by rw [h, Rat.mul_zero])
    obtain ⟨sb, tb⟩ := divisor_ge b b0
    have kb := b.cond_bounds hb
    obtain ⟨o1, o2, o3, o4, o5, -⟩ := one_sums (fmt := fmt)
    refine ⟨?_, ?_, ?_, ?_, ?_, fun h => by cases h⟩ <;> simp only [FExpr.finite, FExpr.real, FExpr.abs,
      FExpr.abs1, FExpr.cond, recip_mul a0 b0, o1, o2, o3, o4, o5, Bool.and_eq_true, decide_eq_true_eq]
    · exact ⟨⟨trivial, ha⟩, a0⟩
    · have := Rat.mul_inv_cancel _ b0; rw [Rat.inv_mul_rev]; grind
    · have := le_mul_right (Rat.mul_nonneg a.abs_nonneg (sq_nonneg a.real)) (one_le_mul sb sb); grind
    · have := le_mul_right (cube_nonneg a)
        (one_le_mul (one_le_mul b.abs1_bounds.2 b.abs1_bounds.2) (one_le_mul tb tb))
      grind
    · have := le_mul_right (Rat.mul_nonneg (cond_nonneg ha)
        (Rat.mul_nonneg a.abs_nonneg (Rat.le_of_lt (recip_pos a.real)))) (one_le_mul (one_le_mul kb kb) sb)
      grind
  | self a =>
    simp only [FExpr.finite, Bool.and_eq_true, decide_eq_true_eq] at hf
    obtain ⟨⟨ha, -⟩, a0⟩ := hf
    obtain ⟨sa, ta⟩ := divisor_ge a a0
    have ka := a.cond_bounds ha
    obtain ⟨o1, o2, o3, o4, o5, o6⟩ := one_sums (fmt := fmt)
    refine ⟨o1, ?_, ?_, ?_, ?_, fun _ => o6⟩ <;> simp only [FExpr.real, FExpr.abs, FExpr.abs1, FExpr.cond,
      o2, o3, o4, o5]
    · exact (Rat.mul_inv_cancel _ a0).symm
    · have := one_le_mul sa sa; grind
    · have := one_le_mul (one_le_mul a.abs1_bounds.2 a.abs1_bounds.2) (one_le_mul ta ta); grind
    · have := one_le_mul (one_le_mul ka ka) sa; grind

/-! ## Soundness -/

/-- **Soundness of the envelope.** A result of evaluating any rewritten form of `e` is a permitted
result of `e`, if no path has more roundings than `e` has operations. -/
theorem permitted_of_evaluates {e e' : FExpr fmt} {n : Nat} {r : Float fmt} (hfit : e.Fits)
    (hrw : Rewrites e e') (h : Evaluates e' n r) (hn : n ≤ e.size) : e.Permitted r := by
  obtain ⟨q, hq, h1, h2⟩ := h.error hrw.finite (hfit.2.1.mono hn e'.abs1_nonneg hrw.smaller.abs1)
    (hfit.2.2.mono hrw.finite hn hrw.smaller)
  have h3 := grow_sub_mono (Rat.le_of_lt (FloatFmt.unitRoundoff_pos fmt))
    (Rat.le_of_lt (FloatFmt.underflowError_pos fmt)) hn e'.abs_nonneg hrw.abs e'.abs1_nonneg
    hrw.smaller.abs1
  have hr := hrw.real
  unfold Permitted err
  exact ⟨q, hq, by grind, by grind⟩

/-- **What the flags name**: quotients are merged or cancelled, then any of them becomes a product with
its reciprocal, and every association, commutation and contraction of the result is evaluated. -/
theorem permitted_of_flags {e e₁ e₂ e₃ : FExpr fmt} {n : Nat} {r : Float fmt} (hfit : e.Fits)
    (h₁ : Simplified e e₁) (h₂ : Reciprocal e₁ e₂) (h₃ : Rearranged e₂ e₃) (h : Evaluates e₃ n r) :
    e.Permitted r := by
  have r₁ := h₁.rewrites hfit.1
  have r₂ := h₂.rewrites r₁.finite
  refine permitted_of_evaluates hfit (r₁.trans (r₂.trans (h₃.rewrites r₂.finite))) h ?_
  exact Nat.le_trans h.count_le (h₃.sums.work ▸ Nat.le_trans h₂.work_le h₁.size_le)

/-- Without a merge or a reciprocal: every evaluation of every association, commutation and
contraction. -/
theorem Rearranged.permitted {e e' : FExpr fmt} {n : Nat} {r : Float fmt} (hfit : e.Fits)
    (hrw : Rearranged e e') (h : Evaluates e' n r) : e.Permitted r :=
  permitted_of_flags hfit (.rearranged hrw) (.refl _) (.refl _) h

/-- The strict result is permitted. -/
theorem permitted_eval {e : FExpr fmt} (hfit : e.Fits) : e.Permitted e.eval :=
  have ⟨_, h⟩ := e.evaluates_eval
  (Rearranged.refl e).permitted hfit h

/-- A finite float is a leaf that fits. -/
theorem fits_leaf {r : Float fmt} {q : Rat} (h : r.toRat? = some q) : (leaf r).Fits := by
  obtain ⟨_, _, _, h, -⟩ := exists_finite_of_toRat? h
  exact ⟨by simp [finite, Float.isFinite, h], .inl rfl, .inl rfl⟩

/-- A leaf has no error of its own. -/
@[simp] theorem err_leaf (x : Float fmt) : (leaf x).err = 0 := by
  simp only [err_eq, size, Rat.pow_zero]
  grind

/-- A use of a leaf sees its value; the sign of a zero is free. -/
theorem Permitted.of_leaf {x r : Float fmt} {q : Rat} (h : (leaf x).Permitted r) (hx : x.toRat? = some q) :
    r.toRat? = some q := by
  obtain ⟨q', hr, h1, h2⟩ := h
  simp only [err_leaf, real, leafVal, hx, Option.getD_some] at h1 h2
  rw [hr, show q' = q by grind]

/-- A permitted result is not zero if the envelope excludes it. -/
theorem Permitted.ne_zero {e : FExpr fmt} {r : Float fmt} {q : Rat} (h : e.Permitted r)
    (h0 : e.err < e.real.abs) (hq : r.toRat? = some q) : q ≠ 0 := by
  obtain ⟨q', hq', h1, h2⟩ := h
  rw [hq] at hq'
  cases hq'
  rintro rfl
  have := abs_le (v := e.real) (S := e.err) ⟨by grind, by grind⟩
  grind

/-- Two expressions with disjoint envelopes are not both zero. -/
theorem nonzero_of_gap {a b : FExpr fmt} (h : b.real + b.err < a.real - a.err) :
    a.err < a.real.abs ∨ b.err < b.real.abs := by
  have ha := abs_bounds a.real
  have hb := abs_bounds b.real
  grind

end FExpr

end Zig
