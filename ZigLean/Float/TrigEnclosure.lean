import ZigLean.Float.Enclosure
import ZigLean.Float.Error

/-!
# Rational enclosures of `sin`, `cos` and `tan`

The certificates of `ZigLean/Float/Enclosure.lean` for the trigonometric functions, again without real
numbers. The Taylor series of the sine and the cosine at a rational `q` alternate, and from the term
`4m` on their terms decrease if `q² ≤ (4m+1)(4m+2)` (`TrigIndex q m`; every `q` has such an `m`). Then
the exact value lies between any two successive partial sums. `TrigBox q m` is the set of the pairs
`(s, c)` between the partial sums with `4m` and `4m+1` or `4m+2` terms and in `[-1, 1]`, so it contains
`(sin q, cos q)`.

A certificate of a property of `(sin q, cos q)` is an index at which the whole box has it (`TrigCert`):

* `SinGe q b` (`b ≤ sin q`), `SinLe`, `CosGe`, `CosLe`: every point of one box is on that side of `b`;
* `TanGe q b`, `TanLe q b`: the same for `s / c`, without the division, in a box that `c = 0` does not
  meet.

`TrigCert.common` proves that two certificates at one operand share a point, so none contradicts another
(`SinGe.consistent`, …). It is what makes the certificates mean something: a box without a point
would certify everything. Its core is `sin² + cos² ≤ 1` in the limit (`trig_norm`): the addition formula
`cos (q - q) = cos² q + sin² q`, an instance of `trig_add`, which the products of the partial sums meet up to a
rest that vanishes. No operand is reduced by a multiple of `π`, so the enclosures hold for every
`q`, but a certificate at a large `q` needs an index above `|q| / 4`. `TrigCert.near` gives the property at the
partial sums themselves, up to any distance; `ZigLean/Float/TrigMono.lean` proves from it where the
functions are monotone.

`SinGe.of_corner`, … evaluate a certificate: the ends of a box decide it.
-/

namespace Zig

/-! ## The series -/

/-- `q^k / k!`. -/
def expTerm (q : Rat) : Nat → Rat
  | 0 => 1
  | k + 1 => expTerm q k * q / (k + 1 : Nat)

/-- The first `4m` terms of the exponential series at `iq`, real part: `1 - q²/2! + …`. -/
def cosSum (q : Rat) : Nat → Rat
  | 0 => 0
  | m + 1 => cosSum q m + expTerm q (4 * m) - expTerm q (4 * m + 2)

/-- The first `4m` terms of the exponential series at `iq`, imaginary part: `q - q³/3! + …`. -/
def sinSum (q : Rat) : Nat → Rat
  | 0 => 0
  | m + 1 => sinSum q m + expTerm q (4 * m + 1) - expTerm q (4 * m + 3)

/-- From the term `4m` on, the terms of both series decrease. -/
def TrigIndex (q : Rat) (m : Nat) : Prop := q * q ≤ ((4 * m + 1) * (4 * m + 2) : Nat)

/-- `(s, c)` is a candidate for `(sin q, cos q)` after `4m` terms: each lies between two successive
partial sums and in `[-1, 1]`. -/
structure TrigBox (q : Rat) (m : Nat) (s c : Rat) : Prop where
  sin : ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ s = sinSum q m + t * expTerm q (4 * m + 1)
  cos : ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ c = cosSum q m + t * expTerm q (4 * m)
  sin_range : -1 ≤ s ∧ s ≤ 1
  cos_range : -1 ≤ c ∧ c ≤ 1

/-- `P (sin q) (cos q)`, certified by one box that lies in `P`. -/
def TrigCert (q : Rat) (P : Rat → Rat → Prop) : Prop :=
  ∃ m, TrigIndex q m ∧ ∀ s c, TrigBox q m s c → P s c

/-- `b ≤ sin q`. -/
def SinGe (q b : Rat) : Prop := TrigCert q fun s _ => b ≤ s
/-- `sin q ≤ b`. -/
def SinLe (q b : Rat) : Prop := TrigCert q fun s _ => s ≤ b
/-- `b ≤ cos q`. -/
def CosGe (q b : Rat) : Prop := TrigCert q fun _ c => b ≤ c
/-- `cos q ≤ b`. -/
def CosLe (q b : Rat) : Prop := TrigCert q fun _ c => c ≤ b
/-- `b ≤ tan q`. -/
def TanGe (q b : Rat) : Prop := TrigCert q fun s c => 0 < c ∧ b * c ≤ s ∨ c < 0 ∧ s ≤ b * c
/-- `tan q ≤ b`. -/
def TanLe (q b : Rat) : Prop := TrigCert q fun s c => 0 < c ∧ s ≤ b * c ∨ c < 0 ∧ b * c ≤ s

/-! ## The boxes are nested -/

theorem expTerm_succ (q : Rat) (k : Nat) : expTerm q (k + 1) * (k + 1 : Nat) = expTerm q k * q :=
  Rat.div_mul_cancel (by exact_mod_cast Nat.succ_ne_zero k)

/-- Two steps of the series multiply a term by a factor in `[0, 1]`, once the terms decrease. -/
private theorem expTerm_ratio {q : Rat} {k : Nat} (h : q * q ≤ ((k + 1) * (k + 2) : Nat)) :
    ∃ r, 0 ≤ r ∧ r ≤ 1 ∧ expTerm q (k + 2) = r * expTerm q k := by
  have hk : (0 : Rat) < ((k + 1) * (k + 2) : Nat) := Rat.natCast_pos.mpr (by simp)
  have he : q * q / ((k + 1) * (k + 2) : Nat) * ((k + 1) * (k + 2) : Nat) = q * q :=
    Rat.div_mul_cancel (by grind)
  refine ⟨q * q / ((k + 1) * (k + 2) : Nat), ?_, ?_, ?_⟩
  · exact Rat.le_of_mul_le_mul_right (by rw [he, Rat.zero_mul]; exact Rat.mul_self_nonneg q) hk
  · exact Rat.le_of_mul_le_mul_right (by rw [he, Rat.one_mul]; exact h) hk
  · have h1 := expTerm_succ q k
    have h2 := expTerm_succ q (k + 1)
    generalize q * q / ((k + 1) * (k + 2) : Nat) = r at *
    have : expTerm q (k + 2) * ((k + 1) * (k + 2) : Nat) =
        r * expTerm q k * ((k + 1) * (k + 2) : Nat) := by
      push_cast at *; grind
    exact Rat.le_antisymm (Rat.le_of_mul_le_mul_right (this ▸ Rat.le_refl) hk)
      (Rat.le_of_mul_le_mul_right (this ▸ Rat.le_refl) hk)

theorem TrigIndex.mono {q : Rat} {m n : Nat} (h : TrigIndex q m) (hmn : m ≤ n) : TrigIndex q n :=
  Rat.le_trans h (Rat.natCast_le_natCast.mpr (Nat.mul_le_mul (by omega) (by omega)))

/-- Every rational has an index. -/
theorem TrigIndex.exists (q : Rat) : ∃ m, TrigIndex q m := by
  obtain ⟨n, h1, h2⟩ := ExpIndex.exists q
  refine ⟨n, ?_⟩
  have h3 := (mul_abs_le (a := q) (b := q) (A := n) (B := n) (by grind) (by grind)).2
  refine Rat.le_trans h3 ?_
  have : n * n ≤ (4 * n + 1) * (4 * n + 2) := Nat.mul_le_mul (by omega) (by omega)
  exact_mod_cast Rat.natCast_le_natCast.mpr this

/-- The next partial sums are inside the present ones: with ratios `r`, `r'` of successive terms,
`1 - r + t r r'` is in `[0, 1]`. -/
private theorem nested_step {S T T2 T4 t r r' : Rat} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) (hr0' : 0 ≤ r') (hr1' : r' ≤ 1) (h2 : T2 = r * T) (h4 : T4 = r' * T2) :
    ∃ t', 0 ≤ t' ∧ t' ≤ 1 ∧ S + T - T2 + t * T4 = S + t' * T := by
  have h := Rat.mul_nonneg ht0 hr0'
  have h' := Rat.mul_nonneg ht0 (show 0 ≤ 1 - r' by grind)
  refine ⟨1 - r + t * (r' * r), ?_, ?_, by grind⟩
  · have := Rat.mul_nonneg h hr0
    grind
  · have := Rat.mul_nonneg (show 0 ≤ 1 - t * r' by grind) hr0
    grind

private theorem nested {q : Rat} {m n : Nat} (h : TrigIndex q m) (hmn : m ≤ n) (t : Rat)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (∃ t', 0 ≤ t' ∧ t' ≤ 1 ∧
      sinSum q n + t * expTerm q (4 * n + 1) = sinSum q m + t' * expTerm q (4 * m + 1)) ∧
    (∃ t', 0 ≤ t' ∧ t' ≤ 1 ∧
      cosSum q n + t * expTerm q (4 * n) = cosSum q m + t' * expTerm q (4 * m)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction d generalizing t with
  | zero => exact ⟨⟨t, ht0, ht1, rfl⟩, ⟨t, ht0, ht1, rfl⟩⟩
  | succ d ih =>
    have hn := h.mono (Nat.le_add_right m d)
    revert ih hn
    show _ → _ → (∃ t', 0 ≤ t' ∧ t' ≤ 1 ∧ sinSum q (m + d + 1) + t * expTerm q (4 * (m + d) + 5) = _) ∧
      (∃ t', 0 ≤ t' ∧ t' ≤ 1 ∧ cosSum q (m + d + 1) + t * expTerm q (4 * (m + d) + 4) = _)
    generalize m + d = n
    intro ih hn
    have le {a b : Nat} (hab : (4 * n + 1) * (4 * n + 2) ≤ a * b) : q * q ≤ (a * b : Nat) :=
      Rat.le_trans hn (Rat.natCast_le_natCast.mpr hab)
    obtain ⟨r0, a0, b0, e0⟩ := expTerm_ratio (q := q) (k := 4 * n) (le (Nat.le_refl _))
    obtain ⟨r1, a1, b1, e1⟩ := expTerm_ratio (q := q) (k := 4 * n + 1)
      (le (Nat.mul_le_mul (by omega) (by omega)))
    obtain ⟨r2, a2, b2, e2⟩ := expTerm_ratio (q := q) (k := 4 * n + 2)
      (le (Nat.mul_le_mul (by omega) (by omega)))
    obtain ⟨r3, a3, b3, e3⟩ := expTerm_ratio (q := q) (k := 4 * n + 3)
      (le (Nat.mul_le_mul (by omega) (by omega)))
    obtain ⟨t1, c1, d1, f1⟩ := nested_step (S := sinSum q n) ht0 ht1 a1 b1 a3 b3 e1 e3
    obtain ⟨t2, c2, d2, f2⟩ := nested_step (S := cosSum q n) ht0 ht1 a0 b0 a2 b2 e0 e2
    obtain ⟨u1, g1, h1, i1⟩ := (ih t1 c1 d1).1
    obtain ⟨u2, g2, h2, i2⟩ := (ih t2 c2 d2).2
    exact ⟨⟨u1, g1, h1, f1.trans i1⟩, ⟨u2, g2, h2, f2.trans i2⟩⟩

/-! ## `sin² + cos² ≤ 1` in the limit

`trigTerm q k` is `(i q)^k / k!` as a pair. The Cauchy product of the series with its conjugate has
the coefficients `trigConv`, which vanish from the second one on: `k` times one of them is `q - q` times
the one before. The product of two partial sums differs from the partial sum of the product by terms
that a geometric series bounds. -/

/-- `(i q)^k / k!`: real and imaginary part. -/
private def trigTerm (q : Rat) : Nat → Rat × Rat
  | 0 => (1, 0)
  | k + 1 => (-(trigTerm q k).2 * q / (k + 1 : Nat), (trigTerm q k).1 * q / (k + 1 : Nat))

private theorem trigTerm_succ (q : Rat) (k : Nat) :
    (trigTerm q (k + 1)).1 * (k + 1 : Nat) = -(trigTerm q k).2 * q ∧
      (trigTerm q (k + 1)).2 * (k + 1 : Nat) = (trigTerm q k).1 * q := by
  have h : ((k + 1 : Nat) : Rat) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  exact ⟨Rat.div_mul_cancel h, Rat.div_mul_cancel h⟩

private theorem trigTerm_eq (q : Rat) (m : Nat) :
    trigTerm q (4 * m) = (expTerm q (4 * m), 0) ∧
    trigTerm q (4 * m + 1) = (0, expTerm q (4 * m + 1)) ∧
    trigTerm q (4 * m + 2) = (-expTerm q (4 * m + 2), 0) ∧
    trigTerm q (4 * m + 3) = (0, -expTerm q (4 * m + 3)) := by
  have step {k : Nat} (h : trigTerm q k = (expTerm q k, 0)) :
      trigTerm q (k + 1) = (0, expTerm q (k + 1)) ∧
      trigTerm q (k + 2) = (-expTerm q (k + 2), 0) ∧
      trigTerm q (k + 3) = (0, -expTerm q (k + 3)) ∧
      trigTerm q (k + 4) = (expTerm q (k + 4), 0) := by
    simp only [trigTerm, h, expTerm, Rat.div_def, Rat.neg_mul, Rat.zero_mul, Rat.neg_neg, Rat.neg_zero,
      and_self]
  induction m with
  | zero => exact ⟨rfl, (step rfl).1, (step rfl).2.1, (step rfl).2.2.1⟩
  | succ m ih =>
    have h : trigTerm q (4 * (m + 1)) = (expTerm q (4 * (m + 1)), 0) := (step ih.1).2.2.2
    exact ⟨h, (step h).1, (step h).2.1, (step h).2.2.1⟩

private theorem sums_eq (q : Rat) (m : Nat) :
    ratSum (fun k => (trigTerm q k).1) (4 * m) = cosSum q m ∧
      ratSum (fun k => (trigTerm q k).2) (4 * m) = sinSum q m := by
  induction m with
  | zero => exact ⟨rfl, rfl⟩
  | succ m ih =>
    obtain ⟨h0, h1, h2, h3⟩ := trigTerm_eq q m
    show ratSum _ (4 * m + 4) = _ ∧ ratSum _ (4 * m + 4) = _
    simp only [ratSum, cosSum, sinSum, ih, h0, h1, h2, h3]
    constructor <;> grind

private theorem ratSum_congr {f g : Nat → Rat} {n : Nat} (h : ∀ j, j < n → f j = g j) :
    ratSum f n = ratSum g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [ratSum]; rw [ih fun j hj => h j (by omega), h n (by omega)]

private theorem ratSum_add (f g : Nat → Rat) (n : Nat) :
    ratSum (fun j => f j + g j) n = ratSum f n + ratSum g n := by
  induction n with
  | zero => exact (Rat.add_zero 0).symm
  | succ n ih => simp only [ratSum, ih]; grind

private theorem ratSum_mul (c : Rat) (f : Nat → Rat) (n : Nat) :
    ratSum (fun j => c * f j) n = c * ratSum f n := by
  induction n with
  | zero => simp [ratSum]
  | succ n ih => simp only [ratSum, ih]; grind

private theorem ratSum_front (f : Nat → Rat) (n : Nat) :
    ratSum f (n + 1) = f 0 + ratSum (fun j => f (j + 1)) n := by
  induction n with
  | zero => simp only [ratSum]; grind
  | succ n ih => rw [ratSum, ih, ratSum]; grind

/-- The Cauchy product up to the term `n`, summed along one factor. -/
private theorem ratSum_cauchy (a b : Nat → Rat) (n : Nat) :
    ratSum (fun j => a j * ratSum b (n - j)) n =
      ratSum (fun k => ratSum (fun j => a j * b (k - j)) (k + 1)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ratSum_congr (g := fun j => a j * ratSum b (n - j) + a j * b (n - j)) fun j hj => by
      rw [show n + 1 - j = n - j + 1 by omega, ratSum]; grind]
    rw [ratSum_add, ratSum, ih, ratSum, Nat.sub_self]
    simp only [ratSum]
    grind

/-- `Σ f j * g (k - j)`, the coefficient `k` of a Cauchy product. -/
private def ratConv (f g : Nat → Rat) (k : Nat) : Rat := ratSum (fun j => f j * g (k - j)) (k + 1)

/-- `k + 1` times a coefficient, with the weight `k + 1 = j + (k + 1 - j)` on the factors. -/
private theorem ratConv_succ (f g : Nat → Rat) (k : Nat) :
    ((k + 1 : Nat) : Rat) * ratConv f g (k + 1) =
      ratConv (fun j => f (j + 1) * (j + 1 : Nat)) g k + ratConv f (fun j => g (j + 1) * (j + 1 : Nat)) k := by
  have h : ((k + 1 : Nat) : Rat) * ratConv f g (k + 1) =
      ratSum (fun j => (j : Rat) * (f j * g (k + 1 - j))) (k + 2) +
        ratSum (fun j => ((k + 1 - j : Nat) : Rat) * (f j * g (k + 1 - j))) (k + 2) := by
    rw [ratConv, ← ratSum_mul, ← ratSum_add]
    refine ratSum_congr fun j hj => ?_
    have : ((k + 1 : Nat) : Rat) = (j : Rat) + ((k + 1 - j : Nat) : Rat) := by
      rw [← Rat.natCast_add]; congr 1; omega
    rw [this]; grind
  rw [h, ratSum_front]
  congr 1
  · have : ratSum (fun j => ((j + 1 : Nat) : Rat) * (f (j + 1) * g (k + 1 - (j + 1)))) (k + 1) =
        ratConv (fun j => f (j + 1) * (j + 1 : Nat)) g k :=
      ratSum_congr fun j _ => by rw [show k + 1 - (j + 1) = k - j by omega]; grind
    rw [this]; grind
  · rw [ratSum, Nat.sub_self]
    have : ratSum (fun j => ((k + 1 - j : Nat) : Rat) * (f j * g (k + 1 - j))) (k + 1) =
        ratConv f (fun j => g (j + 1) * (j + 1 : Nat)) k :=
      ratSum_congr fun j _ => by rw [show k + 1 - j = k - j + 1 by omega]; grind
    rw [this]; grind

/-- **The addition formula for the coefficients**: the Cauchy product of the series at `i a` and at
`i b` is the series at `i (a + b)`. -/
private theorem trigConv_eq (a b : Rat) (k : Nat) :
    ratConv (fun j => (trigTerm a j).1) (fun j => (trigTerm b j).1) k -
        ratConv (fun j => (trigTerm a j).2) (fun j => (trigTerm b j).2) k = (trigTerm (a + b) k).1 ∧
      ratConv (fun j => (trigTerm a j).2) (fun j => (trigTerm b j).1) k +
        ratConv (fun j => (trigTerm a j).1) (fun j => (trigTerm b j).2) k = (trigTerm (a + b) k).2 := by
  induction k with
  | zero => constructor <;> simp only [ratConv, ratSum, Nat.sub_self, trigTerm] <;> grind
  | succ k ih =>
    have hk : ((k + 1 : Nat) : Rat) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    obtain ⟨h1, h2⟩ := trigTerm_succ (a + b) k
    have left (c : Rat) (f g : Nat → Rat) : ratConv (fun j => f j * c) g k = c * ratConv f g k := by
      rw [ratConv, ratConv, ← ratSum_mul]; exact ratSum_congr fun j _ => by grind
    have right (c : Rat) (f g : Nat → Rat) : ratConv f (fun j => g j * c) k = c * ratConv f g k := by
      rw [ratConv, ratConv, ← ratSum_mul]; exact ratSum_congr fun j _ => by grind
    have neg1 (f g : Nat → Rat) : ratConv (fun j => -f j) g k = -1 * ratConv f g k := by
      rw [← left]; simp only [ratConv]; exact ratSum_congr fun j _ => by grind
    have neg2 (f g : Nat → Rat) : ratConv f (fun j => -g j) k = -1 * ratConv f g k := by
      rw [← right]; simp only [ratConv]; exact ratSum_congr fun j _ => by grind
    have cancel {x y : Rat} (h : ((k + 1 : Nat) : Rat) * x = y * (k + 1 : Nat)) : x = y := by
      have : ((k + 1 : Nat) : Rat) * (x - y) = 0 := by grind
      have := (Rat.mul_eq_zero.mp this).resolve_left hk
      grind
    have e1 := ratConv_succ (fun j => (trigTerm a j).1) (fun j => (trigTerm b j).1) k
    have e2 := ratConv_succ (fun j => (trigTerm a j).2) (fun j => (trigTerm b j).2) k
    have e3 := ratConv_succ (fun j => (trigTerm a j).2) (fun j => (trigTerm b j).1) k
    have e4 := ratConv_succ (fun j => (trigTerm a j).1) (fun j => (trigTerm b j).2) k
    simp only [trigTerm_succ, left, right, neg1, neg2] at e1 e2 e3 e4
    clear left right neg1 neg2
    obtain ⟨ih1, ih2⟩ := ih
    constructor <;> apply cancel
    · rw [h1, Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, e1, e2, ← ih2]
      clear e1 e2 e3 e4 h1 h2 ih1 ih2 cancel hk
      grind
    · rw [h2, Rat.mul_add, e3, e4, ← ih1]
      clear e1 e2 e3 e4 h1 h2 ih1 ih2 cancel hk
      grind

/-- Every term is below a geometric one: `|(i q)^k / k!| ≤ K / 4^k`. -/
private theorem trigTerm_bound (q : Rat) : ∃ K : Rat, 0 ≤ K ∧ ∀ k,
    (-K ≤ (trigTerm q k).1 * 4 ^ k ∧ (trigTerm q k).1 * 4 ^ k ≤ K) ∧
    (-K ≤ (trigTerm q k).2 * 4 ^ k ∧ (trigTerm q k).2 * 4 ^ k ≤ K) := by
  obtain ⟨N, hN1, hN2⟩ := ExpIndex.exists (4 * q)
  let B (K : Rat) (k : Nat) : Prop :=
    (-K ≤ (trigTerm q k).1 * 4 ^ k ∧ (trigTerm q k).1 * 4 ^ k ≤ K) ∧
    (-K ≤ (trigTerm q k).2 * 4 ^ k ∧ (trigTerm q k).2 * 4 ^ k ≤ K)
  have self (x : Rat) : -(x * x + 1) ≤ x ∧ x ≤ x * x + 1 := by
    have := Rat.mul_self_nonneg (x - 1 / 2)
    have := Rat.mul_self_nonneg (x + 1 / 2)
    constructor <;> grind
  have low : ∀ n : Nat, ∃ K : Rat, 0 ≤ K ∧ ∀ k, k ≤ n → B K k := by
    intro n
    induction n with
    | zero =>
      refine ⟨1, by decide, fun k hk => ?_⟩
      obtain rfl : k = 0 := by omega
      simp only [B, trigTerm]; decide +kernel
    | succ n ih =>
      obtain ⟨K, hK, h⟩ := ih
      have s1 := self ((trigTerm q (n + 1)).1 * 4 ^ (n + 1))
      have s2 := self ((trigTerm q (n + 1)).2 * 4 ^ (n + 1))
      have n1 := Rat.mul_self_nonneg ((trigTerm q (n + 1)).1 * 4 ^ (n + 1))
      have n2 := Rat.mul_self_nonneg ((trigTerm q (n + 1)).2 * 4 ^ (n + 1))
      generalize hx : (trigTerm q (n + 1)).1 * 4 ^ (n + 1) = x at *
      generalize hy : (trigTerm q (n + 1)).2 * 4 ^ (n + 1) = y at *
      refine ⟨K + (x * x + 1) + (y * y + 1), by grind, fun k hk => ?_⟩
      rcases Nat.lt_or_eq_of_le hk with hlt | rfl
      · obtain ⟨⟨_, _⟩, _, _⟩ := h k (by omega)
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> grind
      · simp only [B, hx, hy]
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> grind
  obtain ⟨K, hK, h⟩ := low N
  refine ⟨K, hK, fun k => ?_⟩
  -- from `N` on, a step does not increase `|term| * 4^k`
  have step {k : Nat} (hk : N ≤ k) {x y : Rat} (hx : -K ≤ x * 4 ^ k ∧ x * 4 ^ k ≤ K)
      (hy : y * (k + 1 : Nat) = x * q) : -K ≤ y * 4 ^ (k + 1) ∧ y * 4 ^ (k + 1) ≤ K := by
    have hk0 : (0 : Rat) < (k + 1 : Nat) := Rat.natCast_pos.mpr (by omega)
    have hNk : (N : Rat) ≤ (k + 1 : Nat) := Rat.natCast_le_natCast.mpr (by omega)
    have hm := mul_abs_le hx (show -((k + 1 : Nat) : Rat) ≤ 4 * q ∧ 4 * q ≤ (k + 1 : Nat) by
      constructor <;> grind)
    have he : y * 4 ^ (k + 1) * (k + 1 : Nat) = x * 4 ^ k * (4 * q) := by
      rw [Rat.pow_succ]; grind
    constructor
    · exact Rat.le_of_mul_le_mul_right (by rw [he]; grind) hk0
    · exact Rat.le_of_mul_le_mul_right (by rw [he]; exact hm.2) hk0
  rcases Nat.le_total k N with hk | hk
  · exact h k hk
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction d with
    | zero => exact h N (Nat.le_refl N)
    | succ d ih =>
      obtain ⟨a1, a2⟩ := trigTerm_succ q (N + d)
      have ih := ih (by omega)
      refine ⟨step (Nat.le_add_right N d) (x := -(trigTerm q (N + d)).2) ?_ a1,
        step (Nat.le_add_right N d) ih.1 a2⟩
      have := ih.2
      constructor <;> grind

/-- `c / 4^k`. -/
private def geo (c : Rat) (k : Nat) : Rat := c / 4 ^ k

private theorem pow4_pos (k : Nat) : (0 : Rat) < 4 ^ k := Rat.pow_pos (by decide)

private theorem pow4_add (j k : Nat) : (4 : Rat) ^ (j + k) = 4 ^ j * 4 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [← Nat.add_assoc, Rat.pow_succ, Rat.pow_succ, ih, Rat.mul_assoc]

private theorem geo_mul (c : Rat) (k : Nat) : geo c k * 4 ^ k = c :=
  Rat.div_mul_cancel (by have := pow4_pos k; grind)

private theorem geo_of_mul {c x : Rat} {k : Nat} (h : -c ≤ x * 4 ^ k ∧ x * 4 ^ k ≤ c) :
    -geo c k ≤ x ∧ x ≤ geo c k := by
  have hp := pow4_pos k
  have he := geo_mul c k
  constructor
  · exact Rat.le_of_mul_le_mul_right (by grind) hp
  · exact Rat.le_of_mul_le_mul_right (by grind) hp

private theorem geo_succ (c : Rat) (k : Nat) : geo c (k + 1) * 4 = geo c k := by
  have h := geo_mul c (k + 1)
  rw [Rat.pow_succ] at h
  have h' := geo_mul c k
  have hp := pow4_pos k
  exact Rat.le_antisymm (Rat.le_of_mul_le_mul_right (by grind) hp)
    (Rat.le_of_mul_le_mul_right (by grind) hp)

/-- The tail of a series below `K / 4^k` is below `2 K / 4^p`. -/
private theorem tail_bound {f : Nat → Rat} {K : Rat} (hK : 0 ≤ K)
    (hf : ∀ k, -geo K k ≤ f k ∧ f k ≤ geo K k) (p d : Nat) :
    -geo (2 * K) p ≤ ratSum f (p + d) - ratSum f p ∧
      ratSum f (p + d) - ratSum f p ≤ geo (2 * K) p := by
  have pos (c : Rat) (hc : 0 ≤ c) (k : Nat) : 0 ≤ geo c k :=
    Rat.le_of_mul_le_mul_right (by rw [geo_mul]; grind) (pow4_pos k)
  have two (k : Nat) : geo (2 * K) k = 2 * geo K k := by simp only [geo, Rat.div_def]; grind
  suffices -(geo (2 * K) p - geo (2 * K) (p + d)) ≤ ratSum f (p + d) - ratSum f p ∧
      ratSum f (p + d) - ratSum f p ≤ geo (2 * K) p - geo (2 * K) (p + d) by
    have := pos (2 * K) (by grind) (p + d)
    constructor <;> grind
  induction d with
  | zero => simp only [Nat.add_zero]; constructor <;> grind
  | succ d ih =>
    have h1 := hf (p + d)
    have h2 := geo_succ (2 * K) (p + d)
    have h3 := pos K hK (p + d)
    have h4 := two (p + d)
    show _ ≤ ratSum f (p + d + 1) - _ ∧ ratSum f (p + d + 1) - _ ≤ _ - geo (2 * K) (p + d + 1)
    rw [ratSum]
    constructor <;> grind

/-- What the Cauchy product of two partial sums leaves out. -/
private theorem rest_bound {f g : Nat → Rat} {K : Rat} (hK : 0 ≤ K)
    (hf : ∀ k, -geo K k ≤ f k ∧ f k ≤ geo K k) (hg : ∀ k, -geo K k ≤ g k ∧ g k ≤ geo K k) (n : Nat) :
    -(n * geo (2 * (K * K)) n) ≤ ratSum f n * ratSum g n - ratSum (ratConv f g) n ∧
      ratSum f n * ratSum g n - ratSum (ratConv f g) n ≤ n * geo (2 * (K * K)) n := by
  have split : ratSum f n * ratSum g n - ratSum (ratConv f g) n =
      ratSum (fun j => f j * (ratSum g n - ratSum g (n - j))) n := by
    have h := ratSum_add (fun j => f j * (ratSum g n - ratSum g (n - j))) (fun j => f j * ratSum g (n - j)) n
    rw [ratSum_cauchy, ratSum_congr (g := fun j => ratSum g n * f j) fun j _ => by grind, ratSum_mul] at h
    show _ - ratSum (fun k => ratSum (fun j => f j * g (k - j)) (k + 1)) n = _
    grind
  rw [split]
  suffices ∀ k, k ≤ n → -(k * geo (2 * (K * K)) n) ≤
      ratSum (fun j => f j * (ratSum g n - ratSum g (n - j))) k ∧
      ratSum (fun j => f j * (ratSum g n - ratSum g (n - j))) k ≤ k * geo (2 * (K * K)) n from
    this n (Nat.le_refl n)
  intro k hk
  induction k with
  | zero => simp only [ratSum]; constructor <;> grind
  | succ k ih =>
    have h1 := tail_bound hK hg (n - k) k
    rw [show n - k + k = n by omega] at h1
    have h2 := mul_abs_le (hf k) h1
    have h3 : geo K k * geo (2 * K) (n - k) = geo (2 * (K * K)) n := by
      have e1 := geo_mul K k
      have e2 := geo_mul (2 * K) (n - k)
      have e3 := geo_mul (2 * (K * K)) n
      have hp : (4 : Rat) ^ n = 4 ^ k * 4 ^ (n - k) := by
        rw [← pow4_add]; congr 1; omega
      have : geo K k * geo (2 * K) (n - k) * 4 ^ n = geo (2 * (K * K)) n * 4 ^ n := by
        rw [e3, hp]; grind
      exact Rat.le_antisymm (Rat.le_of_mul_le_mul_right (this ▸ Rat.le_refl) (pow4_pos n))
        (Rat.le_of_mul_le_mul_right (this ▸ Rat.le_refl) (pow4_pos n))
    have := ih (by omega)
    rw [ratSum]
    push_cast
    grind

/-- What the Cauchy product leaves out vanishes. -/
private theorem rest_small (K : Rat) {δ : Rat} (hδ : 0 < δ) :
    ∃ N : Nat, ∀ n, N ≤ n → 2 * (n * geo (2 * (K * K)) n) ≤ δ := by
  obtain ⟨N, _, hN⟩ := ExpIndex.exists (4 * (K * K) / δ)
  refine ⟨N, fun n hN' => ?_⟩
  have e := geo_mul (2 * (K * K)) n
  have h4 : (n : Rat) * N ≤ 4 ^ n := by
    have h2 : n < 2 ^ n := Nat.lt_two_pow_self
    have : n * N ≤ 4 ^ n := by
      rw [show 4 = 2 * 2 from rfl, Nat.mul_pow]
      exact Nat.mul_le_mul (by omega) (by omega)
    have := Rat.natCast_le_natCast.mpr this
    push_cast at this
    exact this
  have hKδ : 4 * (K * K) ≤ N * δ := by
    have e : 4 * (K * K) / δ * δ = 4 * (K * K) := Rat.div_mul_cancel (by grind)
    have := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt hN) (Rat.le_of_lt hδ)
    grind
  refine Rat.le_of_mul_le_mul_right ?_ (pow4_pos n)
  have m1 := Rat.mul_le_mul_of_nonneg_left hKδ (show (0 : Rat) ≤ n from Rat.natCast_nonneg)
  have m2 := Rat.mul_le_mul_of_nonneg_right h4 (Rat.le_of_lt hδ)
  calc 2 * (n * geo (2 * (K * K)) n) * 4 ^ n
      = 2 * (n * (geo (2 * (K * K)) n * 4 ^ n)) := by simp only [Rat.mul_assoc]
    _ = n * (4 * (K * K)) := by
        rw [e]; generalize (n : Rat) = u; generalize K * K = v; clear e m1 m2; grind
    _ ≤ n * (N * δ) := m1
    _ = n * N * δ := (Rat.mul_assoc _ _ _).symm
    _ ≤ 4 ^ n * δ := m2
    _ = δ * 4 ^ n := Rat.mul_comm _ _

/-- **The addition formulas in the limit**: late enough partial sums meet them as closely as asked. -/
theorem trig_add (a b : Rat) {δ : Rat} (hδ : 0 < δ) : ∃ N, ∀ n, N ≤ n →
    (-δ ≤ cosSum a n * cosSum b n - sinSum a n * sinSum b n - cosSum (a + b) n ∧
      cosSum a n * cosSum b n - sinSum a n * sinSum b n - cosSum (a + b) n ≤ δ) ∧
    (-δ ≤ sinSum a n * cosSum b n + cosSum a n * sinSum b n - sinSum (a + b) n ∧
      sinSum a n * cosSum b n + cosSum a n * sinSum b n - sinSum (a + b) n ≤ δ) := by
  obtain ⟨A, hA, ha⟩ := trigTerm_bound a
  obtain ⟨B, hB, hb⟩ := trigTerm_bound b
  obtain ⟨N, hN⟩ := rest_small (A + B) hδ
  refine ⟨N, fun n hn => ?_⟩
  have small := hN (4 * n) (by omega)
  have hK : 0 ≤ A + B := by grind
  have wide {x : Rat} {C : Rat} (hC : C ≤ A + B) (h : -C ≤ x ∧ x ≤ C) : -(A + B) ≤ x ∧ x ≤ A + B := by
    constructor <;> grind
  have a1 := fun k => geo_of_mul (wide (by grind) (ha k).1)
  have a2 := fun k => geo_of_mul (wide (by grind) (ha k).2)
  have b1 := fun k => geo_of_mul (wide (by grind) (hb k).1)
  have b2 := fun k => geo_of_mul (wide (by grind) (hb k).2)
  have r1 := rest_bound hK a1 b1 (4 * n)
  have r2 := rest_bound hK a2 b2 (4 * n)
  have r3 := rest_bound hK a2 b1 (4 * n)
  have r4 := rest_bound hK a1 b2 (4 * n)
  have c1 : ratSum _ (4 * n) = _ := ratSum_congr fun k _ => (trigConv_eq a b k).1
  have c2 : ratSum _ (4 * n) = _ := ratSum_congr fun k _ => (trigConv_eq a b k).2
  rw [(sums_eq (a + b) n).1] at c1
  rw [ratSum_add, (sums_eq (a + b) n).2] at c2
  have sub (f g : Nat → Rat) (k : Nat) : ratSum (fun j => f j - g j) k = ratSum f k - ratSum g k := by
    have := ratSum_add (fun j => f j - g j) g k
    rw [ratSum_congr (g := f) fun j _ => by grind] at this
    grind
  rw [sub] at c1
  rw [(sums_eq a n).1, (sums_eq b n).1] at r1
  rw [(sums_eq a n).2, (sums_eq b n).2] at r2
  rw [(sums_eq a n).2, (sums_eq b n).1] at r3
  rw [(sums_eq a n).1, (sums_eq b n).2] at r4
  rw [← c1, ← c2]
  clear c1 c2 sub ha hb wide a1 a2 b1 b2 hN
  constructor <;> constructor <;> grind

/-- `sin` is odd and `cos` is even, for every partial sum. -/
theorem trig_neg (q : Rat) (n : Nat) : sinSum (-q) n = -sinSum q n ∧ cosSum (-q) n = cosSum q n := by
  have two (k : Nat) : expTerm (-q) (2 * k) = expTerm q (2 * k) ∧
      expTerm (-q) (2 * k + 1) = -expTerm q (2 * k + 1) := by
    induction k with
    | zero => constructor <;> simp only [expTerm, Rat.div_def] <;> grind
    | succ k ih =>
      have h : expTerm (-q) (2 * (k + 1)) = expTerm q (2 * (k + 1)) := by
        show expTerm (-q) (2 * k + 1) * -q / _ = expTerm q (2 * k + 1) * q / _
        rw [ih.2, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
      refine ⟨h, ?_⟩
      show expTerm (-q) (2 * (k + 1)) * -q / _ = -(expTerm q (2 * (k + 1)) * q / _)
      rw [h, Rat.div_def, Rat.div_def]
      grind
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have h0 := (two (2 * n)).1
    have h1 := (two (2 * n)).2
    have h2 := (two (2 * n + 1)).1
    have h3 := (two (2 * n + 1)).2
    rw [show 2 * (2 * n) = 4 * n by omega] at h0 h1
    rw [show 2 * (2 * n + 1) = 4 * n + 2 by omega] at h2 h3
    simp only [sinSum, cosSum, ih, h0, h1, h2, h3]
    constructor <;> grind

/-- The partial sums at zero have the exact values. -/
theorem trig_zero (n : Nat) : sinSum 0 n = 0 ∧ cosSum 0 (n + 1) = 1 := by
  have term : ∀ k, expTerm 0 (k + 1) = 0 := fun k => by simp [expTerm, Rat.div_def]
  induction n with
  | zero => exact ⟨rfl, by decide +kernel⟩
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · rw [sinSum, ih.1, term, term]; decide +kernel
    · rw [cosSum, ih.2, show 4 * (n + 1) = 4 * n + 3 + 1 from rfl, term, term]; decide +kernel

/-- **`sin² + cos² ≤ 1` in the limit**: late enough partial sums exceed it by as little as asked. -/
theorem trig_norm (q : Rat) {δ : Rat} (hδ : 0 < δ) : ∃ N, ∀ n, N ≤ n →
    sinSum q n * sinSum q n + cosSum q n * cosSum q n ≤ 1 + δ := by
  obtain ⟨N, h⟩ := trig_add q (-q) hδ
  refine ⟨N + 1, fun n hn => ?_⟩
  obtain ⟨⟨_, h⟩, _⟩ := h n (by omega)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [(trig_neg q _).1, (trig_neg q _).2, Rat.add_neg_cancel, show N + 1 + k = N + k + 1 by omega,
    (trig_zero _).2] at h
  rw [show N + 1 + k = N + k + 1 by omega]
  grind

/-! ## Every box has a point, and two boxes share one -/

/-- A segment takes every value between two of its values. -/
private theorem segment_value {A D y t u : Rat} (t0 : 0 ≤ t) (t1 : t ≤ 1) (u0 : 0 ≤ u) (u1 : u ≤ 1)
    (hy : A + t * D ≤ y ∧ y ≤ A + u * D ∨ A + u * D ≤ y ∧ y ≤ A + t * D) :
    ∃ v, 0 ≤ v ∧ v ≤ 1 ∧ A + v * D = y := by
  by_cases h : (u - t) * D = 0
  · exact ⟨t, t0, t1, by grind⟩
  have e : (y - (A + t * D)) / ((u - t) * D) * ((u - t) * D) = y - (A + t * D) := Rat.div_mul_cancel h
  generalize (y - (A + t * D)) / ((u - t) * D) = w at e
  obtain ⟨w0, w1⟩ : 0 ≤ w ∧ w ≤ 1 := by
    rcases hy with hy | hy
    · have hp : 0 < (u - t) * D := by grind
      exact ⟨Rat.le_of_mul_le_mul_right (by grind) hp, Rat.le_of_mul_le_mul_right (by grind) hp⟩
    · have hp : 0 < -((u - t) * D) := by grind
      exact ⟨Rat.le_of_mul_le_mul_right (by grind) hp, Rat.le_of_mul_le_mul_right (by grind) hp⟩
  have p1 := Rat.mul_nonneg w0 u0
  have p2 := Rat.mul_nonneg w0 (show 0 ≤ 1 - u by grind)
  have p3 := Rat.mul_nonneg (show 0 ≤ 1 - w by grind) t0
  have p4 := Rat.mul_nonneg (show 0 ≤ 1 - w by grind) (show 0 ≤ 1 - t by grind)
  exact ⟨t + w * (u - t), by grind, by grind, by grind⟩

/-- A segment that comes as close to `[-1, 1]` as asked meets it. -/
private theorem segment_meets {A D : Rat}
    (h : ∀ δ : Rat, 0 < δ → ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ -(1 + δ) ≤ A + t * D ∧ A + t * D ≤ 1 + δ) :
    ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ -1 ≤ A + t * D ∧ A + t * D ≤ 1 := by
  by_cases h1 : 1 < A ∧ 1 < A + D
  · exfalso
    obtain ⟨δ, hδ, h2, h3⟩ : ∃ δ : Rat, 0 < δ ∧ 1 + δ < A ∧ 1 + δ < A + D := by
      rcases Rat.le_total (a := A) (b := A + D) with h | h
      · exact ⟨(A - 1) / 2, by grind, by grind, by grind⟩
      · exact ⟨(A + D - 1) / 2, by grind, by grind, by grind⟩
    obtain ⟨t, t0, t1, _, ht⟩ := h δ hδ
    have m1 := Rat.mul_nonneg t0 (show 0 ≤ A + D - (1 + δ) by grind)
    have m2 := Rat.mul_nonneg (show 0 ≤ 1 - t by grind) (show 0 ≤ A - (1 + δ) by grind)
    have : A + t * D = 1 + δ := by grind
    rcases Rat.le_total (a := t) (b := 1 / 2) with h | h
    · have := Rat.mul_pos (show 0 < 1 - t by grind) (show 0 < A - (1 + δ) by grind)
      grind
    · have := Rat.mul_pos (show 0 < t by grind) (show 0 < A + D - (1 + δ) by grind)
      grind
  by_cases h2 : A < -1 ∧ A + D < -1
  · exfalso
    obtain ⟨δ, hδ, h2, h3⟩ : ∃ δ : Rat, 0 < δ ∧ A < -(1 + δ) ∧ A + D < -(1 + δ) := by
      rcases Rat.le_total (a := A) (b := A + D) with h | h
      · exact ⟨(-1 - (A + D)) / 2, by grind, by grind, by grind⟩
      · exact ⟨(-1 - A) / 2, by grind, by grind, by grind⟩
    obtain ⟨t, t0, t1, ht, _⟩ := h δ hδ
    rcases Rat.le_total (a := t) (b := 1 / 2) with h | h
    · have := Rat.mul_pos (show 0 < 1 - t by grind) (show 0 < -(1 + δ) - A by grind)
      have := Rat.mul_nonneg t0 (show 0 ≤ -(1 + δ) - (A + D) by grind)
      grind
    · have := Rat.mul_pos (show 0 < t by grind) (show 0 < -(1 + δ) - (A + D) by grind)
      have := Rat.mul_nonneg (show 0 ≤ 1 - t by grind) (show 0 ≤ -(1 + δ) - A by grind)
      grind
  by_cases h3 : -1 ≤ A ∧ A ≤ 1
  · exact ⟨0, by decide, by decide, by grind, by grind⟩
  by_cases h4 : -1 ≤ A + D ∧ A + D ≤ 1
  · exact ⟨1, by decide, by decide, by grind, by grind⟩
  obtain ⟨t, t0, t1, ht⟩ := segment_value (A := A) (D := D) (y := 1) (t := 0) (u := 1) (by decide)
    (by decide) (by decide) (by decide) (by grind)
  exact ⟨t, t0, t1, by grind, by grind⟩

/-- The two coordinates of a point near the unit disc are near `[-1, 1]`. -/
theorem trig_range {x y δ : Rat} (hδ : 0 < δ) (h : x * x + y * y ≤ 1 + δ) :
    (-(1 + δ) ≤ x ∧ x ≤ 1 + δ) ∧ -(1 + δ) ≤ y ∧ y ≤ 1 + δ := by
  have hx := Rat.mul_self_nonneg x
  have hy := Rat.mul_self_nonneg y
  have hlt : ∀ z : Rat, z * z ≤ 1 + δ → z ≤ 1 + δ := fun z hz => by
    apply Rat.not_lt.mp
    intro hlt
    have := Rat.mul_lt_mul_of_pos_right (show 1 < z by grind) (show 0 < z by grind)
    grind
  have := hlt (-x) (by grind)
  have := hlt (-y) (by grind)
  exact ⟨⟨by grind, hlt x (by grind)⟩, by grind, hlt y (by grind)⟩

/-- A box at an index has a point. -/
theorem TrigBox.exists {q : Rat} {m : Nat} (h : TrigIndex q m) : ∃ s c, TrigBox q m s c := by
  obtain ⟨t, t0, t1, ht⟩ := segment_meets (A := sinSum q m) (D := expTerm q (4 * m + 1)) fun δ hδ => by
    obtain ⟨N, hN⟩ := trig_norm q hδ
    have hn := hN (m + N) (by omega)
    obtain ⟨t, t0, t1, ht⟩ := (nested h (Nat.le_add_right m N) 0 (by decide) (by decide)).1
    exact ⟨t, t0, t1, by rw [← ht]; have := (trig_range hδ hn).1; grind⟩
  obtain ⟨u, u0, u1, hu⟩ := segment_meets (A := cosSum q m) (D := expTerm q (4 * m)) fun δ hδ => by
    obtain ⟨N, hN⟩ := trig_norm q hδ
    have hn := hN (m + N) (by omega)
    obtain ⟨t, t0, t1, ht⟩ := (nested h (Nat.le_add_right m N) 0 (by decide) (by decide)).2
    exact ⟨t, t0, t1, by rw [← ht]; have := (trig_range hδ hn).2; grind⟩
  exact ⟨_, _, ⟨t, t0, t1, rfl⟩, ⟨u, u0, u1, rfl⟩, ht, hu⟩

/-- A later box lies in an earlier one. -/
theorem TrigBox.mono {q s c : Rat} {m n : Nat} (hm : TrigIndex q m) (hmn : m ≤ n)
    (h : TrigBox q n s c) : TrigBox q m s c := by
  obtain ⟨⟨t, t0, t1, rfl⟩, ⟨u, u0, u1, rfl⟩, hs, hc⟩ := h
  exact ⟨(nested hm hmn t t0 t1).1, (nested hm hmn u u0 u1).2, hs, hc⟩

/-- A segment that meets `[-1, 1]` and has a point within `δ` of it has one in `[-1, 1]` within `δ` of
that point. -/
private theorem segment_clamp {A D δ t u : Rat} (t0 : 0 ≤ t) (t1 : t ≤ 1) (u0 : 0 ≤ u) (u1 : u ≤ 1)
    (ht : -(1 + δ) ≤ A + t * D ∧ A + t * D ≤ 1 + δ) (hu : -1 ≤ A + u * D ∧ A + u * D ≤ 1)
    (hδ : 0 < δ) : ∃ v, 0 ≤ v ∧ v ≤ 1 ∧ (-1 ≤ A + v * D ∧ A + v * D ≤ 1) ∧
      -δ ≤ A + v * D - (A + t * D) ∧ A + v * D - (A + t * D) ≤ δ := by
  by_cases h : -1 ≤ A + t * D ∧ A + t * D ≤ 1
  · exact ⟨t, t0, t1, h, by grind, by grind⟩
  by_cases h1 : 1 < A + t * D
  · obtain ⟨v, v0, v1, hv⟩ := segment_value (A := A) (D := D) (y := 1) t0 t1 u0 u1 (by grind)
    exact ⟨v, v0, v1, by grind, by grind, by grind⟩
  · obtain ⟨v, v0, v1, hv⟩ := segment_value (A := A) (D := D) (y := -1) t0 t1 u0 u1 (by grind)
    exact ⟨v, v0, v1, by grind, by grind, by grind⟩

/-- **A certified property holds in the limit**: late enough partial sums are as close as asked to a pair
with the property. -/
theorem TrigCert.near {q : Rat} {P : Rat → Rat → Prop} (h : TrigCert q P) {δ : Rat} (hδ : 0 < δ) :
    ∃ N, ∀ n, N ≤ n → ∃ s c, P s c ∧ (-δ ≤ s - sinSum q n ∧ s - sinSum q n ≤ δ) ∧
      (-δ ≤ c - cosSum q n ∧ c - cosSum q n ≤ δ) := by
  obtain ⟨m, hm, hP⟩ := h
  obtain ⟨N, hN⟩ := trig_norm q hδ
  refine ⟨m + N, fun n hn => ?_⟩
  obtain ⟨rs, rc⟩ := trig_range hδ (hN n (by omega))
  obtain ⟨⟨t, t0, t1, ht⟩, ⟨u, u0, u1, hu⟩⟩ := nested hm (show m ≤ n by omega) 0 (by decide) (by decide)
  rw [Rat.zero_mul, Rat.add_zero] at ht hu
  obtain ⟨_, _, ⟨t', t0', t1', rfl⟩, ⟨u', u0', u1', rfl⟩, hs, hc⟩ := TrigBox.exists hm
  obtain ⟨v, v0, v1, hv, hv'⟩ := segment_clamp t0 t1 t0' t1' (ht ▸ rs) hs hδ
  obtain ⟨w, w0, w1, hw, hw'⟩ := segment_clamp u0 u1 u0' u1' (hu ▸ rc) hc hδ
  exact ⟨_, _, hP _ _ ⟨⟨v, v0, v1, rfl⟩, ⟨w, w0, w1, rfl⟩, hv, hw⟩, by rw [ht]; exact hv', by rw [hu]; exact hw'⟩

/-- Two certificates at one operand hold together, in the later box. -/
theorem TrigCert.and {q : Rat} {P Q : Rat → Rat → Prop} (hP : TrigCert q P) (hQ : TrigCert q Q) :
    TrigCert q fun s c => P s c ∧ Q s c := by
  obtain ⟨m, hm, hP⟩ := hP
  obtain ⟨n, hn, hQ⟩ := hQ
  exact ⟨Nat.max m n, hm.mono (Nat.le_max_left m n), fun s c h =>
    ⟨hP s c (h.mono hm (Nat.le_max_left m n)), hQ s c (h.mono hn (Nat.le_max_right m n))⟩⟩

/-- **Two certificates at one operand share a point**, so they cannot contradict each other. -/
theorem TrigCert.common {q : Rat} {P Q : Rat → Rat → Prop} (hP : TrigCert q P) (hQ : TrigCert q Q) :
    ∃ s c, P s c ∧ Q s c := by
  obtain ⟨m, hm, h⟩ := hP.and hQ
  obtain ⟨s, c, hb⟩ := TrigBox.exists hm
  exact ⟨s, c, h s c hb⟩

theorem SinGe.consistent {q a b : Rat} (ha : SinGe q a) (hb : SinLe q b) : a ≤ b := by
  obtain ⟨s, c, h1, h2⟩ := TrigCert.common ha hb
  exact Rat.le_trans h1 h2

theorem CosGe.consistent {q a b : Rat} (ha : CosGe q a) (hb : CosLe q b) : a ≤ b := by
  obtain ⟨s, c, h1, h2⟩ := TrigCert.common ha hb
  exact Rat.le_trans h1 h2

theorem TanGe.consistent {q a b : Rat} (ha : TanGe q a) (hb : TanLe q b) : a ≤ b := by
  obtain ⟨s, c, h1, h2⟩ := TrigCert.common ha hb
  rcases h1 with ⟨h, h1⟩ | ⟨h, h1⟩ <;> rcases h2 with ⟨h', h2⟩ | ⟨h', h2⟩
  · exact Rat.le_of_mul_le_mul_right (Rat.le_trans h1 h2) h
  · grind
  · grind
  · exact Rat.le_of_mul_le_mul_right (c := -c) (by grind) (by grind)

/-! ## Certificates for a client -/

theorem TrigCert.imp {q : Rat} {P Q : Rat → Rat → Prop} (h : TrigCert q P)
    (hPQ : ∀ s c, P s c → Q s c) : TrigCert q Q :=
  let ⟨m, hm, hP⟩ := h
  ⟨m, hm, fun s c hb => hPQ s c (hP s c hb)⟩

/-- **A cosine that is certified not to be zero keeps a sign `σ` and a distance `μ` from zero.** -/
theorem TrigCert.cos_ne {q : Rat} (h : TrigCert q fun _ c => c ≠ 0) :
    ∃ σ μ : Rat, (σ = 1 ∨ σ = -1) ∧ 0 < μ ∧ TrigCert q fun _ c => μ ≤ σ * c := by
  obtain ⟨m, hm, h⟩ := h
  obtain ⟨s, _, hs, ⟨u, u0, u1, rfl⟩, hsr, hcr⟩ := TrigBox.exists hm
  -- the box takes no value `y = 0`, so its end nearest to zero has the sign of its point `u`
  have ne {v : Rat} (v0 : 0 ≤ v) (v1 : v ≤ 1) (h0 : cosSum q m + v * expTerm q (4 * m) = 0) : False :=
    h s _ ⟨hs, ⟨v, v0, v1, rfl⟩, hsr, by rw [h0]; decide⟩ h0
  generalize hC : cosSum q m = C at *
  generalize hE : expTerm q (4 * m) = E at *
  obtain ⟨σ, hσ, hu⟩ : ∃ σ : Rat, (σ = 1 ∨ σ = -1) ∧ 0 < σ * (C + u * E) := by
    rcases Rat.le_total (a := 0) (b := C + u * E) with h | h
    · exact ⟨1, .inl rfl, by have := ne u0 u1; grind⟩
    · exact ⟨-1, .inr rfl, by have := ne u0 u1; grind⟩
  obtain ⟨w, w0, w1, hw⟩ : ∃ w : Rat, 0 ≤ w ∧ w ≤ 1 ∧ ∀ v, 0 ≤ v → v ≤ 1 → σ * (C + w * E) ≤ σ * (C + v * E) := by
    rcases Rat.le_total (a := 0) (b := σ * E) with h | h
    · exact ⟨0, by decide, by decide, fun v v0 _ => by have := Rat.mul_nonneg v0 h; grind⟩
    · exact ⟨1, by decide, by decide, fun v _ v1 => by
        have := Rat.mul_nonneg (show 0 ≤ 1 - v by grind) (show 0 ≤ -(σ * E) by grind); grind⟩
  have hpos : 0 < σ * (C + w * E) := by
    refine Rat.not_le.mp fun hle => ?_
    obtain ⟨v, v0, v1, hv⟩ := segment_value (A := C) (D := E) (y := 0) w0 w1 u0 u1
      (by rcases hσ with rfl | rfl <;> grind)
    exact ne v0 v1 hv
  refine ⟨σ, σ * (C + w * E), hσ, hpos, m, hm, fun _ _ hb => ?_⟩
  obtain ⟨v, v0, v1, rfl⟩ := hb.cos
  rw [hC, hE]
  exact hw v v0 v1

/-- What holds for every pair in `[-1, 1]²` holds for `(sin q, cos q)`. -/
theorem TrigCert.of_range {q : Rat} {P : Rat → Rat → Prop}
    (h : ∀ s c : Rat, -1 ≤ s ∧ s ≤ 1 → -1 ≤ c ∧ c ≤ 1 → P s c) : TrigCert q P :=
  let ⟨m, hm⟩ := TrigIndex.exists q
  ⟨m, hm, fun s c hb => h s c hb.sin_range hb.cos_range⟩

theorem SinLe.one (q : Rat) : SinLe q 1 := .of_range fun _ _ hs _ => hs.2
theorem SinGe.neg_one (q : Rat) : SinGe q (-1) := .of_range fun _ _ hs _ => hs.1
theorem CosLe.one (q : Rat) : CosLe q 1 := .of_range fun _ _ _ hc => hc.2
theorem CosGe.neg_one (q : Rat) : CosGe q (-1) := .of_range fun _ _ _ hc => hc.1

/-- The cosine is at least `1/2` on `[-1, 1]`. -/
private theorem cos_ge_half {q : Rat} (h1 : -1 ≤ q) (h2 : q ≤ 1) :
    ∃ m, TrigIndex q m ∧ ∀ s c, TrigBox q m s c → 1 / 2 ≤ c := by
  have hq := (mul_abs_le (A := 1) (B := 1) ⟨h1, h2⟩ ⟨h1, h2⟩).2
  refine ⟨1, Rat.le_trans hq (by decide +kernel), fun s c hb => ?_⟩
  obtain ⟨t, t0, _, rfl⟩ := hb.cos
  have e : expTerm q (4 * 1) * 24 = q * q * (q * q) := by
    simp only [expTerm, Rat.div_def]; grind
  have hs : cosSum q 1 * 2 = 2 - q * q := by
    simp only [cosSum, expTerm, Rat.div_def]; grind
  have := Rat.mul_nonneg t0 (show 0 ≤ expTerm q (4 * 1) by
    have := Rat.mul_self_nonneg (q * q); grind)
  grind

/-- `tan q ≤ 2` on `[-1, 1]`. -/
theorem TanLe.two {q : Rat} (h1 : -1 ≤ q) (h2 : q ≤ 1) : TanLe q 2 :=
  let ⟨m, hm, h⟩ := cos_ge_half h1 h2
  ⟨m, hm, fun s c hb => by have := h s c hb; have := hb.sin_range; exact .inl ⟨by grind, by grind⟩⟩

/-- `-2 ≤ tan q` on `[-1, 1]`. -/
theorem TanGe.neg_two {q : Rat} (h1 : -1 ≤ q) (h2 : q ≤ 1) : TanGe q (-2) :=
  let ⟨m, hm, h⟩ := cos_ge_half h1 h2
  ⟨m, hm, fun s c hb => by have := h s c hb; have := hb.sin_range; exact .inl ⟨by grind, by grind⟩⟩

instance (q : Rat) (m : Nat) : Decidable (TrigIndex q m) := inferInstanceAs (Decidable (_ ≤ _))

/-- A property of the ends of a box holds in the box, if it is linear in `s` and in `c`:
`α s + β c ≤ γ`. -/
private theorem TrigBox.linear {q s c α β γ : Rat} {m : Nat} (h : TrigBox q m s c)
    (hc : ∀ s' ∈ [sinSum q m, sinSum q m + expTerm q (4 * m + 1)],
      ∀ c' ∈ [cosSum q m, cosSum q m + expTerm q (4 * m)], α * s' + β * c' ≤ γ) :
    α * s + β * c ≤ γ := by
  obtain ⟨⟨t, t0, t1, rfl⟩, ⟨u, u0, u1, rfl⟩, _, _⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hc
  generalize sinSum q m = S at *
  generalize cosSum q m = C at *
  generalize expTerm q (4 * m + 1) = D at *
  generalize expTerm q (4 * m) = E at *
  -- first along `c`, then along `s`
  have along {x y w : Rat} (w0 : 0 ≤ w) (w1 : w ≤ 1) (hx : x ≤ γ) (hy : y ≤ γ) :
      (1 - w) * x + w * y ≤ γ := by
    have := Rat.mul_nonneg w0 (show 0 ≤ γ - y by grind)
    have := Rat.mul_nonneg (show 0 ≤ 1 - w by grind) (show 0 ≤ γ - x by grind)
    grind
  have := along t0 t1 (along u0 u1 h1 h2) (along u0 u1 h3 h4)
  grind

/-- The ends of the box `m` certify a bound; `decide +kernel` evaluates `h` at a concrete operand. -/
theorem SinGe.of_corners {q b : Rat} (m : Nat) (h : TrigIndex q m ∧
    b ≤ sinSum q m ∧ b ≤ sinSum q m + expTerm q (4 * m + 1)) : SinGe q b :=
  ⟨m, h.1, fun s c hb => by
    have := hb.linear (α := -1) (β := 0) (γ := -b) (by simp; grind)
    grind⟩

theorem SinLe.of_corners {q b : Rat} (m : Nat) (h : TrigIndex q m ∧
    sinSum q m ≤ b ∧ sinSum q m + expTerm q (4 * m + 1) ≤ b) : SinLe q b :=
  ⟨m, h.1, fun s c hb => by
    have := hb.linear (α := 1) (β := 0) (γ := b) (by simp; grind)
    grind⟩

theorem CosGe.of_corners {q b : Rat} (m : Nat) (h : TrigIndex q m ∧
    b ≤ cosSum q m ∧ b ≤ cosSum q m + expTerm q (4 * m)) : CosGe q b :=
  ⟨m, h.1, fun s c hb => by
    have := hb.linear (α := 0) (β := -1) (γ := -b) (by simp; grind)
    grind⟩

theorem CosLe.of_corners {q b : Rat} (m : Nat) (h : TrigIndex q m ∧
    cosSum q m ≤ b ∧ cosSum q m + expTerm q (4 * m) ≤ b) : CosLe q b :=
  ⟨m, h.1, fun s c hb => by
    have := hb.linear (α := 0) (β := 1) (γ := b) (by simp; grind)
    grind⟩

/-- The cosine has the sign `σ` in a box whose ends have it. -/
private theorem TrigBox.sign {q σ s c : Rat} {m : Nat} (hb : TrigBox q m s c)
    (h : 0 < σ * cosSum q m ∧ 0 < σ * (cosSum q m + expTerm q (4 * m))) : 0 < σ * c := by
  obtain ⟨_, ⟨u, u0, u1, rfl⟩, _, _⟩ := hb
  obtain ⟨h1, h2⟩ := h
  rcases Rat.le_total (a := u) (b := 1 / 2) with h | h
  · have := Rat.mul_pos (show 0 < 1 - u by grind) h1
    have := Rat.mul_nonneg u0 (Rat.le_of_lt h2)
    grind
  · have := Rat.mul_pos (show 0 < u by grind) h2
    have := Rat.mul_nonneg (show 0 ≤ 1 - u by grind) (Rat.le_of_lt h1)
    grind

/-- `σ` is the sign of the cosine, `1` or `-1`. -/
theorem TanGe.of_corners {q b : Rat} (m : Nat) (σ : Rat) (h : TrigIndex q m ∧ (σ = 1 ∨ σ = -1) ∧
    (0 < σ * cosSum q m ∧ 0 < σ * (cosSum q m + expTerm q (4 * m))) ∧
    ∀ s ∈ [sinSum q m, sinSum q m + expTerm q (4 * m + 1)],
      ∀ c ∈ [cosSum q m, cosSum q m + expTerm q (4 * m)], σ * (b * c) ≤ σ * s) : TanGe q b :=
  ⟨m, h.1, fun s c hb => by
    have h1 := hb.sign h.2.2.1
    have h2 := hb.linear (α := -σ) (β := σ * b) (γ := 0) fun s' hs c' hc => by
      have := h.2.2.2 s' hs c' hc
      grind
    rcases h.2.1 with rfl | rfl <;> grind⟩

theorem TanLe.of_corners {q b : Rat} (m : Nat) (σ : Rat) (h : TrigIndex q m ∧ (σ = 1 ∨ σ = -1) ∧
    (0 < σ * cosSum q m ∧ 0 < σ * (cosSum q m + expTerm q (4 * m))) ∧
    ∀ s ∈ [sinSum q m, sinSum q m + expTerm q (4 * m + 1)],
      ∀ c ∈ [cosSum q m, cosSum q m + expTerm q (4 * m)], σ * s ≤ σ * (b * c)) : TanLe q b :=
  ⟨m, h.1, fun s c hb => by
    have h1 := hb.sign h.2.2.1
    have h2 := hb.linear (α := σ) (β := -(σ * b)) (γ := 0) fun s' hs c' hc => by
      have := h.2.2.2 s' hs c' hc
      grind
    rcases h.2.1 with rfl | rfl <;> grind⟩

end Zig
