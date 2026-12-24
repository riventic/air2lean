/-!
# Rational enclosures of `exp`, `log` and their base-2 and base-10 forms

The transcendental contract (`ZigLean/Float/LibmContract.lean`) compares a float result with the
exact value of a real function. Real numbers are not needed for that: a rational `b` is related
to the exact value `f q` by a finite rational certificate.

* `ExpGe q b` (`b ≤ e^q`) and `ExpLe q b` (`e^q ≤ b`): from `(1 + q/n)^n ≤ e^q ≤ (1 - q/n)^(-n)`,
  which holds for every `n > |q|`; both sides converge to `e^q`, so every rational other than the
  value itself is on one certified side.
* `PowGe β q b` and `PowLe β q b`: `β^(a/d) ≤ b` exactly when `β^a ≤ b^d`.
* A logarithm's certificate is the exponential's with the arguments exchanged: `b ≤ log q` exactly
  when `e^b ≤ q`.

The `…_consistent` theorems prove that no two certificates contradict each other
(`b ≤ f q ≤ c` gives `b ≤ c`), so a function between all certified bounds exists. The `….mono` theorems
weaken a certified bound and `….mono_left` move the operand: `e^q` and `β^q` are increasing.
-/

namespace Zig

/-! ## Powers of rationals -/

theorem Rat.mul_self_nonneg (t : Rat) : 0 ≤ t * t := by
  rcases Rat.le_total (a := 0) (b := t) with h | h
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg (show 0 ≤ -t by grind) (show 0 ≤ -t by grind)
    grind

/-- Bernoulli's inequality. -/
theorem Rat.one_add_mul_le_pow {t : Rat} (ht : -1 ≤ t) (n : Nat) : 1 + n * t ≤ (1 + t) ^ n := by
  induction n with
  | zero => simp; grind
  | succ k ih =>
    rw [Rat.pow_succ]
    push_cast
    have h1 := Rat.mul_le_mul_of_nonneg_right ih (show 0 ≤ 1 + t by grind)
    have h2 : 0 ≤ (k : Rat) * (t * t) := Rat.mul_nonneg Rat.natCast_nonneg (Rat.mul_self_nonneg t)
    grind

theorem Rat.pow_le_pow_left {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) (n : Nat) : a ^ n ≤ b ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Rat.pow_succ, Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih ha)
      (Rat.mul_le_mul_of_nonneg_left hab (Rat.pow_nonneg (Rat.le_trans ha hab)))

theorem Rat.pow_lt_pow_left {a b : Rat} (ha : 0 ≤ a) (hab : a < b) {n : Nat} (hn : n ≠ 0) :
    a ^ n < b ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hb : 0 < b := by grind
  rw [Nat.succ_eq_add_one, Rat.pow_succ, Rat.pow_succ]
  have h1 := Rat.mul_le_mul_of_nonneg_right (Rat.pow_le_pow_left ha (Rat.le_of_lt hab) k) ha
  have h2 := Rat.mul_lt_mul_of_pos_left hab (Rat.pow_pos (n := k) hb)
  grind

theorem Rat.one_pow' (n : Nat) : (1 : Rat) ^ n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [Rat.pow_succ, ih, Rat.mul_one]

theorem Rat.mul_pow' (a b : Rat) (n : Nat) : (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, ih]; grind

theorem Rat.pow_mul' (a : Rat) (m n : Nat) : a ^ (m * n) = (a ^ m) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Rat.pow_succ, ← ih, ← Rat.zpow_natCast, ← Rat.zpow_natCast,
      ← Rat.zpow_natCast]
    by_cases ha : a = 0
    · subst ha
      cases m with
      | zero => simp
      | succ m =>
        simp only [Rat.zpow_natCast]
        rw [show (m + 1) * k + (m + 1) = ((m + 1) * k + m) + 1 by omega, Rat.pow_succ,
          Rat.pow_succ]
        grind
    · rw [← Rat.zpow_add ha]
      push_cast
      rfl

/-- `β^x < β^y` for `β > 1` and `x < y`. -/
theorem Rat.zpow_lt_zpow {β : Rat} (hβ : 1 < β) {x y : Int} (h : x < y) : β ^ x < β ^ y := by
  have h0 : 0 < β := by grind
  have hy : y = x + ((y - x).toNat : Nat) := by omega
  have h1 : (1 : Rat) < β ^ (y - x).toNat := by
    have := Rat.pow_lt_pow_left (show (0 : Rat) ≤ 1 by decide) hβ (n := (y - x).toNat) (by omega)
    rwa [Rat.one_pow'] at this
  rw [hy, Rat.zpow_add (by grind), Rat.zpow_natCast]
  have := Rat.mul_lt_mul_of_pos_left h1 (Rat.zpow_pos (n := x) h0)
  grind

theorem Rat.zpow_le_zpow_iff {β : Rat} (hβ : 1 < β) {x y : Int} : β ^ x ≤ β ^ y ↔ x ≤ y := by
  constructor
  · intro h
    rcases Int.lt_or_le y x with hlt | hle
    · exact absurd (Rat.zpow_lt_zpow hβ hlt) (Rat.not_lt.mpr h)
    · exact hle
  · intro h
    rcases Int.lt_or_eq_of_le h with hlt | rfl
    · exact Rat.le_of_lt (Rat.zpow_lt_zpow hβ hlt)
    · exact Rat.le_refl

theorem Rat.zpow_mul_natCast {β : Rat} (hβ : β ≠ 0) (x : Int) (n : Nat) :
    β ^ (x * (n : Int)) = (β ^ x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Rat.pow_succ, ← ih, ← Rat.zpow_add hβ]
    congr 1
    push_cast
    rw [Int.mul_add, Int.mul_one]

/-! ## `e^q` -/

/-- `n` is large enough for the bounds of `e^q`: `|q| < n`. -/
def ExpIndex (q : Rat) (n : Nat) : Prop := -(n : Rat) < q ∧ q < n

/-- Every rational has an index. -/
theorem ExpIndex.exists (q : Rat) : ∃ n, ExpIndex q n := by
  refine ⟨q.num.natAbs + 1, ?_, ?_⟩
  all_goals
    have hd : (1 : Int) ≤ q.den := by exact_mod_cast q.den_pos
    have hn : (q.num.natAbs + 1 : Int) ≤ (q.num.natAbs + 1) * q.den := by
      have := Int.mul_le_mul_of_nonneg_left hd (show (0 : Int) ≤ q.num.natAbs + 1 by omega)
      omega
  · rw [show -((q.num.natAbs + 1 : Nat) : Rat) = ((-(q.num.natAbs + 1 : Nat) : Int) : Rat) by
      push_cast; rfl, Rat.lt_iff]
    simp only [Rat.num_intCast, Rat.den_intCast]
    push_cast
    rw [Int.neg_mul]
    omega
  · rw [show ((q.num.natAbs + 1 : Nat) : Rat) = (((q.num.natAbs + 1 : Nat) : Int) : Rat) by
      push_cast; rfl, Rat.lt_iff]
    simp only [Rat.num_intCast, Rat.den_intCast]
    push_cast
    omega

theorem ExpIndex.pos {q : Rat} {n : Nat} (h : ExpIndex q n) : (0 : Rat) < n := by
  obtain ⟨h1, h2⟩ := h
  grind

/-- `b ≤ e^q`, certified by one lower estimate. -/
def ExpGe (q b : Rat) : Prop := ∃ n, ExpIndex q n ∧ b ≤ (1 + q / n) ^ n

/-- `e^q ≤ b`, certified by one upper estimate `(1 - q/n)^(-n) ≤ b`. -/
def ExpLe (q b : Rat) : Prop := ∃ n, ExpIndex q n ∧ 1 ≤ b * (1 - q / n) ^ n

/-- `-1 < q/n < 1` at an index. -/
private theorem ExpIndex.div {q : Rat} {n : Nat} (h : ExpIndex q n) :
    -1 < q / n ∧ q / n < 1 := by
  have hn := h.pos
  have he : q / n * n = q := Rat.div_mul_cancel (by grind)
  obtain ⟨h1, h2⟩ := h
  constructor
  · apply Rat.lt_of_mul_lt_mul_right (c := (n : Rat)) _ (Rat.le_of_lt hn)
    grind
  · apply Rat.lt_of_mul_lt_mul_right (c := (n : Rat)) _ (Rat.le_of_lt hn)
    grind

/-- The lower estimate at `c` times the inverse of the upper estimate at `b` is a power of
`(1 + c/N)(1 - b/N)`, up to Bernoulli's inequality. -/
private theorem exp_estimates {b c : Rat} {n m : Nat} (hb : ExpIndex b n) (hc : ExpIndex c m) :
    ∃ t s : Rat, ∃ N : Nat, N ≠ 0 ∧ (-1 < t ∧ t < 1) ∧ (-1 < s ∧ s < 1) ∧
      t * N = c ∧ s * N = b ∧ (1 + c / m) ^ m * (1 - b / n) ^ n ≤ ((1 + t) * (1 - s)) ^ N := by
  have hn := hb.pos
  have hm := hc.pos
  have hn1 : (1 : Rat) ≤ n := by
    have : 0 < n := Rat.natCast_pos.mp hn
    exact_mod_cast (Rat.natCast_le_natCast.mpr this : ((1 : Nat) : Rat) ≤ n)
  have hm1 : (1 : Rat) ≤ m := by
    have : 0 < m := Rat.natCast_pos.mp hm
    exact_mod_cast (Rat.natCast_le_natCast.mpr this : ((1 : Nat) : Rat) ≤ m)
  obtain ⟨u1, u2⟩ := hc.div
  obtain ⟨v1, v2⟩ := hb.div
  have hcm : c / m * m = c := Rat.div_mul_cancel (by grind)
  have hbn : b / n * n = b := Rat.div_mul_cancel (by grind)
  -- the shared refinement
  have ht : c / m / n * n = c / m := Rat.div_mul_cancel (by grind)
  have hs : b / n / m * m = b / n := Rat.div_mul_cancel (by grind)
  generalize c / m = u at *
  generalize b / n = v at *
  generalize u / n = t at *
  generalize v / m = s at *
  have key : ∀ {w z k : Rat}, 1 ≤ k → w * k = z → -1 < z → z < 1 → -1 < w ∧ w < 1 := by
    intro w z k hk hw h1 h2
    constructor
    · apply Rat.lt_of_mul_lt_mul_right (c := k) _ (by grind)
      grind
    · apply Rat.lt_of_mul_lt_mul_right (c := k) _ (by grind)
      grind
  have htb := key hn1 ht u1 u2
  have hsb := key hm1 hs v1 v2
  refine ⟨t, s, n * m, ?_, htb, hsb, ?_, ?_, ?_⟩
  · have := Rat.natCast_pos.mp hn
    have := Rat.natCast_pos.mp hm
    exact Nat.mul_ne_zero (by omega) (by omega)
  · push_cast; grind
  · push_cast; grind
  · have h1 : (1 + u) ^ m ≤ (1 + t) ^ (n * m) := by
      rw [Rat.pow_mul']
      apply Rat.pow_le_pow_left (by grind)
      have := Rat.one_add_mul_le_pow (t := t) (by grind) n
      grind
    have h2 : (1 - v) ^ n ≤ (1 - s) ^ (n * m) := by
      rw [Nat.mul_comm, Rat.pow_mul']
      apply Rat.pow_le_pow_left (by grind)
      have := Rat.one_add_mul_le_pow (t := -s) (by grind) m
      grind
    rw [Rat.mul_pow']
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h1 (Rat.pow_nonneg (by grind)))
      (Rat.mul_le_mul_of_nonneg_left h2 (Rat.pow_nonneg (by grind)))

/-- Two certificates of `e^q` agree. -/
theorem ExpGe.consistent {q a b : Rat} (ha : ExpGe q a) (hb : ExpLe q b) : a ≤ b := by
  obtain ⟨m, hm, ha⟩ := ha
  obtain ⟨n, hn, hb⟩ := hb
  obtain ⟨t, s, N, hN, ⟨t1, t2⟩, ⟨s1, s2⟩, htN, hsN, hle⟩ := exp_estimates hn hm
  have hN0 : (0 : Rat) < N := Rat.natCast_pos.mpr (by omega)
  have hts : t = s := by
    have h : t * N = s * N := by rw [htN, hsN]
    exact Rat.le_antisymm (Rat.le_of_mul_le_mul_right (h ▸ Rat.le_refl) hN0)
      (Rat.le_of_mul_le_mul_right (h ▸ Rat.le_refl) hN0)
  subst hts
  have hsq := Rat.mul_self_nonneg t
  have hbase : 0 ≤ (1 + t) * (1 - t) := Rat.mul_nonneg (by grind) (by grind)
  have hone : ((1 + t) * (1 - t)) ^ N ≤ 1 := by
    have := Rat.pow_le_pow_left hbase (show (1 + t) * (1 - t) ≤ 1 by grind) N
    rwa [Rat.one_pow'] at this
  have hH : 0 < (1 - q / n) ^ n := Rat.pow_pos (by have := hn.div; grind)
  apply Rat.le_of_mul_le_mul_right _ hH
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ha (Rat.le_of_lt hH))
    (Rat.le_trans hle (Rat.le_trans hone hb))

/-- `e^a ≤ q ≤ e^b` gives `a ≤ b`: two certificates of `log q` agree. -/
theorem ExpLe.consistent_log {q a b : Rat} (ha : ExpLe a q) (hb : ExpGe b q) : a ≤ b := by
  apply Rat.not_lt.mp
  intro hlt
  obtain ⟨n, hn, ha⟩ := ha
  obtain ⟨m, hm, hb⟩ := hb
  obtain ⟨t, s, N, hN, ⟨t1, t2⟩, ⟨s1, s2⟩, htN, hsN, hle⟩ := exp_estimates hn hm
  have hN0 : (0 : Rat) < N := Rat.natCast_pos.mpr (by omega)
  have hts : t < s := by
    apply Rat.lt_of_mul_lt_mul_right (c := (N : Rat)) _ (Rat.le_of_lt hN0)
    rw [htN, hsN]; exact hlt
  have hsq := Rat.mul_self_nonneg s
  have hbase : 0 ≤ (1 + t) * (1 - s) := Rat.mul_nonneg (by grind) (by grind)
  have hb1 : (1 + t) * (1 - s) < 1 := by
    have := Rat.mul_lt_mul_of_pos_right (show 1 + t < 1 + s by grind) (show 0 < 1 - s by grind)
    grind
  have hone : ((1 + t) * (1 - s)) ^ N < 1 := by
    have := Rat.pow_lt_pow_left hbase hb1 hN
    rwa [Rat.one_pow'] at this
  have hH : 0 < (1 - a / n) ^ n := Rat.pow_pos (by have := hn.div; grind)
  have := Rat.mul_le_mul_of_nonneg_right hb (Rat.le_of_lt hH)
  grind

/-- `0 ≤ e^q`. -/
theorem ExpGe.zero (q : Rat) : ExpGe q 0 := by
  obtain ⟨n, hn⟩ := ExpIndex.exists q
  exact ⟨n, hn, Rat.pow_nonneg (by have := hn.div; grind)⟩

/-- `e^q ≤ 1` for `q ≤ 0`. -/
theorem ExpLe.one {q : Rat} (hq : q ≤ 0) : ExpLe q 1 := by
  obtain ⟨n, hn⟩ := ExpIndex.exists q
  refine ⟨n, hn, ?_⟩
  have he : q / n * n = q := Rat.div_mul_cancel (by have := hn.pos; grind)
  have h0 : q / n ≤ 0 := by
    apply Rat.le_of_mul_le_mul_right _ hn.pos
    grind
  have := Rat.pow_le_pow_left (show (0 : Rat) ≤ 1 by decide) (show 1 ≤ 1 - q / n by grind) n
  rw [Rat.one_pow'] at this
  grind

/-- A finer index gives the better estimate. -/
private theorem exp_refine {q : Rat} {n k : Nat} (h : ExpIndex q n) (hk : 0 < k) :
    (1 + q / n) ^ n ≤ (1 + q / (n * k : Nat)) ^ (n * k) := by
  have hn := h.pos
  have hk0 : (0 : Rat) < k := Rat.natCast_pos.mpr hk
  have hk1 : (1 : Rat) ≤ k := by exact_mod_cast (Rat.natCast_le_natCast.mpr hk : ((1 : Nat) : Rat) ≤ k)
  obtain ⟨h1, h2⟩ := h.div
  have e1 : q / n * n = q := Rat.div_mul_cancel (by grind)
  have hnk : (0 : Rat) < (n * k : Nat) := by push_cast; exact Rat.mul_pos hn hk0
  have e2 : q / (n * k : Nat) * (n * k : Nat) = q := Rat.div_mul_cancel (by grind)
  have e3 : q / (n * k : Nat) * k = q / n := by
    have : q / (n * k : Nat) * k * n = q / n * n := by push_cast at *; grind
    exact Rat.le_antisymm (Rat.le_of_mul_le_mul_right (this ▸ Rat.le_refl) hn)
      (Rat.le_of_mul_le_mul_right (this ▸ Rat.le_refl) hn)
  have h3 : -1 ≤ q / (n * k : Nat) := by
    generalize q / (n * k : Nat) = t at *
    refine Rat.le_of_mul_le_mul_right (c := (k : Rat)) ?_ hk0
    grind
  rw [Nat.mul_comm n k, Rat.pow_mul', Nat.mul_comm k n]
  refine Rat.pow_le_pow_left (by grind) ?_ n
  have := Rat.one_add_mul_le_pow h3 k
  grind

/-! ### A certified bound can be weakened -/

theorem ExpGe.mono {q b c : Rat} (h : ExpGe q b) (hc : c ≤ b) : ExpGe q c :=
  let ⟨n, hn, hb⟩ := h
  ⟨n, hn, Rat.le_trans hc hb⟩

theorem ExpLe.mono {q b c : Rat} (h : ExpLe q b) (hc : b ≤ c) : ExpLe q c :=
  let ⟨n, hn, hb⟩ := h
  ⟨n, hn, Rat.le_trans hb (Rat.mul_le_mul_of_nonneg_right hc
    (Rat.pow_nonneg (by have := hn.div; grind)))⟩

/-- An index of two numbers and a multiple of a given one. -/
private theorem ExpIndex.common {q q' : Rat} {n : Nat} (h : ExpIndex q n) :
    ∃ k, 0 < k ∧ ExpIndex q (n * k) ∧ ExpIndex q' (n * k) := by
  obtain ⟨k, hk⟩ := ExpIndex.exists q'
  have hn : 0 < n := Rat.natCast_pos.mp h.pos
  have hk0 : 0 < k := Rat.natCast_pos.mp hk.pos
  have a1 : (n : Rat) ≤ (n * k : Nat) := Rat.natCast_le_natCast.mpr (Nat.le_mul_of_pos_right n hk0)
  have a2 : (k : Rat) ≤ (n * k : Nat) := Rat.natCast_le_natCast.mpr (Nat.le_mul_of_pos_left k hn)
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := hk
  exact ⟨k, hk0, ⟨by grind, by grind⟩, ⟨by grind, by grind⟩⟩

private theorem Rat.div_le_div_natCast {a b : Rat} {n : Nat} (hn : (0 : Rat) < n) (h : a ≤ b) :
    a / n ≤ b / n := by
  have e1 : a / n * n = a := Rat.div_mul_cancel (by grind)
  have e2 : b / n * n = b := Rat.div_mul_cancel (by grind)
  exact Rat.le_of_mul_le_mul_right (by rw [e1, e2]; exact h) hn

/-- `b ≤ e^q` gives `b ≤ e^q'` for `q ≤ q'`. -/
theorem ExpGe.mono_left {q q' b : Rat} (h : ExpGe q b) (hq : q ≤ q') : ExpGe q' b := by
  obtain ⟨n, hn, hb⟩ := h
  obtain ⟨k, hk, h1, h2⟩ := hn.common (q' := q')
  refine ⟨n * k, h2, Rat.le_trans hb (Rat.le_trans (exp_refine hn hk) ?_)⟩
  have := Rat.div_le_div_natCast h1.pos hq
  exact Rat.pow_le_pow_left (by have := h1.div; grind) (by grind) _

/-- `e^q ≤ b` gives `e^q' ≤ b` for `q' ≤ q`. -/
theorem ExpLe.mono_left {q q' b : Rat} (h : ExpLe q b) (hq : q' ≤ q) : ExpLe q' b := by
  obtain ⟨n, hn, hb⟩ := h
  obtain ⟨k, hk, h1, h2⟩ := hn.common (q' := q')
  have hb0 : 0 ≤ b := by
    have := ExpGe.consistent (ExpGe.zero q) ⟨n, hn, hb⟩
    exact this
  refine ⟨n * k, h2, Rat.le_trans hb (Rat.mul_le_mul_of_nonneg_left ?_ hb0)⟩
  have r := exp_refine (q := -q) (n := n) ⟨by have := hn.2; grind, by have := hn.1; grind⟩ hk
  have e (m : Nat) : 1 + -q / (m : Rat) = 1 - q / m := by rw [Rat.div_def, Rat.div_def]; grind
  rw [e, e] at r
  refine Rat.le_trans r ?_
  have := Rat.div_le_div_natCast h1.pos hq
  exact Rat.pow_le_pow_left (by have := h1.div; grind) (by grind) _

/-! ## `β^q` for a rational base -/

/-- `β^q ≤ b`. -/
def PowLe (β q b : Rat) : Prop := 0 < b ∧ β ^ q.num ≤ b ^ q.den

/-- `b ≤ β^q`. -/
def PowGe (β q b : Rat) : Prop := b ≤ 0 ∨ b ^ q.den ≤ β ^ q.num

/-- Two certificates of `β^q` agree. -/
theorem PowGe.consistent {β q a b : Rat} (ha : PowGe β q a) (hb : PowLe β q b) : a ≤ b := by
  obtain ⟨hb0, hb⟩ := hb
  rcases ha with ha | ha
  · exact Rat.le_trans ha (Rat.le_of_lt hb0)
  · apply Rat.not_lt.mp
    intro hlt
    exact absurd (Rat.pow_lt_pow_left (Rat.le_of_lt hb0) hlt q.den_nz)
      (Rat.not_lt.mpr (Rat.le_trans ha hb))

/-- `β^a ≤ q ≤ β^b` gives `a ≤ b`: two certificates of `log_β q` agree. -/
theorem PowLe.consistent_log {β q a b : Rat} (hβ : 1 < β) (ha : PowLe β a q) (hb : PowGe β b q) :
    a ≤ b := by
  obtain ⟨hq, ha⟩ := ha
  have hb := hb.resolve_left (Rat.not_le.mpr hq)
  have h0 : β ≠ 0 := by grind
  have hβ0 : 0 < β := by grind
  have h1 := Rat.pow_le_pow_left (Rat.zpow_nonneg (Rat.le_of_lt hβ0)) ha b.den
  have h2 := Rat.pow_le_pow_left (Rat.pow_nonneg (Rat.le_of_lt hq)) hb a.den
  rw [← Rat.zpow_mul_natCast h0, ← Rat.pow_mul'] at h1
  rw [← Rat.zpow_mul_natCast h0, ← Rat.pow_mul', Nat.mul_comm] at h2
  exact (Rat.le_iff a b).mpr ((Rat.zpow_le_zpow_iff hβ).mp (Rat.le_trans h1 h2))

theorem PowGe.mono {β q b c : Rat} (h : PowGe β q b) (hc : c ≤ b) : PowGe β q c := by
  by_cases h0 : c ≤ 0
  · exact .inl h0
  · rcases h with h | h
    · exact .inl (Rat.le_trans hc h)
    · exact .inr (Rat.le_trans (Rat.pow_le_pow_left (by grind) hc _) h)

theorem PowLe.mono {β q b c : Rat} (h : PowLe β q b) (hc : b ≤ c) : PowLe β q c :=
  ⟨by have := h.1; grind, Rat.le_trans h.2 (Rat.pow_le_pow_left (Rat.le_of_lt h.1) hc _)⟩

private theorem Rat.le_of_pow_le_pow {a b : Rat} (hb : 0 ≤ b) {n : Nat} (hn : n ≠ 0)
    (h : a ^ n ≤ b ^ n) : a ≤ b :=
  Rat.not_lt.mp fun hlt => absurd (Rat.pow_lt_pow_left hb hlt hn) (Rat.not_lt.mpr h)

/-- `β^q ≤ b` gives `β^q' ≤ b` for `q' ≤ q`. -/
theorem PowLe.mono_left {β q q' b : Rat} (hβ : 1 < β) (h : PowLe β q b) (hq : q' ≤ q) :
    PowLe β q' b := by
  obtain ⟨hb, h⟩ := h
  have h0 : β ≠ 0 := by grind
  have hβ0 : 0 ≤ β := by grind
  refine ⟨hb, Rat.le_of_pow_le_pow (Rat.pow_nonneg (Rat.le_of_lt hb)) q.den_nz ?_⟩
  have h1 := Rat.pow_le_pow_left (Rat.zpow_nonneg hβ0) h q'.den
  have h2 := (Rat.zpow_le_zpow_iff hβ).mpr ((Rat.le_iff q' q).mp hq)
  rw [Rat.zpow_mul_natCast h0, Rat.zpow_mul_natCast h0] at h2
  rw [← Rat.pow_mul', Nat.mul_comm, Rat.pow_mul'] at h1
  exact Rat.le_trans h2 h1

/-- `b ≤ β^q` gives `b ≤ β^q'` for `q ≤ q'`. -/
theorem PowGe.mono_left {β q q' b : Rat} (hβ : 1 < β) (h : PowGe β q b) (hq : q ≤ q') :
    PowGe β q' b := by
  by_cases hb : b ≤ 0
  · exact .inl hb
  have h := h.resolve_left hb
  have h0 : β ≠ 0 := by grind
  have hβ0 : 0 ≤ β := by grind
  refine .inr (Rat.le_of_pow_le_pow (Rat.zpow_nonneg hβ0) q.den_nz ?_)
  have h1 := Rat.pow_le_pow_left (Rat.pow_nonneg (by grind)) h q'.den
  have h2 := (Rat.zpow_le_zpow_iff hβ).mpr ((Rat.le_iff q q').mp hq)
  rw [Rat.zpow_mul_natCast h0, Rat.zpow_mul_natCast h0] at h2
  rw [← Rat.pow_mul', Nat.mul_comm, Rat.pow_mul'] at h1
  exact Rat.le_trans h1 h2

end Zig
