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
(`b ≤ f q ≤ c` gives `b ≤ c`), so a function between all certified bounds exists.
-/

namespace Zig

/-! ## Powers of rationals -/

theorem Rat.one_add_mul_le_pow {t : Rat} (ht : -1 ≤ t) (n : Nat) : 1 + n * t ≤ (1 + t) ^ n := by
  induction n with
  | zero => simp; grind
  | succ k ih =>
    rw [Rat.pow_succ]
    push_cast
    have h1 := Rat.mul_le_mul_of_nonneg_right ih (show 0 ≤ 1 + t by grind)
    have hsq : 0 ≤ t * t := by
      rcases Rat.le_total (a := 0) (b := t) with h | h
      · exact Rat.mul_nonneg h h
      · have := Rat.mul_nonneg (show 0 ≤ -t by grind) (show 0 ≤ -t by grind)
        grind
    have h2 : 0 ≤ (k : Rat) * (t * t) := Rat.mul_nonneg Rat.natCast_nonneg hsq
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
  have hsq : 0 ≤ t * t := by
    rcases Rat.le_total (a := 0) (b := t) with h | h
    · exact Rat.mul_nonneg h h
    · have := Rat.mul_nonneg (show 0 ≤ -t by grind) (show 0 ≤ -t by grind)
      grind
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
  have hsq : 0 ≤ s * s := by
    rcases Rat.le_total (a := 0) (b := s) with h | h
    · exact Rat.mul_nonneg h h
    · have := Rat.mul_nonneg (show 0 ≤ -s by grind) (show 0 ≤ -s by grind)
      grind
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

/-- `1 ≤ e^q` for `0 ≤ q`. -/
theorem ExpGe.one {q : Rat} (hq : 0 ≤ q) : ExpGe q 1 := by
  obtain ⟨n, hn⟩ := ExpIndex.exists q
  refine ⟨n, hn, ?_⟩
  have he : q / n * n = q := Rat.div_mul_cancel (by have := hn.pos; grind)
  have h0 : 0 ≤ q / n := by
    apply Rat.le_of_mul_le_mul_right _ hn.pos
    grind
  have := Rat.pow_le_pow_left (show (0 : Rat) ≤ 1 by decide) (show 1 ≤ 1 + q / n by grind) n
  rwa [Rat.one_pow'] at this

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

end Zig
