import ZigLean.Lemmas
import ZigLean.Sep.Full.AutoAttr

/-!
# Arithmetic ranges and BitVec/Int/Nat conversions

Conditional rewrite lemmas that move fixed-width arithmetic to `Nat`/`Int` once a range
premise holds, range bounds for sums of fixed-width values, and the propositional normal form of
`Bool` results. Every lemma is an ordinary kernel-checked theorem (no compiled decision
procedure, no evaluation of large numerals). The premises are ordinary hypotheses. Proofs in the
full-state logic reach them through `fsym`'s step rules and its arithmetic solver `fsym_arith`
(`ZigLean/Sep/Full/AutoRules.lean`).
-/

namespace Zig

variable {n m : Nat}

/-! ## BitVec ↔ Nat -/

theorem toNat_add_of_lt {a b : BitVec n} (h : a.toNat + b.toNat < 2 ^ n) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt h

theorem toNat_sub_of_le {a b : BitVec n} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  have ha := a.isLt
  rw [BitVec.toNat_sub, show 2 ^ n - b.toNat + a.toNat = (a.toNat - b.toNat) + 2 ^ n by omega,
    Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

theorem toNat_mul_of_lt {a b : BitVec n} (h : a.toNat * b.toNat < 2 ^ n) :
    (a * b).toNat = a.toNat * b.toNat := by
  rw [BitVec.toNat_mul]; exact Nat.mod_eq_of_lt h

theorem toNat_setWidth_of_le {a : BitVec n} (h : n ≤ m) : (a.setWidth m).toNat = a.toNat := by
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) h))

theorem toNat_setWidth_of_lt {a : BitVec n} (h : a.toNat < 2 ^ m) :
    (a.setWidth m).toNat = a.toNat := by
  rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt h

theorem toNat_ofNat_of_lt {k : Nat} (h : k < 2 ^ n) : (BitVec.ofNat n k).toNat = k := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

/-! ## Contiguous bit fields -/

/-- A mask selects a contiguous field, retaining its original bit positions. -/
theorem land_field (x lo hi : Nat) (h : lo ≤ hi) :
    x &&& (2 ^ hi - 2 ^ lo) = (x / 2 ^ lo % 2 ^ (hi - lo)) * 2 ^ lo := by
  have hp := Nat.two_pow_pos lo
  have hm : 2 ^ hi - 2 ^ lo = (2 ^ (hi - lo) - 1) * 2 ^ lo := by
    rw [Nat.sub_mul, Nat.one_mul, Nat.pow_sub_mul_pow 2 h]
  have hd : (x &&& (2 ^ hi - 2 ^ lo)) / 2 ^ lo = x / 2 ^ lo % 2 ^ (hi - lo) := by
    rw [Nat.and_div_two_pow, hm, Nat.mul_div_left _ hp,
      Nat.and_two_pow_sub_one_eq_mod]
  have hz : (x &&& (2 ^ hi - 2 ^ lo)) % 2 ^ lo = 0 := by
    rw [Nat.and_mod_two_pow, hm]
    simp
  have he := Nat.mod_add_div (x &&& (2 ^ hi - 2 ^ lo)) (2 ^ lo)
  rw [hz, hd, Nat.zero_add, Nat.mul_comm] at he
  exact he.symm

/-- The fixed-width instance, with both field endpoints inside the word. -/
theorem toNat_and_field (x : BitVec n) (lo hi : Nat) (hlo : lo ≤ hi) (hhi : hi ≤ n) :
    (x &&& BitVec.ofNat n (2 ^ hi - 2 ^ lo)).toNat =
      (x.toNat / 2 ^ lo % 2 ^ (hi - lo)) * 2 ^ lo := by
  have hm : 2 ^ hi - 2 ^ lo < 2 ^ n :=
    Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos hi) (Nat.two_pow_pos lo))
      (Nat.pow_le_pow_right (by decide) hhi)
  rw [BitVec.toNat_and, toNat_ofNat_of_lt hm]
  exact land_field _ _ _ hlo

/-! ## BitVec ↔ Int -/

/-- A value below the sign bit has the same signed and unsigned reading. -/
theorem toInt_of_lt {a : BitVec n} (h : 2 * a.toNat < 2 ^ n) : a.toInt = (a.toNat : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]; simp [h]

theorem toNat_ofInt_natCast {k : Nat} (h : k < 2 ^ n) :
    (BitVec.ofInt n (k : Int)).toNat = k := by
  rw [BitVec.ofInt_natCast]; exact toNat_ofNat_of_lt h

/-! ## Checked arithmetic that cannot fail in range

`safe` (the `_safe` AIR form or the plain one) decides only the error of a failure, so each
statement holds for both. -/

theorem add_unsigned_of_lt {a b : BitVec n} {safe : Bool} (h : a.toNat + b.toNat < 2 ^ n) :
    add false a b safe = pure (a + b) := by
  rw [add_unsigned]; simp [Nat.not_le.mpr h]

theorem sub_unsigned_of_le {a b : BitVec n} {safe : Bool} (h : b.toNat ≤ a.toNat) :
    sub false a b safe = pure (a - b) := by
  rw [sub_unsigned]; simp [Nat.not_lt.mpr h]

theorem mul_unsigned_of_lt {a b : BitVec n} {safe : Bool} (h : a.toNat * b.toNat < 2 ^ n) :
    mul false a b safe = pure (a * b) := by
  rw [mul_unsigned]; simp [Nat.not_le.mpr h]

/-- A saturating unsigned subtraction is the truncated one. -/
theorem subSat_unsigned_toNat (a b : BitVec 64) : (subSat false a b).toNat = a.toNat - b.toNat := by
  have ha := a.isLt
  have hb := b.isLt
  simp only [subSat, clamp, intLo_unsigned, intHi_unsigned, val, Bool.false_eq_true, ↓reduceIte]
  rw [BitVec.toNat_ofInt]
  have h64 : ((2 : Int) ^ 64) = 18446744073709551616 := by rfl
  have h64' : (2 : Nat) ^ 64 = 18446744073709551616 := by rfl
  simp only [h64, h64'] at *
  omega

/-- An unsigned narrowing `@intCast` succeeds exactly when the value fits. -/
theorem intCast_unsigned_of_lt {a : BitVec n} {safe : Bool} (h : a.toNat < 2 ^ m) :
    intCast false false m a safe = pure (BitVec.ofNat m a.toNat) := by
  have hfit : (a.toNat : Int) ≤ 2 ^ m - 1 := by
    have : ((2 ^ m : Nat) : Int) = 2 ^ m := by norm_cast
    omega
  simp only [intCast, intLo_unsigned, intHi_unsigned, val, Bool.false_eq_true, ↓reduceIte, Int.natCast_nonneg, hfit, and_self]
  rw [BitVec.ofInt_natCast]

/-! ## `Bool` results as propositions

A specification often states a `Bool` result by a comparison (`v = (n.toNat % 2 == 0)`), and a
recursive or looping step then has to show that two such results agree. The arithmetic solver
reads propositions, so these laws (in `fsym_arith`) take every `==` of a lawful `BEq` type, and
every `!` of a decision, to a `decide`, and an equation of two decisions to the equivalence of
their propositions, which `omega` decides (`(a % 2 == 1) = (b % 2 == 0)` from `a + 1 = b`).
`decide … = true` and `= false` are already propositions (`decide_eq_true_eq`,
`decide_eq_false_iff_not`). -/

@[fsym_arith] theorem beq_eq_decide {α : Type _} [BEq α] [LawfulBEq α] [DecidableEq α] (a b : α) :
    (a == b) = decide (a = b) := by
  cases h : (a == b) <;> simp_all

@[fsym_arith] theorem not_decide_eq (p : Prop) [Decidable p] : (!decide p) = decide (¬p) := by
  by_cases hp : p <;> simp [hp]

attribute [fsym_arith] decide_eq_decide

/-! ## Range bounds -/

theorem sum_map_le_mul {α : Type} (l : List α) (f : α → Nat) (B : Nat) (h : ∀ x ∈ l, f x ≤ B) :
    (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have := h x (by simp)
    have := ih (fun y hy => h y (by simp [hy]))
    omega

/-- The sum of `k` values of width `w` is at most `k * (2 ^ w - 1)`. -/
theorem sum_toNat_le {w : Nat} (l : List (BitVec w)) :
    (l.map BitVec.toNat).sum ≤ l.length * (2 ^ w - 1) :=
  sum_map_le_mul l _ _ fun x _ => Nat.le_sub_one_of_lt x.isLt

/-- A sum of at most `2 ^ k` values of width `w` fits in width `w + k`. -/
theorem sum_toNat_lt {w k : Nat} (l : List (BitVec w)) (h : l.length ≤ 2 ^ k) :
    (l.map BitVec.toNat).sum < 2 ^ (w + k) := by
  have hw : 2 ^ w - 1 < 2 ^ w := Nat.sub_lt (Nat.two_pow_pos w) Nat.one_pos
  calc (l.map BitVec.toNat).sum ≤ l.length * (2 ^ w - 1) := sum_toNat_le l
    _ ≤ 2 ^ k * (2 ^ w - 1) := Nat.mul_le_mul_right _ h
    _ < 2 ^ k * 2 ^ w := Nat.mul_lt_mul_of_pos_left hw (Nat.two_pow_pos k)
    _ = 2 ^ (w + k) := by rw [Nat.pow_add, Nat.mul_comm]

end Zig
