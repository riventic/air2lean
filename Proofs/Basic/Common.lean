import Proofs.Basic.Gen

/-!
# Shared facts for the `basic` proofs

A list of `u32` sums to at most `2 ^ 32` per item, as a natural number.
-/

theorem list_sum_le (l : List (BitVec 32)) : (l.map BitVec.toNat).sum ≤ l.length * 2 ^ 32 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have := x.isLt
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [Nat.succ_mul]; omega
