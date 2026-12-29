import ZigLean.Sep.Inv.Contents
import Moves.Gen

/-!
# What moves.zig's loops compute (P09, loops that move items in and out of a structure)

One function per loop: the program's result from there on, from the input left and the contents of the structure.
`air2lean-invgen` reads the loops' invariants from them (`--contract`): each iteration keeps the value of the function.
They are the specification of the programs (`Proof.lean`) and name no array, no length and no index of a heap. The
equations are what a walk computes with: one for each way in which the program moves an item.
-/

namespace Moves

open Zig

/-! ## A stack: the last item first -/

/-- The checksum `sum` with the items popped. -/
def popSum : BitVec 32 → List (BitVec 32) → BitVec 32
  | sum, [] => sum
  | sum, x :: c => popSum (sum * 31#32 + x) c

/-- The checksum after the input left is pushed and all is popped. -/
def pushSum : List (BitVec 32) → List (BitVec 32) → BitVec 32
  | [], c => popSum 0#32 c
  | x :: xs, c => pushSum xs (x :: c)

@[fsym_arith] theorem popSum_nil {sum : BitVec 32} : popSum sum [] = sum := rfl

@[fsym_arith] theorem popSum_cons {sum x : BitVec 32} {c : List (BitVec 32)} :
    popSum sum (x :: c) = popSum (sum * 31#32 + x) c := rfl

@[fsym_arith] theorem pushSum_nil {c : List (BitVec 32)} : pushSum [] c = popSum 0#32 c := rfl

@[fsym_arith] theorem pushSum_cons {x : BitVec 32} {xs c : List (BitVec 32)} : pushSum (x :: xs) c = pushSum xs (x :: c) := rfl

/-- Whether the input left closes the brackets that are open, the last one first, and its own. -/
def closes : List (BitVec 8) → List (BitVec 8) → Bool
  | [], c => c.isEmpty
  | x :: xs, c =>
    if x = 40#8 ∨ x = 91#8 then closes xs (x :: c)
    else match c with
      | [] => false
      | o :: c => if o = 40#8 ∧ x ≠ 41#8 then false else if o = 91#8 ∧ x ≠ 93#8 then false else closes xs c

@[fsym_arith] theorem closes_end : closes [] = List.isEmpty := rfl

/-- An opening bracket is pushed. -/
@[fsym_arith] theorem closes_push {x : BitVec 8} {xs c : List (BitVec 8)} (h : x = 40#8 ∨ x = 91#8) :
    closes (x :: xs) c = closes xs (x :: c) := by cases c <;> exact ite_eq_left h

/-- Another character is left and no bracket is open. -/
@[fsym_arith] theorem closes_empty {x : BitVec 8} {xs : List (BitVec 8)} (h : ¬(x = 40#8 ∨ x = 91#8)) :
    closes (x :: xs) [] = false := ite_eq_right h

/-- The last open bracket is popped. -/
@[fsym_arith] theorem closes_pop {x o : BitVec 8} {xs c : List (BitVec 8)} (h : ¬(x = 40#8 ∨ x = 91#8)) :
    closes (x :: xs) (o :: c) =
      if o = 40#8 ∧ x ≠ 41#8 then false else if o = 91#8 ∧ x ≠ 93#8 then false else closes xs c :=
  ite_eq_right h

/-! ## A heap: the greatest item first -/

/-- The checksum `sum` with the items in this order, up to the first 0. -/
def sumTo0 : BitVec 32 → List (BitVec 32) → BitVec 32
  | sum, [] => sum
  | sum, x :: c => if x = 0#32 then sum else sumTo0 (sum * 31#32 + x) c

/-- The checksum `sum` with the contents `c` popped, the greatest item first, up to the first 0. -/
def rankSum (sum : BitVec 32) (c : List (BitVec 32)) : BitVec 32 := sumTo0 sum (c.mergeSort fun a b => b.toNat ≤ a.toNat)

/-- The checksum after the input left is pushed and all is popped. -/
def fillRank (xs c : List (BitVec 32)) : BitVec 32 := rankSum 0#32 (xs ++ c)

theorem sort_perm {c c' : List (BitVec 32)} (h : c.Perm c') :
    c.mergeSort (fun a b => b.toNat ≤ a.toNat) = c'.mergeSort fun a b => b.toNat ≤ a.toNat :=
  have t : ∀ a b c : BitVec 32, decide (b.toNat ≤ a.toNat) = true → decide (c.toNat ≤ b.toNat) = true →
      decide (c.toNat ≤ a.toNat) = true := fun a b c h h' => by simp at *; omega
  have l : ∀ a b : BitVec 32, (decide (b.toNat ≤ a.toNat) || decide (a.toNat ≤ b.toNat)) = true := fun a b => by
    simp; omega
  List.Perm.eq_of_pairwise (le := fun a b => b.toNat ≤ a.toNat)
    (fun a b _ _ h1 h2 => BitVec.eq_of_toNat_eq (Nat.le_antisymm h2 h1))
    ((List.pairwise_mergeSort t l c).imp (by simp)) ((List.pairwise_mergeSort t l c').imp (by simp))
    (((List.mergeSort_perm c _).trans h).trans (List.mergeSort_perm c' _).symm)

instance {sum : BitVec 32} : Respects List.Perm (rankSum sum) := ⟨fun h => by rw [rankSum, rankSum, sort_perm h]⟩

instance {xs : List (BitVec 32)} : Respects List.Perm (fillRank xs) := ⟨fun h => Respects.eq (g := rankSum 0#32) (h.append_left xs)⟩

@[fsym_arith] theorem rankSum_nil {sum : BitVec 32} : rankSum sum [] = sum := by simp [rankSum, sumTo0]

/-- A greatest item is popped. -/
@[fsym_arith] theorem rankSum_least {sum x : BitVec 32} {c : List (BitVec 32)} (h : Least (Zig.gt false) x c) :
    rankSum sum (x :: c) = if x = 0#32 then sum else rankSum (sum * 31#32 + x) c := by
  have hs : (x :: c).mergeSort (fun a b => b.toNat ≤ a.toNat) = x :: c.mergeSort fun a b => b.toNat ≤ a.toNat := by
    rw [sort_perm (List.Perm.cons _ (List.mergeSort_perm c fun a b => b.toNat ≤ a.toNat).symm)]
    apply List.mergeSort_of_pairwise
    refine List.Pairwise.cons (fun b hb => ?_) (List.pairwise_mergeSort (fun a b c h h' => by simp at *; omega)
      (fun a b => by simp; omega) _)
    have := h.le b (List.mem_mergeSort.mp hb)
    simpa [Zig.gt, Zig.lt, BitVec.ult] using this
  rw [rankSum, hs, sumTo0]; rfl

/-- Nothing is left to push. -/
@[fsym_arith] theorem fillRank_nil {c : List (BitVec 32)} : fillRank [] c = rankSum 0#32 c := rfl

/-- One more item is pushed. -/
@[fsym_arith] theorem fillRank_cons {x : BitVec 32} {xs c : List (BitVec 32)} : fillRank (x :: xs) c = fillRank xs (x :: c) :=
  Respects.eq (g := rankSum 0#32) List.perm_middle.symm

example : pushSum [1, 2, 3] [] = 3 * 31 * 31 + 2 * 31 + 1 := by decide
example : closes [40, 91, 93, 41] [] = true := by decide
example : closes [40, 91, 41, 93] [] = false := by decide

end Moves
