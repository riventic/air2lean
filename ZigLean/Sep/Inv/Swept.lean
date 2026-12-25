import ZigLean.Sep.Fsym.AutoAttr
import ZigLean.Sep.Core.Extent

/-!
# The items that a counted loop has handled, and the ones it has not (P09)

A counted loop over `n` items runs an inner loop or calls on item `i` and turns `B i` ("before")
into `A i` ("after"). Its invariant is `swept A B i`: `A` of the items below the index, `B` from
it on, for any `n` and any two families of assertions about the items `i < n`.

The item at the index stands apart from the later ones, behind the loop's own test `i < n`: the
body finds the atoms of `B i` in its state, and no proof splits the index into its values.

A family names an item of a vector as the program does, `v[i]`, and its bound itself (`inBounds`): the
body opens the item at the index, whose bound is the loop's test, and `swept` at the loop's entry
(index `0`) and `sweptAll` after it evaluate to the items' own assertions, whose bounds evaluate.
-/

namespace Zig

open FAssn

variable {n : Nat}

/-- `P` of the first `k` items. -/
def firstItems (P : Nat → FAssn) : (k : Nat) → FAssn
  | 0 => FAssn.emp
  | k + 1 => firstItems P k ⋆ P k

/-- `P` of the `k` items from `i` on. -/
def nextItems (P : Nat → FAssn) : (i k : Nat) → FAssn
  | _, 0 => FAssn.emp
  | i, k + 1 => P i ⋆ nextItems P (i + 1) k

/-- The number of `n` items from `i` on. An `@[fsym_atom]`: the key of the updates below, which
read `n` and `i` off the state with it. -/
@[fsym_atom] def itemsFrom (n i : Nat) : Nat := n - i

/-- The number of the `n` items below `i`. An `@[fsym_atom]`, as `itemsFrom`. -/
@[fsym_atom] def itemsTo (n i : Nat) : Nat := n - (n - i)

/-- Item `i` is one of `n`, as a value: a Boolean test, which evaluates at a loop's entry. -/
abbrev Below (i n : Nat) : Type := PLift (Nat.ble (i + 1) n = true)

theorem Below.lt {i n : Nat} (h : Below i n) : i < n := Nat.le_of_ble_eq_true h.down

/-- The bound `h` is found. An entailment names the value of an existential by a fact about it;
an assertion mentions a bound only inside the proof of an index, which determines nothing. -/
def Found {p : Prop} (_ : PLift p) : Prop := True

/-- A bound is found by its proof: at a loop's entry by evaluation, at the index by the loop's test. -/
@[fsym] theorem Found.lt {i n : Nat} (h : i < n) : Found (⟨Nat.ble_eq_true_of_le h⟩ : Below i n) := trivial

/-- `P` of item `i`, one of `n`: `P` takes the bound, so that it can name the item `v[i]`. -/
def inBounds (n i : Nat) (P : i < n → FAssn) : FAssn :=
  FAssn.ex fun h : Below i n => ⟪Found h⟫ ⋆ P h.lt

/-- A ghost value of an item: what the item holds, which the program does not name. An item's own
value is `vs[i].val`, a projection: at a literal index it evaluates to the item's ghost,
also where that is still unknown (a loop's entry, which reads it off the state). -/
structure ItemGhost (α : Type) where
  val : α

/-- **The state of a counted loop over `n` items at index `i`**: `A` of the items below `i`, `B`
from `i` on. -/
def swept (n : Nat) (A B : Nat → FAssn) (i : Nat) : FAssn :=
  firstItems A (itemsTo n i) ⋆
    (if i < n then B i ⋆ nextItems B (i + 1) (itemsFrom n (i + 1)) else FAssn.emp)

/-- All `n` items handled: the loop's exit. -/
def sweptAll (n : Nat) (A : Nat → FAssn) : FAssn := firstItems A n

/-- What the `n` handled items are weakens from `A` to `A'`. -/
def Weakens (n : Nat) (A A' : Nat → FAssn) : Prop := ∀ i, i < n → EUpd (A i) (A' i)

@[fsym] theorem Weakens.refl {A : Nat → FAssn} : Weakens n A A :=
  fun _ _ => EUpd.of_imp fun _ h => h

theorem firstItems_mono {A A' : Nat → FAssn} (h : Weakens n A A') :
    ∀ k, k ≤ n → EUpd (firstItems A k) (firstItems A' k)
  | 0, _ => EUpd.of_imp fun _ h => h
  | k + 1, hk => (firstItems_mono h k (Nat.le_of_succ_le hk)).frame.trans (h k hk).frameL

/-- The later items are the next one and the rest. -/
theorem nextItems_from {B : Nat → FAssn} (i : Nat) :
    EUpd (nextItems B i (itemsFrom n i))
      (if i < n then B i ⋆ nextItems B (i + 1) (itemsFrom n (i + 1)) else FAssn.emp) := by
  refine EUpd.of_imp fun r h => ?_
  split
  · rename_i hi
    rwa [show itemsFrom n i = itemsFrom n (i + 1) + 1 by show n - i = n - (i + 1) + 1; omega] at h
  · rwa [show itemsFrom n i = 0 by show n - i = 0; omega] at h

/-- **Item `i` is handled**: what the body made of it joins the handled ones, which may weaken
with it (a result flag that goes from true to false), and the next item comes apart. -/
@[fsym_upd] theorem swept_next {A A' B : Nat → FAssn} {i j : Nat}
    (hi : i < n) (hw : Weakens n A A') (hj : j = i + 1) :
    EUpd (firstItems A (itemsTo n i) ⋆ (A' i ⋆ nextItems B (i + 1) (itemsFrom n (i + 1))))
      (swept n A' B j) := by
  subst hj
  have e : (firstItems A' (itemsTo n i) ⋆ A' i) = firstItems A' (itemsTo n (i + 1)) := by
    rw [show itemsTo n (i + 1) = itemsTo n i + 1 by show n - (n - (i + 1)) = n - (n - i) + 1; omega,
      firstItems, show itemsTo n i = i by show n - (n - i) = i; omega]
  refine EUpd.trans (firstItems_mono hw (itemsTo n i) (Nat.sub_le ..)).frame ?_
  rw [← sep_assoc_eq, e]
  exact (nextItems_from (i + 1)).frameL

/-- **The index has passed the last item.** -/
@[fsym_upd] theorem swept_all {A : Nat → FAssn} {i : Nat} (hi : n ≤ i) :
    EUpd (firstItems A (itemsTo n i)) (sweptAll n A) := by
  rw [show itemsTo n i = n by show n - (n - i) = n; omega]
  exact EUpd.of_imp fun _ h => h

end Zig
