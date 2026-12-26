import ZigLean.Sep.Inv.Fold
import ZigLean.Sep.Mem.ArrVec
import ZigLean.Sep.Mem.Items

/-!
# An array written item by item at a loop's counter (P09)

A counted loop may store item `u` of an array in iteration `u`: `w[i] = f(i)`, `w[i] = w[i - 1] + w[i - 2]`,
`s[i] += v[i]`. Two statements cover them, for every length and every type of the items.

* **The items below the counter are read, or none.** Then the array may be undefined before the loop. The items are a
  function of their index, and `fillUp t lo hi f` is `f` after the stores `t u` at the places `lo ≤ u < hi`, where
  `t u g` may read the items `g` stored so far (a recurrence). The invariant is
  `FirstItems (fillUp t lo n (itemAt T bs₀)) bs n` (`ZigLean/Sep/Mem/Items.lean`): the region `bs` holds the first `n` of
  them, and `bs₀` are its bytes at the loop's entry. `fsym` proves it by `FirstItems.fill_start` and `FirstItems.fill`.
* **The item at the counter is read** (an update in place). Then the array is a value, and it is folded
  (`ZigLean/Sep/Inv/Fold.lean`): `Folded (fun u a => a.setIfInBounds u (t u a)) lo a₀ n a`.

A client states what the items are by a function `g` of its own (`fillUp_eq`), or item by item (`foldUp_set_getElem`).
-/

namespace Zig

variable {T : Type}

/-! ## Items in order -/

/-- The items `f` after the store of `t u f` at the place `u`. -/
def fillAt (t : Nat → (Nat → T) → T) (u : Nat) (f : Nat → T) : Nat → T :=
  fun k => if k = u then t u f else f k

/-- The items `f` after the stores of `t u` at the places `lo ≤ u < hi`, in this order. -/
def fillUp (t : Nat → (Nat → T) → T) (lo hi : Nat) (f : Nat → T) : Nat → T :=
  foldUp (fillAt t) lo hi f

variable {t : Nat → (Nat → T) → T} {f g : Nat → T} {lo hi n m k : Nat}

theorem fillUp_of_le (h : hi ≤ lo) : fillUp t lo hi f = f := foldUp_of_le h

theorem fillUp_succ (h : lo ≤ hi) : fillUp t lo (hi + 1) f = fillAt t hi (fillUp t lo hi f) := foldUp_succ h

/-- A store at the place `hi` leaves the items below. -/
theorem fillUp_succ_lt (h : lo ≤ hi) (hk : k < hi) : fillUp t lo (hi + 1) f k = fillUp t lo hi f k := by
  rw [fillUp_succ h, fillAt, ite_eq_right (Nat.ne_of_lt hk)]

/-- **What the items are**: those of `g`, if `g` agrees with the items before the loop, and each step gives the
item of `g` from the earlier items of `g`. -/
theorem fillUp_eq (h0 : ∀ k, k < lo → f k = g k)
    (ht : ∀ u, lo ≤ u → u < hi → ∀ h : Nat → T, (∀ k, k < u → h k = g k) → t u h = g u) (hk : k < hi) :
    fillUp t lo hi f k = g k := by
  induction hi generalizing k with
  | zero => exact absurd hk (Nat.not_lt_zero k)
  | succ hi ih =>
    by_cases h : lo ≤ hi
    · have ih := fun k => @ih k fun u h1 h2 => ht u h1 (Nat.lt_succ_of_lt h2)
      rw [fillUp_succ h, fillAt]
      split
      · next e => subst e; exact ht k h (Nat.lt_succ_self k) _ ih
      · next e => exact ih k (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) e)
    · rw [fillUp_of_le (by omega)]; exact h0 k (by omega)

section Region

variable [Enc T] {bs : Array Byte}

theorem FirstItems.congr (h : FirstItems f bs n) (e : ∀ k, k < n → f k = g k) : FirstItems g bs n :=
  ⟨fun i hi => (h.item i hi).trans (by rw [e i hi])⟩

/-- **The entry**: the items below the counter are there, and no step has run. -/
@[fsym] theorem FirstItems.fill_start [Inhabited T] (h : FirstItems f bs n) (hn : n = lo) (hm : m = lo) (hk : k = lo) :
    FirstItems (fillUp t lo m (itemAt T bs)) bs k := by
  subst hn hm hk
  rw [fillUp_of_le (Nat.le_refl _)]
  exact h.congr fun i hi => (h.itemAt_eq hi).symm

/-- **One iteration**: the step's value is stored at the counter, which goes up by 1. -/
@[fsym] theorem FirstItems.fill [LawfulEnc T] {v : T} {o : Nat} (h : FirstItems (fillUp t lo n f) bs n) (hl : lo ≤ n)
    (hm : m = n + 1) (hk : k = n + 1) (ho : o = Enc.size T * n) (hfit : o + Enc.size T ≤ bs.size)
    (hv : v = t n (fillUp t lo n f)) :
    FirstItems (fillUp t lo m f) (writeBytes bs o (Enc.encode v)) k := by
  subst hm hk
  refine (h.congr fun i hi => (fillUp_succ_lt hl hi).symm).store rfl ho hfit ?_
  rw [fillUp_succ hl, fillAt, ite_eq_left rfl]; exact hv

end Region

/-! ## Updates in place -/

/-- An item by a total index inside the array: the item that the program read. -/
@[fsym_arith] theorem vector_getElem!_eq_item [Inhabited T] {xs : Vector T n} {k : Nat} (h : k < n) : xs[k]! = xs[k] :=
  getElem!_pos xs k h

@[fsym_arith] theorem list_getElem!_eq_item [Inhabited T] {xs : List T} {k : Nat} (h : k < xs.length) :
    xs[k]! = xs[k] :=
  getElem!_pos xs k h

/-- The `n` items of `xs` from item `k` on, by total indices: what a load of several items at once reads. -/
def itemsFrom [Inhabited T] (xs : List T) (k n : Nat) : Vector T n := Vector.ofFn fun j => xs[k + j.val]!

@[fsym_arith] theorem itemsAt_eq_itemsFrom [Inhabited T] {xs : List T} {k n : Nat} (h : k + n ≤ xs.length) :
    itemsAt xs k n h = itemsFrom xs k n := by
  ext j hj
  rw [itemsFrom, Vector.getElem_ofFn, getElem!_pos xs (k + j) (by omega)]
  simp [itemsAt]

/-- The store at a place inside the array. -/
@[fsym_arith] theorem vector_setIfInBounds_eq {xs : Vector T n} {k : Nat} {x : T} (h : k < n) :
    xs.setIfInBounds k x = xs.set k x := by
  ext j hj; simp [Vector.getElem_setIfInBounds, Vector.getElem_set]

/-- **An update of each item** from its value before the loop: the items at `lo ≤ k < hi` are updated, the others are as
before. -/
theorem foldUp_set_getElem [Inhabited T] {N : Nat} {t : Nat → T → T} {xs : Vector T N} (hk : k < N) :
    (foldUp (fun u a => a.setIfInBounds u (t u a[u]!)) lo hi xs)[k] =
      if lo ≤ k ∧ k < hi then t k xs[k] else xs[k] := by
  induction hi with
  | zero => rw [foldUp_of_le (Nat.zero_le _), ite_eq_right (by omega)]
  | succ hi ih =>
    by_cases h : lo ≤ hi
    · rw [foldUp_succ h, Vector.getElem_setIfInBounds]
      split
      · next e =>
        subst e
        rw [vector_getElem!_eq_item hk, ih, ite_eq_right (by omega), ite_eq_left (by omega)]
      · next e => rw [ih]; exact ite_congr (propext (by omega)) (fun _ => rfl) (fun _ => rfl)
    · rw [foldUp_of_le (by omega), ite_eq_right (by omega)]

end Zig
