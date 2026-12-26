import ZigLean.Sep.Mem.Arr
import ZigLean.Sep.Fsym.AutoAttr

/-!
# Items swapped from both ends of a range (the item-swap family, P09)

A loop with a counter `i` up from `lo` and a counter `j` down from `hi` that swaps the items `i` and `j` in
each iteration (`while (i < j) : ({ i += 1; j -= 1; }) swap(&s[i], &s[j])`) reverses the range
`lo … hi` in place. `arrFlip a lo hi i` is the array `a` after the swaps up to `i`: the cells
`lo … i - 1` and their mirror cells `lo + hi - k` hold each other's items, the others are as they were.

This is the closed form that the invariant generator `air2lean-invgen` states for the family
(`docs/invariant-synthesis.md`), over the entry items `a`:

* `arrFlip_self`: at the loop's entry (`i = lo`) the array is unchanged;
* `length_arrFlip`, `getElem_arrFlip`: the length, and the items not yet swapped (for the walk's index checks
  and reads);
* `arrFlip_step`: one swap is the next `arrFlip`;
* `arrFlip_reverse`: where the counters have met, the whole array is reversed;
* the updates `arrFlip_upd` and `arrFlip_back_upd` (a repetition: the stores of a swap, the front cell's or the
  back cell's first) and `arrFlip_reverse_upd` (a client's exit),
  which a walk takes as `fsym` arguments (`arr` is no key of the updates registry).
-/

namespace Zig
open FAssn

variable {α : Type}

/-- The array `a` after the items of the cells `lo … i - 1` were swapped with those of their mirror cells in
the range `lo … hi`. -/
def arrFlip (a : List α) (lo hi i : Nat) : List α :=
  a.mapIdx fun k x => if (lo ≤ k ∧ k < i) ∨ (lo + hi < k + i ∧ k ≤ hi) then a[lo + hi - k]?.getD x else x

/-- **At the entry** no item was swapped. In the list normal form (`fsym_arith`): the planner reads an
invariant's `arr p (arrFlip ?a lo hi lo)` at its loop's entry as `arr p ?a`. -/
@[fsym_arith] theorem arrFlip_self (a : List α) (lo hi : Nat) : arrFlip a lo hi lo = a := by
  refine List.ext_getElem (by simp [arrFlip]) fun k _ _ => ?_
  simp only [arrFlip, List.getElem_mapIdx]
  rw [ite_eq_right (by omega)]

@[fsym_arith] theorem length_arrFlip (a : List α) (lo hi i : Nat) : (arrFlip a lo hi i).length = a.length := by
  simp [arrFlip]

/-- The items between the counters are `a`'s. -/
theorem getElem_arrFlip {a : List α} {lo hi i k : Nat} (h : i ≤ k) (h' : k + i ≤ lo + hi)
    (hl : k < (arrFlip a lo hi i).length) :
    (arrFlip a lo hi i)[k] = a[k]'(by rw [length_arrFlip] at hl; exact hl) := by
  simp only [arrFlip, List.getElem_mapIdx]
  rw [ite_eq_right (by omega)]

/-- **One swap**: the items `i` and `j` (the mirror cell of `i`) written to each other's cell. -/
theorem arrFlip_step {a : List α} {lo hi i j : Nat} (h0 : lo ≤ i) (hij : i + j = lo + hi) (h : i < j)
    (hj : j < a.length) :
    ((arrFlip a lo hi i).set i a[j]).set j a[i] = arrFlip a lo hi (i + 1) := by
  refine List.ext_getElem (by simp [arrFlip]) fun k hk _ => ?_
  simp only [List.length_set, length_arrFlip] at hk
  simp only [List.getElem_set, arrFlip, List.getElem_mapIdx]
  by_cases hkj : j = k
  · subst hkj
    rw [ite_eq_left rfl, ite_eq_left (by omega), show lo + hi - j = i by omega, List.getElem?_eq_getElem (by omega)]
    rfl
  · rw [ite_eq_right hkj]
    by_cases hki : i = k
    · subst hki
      rw [ite_eq_left rfl, ite_eq_left (by omega), show lo + hi - i = j by omega, List.getElem?_eq_getElem hj]
      rfl
    · rw [ite_eq_right hki]
      have : ((lo ≤ k ∧ k < i) ∨ (lo + hi < k + i ∧ k ≤ hi)) ↔
          ((lo ≤ k ∧ k < i + 1) ∨ (lo + hi < k + (i + 1) ∧ k ≤ hi)) := by omega
      simp only [this]

/-- **Where the counters have met** (`¬ i < j`), after a loop over the whole array: it is reversed. -/
theorem arrFlip_reverse {a : List α} {lo hi i j : Nat} (h0 : lo = 0) (hh : hi + 1 = a.length)
    (hij : i + j = lo + hi) (h : ¬ i < j) : arrFlip a lo hi i = a.reverse := by
  subst h0
  refine List.ext_getElem (by simp [arrFlip]) fun k hk _ => ?_
  rw [length_arrFlip] at hk
  simp only [arrFlip, List.getElem_mapIdx, List.getElem_reverse]
  split
  · rw [List.getElem?_eq_getElem (show 0 + hi - k < a.length by omega)]
    simp only [Option.getD_some]
    congr 1
    omega
  · -- (the middle item is its own mirror)
    congr 1
    omega

/-- **A swap as an update** of the array at a repetition: the stores of the items read at `j` and `i` to the
cells `i` and `j` give the array after the next swap, at the counter's next value `i'` (`i + 1`). -/
theorem arrFlip_upd [Enc α] {p : Ptr} {a : List α} {lo hi i j i' : Nat}
    (hil : i < (arrFlip a lo hi i).length) (hjl : j < (arrFlip a lo hi i).length)
    (h0 : lo ≤ i) (hij : i + j = lo + hi) (h : i < j) (hn : i' = i + 1) :
    EUpd (up (arr p (((arrFlip a lo hi i).set i (arrFlip a lo hi i)[j]).set j (arrFlip a lo hi i)[i])))
      (up (arr p (arrFlip a lo hi i'))) :=
  EUpd.of_imp fun _ hp => by
    subst hn
    rw [getElem_arrFlip (by omega) (by omega) hil, getElem_arrFlip (by omega) (by omega) hjl,
      arrFlip_step h0 hij h (by simpa only [length_arrFlip] using hjl)] at hp
    exact hp

/-- `arrFlip_upd` for a body that stores to the back cell `j` first. -/
theorem arrFlip_back_upd [Enc α] {p : Ptr} {a : List α} {lo hi i j i' : Nat}
    (hil : i < (arrFlip a lo hi i).length) (hjl : j < (arrFlip a lo hi i).length)
    (h0 : lo ≤ i) (hij : i + j = lo + hi) (h : i < j) (hn : i' = i + 1) :
    EUpd (up (arr p (((arrFlip a lo hi i).set j (arrFlip a lo hi i)[i]).set i (arrFlip a lo hi i)[j])))
      (up (arr p (arrFlip a lo hi i'))) := by
  rw [List.set_comm _ _ (by omega)]
  exact arrFlip_upd hil hjl h0 hij h hn

/-- **A client's exit**: the counters have met, and the whole array is reversed. -/
theorem arrFlip_reverse_upd [Enc α] {p : Ptr} {a : List α} {lo hi i j : Nat} (h0 : lo = 0)
    (hh : hi + 1 = a.length) (hij : i + j = lo + hi) (h : ¬ i < j) :
    EUpd (up (arr p (arrFlip a lo hi i))) (up (arr p a.reverse)) :=
  EUpd.of_imp fun _ hp => arrFlip_reverse h0 hh hij h ▸ hp

end Zig
