import ZigLean.Sep.Full.Arr
import ZigLean.Sep.Full.AutoAttr

/-!
# Items moved down an array by a constant distance (the item-move family, P09 S2e)

A loop that runs a counter `x` up from `x₀` and in each iteration copies the item `x` to the cell
`x - d` (`items[i - d] = items[i]`, front first) moves the items `x₀ … x - 1` down by `d` cells.
`arrMove w x₀ d x` is the array `w` after those moves: the cells before `x₀ - d` as they were, the
items `x₀ … x - 1` in the cells `x₀ - d … x - d - 1`, and the cells from `x - d` on as they were
(the loop reads each item before it overwrites its cell, so they still hold `w`'s items).

This is the closed form that the invariant generator `air2lean-invgen` states for the family
(`docs/invariant-synthesis.md`): the invariant owns the array as `up (arr p (arrMove w x₀ d x))`
over its entry items `w`. The lemmas are what a walk of the loop needs:

* `arrMove_self`: at the loop's entry (`x = x₀`) the array is unchanged;
* `length_arrMove` (in `fsym_arith`, for the walks' index checks), `getElem_arrMove`: the
  length, and the cells from `x - d` on;
* `arrMove_step`: one move (item `x` to the cell `x - d`) is the next `arrMove`;
* `take_arrMove`, `take_arrMove_entry`: after the moves up to `n`, the first `n - d` cells;
* the updates `arrMove_upd` (a repetition: the store of a move) and `arrMove_exit_upd` (the exit:
  the counter at the exit value), which a walk of the loop takes as `fsym` arguments until the
  updates registry (P09-E5, `@[fsym_upd]`) registers them.
-/

namespace Zig.Full
open FAssn

variable {α : Type}

/-- The array `w` after its items `x₀ … x - 1` moved down by `d` cells, front first. -/
def arrMove (w : List α) (x₀ d x : Nat) : List α :=
  w.take (x₀ - d) ++ ((w.drop x₀).take (x - x₀) ++ w.drop (x - d))

/-- **At the entry** no item has moved. In the list normal form (`fsym_arith`): the planner reads
an invariant's `arr p (arrMove ?w x₀ d x₀)` at its loop's entry as `arr p ?w`. -/
@[fsym_arith] theorem arrMove_self (w : List α) (x₀ d : Nat) : arrMove w x₀ d x₀ = w := by
  simp only [arrMove, Nat.sub_self, List.take_zero, List.nil_append, List.take_append_drop]

@[fsym_arith] theorem length_arrMove {w : List α} {x₀ d x : Nat} (hd : d ≤ x₀) (h0 : x₀ ≤ x)
    (h : x ≤ w.length) : (arrMove w x₀ d x).length = w.length := by
  simp only [arrMove, List.length_append, List.length_take, List.length_drop]
  omega

/-- The cells from `x - d` on are `w`'s. -/
theorem getElem_arrMove {w : List α} {x₀ d x j : Nat} (hd : d ≤ x₀) (h0 : x₀ ≤ x)
    (h : x ≤ w.length) (hj : x - d ≤ j) (hl : j < (arrMove w x₀ d x).length) :
    (arrMove w x₀ d x)[j] = w[j]'(by rw [length_arrMove hd h0 h] at hl; exact hl) := by
  have hm : (w.take (x₀ - d) ++ (w.drop x₀).take (x - x₀)).length ≤ j := by
    simp only [List.length_append, List.length_take, List.length_drop]; omega
  simp only [arrMove, ← List.append_assoc]
  rw [List.getElem_append_right hm, List.getElem_drop]
  congr 1
  simp only [List.length_append, List.length_take, List.length_drop]
  omega

/-- **One move**: the item `x` written to the cell `x - d`. -/
theorem arrMove_step {w : List α} {x₀ d x : Nat} (hd : d ≤ x₀) (h0 : x₀ ≤ x) (h : x < w.length) :
    (arrMove w x₀ d x).set (x - d) w[x] = arrMove w x₀ d (x + 1) := by
  have hl : (w.take (x₀ - d) ++ (w.drop x₀).take (x - x₀)).length = x - d := by
    simp only [List.length_append, List.length_take, List.length_drop]; omega
  have hd' : w.drop (x - d) = w[x - d] :: w.drop (x + 1 - d) := by
    rw [List.drop_eq_getElem_cons (by omega)]
    congr 2
    omega
  have ht : (w.drop x₀).take (x + 1 - x₀) = (w.drop x₀).take (x - x₀) ++ [w[x]] := by
    have h' : x - x₀ < (w.drop x₀).length := by simp only [List.length_drop]; omega
    have e := List.take_append_getElem h'
    rw [show x - x₀ + 1 = x + 1 - x₀ by omega] at e
    rw [← e, List.getElem_drop]
    congr 3
    omega
  simp only [arrMove, ← List.append_assoc]
  rw [hd', List.set_append_right _ _ (by omega), hl, Nat.sub_self, List.set_cons_zero, ht]
  simp only [List.append_assoc, List.singleton_append]

/-- **After the moves up to `n`**, the first `n - d` cells: the cells before `x₀ - d` and the
items `x₀ … n - 1`. -/
theorem take_arrMove {w : List α} {x₀ d n : Nat} (hd : d ≤ x₀) (h0 : x₀ ≤ n) (h : n ≤ w.length) :
    (arrMove w x₀ d n).take (n - d) = w.take (x₀ - d) ++ (w.drop x₀).take (n - x₀) := by
  have hl : (w.take (x₀ - d) ++ (w.drop x₀).take (n - x₀)).length = n - d := by
    simp only [List.length_append, List.length_take, List.length_drop]; omega
  simp only [arrMove, ← List.append_assoc]
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

/-- **After the moves from `d` up to `n`** (a loop from the first item that can move), the first
`n - d` cells are the first `n` items without the first `d`. -/
theorem take_arrMove_entry {w : List α} {d n : Nat} (hd : d ≤ n) (h : n ≤ w.length) :
    (arrMove w d d n).take (n - d) = (w.take n).drop d := by
  rw [take_arrMove (Nat.le_refl d) hd h, Nat.sub_self, List.take_zero, List.nil_append,
    List.drop_take]

/-- **A move as an equation**: the store of the item read at `i'` (the counter `x`) to the cell
`j` (`x - d`) gives the array after the next move, at the counter's next value `j'` (`x + 1`). -/
theorem arrMove_set_eq {w : List α} {x₀ d x i' j j' : Nat}
    (hl : i' < (arrMove w x₀ d x).length) (hd : d ≤ x₀) (h0 : x₀ ≤ x) (h : x < w.length)
    (hi' : i' = x) (hj : j + d = x) (hj' : j' = x + 1) :
    (arrMove w x₀ d x).set j (arrMove w x₀ d x)[i'] = arrMove w x₀ d j' := by
  subst hi' hj'
  obtain rfl : j = i' - d := by omega
  rw [getElem_arrMove hd h0 (by omega) (by omega) hl, arrMove_step hd h0 h]

/-- **A move as an update** of the array at a repetition: the store of the item read at `i'`
(the counter `x`) to the cell `j` (`x - d`) gives the array after the next move, at the counter's
next value `j'` (`x + 1`). A caller's update of `fsym` until P09-E5 registers it. -/
theorem arrMove_upd [Enc α] {p : Ptr} {w : List α} {x₀ d x i' j j' : Nat}
    (hl : i' < (arrMove w x₀ d x).length) (hd : d ≤ x₀) (h0 : x₀ ≤ x) (h : x < w.length)
    (hi' : i' = x) (hj : j + d = x) (hj' : j' = x + 1) :
    EUpd (up (arr p ((arrMove w x₀ d x).set j (arrMove w x₀ d x)[i'])))
      (up (arr p (arrMove w x₀ d j'))) :=
  EUpd.of_imp fun _ hp => by
    subst hi' hj'
    obtain rfl : j = i' - d := by omega
    rw [getElem_arrMove hd h0 (by omega) (by omega) hl, arrMove_step hd h0 h] at hp
    exact hp

/-- **The exit as an update**: the counter `x` is the exit value `n`. A caller's update of `fsym`
until P09-E5 registers it. -/
theorem arrMove_exit_upd [Enc α] {p : Ptr} {w : List α} {x₀ d x n : Nat} (h : x = n) :
    EUpd (up (arr p (arrMove w x₀ d x))) (up (arr p (arrMove w x₀ d n))) :=
  EUpd.of_imp fun _ hp => h ▸ hp

end Zig.Full
