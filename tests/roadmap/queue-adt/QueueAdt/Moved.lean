/-!
# The cells of a shifting array at `push` and `pop` (pure; no memory)

`Shift` of `tests/roadmap/queue-adt/queue.zig` holds its `len` items in the first `len` cells,
front first. The cells after `pop`'s moves are the library's `Zig.Full.arrMove items 1 1 len`
(`ZigLean/Sep/Full/ArrMove.lean`); these are the list facts of the representation's updates:

* `take_eq_cons`: the items of a full prefix are the front and the rest (`pop`);
* `take_set_succ`: a `push` writes the cell after the items.
-/

namespace QueueAdt

variable {α : Type}

/-- The items of a full prefix: the front and the rest. -/
theorem take_eq_cons {items : List α} {n : Nat} (h1 : 1 ≤ n) (h : n ≤ items.length) :
    items.take n = items[0] :: (items.take n).tail := by
  cases items with
  | nil => simp at h; omega
  | cons a as =>
    cases n with
    | zero => omega
    | succ n => simp

/-- **A write to the cell after the first `n`** appends the item. -/
theorem take_set_succ {items : List α} {n : Nat} (v : α) (h : n < items.length) :
    (items.set n v).take (n + 1) = items.take n ++ [v] := by
  induction items generalizing n with
  | nil => simp at h
  | cons a as ih =>
    cases n with
    | zero => simp
    | succ n =>
      simp only [List.set_cons_succ, List.take_succ_cons, List.cons_append]
      rw [ih (by simp only [List.length_cons] at h; omega)]

end QueueAdt
