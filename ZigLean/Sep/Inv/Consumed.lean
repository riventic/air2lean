import ZigLean.Sep.Inv.ListSeg

/-!
# The nodes that a walk has not consumed yet (P09)

A walk that hands each node of a list to a call that consumes it (a `free`) and keeps nothing of the node
owns, at every iteration, the rest of the list: its items are a suffix of the items at the start. That is
all its invariant says of them (`air2lean-invgen`, the consuming-walk family,
`docs/invariant-synthesis.md`): there is no list of the nodes passed, since nothing in memory says what it
was. A specification reads any sum over the items left off the suffix (`left_sum`).
-/

namespace Zig

variable {V : Type}

/-- At the start of the walk nothing is consumed. -/
@[fsym] theorem left_all {xs : List V} : xs <:+ xs := List.suffix_refl xs

/-- One more node consumed. -/
@[fsym] theorem left_tail {z : V} {zs xs : List V} (h : z :: zs <:+ xs) : zs <:+ xs := (List.suffix_cons z zs).trans h

/-- **A sum over the items left** is at most the sum over all items. -/
theorem left_sum (f : V → Nat) {zs xs : List V} (h : zs <:+ xs) : (zs.map f).sum ≤ (xs.map f).sum := by
  obtain ⟨ys, rfl⟩ := h
  simp only [List.map_append, List.sum_append]; omega

end Zig
