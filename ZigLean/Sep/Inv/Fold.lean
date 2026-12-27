import ZigLean.Sep.Fsym.AutoAttr

/-!
# A local that a loop folds (the fold of a counted loop, P09)

A counted loop may move a local by a value of the local itself, of the counter and of the items at
it: `s += xs[i] * ys[i]` over floats, `h = (h ^ xs[i]) *% p`. The local after the loop is then the
fold of that step over the counter's values. `foldUp f lo hi a` is this fold, for every type of the
local and every step `f u x` (`u` the counter's value, `x` the local's).

A loop's invariant states it as the relation `Folded f lo a₀ hi a`: `a` is `a₀` after the steps
`lo ≤ u < hi`. The relation is opaque to the walks, which prove it by two rules: at the loop's entry
no step has run (`Folded.start`), and one iteration appends one step (`Folded.step`: the counter goes
up by 1 and the local's new value is `f i a`, up to arithmetic). A client's arithmetic reads the
relation at the exit as the equation `a = foldUp f lo hi a₀` (`folded_iff`). Nothing is reassociated,
so this holds for floats too.
-/

namespace Zig

variable {α : Type}

/-- The value `a` after the steps `f lo`, `f (lo + 1)`, …, `f (hi - 1)`, in this order. -/
def foldUp (f : Nat → α → α) (lo hi : Nat) (a : α) : α :=
  (List.range' lo (hi - lo)).foldl (fun x u => f u x) a

/-- No step between equal bounds. -/
@[fsym_arith] theorem foldUp_of_le {f : Nat → α → α} {lo hi : Nat} {a : α} (h : hi ≤ lo) :
    foldUp f lo hi a = a := by
  simp [foldUp, Nat.sub_eq_zero_of_le h]

/-- The step at the end of the range. -/
theorem foldUp_succ {f : Nat → α → α} {lo hi : Nat} {a : α} (h : lo ≤ hi) :
    foldUp f lo (hi + 1) a = f hi (foldUp f lo hi a) := by
  rw [foldUp, Nat.succ_sub h, List.range'_concat, List.foldl_append, foldUp]
  simp [Nat.add_sub_cancel' h]

/-- `a` is `a₀` after the steps `f u`, `lo ≤ u < hi`, in ascending order. -/
@[irreducible] def Folded (f : Nat → α → α) (lo : Nat) (a₀ : α) (hi : Nat) (a : α) : Prop :=
  a = foldUp f lo hi a₀

@[fsym_arith] theorem folded_iff {f : Nat → α → α} {lo hi : Nat} {a₀ a : α} :
    Folded f lo a₀ hi a = (a = foldUp f lo hi a₀) := by
  unfold Folded; rfl

/-- **The entry**: no step has run. -/
@[fsym] theorem Folded.start {f : Nat → α → α} {lo hi : Nat} {a : α} (h : hi = lo) :
    Folded f lo a hi a := by
  rw [folded_iff, foldUp_of_le (Nat.le_of_eq h)]

/-- **One iteration**: the counter goes up by 1, and the local takes the step's value. -/
@[fsym] theorem Folded.step {f : Nat → α → α} {lo i j : Nat} {a₀ a b : α}
    (h : Folded f lo a₀ i a) (hl : lo ≤ i) (hj : j = i + 1) (hb : b = f i a) :
    Folded f lo a₀ j b := by
  rw [folded_iff] at *
  subst h hj hb
  exact (foldUp_succ hl).symm

/-- An item by a total index inside the array: the item that the program read. -/
@[fsym_arith] theorem getElem!_eq_item [Inhabited α] {xs : Array α} {k : Nat} (h : k < xs.size) :
    xs[k]! = xs[k] :=
  getElem!_pos xs k h

/-- `getElem!_eq_item` for a list (the items that an owned slice holds). -/
@[fsym_arith] theorem getElem!_eq_item_list [Inhabited α] {xs : List α} {k : Nat} (h : k < xs.length) :
    xs[k]! = xs[k] :=
  getElem!_pos xs k h

/-- A step that reads only the item at the counter, over all items: the fold of the array. -/
theorem foldUp_items {β : Type} [Inhabited β] (g : α → β → α) (xs : Array β) (a : α) :
    foldUp (fun u y => g y xs[u]!) 0 xs.size a = xs.foldl g a := by
  have key : ∀ n, n ≤ xs.size →
      foldUp (fun u y => g y xs[u]!) 0 n a = (xs.toList.take n).foldl g a := by
    intro n
    induction n with
    | zero => intro _; rw [foldUp_of_le (Nat.le_refl 0)]; rfl
    | succ n ih =>
      intro hn
      rw [foldUp_succ (Nat.zero_le n), ih (by omega), getElem!_pos xs n hn,
        List.take_succ_eq_append_getElem (by simpa using Nat.lt_of_succ_le hn), List.foldl_append]
      simp
  rw [key _ (Nat.le_refl _), List.take_of_length_le (by simp), Array.foldl_toList]

end Zig
