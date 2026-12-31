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

/-- Two reads of one list at equal places: a step names its item by the counter (`xs[u]!`), the program reads it at a
pointer's distance from the first one. -/
@[fsym_arith] theorem getElem_eq_getElem_list {xs : List α} {j k : Nat} {hj : j < xs.length} {hk : k < xs.length}
    (e : j = k) : (xs[j] = xs[k]) = True := by
  subst e; exact eq_self _

/-- Steps that agree on the counter's values fold to the same value. -/
theorem foldUp_congr {f g : Nat → α → α} {lo hi : Nat} {a : α} (h : ∀ u x, lo ≤ u → u < hi → f u x = g u x) :
    foldUp f lo hi a = foldUp g lo hi a := by
  induction hi with
  | zero => rw [foldUp_of_le (Nat.zero_le _), foldUp_of_le (Nat.zero_le _)]
  | succ hi ih =>
    by_cases hl : lo ≤ hi
    · rw [foldUp_succ hl, foldUp_succ hl, ih fun u x h1 h2 => h u x h1 (Nat.lt_succ_of_lt h2),
        h _ _ hl (Nat.lt_succ_self hi)]
    · rw [foldUp_of_le (by omega), foldUp_of_le (by omega)]

/-- **Two values, one of them computed from both**: the fold of the pair is the one's fold, and the other's fold by steps
that read the first at its fold so far. -/
theorem foldUp_pair {β : Type} {f : Nat → α → α} {g : Nat → α → β → β} {lo hi : Nat} {a : α} {b : β} :
    foldUp (fun u p => (f u p.1, g u p.1 p.2)) lo hi (a, b) =
      (foldUp f lo hi a, foldUp (fun u y => g u (foldUp f lo u a) y) lo hi b) := by
  induction hi with
  | zero => simp only [foldUp_of_le (Nat.zero_le lo)]
  | succ hi ih =>
    by_cases hl : lo ≤ hi
    · simp only [foldUp_succ hl, ih]
    · simp only [foldUp_of_le (Nat.lt_of_not_le hl)]

/-- A step that reads only the item at the counter: the fold of the items passed. -/
theorem foldUp_take {β : Type} [Inhabited β] (g : α → β → α) (xs : List β) (a : α) {n : Nat} (hn : n ≤ xs.length) :
    foldUp (fun u y => g y xs[u]!) 0 n a = (xs.take n).foldl g a := by
  induction n with
  | zero => rw [foldUp_of_le (Nat.le_refl 0)]; rfl
  | succ n ih =>
    rw [foldUp_succ (Nat.zero_le n), ih (Nat.le_of_succ_le hn), getElem!_pos xs n hn,
      List.take_succ_eq_append_getElem hn, List.foldl_append]
    rfl

/-- **The exit of a loop that folds all items of a list**: the value is the list's fold by the client's own function `g`,
whose step the program's is (`hf`). -/
theorem Folded.foldl {β : Type} [Inhabited β] {f : Nat → α → α} {g : α → β → α} {xs : List β} {lo n : Nat} {a b : α}
    (h : Folded f lo a n b) (hf : ∀ u x, f u x = g x xs[u]!) (hlo : lo = 0) (hn : n = xs.length) :
    b = xs.foldl g a := by
  rw [folded_iff] at h
  subst hlo hn h
  rw [foldUp_congr fun u x _ _ => hf u x, foldUp_take g xs a (Nat.le_refl _), List.take_length]

/-- **The exit of a loop that computes a recursive function `F` of the number of iterations**: the step takes `F u` to
`F (u + 1)`. -/
theorem Folded.eq_rec {f : Nat → α → α} {F : Nat → α} {lo n : Nat} {a b : α} (h : Folded f lo a n b) (hlo : lo = 0)
    (h0 : a = F 0) (hs : ∀ u, F (u + 1) = f u (F u)) : b = F n := by
  rw [folded_iff] at h
  subst hlo h0 h
  induction n with
  | zero => exact foldUp_of_le (Nat.le_refl 0)
  | succ n ih => rw [foldUp_succ (Nat.zero_le n), ih, hs]

/-- `foldUp_take` over all items of an array. -/
theorem foldUp_items {β : Type} [Inhabited β] (g : α → β → α) (xs : Array β) (a : α) :
    foldUp (fun u y => g y xs[u]!) 0 xs.size a = xs.foldl g a := by
  have h := foldUp_take g xs.toList a (n := xs.size) (by simp)
  rw [List.take_of_length_le (by simp), Array.foldl_toList] at h
  rw [← h]
  exact foldUp_congr fun u x _ hu => by rw [getElem!_pos xs u hu, getElem!_pos xs.toList u (by simpa using hu)]; simp

end Zig
