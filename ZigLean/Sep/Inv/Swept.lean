import ZigLean.Sep.Fsym.AutoAttr
import ZigLean.Sep.Core.Extent

/-!
# The items that a counted loop has handled, and the ones it has not (P09)

A counted loop over `n` items runs an inner loop or calls on item `i` and turns `B i` ("before")
into `A i` ("after"). Its invariant is `swept A B n i`: `A` of the items below the index, `B` from
it on, for any `n` and any two families of assertions.

The item at the index stands apart from the later ones, behind the loop's own test `i < n`: the
body finds the atoms of `B i` in its state, and no proof splits the index into its values.

A family names an item of a vector as `itemOf v i h` with the bound that `inBounds` gives, so that `swept` evaluates to the items' own assertions at the loop's entry (index `0`) and `sweptAll` to
those after it.
-/

namespace Zig

open FAssn

/-- The assertions `P i ⋆ P (i + 1) ⋆ …` of `k` items. -/
def each (P : Nat → FAssn) : Nat → Nat → FAssn
  | _, 0 => FAssn.emp
  | i, k + 1 => P i ⋆ each P (i + 1) k

/-- The number of the `n` items below `i`. An `@[fsym_atom]`: the key of the updates below, which
read `n` off the state with it. -/
@[fsym_atom] def itemsTo (_n i : Nat) : Nat := i

/-- The number of items of `n` from `i` on. An `@[fsym_atom]`, as `itemsTo`. -/
@[fsym_atom] def itemsFrom (n i : Nat) : Nat := n - i

/-- Item `i` is one of `n`, as a value: a Boolean test, which evaluates at a loop's entry. -/
abbrev Below (i n : Nat) : Type := PLift (Nat.ble (i + 1) n = true)

theorem Below.lt {i n : Nat} (h : Below i n) : i < n := Nat.le_of_ble_eq_true h.down

/-- The bound `h` is found. An entailment names the value of an existential by a fact about it;
an assertion mentions a bound only inside the proof of an index, which determines nothing. -/
def Found {p : Prop} (_ : PLift p) : Prop := True

/-- A test that evaluates is found by its evaluation. -/
@[fsym] theorem Found.rfl {α : Type} {a : α} : Found (⟨Eq.refl a⟩ : PLift (a = a)) := trivial

/-- `P` of item `i`, one of `n`: `P` takes the bound, so that it can name the item `itemOf v i h`. -/
def inBounds (n i : Nat) (P : i < n → FAssn) : FAssn :=
  FAssn.ex fun h : Below i n => ⟪Found h⟫ ⋆ P h.lt

/-- Item `i` of the vector `v`, as an item assertion names it. The program's `v[i]` is it at every
index: where `v` is a literal the program's normal form reads the literal's list (`[a, b][i]`), and
the solver's simp set makes the two one. -/
def itemOf {α : Type} {n : Nat} (v : Vector α n) (i : Nat) (h : i < n) : α := v[i]

@[fsym_arith] theorem itemOf_eq {α : Type} {n : Nat} (v : Vector α n) (i : Nat) (h : i < n) :
    itemOf v i h = v[i] := rfl

/-- **The state of a counted loop at index `i`**: `A` of the items below `i`, `B` from `i` on. -/
def swept (A B : Nat → FAssn) (n i : Nat) : FAssn :=
  each A 0 (itemsTo n i) ⋆
    (if i < n then B i ⋆ each B (i + 1) (itemsFrom n (i + 1)) else FAssn.emp)

/-- All `n` items handled: the loop's exit. -/
def sweptAll (A : Nat → FAssn) (n : Nat) : FAssn := each A 0 n

/-- What the handled items are weakens from `A` to `A'`. -/
def Weakens (A A' : Nat → FAssn) : Prop := ∀ i, EUpd (A i) (A' i)

@[fsym] theorem Weakens.refl {A : Nat → FAssn} : Weakens A A := fun _ => EUpd.of_imp fun _ h => h

theorem each_mono {A A' : Nat → FAssn} (h : Weakens A A') :
    ∀ k i, EUpd (each A i k) (each A' i k)
  | 0, _ => EUpd.of_imp fun _ h => h
  | k + 1, i => (h i).frame.trans (each_mono h k (i + 1)).frameL

theorem each_snoc {A : Nat → FAssn} : ∀ k i, (each A i k ⋆ A (i + k)) = each A i (k + 1)
  | 0, i => (sep_comm_eq _ _).trans rfl
  | k + 1, i => by
    have h := each_snoc (A := A) k (i + 1)
    rw [Nat.add_right_comm, Nat.add_assoc] at h
    show ((A i ⋆ each A (i + 1) k) ⋆ A (i + (k + 1))) = (A i ⋆ each A (i + 1) (k + 1))
    rw [sep_assoc_eq, h]

/-- **Item `i` is handled**: what the body made of it joins the handled ones, which may weaken
with it (a result flag that goes from true to false), and the next item comes apart. -/
@[fsym_upd] theorem swept_next {A A' B : Nat → FAssn} {n i j : Nat} (hi : i < n)
    (hw : Weakens A A') (hj : j = i + 1) :
    EUpd (each A 0 (itemsTo n i) ⋆ (A' i ⋆ each B (i + 1) (itemsFrom n (i + 1))))
      (swept A' B n j) := by
  subst hj
  have e : (each A' 0 i ⋆ A' i) = each A' 0 (i + 1) := by
    have h := each_snoc (A := A') i 0
    rwa [Nat.zero_add] at h
  refine EUpd.trans (each_mono hw i 0).frame ?_
  show EUpd _ (each A' 0 (i + 1) ⋆ _)
  rw [← sep_assoc_eq, e]
  refine EUpd.frameL ?_
  split
  · rename_i h
    obtain ⟨k, hk⟩ : ∃ k, n - (i + 1) = k + 1 := ⟨n - (i + 1) - 1, by omega⟩
    have hk' : n - (i + 1 + 1) = k := by omega
    show EUpd (each B (i + 1) (n - (i + 1))) (_ ⋆ each B (i + 1 + 1) (n - (i + 1 + 1)))
    rw [hk, hk']
    exact EUpd.of_imp fun _ h => h
  · have hk : n - (i + 1) = 0 := by omega
    show EUpd (each B (i + 1) (n - (i + 1))) _
    rw [hk]
    exact EUpd.of_imp fun _ h => h

/-- **The index has passed the last item.** -/
@[fsym_upd] theorem swept_all {A : Nat → FAssn} {n i : Nat} (hi : n ≤ i) (hn : i ≤ n) :
    EUpd (each A 0 (itemsTo n i)) (sweptAll A n) := by
  obtain rfl : i = n := Nat.le_antisymm hn hi
  exact EUpd.of_imp fun _ h => h

end Zig
