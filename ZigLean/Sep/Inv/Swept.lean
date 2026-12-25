import ZigLean.Sep.Fsym.AutoAttr
import ZigLean.Sep.Core.Extent

/-!
# The items that a counted loop has handled, and the ones it has not (P09)

A counted loop over `n` items runs an inner loop or calls on item `i` and turns `B i` ("before")
into `A i` ("after"). Its invariant is `swept A B i`: `A` of the items below the index, `B` from
it on, for any `n` and any two families of assertions about the items `i < n`.

The item at the index stands apart from the later ones, behind the loop's own test `i < n`: the
body finds the atoms of `B i` in its state, and no proof splits the index into its values.

A family names item `i` of a vector as `(itemOf v i).val`, for any `i`: at a literal index it
evaluates to the item, so that `swept` is the items' own assertions at the loop's entry (index `0`) and
`sweptAll` those after it; at the loop's index it is the program's `v[i]` by the loop's test
(`itemOf_val`).

Where the body handles an item in several ways, or what it leaves depends on a local (a result flag),
the two families come from a specification of one item, `ItemSpec`: what an item is before, what it is
after at a value of the flag, and which changes of the flag only weaken that.
-/

namespace Zig

open FAssn

/-- `P` of the first `k` items. -/
def firstItems (P : Nat → FAssn) : Nat → FAssn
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

theorem itemsTo_of_le {n i : Nat} (h : i ≤ n) : itemsTo n i = i := by
  show n - (n - i) = i
  omega

/-- An item of a vector, as a value of its own (`itemOf`). -/
structure Item (α : Type) where
  val : α

/-- The item at `i` of a list, its last one for a larger `i`. By the list's cases, so that it is a
constructor only where the list and the index are literals. -/
def pickItem {α : Type} : (l : List α) → l ≠ [] → Nat → Item α
  | a :: _, _, 0 => ⟨a⟩
  | [a], _, _ + 1 => ⟨a⟩
  | _ :: b :: l, _, i + 1 => pickItem (b :: l) (List.cons_ne_nil b l) i

theorem pickItem_val {α : Type} :
    ∀ (l : List α) (hl : l ≠ []) (i : Nat) (h : i < l.length), (pickItem l hl i).val = l[i]
  | _ :: _, _, 0, _ => rfl
  | [_], _, i + 1, h => absurd h (by simp)
  | _ :: b :: l, _, i + 1, h => pickItem_val (b :: l) _ i (Nat.lt_of_succ_lt_succ h)

/-- Item `i` of the vector `v`, as an item assertion names it: `(itemOf v i).val`, a projection. At a
literal index it evaluates to the literal's item, whatever that is: at a loop's entry `fsym` matches the
items' atoms with the state by it, and a ghost value of an item that is still unknown is read off the
state. It needs no bound, which an assertion could not name but by an existential. -/
def itemOf {α : Type} {m : Nat} (v : Vector α (m + 1)) (i : Nat) : Item α :=
  pickItem v.toList (fun h => by have := congrArg List.length h; simp at this) i

/-- At the loop's index, the item is the program's `v[i]`. -/
@[fsym_arith] theorem itemOf_val {α : Type} {m : Nat} (v : Vector α (m + 1)) (i : Nat) (h : i < m + 1) :
    (itemOf v i).val = v[i] :=
  (pickItem_val v.toList _ i (by simpa using h)).trans (by simp)

/-- Item `i` is one of `n`, as a value: a Boolean test, which evaluates at a loop's entry. -/
abbrev Below (i n : Nat) : Type := PLift (Nat.ble (i + 1) n = true)

theorem Below.lt {i n : Nat} (h : Below i n) : i < n := Nat.le_of_ble_eq_true h.down

/-- The bound `h` is found. An entailment names the value of an existential by a fact about it;
an assertion mentions a bound only inside the proof of an index, which determines nothing. -/
def Found {p : Prop} (_ : PLift p) : Prop := True

/-- A test that evaluates is found by its evaluation. -/
@[fsym] theorem Found.rfl {α : Type} {a : α} : Found (⟨Eq.refl a⟩ : PLift (a = a)) := trivial

/-- `P` of item `i`, one of `n`, with the bound: `P` can state that the item is the program's,
`some (itemOf v i).val = some v[i]`. `fsym` compares numbers and pointers by `itemOf_val`; it compares
values of another type (a list's head) by an equation of the context, which this one gives by injection. At
a loop's entry it is proved by evaluation. -/
def inBounds (n i : Nat) (P : i < n → FAssn) : FAssn :=
  FAssn.ex fun h : Below i n => ⟪Found h⟫ ⋆ P h.lt

/-- **The state of a counted loop over `n` items at index `i`**: `A` of the items below `i`, `B` from `i`
on. -/
def swept (n : Nat) (A B : Nat → FAssn) (i : Nat) : FAssn :=
  firstItems A (itemsTo n i) ⋆
    (if i < n then B i ⋆ nextItems B (i + 1) (itemsFrom n (i + 1)) else FAssn.emp)

/-- All `n` items handled: the loop's exit. -/
def sweptAll (n : Nat) (A : Nat → FAssn) : FAssn := firstItems A n

/-- What the handled items are weakens from `A` to `A'`. -/
def Weakens (A A' : Nat → FAssn) : Prop := ∀ i, EUpd (A i) (A' i)

@[fsym] theorem Weakens.refl {A : Nat → FAssn} : Weakens A A := fun _ => EUpd.of_imp fun _ h => h

theorem firstItems_mono {A A' : Nat → FAssn} (h : Weakens A A') :
    ∀ k, EUpd (firstItems A k) (firstItems A' k)
  | 0 => EUpd.of_imp fun _ h => h
  | k + 1 => (firstItems_mono h k).frame.trans (h k).frameL

/-- The later items are the next one and the rest. -/
theorem nextItems_from {n : Nat} {B : Nat → FAssn} (i : Nat) :
    EUpd (nextItems B i (itemsFrom n i))
      (if i < n then B i ⋆ nextItems B (i + 1) (itemsFrom n (i + 1)) else FAssn.emp) := by
  refine EUpd.of_imp fun r h => ?_
  split
  · rename_i hi
    rwa [show itemsFrom n i = itemsFrom n (i + 1) + 1 by show n - i = n - (i + 1) + 1; omega] at h
  · rwa [show itemsFrom n i = 0 by show n - i = 0; omega] at h

/-- **Item `i` is handled**: what the body made of it joins the handled ones, which may weaken
with it (a result flag that goes from true to false), and the next item comes apart. -/
@[fsym_upd] theorem swept_next {n : Nat} {A A' B : Nat → FAssn} {i j : Nat}
    (hi : i < n) (hw : Weakens A A') (hj : j = i + 1) :
    EUpd (firstItems A (itemsTo n i) ⋆ (A' i ⋆ nextItems B (i + 1) (itemsFrom n (i + 1))))
      (swept n A' B j) := by
  subst hj
  have e : (firstItems A' (itemsTo n i) ⋆ A' i) = firstItems A' (itemsTo n (i + 1)) := by
    rw [itemsTo_of_le (Nat.le_of_lt hi), itemsTo_of_le hi, firstItems]
  refine EUpd.trans (firstItems_mono hw _).frame ?_
  rw [← sep_assoc_eq, e]
  exact (nextItems_from (i + 1)).frameL

/-- **The index has passed the last item.** -/
@[fsym_upd] theorem swept_all {n : Nat} {A : Nat → FAssn} {i : Nat} (hi : n ≤ i) :
    EUpd (firstItems A (itemsTo n i)) (sweptAll n A) := by
  rw [show itemsTo n i = n by show n - (n - i) = n; omega]
  exact EUpd.of_imp fun _ h => h

/-- **What a loop makes of one item**: a specification for a loop that handles its item in several ways.
`α` is the item (what the body reads at the index), `γ` a ghost value of it, `φ` a local that the items'
postconditions depend on (`Unit`: none), as the result `ok` of a loop that goes on after a failure. The
flag may change from `f` to `f'` in an iteration only if every item handled before stands it: `weaker`,
with its proof. -/
structure ItemSpec (φ α γ : Type) where
  /-- The item `a` before the loop handles it. -/
  before : α → γ → FAssn
  /-- The item `a` once the loop has handled it, at the flag `f`. -/
  after : φ → α → γ → FAssn
  /-- The changes of the flag that an iteration may make. -/
  weaker : φ → φ → Prop
  weakens : ∀ {f f' : φ}, weaker f f' → ∀ a g, EUpd (after f a g) (after f' a g)
  /-- What the loop uses for every item and gives back. -/
  frame : FAssn := FAssn.emp

namespace ItemSpec

variable {φ α γ : Type} {m : Nat} (S : ItemSpec φ α γ)

/-- The handled items at the flag `f`: item `i` is `item i`, its ghost value the one of `gs`. (A generated
invariant writes the items to come out, `S.before` with its definitions unfolded: the item at the index is
opened behind the loop's test, ledger #state-if-under-ex.) -/
def done (f : φ) (item : Nat → α) (gs : Vector γ (m + 1)) (i : Nat) : FAssn :=
  S.after f (item i) (itemOf gs i).val

/-- The handled items stand a change of the flag that the specification allows. -/
@[fsym] theorem done_weakens {S : ItemSpec φ α γ} {f f' : φ} {item : Nat → α} {gs : Vector γ (m + 1)}
    (h : S.weaker f f') : Weakens (S.done f item gs) (S.done f' item gs) :=
  fun _ => S.weakens h _ _

/-- So do they a flag that keeps its value (a fact of the walk: an inner loop's contract says it). -/
@[fsym] theorem done_same {S : ItemSpec φ α γ} {f f' : φ} {item : Nat → α} {gs : Vector γ (m + 1)}
    (h : f' = f) : Weakens (S.done f item gs) (S.done f' item gs) := by
  subst h; exact Weakens.refl

end ItemSpec

end Zig
