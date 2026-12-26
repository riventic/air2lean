import ZigLean.Sep.Fsym.AutoAttr
import ZigLean.Sep.Core.Extent

/-!
# The items that a counted loop has handled, and the ones it has not (P09)

## The items of a list

The items of a slice are a list `xs`, of any length. `eachItem P xs` is `P` of every one: what a loop over them
takes and what it leaves. At the index the list is `xs = zs ++ ys`, and the invariant is `A` of the handled
items `zs` (`eachItem (handled A) zs`) and `B` of the others `ys`: the loop's test `zs.length < xs.length` takes
the next item off `ys`, `handled_next` puts it with the `zs`, and `handled_all` is the exit. The slice owns the
items themselves (`itemCells`, `ZigLean/Sep/Mem/ItemCells.lean`).

## The items of a vector

A counted loop over `n` items runs an inner loop or calls on item `i` and turns `B i` ("before")
into `A i` ("after"). Its invariant is `swept A B i`: `A` of the items below the index, `B` from
it on, for any `n` and any two families of assertions about the items `i < n`.

The item at the index stands apart from the later ones, behind the loop's own test `i < n`: the
body finds the atoms of `B i` in its state, and no proof splits the index into its values.

A family names an item of a vector as the program does, `v[i]`, and its bound itself (`inBounds`): the
body opens the item at the index, whose bound is the loop's test, and `swept` at the loop's entry
(index `0`) and `sweptAll` after it evaluate to the items' own assertions, whose bounds evaluate.

Where the body handles an item in several ways, or what it leaves depends on a local (a result flag),
the two families come from a specification of one item, `ItemSpec`: what an item is before, what it is
after at a value of the flag, and which changes of the flag only weaken that.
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

theorem inBounds_at {i : Nat} (P : i < n → FAssn) (h : i < n) {r} : inBounds n i P r ↔ P h r :=
  ⟨fun ⟨_, hr⟩ => (sep_lift.mp hr).2, fun hr => ⟨⟨Nat.ble_eq_true_of_le h⟩, sep_lift.mpr ⟨trivial, hr⟩⟩⟩

theorem inBounds_mono {i : Nat} {P P' : i < n → FAssn} (h : i < n) (hp : EUpd (P h) (P' h)) :
    EUpd (inBounds n i P) (inBounds n i P') :=
  (EUpd.of_imp fun _ => (inBounds_at P h).mp).trans (hp.trans (EUpd.of_imp fun _ => (inBounds_at P' h).mpr))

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

variable {φ α γ : Type} (S : ItemSpec φ α γ)

/-- The handled items at the flag `f`: item `i` is `item i h`, its ghost value the one of `gs`. (A generated
invariant writes the items to come out, `S.before` with its definitions unfolded: the item at the index is
opened behind the loop's test, ledger #state-if-under-ex.) -/
def done (f : φ) (item : (i : Nat) → i < n → α) (gs : Vector (ItemGhost γ) n) (i : Nat) : FAssn :=
  inBounds n i fun h => S.after f (item i h) gs[i].val

/-- The handled items stand a change of the flag that the specification allows. -/
@[fsym] theorem done_weakens {S : ItemSpec φ α γ} {f f' : φ} {item : (i : Nat) → i < n → α}
    {gs : Vector (ItemGhost γ) n} (h : S.weaker f f') : Weakens n (S.done f item gs) (S.done f' item gs) :=
  fun _ hi => inBounds_mono hi (S.weakens h _ _)

/-- So do they a flag that keeps its value (a fact of the walk: an inner loop's contract says it). -/
@[fsym] theorem done_same {S : ItemSpec φ α γ} {f f' : φ} {item : (i : Nat) → i < n → α}
    {gs : Vector (ItemGhost γ) n} (h : f' = f) : Weakens n (S.done f item gs) (S.done f' item gs) := by
  subst h; exact Weakens.refl

end ItemSpec

/-! ## The items of a list -/

section List

variable {α : Type} {P : α → FAssn} {xs : List α} {x : α}

/-- `P` of every item of the list. -/
def eachItem (P : α → FAssn) : List α → FAssn
  | [] => FAssn.emp
  | x :: xs => P x ⋆ eachItem P xs

/-- What a loop leaves of an item that it has handled: `P`. An `@[fsym_atom]`, the key of the updates below. -/
@[fsym_atom] def handled (P : α → FAssn) : α → FAssn := P

theorem eachItem_append : ∀ (xs ys : List α), eachItem P (xs ++ ys) = (eachItem P xs ⋆ eachItem P ys)
  | [], _ => funext fun _ => propext
    ⟨fun h => sep_comm (sep_emp.mpr h), fun h => sep_emp.mp (sep_comm h)⟩
  | x :: xs, ys => by simp only [List.cons_append, eachItem, eachItem_append xs ys, sep_assoc_eq]

/-- **The next item is handled**: it joins the ones before it. -/
@[fsym_upd] theorem handled_next : EUpd (eachItem (handled P) xs ⋆ P x) (eachItem (handled P) (xs ++ [x])) :=
  EUpd.of_imp fun _ h => by
    rw [eachItem_append]
    exact sep_mono_right (fun _ h => sep_emp.mpr h) h

/-- **Every item is handled.** -/
@[fsym_upd] theorem handled_all : EUpd (eachItem (handled P) xs) (eachItem P xs) := EUpd.of_imp fun _ h => h

end List

end Zig
