import ZigLean.Sep.Fsym.AutoAttr
import ZigLean.Sep.Core.Extent

/-!
# The items that a counted loop has handled, and the ones it has not (P09)

A counted loop over `n` items runs an inner loop or calls on item `i` and turns `B i` ("before")
into `A i` ("after"). Its invariant is `swept A B i`: `A` of the items below the index, `B` from
it on, for any `n` and any two families of assertions about the items `i < n`.

The item at the index stands apart from the later ones, behind the loop's own test `i < n`: the
body finds the atoms of `B i` in its state, and no proof splits the index into its values.

A family names an item of a vector as `itemOf v i h`, so that `swept` evaluates to the items' own
assertions at the loop's entry (index `0`) and `sweptAll` to those after it. `A` takes the bound
`h : i < n`, which `sweptAll` has. `B` names it itself (`inBounds`): the body opens the item at the
index, whose bound is the loop's test.

Where the body handles an item in several ways, or what it leaves depends on a local (a result flag),
the two families come from a specification of one item, `ItemSpec`: what an item is before, what it is
after at a value of the flag, and which changes of the flag only weaken that.
-/

namespace Zig

open FAssn

variable {n : Nat}

/-- `P` of the first `k` of `n` items. -/
def firstItems (P : (i : Nat) → i < n → FAssn) : (k : Nat) → k ≤ n → FAssn
  | 0, _ => FAssn.emp
  | k + 1, h => firstItems P k (Nat.le_of_succ_le h) ⋆ P k h

/-- `P` of the `k` items from `i` on. -/
def nextItems (P : Nat → FAssn) : (i k : Nat) → FAssn
  | _, 0 => FAssn.emp
  | i, k + 1 => P i ⋆ nextItems P (i + 1) k

/-- The number of `n` items from `i` on. An `@[fsym_atom]`: the key of the updates below, which
read `n` and `i` off the state with it. -/
@[fsym_atom] def itemsFrom (n i : Nat) : Nat := n - i

/-- The number of the `n` items below `i`. An `@[fsym_atom]`, as `itemsFrom`. -/
@[fsym_atom] def itemsTo (n i : Nat) : Nat := n - (n - i)

theorem itemsTo_le (n i : Nat) : itemsTo n i ≤ n := Nat.sub_le ..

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

/-- A ghost value of an item: what the item holds, which the program does not name. An item's own
value is `(itemOf vs i h).val`, a projection: at a literal index it evaluates to the item's ghost,
also where that is still unknown (a loop's entry, which reads it off the state). -/
structure ItemGhost (α : Type) where
  val : α

/-- **The state of a counted loop at index `i`**: `A` of the items below `i`, `B` from `i` on. -/
def swept (A : (i : Nat) → i < n → FAssn) (B : Nat → FAssn) (i : Nat) : FAssn :=
  firstItems A (itemsTo n i) (itemsTo_le n i) ⋆
    (if i < n then B i ⋆ nextItems B (i + 1) (itemsFrom n (i + 1)) else FAssn.emp)

/-- All `n` items handled: the loop's exit. -/
def sweptAll (A : (i : Nat) → i < n → FAssn) : FAssn := firstItems A n (Nat.le_refl n)

/-- What the handled items are weakens from `A` to `A'`. -/
def Weakens (A A' : (i : Nat) → i < n → FAssn) : Prop := ∀ i h, EUpd (A i h) (A' i h)

@[fsym] theorem Weakens.refl {A : (i : Nat) → i < n → FAssn} : Weakens A A :=
  fun _ _ => EUpd.of_imp fun _ h => h

theorem firstItems_mono {A A' : (i : Nat) → i < n → FAssn} (h : Weakens A A') :
    ∀ k hk, EUpd (firstItems A k hk) (firstItems A' k hk)
  | 0, _ => EUpd.of_imp fun _ h => h
  | k + 1, hk => (firstItems_mono h k _).frame.trans (h k hk).frameL

theorem firstItems_congr {P : (i : Nat) → i < n → FAssn} {k k' : Nat} {hk : k ≤ n} {hk' : k' ≤ n}
    (e : k = k') : firstItems P k hk = firstItems P k' hk' := by subst e; rfl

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
@[fsym_upd] theorem swept_next {A A' : (i : Nat) → i < n → FAssn} {B : Nat → FAssn} {i j : Nat}
    (hi : i < n) (hw : Weakens A A') (hj : j = i + 1) :
    EUpd (firstItems A (itemsTo n i) (itemsTo_le n i) ⋆
        (inBounds n i (A' i) ⋆ nextItems B (i + 1) (itemsFrom n (i + 1))))
      (swept A' B j) := by
  subst hj
  have e : (firstItems A' (itemsTo n i) (itemsTo_le n i) ⋆ A' i hi) =
      firstItems A' (itemsTo n (i + 1)) (itemsTo_le n (i + 1)) := by
    rw [firstItems_congr (k' := i) (hk' := Nat.le_of_lt hi) (by show n - (n - i) = i; omega),
      firstItems_congr (k := itemsTo n (i + 1)) (k' := i + 1) (hk' := hi)
        (by show n - (n - (i + 1)) = i + 1; omega)]
    rfl
  have here : ∀ r, inBounds n i (A' i) r → A' i hi r := fun _ ⟨_, h⟩ => (sep_lift.mp h).2
  refine EUpd.trans (firstItems_mono hw _ _).frame ?_
  refine EUpd.trans (EUpd.of_imp fun _ => sep_mono_right fun _ => sep_mono_left here) ?_
  rw [← sep_assoc_eq, e]
  exact (nextItems_from (i + 1)).frameL

/-- **The index has passed the last item.** -/
@[fsym_upd] theorem swept_all {A : (i : Nat) → i < n → FAssn} {i : Nat} (hi : n ≤ i) :
    EUpd (firstItems A (itemsTo n i) (itemsTo_le n i)) (sweptAll A) := by
  rw [firstItems_congr (k' := n) (hk' := Nat.le_refl n) (by show n - (n - i) = n; omega)]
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

/-- The handled items at the flag `f`: item `i` is `item i h`, its ghost value `gs[i]`. (A generated
invariant writes the items to come out, `inBounds n i fun h => S.before …` with its definitions unfolded:
the item at the index is opened behind the loop's test, ledger #state-if-under-ex.) -/
def done (f : φ) (item : (i : Nat) → i < n → α) (gs : Vector (ItemGhost γ) n) (i : Nat) (h : i < n) : FAssn :=
  S.after f (item i h) (itemOf gs i h).val

/-- The handled items stand a change of the flag that the specification allows. -/
@[fsym] theorem done_weakens {S : ItemSpec φ α γ} {f f' : φ} {item : (i : Nat) → i < n → α}
    {gs : Vector (ItemGhost γ) n} (h : S.weaker f f') : Weakens (S.done f item gs) (S.done f' item gs) :=
  fun _ _ => S.weakens h _ _

/-- So do they a flag that keeps its value (a fact of the walk: an inner loop's contract says it). -/
@[fsym] theorem done_same {S : ItemSpec φ α γ} {f f' : φ} {item : (i : Nat) → i < n → α}
    {gs : Vector (ItemGhost γ) n} (h : f' = f) : Weakens (S.done f item gs) (S.done f' item gs) := by
  subst h; exact Weakens.refl

end ItemSpec

end Zig
