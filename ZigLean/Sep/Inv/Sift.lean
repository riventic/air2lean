import ZigLean.Sep.Mem.Items
import ZigLean.Sep.Mem.Arr

/-!
# The order of a binary heap, and the loops that repair it (P09)

An array of items is a binary heap by a comparison function `lt` if no item is before its parent, the item at
`(i - 1) / 2`. A program repairs the order after a push by exchanging an item with its parent until it is not before it
(**sift up**), and after a pop by exchanging an item with its least child until no child is before it (**sift down**).

The items are a function `f : Nat → T` of their index: `itemAt T bs` of a region's bytes, some of which may be
undefined, or `listAt xs` of a list. The invariant of a loop is what its exchanges have done, and it holds for any
comparison function and any items:

* `SiftUp lt f₀ i₀ f i`: `f` is `f₀` after exchanges with the parent from `i₀` up to `i`, each of an item that is
  before its parent. `SiftedUp lt f₀ i₀ f` adds the exit: the item is at the root or not before its parent;
* `SiftDown lt n f₀ i₀ f i`: `f` is `f₀` after exchanges with a least child from `i₀` down to `i`, below `n`.
  `SiftedDown lt n f₀ i₀ f` adds the exit: no child below `n` is before the item.

`fsym` proves them by the rules below, one for each way in which a program compares the children. That a heap comes out
needs an order (`WeakOrder lt`) and a heap but for one item before the loop (`HeapUp`, `HeapDown`). These are pure
statements about the values, for a client: `SiftedUp.heap`, `SiftedDown.heap`, and `SiftedUp.perm`, `SiftedDown.perm`
for the items, which are the same ones.
-/

namespace Zig

open FAssn

variable {T : Type}

/-- `lt` compares by a weak order: `lt b a = false` reads "`a` is not after `b`". Two items that are equal in the order
may differ. -/
class WeakOrder (lt : T → T → Bool) : Prop where
  asymm : ∀ {a b}, lt a b = true → lt b a = false
  trans : ∀ {a b c}, lt b a = false → lt c b = false → lt c a = false

theorem WeakOrder.lt_trans {lt : T → T → Bool} [WeakOrder lt] (h1 : lt a b = true) (h2 : lt b c = true) :
    lt a c = true := by
  cases h : lt a c with
  | true => rfl
  | false => rw [trans (asymm h2) h] at h1; cases h1

/-- The order by a number of each item. -/
theorem WeakOrder.of_key {lt : T → T → Bool} (key : T → Nat) (h : ∀ a b, lt a b = decide (key a < key b)) :
    WeakOrder lt where
  asymm h' := by simp only [h, decide_eq_true_eq, decide_eq_false_iff_not] at *; omega
  trans h1 h2 := by simp only [h, decide_eq_false_iff_not] at *; omega

/-- The order of the words, signed or not. -/
instance {w : Nat} {s : Bool} : WeakOrder (Zig.lt (n := w) s) where
  asymm {a b} h := by
    cases s <;> simp [Zig.lt, BitVec.slt, BitVec.ult] at * <;> omega
  trans {a b c} h1 h2 := by
    cases s <;> simp [Zig.lt, BitVec.slt, BitVec.ult] at * <;> omega

/-- The reverse order of the words, of a heap whose first item is a greatest one. -/
instance {w : Nat} {s : Bool} : WeakOrder (Zig.gt (n := w) s) where
  asymm h := WeakOrder.asymm (lt := Zig.lt s) h
  trans h1 h2 := WeakOrder.trans (lt := Zig.lt s) h2 h1

variable {lt : T → T → Bool} {f g f₀ : Nat → T} {n m i j k i₀ : Nat}

/-! ## Heaps -/

/-- The first `n` items are a heap: none is before its parent. -/
structure HeapOrder (lt : T → T → Bool) (f : Nat → T) (n : Nat) : Prop where
  par : ∀ j, 0 < j → j < n → lt (f j) (f ((j - 1) / 2)) = false

/-- A heap but for the item at `i`, which may be before its parent. -/
structure HeapUp (lt : T → T → Bool) (f : Nat → T) (n i : Nat) : Prop where
  par : ∀ j, 0 < j → j < n → j ≠ i → lt (f j) (f ((j - 1) / 2)) = false
  skip : ∀ j, 0 < j → j < n → (j - 1) / 2 = i → 0 < i → lt (f j) (f ((i - 1) / 2)) = false

/-- A heap but for the item at `i`, which may be after its children. -/
structure HeapDown (lt : T → T → Bool) (f : Nat → T) (n i : Nat) : Prop where
  par : ∀ j, 0 < j → j < n → (j - 1) / 2 ≠ i → lt (f j) (f ((j - 1) / 2)) = false
  skip : ∀ j, 0 < j → j < n → (j - 1) / 2 = i → 0 < i → lt (f j) (f ((i - 1) / 2)) = false

/-- The first item of a heap is a least one. -/
theorem HeapOrder.root_le [WeakOrder lt] (h : HeapOrder lt f n) (hi : i < n) : lt (f i) (f 0) = false := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h0 : i = 0
    · subst h0
      cases e : lt (f 0) (f 0) with
      | false => rfl
      | true => exact e.symm.trans (WeakOrder.asymm e)
    · exact WeakOrder.trans (ih ((i - 1) / 2) (by omega) (by omega)) (h.par i (by omega) hi)

/-- An item after the last one of a heap. -/
theorem HeapOrder.push (h : HeapOrder lt f n) (hg : ∀ k, k < n → g k = f k) : HeapUp lt g (n + 1) n where
  par j h0 hj hne := by rw [hg j (by omega), hg _ (by omega)]; exact h.par j h0 (by omega)
  skip j h0 hj hp := by omega

/-- Any item in the place of the first one. -/
theorem HeapOrder.pop (h : HeapOrder lt f m) (hm : n ≤ m) (hg : ∀ k, k < n → k ≠ 0 → g k = f k) : HeapDown lt g n 0 where
  par j h0 hj hp := by rw [hg j hj (by omega), hg _ (by omega) hp]; exact h.par j h0 (by omega)
  skip j h0 hj hp h00 := by omega

/-! ## Exchanges -/

/-- The items `f`, those at `i` and `j` exchanged. -/
def swapAt (f : Nat → T) (i j : Nat) : Nat → T := fun k => if k = i then f j else if k = j then f i else f k

theorem swapAt_left : swapAt f i j i = f j := by simp [swapAt]

theorem swapAt_right : swapAt f i j j = f i := by
  by_cases h : j = i
  · subst h; simp [swapAt]
  · simp [swapAt, h]

theorem swapAt_other (hi : k ≠ i) (hj : k ≠ j) : swapAt f i j k = f k := by simp [swapAt, hi, hj]

theorem perm_swapAt (hi : i < n) (hj : j < n) :
    ((List.range n).map (swapAt f i j)).Perm ((List.range n).map f) := by
  have hi' : i < ((List.range n).map f).length := by simpa using hi
  have hj' : j < ((List.range n).map f).length := by simpa using hj
  have e : (List.range n).map (swapAt f i j) =
      (((List.range n).map f).set i ((List.range n).map f)[j]).set j ((List.range n).map f)[i] := by
    apply List.ext_getElem (by simp)
    intro k h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_set]
    by_cases hkj : j = k
    · subst hkj; simp [swapAt_right]
    · by_cases hki : i = k
      · subst hki; simp [hkj, swapAt_left]
      · simp [hkj, hki, swapAt_other (Ne.symm hki) (Ne.symm hkj)]
  rw [e]
  exact List.set_set_perm hi' hj'

theorem HeapUp.swap [WeakOrder lt] (h : HeapUp lt f n i) (h0 : 0 < i) (hi : i < n)
    (hlt : lt (f i) (f ((i - 1) / 2)) = true) : HeapUp lt (swapAt f i ((i - 1) / 2)) n ((i - 1) / 2) where
  par j hj0 hj hne := by
    by_cases hji : j = i
    · subst hji; rw [swapAt_right, swapAt_left]; exact WeakOrder.asymm hlt
    · rw [swapAt_other hji hne]
      by_cases hp : (j - 1) / 2 = i
      · rw [hp, swapAt_left]; exact h.skip j hj0 hj hp h0
      · have hs := h.par j hj0 hj hji
        by_cases hq : (j - 1) / 2 = (i - 1) / 2
        · rw [hq, swapAt_right]; rw [hq] at hs; exact WeakOrder.trans (WeakOrder.asymm hlt) hs
        · rw [swapAt_other hp hq]; exact hs
  skip j hj0 hj hp hp0 := by
    have h1 := h.par ((i - 1) / 2) hp0 (by omega) (by omega)
    rw [swapAt_other (k := ((i - 1) / 2 - 1) / 2) (by omega) (by omega)]
    by_cases hji : j = i
    · subst hji; rw [swapAt_left]; exact h1
    · rw [swapAt_other hji (by omega)]
      have h2 := h.par j hj0 hj hji
      rw [hp] at h2; exact WeakOrder.trans h1 h2

theorem HeapDown.swap [WeakOrder lt] (h : HeapDown lt f n i) (hm0 : 0 < m) (hm : m < n)
    (hp : (m - 1) / 2 = i) (hlt : lt (f m) (f i) = true)
    (hleast : ∀ j, 0 < j → j < n → (j - 1) / 2 = i → lt (f j) (f m) = false) :
    HeapDown lt (swapAt f i m) n m where
  par j hj0 hj hne := by
    by_cases hjm : j = m
    · subst hjm; rw [hp, swapAt_left, swapAt_right]; exact WeakOrder.asymm hlt
    · by_cases hq : (j - 1) / 2 = i
      · rw [hq, swapAt_left, swapAt_other (by omega) hjm]; exact hleast j hj0 hj hq
      · rw [swapAt_other hq hne]
        have hs := h.par j hj0 hj hq
        by_cases hji : j = i
        · subst hji; rw [swapAt_left]; exact h.skip m hm0 hm hp hj0
        · rw [swapAt_other hji hjm]; exact hs
  skip j hj0 hj hq _ := by
    rw [hp, swapAt_left, swapAt_other (by omega) (by omega)]
    have := h.par j hj0 hj (by omega)
    rw [hq] at this; exact this

/-! ## Sift up -/

/-- The exchanges of a sift up, from the items `f₀` and the place `i₀`. -/
inductive UpPath (lt : T → T → Bool) (f₀ : Nat → T) (i₀ : Nat) : (Nat → T) → Nat → Prop
  | start : UpPath lt f₀ i₀ f₀ i₀
  | swap {f : Nat → T} {i : Nat} (h : UpPath lt f₀ i₀ f i) (h0 : 0 < i) (hlt : lt (f i) (f ((i - 1) / 2)) = true) :
      UpPath lt f₀ i₀ (swapAt f i ((i - 1) / 2)) ((i - 1) / 2)

/-- `f` is `f₀` after exchanges with the parent from `i₀` up to `i`, each of an item before its parent. A structure:
`fsym` keeps the fact folded. -/
structure SiftUp (lt : T → T → Bool) (f₀ : Nat → T) (i₀ : Nat) (f : Nat → T) (i : Nat) : Prop where
  path : UpPath lt f₀ i₀ f i

/-- `SiftUp`, done: the item is at the root or not before its parent. -/
structure SiftedUp (lt : T → T → Bool) (f₀ : Nat → T) (i₀ : Nat) (f : Nat → T) : Prop where
  path : ∃ i, UpPath lt f₀ i₀ f i ∧ (i = 0 ∨ lt (f i) (f ((i - 1) / 2)) = false)

@[fsym] theorem SiftUp.start (hi : i = i₀) : SiftUp lt f₀ i₀ f₀ i := hi ▸ ⟨.start⟩

@[fsym] theorem SiftUp.root (h : SiftUp lt f₀ i₀ f i) (h0 : i = 0) : SiftedUp lt f₀ i₀ f := ⟨i, h.path, .inl h0⟩

theorem SiftUp.stop (h : SiftUp lt f₀ i₀ f i) (hj : j = (i - 1) / 2) (hle : lt (f i) (f j) = false) :
    SiftedUp lt f₀ i₀ f := ⟨i, h.path, .inr (hj ▸ hle)⟩

theorem UpPath.le (h : UpPath lt f₀ i₀ f i) : i ≤ i₀ := by
  induction h with
  | start => exact Nat.le_refl _
  | swap _ _ _ ih => omega

theorem UpPath.heapUp [WeakOrder lt] (h : UpPath lt f₀ i₀ f i) (hi : i₀ < n) (hu : HeapUp lt f₀ n i₀) :
    HeapUp lt f n i := by
  induction h with
  | start => exact hu
  | swap h h0 hlt ih => exact ih.swap h0 (Nat.lt_of_le_of_lt h.le hi) hlt

/-- **After a sift up**: a heap. -/
@[fsym] theorem SiftedUp.heap [WeakOrder lt] (h : SiftedUp lt f₀ i₀ f) (hu : HeapUp lt f₀ n i₀) (hi : i₀ < n) :
    HeapOrder lt f n := by
  obtain ⟨i, h, hd⟩ := h.path
  have hu := h.heapUp hi hu
  refine ⟨fun j h0 hj => ?_⟩
  by_cases hji : j = i
  · subst hji; rcases hd with hd | hd
    · omega
    · exact hd
  · exact hu.par j h0 hj hji

/-- The items after a sift up are those before it. -/
theorem SiftedUp.perm (h : SiftedUp lt f₀ i₀ f) (hi : i₀ < n) :
    ((List.range n).map f).Perm ((List.range n).map f₀) := by
  obtain ⟨i, h, -⟩ := h
  induction h with
  | start => exact .refl _
  | swap h h0 _ ih =>
    have := h.le
    exact (perm_swapAt (by omega) (by omega)).trans ih

/-! ## Sift down -/

/-- The exchanges of a sift down below `n`, from the items `f₀` and the place `i₀`: with a child `m` that is before the
item, where the program's tests say of any other child that it is not before `m`, that `m` is before it, or that it is
not before the item. -/
inductive DownPath (lt : T → T → Bool) (n : Nat) (f₀ : Nat → T) (i₀ : Nat) : (Nat → T) → Nat → Prop
  | start : DownPath lt n f₀ i₀ f₀ i₀
  | swap {f : Nat → T} {i m : Nat} (h : DownPath lt n f₀ i₀ f i) (hm : m < n) (hp : m = 2 * i + 1 ∨ m = 2 * i + 2)
      (hlt : lt (f m) (f i) = true)
      (hleast : ∀ j, j < n → j = 2 * i + 1 ∨ j = 2 * i + 2 → j ≠ m →
        lt (f j) (f m) = false ∨ lt (f m) (f j) = true ∨ lt (f j) (f i) = false) :
      DownPath lt n f₀ i₀ (swapAt f i m) m

/-- `f` is `f₀` after exchanges with a least child from `i₀` down to `i`, below `n`. -/
structure SiftDown (lt : T → T → Bool) (n : Nat) (f₀ : Nat → T) (i₀ : Nat) (f : Nat → T) (i : Nat) : Prop where
  path : DownPath lt n f₀ i₀ f i

/-- `SiftDown`, done: no child below `n` is before the item, by a test of it or of another child that is not after it. -/
structure SiftedDown (lt : T → T → Bool) (n : Nat) (f₀ : Nat → T) (i₀ : Nat) (f : Nat → T) : Prop where
  path : ∃ i, DownPath lt n f₀ i₀ f i ∧ ∀ j, j < n → j = 2 * i + 1 ∨ j = 2 * i + 2 → lt (f j) (f i) = false ∨
    ∃ k, lt (f k) (f i) = false ∧ (lt (f j) (f k) = false ∨ lt (f k) (f j) = true)

@[fsym] theorem SiftDown.start (hi : i = i₀) : SiftDown lt n f₀ i₀ f₀ i := hi ▸ ⟨.start⟩

@[fsym] theorem SiftDown.leaf (h : SiftDown lt n f₀ i₀ f i) (hl : n ≤ 2 * i + 1) : SiftedDown lt n f₀ i₀ f :=
  ⟨i, h.path, fun _ _ _ => by omega⟩

theorem SiftDown.stop_left (h : SiftDown lt n f₀ i₀ f i) (hr : n ≤ 2 * i + 2) (hl : j = 2 * i + 1)
    (hle : lt (f j) (f i) = false) : SiftedDown lt n f₀ i₀ f :=
  ⟨i, h.path, fun k hn hk => .inl <| by
    subst hl
    rcases hk with rfl | rfl
    · exact hle
    · omega⟩

theorem SiftDown.stop (h : SiftDown lt n f₀ i₀ f i) (hl : j = 2 * i + 1) (hr : m = 2 * i + 2)
    (h1 : lt (f j) (f i) = false) (h2 : lt (f m) (f i) = false) : SiftedDown lt n f₀ i₀ f :=
  ⟨i, h.path, fun k _ hk => .inl <| by
    subst hl hr
    rcases hk with rfl | rfl
    · exact h1
    · exact h2⟩

/-- The left child is a least one, and not before the item. -/
theorem SiftDown.stop_least_left (h : SiftDown lt n f₀ i₀ f i) (hl : j = 2 * i + 1) (hr : m = 2 * i + 2)
    (h1 : lt (f j) (f i) = false) (h2 : lt (f m) (f j) = false) : SiftedDown lt n f₀ i₀ f :=
  ⟨i, h.path, fun k _ hk => by
    subst hl hr
    rcases hk with rfl | rfl
    · exact .inl h1
    · exact .inr ⟨_, h1, .inl h2⟩⟩

/-- The right child is before the left one, and not before the item. -/
theorem SiftDown.stop_least_right (h : SiftDown lt n f₀ i₀ f i) (hl : j = 2 * i + 1) (hr : m = 2 * i + 2)
    (h1 : lt (f m) (f i) = false) (h2 : lt (f m) (f j) = true) : SiftedDown lt n f₀ i₀ f :=
  ⟨i, h.path, fun k _ hk => by
    subst hl hr
    rcases hk with rfl | rfl
    · exact .inr ⟨_, h1, .inr h2⟩
    · exact .inl h1⟩

theorem DownPath.heapDown [WeakOrder lt] (h : DownPath lt n f₀ i₀ f i) (hd : HeapDown lt f₀ n i₀) :
    HeapDown lt f n i := by
  induction h with
  | start => exact hd
  | @swap f i m _ hm hp hlt hleast ih =>
    refine ih.swap (by omega) hm (by omega) hlt fun j h0 hj hq => ?_
    by_cases hjm : j = m
    · subst hjm
      cases e : lt (f j) (f j) with
      | false => rfl
      | true => exact e.symm.trans (WeakOrder.asymm e)
    · rcases hleast j hj (by omega) hjm with h | h | h
      · exact h
      · exact WeakOrder.asymm h
      · exact WeakOrder.trans (WeakOrder.asymm hlt) h

/-- **After a sift down**: a heap. -/
@[fsym] theorem SiftedDown.heap [WeakOrder lt] (h : SiftedDown lt n f₀ i₀ f) (hd : HeapDown lt f₀ n i₀) :
    HeapOrder lt f n := by
  obtain ⟨i, h, hs⟩ := h.path
  have hd := h.heapDown hd
  refine ⟨fun j h0 hj => ?_⟩
  by_cases hp : (j - 1) / 2 = i
  · rw [hp]
    rcases hs j hj (by omega) with h | ⟨k, h1, h2 | h2⟩
    · exact h
    · exact WeakOrder.trans h1 h2
    · exact WeakOrder.trans h1 (WeakOrder.asymm h2)
  · exact hd.par j h0 hj hp

/-- The items after a sift down are those before it. -/
theorem SiftedDown.perm (h : SiftedDown lt n f₀ i₀ f) :
    ((List.range n).map f).Perm ((List.range n).map f₀) := by
  obtain ⟨i, h, -⟩ := h
  induction h with
  | start => exact .refl _
  | swap h hm hp _ _ ih => exact (perm_swapAt (by omega) hm).trans ih

/-! ## The items of a region -/

section Region

variable [Enc T] [Inhabited T] {bs bs₀ : Array Byte} {o o' : Nat}

/-- The first `n` items of a region are there. -/
structure HasItems (T : Type) [Enc T] (bs : Array Byte) (n : Nat) : Prop where
  item : ∀ i, i < n → HasItem T bs i

/-- What was an item of the region `bs₀` is one of `bs`. -/
structure KeepsItems (T : Type) [Enc T] (bs₀ bs : Array Byte) : Prop where
  item : ∀ i, HasItem T bs₀ i → HasItem T bs i

omit [Inhabited T] in
@[fsym] theorem HasItems.zero (h : n = 0) : HasItems T bs n := ⟨fun _ hi => absurd (h ▸ hi) (Nat.not_lt_zero _)⟩

omit [Inhabited T] in
/-- An item stored after the last one. -/
@[fsym] theorem HasItems.store [LawfulEnc T] {v : T} (h : HasItems T bs n) (hm : m = n + 1) (ho : o = Enc.size T * n)
    (hfit : o + Enc.size T ≤ bs.size) : HasItems T (writeBytes bs o (Enc.encode v)) m := by
  subst hm
  refine ⟨fun i hi => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
  · have hm : Enc.size T * i + Enc.size T ≤ Enc.size T * n := Nat.mul_succ _ _ ▸ Nat.mul_le_mul_left _ hi
    have hs := LawfulEnc.size_encode v
    unfold HasItem; rw [itemBytes_write_other (by omega) (by omega) (by omega)]; exact h.item i hi
  · exact .of_decode (decode_itemBytes_write ho hfit)

omit [Inhabited T] in
@[fsym] theorem KeepsItems.refl : KeepsItems T bs bs := ⟨fun _ h => h⟩

omit [Inhabited T] in
@[fsym] theorem KeepsItems.hasItem (h : KeepsItems T bs₀ bs) (h0 : HasItems T bs₀ n) (hi : i < n) : HasItem T bs i :=
  h.item i (h0.item i hi)

omit [Inhabited T] in
@[fsym] theorem KeepsItems.hasItems (h : KeepsItems T bs₀ bs) (h0 : HasItems T bs₀ n) (hm : m ≤ n) : HasItems T bs m :=
  ⟨fun i hi => h.item i (h0.item i (Nat.lt_of_lt_of_le hi hm))⟩

omit [Inhabited T] in
theorem itemBytes_write_out {cs : Array Byte} (hfit : o + cs.size ≤ bs.size)
    (h : o + cs.size ≤ Enc.size T * i ∨ Enc.size T * i + Enc.size T ≤ o) :
    itemBytes T (writeBytes bs o cs) i = itemBytes T bs i := by
  apply Array.ext_getElem?
  intro k
  rw [itemBytes, itemBytes, Array.getElem?_extract, Array.getElem?_extract, writeBytes_size _ _ _ hfit,
    writeBytes_getElem? _ _ _ hfit]
  split
  · rw [ite_eq_right (by omega)]
  · rfl

theorem itemAt_congr (h : itemBytes T bs i = itemBytes T bs₀ i) : itemAt T bs i = itemAt T bs₀ i := by
  unfold itemAt HasItem; rw [h]

/-! The exits of the loops: the items that the program has read (`HasItem`) are the ones that it has compared. -/

@[fsym] theorem SiftUp.region_stop (h : SiftUp lt f₀ i₀ (itemAt T bs) i) (_ : HasItem T bs j) (hj : j = (i - 1) / 2)
    (hle : lt (itemAt T bs i) (itemAt T bs j) = false) : SiftedUp lt f₀ i₀ (itemAt T bs) := h.stop hj hle

@[fsym] theorem SiftDown.region_stop_left (h : SiftDown lt n f₀ i₀ (itemAt T bs) i) (hr : n ≤ 2 * i + 2)
    (_ : HasItem T bs j) (hl : j = 2 * i + 1) (hle : lt (itemAt T bs j) (itemAt T bs i) = false) :
    SiftedDown lt n f₀ i₀ (itemAt T bs) := h.stop_left hr hl hle

@[fsym] theorem SiftDown.region_stop (h : SiftDown lt n f₀ i₀ (itemAt T bs) i) (_ : HasItem T bs j)
    (hl : j = 2 * i + 1) (_ : HasItem T bs m) (hr : m = 2 * i + 2) (h1 : lt (itemAt T bs j) (itemAt T bs i) = false)
    (h2 : lt (itemAt T bs m) (itemAt T bs i) = false) : SiftedDown lt n f₀ i₀ (itemAt T bs) := h.stop hl hr h1 h2

@[fsym] theorem SiftDown.region_stop_least_left (h : SiftDown lt n f₀ i₀ (itemAt T bs) i) (_ : HasItem T bs j)
    (hl : j = 2 * i + 1) (_ : HasItem T bs m) (hr : m = 2 * i + 2) (h1 : lt (itemAt T bs j) (itemAt T bs i) = false)
    (h2 : lt (itemAt T bs m) (itemAt T bs j) = false) : SiftedDown lt n f₀ i₀ (itemAt T bs) :=
  h.stop_least_left hl hr h1 h2

@[fsym] theorem SiftDown.region_stop_least_right (h : SiftDown lt n f₀ i₀ (itemAt T bs) i) (_ : HasItem T bs j)
    (hl : j = 2 * i + 1) (_ : HasItem T bs m) (hr : m = 2 * i + 2) (h1 : lt (itemAt T bs m) (itemAt T bs i) = false)
    (h2 : lt (itemAt T bs m) (itemAt T bs j) = true) : SiftedDown lt n f₀ i₀ (itemAt T bs) :=
  h.stop_least_right hl hr h1 h2

variable [LawfulEnc T]

/-- The bytes after the items at `i` and `j` are stored in each other's place. -/
theorem region_swap (ho : o = Enc.size T * i) (ho' : o' = Enc.size T * j) (hij : i ≠ j)
    (hi : o + Enc.size T ≤ bs.size) (hj : o' + Enc.size T ≤ bs.size) (h1 : HasItem T bs i) (h2 : HasItem T bs j) :
    itemAt T (writeBytes (writeBytes bs o (Enc.encode (itemAt T bs j))) o' (Enc.encode (itemAt T bs i))) =
        swapAt (itemAt T bs) i j ∧
      KeepsItems T bs (writeBytes (writeBytes bs o (Enc.encode (itemAt T bs j))) o' (Enc.encode (itemAt T bs i))) := by
  have e1 := LawfulEnc.size_encode (itemAt T bs i)
  have e2 := LawfulEnc.size_encode (itemAt T bs j)
  have es := writeBytes_size bs o (Enc.encode (itemAt T bs j)) (by omega)
  have apart : ∀ {a b : Nat}, a ≠ b → Enc.size T * a + Enc.size T ≤ Enc.size T * b ∨
      Enc.size T * b + Enc.size T ≤ Enc.size T * a := fun {a b} h => by
    rcases Nat.lt_or_gt_of_ne h with h | h
    · exact .inl (Nat.mul_succ _ _ ▸ Nat.mul_le_mul_left _ h)
    · exact .inr (Nat.mul_succ _ _ ▸ Nat.mul_le_mul_left _ h)
  have dj : Enc.decode (itemBytes T (writeBytes (writeBytes bs o (Enc.encode (itemAt T bs j))) o'
      (Enc.encode (itemAt T bs i))) j) = pure (itemAt T bs i) := decode_itemBytes_write ho' (by omega)
  have di : Enc.decode (itemBytes T (writeBytes (writeBytes bs o (Enc.encode (itemAt T bs j))) o'
      (Enc.encode (itemAt T bs i))) i) = pure (itemAt T bs j) := by
    rw [itemBytes_write_out (by omega) (by have := apart hij; omega)]
    exact decode_itemBytes_write ho hi
  have dk : ∀ k, k ≠ i → k ≠ j → itemBytes T (writeBytes (writeBytes bs o (Enc.encode (itemAt T bs j))) o'
      (Enc.encode (itemAt T bs i))) k = itemBytes T bs k := fun k hi' hj' => by
    rw [itemBytes_write_out (by omega) (by have := apart hj'; omega),
      itemBytes_write_out (by omega) (by have := apart hi'; omega)]
  refine ⟨funext fun k => ?_, ⟨fun k hk => ?_⟩⟩
  · by_cases hi' : k = i
    · subst hi'; rw [swapAt_left]; exact itemAt_of_decode di
    · by_cases hj' : k = j
      · subst hj'; rw [swapAt_right]; exact itemAt_of_decode dj
      · rw [swapAt_other hi' hj']; exact itemAt_congr (dk k hi' hj')
  · by_cases hi' : k = i
    · subst hi'; exact .of_decode di
    · by_cases hj' : k = j
      · subst hj'; exact .of_decode dj
      · unfold HasItem; rw [dk k hi' hj']; exact hk

@[fsym] theorem KeepsItems.swap (h : KeepsItems T bs₀ bs) (h1 : HasItem T bs i) (h2 : HasItem T bs j)
    (ho : o = Enc.size T * i) (ho' : o' = Enc.size T * j) (hij : i ≠ j)
    (hi : o + Enc.size T ≤ bs.size) (hj : o' + Enc.size T ≤ bs.size) :
    KeepsItems T bs₀ (writeBytes (writeBytes bs o (Enc.encode (itemAt T bs j))) o' (Enc.encode (itemAt T bs i))) :=
  ⟨fun k hk => (region_swap ho ho' hij hi hj h1 h2).2.item k (h.item k hk)⟩

/-- **One iteration of a sift up**: the item is exchanged with its parent. -/
@[fsym] theorem SiftUp.region (h : SiftUp lt f₀ i₀ (itemAt T bs) i) (h1 : HasItem T bs i) (h2 : HasItem T bs j)
    (hj : j = (i - 1) / 2) (h0 : 0 < i) (hlt : lt (itemAt T bs i) (itemAt T bs j) = true)
    (ho : o = Enc.size T * i) (ho' : o' = Enc.size T * j) (hi : o + Enc.size T ≤ bs.size) (hj' : o' + Enc.size T ≤ bs.size) :
    SiftUp lt f₀ i₀
      (itemAt T (writeBytes (writeBytes bs o (Enc.encode (itemAt T bs j))) o' (Enc.encode (itemAt T bs i)))) j := by
  rw [(region_swap ho ho' (by omega) hi hj' h1 h2).1]
  subst hj; exact ⟨h.path.swap h0 hlt⟩

/-- One iteration of a sift down: the item is exchanged with a least child. -/
theorem SiftDown.region (h : SiftDown lt n f₀ i₀ (itemAt T bs) i) (h1 : HasItem T bs i) (h2 : HasItem T bs m)
    (hm : m < n) (hp : m = 2 * i + 1 ∨ m = 2 * i + 2) (hlt : lt (itemAt T bs m) (itemAt T bs i) = true)
    (hleast : ∀ j, j < n → j = 2 * i + 1 ∨ j = 2 * i + 2 → j ≠ m → lt (itemAt T bs j) (itemAt T bs m) = false ∨
      lt (itemAt T bs m) (itemAt T bs j) = true ∨ lt (itemAt T bs j) (itemAt T bs i) = false)
    (ho : o = Enc.size T * i) (ho' : o' = Enc.size T * m) (hi : o + Enc.size T ≤ bs.size) (hj' : o' + Enc.size T ≤ bs.size) :
    SiftDown lt n f₀ i₀
      (itemAt T (writeBytes (writeBytes bs o (Enc.encode (itemAt T bs m))) o' (Enc.encode (itemAt T bs i)))) m := by
  rw [(region_swap ho ho' (by omega) hi hj' h1 h2).1]
  exact ⟨h.path.swap hm hp hlt hleast⟩

/-- The left child is the only one. -/
@[fsym] theorem SiftDown.region_only (h : SiftDown lt n f₀ i₀ (itemAt T bs) i) (h1 : HasItem T bs i) (h2 : HasItem T bs m)
    (hl : m = 2 * i + 1) (hm : m < n) (hr : n ≤ 2 * i + 2) (hlt : lt (itemAt T bs m) (itemAt T bs i) = true)
    (ho : o = Enc.size T * i) (ho' : o' = Enc.size T * m) (hi : o + Enc.size T ≤ bs.size) (hj' : o' + Enc.size T ≤ bs.size) :
    SiftDown lt n f₀ i₀
      (itemAt T (writeBytes (writeBytes bs o (Enc.encode (itemAt T bs m))) o' (Enc.encode (itemAt T bs i)))) m :=
  h.region h1 h2 hm (.inl hl) hlt (fun _ _ _ _ => by omega) ho ho' hi hj'

/-- The left child, and the right one is not before it. -/
@[fsym] theorem SiftDown.region_left (h : SiftDown lt n f₀ i₀ (itemAt T bs) i) (h1 : HasItem T bs i) (h2 : HasItem T bs m)
    (_ : HasItem T bs j) (hl : m = 2 * i + 1) (hr : j = 2 * i + 2) (hm : m < n)
    (hlt : lt (itemAt T bs m) (itemAt T bs i) = true) (hle : lt (itemAt T bs j) (itemAt T bs m) = false)
    (ho : o = Enc.size T * i) (ho' : o' = Enc.size T * m) (hi : o + Enc.size T ≤ bs.size) (hj' : o' + Enc.size T ≤ bs.size) :
    SiftDown lt n f₀ i₀
      (itemAt T (writeBytes (writeBytes bs o (Enc.encode (itemAt T bs m))) o' (Enc.encode (itemAt T bs i)))) m :=
  h.region h1 h2 hm (.inl hl) hlt (fun k _ hk hne => .inl ((by omega : k = j) ▸ hle)) ho ho' hi hj'

/-- The right child, which is before the left one. -/
@[fsym] theorem SiftDown.region_right (h : SiftDown lt n f₀ i₀ (itemAt T bs) i) (h1 : HasItem T bs i) (h2 : HasItem T bs m)
    (_ : HasItem T bs j) (hr : m = 2 * i + 2) (hl : j = 2 * i + 1) (hm : m < n)
    (hlt : lt (itemAt T bs m) (itemAt T bs i) = true) (hle : lt (itemAt T bs m) (itemAt T bs j) = true)
    (ho : o = Enc.size T * i) (ho' : o' = Enc.size T * m) (hi : o + Enc.size T ≤ bs.size) (hj' : o' + Enc.size T ≤ bs.size) :
    SiftDown lt n f₀ i₀
      (itemAt T (writeBytes (writeBytes bs o (Enc.encode (itemAt T bs m))) o' (Enc.encode (itemAt T bs i)))) m :=
  h.region h1 h2 hm (.inr hr) hlt (fun k _ hk hne => .inr (.inl ((by omega : k = j) ▸ hle))) ho ho' hi hj'

/-- The right child, which is before the left one, and that before the item: the program compared it with the least so
far. -/
@[fsym] theorem SiftDown.region_right_least [WeakOrder lt] (h : SiftDown lt n f₀ i₀ (itemAt T bs) i) (h1 : HasItem T bs i)
    (h2 : HasItem T bs m) (h3 : HasItem T bs j) (hr : m = 2 * i + 2) (hl : j = 2 * i + 1) (hm : m < n)
    (hle : lt (itemAt T bs m) (itemAt T bs j) = true) (hlt : lt (itemAt T bs j) (itemAt T bs i) = true)
    (ho : o = Enc.size T * i) (ho' : o' = Enc.size T * m) (hi : o + Enc.size T ≤ bs.size) (hj' : o' + Enc.size T ≤ bs.size) :
    SiftDown lt n f₀ i₀
      (itemAt T (writeBytes (writeBytes bs o (Enc.encode (itemAt T bs m))) o' (Enc.encode (itemAt T bs i)))) m :=
  h.region_right h1 h2 h3 hr hl hm (WeakOrder.lt_trans hle hlt) hle ho ho' hi hj'

/-- The right child, and the left one is not before the item. -/
@[fsym] theorem SiftDown.region_right' (h : SiftDown lt n f₀ i₀ (itemAt T bs) i) (h1 : HasItem T bs i) (h2 : HasItem T bs m)
    (_ : HasItem T bs j) (hr : m = 2 * i + 2) (hl : j = 2 * i + 1) (hm : m < n)
    (hlt : lt (itemAt T bs m) (itemAt T bs i) = true) (hle : lt (itemAt T bs j) (itemAt T bs i) = false)
    (ho : o = Enc.size T * i) (ho' : o' = Enc.size T * m) (hi : o + Enc.size T ≤ bs.size) (hj' : o' + Enc.size T ≤ bs.size) :
    SiftDown lt n f₀ i₀
      (itemAt T (writeBytes (writeBytes bs o (Enc.encode (itemAt T bs m))) o' (Enc.encode (itemAt T bs i)))) m :=
  h.region h1 h2 hm (.inr hr) hlt (fun k _ hk hne => .inr (.inr ((by omega : k = j) ▸ hle))) ho ho' hi hj'

end Region

/-! ## The items of a list -/

section Items

variable [Inhabited T] {xs : List T} {x y : T}

/-- The items of a list, by a total index. -/
def listAt (xs : List T) : Nat → T := fun k => xs[k]!

/-- The item that the program read there. -/
@[fsym_arith] theorem listAt_eq (h : k < xs.length) : listAt xs k = xs[k] := getElem!_pos xs k h

theorem listAt_swap (hi : i < xs.length) (hj : j < xs.length) (hx : x = listAt xs j) (hy : y = listAt xs i) :
    listAt ((xs.set i x).set j y) = swapAt (listAt xs) i j := by
  subst hx hy
  funext k
  simp only [listAt, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set]
  by_cases hkj : j = k
  · subst hkj; simp [swapAt_right, hj, listAt]
  · by_cases hki : i = k
    · subst hki; simp [hkj, swapAt_left, hi, listAt]
    · simp [hkj, hki, swapAt_other (Ne.symm hki) (Ne.symm hkj), listAt]

theorem map_listAt (h : xs.length = n) : (List.range n).map (listAt xs) = xs := by
  subst h
  exact List.ext_getElem (by simp) fun k h1 h2 => by simp [listAt_eq h2]

/-- The items of a list after a sift up. -/
@[fsym] theorem SiftedUp.list_perm {ys : List T} (h : SiftedUp lt (listAt xs) i₀ (listAt ys)) (hi : i₀ < xs.length)
    (hy : ys.length = xs.length) : ys.Perm xs := by
  simpa only [map_listAt hy, map_listAt rfl] using h.perm hi

/-- The items of a list after a sift down over all of it. -/
@[fsym] theorem SiftedDown.list_perm {ys : List T} (h : SiftedDown lt n (listAt xs) i₀ (listAt ys)) (hn : n = xs.length)
    (hy : ys.length = xs.length) : ys.Perm xs := by
  subst hn; simpa only [map_listAt hy, map_listAt rfl] using h.perm

/-! The exits of the loops over a list. The places are written as sums, which the walk's arithmetic compares with the
indices that the program has computed. -/

@[fsym] theorem SiftUp.list_stop (h : SiftUp lt f₀ i₀ (listAt xs) i)
    (hle : lt (listAt xs i) (listAt xs ((i - 1) / 2)) = false) : SiftedUp lt f₀ i₀ (listAt xs) := h.stop rfl hle

@[fsym] theorem SiftDown.list_stop_left (h : SiftDown lt n f₀ i₀ (listAt xs) i) (hr : n ≤ 2 * i + 2)
    (hle : lt (listAt xs (2 * i + 1)) (listAt xs i) = false) : SiftedDown lt n f₀ i₀ (listAt xs) := h.stop_left hr rfl hle

@[fsym] theorem SiftDown.list_stop (h : SiftDown lt n f₀ i₀ (listAt xs) i)
    (h1 : lt (listAt xs (2 * i + 1)) (listAt xs i) = false) (h2 : lt (listAt xs (2 * i + 2)) (listAt xs i) = false) :
    SiftedDown lt n f₀ i₀ (listAt xs) := h.stop rfl rfl h1 h2

@[fsym] theorem SiftDown.list_stop_least_left (h : SiftDown lt n f₀ i₀ (listAt xs) i)
    (h1 : lt (listAt xs (2 * i + 1)) (listAt xs i) = false)
    (h2 : lt (listAt xs (2 * i + 2)) (listAt xs (2 * i + 1)) = false) :
    SiftedDown lt n f₀ i₀ (listAt xs) := h.stop_least_left rfl rfl h1 h2

@[fsym] theorem SiftDown.list_stop_least_right (h : SiftDown lt n f₀ i₀ (listAt xs) i)
    (h1 : lt (listAt xs (2 * i + 2)) (listAt xs i) = false)
    (h2 : lt (listAt xs (2 * i + 2)) (listAt xs (2 * i + 1)) = true) :
    SiftedDown lt n f₀ i₀ (listAt xs) := h.stop_least_right rfl rfl h1 h2

/-- One iteration of a sift up over a list. -/
@[fsym] theorem SiftUp.list (h : SiftUp lt f₀ i₀ (listAt xs) i) (hj : j = (i - 1) / 2) (h0 : 0 < i) (hi : i < xs.length)
    (hx : x = listAt xs j) (hy : y = listAt xs i) (hlt : lt y x = true) :
    SiftUp lt f₀ i₀ (listAt ((xs.set i x).set j y)) j := by
  rw [listAt_swap hi (by omega) hx hy]
  subst hj hx hy; exact ⟨h.path.swap h0 hlt⟩

/-- One iteration of a sift down over a list. -/
theorem SiftDown.list (h : SiftDown lt n f₀ i₀ (listAt xs) i) (hn : n ≤ xs.length) (hm : m < n)
    (hp : m = 2 * i + 1 ∨ m = 2 * i + 2) (hx : x = listAt xs m) (hy : y = listAt xs i) (hlt : lt x y = true)
    (hleast : ∀ j, j < n → j = 2 * i + 1 ∨ j = 2 * i + 2 → j ≠ m → lt (listAt xs j) (listAt xs m) = false ∨
      lt (listAt xs m) (listAt xs j) = true ∨ lt (listAt xs j) (listAt xs i) = false) :
    SiftDown lt n f₀ i₀ (listAt ((xs.set i x).set m y)) m := by
  rw [listAt_swap (by omega) (by omega) hx hy]
  subst hx hy; exact ⟨h.path.swap hm hp hlt hleast⟩

/-- The left child is the only one. -/
@[fsym] theorem SiftDown.list_only (h : SiftDown lt n f₀ i₀ (listAt xs) i) (hn : n ≤ xs.length) (hl : m = 2 * i + 1)
    (hm : m < n) (hr : n ≤ 2 * i + 2) (hx : x = listAt xs m) (hy : y = listAt xs i) (hlt : lt x y = true) :
    SiftDown lt n f₀ i₀ (listAt ((xs.set i x).set m y)) m :=
  h.list hn hm (.inl hl) hx hy hlt fun _ _ _ _ => by omega

/-- The left child, and the right one is not before it. -/
@[fsym] theorem SiftDown.list_left (h : SiftDown lt n f₀ i₀ (listAt xs) i) (hn : n ≤ xs.length) (hl : m = 2 * i + 1)
    (hm : m < n) (hx : x = listAt xs m) (hy : y = listAt xs i) (hlt : lt x y = true)
    (hle : lt (listAt xs (2 * i + 2)) x = false) :
    SiftDown lt n f₀ i₀ (listAt ((xs.set i x).set m y)) m :=
  h.list hn hm (.inl hl) hx hy hlt fun k _ hk hne => .inl ((by omega : k = 2 * i + 2) ▸ hx ▸ hle)

/-- The right child, which is before the left one. -/
@[fsym] theorem SiftDown.list_right (h : SiftDown lt n f₀ i₀ (listAt xs) i) (hn : n ≤ xs.length) (hr : m = 2 * i + 2)
    (hm : m < n) (hx : x = listAt xs m) (hy : y = listAt xs i) (hlt : lt x y = true)
    (hle : lt x (listAt xs (2 * i + 1)) = true) :
    SiftDown lt n f₀ i₀ (listAt ((xs.set i x).set m y)) m :=
  h.list hn hm (.inr hr) hx hy hlt fun k _ hk hne => .inr (.inl ((by omega : k = 2 * i + 1) ▸ hx ▸ hle))

/-- The right child, which is before the left one, and that before the item. -/
@[fsym] theorem SiftDown.list_right_least [WeakOrder lt] (h : SiftDown lt n f₀ i₀ (listAt xs) i) (hn : n ≤ xs.length)
    (hr : m = 2 * i + 2) (hm : m < n) (hx : x = listAt xs m) (hy : y = listAt xs i)
    (hle : lt x (listAt xs (2 * i + 1)) = true) (hlt : lt (listAt xs (2 * i + 1)) y = true) :
    SiftDown lt n f₀ i₀ (listAt ((xs.set i x).set m y)) m :=
  h.list_right hn hr hm hx hy (WeakOrder.lt_trans hle hlt) hle

/-- The right child, and the left one is not before the item. -/
@[fsym] theorem SiftDown.list_right' (h : SiftDown lt n f₀ i₀ (listAt xs) i) (hn : n ≤ xs.length) (hr : m = 2 * i + 2)
    (hm : m < n) (hx : x = listAt xs m) (hy : y = listAt xs i) (hlt : lt x y = true)
    (hle : lt (listAt xs (2 * i + 1)) y = false) :
    SiftDown lt n f₀ i₀ (listAt ((xs.set i x).set m y)) m :=
  h.list hn hm (.inr hr) hx hy hlt fun k _ hk hne => .inr (.inr ((by omega : k = 2 * i + 1) ▸ hy ▸ hle))

end Items

end Zig
