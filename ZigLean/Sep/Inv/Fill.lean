import ZigLean.Sep.Inv.Fold
import ZigLean.Sep.Mem.ArrRegion
import ZigLean.Sep.Mem.ArrVec

/-!
# An array written item by item at a loop's counter (P09)

A counted loop may store item `u` of an array in iteration `u`: `w[i] = f(i)`, `w[i] = w[i - 1] + w[i - 2]`,
`s[i] += v[i]`. Two statements cover them, for every length and every type of the items.

* **The items below the counter are read, or none.** Then the array may be undefined before the loop. The items are a
  function of their index, and `fillUp t lo hi f` is `f` after the stores `t u` at the places `lo ≤ u < hi`, where
  `t u g` may read the items `g` stored so far (a recurrence). The invariant is
  `FirstItems (fillUp t lo n (itemAt T bs₀)) bs n` (`ZigLean/Sep/Mem/Items.lean`): the region `bs` holds the first `n` of
  them, and `bs₀` are its bytes at the loop's entry. `fsym` proves it by `FirstItems.fill_start` and `FirstItems.fill`.
* **The item at the counter is read** (an update in place). Then the array is a value, and it is folded
  (`ZigLean/Sep/Inv/Fold.lean`): `Folded (fun u a => a.setIfInBounds u (t u a)) lo a₀ n a`.

A client states what the items are by a function `g` of its own (`fillUp_eq`), or item by item (`foldUp_set_getElem`).
-/

namespace Zig

open FAssn

variable {T : Type}

/-! ## Items in order -/

/-- The items `f` after the store of `t u f` at the place `u`. -/
def fillAt (t : Nat → (Nat → T) → T) (u : Nat) (f : Nat → T) : Nat → T :=
  fun k => if k = u then t u f else f k

/-- The items `f` after the stores of `t u` at the places `lo ≤ u < hi`, in this order. -/
def fillUp (t : Nat → (Nat → T) → T) (lo hi : Nat) (f : Nat → T) : Nat → T :=
  foldUp (fillAt t) lo hi f

variable {t : Nat → (Nat → T) → T} {f g : Nat → T} {lo hi n m k : Nat}

theorem fillUp_of_le (h : hi ≤ lo) : fillUp t lo hi f = f := foldUp_of_le h

theorem fillUp_succ (h : lo ≤ hi) : fillUp t lo (hi + 1) f = fillAt t hi (fillUp t lo hi f) := foldUp_succ h

/-- A store at the place `hi` leaves the items below. -/
theorem fillUp_succ_lt (h : lo ≤ hi) (hk : k < hi) : fillUp t lo (hi + 1) f k = fillUp t lo hi f k := by
  rw [fillUp_succ h, fillAt, ite_eq_right (Nat.ne_of_lt hk)]

/-- **What the items are**: those of `g`, if `g` agrees with the items before the loop, and each step gives the
item of `g` from the earlier items of `g`. -/
theorem fillUp_eq (h0 : ∀ k, k < lo → f k = g k)
    (ht : ∀ u, lo ≤ u → u < hi → ∀ h : Nat → T, (∀ k, k < u → h k = g k) → t u h = g u) (hk : k < hi) :
    fillUp t lo hi f k = g k := by
  induction hi generalizing k with
  | zero => exact absurd hk (Nat.not_lt_zero k)
  | succ hi ih =>
    by_cases h : lo ≤ hi
    · have ih := fun k => @ih k fun u h1 h2 => ht u h1 (Nat.lt_succ_of_lt h2)
      rw [fillUp_succ h, fillAt]
      split
      · next e => subst e; exact ht k h (Nat.lt_succ_self k) _ ih
      · next e => exact ih k (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) e)
    · rw [fillUp_of_le (by omega)]; exact h0 k (by omega)

/-- An item that the loop wrote is its step's value. -/
theorem fillUp_get (hl : lo ≤ k) (hk : k < hi) : fillUp t lo hi f k = t k (fillUp t lo k f) := by
  induction hi with
  | zero => exact absurd hk (Nat.not_lt_zero k)
  | succ hi ih =>
    rw [fillUp_succ (by omega), fillAt]
    split
    · next e => subst e; rfl
    · next e => exact ih (by omega)

section Region

variable [Enc T] {bs : Array Byte}

theorem FirstItems.congr (h : FirstItems f bs n) (e : ∀ k, k < n → f k = g k) : FirstItems g bs n :=
  ⟨fun i hi => (h.item i hi).trans (by rw [e i hi])⟩

/-- **The entry**: the items below the counter are there, and no step has run. -/
@[fsym] theorem FirstItems.fill_start [Inhabited T] (h : FirstItems f bs n) (hn : n = lo) (hm : m = lo) (hk : k = lo) :
    FirstItems (fillUp t lo m (itemAt T bs)) bs k := by
  subst hn hm hk
  rw [fillUp_of_le (Nat.le_refl _)]
  exact h.congr fun i hi => (h.itemAt_eq hi).symm

/-- **One iteration**: the step's value is stored at the counter, which goes up by 1. -/
@[fsym] theorem FirstItems.fill [LawfulEnc T] {v : T} {o : Nat} (h : FirstItems (fillUp t lo n f) bs n) (hl : lo ≤ n)
    (hm : m = n + 1) (hk : k = n + 1) (ho : o = Enc.size T * n) (hfit : o + Enc.size T ≤ bs.size)
    (hv : v = t n (fillUp t lo n f)) :
    FirstItems (fillUp t lo m f) (writeBytes bs o (Enc.encode v)) k := by
  subst hm hk
  refine (h.congr fun i hi => (fillUp_succ_lt hl hi).symm).store rfl ho hfit ?_
  rw [fillUp_succ hl, fillAt, ite_eq_left rfl]; exact hv

/-- **At the exit**: the items are those of `g` (`fillUp_eq`). -/
theorem FirstItems.of_fillUp (g : Nat → T) (ht : ∀ u, lo ≤ u → u < hi → ∀ h : Nat → T, (∀ k, k < u → h k = g k) → t u h = g u)
    (h : FirstItems (fillUp t lo hi f) bs n) (h0 : ∀ k, k < lo → f k = g k) (hn : hi = n) : FirstItems g bs n :=
  h.congr fun _ hk => fillUp_eq h0 ht (hn ▸ hk)

/-- Items of `l` single items each are the single items one after the other. -/
theorem FirstItems.filled {l : Nat} {f : Nat → Vector T l} (h : FirstItems f bs n) :
    Filled bs ((List.range n).flatMap fun i => (f i).toList) := by
  have len : ∀ m, ((List.range m).flatMap fun i => (f i).toList).length = m * l := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton, Vector.length_toList,
        Nat.succ_mul]
  induction n with
  | zero => exact .nil
  | succ n ih =>
    have ih := ih ⟨fun i hi => h.item i (Nat.lt_succ_of_lt hi)⟩
    have hlen := len n
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine ⟨fun i hi => ?_⟩
    by_cases hx : i < n * l
    · rw [List.getElem_append_left (hlen ▸ hx)]; exact ih.item i (hlen ▸ hx)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hx)
      have hj : j < l := by rw [List.length_append, hlen, Vector.length_toList] at hi; omega
      have e := vector_decode_iff.mp (h.item n (Nat.lt_succ_self n)) j hj
      have hm : (j + 1) * Enc.size T ≤ l * Enc.size T := Nat.mul_le_mul_right _ hj
      rw [Nat.succ_mul] at hm
      rw [List.getElem_append_right (by rw [hlen]; omega)]
      simp only [hlen, Nat.add_sub_cancel_left, Vector.getElem_toList]
      have e1 : Enc.size T * (n * l + j) = l * Enc.size T * n + j * Enc.size T := by
        rw [Nat.mul_add, Nat.mul_comm (Enc.size T) j]; congr 1; ac_rfl
      rw [← e, itemBytes, itemBytes, Array.extract_extract, show Enc.size (Vector T l) = l * Enc.size T from rfl,
        Nat.min_eq_left (by omega), e1, Nat.add_assoc]

end Region

/-- **A region filled to its end is an array**: the items of `g`. -/
theorem EUpd.region_fillUp [Enc T] {bs : Array Byte} {p : Ptr} {A S a : Nat} {K : BlockKind} (g : Nat → T)
    (ht : ∀ u, lo ≤ u → u < hi → ∀ h : Nat → T, (∀ k, k < u → h k = g k) → t u h = g u)
    (h : FirstItems (fillUp t lo hi f) bs n) (h0 : ∀ k, k < lo → f k = g k) (hn : hi = n) (hs : bs.size = Enc.size T * n)
    (ha : Enc.align T ∣ a) :
    EUpd (up (regionIn p A S K a bs)) (up (arr p ((List.range n).map g))) := by
  have h := h.of_fillUp g ht h0 hn
  exact EUpd.region_items ⟨by rw [hs, List.length_map, List.length_range], fun i hi => by
    rw [List.getElem_map, List.getElem_range]; exact h.item i (by simpa using hi)⟩ ha

/-- `EUpd.region_fillUp` for a loop from the first item on: nothing is asked of the memory before it. -/
theorem EUpd.region_fillUp_zero [Enc T] {bs : Array Byte} {p : Ptr} {A S a : Nat} {K : BlockKind} (g : Nat → T)
    (ht : ∀ u, u < hi → ∀ h : Nat → T, (∀ k, k < u → h k = g k) → t u h = g u)
    (h : FirstItems (fillUp t lo hi f) bs n) (hl : lo = 0) (hn : hi = n) (hs : bs.size = Enc.size T * n)
    (ha : Enc.align T ∣ a) :
    EUpd (up (regionIn p A S K a bs)) (up (arr p ((List.range n).map g))) :=
  .region_fillUp g (fun u _ => ht u) h (fun k hk => absurd (hl ▸ hk) (Nat.not_lt_zero k)) hn hs ha

/-! ## Items stored at a place that the counter gives

A loop may fill an array from its end (`w[n - 1 - i] = …`), or store what it folds in a local. Its bytes are then folded as
they are: `Folded (fun u x => writeBytes x (o u) (Enc.encode (v u))) lo bs hi cs`, with `o u` the offset and `v u` the item
of the iteration `u`. -/

section Writes

variable [Enc T] [LawfulEnc T] {o pl : Nat → Nat} {v : Nat → T} {bs cs : Array Byte}

/-- **What the bytes hold** after the stores of the items `v u` at the places `pl u`, `lo ≤ u < hi`, no two of them the
same: `v u` at the place `pl u`, and what was there before at every other one. -/
theorem Folded.writes (h : Folded (fun u x => writeBytes x (o u) (Enc.encode (v u))) lo bs hi cs)
    (ho : ∀ u, lo ≤ u → u < hi → o u = Enc.size T * pl u) (hs : ∀ u, lo ≤ u → u < hi → o u + Enc.size T ≤ bs.size)
    (hd : ∀ u u', lo ≤ u → u < u' → u' < hi → pl u ≠ pl u') :
    cs.size = bs.size ∧ (∀ u, lo ≤ u → u < hi → Enc.decode (itemBytes T cs (pl u)) = pure (v u)) ∧
      ∀ k, Enc.size T * k + Enc.size T ≤ bs.size → (∀ u, lo ≤ u → u < hi → pl u ≠ k) → itemBytes T cs k = itemBytes T bs k := by
  rw [folded_iff] at h
  subst h
  induction hi with
  | zero => rw [foldUp_of_le (Nat.zero_le _)]; exact ⟨rfl, fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl⟩
  | succ hi ih =>
    by_cases hl : lo ≤ hi
    · obtain ⟨i1, i2, i3⟩ := ih (fun u h1 h2 => ho u h1 (Nat.lt_succ_of_lt h2)) (fun u h1 h2 => hs u h1 (Nat.lt_succ_of_lt h2))
        fun u u' h1 h2 h3 => hd u u' h1 h2 (Nat.lt_succ_of_lt h3)
      rw [foldUp_succ hl]
      have e := ho hi hl (Nat.lt_succ_self hi)
      have hb := hs hi hl (Nat.lt_succ_self hi)
      have hv := LawfulEnc.size_encode (v hi)
      -- (a store at another place)
      have other (k : Nat) (hk : Enc.size T * k + Enc.size T ≤ bs.size) (hne : pl hi ≠ k) (xs : Array Byte) (hx : xs.size = bs.size) :
          itemBytes T (writeBytes xs (o hi) (Enc.encode (v hi))) k = itemBytes T xs k := by
        refine itemBytes_write_other (by omega) (by omega) ?_
        rw [hv, e]
        rcases Nat.lt_or_gt_of_ne hne with h | h
        · exact .inl (Nat.mul_succ _ _ ▸ Nat.mul_le_mul_left _ h)
        · exact .inr (Nat.mul_succ _ _ ▸ Nat.mul_le_mul_left _ h)
      refine ⟨by rw [size_writeBytes, i1]; omega, fun u h1 h2 => ?_, fun k hk hne => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h2 | rfl
        · have hu := ho u h1 (Nat.lt_succ_of_lt h2)
          have := hs u h1 (Nat.lt_succ_of_lt h2)
          rw [other _ (hu ▸ this) (fun e => hd u hi h1 h2 (Nat.lt_succ_self hi) e.symm) _ i1]
          exact i2 u h1 h2
        · exact decode_itemBytes_write e (by omega)
      · rw [other k hk (hne hi hl (Nat.lt_succ_self hi)) _ i1]
        exact i3 k hk fun u h1 h2 => hne u h1 (Nat.lt_succ_of_lt h2)
    · rw [foldUp_of_le (by omega)]
      exact ⟨rfl, fun u h1 h2 => absurd h2 (by omega), fun _ _ _ => rfl⟩

/-- **A region that the loop filled is an array**: the items of `g`, if each place `k` is the one of an iteration that
stores `g k` (`at_`, `hk`). -/
theorem EUpd.region_writes {p : Ptr} {A S a n : Nat} {K : BlockKind} (g : Nat → T) (at_ : Nat → Nat)
    (h : Folded (fun u x => writeBytes x (o u) (Enc.encode (v u))) lo bs hi cs)
    (ho : ∀ u, lo ≤ u → u < hi → o u = Enc.size T * pl u) (hs : bs.size = Enc.size T * n)
    (hl : ∀ u, lo ≤ u → u < hi → pl u < n) (hd : ∀ u u', lo ≤ u → u < u' → u' < hi → pl u ≠ pl u')
    (hk : ∀ k, k < n → lo ≤ at_ k ∧ at_ k < hi ∧ pl (at_ k) = k ∧ v (at_ k) = g k) (ha : Enc.align T ∣ a) :
    EUpd (up (regionIn p A S K a cs)) (up (arr p ((List.range n).map g))) := by
  obtain ⟨h1, h2, -⟩ := h.writes ho (fun u hu1 hu2 => by
    rw [ho u hu1 hu2, hs]; exact Nat.mul_succ _ _ ▸ Nat.mul_le_mul_left _ (hl u hu1 hu2)) hd
  refine EUpd.region_items ⟨by rw [h1, hs, List.length_map, List.length_range], fun i hi' => ?_⟩ ha
  obtain ⟨k1, k2, k3, k4⟩ := hk i (by simpa using hi')
  rw [List.getElem_map, List.getElem_range, ← k4]
  exact (k3 ▸ h2 _ k1 k2 :)

end Writes

/-! ## Updates in place -/

/-- An item by a total index inside the array: the item that the program read. -/
@[fsym_arith] theorem vector_getElem!_eq_item [Inhabited T] {xs : Vector T n} {k : Nat} (h : k < n) : xs[k]! = xs[k] :=
  getElem!_pos xs k h

/-- The `n` items of `xs` from item `k` on, by total indices: what a load of several items at once reads.
The walk states a load so (`itemsAt_eq_vectorFrom`): the place is then a number like any other, with no proof in it. -/
def vectorFrom [Inhabited T] (xs : List T) (k n : Nat) : Vector T n := Vector.ofFn fun j => xs[k + j.val]!

@[fsym_norm] theorem itemsAt_eq_vectorFrom [Inhabited T] {xs : List T} {k n : Nat} (h : k + n ≤ xs.length) :
    itemsAt xs k n h = vectorFrom xs k n := by
  ext j hj
  rw [vectorFrom, Vector.getElem_ofFn, getElem!_pos xs (k + j) (by omega)]
  simp [itemsAt]

/-- What a load read is the run of items that a specification names (`itemsAt`), at an equal place. -/
@[fsym_arith] theorem vectorFrom_eq_itemsAt [Inhabited T] {xs : List T} {j k n : Nat} {h : k + n ≤ xs.length}
    (e : j = k) : (vectorFrom xs j n = itemsAt xs k n h) = True :=
  eq_true (e ▸ (itemsAt_eq_vectorFrom h).symm)

/-- An item of several items loaded at once is the array's own. -/
@[fsym_arith] theorem vectorFrom_getElem [Inhabited T] {xs : List T} {k n j : Nat} (hj : j < n) (h : k + j < xs.length) :
    (vectorFrom xs k n)[j] = xs[k + j] := by
  rw [vectorFrom, Vector.getElem_ofFn, getElem!_pos xs (k + j) h]

/-- Items loaded at once, as a list. -/
theorem vectorFrom_toList [Inhabited T] {xs : List T} {k n : Nat} (h : k + n ≤ xs.length) :
    (vectorFrom xs k n).toList = (xs.drop k).take n := by
  refine List.ext_getElem (by simp; omega) fun j h1 h2 => ?_
  have hj : j < n := by simpa using h1
  rw [Vector.getElem_toList, vectorFrom_getElem hj (by omega), List.getElem_take, List.getElem_drop]

/-- **A step that reads the next `c` items at once** and folds them one by one: the fold of the items passed. -/
theorem foldUp_vectorFrom {β : Type} [Inhabited T] (g : β → T → β) (xs : List T) (c : Nat) (a : β) (hn : c * n ≤ xs.length) :
    foldUp (fun u y => (vectorFrom xs (c * u) c).toList.foldl g y) 0 n a = (xs.take (c * n)).foldl g a := by
  induction n with
  | zero => rw [foldUp_of_le (Nat.le_refl 0)]; rfl
  | succ n ih =>
    rw [Nat.mul_succ] at hn ⊢
    rw [foldUp_succ (Nat.zero_le n), ih (by omega), vectorFrom_toList hn, ← List.foldl_append, ← List.take_add]

/-- The store at a place inside the array. -/
@[fsym_arith] theorem vector_setIfInBounds_eq {xs : Vector T n} {k : Nat} {x : T} (h : k < n) :
    xs.setIfInBounds k x = xs.set k x := by
  ext j hj; simp [Vector.getElem_setIfInBounds, Vector.getElem_set]

/-- `foldUp_set_getElem` for a list. -/
theorem foldUp_listSet_getElem [Inhabited T] {t : Nat → T → T} {xs : List T} {k : Nat} (hk : k < xs.length) :
    (foldUp (fun u a => a.set u (t u a[u]!)) lo hi xs)[k]? = some (if lo ≤ k ∧ k < hi then t k xs[k] else xs[k]) := by
  induction hi with
  | zero => rw [foldUp_of_le (Nat.zero_le _), ite_eq_right (by omega), List.getElem?_eq_getElem hk]
  | succ hi ih =>
    by_cases h : lo ≤ hi
    · have hl := (List.getElem?_eq_some_iff.mp ih).1
      rw [foldUp_succ h, List.getElem?_set]
      split
      · next e =>
        subst e
        have e : (foldUp (fun u a => a.set u (t u a[u]!)) lo hi xs)[hi]! = xs[hi] := by
          rw [ite_eq_right (by omega)] at ih; rw [List.getElem!_eq_getElem?_getD, ih]; rfl
        rw [ite_eq_left hl, e, ite_eq_left (by omega)]
      · next e => rw [ih]; exact congrArg some (ite_congr (propext (by omega)) (fun _ => rfl) (fun _ => rfl))
    · rw [foldUp_of_le (by omega), ite_eq_right (by omega), List.getElem?_eq_getElem hk]

/-- **An update of each item** from its value before the loop: the items at `lo ≤ k < hi` are updated, the others are as
before. -/
theorem foldUp_set_getElem [Inhabited T] {N : Nat} {t : Nat → T → T} {xs : Vector T N} (hk : k < N) :
    (foldUp (fun u a => a.setIfInBounds u (t u a[u]!)) lo hi xs)[k] =
      if lo ≤ k ∧ k < hi then t k xs[k] else xs[k] := by
  induction hi with
  | zero => rw [foldUp_of_le (Nat.zero_le _), ite_eq_right (by omega)]
  | succ hi ih =>
    by_cases h : lo ≤ hi
    · rw [foldUp_succ h, Vector.getElem_setIfInBounds]
      split
      · next e =>
        subst e
        rw [vector_getElem!_eq_item hk, ih, ite_eq_right (by omega), ite_eq_left (by omega)]
      · next e => rw [ih]; exact ite_congr (propext (by omega)) (fun _ => rfl) (fun _ => rfl)
    · rw [foldUp_of_le (by omega), ite_eq_right (by omega)]

/-- **One array combined into another** item by item, over all items. -/
theorem EUpd.folded_zipWith [Enc T] [Inhabited T] {N : Nat} {g : T → T → T} {xs ys zs : Vector T N} {p : Ptr} {a : Nat}
    (h : Folded (fun u (y : Vector T N) => y.setIfInBounds u (g y[u]! ys[u]!)) lo xs hi zs) (h0 : lo = 0) (hn : hi = N) :
    EUpd (up (pts p a zs)) (up (pts p a (Vector.zipWith g xs ys))) := by
  subst h0 hn
  have e : zs = Vector.zipWith g xs ys := by
    ext1 k hk
    rw [folded_iff.mp h, foldUp_set_getElem (t := fun u x => g x ys[u]!) hk, ite_eq_left ⟨Nat.zero_le k, hk⟩,
      Vector.getElem_zipWith, vector_getElem!_eq_item hk]
  exact e ▸ .of_imp fun _ h => h

/-- `EUpd.folded_zipWith` for lists of one length. -/
theorem EUpd.folded_listZipWith [Enc T] [Inhabited T] {g : T → T → T} {xs ys zs : List T} {p : Ptr}
    (h : Folded (fun u (y : List T) => y.set u (g y[u]! ys[u]!)) lo xs hi zs) (h0 : lo = 0)
    (hz : zs.length = xs.length) (hx : xs.length = hi) (hy : ys.length = hi) :
    EUpd (up (arr p zs)) (up (arr p (List.zipWith g xs ys))) := by
  subst h0
  have e : zs = List.zipWith g xs ys := by
    refine List.ext_getElem (by simp [hz, hx, hy]) fun k h1 h2 => ?_
    have e := foldUp_listSet_getElem (t := fun u x => g x ys[u]!) (lo := 0) (hi := hi) (xs := xs) (k := k) (by omega)
    rw [← folded_iff.mp h, List.getElem?_eq_getElem h1, ite_eq_left ⟨Nat.zero_le k, by omega⟩] at e
    rw [Option.some.inj e, List.getElem_zipWith, getElem!_eq_item_list (by omega)]
  exact e ▸ .of_imp fun _ h => h

end Zig
