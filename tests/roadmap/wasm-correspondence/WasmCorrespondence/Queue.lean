import ZigLean.Sep.Mem.Items

/-!
# T05: the event queue's contract and the binary heap behind it, for every target

`queueDrain seed n` is what `des_queue_drain` returns, stated without a heap, an array or a target:
the keys of the `n % 33` generated events in increasing order, folded by FNV-1a. The rest of the file is
the mathematics of a binary heap over a function `f : Nat → Nat` (the key of each slot) and of the bytes
of the array that holds it, which every translation's loop invariants (`V0_17_1/X64/Queue.lean` and its
instances) use: it names no translation and no pointer width.
-/

namespace WasmCorrespondence

/-! ## The contract -/

/-- One xorshift step on `u64`. -/
def xorshift (x : BitVec 64) : BitVec 64 :=
  let a := x ^^^ x <<< 13
  let b := a ^^^ a >>> 7
  b ^^^ b <<< 17

/-- The generator's state after `n` steps from `x`. -/
def xorshifts (x : BitVec 64) : Nat → BitVec 64
  | 0 => x
  | n + 1 => xorshift (xorshifts x n)

/-- The generator's state is `y` after `n` steps from `x`. -/
structure Generated (x : BitVec 64) (n : Nat) (y : BitVec 64) : Prop where
  eq : xorshifts x n = y

@[fsym] theorem Generated.start {x : BitVec 64} {n : Nat} (h : n = 0) : Generated x n x := by
  subst h; exact ⟨rfl⟩

/-- One step, as the generated code computes it. -/
@[fsym] theorem Generated.step {x y z : BitVec 64} {m n : Nat} (h : Generated x n y) (hm : m = n + 1)
    (hz : z = y ^^^ Zig.shl y 13#6 ^^^ Zig.shr false (y ^^^ Zig.shl y 13#6) 7#6 ^^^
      Zig.shl (y ^^^ Zig.shl y 13#6 ^^^ Zig.shr false (y ^^^ Zig.shl y 13#6) 7#6) 17#6) :
    Generated x m z := by
  subst hm hz; exact ⟨congrArg xorshift h.eq⟩

/-- The place of an event in the event order: the earlier time first, then the lower sequence
number (`eventKey_lt`: the order of `des_event_before`). -/
@[fsym_arith] def eventKey (time : BitVec 64) (seq : BitVec 32) : Nat := time.toNat * 2 ^ 32 + seq.toNat

/-- The key of event `i`: its time is the generator's state after `i + 1` steps modulo 8. -/
def genKey (x : BitVec 64) (i : Nat) : Nat := (xorshifts x (i + 1)).toNat % 8 * 2 ^ 32 + i

/-- The values `f 0, …, f (n - 1)` in increasing order. -/
def sortedKeys (f : Nat → Nat) (n : Nat) : List Nat := ((List.range n).map f).mergeSort

/-- FNV-1a over the keys: a key below `2 ^ 64` is the word `time << 32 | seq` of its event. -/
def hashKeys (h : BitVec 64) (ks : List Nat) : BitVec 64 :=
  ks.foldl (fun h k => (h ^^^ BitVec.ofNat 64 k) * 0x100000001b3#64) h

/-- `des_queue_drain`: the hash of the `n % 33` generated events in the event order. -/
def queueDrain (seed n : BitVec 64) : BitVec 64 :=
  hashKeys 0xcbf29ce484222325#64 (sortedKeys (genKey (seed ||| 1#64)) (n.toNat % 33))

theorem eventKey_lt (t t' : BitVec 64) (s s' : BitVec 32) :
    eventKey t s < eventKey t' s' ↔ t.toNat < t'.toNat ∨ (t = t' ∧ s.toNat < s'.toNat) := by
  have := s.isLt; have := s'.isLt
  simp only [eventKey, ← BitVec.toNat_inj]
  omega

/-- The word the generated code hashes: the time shifted over the sequence number. -/
private theorem word_eq {t w : BitVec 64} (hw : w.toNat < 2 ^ 32) :
    (Zig.shl t 32#6 ||| w) = BitVec.ofNat 64 (t.toNat * 2 ^ 32 + w.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have h := Nat.shiftLeft_add_eq_or_of_lt hw (t.toNat % 2 ^ 32)
  have e : (Zig.shl t 32#6).toNat = (t.toNat % 2 ^ 32) <<< 32 := by
    show (t <<< 32).toNat = _
    simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  rw [BitVec.toNat_or, e, ← h, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-! ## Sorted values -/

private theorem le_trans' (a b c : Nat) (h : decide (a ≤ b) = true) (h' : decide (b ≤ c) = true) :
    decide (a ≤ c) = true := by simp at *; omega

private theorem le_total' (a b : Nat) : (decide (a ≤ b) || decide (b ≤ a)) = true := by
  simp; omega

theorem mergeSort_eq_of_perm {l l' : List Nat} (h : l.Perm l') : l.mergeSort = l'.mergeSort :=
  List.Perm.eq_of_pairwise (le := fun a b => a ≤ b) (fun a b _ _ h1 h2 => Nat.le_antisymm h1 h2)
    ((List.pairwise_mergeSort le_trans' le_total' l).imp (by simp))
    ((List.pairwise_mergeSort le_trans' le_total' l').imp (by simp))
    (((List.mergeSort_perm l _).trans h).trans (List.mergeSort_perm l' _).symm)

theorem sortedKeys_congr {f g : Nat → Nat} {n : Nat} (h : ∀ i, i < n → g i = f i) :
    sortedKeys g n = sortedKeys f n := by
  unfold sortedKeys
  congr 1
  exact List.map_congr_left fun i hi => h i (List.mem_range.mp hi)

/-- Two slots exchanged: the same values in order. -/
theorem sortedKeys_swap {f g : Nat → Nat} {n i j : Nat} (hi : i < n) (hj : j < n)
    (gi : g i = f j) (gj : g j = f i) (h : ∀ k, k < n → k ≠ i → k ≠ j → g k = f k) :
    sortedKeys g n = sortedKeys f n := by
  apply mergeSort_eq_of_perm
  have hi' : i < ((List.range n).map f).length := by simpa using hi
  have hj' : j < ((List.range n).map f).length := by simpa using hj
  have e : (List.range n).map g =
      (((List.range n).map f).set i ((List.range n).map f)[j]).set j ((List.range n).map f)[i] := by
    apply List.ext_getElem (by simp)
    intro k h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range, List.getElem_set]
    by_cases hkj : j = k
    · subst hkj; simp [gj]
    · by_cases hki : i = k
      · subst hki; simp [hkj, gi]
      · simp [hkj, hki, h k h1 (Ne.symm hki) (Ne.symm hkj)]
  rw [e]
  exact List.set_set_perm hi' hj'

/-- The least value first, the last slot moved to its place: the other values in order. -/
theorem sortedKeys_pop {f g : Nat → Nat} {n : Nat} (hmin : ∀ i, i < n + 1 → f 0 ≤ f i)
    (g0 : g 0 = f n) (h : ∀ k, k < n → k ≠ 0 → g k = f k) :
    sortedKeys f (n + 1) = f 0 :: sortedKeys g n := by
  have hp : ((List.range (n + 1)).map f).Perm (f 0 :: ((List.range n).map g).mergeSort) := by
    refine List.Perm.trans ?_ (List.Perm.cons _ (List.mergeSort_perm _ _).symm)
    cases n with
    | zero => simp
    | succ m =>
      have hf : (List.range (m + 1 + 1)).map f =
          f 0 :: ((List.range m).map (f ∘ Nat.succ) ++ [f (m + 1)]) := by
        rw [List.range_succ, List.map_append, List.range_succ_eq_map]; simp
      have hg : (List.range (m + 1)).map g = f (m + 1) :: (List.range m).map (f ∘ Nat.succ) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map, g0]
        congr 1
        exact List.map_congr_left fun i hi => by
          have := List.mem_range.mp hi
          exact h (i + 1) (by omega) (by omega)
      rw [hf, hg]
      exact List.Perm.cons _ (List.perm_append_singleton _ _)
  unfold sortedKeys
  rw [mergeSort_eq_of_perm hp]
  apply List.mergeSort_of_pairwise
  refine List.Pairwise.cons (fun k hk => ?_) (List.pairwise_mergeSort le_trans' le_total' _)
  simp only [List.mem_mergeSort, List.mem_map, List.mem_range] at hk
  obtain ⟨i, hi, rfl⟩ := hk
  by_cases h0 : i = 0
  · subst h0; simp [g0]; exact hmin n (by omega)
  · simp [h i hi h0]; exact hmin i (by omega)

/-! ## The binary heap -/

/-- The first `n` slots are a heap: no slot is below its parent. -/
def Heap (f : Nat → Nat) (n : Nat) : Prop := ∀ j, 0 < j → j < n → f ((j - 1) / 2) ≤ f j

/-- A heap but for slot `i`, which may be below its parent (the value going up). -/
structure HeapUp (f : Nat → Nat) (n i : Nat) : Prop where
  par : ∀ j, 0 < j → j < n → j ≠ i → f ((j - 1) / 2) ≤ f j
  skip : ∀ j, 0 < j → j < n → (j - 1) / 2 = i → 0 < i → f ((i - 1) / 2) ≤ f j

/-- A heap but for slot `i`, which may be above its children (the value going down). -/
structure HeapDown (f : Nat → Nat) (n i : Nat) : Prop where
  par : ∀ j, 0 < j → j < n → (j - 1) / 2 ≠ i → f ((j - 1) / 2) ≤ f j
  skip : ∀ j, 0 < j → j < n → (j - 1) / 2 = i → 0 < i → f ((i - 1) / 2) ≤ f j

theorem Heap.min {f : Nat → Nat} {n : Nat} (h : Heap f n) : ∀ i, i < n → f 0 ≤ f i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases h0 : i = 0
    · subst h0; exact Nat.le_refl _
    · exact Nat.le_trans (ih ((i - 1) / 2) (by omega) (by omega)) (h i (by omega) hi)

/-- A value written after the last slot. -/
theorem Heap.push {f g : Nat → Nat} {n : Nat} (h : Heap f n) (hg : ∀ k, k < n → g k = f k) :
    HeapUp g (n + 1) n where
  par j h0 hj hne := by
    rw [hg _ (by omega), hg j (by omega)]; exact h j h0 (by omega)
  skip j h0 hj hp := by omega

/-- The value at `i` is below its parent's: they are exchanged, and it goes on from there. -/
theorem HeapUp.up {f g : Nat → Nat} {n i : Nat} (h : HeapUp f n i) (h0 : 0 < i) (hi : i < n)
    (hlt : f i < f ((i - 1) / 2)) (gi : g i = f ((i - 1) / 2)) (gp : g ((i - 1) / 2) = f i)
    (hg : ∀ k, k < n → k ≠ i → k ≠ (i - 1) / 2 → g k = f k) : HeapUp g n ((i - 1) / 2) where
  par j hj0 hj hne := by
    by_cases hji : j = i
    · subst hji; rw [gp, gi]; omega
    · rw [hg j hj hji hne]
      by_cases hp : (j - 1) / 2 = i
      · rw [hp, gi]; exact h.skip j hj0 hj hp h0
      · have hs := h.par j hj0 hj hji
        by_cases hq : (j - 1) / 2 = (i - 1) / 2
        · rw [hq, gp]; rw [hq] at hs; omega
        · rw [hg _ (by omega) hp hq]; exact hs
  skip j hj0 hj hp hp0 := by
    have h1 := h.par ((i - 1) / 2) hp0 (by omega) (by omega)
    rw [hg _ (by omega) (by omega) (by omega)]
    by_cases hji : j = i
    · subst hji; rw [gi]; exact h1
    · rw [hg j hj hji (by omega)]
      have h2 := h.par j hj0 hj hji
      rw [hp] at h2; omega

/-- The value at `i` is at the root or not below its parent's: a heap. -/
theorem HeapUp.done {f : Nat → Nat} {n i : Nat} (h : HeapUp f n i)
    (hd : i = 0 ∨ f ((i - 1) / 2) ≤ f i) : Heap f n := by
  intro j h0 hj
  by_cases hji : j = i
  · subst hji; rcases hd with hd | hd
    · omega
    · exact hd
  · exact h.par j h0 hj hji

/-- The last slot moved to the root. -/
theorem Heap.pop {f g : Nat → Nat} {n : Nat} (h : Heap f (n + 1))
    (hg : ∀ k, k < n → k ≠ 0 → g k = f k) : HeapDown g n 0 where
  par j h0 hj hp := by
    rw [hg _ (by omega) hp, hg j hj (by omega)]; exact h j h0 (by omega)
  skip j h0 hj hp h00 := by omega

/-- The least of the children `m` of `i` is below the value at `i`: they are exchanged, and it goes on from there. -/
theorem HeapDown.down {f g : Nat → Nat} {n i m : Nat} (h : HeapDown f n i) (hm0 : 0 < m) (hm : m < n)
    (hp : (m - 1) / 2 = i) (hlt : f m < f i)
    (hleast : ∀ j, 0 < j → j < n → (j - 1) / 2 = i → f m ≤ f j) (gi : g i = f m) (gm : g m = f i)
    (hg : ∀ k, k < n → k ≠ i → k ≠ m → g k = f k) : HeapDown g n m where
  par j hj0 hj hne := by
    by_cases hjm : j = m
    · subst hjm; rw [hp, gi, gm]; omega
    · by_cases hq : (j - 1) / 2 = i
      · rw [hq, gi, hg j hj (by omega) hjm]; exact hleast j hj0 hj hq
      · rw [hg _ (by omega) hq hne]
        have hs := h.par j hj0 hj hq
        by_cases hji : j = i
        · subst hji
          rw [gi]; exact h.skip m hm0 hm hp hj0
        · rw [hg j hj hji hjm]; exact hs
  skip j hj0 hj hq _ := by
    rw [hp, gi, hg j hj (by omega) (by omega)]
    have := h.par j hj0 hj (by omega)
    rw [hq] at this; exact this

/-- The value at `i` is not above its children's: a heap. -/
theorem HeapDown.done {f : Nat → Nat} {n i : Nat} (h : HeapDown f n i)
    (hd : ∀ j, 0 < j → j < n → (j - 1) / 2 = i → f i ≤ f j) : Heap f n := by
  intro j h0 hj
  by_cases hp : (j - 1) / 2 = i
  · rw [hp]; exact hd j h0 hj hp
  · exact h.par j h0 hj hp

/-! ## The queue's array

`T` is a translation's `Event`: `EventEnc` is what the proofs use of it, its place `key` in the event
order and that its two fields, stored one by one, are the event. The propositions are about the bytes of
the local array `heap`, whose slots from the length on may be undefined. The `@[fsym]` theorems are what
the generated code's writes do to them. -/

section Array

open Zig

/-- The events of a translation: 16 bytes, the time at byte 0 and the sequence number at byte 8. -/
class EventEnc (T : Type) [Enc T] [Inhabited T] (key : outParam (T → Nat))
    (mk : outParam (BitVec 64 → BitVec 32 → T)) : Prop where
  size : Enc.size T = 16
  lawful : LawfulEnc T
  key_mk : ∀ t s, key (mk t s) = eventKey t s
  decode : ∀ (bs : Array Byte) (t : BitVec 64) (s : BitVec 32), Enc.decodeAt bs 0 = pure t →
    Enc.decodeAt bs 8 = pure s → (Enc.decode bs : Result T) = pure (mk t s)

variable {T : Type} [Enc T] [Inhabited T] (key : T → Nat)

/-- The key of slot `i`. -/
noncomputable def slot (bs : Array Byte) (i : Nat) : Nat := key (itemAt T bs i)

/-- The first `n` slots are a heap of events. -/
structure Queued (bs : Array Byte) (n : Nat) : Prop where
  items : ∀ i, i < n → HasItem T bs i
  heap : Heap (slot key bs) n

/-- The first `n` slots hold events, and the one at `i` is on its way up. -/
structure Rising (bs : Array Byte) (n i : Nat) : Prop where
  items : ∀ i, i < n → HasItem T bs i
  heap : HeapUp (slot key bs) n i

/-- The first `n` slots hold events, and the one at `i` is on its way down. -/
structure Sinking (bs : Array Byte) (n i : Nat) : Prop where
  items : ∀ i, i < n → HasItem T bs i
  heap : HeapDown (slot key bs) n i

/-- The first `n` slots are a heap of the first `n` generated events from the state `x`. -/
structure Filled (bs : Array Byte) (n : Nat) (x : BitVec 64) : Prop extends Queued key bs n where
  keys : sortedKeys (slot key bs) n = sortedKeys (genKey x) n

/-- The key of the last popped event, `0` before the first pop. -/
@[fsym_arith] def lastKey : Option T → Nat
  | none => 0
  | some e => key e

/-- The first `n` slots are a heap; the hash of the popped events is `h`, that of all is `H`, and the
last popped event `last` is not after the first that is left. -/
structure Draining (bs : Array Byte) (n : Nat) (h : BitVec 64) (last : Option T) (H : BitVec 64) :
    Prop extends Queued key bs n where
  hash : hashKeys h (sortedKeys (slot key bs) n) = H
  order : n = 0 ∨ lastKey key last ≤ key (itemAt T bs 0)

variable {key} {mk : BitVec 64 → BitVec 32 → T} {bs bs' : Array Byte} {n i j m : Nat}

@[fsym] theorem Queued.hasItem (h : Queued key bs n) (hj : j < n) : HasItem T bs j := h.items j hj
@[fsym] theorem Rising.hasItem (h : Rising key bs n i) (hj : j < n) : HasItem T bs j := h.items j hj
@[fsym] theorem Sinking.hasItem (h : Sinking key bs n i) (hj : j < n) : HasItem T bs j := h.items j hj

theorem itemAt_congr (h : itemBytes T bs' j = itemBytes T bs j) : itemAt T bs' j = itemAt T bs j := by
  unfold itemAt HasItem; rw [h]

/-! ### The event is in its place -/

@[fsym] theorem Rising.root (h : Rising key bs n i) (h0 : i = 0) : Queued key bs n :=
  ⟨h.items, h.heap.done (.inl h0)⟩

@[fsym] theorem Rising.stop (h : Rising key bs n i) (_ : HasItem T bs j) (hj : j = (i - 1) / 2)
    (hle : key (itemAt T bs j) ≤ key (itemAt T bs i)) : Queued key bs n :=
  ⟨h.items, h.heap.done (.inr (hj ▸ hle))⟩

private theorem Sinking.done (h : Sinking key bs n i)
    (h1 : 2 * i + 1 < n → slot key bs i ≤ slot key bs (2 * i + 1))
    (h2 : 2 * i + 2 < n → slot key bs i ≤ slot key bs (2 * i + 2)) : Queued key bs n :=
  ⟨h.items, h.heap.done fun j h0 hj hq => by
    rcases (by omega : j = 2 * i + 1 ∨ j = 2 * i + 2) with rfl | rfl
    · exact h1 hj
    · exact h2 hj⟩

@[fsym] theorem Sinking.leaf (h : Sinking key bs n i) (hl : n ≤ 2 * i + 1) : Queued key bs n :=
  h.done (fun _ => by omega) (fun _ => by omega)

@[fsym] theorem Sinking.stop_left (h : Sinking key bs n i) (hr : n ≤ 2 * i + 2) (_ : HasItem T bs j)
    (hl : j = 2 * i + 1) (hle : key (itemAt T bs i) ≤ key (itemAt T bs j)) : Queued key bs n :=
  h.done (fun _ => hl ▸ hle) (fun _ => by omega)

@[fsym] theorem Sinking.stop (h : Sinking key bs n i) (_ : HasItem T bs j) (hl : j = 2 * i + 1)
    (_ : HasItem T bs m) (hr : m = 2 * i + 2) (h1 : key (itemAt T bs i) ≤ key (itemAt T bs j))
    (h2 : key (itemAt T bs i) ≤ key (itemAt T bs m)) : Queued key bs n :=
  h.done (fun _ => hl ▸ h1) (fun _ => hr ▸ h2)

/-! ### An exchange of two events -/

section Swap

variable [E : EventEnc T key mk]
include E

/-- The bytes after the events at `i` and `j` are exchanged, as the generated code writes them. -/
noncomputable abbrev swapped (T : Type) [Enc T] [Inhabited T] (bs : Array Byte) (i j : Nat) : Array Byte :=
  writeBytes (writeBytes bs (Enc.size T * i) (Enc.encode (itemAt T bs j))) (Enc.size T * j)
    (Enc.encode (itemAt T bs i))

theorem swapped_size (hs : bs.size = 512) (hi : i < 32) (hj : j < 32) :
    (swapped T bs i j).size = 512 := by
  have := E.lawful; have hz := E.size
  have mi : Enc.size T * i = 16 * i := by rw [hz]
  have mj : Enc.size T * j = 16 * j := by rw [hz]
  have h1 := LawfulEnc.size_encode (itemAt T bs i)
  have h2 := LawfulEnc.size_encode (itemAt T bs j)
  have e := writeBytes_size bs (Enc.size T * i) (Enc.encode (itemAt T bs j)) (by omega)
  rw [writeBytes_size _ _ _ (by omega), e, hs]

theorem decode_swapped_right (hs : bs.size = 512) (hi : i < 32) (hj : j < 32) :
    Enc.decode (itemBytes T (swapped T bs i j) j) = pure (itemAt T bs i) := by
  have := E.lawful; have hz := E.size
  have mi : Enc.size T * i = 16 * i := by rw [hz]
  have mj : Enc.size T * j = 16 * j := by rw [hz]
  have h2 := LawfulEnc.size_encode (itemAt T bs j)
  exact decode_itemBytes_write rfl (by rw [writeBytes_size _ _ _ (by omega)]; omega)

theorem decode_swapped_left (hs : bs.size = 512) (hi : i < 32) (hj : j < 32) (hij : i ≠ j) :
    Enc.decode (itemBytes T (swapped T bs i j) i) = pure (itemAt T bs j) := by
  have := E.lawful; have hz := E.size
  have mi : Enc.size T * i = 16 * i := by rw [hz]
  have mj : Enc.size T * j = 16 * j := by rw [hz]
  have h1 := LawfulEnc.size_encode (itemAt T bs i)
  have h2 := LawfulEnc.size_encode (itemAt T bs j)
  have e := writeBytes_size bs (Enc.size T * i) (Enc.encode (itemAt T bs j)) (by omega)
  rw [swapped, itemBytes_write_other (by omega) (by omega) (by omega)]
  exact decode_itemBytes_write rfl (by omega)

theorem itemBytes_swapped (hs : bs.size = 512) (hi : i < 32) (hj : j < 32) {k : Nat} (hk : k < 32)
    (hki : k ≠ i) (hkj : k ≠ j) : itemBytes T (swapped T bs i j) k = itemBytes T bs k := by
  have := E.lawful; have hz := E.size
  have mk' : Enc.size T * k = 16 * k := by rw [hz]
  have mi : Enc.size T * i = 16 * i := by rw [hz]
  have mj : Enc.size T * j = 16 * j := by rw [hz]
  have h1 := LawfulEnc.size_encode (itemAt T bs i)
  have h2 := LawfulEnc.size_encode (itemAt T bs j)
  have e := writeBytes_size bs (Enc.size T * i) (Enc.encode (itemAt T bs j)) (by omega)
  rw [swapped, itemBytes_write_other (by omega) (by omega) (by omega),
    itemBytes_write_other (by omega) (by omega) (by omega)]

/-- What an exchange does to the slots. -/
theorem slot_swapped (hs : bs.size = 512) (hi : i < 32) (hj : j < 32) (hij : i ≠ j) :
    slot key (swapped T bs i j) i = slot key bs j ∧ slot key (swapped T bs i j) j = slot key bs i ∧
      ∀ k, k < 32 → k ≠ i → k ≠ j → slot key (swapped T bs i j) k = slot key bs k :=
  ⟨congrArg key (itemAt_of_decode (decode_swapped_left hs hi hj hij)),
    congrArg key (itemAt_of_decode (decode_swapped_right hs hi hj)),
    fun _ hk hki hkj => congrArg key (itemAt_congr (itemBytes_swapped hs hi hj hk hki hkj))⟩

theorem hasItem_swapped (hs : bs.size = 512) (hi : i < 32) (hj : j < 32) (hij : i ≠ j)
    (h : ∀ k, k < n → HasItem T bs k) (hn : n ≤ 32) : ∀ k, k < n → HasItem T (swapped T bs i j) k := by
  intro k hk
  by_cases hki : k = i
  · subst hki; exact .of_decode (decode_swapped_left hs hi hj hij)
  · by_cases hkj : k = j
    · subst hkj; exact .of_decode (decode_swapped_right hs hi hj)
    · unfold HasItem; rw [itemBytes_swapped hs hi hj (by omega) hki hkj]; exact h k hk

/-- An exchange keeps the keys. -/
@[fsym_arith] theorem sortedKeys_swapped {o o' : Nat} (hs : bs.size = 512) (hn : n ≤ 32) (hi : i < n)
    (hj : j < n) (hij : i ≠ j) (ho : o = 16 * i) (ho' : o' = 16 * j) :
    sortedKeys (slot key (writeBytes (writeBytes bs o (Enc.encode (itemAt T bs j))) o'
      (Enc.encode (itemAt T bs i)))) n = sortedKeys (slot key bs) n := by
  rw [← E.size] at ho ho'
  subst ho ho'
  have h := slot_swapped (key := key) hs (by omega : i < 32) (by omega : j < 32) hij
  exact sortedKeys_swap hi hj h.1 h.2.1 fun k hk => h.2.2 k (by omega)

/-! ### Up -/

/-- The event at `i` is before its parent at `j`: they are exchanged. -/
@[fsym] theorem Rising.up (h : Rising key bs n i) (hs : bs.size = 512) (hn : n ≤ 32) (h0 : 0 < i)
    (hi : i < n) (hj : j = (i - 1) / 2) (hlt : key (itemAt T bs i) < key (itemAt T bs j)) :
    Rising key (swapped T bs i j) n j := by
  subst hj
  have e := slot_swapped (key := key) hs (by omega : i < 32) (by omega : (i - 1) / 2 < 32) (by omega)
  exact ⟨hasItem_swapped hs (by omega) (by omega) (by omega) h.items hn,
    h.heap.up h0 hi hlt e.1 e.2.1 fun k hk => e.2.2 k (by omega)⟩

/-! ### Down -/

private theorem Sinking.down (h : Sinking key bs n i) (hs : bs.size = 512) (hn : n ≤ 32) (hm : m < n)
    (hp : m = 2 * i + 1 ∨ m = 2 * i + 2) (hlt : slot key bs m < slot key bs i)
    (h1 : 2 * i + 1 < n → slot key bs m ≤ slot key bs (2 * i + 1))
    (h2 : 2 * i + 2 < n → slot key bs m ≤ slot key bs (2 * i + 2)) :
    Sinking key (swapped T bs i m) n m := by
  have e := slot_swapped (key := key) hs (by omega : i < 32) (by omega : m < 32) (by omega)
  refine ⟨hasItem_swapped hs (by omega) (by omega) (by omega) h.items hn,
    h.heap.down (by omega) hm (by omega) hlt (fun j h0 hj hq => ?_) e.1 e.2.1 fun k hk => e.2.2 k (by omega)⟩
  rcases (by omega : j = 2 * i + 1 ∨ j = 2 * i + 2) with rfl | rfl
  · exact h1 hj
  · exact h2 hj

/-- The left child is the only one, and is before the event. -/
@[fsym] theorem Sinking.left_only (h : Sinking key bs n i) (hs : bs.size = 512) (hn : n ≤ 32)
    (hm : m < n) (hl : m = 2 * i + 1) (hr : n ≤ 2 * i + 2)
    (hlt : key (itemAt T bs m) < key (itemAt T bs i)) : Sinking key (swapped T bs i m) n m :=
  h.down hs hn hm (.inl hl) hlt (fun _ => hl ▸ Nat.le_refl _) (fun _ => by omega)

/-- The left child is before the event and not after the right one. -/
@[fsym] theorem Sinking.left (h : Sinking key bs n i) (hs : bs.size = 512) (hn : n ≤ 32) (hm : m < n)
    (hl : m = 2 * i + 1) (_ : HasItem T bs j) (hr : j = 2 * i + 2)
    (hlt : key (itemAt T bs m) < key (itemAt T bs i)) (hle : key (itemAt T bs m) ≤ key (itemAt T bs j)) :
    Sinking key (swapped T bs i m) n m :=
  h.down hs hn hm (.inl hl) hlt (fun _ => hl ▸ Nat.le_refl _) (fun _ => hr ▸ hle)

/-- The right child is before the event and before the left one. -/
@[fsym] theorem Sinking.right (h : Sinking key bs n i) (hs : bs.size = 512) (hn : n ≤ 32) (hm : m < n)
    (hr : m = 2 * i + 2) (_ : HasItem T bs j) (hl : j = 2 * i + 1)
    (hlt : key (itemAt T bs m) < key (itemAt T bs i)) (hle : key (itemAt T bs m) ≤ key (itemAt T bs j)) :
    Sinking key (swapped T bs i m) n m :=
  h.down hs hn hm (.inr hr) hlt (fun _ => hl ▸ hle) (fun _ => hr ▸ Nat.le_refl _)

end Swap

/-! ### A push -/

section Push

variable [E : EventEnc T key mk]
include E

/-- The bytes after an event's two fields are stored in slot `n`, as the generated code writes them. -/
abbrev pushed (bs : Array Byte) (n o : Nat) (t : BitVec 64) (s : BitVec 32) : Array Byte :=
  writeBytes (writeBytes bs n (Enc.encode t)) o (Enc.encode s)

theorem pushed_items (hs : bs.size = 512) (hn : n < 32) (t : BitVec 64) (s : BitVec 32) :
    slot key (pushed bs (16 * n) (16 * n + 8) t s) n = eventKey t s ∧
      HasItem T (pushed bs (16 * n) (16 * n + 8) t s) n ∧
      ∀ k, k < n → itemBytes T (pushed bs (16 * n) (16 * n + 8) t s) k = itemBytes T bs k := by
  have := E.lawful; have hz := E.size
  have ht : (Enc.encode t).size = 8 := LawfulEnc.size_encode t
  have hq : (Enc.encode s).size = 4 := LawfulEnc.size_encode s
  have e := writeBytes_size bs (16 * n) (Enc.encode t) (by omega)
  have hd : Enc.decode (itemBytes T (pushed bs (16 * n) (16 * n + 8) t s) n) = pure (mk t s) := by
    apply E.decode
    · show Enc.decode (Array.extract _ 0 (0 + 8)) = _
      rw [itemBytes, hz, Array.extract_extract, show 16 * n + 0 = 16 * n by omega,
        show Min.min (16 * n + (0 + 8)) (16 * n + 16) = 16 * n + 8 by omega,
        extract_writeBytes_disjoint _ _ _ _ _ (by omega) (by omega) (by omega)]
      have h := extract_writeBytes bs (16 * n) (Enc.encode t) (by omega)
      rw [ht] at h; rw [h]; exact LawfulEnc.decode_encode t
    · show Enc.decode (Array.extract _ 8 (8 + 4)) = _
      rw [itemBytes, hz, Array.extract_extract,
        show Min.min (16 * n + (8 + 4)) (16 * n + 16) = 16 * n + 8 + 4 by omega]
      have h := extract_writeBytes (writeBytes bs (16 * n) (Enc.encode t)) (16 * n + 8) (Enc.encode s)
        (by omega)
      rw [hq] at h; rw [h]; exact LawfulEnc.decode_encode s
  refine ⟨(congrArg key (itemAt_of_decode hd)).trans (E.key_mk t s), .of_decode hd, fun k hk => ?_⟩
  have mk' : Enc.size T * k = 16 * k := by rw [hz]
  rw [pushed, itemBytes_write_other (by omega) (by omega) (by omega),
    itemBytes_write_other (by omega) (by omega) (by omega)]

/-- An event stored after the last one is on its way up. -/
@[fsym] theorem Queued.push {t : BitVec 64} {s : BitVec 32} {o o' : Nat} (h : Queued key bs n)
    (hs : bs.size = 512) (hn : n < 32) (ho : o = 16 * n) (ho' : o' = 16 * n + 8) (hm : m = n + 1) :
    Rising key (pushed bs o o' t s) m n := by
  subst ho ho' hm
  obtain ⟨-, h1, h2⟩ := pushed_items (key := key) hs hn t s
  refine ⟨fun k hk => ?_, h.heap.push fun k hk => congrArg key (itemAt_congr (h2 k hk))⟩
  by_cases hkn : k = n
  · subst hkn; exact h1
  · unfold HasItem; rw [h2 k (by omega)]; exact h.items k (by omega)

/-- The generator's next event has gone up: one more event is queued. -/
@[fsym] theorem Filled.push {x y : BitVec 64} {t : BitVec 64} {s : BitVec 32} {o o' : Nat}
    (h : Filled key bs n x) (hq : Queued key bs' m) (hs : bs.size = 512) (hn : n < 32)
    (hk : sortedKeys (slot key bs') m = sortedKeys (slot key (pushed bs o o' t s)) m)
    (ho : o = 16 * n) (ho' : o' = 16 * n + 8) (hm : m = n + 1)
    (hg : Generated x n y)
    (ht : t.toNat = (y ^^^ Zig.shl y 13#6 ^^^ Zig.shr false (y ^^^ Zig.shl y 13#6) 7#6 ^^^
      Zig.shl (y ^^^ Zig.shl y 13#6 ^^^ Zig.shr false (y ^^^ Zig.shl y 13#6) 7#6) 17#6).toNat % 8)
    (hq' : s.toNat = n) : Filled key bs' m x := by
  subst ho ho' hm
  have ht : eventKey t s = genKey x n := by
    rw [eventKey, genKey, ht, hq', (hg.step rfl rfl).eq]
  obtain ⟨h0, -, h2⟩ := pushed_items (key := key) hs hn t s
  refine ⟨hq, hk.trans ?_⟩
  have a := h.keys
  unfold sortedKeys at a ⊢
  simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, h0, ht]
  apply mergeSort_eq_of_perm
  refine List.Perm.append_right _ ?_
  have hc : (List.range n).map (slot key (pushed bs (16 * n) (16 * n + 8) t s)) =
      (List.range n).map (slot key bs) :=
    List.map_congr_left fun k hk => congrArg key (itemAt_congr (h2 k (List.mem_range.mp hk)))
  rw [hc]
  exact ((List.mergeSort_perm _ _).symm.trans (List.Perm.of_eq a)).trans (List.mergeSort_perm _ _)

end Push

/-! ### A pop -/

@[fsym] theorem Filled.empty {x : BitVec 64} (hn : n = 0) : Filled key bs n x := by
  subst hn; exact ⟨⟨fun _ h => absurd h (by omega), fun _ _ h => absurd h (by omega)⟩, rfl⟩

@[fsym] theorem Filled.drain {x h : BitVec 64} (hf : Filled key bs n x) (hi : i = n) (hj : j = n) :
    Draining key bs i h Option.none (hashKeys h (sortedKeys (genKey x) j)) := by
  subst hi hj
  exact ⟨hf.toQueued, by rw [hf.keys], .inr (Nat.zero_le _)⟩

@[fsym] theorem Draining.hasItem {h H : BitVec 64} {last : Option T} (hd : Draining key bs n h last H)
    (hj : j < n) : HasItem T bs j := hd.items j hj

/-- No event is left: the hash (`Draining.hash`) is that of the popped ones. -/
@[fsym_arith] theorem hashKeys_none {h : BitVec 64} {f : Nat → Nat} (hn : n = 0) :
    hashKeys h (sortedKeys f n) = h := by
  subst hn; simp [sortedKeys, hashKeys]

section Pop

variable [E : EventEnc T key mk]
include E

/-- The slots after the event at `n` is stored at the root. -/
theorem moved_items (hs : bs.size = 512) :
    Enc.decode (itemBytes T (writeBytes bs 0 (Enc.encode (itemAt T bs n))) 0) = pure (itemAt T bs n) ∧
      ∀ k, k < 32 → k ≠ 0 →
        itemBytes T (writeBytes bs 0 (Enc.encode (itemAt T bs n))) k = itemBytes T bs k := by
  have := E.lawful; have hz := E.size
  have h1 := LawfulEnc.size_encode (itemAt T bs n)
  refine ⟨decode_itemBytes_write (by simp) (by omega), fun k hk h0 => ?_⟩
  have mk' : Enc.size T * k = 16 * k := by rw [hz]
  exact itemBytes_write_other (by omega) (by omega) (by omega)

/-- The last event moved to the root is on its way down. -/
@[fsym] theorem Draining.sink {h H : BitVec 64} {last : Option T} (hd : Draining key bs m h last H)
    (hm : m = n + 1) (hs : bs.size = 512) (hn : m ≤ 32) (hi : i = 0) :
    Sinking key (writeBytes bs 0 (Enc.encode (itemAt T bs n))) n i := by
  subst hm hi
  obtain ⟨h0, h1⟩ := moved_items (T := T) (n := n) hs
  refine ⟨fun k hk => ?_, hd.heap.pop fun k hk hk0 => congrArg key (itemAt_congr (h1 k (by omega) hk0))⟩
  by_cases hk0 : k = 0
  · subst hk0; exact .of_decode h0
  · unfold HasItem; rw [h1 k (by omega) hk0]; exact hd.items k (by omega)

/-- The event moved to the root has gone down: the least event is popped and hashed. -/
@[fsym] theorem Draining.pop {h h' H t w : BitVec 64} {last : Option T}
    (hd : Draining key bs m h last H) (hq : Queued key bs' n)
    (hm : m = n + 1) (hs : bs.size = 512) (hn : m ≤ 32)
    (hk : sortedKeys (slot key bs') n =
      sortedKeys (slot key (writeBytes bs 0 (Enc.encode (itemAt T bs n)))) n)
    (hh : h' = h) (hw : w.toNat < 2 ^ 32) (ht : key (itemAt T bs 0) = t.toNat * 2 ^ 32 + w.toNat) :
    Draining key bs' n (Zig.mulWrap (h' ^^^ (Zig.shl t 32#6 ||| w)) 1099511628211#64)
      (some (itemAt T bs 0)) H := by
  subst hm hh
  have hh : Zig.mulWrap (h' ^^^ (Zig.shl t 32#6 ||| w)) 1099511628211#64 =
      (h' ^^^ BitVec.ofNat 64 (key (itemAt T bs 0))) * 0x100000001b3#64 := by
    rw [ht, Zig.mulWrap, ← word_eq hw]
  obtain ⟨h0, h1⟩ := moved_items (T := T) (n := n) hs
  have hp := sortedKeys_pop (f := slot key bs)
    (g := slot key (writeBytes bs 0 (Enc.encode (itemAt T bs n)))) (n := n) hd.heap.min
    (congrArg key (itemAt_of_decode h0))
    fun k hk hk0 => congrArg key (itemAt_congr (h1 k (by omega) hk0))
  refine ⟨hq, ?_, ?_⟩
  · rw [← hd.hash, hp, hk, hh]; rfl
  · rcases Nat.eq_zero_or_pos n with hn0 | hi
    · exact .inl hn0
    refine .inr ?_
    have hmem : slot key bs' 0 ∈ sortedKeys (slot key bs') n := by
      unfold sortedKeys
      exact List.mem_mergeSort.mpr (List.mem_map.mpr ⟨0, List.mem_range.mpr hi, rfl⟩)
    have hmem' : slot key bs' 0 ∈ sortedKeys (slot key bs) (n + 1) := by
      rw [hp, ← hk]; exact List.mem_cons_of_mem _ hmem
    unfold sortedKeys at hmem'
    obtain ⟨j, hj, e⟩ := List.mem_map.mp (List.mem_mergeSort.mp hmem')
    exact Nat.le_trans (hd.heap.min j (List.mem_range.mp hj)) (Nat.le_of_eq e)

end Pop

end Array

end WasmCorrespondence
