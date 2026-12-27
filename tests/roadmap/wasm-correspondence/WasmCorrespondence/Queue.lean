import ZigLean.Sep.Inv.Sift

/-!
# T05: the event queue's contract and the binary heap behind it, for every target

`queueDrain seed n` is what `des_queue_drain` returns, stated without a heap, an array or a target:
the keys of the `n % 33` generated events in increasing order, folded by FNV-1a. The rest of the file is
what a push and a pop do to the bytes of the array that holds the heap, which every translation's loop
invariants (`V0_17_1/X64/Queue.lean` and its instances) use: it names no translation and no pointer width.
The heap itself, and the loops that repair its order, are the library's (`ZigLean/Sep/Inv/Sift.lean`).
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

variable {T : Type}

/-- The comparison of two items by their keys: what a translation's `before` returns. Irreducible: the walks of the
heap's loops keep it folded. -/
@[irreducible] def byKey (key : T → Nat) (a b : T) : Bool := decide (key a < key b)

theorem byKey_eq {key : T → Nat} {a b : T} : byKey key a b = decide (key a < key b) := by
  unfold byKey; rfl

@[fsym_arith] theorem byKey_true {key : T → Nat} {a b : T} : byKey key a b = true ↔ key a < key b := by
  rw [byKey_eq, decide_eq_true_eq]

@[fsym_arith] theorem byKey_false {key : T → Nat} {a b : T} : byKey key a b = false ↔ key b ≤ key a := by
  rw [byKey_eq, decide_eq_false_iff_not, Nat.not_lt]

instance {key : T → Nat} : WeakOrder (byKey key) := .of_key key fun _ _ => byKey_eq

variable [Enc T] [Inhabited T] (key : T → Nat)

/-- The key of slot `i`. -/
noncomputable def slot (bs : Array Byte) (i : Nat) : Nat := key (itemAt T bs i)

/-- The first `n` slots are a heap of events. -/
structure Queued (bs : Array Byte) (n : Nat) : Prop where
  items : HasItems T bs n
  heap : HeapOrder (byKey key) (itemAt T bs) n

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

/-- The same items in another order: the same keys in order. -/
theorem sortedKeys_perm {f g : Nat → T} (h : ((List.range n).map g).Perm ((List.range n).map f)) :
    sortedKeys (fun i => key (g i)) n = sortedKeys (fun i => key (f i)) n := by
  apply mergeSort_eq_of_perm
  simpa [List.map_map, Function.comp_def] using h.map key

theorem Queued.least (h : Queued key bs n) (hi : i < n) : slot key bs 0 ≤ slot key bs i := by
  have := h.heap.root_le hi
  simp only [byKey_eq, decide_eq_false_iff_not] at this
  exact Nat.le_of_not_lt this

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

/-- An event stored after the last one: the slots up to it hold events. -/
@[fsym] theorem Queued.push {t : BitVec 64} {s : BitVec 32} {o o' : Nat} (h : Queued key bs n)
    (hs : bs.size = 512) (hn : n < 32) (ho : o = 16 * n) (ho' : o' = 16 * n + 8) (hm : m = n + 1) :
    HasItems T (pushed bs o o' t s) m := by
  subst ho ho' hm
  obtain ⟨-, h1, h2⟩ := pushed_items (key := key) hs hn t s
  refine ⟨fun k hk => ?_⟩
  by_cases hkn : k = n
  · subst hkn; exact h1
  · unfold HasItem; rw [h2 k (by omega)]; exact h.items.item k (by omega)

/-- The generator's next event has gone up: one more event is queued. -/
@[fsym] theorem Filled.push {x y : BitVec 64} {t : BitVec 64} {s : BitVec 32} {o o' : Nat}
    (h : Filled key bs n x)
    (hu : SiftedUp (byKey key) (itemAt T (pushed bs o o' t s)) i (itemAt T bs'))
    (hk : KeepsItems T (pushed bs o o' t s) bs') (hi : i = n) (hs : bs.size = 512) (hn : n < 32)
    (ho : o = 16 * n) (ho' : o' = 16 * n + 8) (hm : m = n + 1)
    (hg : Generated x n y)
    (ht : t.toNat = (y ^^^ Zig.shl y 13#6 ^^^ Zig.shr false (y ^^^ Zig.shl y 13#6) 7#6 ^^^
      Zig.shl (y ^^^ Zig.shl y 13#6 ^^^ Zig.shr false (y ^^^ Zig.shl y 13#6) 7#6) 17#6).toNat % 8)
    (hq' : s.toNat = n) : Filled key bs' m x := by
  have hq := h.toQueued.push (t := t) (s := s) hs hn ho ho' hm
  subst hi ho ho' hm
  have ht : eventKey t s = genKey x i := by
    rw [eventKey, genKey, ht, hq', (hg.step rfl rfl).eq]
  obtain ⟨h0, -, h2⟩ := pushed_items (key := key) hs hn t s
  refine ⟨⟨hk.hasItems hq (Nat.le_refl _), hu.heap (h.heap.push fun k hk => itemAt_congr (h2 k hk)) (by omega)⟩,
    (sortedKeys_perm (hu.perm (Nat.lt_succ_self i))).trans ?_⟩
  have a := h.keys
  show sortedKeys (slot key (pushed bs (16 * i) (16 * i + 8) t s)) (i + 1) = _
  unfold sortedKeys at a ⊢
  simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, h0, ht]
  apply mergeSort_eq_of_perm
  refine List.Perm.append_right _ ?_
  have hc : (List.range i).map (slot key (pushed bs (16 * i) (16 * i + 8) t s)) =
      (List.range i).map (slot key bs) :=
    List.map_congr_left fun k hk => congrArg key (itemAt_congr (h2 k (List.mem_range.mp hk)))
  rw [hc]
  exact ((List.mergeSort_perm _ _).symm.trans (List.Perm.of_eq a)).trans (List.mergeSort_perm _ _)

end Push

/-! ### A pop -/

@[fsym] theorem Filled.empty {x : BitVec 64} (hn : n = 0) : Filled key bs n x := by
  subst hn; exact ⟨⟨⟨fun _ h => absurd h (by omega)⟩, ⟨fun _ _ h => absurd h (by omega)⟩⟩, rfl⟩

@[fsym] theorem Filled.drain {x h : BitVec 64} (hf : Filled key bs n x) (hi : i = n) (hj : j = n) :
    Draining key bs i h Option.none (hashKeys h (sortedKeys (genKey x) j)) := by
  subst hi hj
  exact ⟨hf.toQueued, by rw [hf.keys], .inr (Nat.zero_le _)⟩

@[fsym] theorem Draining.hasItem {h H : BitVec 64} {last : Option T} (hd : Draining key bs n h last H)
    (hj : j < n) : HasItem T bs j := hd.items.item j hj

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

/-- The last event moved to the root: the slots before it hold events. -/
@[fsym] theorem Draining.moved {h H : BitVec 64} {last : Option T} (hd : Draining key bs m h last H)
    (hm : m = n + 1) (hs : bs.size = 512) (hn : m ≤ 32) (hj : j = n) :
    HasItems T (writeBytes bs 0 (Enc.encode (itemAt T bs n))) j := by
  subst hm hj
  obtain ⟨h0, h1⟩ := moved_items (T := T) (n := j) hs
  refine ⟨fun k hk => ?_⟩
  by_cases hk0 : k = 0
  · subst hk0; exact .of_decode h0
  · unfold HasItem; rw [h1 k (by omega) hk0]; exact hd.items.item k (by omega)

/-- The event moved to the root has gone down: the least event is popped and hashed. -/
@[fsym] theorem Draining.pop {h h' H t w : BitVec 64} {last : Option T}
    (hd : Draining key bs m h last H)
    (hu : SiftedDown (byKey key) n (itemAt T (writeBytes bs 0 (Enc.encode (itemAt T bs j)))) i (itemAt T bs'))
    (hk : KeepsItems T (writeBytes bs 0 (Enc.encode (itemAt T bs j))) bs')
    (hm : m = n + 1) (hj : j = n) (hi : i = 0) (hs : bs.size = 512) (hn : m ≤ 32)
    (hh : h' = h) (hw : w.toNat < 2 ^ 32) (ht : key (itemAt T bs 0) = t.toNat * 2 ^ 32 + w.toNat) :
    Draining key bs' n (Zig.mulWrap (h' ^^^ (Zig.shl t 32#6 ||| w)) 1099511628211#64)
      (some (itemAt T bs 0)) H := by
  subst hj hi
  have hm' := hd.moved hm hs hn rfl
  subst hm hh
  have hh : Zig.mulWrap (h' ^^^ (Zig.shl t 32#6 ||| w)) 1099511628211#64 =
      (h' ^^^ BitVec.ofNat 64 (key (itemAt T bs 0))) * 0x100000001b3#64 := by
    rw [ht, Zig.mulWrap, ← word_eq hw]
  obtain ⟨h0, h1⟩ := moved_items (T := T) (n := j) hs
  have hq : Queued key bs' j := ⟨hk.hasItems hm' (Nat.le_refl _),
    hu.heap (hd.heap.pop (Nat.le_succ j) fun k hk hk0 => itemAt_congr (h1 k (by omega) hk0))⟩
  have hs' : sortedKeys (slot key bs') j = sortedKeys (slot key (writeBytes bs 0 (Enc.encode (itemAt T bs j)))) j :=
    sortedKeys_perm hu.perm
  have hp := sortedKeys_pop (f := slot key bs)
    (g := slot key (writeBytes bs 0 (Enc.encode (itemAt T bs j)))) (n := j) (fun _ hi => hd.toQueued.least hi)
    (congrArg key (itemAt_of_decode h0))
    fun k hk hk0 => congrArg key (itemAt_congr (h1 k (by omega) hk0))
  refine ⟨hq, ?_, ?_⟩
  · rw [← hd.hash, hp, hs', hh]; rfl
  · rcases Nat.eq_zero_or_pos j with hn0 | hi
    · exact .inl hn0
    refine .inr ?_
    have hmem : slot key bs' 0 ∈ sortedKeys (slot key bs') j := by
      unfold sortedKeys
      exact List.mem_mergeSort.mpr (List.mem_map.mpr ⟨0, List.mem_range.mpr hi, rfl⟩)
    have hmem' : slot key bs' 0 ∈ sortedKeys (slot key bs) (j + 1) := by
      rw [hp, ← hs']; exact List.mem_cons_of_mem _ hmem
    unfold sortedKeys at hmem'
    obtain ⟨k, hk, e⟩ := List.mem_map.mp (List.mem_mergeSort.mp hmem')
    exact Nat.le_trans (hd.toQueued.least (List.mem_range.mp hk)) (Nat.le_of_eq e)

end Pop

end Array

end WasmCorrespondence
