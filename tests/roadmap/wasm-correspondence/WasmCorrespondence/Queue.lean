import ZigLean.Sep.Inv.Contents

/-!
# T05: the event queue's contract and what its loops still compute, for every target

`queueDrain seed n` is what `des_queue_drain` returns, stated without a heap, an array or a target:
the keys of the `n % 33` generated events in increasing order, folded by FNV-1a. The rest of the file is
what the program still computes from the events that the queue holds, by which every translation's loop invariants
are generated (`V0_17_1/X64/Order.lean` and its instances): it names no translation and no pointer width.
The heap itself, and what the loops do to it, are the library's (`ZigLean/Sep/Inv/Sift.lean`, `Contents.lean`).
-/

namespace WasmCorrespondence

/-! ## The contract -/

/-- One xorshift step on `u64`. -/
def xorshift (x : BitVec 64) : BitVec 64 :=
  let a := x ^^^ x <<< 13
  let b := a ^^^ a >>> 7
  b ^^^ b <<< 17

/-- The step with the program's shifts. -/
@[fsym_arith] theorem xorshift_eq (x : BitVec 64) : xorshift x =
    x ^^^ Zig.shl x 13#6 ^^^ Zig.shr false (x ^^^ Zig.shl x 13#6) 7#6 ^^^
      Zig.shl (x ^^^ Zig.shl x 13#6 ^^^ Zig.shr false (x ^^^ Zig.shl x 13#6) 7#6) 17#6 := rfl

/-- The generator's state after `n` steps from `x`. -/
def xorshifts (x : BitVec 64) : Nat → BitVec 64
  | 0 => x
  | n + 1 => xorshift (xorshifts x n)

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

/-- The word that the program hashes: the time shifted over the sequence number. -/
theorem eventWord (t : BitVec 64) (s : BitVec 32) :
    BitVec.ofNat 64 (eventKey t s) = Zig.shl t 32#6 ||| s.setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  have hs := s.isLt
  have h := Nat.shiftLeft_add_eq_or_of_lt (show s.toNat < 2 ^ 32 from hs) (t.toNat % 2 ^ 32)
  have e : (Zig.shl t 32#6).toNat = (t.toNat % 2 ^ 32) <<< 32 := by
    show (t <<< 32).toNat = _
    simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  rw [BitVec.toNat_or, e, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans hs (by decide)), ← h, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, eventKey]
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

/-! ## What the program still computes

`air2lean-invgen` reads the invariants of the two loops from these functions (`Order.lean` gives a translation's own):
each iteration keeps the value of the function at the events that the queue holds. They name no heap, no array and no
index. -/

section Events

open Zig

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

/-- The hash `h` with the keys that are popped, as `hashKeys`; all ones where a key is before the last one, `last` (the
program's own check of the order). -/
def popKeys : Nat → BitVec 64 → List Nat → BitVec 64
  | _, h, [] => h
  | last, h, k :: ks =>
    if last ≤ k then popKeys k ((h ^^^ BitVec.ofNat 64 k) * 0x100000001b3#64) ks else 0xffffffffffffffff#64

/-- The key of the last popped event, `0` before the first pop. -/
@[fsym_arith] def lastKey (key : T → Nat) : Option T → Nat
  | none => 0
  | some e => key e

/-- What popping the events `c` in the event order makes of the hash `h`, after the event `last`. -/
def drainFrom (key : T → Nat) (last : Option T) (h : BitVec 64) (c : List T) : BitVec 64 :=
  popKeys (lastKey key last) h (c.map key).mergeSort

/-- What pushing `k` more events, from the generator's state `x` and the sequence number `seq` on, and then popping all
makes of the events `c`. -/
def fillFrom (key : T → Nat) (mk : BitVec 64 → BitVec 32 → T) : Nat → BitVec 64 → BitVec 32 → List T → BitVec 64
  | 0, _, _, c => drainFrom key none 0xcbf29ce484222325#64 c
  | k + 1, x, seq, c => fillFrom key mk k (xorshift x) (seq + 1) (mk (xorshift x % 8#64) seq :: c)

variable {key : T → Nat} {mk : BitVec 64 → BitVec 32 → T}

theorem drainFrom_perm {last : Option T} {h : BitVec 64} {c c' : List T} (hc : c.Perm c') :
    drainFrom key last h c = drainFrom key last h c' := by
  rw [drainFrom, drainFrom, mergeSort_eq_of_perm (hc.map key)]

theorem fillFrom_perm {k : Nat} {x : BitVec 64} {seq : BitVec 32} {c c' : List T} (hc : c.Perm c') :
    fillFrom key mk k x seq c = fillFrom key mk k x seq c' := by
  induction k generalizing x seq c c' with
  | zero => exact drainFrom_perm hc
  | succ k ih => exact ih (hc.cons _)

/-- A least event is the next one. -/
theorem drainFrom_least {last : Option T} {h : BitVec 64} {e : T} {c : List T} (hl : Least (byKey key) e c) :
    drainFrom key last h (e :: c) = if lastKey key last ≤ key e then
      drainFrom key (some e) ((h ^^^ BitVec.ofNat 64 (key e)) * 0x100000001b3#64) c else 0xffffffffffffffff#64 := by
  have hs : ((e :: c).map key).mergeSort = key e :: (c.map key).mergeSort := by
    rw [List.map_cons, mergeSort_eq_of_perm (List.Perm.cons (key e) (List.mergeSort_perm (c.map key) _).symm)]
    apply List.mergeSort_of_pairwise
    refine List.Pairwise.cons (fun k hk => ?_) (List.pairwise_mergeSort le_trans' le_total' _)
    simp only [List.mem_mergeSort, List.mem_map] at hk
    obtain ⟨b, hb, rfl⟩ := hk
    exact decide_eq_true (byKey_false.mp (hl.le b hb))
  rw [drainFrom, hs, popKeys, drainFrom, lastKey]

theorem popKeys_sorted {last : Nat} {h : BitVec 64} {ks : List Nat} (hs : (last :: ks).Pairwise (· ≤ ·)) :
    popKeys last h ks = hashKeys h ks := by
  induction ks generalizing last h with
  | nil => rfl
  | cons k ks ih =>
    rw [popKeys, ite_eq_left ((List.pairwise_cons.mp hs).1 k (List.mem_cons_self ..)), ih (List.pairwise_cons.mp hs).2]
    rfl

theorem fillFrom_eq (hk : ∀ t s, key (mk t s) = eventKey t s) {x : BitVec 64} {c : List T} (k i : Nat)
    (h : i + k < 2 ^ 32) : fillFrom key mk k (xorshifts x i) (BitVec.ofNat 32 i) c =
      popKeys 0 0xcbf29ce484222325#64 (((List.range' i k).map (genKey x) ++ c.map key).mergeSort) := by
  induction k generalizing i c with
  | zero => rfl
  | succ k ih =>
    have e : key (mk (xorshifts x (i + 1) % 8#64) (BitVec.ofNat 32 i)) = genKey x i := by
      have : i % 2 ^ 32 = i := Nat.mod_eq_of_lt (by omega)
      simp [hk, eventKey, genKey, BitVec.toNat_umod, this]
    have hs : BitVec.ofNat 32 i + 1 = BitVec.ofNat 32 (i + 1) := by simp [BitVec.ofNat_add]
    show fillFrom key mk k (xorshifts x (i + 1)) (BitVec.ofNat 32 i + 1) _ = _
    rw [hs, ih (i + 1) (by omega), List.map_cons]
    show popKeys 0 _ (List.mergeSort (_ ++ key (mk (xorshifts x (i + 1) % 8#64) (BitVec.ofNat 32 i)) :: _)) = _
    rw [e, List.range'_succ, List.map_cons, mergeSort_eq_of_perm List.perm_middle]
    rfl

/-- **The program's result**: all events pushed on an empty queue, and popped. -/
theorem queueDrain_eq (hk : ∀ t s, key (mk t s) = eventKey t s) (seed n : BitVec 64) :
    queueDrain seed n = fillFrom key mk (n.toNat % 33) (seed ||| 1#64) 0#32 [] := by
  have h := fillFrom_eq hk (x := seed ||| 1#64) (c := []) (n.toNat % 33) 0 (by omega)
  rw [show (0#32 : BitVec 32) = BitVec.ofNat 32 0 from rfl]
  refine Eq.trans ?_ h.symm
  rw [popKeys_sorted, List.map_nil, List.append_nil, queueDrain, sortedKeys, List.range_eq_range']
  exact List.Pairwise.cons (fun _ _ => Nat.zero_le _) ((List.pairwise_mergeSort le_trans' le_total' _).imp (by simp))

end Events

end WasmCorrespondence
