import ZigLean.Sep.Mem.Struct
import WasmCorrespondence.Queue
import WasmCorrespondence.V0_16_0.Wasm32.Gen

/-!
# T05: the event order of one translation

What the generated invariants of the event queue's loops (`Inv.lean`, `scripts/invgen.py`) are generated with: the value
of `before`, the comparison of two events by their keys, and what the program still computes from the events that the
queue holds (`filled`, `drained`). The file of the 0.17.1 x86_64-linux translation is written; the
others are it with their names (`scripts/fixtures.py instance`).
-/

namespace WasmCorrespondence.V0_16_0.Wasm32

open Zig WasmCorrespondence

/-- The event's place in the event order. -/
@[fsym_arith] def key (e : Event) : Nat := eventKey e.time e.seq

instance : LawfulEnc Event :=
  Enc.record_lawful ⟨inferInstanceAs (LawfulEnc (BitVec 64)), inferInstanceAs (LawfulEnc (BitVec 32))⟩
    (by decide) fun _ => rfl

/-- `before` compares two events by their keys. -/
theorem before_eq (a b : Event) : before a b = pure (byKey key a b) := by
  have h : byKey key a b = (decide (a.time.toNat < b.time.toNat) ||
      (a.time == b.time && decide (a.seq.toNat < b.seq.toNat))) := by
    rw [byKey_eq, Bool.eq_iff_iff]; simp [key, eventKey_lt]
  rw [h]
  unfold before
  by_cases h1 : a.time.toNat < b.time.toNat
  · simp [zig_unfold, h1]
  · by_cases h2 : a.time = b.time
    · simp [zig_unfold, h1, h2]
    · have h3 : (a.time == b.time) = false := by simp [h2]
      simp [zig_unfold, h1, h2, h3]

/-! ## What the two loops still compute from the events that the queue holds -/

/-- The hash that popping the events `c` makes of `hash`, after the event `last`. -/
def drained (last : Option Event) (hash : BitVec 64) (c : List Event) : BitVec 64 := drainFrom key last hash c

/-- The result after `left` more pushes, from the generator's state `x` and the sequence number `seq` on. -/
def filled (left : Nat) (x : BitVec 64) (seq : BitVec 32) (c : List Event) : BitVec 64 :=
  fillFrom key Event.mk left x seq c

instance {last : Option Event} {hash : BitVec 64} : Respects List.Perm (drained last hash) := ⟨drainFrom_perm⟩

instance {left : Nat} {x : BitVec 64} {seq : BitVec 32} : Respects List.Perm (filled left x seq) := ⟨fillFrom_perm⟩

/-- No event is left. -/
@[fsym_arith] theorem drained_nil {last : Option Event} {hash : BitVec 64} : drained last hash [] = hash := by
  simp [drained, drainFrom, popKeys]

/-- A least event is popped: the word that the program hashes is its key. (A word that the program casts or computes with
checked arithmetic is written by its value here and in `filled_next`: so arithmetic knows it.) -/
@[fsym_arith] theorem drained_least {last : Option Event} {hash : BitVec 64} {e : Event} {c : List Event}
    (hl : Least (byKey key) e c) : drained last hash (e :: c) = if lastKey key last ≤ key e then
      drained (some e) (Zig.mulWrap (hash ^^^ (Zig.shl e.time 32#6 ||| BitVec.ofNat 64 e.seq.toNat)) 0x100000001b3#64) c
    else 0xffffffffffffffff#64 := by
  rw [drained, drainFrom_least hl, key, BitVec.ofNat_toNat, ← eventWord]; rfl

/-- Nothing is left to push. -/
@[fsym_arith] theorem filled_none {left : Nat} {x : BitVec 64} {seq : BitVec 32} {c : List Event} (h : left = 0) :
    filled left x seq c = drained none 0xcbf29ce484222325#64 c := by subst h; rfl

/-- One more event is pushed. -/
@[fsym_arith] theorem filled_next {left : Nat} {x : BitVec 64} {seq : BitVec 32} {c : List Event} (h : 0 < left) :
    filled left x seq c = filled (left - 1) (xorshift x) (.ofNat 32 (seq.toNat + 1))
      (⟨.ofNat 64 ((xorshift x).toNat % 8), seq⟩ :: c) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
  have e1 : BitVec.ofNat 32 (seq.toNat + 1) = seq + 1#32 := BitVec.eq_of_toNat_eq (by simp)
  have e2 : BitVec.ofNat 64 ((xorshift x).toNat % 8) = xorshift x % 8#64 :=
    BitVec.eq_of_toNat_eq (by simp; omega)
  rw [e1, e2]; rfl

/-- The whole program's result. -/
@[fsym_arith] theorem queueDrain_filled (seed n : BitVec 64) :
    queueDrain seed n = filled (n.toNat % 33) (seed ||| 1#64) 0#32 [] := queueDrain_eq (fun _ _ => rfl) seed n

end WasmCorrespondence.V0_16_0.Wasm32
