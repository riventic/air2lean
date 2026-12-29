import ZigLean.Sep.Mem.Struct
import WasmCorrespondence.Queue
import WasmCorrespondence.V0_16_0.Wasm32.Gen

/-!
# T05: the event order of one translation

What the generated invariants of the event queue's heap (`Inv.lean`, `scripts/invgen.py`) are generated with: the value
of `before`, the comparison of two events by their keys. The file of the 0.17.1 x86_64-linux translation is written; the
others are it with their names (`scripts/fixtures.py instance`).
-/

namespace WasmCorrespondence.V0_16_0.Wasm32

open Zig WasmCorrespondence

/-- The event's place in the event order. -/
@[fsym_arith] def key (e : Event) : Nat := eventKey e.time e.seq

instance : LawfulEnc Event :=
  Enc.record_lawful ⟨inferInstanceAs (LawfulEnc (BitVec 64)), inferInstanceAs (LawfulEnc (BitVec 32))⟩
    (by decide) fun _ => rfl

instance : EventEnc Event key Event.mk where
  size := rfl
  lawful := inferInstance
  key_mk _ _ := rfl
  decode _ _ _ ht hs := Enc.record_decode_of_reads (.cons ht (.last hs))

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

end WasmCorrespondence.V0_16_0.Wasm32
