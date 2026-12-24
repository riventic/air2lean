import ZigLean.Sep.Fsym.AutoAll
import WasmCorrespondence.Queue
import WasmCorrespondence.V0_16_0.Wasm32.Gen

/-!
# T05: one translation of `des_queue_drain` against the queue's contract

The loop invariants of one target's translation, in the vocabulary of `WasmCorrespondence.Queue`
(`Rising`, `Sinking`, `Filled`, `Draining`); `fsym` walks the code. `drain` is the contract that
`WasmCorrespondence.Kernels.Meets` asks of every target. The file of the 0.17.1 x86_64-linux
translation is written; those of the other targets and of 0.16.0 are it with their names
(`scripts/fixtures.py instance`): nothing here names a pointer width.
-/

namespace WasmCorrespondence.V0_16_0.Wasm32

open Zig FAssn WasmCorrespondence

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

/-! ## The events are pushed: each goes up from the last slot -/

@[fsym_inv] def des_queue_drain.loop57.inv (i2 : Ptr) (A S : Nat) (ks : List Nat)
    (s0 s : des_queue_drainLocals) : FAssn :=
  FAssn.ex fun bs => ⟪bs.size = 512 ∧ s.len = s0.len ∧ s.x = s0.x ∧ s.seq = s0.seq ∧ s.i.toNat < s.len.toNat ∧
      s.len.toNat ≤ 32 ∧ Rising key bs s.len.toNat s.i.toNat ∧
      sortedKeys (slot key bs) s.len.toNat = ks⟫ ⋆
    (up (regionIn i2 A S .stack 8 bs) ⋆ unmetered)
@[fsym_inv] def des_queue_drain.loop57.meas (s : des_queue_drainLocals) : Nat := s.i.toNat
@[fsym_inv] def des_queue_drain.loop57.post (i2 : Ptr) (A S : Nat) (ks : List Nat)
    (s0 : des_queue_drainLocals) (r : des_queue_drainExit × des_queue_drainLocals) : FAssn :=
  FAssn.ex fun bs => ⟪bs.size = 512 ∧ r.1 = .br56 ∧ r.2.len = s0.len ∧ r.2.x = s0.x ∧ r.2.seq = s0.seq ∧
      Queued key bs s0.len.toNat ∧ sortedKeys (slot key bs) s0.len.toNat = ks⟫ ⋆
    (up (regionIn i2 A S .stack 8 bs) ⋆ unmetered)

@[fsym_inv] def des_queue_drain.loop14.inv (i2 : Ptr) (i10 : BitVec 32) (A S : Nat)
    (s0 s : des_queue_drainLocals) : FAssn :=
  FAssn.ex fun bs => ⟪bs.size = 512 ∧ s.len.toNat = s.seq.toNat ∧ s.seq.toNat ≤ i10.toNat ∧
      i10.toNat ≤ 32 ∧ Generated s0.x s.seq.toNat s.x ∧ Filled key bs s.seq.toNat s0.x⟫ ⋆
    (up (regionIn i2 A S .stack 8 bs) ⋆ unmetered)
@[fsym_inv] def des_queue_drain.loop14.meas (i10 : BitVec 32) (s : des_queue_drainLocals) : Nat :=
  i10.toNat - s.seq.toNat
@[fsym_inv] def des_queue_drain.loop14.post (i2 : Ptr) (i10 : BitVec 32) (A S : Nat)
    (s0 : des_queue_drainLocals) (r : des_queue_drainExit × des_queue_drainLocals) : FAssn :=
  FAssn.ex fun bs => ⟪bs.size = 512 ∧ r.1 = .br13 ∧ r.2.len.toNat = i10.toNat ∧ i10.toNat ≤ 32 ∧
      Draining key bs r.2.len.toNat 0xcbf29ce484222325#64 none
        (hashKeys 0xcbf29ce484222325#64 (sortedKeys (genKey s0.x) i10.toNat))⟫ ⋆
    (up (regionIn i2 A S .stack 8 bs) ⋆ unmetered)

set_option maxHeartbeats 1000000 in
private theorem pushes (i2 : Ptr) (i10 : BitVec 32) (A S : Nat) (s0 : des_queue_drainLocals) :
    FTotalTriple (des_queue_drain.loop14.inv i2 i10 A S s0 s0)
      ((Zig.loop (des_queue_drain.loop14 i2 i10) des_queue_drain.again14).run s0)
      (des_queue_drain.loop14.post i2 i10 A S s0) := by
  fsym

/-! ## The events are popped: the last one moved to the root goes down -/

@[fsym_inv] def des_queue_drain.loop155.inv (i2 : Ptr) (A S : Nat) (ks : List Nat)
    (s0 s : des_queue_drainLocals) : FAssn :=
  FAssn.ex fun bs => ⟪bs.size = 512 ∧ s.len = s0.len ∧ s.hash = s0.hash ∧ s.last = s0.last ∧
      s.i_air2lean1.toNat < 32 ∧ (s.i_air2lean1.toNat < s.len.toNat ∨ s.i_air2lean1.toNat = 0) ∧
      s.len.toNat < 32 ∧ Sinking key bs s.len.toNat s.i_air2lean1.toNat ∧
      sortedKeys (slot key bs) s.len.toNat = ks⟫ ⋆
    (up (regionIn i2 A S .stack 8 bs) ⋆ unmetered)
@[fsym_inv] def des_queue_drain.loop155.meas (s : des_queue_drainLocals) : Nat :=
  32 - s.i_air2lean1.toNat
@[fsym_inv] def des_queue_drain.loop155.post (i2 : Ptr) (A S : Nat) (ks : List Nat)
    (s0 : des_queue_drainLocals) (r : des_queue_drainExit × des_queue_drainLocals) : FAssn :=
  FAssn.ex fun bs => ⟪bs.size = 512 ∧ r.1 = .br154 ∧
      r.2.len = s0.len ∧ r.2.hash = s0.hash ∧ r.2.last = s0.last ∧
      Queued key bs s0.len.toNat ∧ sortedKeys (slot key bs) s0.len.toNat = ks⟫ ⋆
    (up (regionIn i2 A S .stack 8 bs) ⋆ unmetered)

@[fsym_inv] def des_queue_drain.loop131.inv (i2 : Ptr) (A S : Nat) (H : BitVec 64)
    (s : des_queue_drainLocals) : FAssn :=
  FAssn.ex fun bs => ⟪bs.size = 512 ∧ s.len.toNat ≤ 32 ∧ Draining key bs s.len.toNat s.hash s.last H⟫ ⋆
    (up (regionIn i2 A S .stack 8 bs) ⋆ unmetered)
@[fsym_inv] def des_queue_drain.loop131.meas (s : des_queue_drainLocals) : Nat := s.len.toNat
@[fsym_inv] def des_queue_drain.loop131.post (i2 : Ptr) (A S : Nat) (H : BitVec 64)
    (r : des_queue_drainExit × des_queue_drainLocals) : FAssn :=
  FAssn.ex fun bs => ⟪bs.size = 512 ∧ r.1 = .br130 ∧ r.2.hash = H⟫ ⋆
    (up (regionIn i2 A S .stack 8 bs) ⋆ unmetered)

set_option maxHeartbeats 1000000 in
private theorem pops (i2 : Ptr) (A S : Nat) (H : BitVec 64) (s0 : des_queue_drainLocals) :
    FTotalTriple (des_queue_drain.loop131.inv i2 A S H s0)
      ((Zig.loop (des_queue_drain.loop131 i2) des_queue_drain.again131).run s0)
      (des_queue_drain.loop131.post i2 A S H) := by
  fsym [FTotalTriple.regionLoadItem0 (T := Event) (p := i2),
    FTotalTriple.regionStore0 (T := Event) (p := i2)]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
/-- The translation returns the hash of the generated events in the event order, and gives its stack
room back. -/
theorem drain (κ : StackPos) [κ.Budgeted] (seed n : BitVec 64) :
    FTotalTriple (room κ (stackCharge 512 8) ⋆ unmetered) (des_queue_drain seed n)
      (fun r => ⟪r = queueDrain seed n⟫ ⋆ (room κ (stackCharge 512 8) ⋆ unmetered)) := by
  fsym [pushes, pops]

end WasmCorrespondence.V0_16_0.Wasm32
