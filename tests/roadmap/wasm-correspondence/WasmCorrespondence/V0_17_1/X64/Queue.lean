import ZigLean.Sep.Fsym.AutoAll
import WasmCorrespondence.Queue
import WasmCorrespondence.V0_17_1.X64.Gen

namespace WasmCorrespondence.V0_17_1.X64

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

/-! ## An event goes up -/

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

theorem t57 (i2 : Ptr) (A S : Nat) (ks : List Nat) (s0 : des_queue_drainLocals) :
    FTotalTriple (des_queue_drain.loop57.inv i2 A S ks s0 s0)
      ((Zig.loop (des_queue_drain.loop57 i2) des_queue_drain.again57).run s0)
      (des_queue_drain.loop57.post i2 A S ks s0) := by
  fsym

/-! ## An event goes down -/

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

theorem t155 (i2 : Ptr) (A S : Nat) (ks : List Nat) (s0 : des_queue_drainLocals) :
    FTotalTriple (des_queue_drain.loop155.inv i2 A S ks s0 s0)
      ((Zig.loop (des_queue_drain.loop155 i2) des_queue_drain.again155).run s0)
      (des_queue_drain.loop155.post i2 A S ks s0) := by
  fsym

/-! ## The events are pushed -/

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

theorem t14 (i2 : Ptr) (i10 : BitVec 32) (A S : Nat) (s0 : des_queue_drainLocals) :
    FTotalTriple (des_queue_drain.loop14.inv i2 i10 A S s0 s0)
      ((Zig.loop (des_queue_drain.loop14 i2 i10) des_queue_drain.again14).run s0)
      (des_queue_drain.loop14.post i2 i10 A S s0) := by
  fsym

end WasmCorrespondence.V0_17_1.X64
