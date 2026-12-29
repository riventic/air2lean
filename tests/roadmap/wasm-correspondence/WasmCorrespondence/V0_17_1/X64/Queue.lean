import ZigLean.Sep.Fsym.AutoAll
import WasmCorrespondence.V0_17_1.X64.Order
import WasmCorrespondence.V0_17_1.X64.Inv

/-!
# T05: one translation of `des_queue_drain` against the queue's contract

The loops that repair the heap's order have generated invariants (`Inv.lean`). Those of the two loops
around them are here, in the vocabulary of `WasmCorrespondence.Queue` (`Filled`, `Draining`); `fsym` walks the code.
`drain` is the contract that `WasmCorrespondence.Kernels.Meets` asks of every target. The file of the 0.17.1
x86_64-linux translation is written; those of the other targets and of 0.16.0 are it with their names
(`scripts/fixtures.py instance`): nothing here names a pointer width.
-/

namespace WasmCorrespondence.V0_17_1.X64

open Zig FAssn WasmCorrespondence

abbrev R := @List.Perm Event

@[fsym_inv] def des_queue_drain.loop14.inv (i2 : Ptr) (i10 : BitVec 32) (A S Z : Nat) (K : BlockKind) (r : BitVec 64)
    (s0 s : des_queue_drainLocals) : FAssn :=
  FAssn.ex fun bs => ⟪16 * 32 ≤ bs.size ∧ bs.size = Z ∧ s.seq.toNat ≤ i10.toNat ∧ s.len.toNat + (i10.toNat - s.seq.toNat) ≤ 32 ∧
      HasItems Event bs s.len.toNat ∧ HeapOrder (byKey key) (itemAt Event bs) s.len.toNat ∧
      Contents List.Perm (filled (leftFrom i10.toNat s.seq.toNat) s.x s.seq) (itemAt Event bs) s.len.toNat r⟫ ⋆
    (up (regionIn i2 A S K 8 bs) ⋆ unmetered)
@[fsym_inv] def des_queue_drain.loop14.meas (i10 : BitVec 32) (s : des_queue_drainLocals) : Nat :=
  i10.toNat - s.seq.toNat
@[fsym_inv] def des_queue_drain.loop14.post (i2 : Ptr) (i10 : BitVec 32) (A S Z : Nat) (K : BlockKind) (r : BitVec 64)
    (s0 : des_queue_drainLocals) (x : des_queue_drainExit × des_queue_drainLocals) : FAssn :=
  FAssn.ex fun bs => ⟪x.1 = .br13 ∧ 16 * 32 ≤ bs.size ∧ bs.size = Z ∧ i10.toNat ≤ x.2.seq.toNat ∧ x.2.len.toNat ≤ 32 ∧
      HasItems Event bs x.2.len.toNat ∧ HeapOrder (byKey key) (itemAt Event bs) x.2.len.toNat ∧
      Contents List.Perm (filled (leftFrom i10.toNat x.2.seq.toNat) x.2.x x.2.seq) (itemAt Event bs) x.2.len.toNat r⟫ ⋆
    (up (regionIn i2 A S K 8 bs) ⋆ unmetered)

set_option fsym.report true in
set_option maxHeartbeats 1000000 in
theorem pushes (i2 : Ptr) (i10 : BitVec 32) (A S Z : Nat) (K : BlockKind) (r : BitVec 64) (s0 s : des_queue_drainLocals) :
    FTotalTriple (des_queue_drain.loop14.inv i2 i10 A S Z K r s0 s)
      ((des_queue_drain.loop14 i2 i10).run s)
      (fun x => if des_queue_drain.again14 x.1 then ⟪des_queue_drain.loop14.meas i10 x.2 < des_queue_drain.loop14.meas i10 s⟫ ⋆
        des_queue_drain.loop14.inv i2 i10 A S Z K r s0 x.2 else des_queue_drain.loop14.post i2 i10 A S Z K r s0 x) := by
  unfold des_queue_drain.loop14 des_queue_drain.loop14.inv des_queue_drain.loop14.post des_queue_drain.loop14.meas
  fsym [before_eq]

@[fsym_inv] def des_queue_drain.loop131.inv (i2 : Ptr) (A S Z : Nat) (K : BlockKind) (r : BitVec 64)
    (s : des_queue_drainLocals) : FAssn :=
  FAssn.ex fun bs => ⟪16 * 32 ≤ bs.size ∧ bs.size = Z ∧ s.len.toNat ≤ 32 ∧
      HasItems Event bs s.len.toNat ∧ HeapOrder (byKey key) (itemAt Event bs) s.len.toNat ∧
      Contents List.Perm (drained s.last s.hash) (itemAt Event bs) s.len.toNat r⟫ ⋆
    (up (regionIn i2 A S K 8 bs) ⋆ unmetered)
@[fsym_inv] def des_queue_drain.loop131.meas (s : des_queue_drainLocals) : Nat := s.len.toNat
@[fsym_inv] def des_queue_drain.loop131.post (i2 : Ptr) (A S Z : Nat) (K : BlockKind) (r : BitVec 64)
    (x : des_queue_drainExit × des_queue_drainLocals) : FAssn :=
  FAssn.ex fun bs => ⟪16 * 32 ≤ bs.size ∧ bs.size = Z ∧ (match x.1 with
      | .ret v => Contents List.Perm (fun _ => v) (itemAt Event bs) x.2.len.toNat r
      | .br130 => Contents List.Perm (fun _ => drained x.2.last x.2.hash []) (itemAt Event bs) x.2.len.toNat r ∧ x.2.len.toNat = 0
      | _ => False)⟫ ⋆
    (up (regionIn i2 A S K 8 bs) ⋆ unmetered)

set_option fsym.report true in
set_option maxHeartbeats 1000000 in
theorem pops (i2 : Ptr) (A S Z : Nat) (K : BlockKind) (r : BitVec 64) (s : des_queue_drainLocals) :
    FTotalTriple (des_queue_drain.loop131.inv i2 A S Z K r s)
      ((des_queue_drain.loop131 i2).run s)
      (fun x => if des_queue_drain.again131 x.1 then ⟪des_queue_drain.loop131.meas x.2 < des_queue_drain.loop131.meas s⟫ ⋆
        des_queue_drain.loop131.inv i2 A S Z K r x.2 else des_queue_drain.loop131.post i2 A S Z K r x) := by
  unfold des_queue_drain.loop131 des_queue_drain.loop131.inv des_queue_drain.loop131.post des_queue_drain.loop131.meas
  fsym [before_eq, FTotalTriple.regionLoadItem0 (T := Event) (p := i2),
    FTotalTriple.regionStore0 (T := Event) (p := i2)]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
/-- The translation returns the hash of the generated events in the event order, and gives its stack
room back. -/
theorem drain (κ : StackPos) [κ.Budgeted] (seed n : BitVec 64) :
    FTotalTriple (room κ (stackCharge 512 8) ⋆ unmetered) (des_queue_drain seed n)
      (fun r => ⟪r = queueDrain seed n⟫ ⋆ (room κ (stackCharge 512 8) ⋆ unmetered)) := by
  fsym [before_eq]

end WasmCorrespondence.V0_17_1.X64
