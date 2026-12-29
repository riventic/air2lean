import ZigLean.Sep.Fsym.AutoAll
import WasmCorrespondence.V0_17_1.Wasm32.Order
import WasmCorrespondence.V0_17_1.Wasm32.Inv

/-!
# T05: one translation of `des_queue_drain` against the queue's contract

The loops that repair the heap's order have generated invariants (`Inv.lean`). Those of the two loops
around them are here, in the vocabulary of `WasmCorrespondence.Queue` (`Filled`, `Draining`); `fsym` walks the code.
`drain` is the contract that `WasmCorrespondence.Kernels.Meets` asks of every target. The file of the 0.17.1
x86_64-linux translation is written; those of the other targets and of 0.16.0 are it with their names
(`scripts/fixtures.py instance`): nothing here names a pointer width.
-/

namespace WasmCorrespondence.V0_17_1.Wasm32

open Zig FAssn WasmCorrespondence

/-! ## The events are pushed: each goes up from the last slot -/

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
  fsym [before_eq]

/-! ## The events are popped: the last one moved to the root goes down -/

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
  fsym [before_eq, FTotalTriple.regionLoadItem0 (T := Event) (p := i2),
    FTotalTriple.regionStore0 (T := Event) (p := i2)]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
/-- The translation returns the hash of the generated events in the event order, and gives its stack
room back. -/
theorem drain (κ : StackPos) [κ.Budgeted] (seed n : BitVec 64) :
    FTotalTriple (room κ (stackCharge 512 8) ⋆ unmetered) (des_queue_drain seed n)
      (fun r => ⟪r = queueDrain seed n⟫ ⋆ (room κ (stackCharge 512 8) ⋆ unmetered)) := by
  fsym [pushes, pops]

end WasmCorrespondence.V0_17_1.Wasm32
