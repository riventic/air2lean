import Proofs.Sync.Gen
import Proofs.Sync.Runs

/-!
# Proofs about `examples/sync/sync.zig`

`Io.Mutex` is translated from Zig 0.16.0's std code; the futex under it is the model
(`ZigLean/Mem/Thread.lean`, `ZigLean/Conc/Sched.lean`). The spec of `mutexCounter` over all
schedules is in `Proofs/Sync/Mutex.lean`. This file has the steps without a loop, computed by the
kernel (`decide +kernel`) under the sequentially consistent schedule, and the deadlock rule of
the model, over the public translation; the golden cases' runs are in
`Proofs/Sync/ProofsCases.lean`, with the same statements over each translation's names. The
schedule, the new mutex and the snapshot race run are shared (`Proofs/Sync/Runs.lean`).
-/

open Zig Sync

/-- `tryLock` of a new mutex takes it. -/
theorem tryLock_new : boolOf (Sched.run ⟨.any, .available⟩ dispatch 10 sc (do Io_Mutex_tryLock (← newMutex)) {}) = some true := by
  decide +kernel

/-- A second `tryLock` of a taken mutex fails. -/
theorem tryLock_twice :
    boolOf (Sched.run ⟨.any, .available⟩ dispatch 10 sc (do
      let p ← newMutex
      let _ ← Io_Mutex_tryLock p
      Io_Mutex_tryLock p) {}) = some false := by
  decide +kernel

/-- The only thread waits at a futex that no thread wakes: the run is `.deadlock`. -/
theorem wait_alone_deadlock :
    (match (Sched.run ⟨.any, .available⟩ dispatch 10 sc (do
      let p ← newMutex
      ConcM.sync (Tgt := Tgt) (.wait p 0 false)) {}).run with
     | some (.error .deadlock) => true
     | _ => false) = true := by
  decide +kernel

/-- The futex value differs: the wait goes on. -/
theorem wait_other_value :
    (match (Sched.run ⟨.any, .available⟩ dispatch 10 sc (do
      let p ← newMutex
      ConcM.sync (Tgt := Tgt) (.wait p 1 false)) {}).run with
     | some (.ok _) => true
     | _ => false) = true := by
  decide +kernel

/-! ## Restricted snapshot race boundary

The generated client's result and safety theorems are in `Proofs/Sync/RwLockFixture.lean`. Finite
looped client/lifetime/frame assertions execute in `tests/roadmap/rwlock-contracts/Runtime.lean`; the direct
memory footprint negative below remains a kernel computation (`unprotectedSnapshot_rejected`).
-/

/-- The real footprint/race checker rejects a counter read lacking the lock clock edge. -/
theorem snapshot_without_clock_edge_rejected :
    ∃ σ, (match (unprotectedSnapshot.run (mem0 σ)).run with
     | some (.error .illegal) => true
     | _ => false) = true := unprotectedSnapshot_rejected
