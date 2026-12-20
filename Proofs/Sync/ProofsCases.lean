import Proofs.Sync.Gen.V0_17_1.H_6c696e7578.Gen
import Proofs.Sync.Runs

/-!
# The steps without a loop, for each golden case of Sync

As `Proofs/Sync/Proofs.lean`, for the translation of the golden case Zig 0.17.1 Linux
(`Proofs/Sync/Gen/V0_17_1/H_6c696e7578/Gen.lean`): each theorem has the public theorem's statement
word for word, over that translation's names (checked by `scripts/theorem-inventory.py`, which
derives each case theorem from its public one). The kernel computes the runs of that translation's
own code (`Io.Mutex.tryLock`, the futex wait under its spawn targets); the snapshot race run uses
no translation and is the shared `unprotectedSnapshot_rejected` (`Proofs/Sync/Runs.lean`).
-/

open Zig Sync

namespace Sync.CaseContracts.V0_17_1.H_6c696e7578

open Sync.Gen.V0_17_1.H_6c696e7578

/-- `tryLock` of a new mutex takes it, in the Zig 0.17.1 Linux translation. -/
theorem tryLock_new : boolOf (Sched.run ⟨.any, .available⟩ dispatch 10 sc (do Io_Mutex_tryLock (← newMutex)) {}) = some true := by
  decide +kernel

/-- A second `tryLock` of a taken mutex fails, in the Zig 0.17.1 Linux translation. -/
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

/-- The real footprint/race checker rejects a counter read lacking the lock clock edge. -/
theorem snapshot_without_clock_edge_rejected :
    ∃ σ, (match (unprotectedSnapshot.run (mem0 σ)).run with
     | some (.error .illegal) => true
     | _ => false) = true := unprotectedSnapshot_rejected

end Sync.CaseContracts.V0_17_1.H_6c696e7578
