import UnfairLock.Gen
import ZigLean.Conc.RunResult

-- The runs of the translation of unfair_lock.zig (UnfairLock/Gen.lean is 0.17.1's; check.sh runs this file
-- over the fresh one of each version), computed by the kernel. The native program prints the same results (native.txt); `heldWord` has a value natively,
-- which OSL-01 does not promise, and a refused case ends the native process.

namespace UnfairLock.Runs

open Zig Zig.Conc UnfairLock

/-- `f()` by the schedule that takes the options `l`, then always the first. -/
def run {α : Type} (f : ConcM Tgt α) (l : List Nat := []) : Result (α × Mem) :=
  Sched.run ⟨.any, .available⟩ dispatch 200 (fun i => l.getD i 0) f (mem0 .fresh)

/-- A function without an error set as one with, for `Witness.okVal`. -/
def total (f : ConcM Tgt (BitVec 32)) : ConcM Tgt (Except ErrName (BitVec 32)) := do return .ok (← f)

theorem tries_run : Witness.okVal (run (total tries)) = some 5 := by
  decide +kernel

theorem freeWord_run : Witness.okVal (run (total freeWord)) = some 0 := by
  unfold run total
  iterate 8 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

theorem heldWord_run : Witness.errOf (run heldWord) = some .unspecified := by
  unfold run
  iterate 8 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

theorem recursive_run : Witness.errOf (run recursive) = some .illegal := by
  unfold run
  iterate 8 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

theorem unlockFree_run : Witness.errOf (run unlockFree) = some .illegal := by
  decide +kernel

theorem counter_run : Witness.okVal (run counter) = some 2 := by
  unfold run
  iterate 8 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

theorem foreignUnlock_run : Witness.errOf (run foreignUnlock) = some .illegal := by
  unfold run
  iterate 8 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

end UnfairLock.Runs
