import IoOpen.IoMutexCounter

/-!
# Runs of std's `Io.Event`, `Io.Condition`, `Io.Semaphore` and `Io.RwLock` through a vtable

One run per primitive that the kernel computes, over the futex functions behind the vtable of
`handIo` (`IoMutexCounter.lean`). By the schedules chosen here a second thread first sleeps in the
primitive, then main wakes it with the primitive's other operation and joins it. So:

* `event_completes`, `cond_completes`, `sem_completes`, `rwlock_completes`: std's code wakes the
  sleeper. `mutations.py` breaks the waking operation of each primitive, and its run then deadlocks.
* `lost_deadlocks`: over a futex wake that wakes nobody (`lostExt`) these runs deadlock. No
  implementation of the futex contract has that wake (`IoFutexCx.lost_no_slots`).
* `no_vtable_illegal`: without the vtable in memory these runs are illegal. The contracts'
  environment `F.Env slots` needs it (`IoFutexCx.env_block`).
-/

namespace IoOpen.IoPrimRuns

open Zig Zig.Conc IoOpen.IoFutex IoOpen.IoFutexSpec IoOpen.IoMutexCounter

/-- The primitive, in global 1. -/
def obj (off : Int := 0) : Ptr := ⟨some 1, off⟩

/-- The vtable and the primitive. std's `.init` of each primitive is zeros (at most 40 bytes). -/
def gs : List (Array Byte × Nat × BlockKind) :=
  handGs ++ [(Array.replicate 40 (.int 0), 8, .global)]

/-- The globals without the vtable's bytes. -/
def gsNone : List (Array Byte × Nat × BlockKind) :=
  [(#[], 8, .constGlobal), (Array.replicate 40 (.int 0), 8, .global)]

/-- Main: `pre`, start the second thread, `wake`, join it. -/
def main (pre wake : ConcM Tgt Unit) : ConcM Tgt (Except ErrName (BitVec 32)) := do
  pre
  match ← ConcM.sync (.spawn (Tgt.work obj)) with
  | .error e => pure (.error e)
  | .ok t =>
    wake
    let _ ← ConcM.sync (Tgt := Tgt) (.join t)
    pure (.ok 0)

/-- The run of `main pre wake`, whose second thread is `sleeper`. The oracle's picks are the bits
of `k`. -/
def run (k : Nat) (pre sleeper wake : ConcM Tgt Unit) (gs : List (Array Byte × Nat × BlockKind)) :=
  Sched.run ⟨.any, .available⟩ (fun _ => sleeper) 1000 (fun n => (k >>> n) % 2) (main pre wake)
    (Mem.ofGlobals .fresh gs)

section
variable [Ext] (k : Nat)

/-- `event.wait` in the second thread, `event.set` in main. -/
def event := run k (pure ()) (Io_Event_waitUncancelable obj handIo) (Io_Event_set obj handIo)

/-- `cond.wait` in the second thread, `cond.signal` in main, each under the mutex (at 8). -/
def cond :=
  run k (pure ())
    (do Io_Mutex_lockUncancelable (obj 8) handIo
        Io_Condition_waitUncancelable obj handIo (obj 8)
        Io_Mutex_unlock (obj 8) handIo)
    (do Io_Mutex_lockUncancelable (obj 8) handIo
        Io_Condition_signal obj handIo
        Io_Mutex_unlock (obj 8) handIo)

/-- `semaphore.wait` without a permit in the second thread, `semaphore.post` in main. -/
def sem := run k (pure ()) (Io_Semaphore_waitUncancelable obj handIo) (Io_Semaphore_post obj handIo)

/-- Main reads, the second thread writes: main is the last reader, which wakes the writer. -/
def rwlock :=
  run k (Io_RwLock_lockSharedUncancelable obj handIo)
    (do Io_RwLock_lockUncancelable obj handIo
        Io_RwLock_unlock obj handIo)
    (Io_RwLock_unlockShared obj handIo)

end

attribute [local zig_run] main event cond sem rwlock run

theorem event_completes : letI := handExt fw fk; Witness.okVal (event 30 gs) = some 0 := by
  iterate 5 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

theorem cond_completes : letI := handExt fw fk; Witness.okVal (cond 30 gs) = some 0 := by
  iterate 5 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

theorem sem_completes : letI := handExt fw fk; Witness.okVal (sem 30 gs) = some 0 := by
  iterate 5 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

theorem rwlock_completes : letI := handExt fw fk; Witness.okVal (rwlock 5472 gs) = some 0 := by
  iterate 5 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-- **With the lost wake** the same runs deadlock: the sleeper sleeps forever, and main joins it. -/
theorem lost_deadlocks : letI := lostExt
    Witness.errOf (event 30 gs) = some .deadlock ∧ Witness.errOf (cond 30 gs) = some .deadlock ∧
      Witness.errOf (sem 30 gs) = some .deadlock ∧
      Witness.errOf (rwlock 5472 gs) = some .deadlock := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · iterate 5 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
    decide +kernel

/-- **Without the vtable** the same runs are illegal, at the sleeper's futex call. -/
theorem no_vtable_illegal : letI := handExt fw fk
    Witness.errOf (event 30 gsNone) = some .illegal ∧
      Witness.errOf (cond 30 gsNone) = some .illegal ∧
      Witness.errOf (sem 30 gsNone) = some .illegal ∧
      Witness.errOf (rwlock 5472 gsNone) = some .illegal := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · iterate 5 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
    decide +kernel

end IoOpen.IoPrimRuns
