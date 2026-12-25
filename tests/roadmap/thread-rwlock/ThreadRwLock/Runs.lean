import ThreadRwLock.Gen
import ZigLean.Conc.RunResult
import ZigLean.Witness

/-!
# Runs of the clients of `std.Thread.RwLock` and `std.Thread.Semaphore`, computed by the kernel

* `read_run`, `read_during`, `pair_run`, `sem_run`: the clients of `Client.lean` complete, so its theorems
  about their results are not vacuous. In `read_during` the reader gets the lock between the writer's two
  increments.
* `try_refused`: `tryLockShared` gives `false` next to the writer, and the client reads nothing.
* **`tryLock_race`: std's `tryLock` lets a writer in next to a reader.** `DefaultRwLock.tryLock` reads the
  state, finds no reader, and then sets the writing bit with an `or`. A reader whose `lockShared` counts
  itself between the two steps is not seen: both hold the lock, and their accesses of `n` race. `tryLockRace`
  uses the lock as std documents it, so no contract that gives a writer exclusive access holds for this
  `tryLock`, and none is stated (README.md).
* `bare_race`, `leaky_deadlock`, `leakyWait_deadlock`: the clients that break the protocol fail: a read
  without the lock races with the writer; a reader that keeps its shared lock blocks the writer, and a thread
  that keeps the semaphore's permit blocks the other, for ever.

A schedule is the list of its first choices (then option 0). The same schedules give these outcomes over
every translation of `check.sh`.
-/

namespace ThreadRwLock.Runs

open Zig Zig.Conc ThreadRwLock

/-- A run of a program whose schedule's first choices are `l`. -/
def run (main : ConcM Tgt (Except ErrName (BitVec 32))) (l : List Nat)
    [Zig.Os.HasEnv] : Result (Except ErrName (BitVec 32) × Mem) :=
  Sched.run ⟨.any, .available⟩ dispatch 1000 (fun n => l.getD n 0) main (mem0 .fresh)

/-- The environment of the runs; the clock is read only by a timed wait. -/
local instance : Zig.Os.HasEnv := ⟨.example⟩

attribute [local zig_run] run

/-- **`semaphoreCounter` completes.** -/
theorem sem_run : Witness.okVal (run semaphoreCounter []) = some 4 := by
  iterate 5 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-- **`rwLockRead` completes**: both reads come before and after the writer. -/
theorem read_run : Witness.okVal (run rwLockRead []) = some 2 := by
  iterate 5 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-- **`rwLockRead` completes with a first read between the writer's increments.** -/
theorem read_during : Witness.okVal (run rwLockRead [0, 0, 0, 1, 1, 0, 1]) = some 12 := by
  iterate 5 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-- **`rwLockSnapshotPair` completes** with both reads between the writer's increments. -/
theorem pair_run : Witness.okVal (run rwLockSnapshotPair [0, 0, 0, 1, 1, 0, 1]) = some 11 := by
  iterate 5 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-- **`rwLockSnapshotPair` completes with a writer that waits for the reader**: the last reader's `post`
wakes it. -/
theorem writer_waits : Witness.okVal (run rwLockSnapshotPair
    [0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1]) = some 11 := by
  iterate 5 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-- **`tryLockShared` is refused** while the writer holds the lock. -/
theorem try_refused : Witness.okVal (run rwLockTryRead [0, 0, 0, 1, 1, 0, 1]) = some 32 := by
  iterate 5 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-- **std's `tryLock` lets a writer in next to a reader**: a data race on `n` (module doc). -/
theorem tryLock_race :
    Witness.errOf (run tryLockRace [0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 1]) = some .illegal := by
  iterate 5 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-- **A read without the lock** is a data race. -/
theorem bare_race : Witness.errOf (run bareRead [0, 0, 0, 1, 1, 0, 1]) = some .illegal := by
  iterate 5 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-- **A reader that keeps its shared lock** blocks the writer: a deadlock. -/
theorem leaky_deadlock : Witness.errOf (run leakyRead []) = some .deadlock := by
  iterate 5 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-- **A thread that keeps the semaphore's permit** blocks the other one: a deadlock. -/
theorem leakyWait_deadlock : Witness.errOf (run leakyWait []) = some .deadlock := by
  iterate 5 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

end ThreadRwLock.Runs
