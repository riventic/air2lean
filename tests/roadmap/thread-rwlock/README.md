# C14: `Thread.RwLock` and `Thread.Semaphore`

`thread_rwlock.zig` has the reader/writer lock and semaphore clients of `examples/sync`, over the
`std.Thread` objects of Zig 0.15.2 and 0.14.1, for x86_64-linux (`air`; `ThreadRwLock/Gen.lean` is the
retained 0.15.2 translation) and aarch64-linux (`air-aarch64`). `Spec.lean`, `Client.lean`, `Runs.lean`
and `Neg.lean` are one text for all four.

std's `Thread.Semaphore` and `DefaultRwLock` are the code of `Io.Semaphore` and `Io.RwLock`, without the
`Io` argument, over `Thread.Mutex` and `Thread.Condition`. So the generic part is that of the `Io`
objects: `IoSemCode` proves `SemImpl`, `IoRwLockCode` proves `RwLockImpl`, and the clients are
`RwReadCode` (`Proofs/Sync/RwRead`) and `SemCounterCode` (`Proofs/Sync/SemCounter`), stated at any place
of the object in its struct and for any contended value (`Counted.Site`). `check.sh` takes the instances
of the futex, the mutex and the condition from `Proofs/Threadsync` and puts them over each translation.

## What is proved

- `Spec.lean`: `threadSem` is a `SemImpl` (`wait`, `post`); `threadRwLock` is a `RwLockImpl` (`lock`,
  `unlock`, `lockShared`, `unlockShared`); `threadRwLockTryCode` is `DefaultRwLock`'s code with
  `tryLockShared`, whose rule is `ThreadRwLockTryCode.tryLockShared_wp`: `true` as after `lockShared`, or
  `false` with nothing changed for the caller.
- `Client.lean`: under every schedule, where spawns succeed, `rwLockRead` gives 2, 12 or 22,
  `rwLockSnapshotPair` 0, 11 or 22 (both reads agree), `rwLockTryRead` 2, 12, 22 or 32, and
  `semaphoreCounter` 4 (`*_spec`). No schedule gives an error other than a stack overflow (`*_safe`).
- `Runs.lean`: kernel-computed runs, one with a writer that waits for a reader and one with a refused
  `tryLockShared`.
- `Neg.lean`: a read before the lock and a missing `unlockShared` have no proof. The same clients fail in
  `Runs.lean`: a data race (`bare_race`) and a deadlock (`leaky_deadlock`); so does a semaphore client
  without `post` (`leakyWait_deadlock`).
- `mutations.py`: seven changes of std's code. Each breaks an instance and a run.
- `check.sh --native VERSION` runs `native.zig` on a Linux host (native.txt is the output). It is an
  observation and no part of a proof.

## What is not covered

- **`RwLock.tryLock`** has no rule, and none can hold: std's code lets a writer in next to a reader
  (`Runs.lean`, `tryLock_race`; [draft](../../../docs/upstream/rwlock-trylock-shares-with-reader.md)). A client that calls it
  has no proof.
- **With libc, so on macOS**, std takes `PthreadRwLock`, which calls `pthread_rwlock_*`. The translator
  rejects it (`CALLEE_EXTERN_UNBOUND: extern function 'pthread_rwlock_wrlock'`), as every C function
  without a definition or a model. A contract for these functions needs an OS premise.
- **`Semaphore.timedWait`** loops over `Condition.timedWait` with `Timer`. It needs a semaphore contract
  with a timeout over `CondTimedImpl`, whose instance for `Thread.Condition` has the hypothesis
  `Os.ElapsedFits` (`tests/roadmap/cond-timed`), and the decision on that hypothesis (#1454, #1458, #1464).
