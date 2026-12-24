# Scheduling points of the hand-written concurrency operations

Class: soundness (outcomes missing from the model). Fixed in `ZigLean/Conc/Call.lean`.

Threads of the model take turns only at stops (`ConcM.sync`, `ZigLean/Conc/Basic.lean`). Everything
between two stops is one atomic step. An operation that touches state which other threads share
must therefore follow a stop, or the step before it and the operation can never be separated, and
the native runs in which another thread moves between them are missing.

## Findings

Read in `lib/std/Io/Threaded.zig` (the functions are the same in 0.16.0 and 0.17.1, up to builtin
renames), reproduced by `tests/roadmap/cancellation/Schedules.lean` under every schedule, and
observed natively with `tests/roadmap/cancellation/native.zig`.

| # | Operation | What std does | Client | Results before | Results now |
|---|---|---|---|---|---|
| 1 | `groupCancelC` | `groupCancel` sets the group's canceled bit with an atomic op. A task may pass its cancelation points before that. | `cancelResult` | 7 | 0, 7 |
| 2 | `groupCancelC`, delivery in `groupAwaitTaskC` | `cancelThreads` walks the list of worker threads and changes the status of each with its own `cmpxchg`. Any worker may run any task. So one task can act on its request before another has one, in any order. | `cancelOrder`, `awaitOrder` | 0 | 0, 1 |
| 3 | `groupAwaitTaskC` | `groupAwait` blocks in a cancelable futex wait. A request that arrives at any time before the group has finished cancels the group's tasks. The model tested for a request in the turn of the operation before the await. | `awaitForwards` | 0 | 0, 7 |
| 4 | `groupAwaitC` | As 3, for a deferred task: it runs only once the await has taken it, and the request can come after that. This needs a stop between the take and the test. | `awaitDeferred` | 0 | 0, 7 |
| 5 | `Thread.groupTake` | The take reads the group's status, which another thread changes with `Io.Group.async` or `concurrent`. | `lateAdd` | 0 | 0, `.illegal` |

In 5 the model rejects the run where the group has another thread's task (`Thread.join`: only the
spawner joins). That was so before. The missing stop hid the run.

**The fix.** One mechanism: a stop before the access. `yieldC` stands before each take, and before a
task's first test for a request. `groupRequestC` sends the requests one at a time. The oracle's pick
of the next task is the stop before that request. Each new stop only adds schedules: the scheduler
may always pick the same thread again.

**Native witness.** 100000 rounds of each client, `-OReleaseSafe`, stock Zig 0.17.1, aarch64-macos,
2026-12-24. Every result that the old model excluded occurred.

| Client | Results | Excluded by the old model |
|---|---|---|
| `cancelResult` | 0: 6554, 7: 93446 | 0 |
| `cancelOrder` (12 more tasks in the group) | 0: 99945, 1: 55 | 1 |
| `awaitForwards` | 0: 16681, 7: 83319 | 7 |

The counts depend on timing.

## The group has one awaiter

Class: soundness (the model accepted undefined behaviour). Fixed in `ZigLean/Mem/Thread.lean`
(`groupTake`, `groupAdd`, `groupDone`) and `ZigLean/Conc/Call.lean`. Found by the lane of #1399.

`groupAwait` and `groupCancel` set `have_awaiter` in the group's status word with a `fetchOr`, assert that
it and `canceled` were clear, and clear them right before they return (`Io/Threaded.zig`, the same in
0.16.0 and 0.17.1). So a second await or cancel is undefined from the first one's `fetchOr` to its
return, also when all tasks have ended by then. In the model, the first call's take emptied the
group's list, so the second one found nothing to wait for and returned.

**The fix.** The group records its awaiter (`GroupEntry.awaiter` in `Mem.groups`) from the take
to the end of the call, after the last join on every path. While it does, a take is `.illegal`, and so is
a new task. The awaiter is state of its own: it does not follow from the tasks that still run.

| Case | std | Model |
|---|---|---|
| Await or cancel while another one is in progress | assertion | `.illegal` |
| The same when all tasks have ended, but the first call has not returned | assertion: the bit is still set, so the token is not null | `.illegal` |
| A task of the group awaits it while another thread does | assertion | `.illegal` |
| A task of the group awaits it, nobody else does | waits for itself for good | `.illegal` (`Thread.join`: only the spawner joins); conservative |
| An await that is canceled | the bits stay set until all tasks have ended | the awaiter stays until the last join; then the group can be used again |
| A group without tasks, also by two threads at a time | token null: `Io.Group.await` and `cancel` return before they call the implementation, nothing is asserted | no awaiter is recorded, `ok` |
| All tasks have ended, and nobody has awaited them yet: two awaits | the token is null again, so both return, if the last task has left the count before both calls; else as the first two rows | the group still records its tasks: `.illegal` if the calls overlap. Conservative for those runs, not for the program: no task can tell another thread that it has left the count |
| Await, cancel or a new task after a finished call | legal | legal |
| A new task while another thread awaits, all other tasks have ended | undefined: the awaiter clears the status over the new task's count, or two tasks signal one awaiter | `.illegal` |
| The same while a task of the group still runs | legal, the awaiter waits for the new task too | `.illegal`; conservative |

The last two rows were a gap too: the model accepted both. It rejects both because it has no state for
"the last task has left the count".

**Exact results**, over every schedule (`Schedules.lean`, `awaiters`); `first` and `second` are each
`await` and `cancel`.

| Client | Results before | Results now |
|---|---|---|
| `twoAwaiters`: a second thread, while a task of the group runs | 1 | `.illegal` |
| `insideTask`: a task of the group | 1 | `.illegal` |
| `tasksEnded`: a second thread once the last task is at its end | 0, 1 | 0, `.illegal` |
| `addWhileAwaited`: a new task; 3 is a run where the first call had not returned | 0, 1, 3, `.illegal` | 0, `.illegal` |
| `addInside`: a new task of a task of the group | 1 | `.illegal` |
| `emptyAwaitEnds`: the await of the empty group ends while another thread is the awaiter | 0, 1, `.illegal` | `.illegal` |
| `again`, `emptyGroup`, `againAfterCanceled` (legal) | 2; 1; 1, 2 | the same |

In `tasksEnded` and `addWhileAwaited`, 1 was a run in which the second use came after the first call had
returned. Nothing orders the two, so it is a race with the plain write of `token` (next section).

**Native witness.** `tests/roadmap/cancellation/awaiters.zig`, `-OReleaseSafe` and Debug, stock Zig 0.16.0 and
0.17.1, aarch64-macos, 2026-12-24. All four builds gave the same.

| Client | Result |
|---|---|
| `await-await`, `await-cancel`, `cancel-await`, `cancel-cancel`; `inside`; `ended`, `ended-cancel` | the second call stops at its `assert(!….have_awaiter)` (0.17.1: `Io/Threaded.zig:2346`, `2405`; 0.16.0: `2306`, `2365`) |
| `late-add`, `late-add-cancel` | another assertion fails (`Io.Group.await`: the token is not null; `Task.start`: the count is 0), or a task signals an awaiter that has gone (segmentation fault) |
| `empty`, `again` | `ok` |

## The operations access the group's bytes

Class: soundness (the model accepted data races). Fixed in `ZigLean/Mem/Thread.lean` (`groupAdd`,
`groupTake`, `groupDone`). Found by the lane of #1423.

`Io.Group` has two words: `token` at offset 0, atomic but for one plain write, and `state` at offset
8, plain only. The model keeps the group outside the program's bytes and recorded no access to them, so two uses
of a group without a happens-before edge between them passed the race check.

What std accesses (`Io.zig`, `Io/Threaded.zig`; the same in 0.16.0 and 0.17.1):

| Who, when | `token` | `state` |
|---|---|---|
| `async`, `concurrent` that queue a task | `fetchAdd`, `monotonic` | |
| `async` that runs the task itself, `concurrent` that fails | | |
| a task that starts | load, `monotonic` | |
| a task that ends | `fetchSub`, `acq_rel` | the last one, if there is an awaiter: plain read and write |
| `await`, `cancel`, token null | load, `acquire` | |
| `await`, `cancel`, before they wait | load, then `fetchOr`, `acq_rel` | plain write, before the `fetchOr` |
| the same, after all tasks have ended | **plain** write, then a plain read in an assertion | |

**The fix.** The group operations record these accesses with the functions of every other access
(`Mem.access`, `recordAccess`). A conflicting access without a happens-before edge is the usual race,
and a group that is freed, misaligned, read-only or too small is the usual illegal access. The accesses of a task
are recorded in the task's name: its load when it is added, its `fetchSub` when the awaiter has joined
it, at the task's last clock. The awaiter then acquires that clock (`acq_rel`), as it has read the
`fetchSub`. Accesses that another one of the same thread covers are left out: the load before a
`fetchOr`, and the read after the plain write. The last task's write of `state` is left out too: it is
between the awaiter's own accesses to it.

**Exact results**, over every schedule (`Schedules.lean`, `races`). In `handOver`, `main` uses the group
and sets a flag; another thread that sees the flag uses the group and gives 1. "Finish" is an await or
a cancel. For one schedule, the kernel computes both runs (`racy_accepted_before`, `racy_rejected`).

| Client | Results before | Results now |
|---|---|---|
| `handOver`, `monotonic` flag: finish a group with a task; then finish, or add a task | 0, 1 | 0, `.illegal` |
| the same: finish an empty group; then finish a group with a task | 0, 1 | 0, `.illegal` |
| the same: finish an empty group twice, or then add a task; add a task twice (atomic only) | 0, 1 | the same |
| all of these, `release` and `acquire` flag | 0, 1 | the same |
| `resetEarly`: `main` stores `Io.Group.init` while the task runs | 0, 1 | `.illegal` |
| `readAtEnd`: `main` reads the token once it has seen the task's last store | 0, 1 | 0, `.illegal` |
| `readBesideAdd`: another thread reads the token while `main` adds a task | 0, 1 | `.illegal` |
| `readBesideAwait`: another thread reads either word while `main` awaits | 0, 1 | 0, `.illegal` |
| `deadGroup`, `shortGroup`: the group's block has ended, or has 8 bytes | 0 | `.illegal` |

**Native witness.** `tests/roadmap/cancellation/races.zig` with ThreadSanitizer, 2026-12-24: stock Zig 0.17.1 on
aarch64-macos, 0.16.0 and 0.17.1 on aarch64-linux. All gave the same, except for `reset`. "none" is a group
without a task.

| Client | `monotonic` flag | `release` flag |
|---|---|---|
| `await await`, `await concurrent`, `await cancel`, `cancel await`, `cancel cancel`, `await none`, `await read` | data race | no report |
| `none none`, `concurrent await`, `concurrent cancel`, `concurrent concurrent` | no report | no report |
| `concurrent read` | data race | data race (with the task's own accesses) |
| `concurrent reset` | Linux: data race; macOS: an assertion fails | the same |

**For proofs.** The thread that uses a group needs the right to its bytes. It owns them while the
group has no task, and lends them to the protocol's invariant while it has one, since the tasks access
them too. The invariant then has the clock fact `GroupCell` (`ZigLean/Conc/Group.lean`,
`ZigLean/Sep/Thread/Group.lean`).

## Every operation

The scope is `ZigLean/Conc` and `ZigLean/Mem/Thread.lean`. "Stop" says where the scheduling point is.
An access needs none of its own if no other thread's step can tell the difference; the reason is given.
These facts are used more than once:

- **First.** The access is the first shared one after a stop, and nothing visible comes between.
- **Own.** Only the current thread reads or writes this part of the state while it runs (its thread
  record's handles, its request once it is there, its clock).
- **Raced.** A plain access. If another thread's step does not commute with it, the two race, and the
  race check throws `.illegal` in either order.

| Operation | Shared access | Stop | Verdict |
|---|---|---|---|
| `atomicLoadC`, `atomicStoreC`, `atomicRmwC`, `cmpxchgC`, `cmpxchgWeakC`, their `As`, `Ptr`, `Unordered` and byte-order (`COf`) forms | the location's messages | `pickC`, first | good |
| `spawnC`, `SyncOp.spawn` | thread table, spawner's clock | is a stop | good |
| `assignmentChoiceC` (spawn budget) | live children of the caller: own | `pickC`, first | good |
| `SyncOp.asyncChoice` | number of threads | is a stop | good |
| `groupAsyncC`, `groupConcurrentC`, `groupDeferC`: `Thread.groupAdd` after the spawn | the group's tasks | the spawn's | good: std adds the task to the group's count under the pool's mutex, before the task can run |
| `groupTake` in `groupAwaitC`, `groupCancelC` | the group's tasks and awaiter | **was missing** | finding 5, `yieldC` |
| `groupAdd`, `groupTake`, `groupDone`: the accesses to the group's bytes | raced, or atomic without a value | as the operation | good: the model reads no value from them |
| `groupTake`: release of the deferred tasks | their gate | the same | good: they may start later than their release |
| `groupDone` in `groupAwaitC`, `groupCancelC` | the group's awaiter | the last join's | good: between the end of the last task and this step, the awaiter waits at its join, and another thread can move then. A call without a task has no awaiter to end |
| `cancelPending`, first test in `groupAwaitTaskC` | the thread's request | **was missing** | findings 3 and 4, `yieldC` |
| `cancelPending`, later tests in `groupAwaitTaskC` and in `lateCancelC` | the thread's request | the join's or wait's, first | good: join and wait only change own state before the test |
| `lateCancelC` in an await of an empty group | the thread's request | the await's | good: std returns `ok` and leaves the request |
| `cancelPending`, first test in `futexWaitCancelableC` (and `COf`) | the thread's request | none | good: see below |
| `takeCancel` after a test | the thread's request: own once it is there | the test's | good |
| `requestCancel` in `groupCancelC` and in `groupAwaitTaskC` | the tasks' requests, the futex queue | **was missing** | findings 1 and 2, `groupRequestC` |
| `dropCancels`, `Future.dropCancel` | requests of tasks that have ended | the join's | good: no thread reads them |
| `isTask` | none (the thread's id) | none | good |
| `joinC`, `SyncOp.join` | the joined thread's clock and record | is a stop | good |
| `detachC` | the caller's handle: own | none | good: `Mem.freeRaces` treats a detached thread as one that is not joined |
| `transferHandleC` | the handle's owner | none | good: a proof step with no native counterpart; the translator does not emit it |
| `checkJoinedByChild` at a thread's end | the thread's handles: own | none | good: a joiner may run later than the end |
| `futexWaitC`, `osUnfairWaitC`, `SyncOp.wait`, `SyncOp.unfairWait` | the word, the queue | is a stop | good: the kernel's compare and sleep are one step |
| `futexWakeC`, `threadFutexWakeC`, `SyncOp.wake` | the queue | is a stop | good |
| `osUnfairTryC`, `osUnfairReleaseC` | the lock's word | `pickC`, first | good |
| `unfairRecursionCheck` after a failed try | the lock's holder | the try's | good: only the holder itself starts or ends "held by the current thread" |
| `mutexOwnerCheck` (`osUnfairUnlockC`, translated `FutexImpl.unlock`) | the lock's holder | none | good: as above; if another thread overwrites the word of a held lock, the release after it finds the wrong bytes |
| `Future.asyncC`: record, id | the record: fresh, then raced | the spawn's | good |
| `Future.complete`, `Future.take`, the loads and stores of a `Future` | the record, the future's storage: raced | none | good |
| `Future.cancelC`: `requestCancel` | the task's request | `.yield`, first | good: one task, one request |
| `Future.awaitC`, `consumeC` | the task | the join's | good; an await that std would cancel is rejected (`checkFutureCancelation`) |
| `checkCancelC` | the thread's request | `.yield`, first | good |
| `ConcM.tlsThread` | the thread's own blocks: raced | none | good |
| `TimedSched`, `TimedBody`, `TimedCall` | none: one thread, and wakes from the environment only at its events | every operation is its own event | good |

`Capture`, `Detach`, `Endian`, `Share`, `Fair`, `ScOrder`, `TimedBudget` and `TimedClient` add rules,
statements or clients over these operations, and no access of their own.

**`futexWaitCancelableC`.** Suppose the request arrives between the thread's last stop and the first
test. std returns `error.Canceled` at once. The model has a run with the same result: the test
finds nothing, the request arrives at the wait's own stop, the wait returns at once (the value differs,
or a spurious return), and `lateCancelC` delivers the request. The fixture compares the two sets of
results, with and without a stop before the test, for a word that matches and one that does not
(`waitCanceled`); they are equal.

## Not covered here

- **A stop is not a promise that the thread waits.** `groupAwaitTaskC` tests for a request before each
  join, not during it. The run in which the request arrives during the join has the results of the one
  in which the awaiter stays at its stop until the request is there. But the schedule in which the
  awaiter goes on too early stays in the model. If a task ends only when it is canceled, that
  schedule is a `.deadlock` that std does not have. This is conservative.
- **A group that nobody awaits.** A task's own accesses at its end (`fetchSub` of `token`, and the last
  one's plain read and write of `state`) are recorded at the end of the await that joins it, with the
  task's clock at its end (`Thread.groupLeave`). A run that never awaits or cancels the group does not
  record them, so an access of another thread that races only with them is accepted there. An exact
  model needs a hook at the end of a thread.
- **The value of the group.** The model writes nothing into the group's bytes and never reads them. A
  group that is `undefined`, or that the program overwrote while it had no task, is used as before.
  The race check does not see that: the accesses are ordered.
- **Allocation (open, a second finding).** `Zig.rawAlloc`, `Zig.alloc`, `Os.mmap` and `Os.Malloc.malloc`
  are plain `MemM` steps, so they run in the turn of the operation before them. The address of a new
  block depends on the blocks that are live then. Client: a worker sets `x` and then allocates `p`;
  `main` frees `q` only after it has seen `x`; the worker compares the two addresses. In the model the
  allocation is in the turn of the store, so `q` is still live, and the addresses differ in every
  schedule and for every placement. With a stop before the allocation, a placement that proposes the
  address of `q` gives equal addresses in one schedule. Natively (`page_allocator`, aarch64-macos,
  Zig 0.17.1) they were equal in 24 of 50000 rounds. The translated `PageAllocator` is not affected: it
  reads its address hint atomically before `mmap`, and that is a stop. A failure budget
  (`Mem.oracleDenies`) depends on the order in the same way. The fix belongs to the allocator and OS
  models, not to this change.
