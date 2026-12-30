# Futures (`std.Io.Future`, Zig 0.17.1 and 0.16.0)

`Io.Group` support is **not** general async support. Groups are a separate model
([std-models.md](std-models.md) §Thread model, [spawn-failure.md](spawn-failure.md)). Futures
are qualified separately, and only for the APIs listed here. Every other `std.Io` async,
cancelation or I/O-operation API is rejected with a reason, or has no model. A task may call an
OS primitive that a model registry binds (§An environment operation in a task).

## Qualified APIs (Zig 0.17.1 and 0.16.0)

| Zig API | Model (`ZigLean/Conc/Future.lean`) | Notes |
| --- | --- | --- |
| `io.async(function, args)` | `Zig.asyncWithPolicyC` (outcomes `Zig.asyncC`, `Zig.asyncEagerC`) | Any worker result type `T` that the memory model encodes. |
| `Future(T).await(io)` | `Zig.awaitC` | Returns the task's complete result. An `E!T` result propagates its error. |
| `Future(T).cancel(io)` | `Zig.cancelC` | Returns the task's result or the `error.Canceled` that the task propagated. |
| `io.checkCancel()` | `Zig.checkCancelC` | The only cancelation point that the model delivers. |

The table rows are in `Air2Lean/StdModels.lean` and are version-qualified to `0.16.0` and
`0.17.1` (`std.Io` has no `async` before 0.16.0). The
translator maps `Io.Future(T)` to `Zig.Future T` (`Ty.future`). It checks the exporter's field
offsets (`any_future` at 0, `result` at `alignUp 8 (align T)`) and the worker's signature
against the future's result type.

## Rejected APIs

| API | Reason |
| --- | --- |
| `Io.concurrent` | Its guaranteed unit of concurrency and `ConcurrencyUnavailable` are not modelled for futures. |
| `Io.recancel`, `Io.swapCancelProtection` | Re-arming and cancel protection are not modelled. |
| `Io.Select(U).async/concurrent/await/cancel/cancelDiscard` | Select queues task results. Only `Io.async` futures are qualified. |
| `Io.Batch.awaitAsync/awaitConcurrent/cancel`, `Io.operate`, `Io.operateTimeout` | `std.Io`'s own operations and batches are not modelled. |
| `Io.sleep`, `Io.futexWaitTimeout` | The model has no clock. |
| A cancelation point other than `Io.checkCancel` that an `Io.async` task can reach, in a program that calls `Future.cancel` | This covers a cancelable `Io.futexWait` (also inside `Io.Mutex.lock` or `Io.Condition.wait`), `Io.Group.await` and a nested `Future.await`. std would deliver the request there, but the model does not (`checkFutureCancelation`). |
| `Future.await` that an `Io.Group` task can reach (also through a task it may run inline), in a program that calls `Io.Group.cancel` | std's `await` hands the awaiting task's cancelation request to the awaited future (`await` in `Io/Threaded.zig`); the model's `awaitC` is a plain join (`checkFutureCancelation`). |
| `threadlocal` storage that an `Io.async` or `Io.Group` task can reach | std runs these tasks on pooled worker threads (or the caller's thread) whose instances outlive a task; the model gives each task fresh instances (`checkIoTaskThreadlocals`, [generated-code.md](generated-code.md#thread-local-storage)). |

## Semantics

These rules follow the audited `lib/std/Io.zig` and `lib/std/Io/Threaded.zig` of 0.16.0 and
0.17.1. `Io.Future(T)`, `Io.async` and `Io.checkCancel` are byte-identical in the two versions.
In `Io/Threaded.zig`, `async`, `await`, `cancel` and `checkCancel` differ only by the builtin renames
(`@backingInt`, `@fromBackingInt`) and by `mutexLockUncancelable`, which is 0.17.1's name for
0.16.0's uncancelable `mutexLock` (same body).

- **Task states.** `Io.async` allocates a runtime record (`Io.AnyFuture`, `Future.slotAlloc`)
  and spawns the task. The task is a thread. It is *pending/running* until its last step writes
  the worker's result into the record (`Future.complete`), and then it is *completed*. `await`
  and `cancel` *consume* the future. They join the task, copy the result into
  `Future.result`, free the record and set `any_future = null`. The caller's `errno` may change
  ([spawn-failure.md](spawn-failure.md#the-callers-errno)).
- **Await** returns the result. Error unions are values, so a task's `error.X` reaches the
  awaiter unchanged.
- **Cancel** first passes a scheduling point (std's request is an atomic status update). It then
  records a request (`Mem.cancels`) and awaits. A task observes the request only at
  `Io.checkCancel`. That point acknowledges the request once and returns `error.Canceled`. A
  task that completes without reaching it returns its ordinary result. An unacknowledged
  request is dropped. Cancel never invents a result: it returns the task's own value.
- **Idempotent, as std documents.** `await`/`cancel` on a consumed future return the stored
  `result` without a sync op (`Future.awaitC_consumed`). The native fixture `awaitTwice`
  confirms this behaviour. A *second sequential* await is therefore not illegal.
- **Any thread, one at a time.** A thread that `Io.async` happened before may await or cancel the
  future (`Thread.handleOpen`, THR-11). `await` is not threadsafe: two threads that consume one
  future concurrently race on the `Future` value or consume its task twice, and the result is
  `.illegal`.
- **Must be consumed.** Only `await`/`cancel` release the record and join the task. A future that
  nobody consumed when `main` ends is a leak: `.illegal`, unless a detached thread still runs
  (`Sched.State.leaks`).
- **Execution.** `Io.async` promises no thread. As for `Io.Group.async`, the run's environment
  (`Zig.Env`, `docs/std-models.md`) picks the execution (`SyncOp.asyncChoice`,
  `Zig.asyncWithPolicyC`): a task thread (`Zig.asyncC`), or the caller at once
  (`Zig.asyncEagerC`), which `Io.Threaded` does once `async_limit` tasks may be busy, under
  `single_threaded`, and when the record allocation or worker spawn fails (`Env.spawn`). A
  caller run gives a future that is born consumed: no record, no thread and no ownership
  transfer. A deferred task (`AsyncEnv.any`) is a task thread, which the scheduler may run as
  late as the awaiter's join. The translation's `--spawn-policy` does not change this; every
  proof covers both executions.
- **Ownership.** The task gets its by-value argument tuple as a spawn target. `Tgt.captures`
  classifies every field for `Zig.FCapture.grant`, as for `Thread.spawn`. The task owns the
  result cells of its record until the join returns them to the awaiter. The record is not a
  capture.

## Proofs and evidence (`tests/roadmap/futures`)

`ZigLean/Conc/FutureLemmas.lean` holds the semantic rules. It is proof-only and is not part of
`ZigLean.lean`. It provides the result-cell rules (`Holds`, `complete_holds`, `take_eq`), the
round trips of pending and consumed futures, idempotence, and a rely-guarantee protocol for one
task (`futureProto`). Its invariant puts the pending record at a nonnegative offset, so the result cells
(8 bytes and more into it) are not in an `errno` cell, which a start may change
([spawn-failure.md](spawn-failure.md#the-callers-errno)). The protocol has a task rule (`task_wp`), spawner rules (`wp_asyncWithPolicyC`,
`wp_asyncC`, `wp_asyncEagerC`, `await_wp`, `cancel_wp`, `await_consumed_wp`, `cancel_consumed_wp`) and a cancelation-point rule (`wp_checkCancelC`).

`Futures/Proofs.lean` applies these rules to the **generated** code of `futures.zig`. The
results are partial correctness over every oracle and every fuel (`Conc.run_sound`):

- `awaitValue_result`: every result is `x *% x` (completion).
- `awaitError_result`: every result is the task's `error.Zero` or `x - 1` (error propagation).
- `cancelValue_result`: every result is `x +% 1` or `error.Canceled`. It is never another
  value (cancelation).
- `second_await`, `consumed_reads_back`: idempotence.
- `leak_illegal`, `doubleAwait_illegal`: kernel-checked schedules (`decide +kernel`) that report
  `.illegal`. `foreignAwait_ok`: a second thread consumes the future. `join_foreign_illegal`: a
  thread that the spawn did not happen before cannot.

`Futures/Strict.lean` proves `awaitValue_safe`, `awaitError_safe`, `cancelValue_safe`,
`awaitOwned_safe` and `awaitPair_safe` over both translations. For every schedule and fuel with
`env.spawn = .available`, the scheduler cannot return an error other than stack overflow.
A Zig error such as `error.Zero` or `error.Canceled` is a task result. These theorems use
`Proto.run_safe` and the full-state protocol in `ZigLean/Sep/Thread/Future.lean`.

The spawner retains the task ID. The task receives the result cells, the record's extent
and its captured resources. The join returns them to the spawner before it frees the record.
In `awaitOwned` this lets the task write the caller's output block and the caller read it
after joining. A pending `Future(void)` decodes with a result already present because
its encoding takes zero bytes. The task field still selects the join. A double free of
the future's storage breaks `awaitOwned_main` in the mutation check. `awaitOwned_result` states
what the caller gets under every schedule: the value `x` that the task wrote, with every task
joined and every block freed.

Each `*_main` theorem also says that no byte is live when the client returns (`FutureS.Freed`): the
threads' parts are the whole heap, so a block that nobody freed would stay in one of them
(`Inv.freed`). A client that leaks its future's storage breaks `awaitValue_main`.

`awaitPair` launches two tasks and awaits the older handle first. The proof uses
`Held` to connect each handle to its own table entry and shows that joining one task
preserves the other entries. The schedule checks compare the ordered difference of the
two results, so a mutant that reuses the first handle fails. Both schedule enumerators
reject an incomplete search when the run limit is reached.

`Futures/Runtime.lean` and `FallibleRuntime.lean` enumerate **every** schedule (and policy
choice) of each fixture and of the negative clients. Both cancel outcomes occur. Every schedule
of the leak and of the concurrent double await is `.illegal`, and every schedule of the await by
another thread returns. `native.zig` runs the same
source on stock Zig 0.17.1 or 0.16.0 `Io.Threaded` (`check.sh --native`), with assigned tasks and
with `async_limit = .nothing`. It also awaits and cancels futures from a `std.Thread` that did not
start the task.

The AIR of both versions is exported by `scripts/fixture-exports.py` from `exports.json`. The
retained `Futures/Gen.lean` and `FuturesEnv17/Gen.lean` are the 0.17.1 translations. `check.sh` translates both exports and
checks `Futures/Proofs.lean`, `Futures/Strict.lean`, `Futures/Runtime.lean` and `FallibleRuntime.lean` over each
version's translation. The text is the same for both versions. `Semantics.lean` runs the exported AIR by the AIR semantics
(`Air2Lean/Sem.lean`, [air-semantics.md](air-semantics.md#concurrent-functions)), tasks included: at every schedule it has
the outcome of the generated code and the same number of choices at each stop.

### An environment operation in a task

`futures_env.zig` is a task that calls the operating system. `readOne(fd, p)` makes one
`std.os.linux.read` of one byte into the parent's buffer and returns the byte count or the error;
`awaitRead(io, fd)` starts it with `Io.async`, awaits it and returns the byte, or the error. The
translation binds `os.linux.read` to the host model of ENV-03 through a model registry
(`registry-env-<version>.json`, [env-boundaries.md](env-boundaries.md)).

`EnvRead/FuturesEnv17.lean` (0.17.1; `EnvRead/FuturesEnv16.lean` is the same file for 0.16.0,
`scripts/fixtures.py instance`) proves, for every host that meets ENV-01's `Contract`, every open
handle, schedule and fuel, with `env.spawn = .available`:

- `awaitRead_result`: a returned result is the one that the host's answer to one read of one byte
  determines (`awaited`): the received byte, `error.EndOfStream` when the host sent none, or the
  task's error (`WouldBlock`, `InputOutput`, else `Unexpected`). The final host is the one after
  exactly that request, every task is joined and every block is freed.
- `awaitRead_safe`: the scheduler returns no error other than stack overflow.
- `returns_answers`: kernel runs that return each of the five kinds of result under two schedules,
  so the theorems are not vacuous.

The spawn hands the task the host fragment `hostOwn H` and the buffer, and the join returns them, so
the task's body is one `fsym` walk with the sequential host rules (`readOne_spec`). The body stops
before its request, because the threads share the host, so its specification is a
`CTriple`. The rules that let a thread use them are for every host operation with a declared footprint
(`ZigLean/Sep/Os/EnvHostThread.lean`, [sep-full-state.md](sep-full-state.md)). Without the host
fragment or without the buffer the body does not walk (the negative `example`). Two mutants of the
translation, a task that hides its error and a parent that ignores the task's count, break
`readOne_spec` and `awaitRead_main`.

## Limits

- An environment operation in a task is a bound OS primitive with a footprint (`read`, `write`,
  `close`, `readv`, `writev`; EXT-04). std's own I/O through the `Io` vtable (`Io.operate`,
  `Io.File`, batches) stays rejected. The task that makes a request holds the host exclusively:
  two tasks that make requests at the same time need a lock
  ([sep-full-state.md](sep-full-state.md), Concurrency limit).
- The strict protocol uses one result type per instance. Thread 0 spawns and consumes
  the futures. The six safety theorems use the STD-09 model. An implementation contract
  for translated Io slots remains [open](engine-ledger.md#row-io-future-contract).
  The fallible environment and `awaitTwice` are covered by runtime checks.
  The negative clients fail for every enumerated schedule and the kernel checks one schedule.
- A `Future.cancel` request is delivered only at `Io.checkCancel` (see Rejected APIs).
  `Io.Group.cancel` (C05, [std-models.md](std-models.md#spurious-wakeups-and-cancelation)) shares
  the request set `Mem.cancels`: its requests are also delivered at cancelable futex waits and
  `Io.Group.await`, and at `Io.checkCancel` when a group task reaches it.
- The all-schedules proof rules have one consumer of futures, `main` (`Future.Inv` gives it the
  table of pending tasks). An await by another thread runs in the model (`foreignAwait_ok`), but no
  proof rule covers it yet ([open](engine-ledger.md#row-io-future-contract)).
- The model has no fairness, termination, timing or native allocator claim.
