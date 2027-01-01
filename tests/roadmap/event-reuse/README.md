# C14: an event and a wait group used twice

A client may `reset` an event or a wait group after a wait and use it again. The contracts are
`EventImpl` (`ZigLean/Sep/Sync/Event.lean`: `wait`, `set`, `reset`, `isSet`) and `WaitGroupImpl`
(`ZigLean/Sep/Sync/WaitGroup.lean`: `startMany`, `finish`, `wait`, `reset`, `isDone`).

| Version | Code | Result here |
|---|---|---|
| 0.17.1 | `Io.Event` over any `Io` | meets the contracts; the clients `twice`, `twiceTimed` and `twicePaused` are proved |
| 0.16.0 | `Io.Event` over any `Io` | the same Lean files hold over its translation; `Timed016.lean` for its `waitTimeout` |
| 0.15.2, 0.14.1 | `Thread.ResetEvent`, `Thread.WaitGroup` | meet the contracts; the client `twice` is proved |

## The event

`event_reuse.zig` is translated with `--io-model translated` (0.17.1: `EventReuse/Gen.lean`,
retained). `main` spawns a task and waits for its event, resets the event, spawns a second task and
waits again. The first task can still be inside `set` when the second round starts.

- `Spec.lean`: std's `Io.Mutex` and `Io.Event` meet their contracts over every `Io` whose two futex
  slots meet `IoFutexImpl`.
- `Client.lean`: `twice` gives 36 under every schedule (`twice_spec`), and no schedule gives an error
  other than a stack overflow (`twice_safe`), for every such `Io`, when spawns succeed. The proof is
  `TwiceCode`'s (`Proofs/Shared/EventRounds`: the client's protocol and walks, for every implementation
  of the mutex and event contracts), which `tests/roadmap/io-threaded` uses too.
- `Runs.lean`: the hand model's futex gives such an `Io` (`hand_env`). Two kernel-computed runs
  complete.
- `Neg.lean`: a first wait that also sees the second task's store has no proof.
- `mutations.py`: four changes (no reset; a reset after the second spawn; a `set` before the store; a
  std `reset` that leaves the event set). Each one breaks a proof and a run.

## The wait with a timeout

`twiceTimed` is `twice` with `waitTimeout` first in each round. When that wait ends with an error,
`main` waits again without a timeout. The contract is `EventTimedImpl`
(`ZigLean/Sep/Sync/EventTimed.lean`); `error.Timeout` and `error.Canceled` do not say that the event
is not set.

- `Timed.lean` (0.17.1), `Timed016.lean` (0.16.0): std's `Io.Event` meets the contract over every
  `Io` whose futex slots meet `IoFutexImpl` with `TimedWord`. The timeouts that the slot covers and the
  state that it needs, such as a clock's, are parameters (`Timing`). For 0.17.1 also every clock slot,
  with the clocks and ranges `V` that it answers and a state `R`. 0.17.1 loops to a deadline; 0.16.0
  makes one futex wait and reads no clock itself.
- `TimedClient.lean`: `twiceTimed` gives 36 under every schedule (`twiceTimed_spec`), and no schedule
  gives an error other than a stack overflow (`twiceTimed_safe`), for every timeout without overflow.
- `TimedRuns.lean`, `TimedRuns016.lean`: the start memory has all that these results ask for
  (`timed_safe`). Kernel-computed runs: the wait times out; it times out although the event is set at
  its return (`late_set_run`); the event is set while it waits; with `.none` and no task it is a
  deadlock (`alone_run`). In 0.16.0 a wait with `.none` gives `error.Timeout` after one early
  return of the futex (`spurious_run`); in 0.17.1 it goes on (`early_none_run`).
- `TimedNeg.lean`: three claims have no proof: `error.Timeout` means "not set"; the wait never times
  out; every wait ends, also one with `.none`.
- `mutations.py`: four more changes, each with a run that then has another outcome.

0.17.1's wait passes the futex its timeout and not the deadline, so a duration starts again after an
early return ([draft](../../../docs/upstream/event-wait-timeout-restart.md)). The contract does not say
when a timeout comes.

## A solver that works in the pauses (C04)

`twicePaused` is `twice` with a budgeted solver first in each round (`solvePausedWithin`): each step
follows a read of the clock below the deadline, and after a step without an answer the solver waits on
the round's event until the deadline. The clock and the solver are contracts over abstract states
(`Budget.Model`, `Proofs/Shared/Budget.lean`).

- `PausedSpec.lean`: what `solvePaused` promises (`SolvePausedStmt`), from which `air2lean-invgen` writes the invariant of
  its loop (`PausedInv.lean`).
- `Paused.lean`: `solvePaused_wp` holds in every client's protocol, for every `Io` whose futex slots meet
  `IoFutexImpl` with `TimedWord`, every clock and every solver. `solved`, `expired` and `capped` have the
  meaning of `Budget.Post`, and `error.Canceled` comes from the wait after a step. Whether the event or
  the deadline ended a wait, the thread has the clock and the solver again. This is partial correctness:
  a wait without a wake returns when the clock lets it, which no contract promises.
- `PausedClient.lean`: `twicePaused` gives 36 under every schedule (`twicePaused_spec`), and no schedule
  gives an error other than a stack overflow (`twicePaused_safe`).
- `PausedRuns.lean`: a solver and a clock that meet the contracts (`paused_safe`). Kernel-computed runs:
  the answer comes after a pause; the deadline comes during a pause; the event is set while the solver
  runs, and it still returns `expired` (`late_set_run`); the cap runs out. One schedule serves both
  versions.
- `PausedNeg.lean`: two claims have no proof: the cap never runs out; the solver's return means that the
  event is set.
- `mutations.py`: a step more than the cap, an expired budget reported as an answer, and a client that
  takes the solver's return for the event.

## The wait group

`group.zig` does the same with a `Thread.WaitGroup`: `main` starts one task, waits, resets the group,
asserts `isDone` and `!isSet`, and starts a second task. The first task can still be inside `finish`,
at the event's `set`, when `main` resets the group. 0.16.0 and 0.17.1 have only
`Io.Threaded`'s private `WaitGroup`, without `reset` and `isDone`.

- `GroupSpec.lean`: std's `Thread.ResetEvent` and `Thread.WaitGroup` meet the two contracts.
  `check.sh` takes the futex, event and mutex instances from `Proofs/Threadsync`.
- `GroupClient.lean`: `twice` gives 2 under every schedule (`twice_spec`), and no schedule gives an
  error other than a stack overflow (`twice_safe`), when spawns succeed. So no assertion on `isDone` or
  `isSet` fails. The proof is `GroupTwiceCode`'s (`Proofs/Shared/GroupRounds`: the client's protocol
  and walks, for every implementation of the mutex, wait-group and event contracts).
- `GroupRuns.lean`: one kernel-computed run.
- `group_mutations.py`: a client without the reset, and one that resets the group while the first task
  can still call `finish`. Each one breaks the proof, and the run then ends at a failed assertion.
