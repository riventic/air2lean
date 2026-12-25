# C14: an event and a wait group used twice

A client may `reset` an event or a wait group after a wait and use it again. The contracts are
`EventImpl` (`ZigLean/Sep/Sync/Event.lean`: `wait`, `set`, `reset`, `isSet`) and `WaitGroupImpl`
(`ZigLean/Sep/Sync/WaitGroup.lean`: `startMany`, `finish`, `wait`, `reset`, `isDone`).

| Version | Code | Result here |
|---|---|---|
| 0.17.1 | `Io.Event` over any `Io` | meets the contracts; the clients `twice` and `twiceTimed` are proved |
| 0.16.0 | `Io.Event` over any `Io` | the same Lean files hold over its translation; `Timed016.lean` for its `waitTimeout` |
| 0.15.2, 0.14.1 | `Thread.ResetEvent`, `Thread.WaitGroup` | meet the contracts; one run completes |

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

## The wait group

`group.zig` does the same with a `Thread.WaitGroup`, and asserts `isDone` and `!isSet` after the
reset. `GroupSpec.lean` has the instances of the two contracts, and `GroupRuns.lean` one
kernel-computed run. `check.sh` takes the futex and event instances from `Proofs/Threadsync`. There is
no proof of `group.zig`'s `twice` for every schedule.
