# The futex slots of `Io.Threaded`

`iothreaded.zig` reaches std's own implementations of `futexWaitUncancelable`, `futexWait` and
`futexWake`, the functions that `Io.Threaded`'s vtable holds, and has five closed clients of them:
`threadedCounter` (`Io.Mutex`), `threadedTwice` (`Io.Event.wait`), `threadedTwiceTimed`
(`Io.Event.waitTimeout`, which also reads the clock through the slot `now`), `threadedHandoff`
(`Io.Condition.wait`) and `threadedHandoffTimed` (`Io.Condition.waitTimeout`; 0.17.1 only, since 0.16.0's
condition has no such wait). The waits of the last four are cancelable. The clients share one global
`var threaded: Io.Threaded = .init_single_threaded`, whose start value has undefined parts and a
constant allocator. They translate under `--io-model translated --allocator-model translated` for
0.16.0 and 0.17.1 on x86_64-linux and aarch64-macos, down to the OS futex (OSF-01, OSF-02) and the clock
(OSK-01). The exports stop at the functions that the other slots reach and no futex path does
(`exports.json`).

The contract of these slots is `IoFutexImpl`
([interfaces.md](../../../docs/interfaces.md#stdio)). The translated functions are an instance:

| file | what it shows |
|---|---|
| `Syscall.lean` | `Syscall.start` and `finish` are the library's registration code (`SyscallCode`) |
| `Linux.lean`, `Macos.lean` | the target's futex functions are the library's futex code, so `futex : IoFutexImpl` |
| `Client.lean` | `threadedCounter` gives 4 under every schedule, and no schedule gives an error other than a stack overflow |
| `Twice.lean` | `threadedTwice` gives 36 under every schedule, and no schedule gives an error other than a stack overflow; who is ready for its cancelable waits |
| `Cond0_16_0.lean`, `Cond0_17_1.lean` | the version's `Io.Condition` with its cancelable wait meets `CondCancelImpl` over `futex` |
| `Handoff.lean` | `threadedHandoff` gives 7 under every schedule, and no schedule gives an error other than a stack overflow |
| `Runs.lean` | finished runs of `threadedTwice` and `threadedHandoff`, evaluated by the compiler; without its producer `handoff` deadlocks |
| `Clock.lean` | the slot `now` is a clock slot at the clocks of OSK-01, and `futexWait` with a timeout is the contract's wait (`TimedWord`) |
| `Event0_16.lean`, `Event0_17.lean` | the version's `Io.Event.waitTimeout` over these slots is an `EventTimedImpl` |
| `TwiceTimed.lean` | `threadedTwiceTimed` gives 36 under every schedule, and no schedule gives an error other than a stack overflow |
| `TimedBase.lean` | the clocks, the start memory and the outcome that the runs with a timeout share |
| `TimedRuns.lean` | runs of the wait: a timeout, a set just after it, a wake; the closed client's hypotheses hold together |
| `CondTimed.lean` (0.17.1) | `Io.Condition.waitTimeout` over these slots is a `CondTimedImpl` |
| `HandoffTimed.lean` (0.17.1) | `threadedHandoffTimed` gives 7 under every schedule, and no schedule gives an error other than a stack overflow |
| `HandoffTimedRuns.lean` (0.17.1) | runs of the condition's wait: a timeout, a signal just after it, a wake; the closed client's hypotheses hold together |
| `Cancel.lean`, `Sched.lean` | why the contract asks for what it does, and who establishes it |

The six rules and the wait with a timeout are proved once in the library, for every version and OS
(`ZigLean/Sep/Std/ThreadedFutex.lean`, `ThreadedFutexCode.impl`, `ThreadedFutexCode.timedWord`). The
files here only show that the translation is that code. Every file is one text for all four
translations, except the target's and the version's: `check.sh` compiles the target's file as
`IoThreaded.Futex` and the version's condition as `IoThreaded.Cond`, and `check-timed.sh` the
version's event as `IoThreaded.TimedEvent`.

## The wait with a timeout

`check-timed.sh VERSION` has the files about it, for one version and both targets. The `main` of
`threadedTwiceTimed` waits twice with a timeout of a millisecond on the clock `awake`, and again without one
when the wait ends with an error. The `main` of `threadedHandoffTimed` does so once, at a condition.

- `futexWait` turns its timeout into nanoseconds, and reads the clock for a deadline. It is the contract's
  wait for every timeout with `FutOk`: the clock is one of OSK-01, and the deadline minus every reading is
  an `i96`. Two runs show that both are needed: a deadline at the least `i96` overflows
  (`TimedRuns.overflow_run`), and a CPU clock is outside the OS model (`TimedRuns.cpu_run`).
- Every duration up to 2^94 ns on a clock of OSK-01 is a timeout of the event's wait (`duration_ok`). No
  bound on the elapsed time is assumed, unlike for `std.time.Timer` (`Os.ElapsedFits`), whose nanoseconds
  are a `u64`.
- The proof uses that a reading of the clock fits a `timespec` (`Os.Env.ClockLt`), and no order of two
  readings. `TimedRuns.closed_safe` is the result for clocks that OSK-01 allows, so its hypotheses hold
  together.
- `error.Timeout` does not say that the event is not set (`TimedRuns.late_set_run`, `timeout_not_unset`).
- The condition's wait computes `now - deadline`, and the slot below it `deadline - now`. The two overflow at
  different ends of `i96`, so `CondTimed.Ok` asks for both; the same durations have it.
- The condition's `error.Timeout` does not say that nobody signaled (`HandoffTimedRuns.absorbed_run`,
  `timeout_not_unsignaled`): a signal that comes just after the timeout goes with the waiter that leaves. So
  `handoffTimed` looks at its predicate again.
- `timed_mutations.py`: a slot that drops the timeout, a time left with the wrong sign, a kernel timeout that
  std takes for unreachable, a condition's waiter that times out and stays counted, and one that returns
  without the mutex. Each breaks a proof and a run.

## Why the contract asks for what it does

Each is a theorem about the translated code:

* `Ready` (the cancelable wait): the wait reads the `threadlocal` `Thread.current`, and is safe for no
  protocol where it is undefined (`Cancel.wait_not_safe`). The main thread and every thread of
  `std.Thread` start with it `null` (`Cancel.main_ready`, `Cancel.thread_ready`). A client keeps the
  variable in the waiting thread's part, and is then ready at every state of its protocol
  (`Twice.main_ready`); a part with no memory is never ready (`Twice.plain_not_ready`).
* `FutexCompare` (the waits without a lock): the kernel's compare is an atomic load. Where another
  thread concurrently accessed a larger atomic location over the word, it is a racing mixed-size
  access (`.unspecified`; `Sched.wait_not_safe`, `Sched.no_compare`).
* The client's facts at every part of the thread: the Linux wait sleeps with its `timespec` block on
  the thread's part (`Futex.sleeps_with_its_block`) and frees it after the sleep, so an invariant that
  only survives the scheduler's steps is not enough (`Futex.liveP_refutes`).
* The clamp of a wake's count to `maxInt(i32)`: std's Linux code (`Futex.wake_clamps`).
* `wakePre`: the macOS wake is a loop, whose ticks the caller's part pays
  (`Futex.empty_part_does_not_pay`).
* `Slots` in the memories that know the userdata's address: a slot function first checks its
  `userdata`, so it is not the wait in every memory (`Sched.slot_ne`).

`Cancel.deaf` is an instance of the contract whose cancelable wait ignores every cancelation
request: the contract does not promise that a request is delivered.

## Limits

* `Ready` holds for a thread that `Io.Threaded` did not start. In a task of `Io.Threaded` itself,
  `Thread.current` points to a shared record, and the cancelable wait changes its status word. That is
  no step on the thread's part, so the contract does not cover it (engine-ledger row
  `s6-futex-hand-rows`). So no request is ever pending at the `main` of these clients
  (`Pending` of `futex` is `False`). The proofs do not use it, except 0.16.0's
  condition: its canceled waiter loses wake-ups, and its wait has the contract for this reason only
  ([`cond-cancel`](../cond-cancel/README.md)).
* The proofs know the address of the program's `Io.Threaded`, not its fields: the futex functions read
  none.

`check.sh` translates the committed exports, elaborates them and audits the proofs over each
(`scripts/theorem_universe.py gate`: standard axioms only, kernel replay). The translations are not
retained.
