# C14: `Thread.Condition.timedWait`

`handoff` of `cond_timed.zig` spawns a producer and waits for its value with a timeout; when that wait
times out, it waits again without one. Zig 0.15.2 and 0.14.1, for x86_64-linux (`air`;
`CondTimed/Gen.lean` is the retained 0.15.2 translation) and aarch64-macos (`air-macos`). `Spec.lean`,
`Client.lean`, `Runs.lean` and `Neg.lean` are one text for all of them.

The generic part is in the library. `ThreadCondCode` (`ZigLean/Sep/Std/ThreadCond.lean`) describes std's
condition with the wait for every timeout, `ThreadCondWait.lean` has the one walk of it, and
`ThreadCondTimed.lean` makes the wait with a timeout a `CondTimedImpl`, over the parts of
`Thread.Futex.timedWait` (OSF-01), `Futex.Deadline` and `std.time.Timer` (OSK-01). `check.sh` takes the
program's instances from `Proofs/Threadsync` and puts them over each translation. What differs by target
is the futex code, the timer's names and the mutex: on macOS `Thread.Mutex` is the OS's `os_unfair_lock`
(premise OSL-01), whose contended value is 1 and not 3, and the clock is `UPTIME_RAW` (`Timer.clk`). std's
condition is the same code on both.

## What is proved, and under which premises

- `Spec.lean`, `timedCond`: std's condition with `timedWait` meets `CondTimedImpl` for every clock that
  premise OSK-01 allows (`Os.Env.ClockLt`) and a waiter whose clock state has readings in a
  range where the elapsed time fits (`Os.ElapsedFits`). Premise OSK-03 (`Os.Env.ClockFits`) gives such a
  range (`Os.FitsU64`): the timer's clock reads at most
  `2^64 - 10^9` ns, about 584 years after its start. The two premises hold together (`Client.lean`,
  `clocks_exist`). OSK-03 is necessary: with a clock that jumps by `2^64` ns, which
  OSK-01 allows (`Timer.overflowClock_osk`), `Timer.read` panics (`Runs.lean`, `overflow_run`).
- `Client.lean`: `handoff` gives 7 under every schedule (`handoff_spec`), and no schedule gives an error
  other than a stack overflow (`handoff_safe`), for every timeout, with `signal` and `broadcast`, for
  clocks with `Os.ElapsedFits`. `handoff_spec_osk` and `handoff_safe_osk` have the premises OSK-01 and
  OSK-03. The proof uses the contracts of the sync objects only.

After either result the caller holds the mutex and is out of the condition. `ok` is as after `wait`.
`error.Timeout` gives nothing more: the OS may end a timed wait at any time, so it says nothing about the
clock, and a signal may come after the waiter has left, so it says nothing about the producer. A waiter
that finds a signal after its timeout takes it and returns `ok`; so a waiter that returns
`error.Timeout` leaves no signal behind, and owes no wake.

`CondTimedImpl` extends the contract of the cancelable wait, which `Thread.Condition` does not have.
`CondImpl.uncanceled` gives it that part: its cancelable wait is `wait`, and no request is ever pending.

- `Runs.lean`: kernel-computed runs: the wait times out; it times out and takes a signal that came before
  it left; it is woken; `handoff` receives the value after a timeout; the panic above.
- `Neg.lean`: "after `error.Timeout` nobody signaled" and "the wait never times out" have no proof. For
  the first, `assume_run` is a run of a client that relies on it and fails.
- `mutations.py`: the waiter that timed out keeps its registration; it returns without the mutex; it
  leaves although there is a signal, each for both targets. For macOS: `DarwinImpl.wait` that passes
  no timeout to `__ulock_wait2`; a `Thread.Mutex.unlock` that keeps the `os_unfair_lock`. Each breaks an instance and a run.
- `check.sh --native VERSION` runs `native.zig` on an aarch64-macos host (native.txt is the output). It
  is an observation and no part of a proof.
