# C14: `Thread.ResetEvent.timedWait` and `std.time.Timer`

`event_timed.zig` waits for an event with a timeout while a task sets it (`once`), waits for it without
one (`untimed`; the contract has both waits), and reads a `std.time.Timer` (`measure`). Zig 0.15.2 and
0.14.1, for x86_64-linux (`air`; `EventTimed/Gen.lean` is the retained 0.15.2 translation) and
aarch64-macos (`air-macos`). `Spec.lean`, `Client.lean`, `Runs.lean` and `Neg.lean` are one text for all
of them.

The generic part is in the library: `ZigLean/Sep/Std/ThreadFutexTimed.lean` (`Thread.Futex.timedWait`
down to the OS wait, premise OSF-01: `futex_4arg` with a `timespec`, or `__ulock_wait2` with
nanoseconds), `ThreadTimer.lean` (`Timer.start` and `Timer.read` down to `clock_gettime`, premise
OSK-01), `ThreadDeadline.lean` and `ThreadEventTimed.lean`
(`Thread.ResetEvent.timedWait` as an `EventTimedImpl`). `check.sh` takes the program's instances from
`Proofs/Threadsync` and puts them over each translation. What differs by target is the futex code and
the timer's names: the clock is `BOOTTIME` on Linux and `UPTIME_RAW` on macOS (`Timer.clk`).

What std does on macOS: from macOS 11 on, the first for aarch64, `DarwinImpl.wait` calls `__ulock_wait2`,
which takes the timeout as a `u64` of nanoseconds. std cuts a long timeout to a `u32` of microseconds only
for the older `__ulock_wait`, which the translation does not have, so `timeout_overflowed` stays `false`.
0 means no timeout there, so `Thread.Futex.timedWait` handles 0 itself. `EINTR` and `EFAULT` return as a
wake-up, `ETIMEDOUT` gives `error.Timeout`, and the model (OSF-01) gives no other errno for a live word.

## What is proved, and under which premises

`Spec.lean`, `timedEvent`: std's event with `timedWait` meets `EventTimedImpl` for every clock that premise
OSK-01 allows (`Os.Env.ClockLt`) and a waiter whose clock state has readings in a range where the elapsed
time fits (`Os.ElapsedFits`). Premise OSK-03 (`Os.Env.ClockFits`) gives such a range (`Os.FitsU64`): the timer's clock reads at most `2^64 - 10^9` ns, about 584 years after its start. The
two premises hold together (`Timer.steadyClock_osk`). OSK-03 is necessary: with a clock that reads 0 and then `2^64` ns, which
OSK-01 allows (`Timer.overflowClock_osk`), `Timer.read` panics (`Runs.lean`, `measure_overflow_run`, `once_overflow_run`).

After either result the waiter is out of the event's code. `ok` gives an event that is set, and the
waiter synchronized with a set. `error.Timeout` gives nothing: the OS may end a timed wait at any time, so
it says nothing about the clock, and a set may come after the last read, so it says nothing about the
event.

- `Runs.lean`: kernel-computed runs: the wait returns; it times out with the event not set; it times out
  although the event is set right after; the two panics above; the timer does not read the wall clock.
- `Client.lean`: `once(ns)` gives 0, 2 or 3 under every schedule, for every `ns`, and no schedule gives an
  error (`once_spec`, `once_safe`). 1 never comes: a wait that returned with the event not set. The proof is
  in `Proofs/Shared/EventOnce`, once for every implementation of `EventTimedImpl` and every translation;
  here are the names. `once_spec_osk` and `once_safe_osk` have the premises OSK-01 and OSK-03 on the clocks; `once_spec` and
  `once_safe` have any range with `Os.ElapsedFits` in place of OSK-03. The premises hold together (`hypotheses_hold`), and each of the three results has a run there
  (`results_reached`), so no stronger statement about the result holds. `once` has no mutex: its protocol
  has the lock without a word (`FLock.noWord`), and no thread is ever in a lock's code (`no_lock_code`).
- `Neg.lean`: "after `error.Timeout` nobody set the event", "the wait never times out" and "`once` never
  gives 2" have no proof.
- `mutations.py`: `waitUntilSet` without the check of its last read; `Thread.Futex.timedWait` that returns
  when no time is left; `Timer.read` with the subtraction swapped. For macOS: `DarwinImpl.wait` that
  passes no timeout; one that returns after `ETIMEDOUT`; a timer that reads `REALTIME`. Each breaks an
  instance and a run. For `once`: a task that does not set the event, with a wait without a timeout (a
  deadlock); no join (the task sets an event that is gone). Each breaks the instance of the client and a
  run.
- `check.sh --native VERSION` runs `native.zig` on an aarch64-macos host (native.txt is the output). It
  is an observation and no part of a proof.

The rule for `Deadline.wait` says nothing about the number of nanoseconds that it passes to the futex, so
a change of that number alone breaks no proof.
