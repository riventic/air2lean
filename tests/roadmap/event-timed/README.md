# C14: `Thread.ResetEvent.timedWait` and `std.time.Timer`

`event_timed.zig` waits for an event with a timeout while a task sets it (`once`), waits for it without
one (`untimed`; the contract has both waits), and reads a `std.time.Timer` (`measure`). Zig 0.15.2 (`EventTimed/Gen.lean`, retained) and 0.14.1, x86_64-linux.

The generic part is in the library: `ZigLean/Sep/Std/ThreadFutexTimed.lean` (`Thread.Futex.timedWait`
down to the OS wait, premise OSF-01), `ThreadTimer.lean` (`Timer.start` and `Timer.read` down to
`clock_gettime`, premise OSK-01), `ThreadDeadline.lean` and `ThreadEventTimed.lean`
(`Thread.ResetEvent.timedWait` as an `EventTimedImpl`). `check.sh` takes the program's instances from
`Proofs/Threadsync` and puts them over each translation.

## What is proved, and under which hypothesis

`Spec.lean`, `timedEvent`: std's event with `timedWait` meets `EventTimedImpl` in every valid environment
**for which `Os.ElapsedFits` holds**: no reading of the timer's clock is more than `2^64 - 10^9` ns above
an earlier one. No accepted premise gives that fact, so it is a hypothesis of the theorem and the theorem
is no unconditional claim. It is necessary: with a clock that reads 0 and then `2^64` ns, which is a
valid environment, `Timer.read` panics (`Runs.lean`, `measure_overflow_run`, `once_overflow_run`).

After either result the waiter is out of the event's code. `ok` gives an event that is set, and the
waiter synchronized with a set. `error.Timeout` gives nothing: the OS may end a timed wait at any time, so
it says nothing about the clock, and a set may come after the last read, so it says nothing about the
event.

- `Runs.lean`: kernel-computed runs: the wait returns; it times out with the event not set; it times out
  although the event is set right after; the two panics above.
- `Neg.lean`: "after `error.Timeout` nobody set the event" and "the wait never times out" have no proof.
- `mutations.py`: `waitUntilSet` without the check of its last read; `Thread.Futex.timedWait` that returns
  when no time is left; `Timer.read` with the subtraction swapped. Each breaks an instance and a run.

The rule for `Deadline.wait` says nothing about the number of nanoseconds that it passes to the futex, so
a change of that number alone breaks no proof.
