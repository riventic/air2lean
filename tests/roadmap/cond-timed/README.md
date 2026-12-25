# C14: `Thread.Condition.timedWait`

`handoff` of `cond_timed.zig` spawns a producer and waits for its value with a timeout; when that wait
times out, it waits again without one. Zig 0.15.2 (`CondTimed/Gen.lean`, retained) and 0.14.1,
x86_64-linux.

The generic part is in the library. `ThreadCondCode` (`ZigLean/Sep/Std/ThreadCond.lean`) describes std's
condition with the wait for every timeout, `ThreadCondWait.lean` has the one walk of it, and
`ThreadCondTimed.lean` makes the wait with a timeout a `CondTimedImpl`, over the parts of
`Thread.Futex.timedWait` (OSF-01), `Futex.Deadline` and `std.time.Timer` (OSK-01). `check.sh` takes the
program's instances from `Proofs/Threadsync` and puts them over each translation.

## What is proved, and under which hypothesis

- `Spec.lean`, `timedCond`: std's condition with `timedWait` meets `CondTimedImpl` in every valid
  environment **for which `Os.ElapsedFits` holds**: no reading of the timer's clock is more than
  `2^64 - 10^9` ns above an earlier one. No accepted premise gives that fact, so it is a hypothesis of
  the theorem and the theorem is no unconditional claim. It is necessary: with a clock that jumps by
  `2^64` ns, which is a valid environment, `Timer.read` panics (`Runs.lean`, `overflow_run`).
- `Client.lean`: `handoff` gives 7 under every schedule (`handoff_spec`), and no schedule gives an error
  other than a stack overflow (`handoff_safe`), for every timeout, with `signal` and `broadcast`, under
  the same hypothesis. The proof uses the contracts of the sync objects only.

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
  leaves although there is a signal. Each breaks the instance and a run.
