# C14: the condition wait with a timeout

std's `Io.Condition.waitTimeout` of 0.17.1 returns `error.Timeout` when its deadline has passed. Its
contract is `CondTimedImpl` (`ZigLean/Sep/Sync/Cond.lean`), an extension of `CondCancelImpl`.
`cond_timeout.zig` is translated with `--io-model translated` (`CondTimeout/Gen.lean`, retained): the
`Io` value, its vtable and the timeout are parameters.

## What the caller learns

The mutex is held again in every outcome, and the waiter is out of the condition.

| Outcome | What it says | What it does not say |
|---|---|---|
| `ok` | the waiter took a signal | that the predicate holds |
| `error.Canceled` | a request was pending while the waiter was registered | that nobody signaled |
| `error.Timeout` | the clock returned a value at or past the deadline | that nobody signaled |

The futex slot has no timeout outcome: its type is `Cancelable!void`, so an expiry looks like a
spurious wake-up. `waitTimeout` then reads the clock and makes `error.Timeout` itself. A signal that
comes after the waiter's last look at the state goes with the waiter that times out, unless another
waiter needs it. So the caller looks at its predicate after each outcome.

## Files

- `Spec.lean`: std's `Io.Condition` meets the contract over every `Io` whose three futex slots meet
  `IoFutexImpl` and whose clock slot answers the clocks that `V` covers, each with values of its range
  (`ioCond`). The slot `futexWait` also needs `CancelWord` (no timeout) and `TimedWord` (any
  timeout whose time left until its deadline does not overflow, with the clock's state).
  `TOk V to` says that `V` covers the clock of `to` and that std's `i96` arithmetic with `to` does not
  overflow, and `TExpired V to` what `error.Timeout` says.
- `Client.lean`: `handoff` gives 7 under every schedule (`handoff_spec`), and no schedule gives an
  error (`handoff_safe`), for every such `Io`, every `V`, every clock state and every timeout with
  `TOk`. The proof is that of `CancelHandoffCode` (`Proofs/Shared/Handoff/CancelCode.lean`), which uses the
  contracts only. [`io-threaded`](../io-threaded/README.md) has the instance on std's own `Io.Threaded`
  (`threadedHandoffTimed`).
- `Runs.lean`: kernel-computed runs for each outcome, and an `Io` that meets every hypothesis of the
  client. Its clock counts in the program's memory, so the clock's state is not empty (`tick_env`,
  `tick_clock`, `tick_safe`).
- `Neg.lean`: a client that takes `error.Timeout` as "nobody signaled" has no proof, nor has one that
  ignores `error.Timeout`. `assume_run` is a run in which the first one fails.
- `mutations.py`: four changes of the wait. Each one breaks the proof of the contract, and the kernel
  proves that a run then has another outcome.

## Limits

- **Only the thread that holds the clock's state can wait with a timeout**, unless that state is empty
  or shared knowledge. The wait reads the clock on its caller's own part.
- **The clock needs a range.** With a clock at the greatest `i96`, a timeout of 1 ns overflows in std
  (`clock_overflow`). `V` is a parameter of the contract, not a premise. std's own `now` has the
  range of a `timespec` at the clocks of OSK-01 (`threaded_state`, `tests/roadmap/io-clock`).
- The contract does not say when a timeout comes, or that one comes.
- The default mode has no model of the clock that `waitTimeout` reads and rejects the wait.

```sh
lake build air2lean
bash tests/roadmap/cond-timeout/check.sh
python3 -B scripts/fixture-exports.py verify cond-timeout    # needs the patched compilers
```
