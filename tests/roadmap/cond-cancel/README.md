# C14: the cancelable condition wait

Why `CondImpl` has no `wait_cancelable_wp` yet. `cond_cancel.zig` has two programs that cancel a
waiter of `Io.Condition.wait` while another thread signals. With a condition that keeps its
wake-ups and its cancelations, no schedule of either program deadlocks.

| Version | `Io.Condition.wait` | Result here |
|---|---|---|
| 0.16.0 | `waitInner(…, false)` | translates; loses a wake-up and a cancelation (`CondCancel/Runs.lean`) |
| 0.17.1 | `waitTimeout(…, .none)`, `deregister` | rejected by the translator |

**0.16.0 is wrong: its code does not keep the condition's invariant** (`FCond.Inv`), so the
contract is false for it. Each theorem of `CondCancel/Runs.lean` is one kernel-computed run of the
translated std code that ends in a deadlock:

- `cancelThenWait_lost`: the canceled waiter reads `signals = 0`; the signal gives `(waiters,
  signals) = (1, 1)`; the waiter's `waiters -= 1` leaves `(0, 1)`. The next waiter registers
  `(1, 1)`, and `signal` posts only while `waiters > signals`, so that waiter sleeps for good.
- `cancelWhileSignaled_lost`: the waiter's futex wait returned `error.Canceled`, which consumes the
  request. The waiter then finds a signal, takes it and returns without the error.

Native runs and the upstream state are in
[`docs/upstream/condition-cancel-lost-wakeup.md`](../../../docs/upstream/condition-cancel-lost-wakeup.md):
0.17.0 has the fix (`deregister`).

**0.17.1 has no translation.** `wait` calls `waitTimeout(…, .none)`, which contains
`Io.Clock.Timestamp.now` and `Io.futexWaitTimeout`. The default mode has no model of either (premise
STD-05 covers `Io.futexWait` only). `--io-model translated` has no contract for the slots `now` and
`futexWait` (engine ledger, `io-open-interface`). `check.sh` requires both rejections.

**The model's cancelable futex wait can drop a request** (`cancelThenWait_undelivered`):
`Zig.futexWaitCancelableC` checks for a request, then sleeps. A request between the two is not
delivered, and the thread sleeps with it pending. `Io.Threaded` repeats its interrupt until the
thread takes the request. The model only adds a deadlock, so no theorem is wrong, but "no
deadlock" is false in the model for a client that cancels a thread in this wait, also when the
condition is right.

```sh
lake build air2lean
bash tests/roadmap/cond-cancel/check.sh
python3 -B scripts/fixture-exports.py verify cond-cancel    # needs the patched compilers
```
