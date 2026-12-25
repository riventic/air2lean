# C14: the cancelable condition wait

std's `Io.Condition.wait` returns `error.Canceled` when the waiting task is canceled. Its contract is
`CondCancelImpl` (`ZigLean/Sep/Sync/Cond.lean`), an extension of `CondImpl`.

| Version | `Io.Condition.wait` | Result here |
|---|---|---|
| 0.16.0 | `waitInner(…, false)` | no contract for every `Io`: loses a wake-up and a cancelation (`Runs.lean`) |
| 0.17.1 | `waitTimeout(…, .none)`, `deregister` | meets the contract for every `Io` (`ReceiveSpec.lean`) |

The same client closed over `Io.Threaded`'s own vtable is `threadedHandoff` of
[`io-threaded`](../io-threaded/README.md), for both versions.

## 0.17.1

`receive.zig` is translated with `--io-model translated` (`CondCancel/Receive.lean`, retained). `main`
spawns a producer and receives its value: `receive` waits cancelably, and when its wait was canceled
`main` receives again without cancelation.

- `ReceiveSpec.lean`: std's `Io.Mutex`, `Io.Event` and `Io.Condition` with its cancelable wait
  (`ioCond`) meet their contracts over every `Io` whose three futex slots meet `IoFutexImpl`. The slot
  `futexWait` also needs the optional part `IoFutexImpl.CancelWord`, a cancelable wait at a word next to
  a lock.
- `ReceiveClient.lean`: `handoff` gives 7 under every schedule (`handoff_spec`), and no schedule gives
  an error (`handoff_safe`), for every such `Io` that is ready for `main`'s cancelable waits
  (`ReadyMain`) and for a producer that signals or broadcasts. The proof is that of
  `CancelHandoffCode` (`Proofs/Shared/Handoff/CancelCode.lean`), which uses the contracts only and holds
  for every translation. `ReadyMain` is for an implementation that asks nothing of `main`, as the hand
  model. `Io.Threaded` asks for `main`'s `Thread.current`: `threadedHandoff` is the instance that keeps
  it in `main`'s part.
- `ReceiveRuns.lean`: the hand model's futex gives such an `Io` (`hand_env`). Three kernel-computed runs
  cancel a waiter while threads signal, and complete. An `Io` that is ready and whose `futexWait`
  returns `error.Timeout` meets no contract (`timeout_no_env`).
- `ReceiveNeg.lean`: a client that ignores `error.Canceled` has no proof.
- `mutations.py`: three changes of `deregister` (the epoch keeps its value; `signals` is not clamped
  to the waiters that are left; the canceled waiter takes a signal). Each one breaks the proof of the
  contract, and one of the runs then deadlocks.

The wait with a timeout has its own contract and fixture, [`cond-timeout`](../cond-timeout/README.md).
The default mode has no model of the clock that `waitTimeout` reads and rejects the wait.

## 0.16.0

**0.16.0 is wrong: its code does not keep the condition's invariant** (`FCond.Inv`), so the contract is
false for it. `cond_cancel.zig` has two programs that cancel a waiter while another thread signals.
With a condition that keeps its wake-ups and cancelations, no schedule of either one deadlocks. Each of
these theorems of `Runs.lean` is one kernel-computed run of the translated std code that ends in a
deadlock:

- `cancelThenWait_lost`: the canceled waiter reads `signals = 0`; the signal gives `(waiters,
  signals) = (1, 1)`; the waiter's `waiters -= 1` leaves `(0, 1)`. The next waiter registers
  `(1, 1)`, and `signal` posts only while `waiters > signals`, so that waiter sleeps for good.
- `cancelWhileSignaled_lost`: the waiter's futex wait returned `error.Canceled`, which consumes the
  request. The waiter then finds a signal, takes it and returns without the error.

Both need a request that is pending at the waiter. Over a futex implementation where none ever is, the
wait meets the contract (`IoCondLateCancelCode.implOf`, premise `¬ F.Pending t m`). `Io.Threaded` is such
an implementation for a thread that it did not start.

Native runs and the upstream state are in
[`docs/upstream/condition-cancel-lost-wakeup.md`](../../../docs/upstream/condition-cancel-lost-wakeup.md):
0.17.0 has the fix (`deregister`).

## A limit of the hand model

**The model's cancelable futex wait can drop a request** (`cancelThenWait_undelivered`):
`Zig.futexWaitCancelableC` checks for a request, then sleeps. A request between the two is not
delivered, and the thread sleeps with it pending. `Io.Threaded` repeats its interrupt until the
thread takes the request. The model only adds a deadlock, so no theorem is wrong. The contract does not
promise when a request is delivered, so it gives no "no deadlock" for a client that relies on a
cancelation to end a wait. `handoff` does not: its receiver is woken by the producer too.

```sh
lake build air2lean
bash tests/roadmap/cond-cancel/check.sh
python3 -B scripts/fixture-exports.py verify cond-cancel    # needs the patched compilers
```
