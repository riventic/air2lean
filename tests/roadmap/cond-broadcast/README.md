# C14: condition broadcast

`cond_broadcast.zig` references std's condition broadcast of the Zig version that compiles it:
`Io.Condition.broadcast` (0.16.0, 0.17.1) or `Thread.Condition.broadcast`, which is
`FutexImpl.wake(.all)` (0.14.1, 0.15.2), with `Thread.Futex.wake`. `exports.json` exports it
for every supported version into `air/<version>` (pinned by `exports.lock.json`).

The contract is `CondImpl.broadcast_wp` (`ZigLean/Sep/Sync/Cond.lean`): a thread out of the
condition's code, outside or holding the mutex, returns with its caller part and the history post
`FCond.SigPost … true`: the state write it read or wrote at or after every write that happened
before its call is served (`waiters ≤ signals`), so every waiter registered before the call has
its signal. Every implementation proves it: `Sync.ioCond` (`Proofs/Sync/Cond.lean`,
`Io.Condition.broadcast`, which `examples/sync`'s `producerAll` calls) and `Threadsync.threadCond`
(`Proofs/Threadsync/Cond.lean`, `Thread.Condition.broadcast`, referenced by
`examples/threadsync`).

| Version | std function | Proved translation it equals |
|---|---|---|
| 0.17.1 | `Io.Condition.broadcast` | `tests/golden/0.17.1/sync/Gen.lean` |
| 0.16.0 | `Io.Condition.broadcast` | `Proofs/Sync/Gen.lean` |
| 0.15.2 | `Thread.Condition.broadcast`, `FutexImpl.wake(.all)`, `Thread.Futex.wake` | `Proofs/Threadsync/Gen.lean` |
| 0.14.1 | rejected | none |

`check.sh` translates each export and requires every translated function to equal, line for
line, the same function of the proved program's translation, so the theorem about the proved
one is a theorem about each version's code. The wake goes down to the translated
`Thread.Futex.wake`. 0.14.1's `Thread.Futex.LinuxImpl.wake` calls `math.cast`, which 0.15.2's
proved wake does not, so it is not the proved code. The export holds no `math.cast`, so the
translator rejects 0.14.1 (`the callee 'math.cast…' has no AIR file and no model`), and
`check.sh` requires that rejection. `examples/threadsync`, the proved implementation, is
0.15.2-only.

## The clients

`examples/threadsync` (Zig 0.15.2) and `examples/sync` (0.16.0, 0.17.1) each have `handoffAll`:
the hand-off whose producer, `producerAll`, calls the condition's broadcast
(`Thread.Condition.broadcast`, `Io.Condition.broadcast`). The proofs use only the contracts:

- `Handoff.wp_broadcast` (`Proofs/Shared/Handoff/Ops.lean`), once for every layout and every
  `CondImpl`: the producer's broadcast step from `CondImpl.broadcast_wp`. The post with
  `all = true` gives the signal's post (`FCond.SigPost.mono`), so the registered waiter is
  signalled.
- `Threadsync.HO.handoffAll_spec` (every completed run returns 7) and `handoffAll_safe` (no data
  race, no deadlock, no panic, under every schedule) in `Proofs/Threadsync/Handoff.lean`: the
  results of the code structure `ThreadHandoffCode` (`Proofs/Shared/Handoff/ThreadCode.lean`) at the
  instance `allCode`, with `Threadsync.threadMutex`, `threadCond` and `resetEvent`.
- `IoHandoffCode.run_spec` and `run_safe` (`Proofs/Shared/Handoff/IoCode.lean`): the `Io` hand-off as a
  code structure, proved once for every translation and every `MutexImpl`, `CondImpl` and
  `EventImpl` (the walks use the contracts' rules and never unfold an implementation; the
  producer's wake-up is the contract's `signal` or `broadcast`). `Sync.Handoff.handoffAll_spec`
  and `handoffAll_safe` (`Proofs/Sync/Handoff.lean`) are these results at the public
  translation's instance `allCode` (`Sync.ioMutex`, `ioCond`, `ioEvent`), and
  `Proofs/Sync/HandoffCases.lean` has the same statements at the Zig 0.17.1 case's instance: an
  instance is a translation's names and code equations, no proof about the protocol.
- The differential test runs both natively and in the model (`tests/diff/threadsync`,
  `tests/diff/sync`).

`examples/sync` also has `gatePair` (0.16.0, 0.17.1): two threads (`gateWaiter`) wait on one
`Io.Condition` under an `Io.Mutex` until `open` is set, and the main thread opens the gate
(`gateOpen`: `open = true` under the mutex, then one `broadcast`), joins both and returns the
number of waiters that passed, 2. `Sync.Gate.gatePair_spec` (`Proofs/Sync/Gate.lean`): a run
that finishes gives 2, under every schedule; `gatePair_safe`: no run gives an error. Both are the
results of the `Io` gate's code structure `IoGateCode` (`Proofs/Sync/Gate/IoCode.lean`, once for every
translation and every implementation of the mutex and condition contracts) at the public
translation's instance `code`; `Proofs/Sync/GateCases.lean` has the same statements at the golden
cases' instances (0.17.1 Linux, 0.16.0 Linux and Darwin). The broadcast wakes both waiters by the
contract's `CondImpl.broadcast_wp`. `Sync.Gate.gatePair_completes` is one kernel-computed run
under a schedule in which both waiters sleep in their wait before the gate opens; the
differential test runs it natively and in the model (`tests/diff/sync`). That every schedule
finishes is open: it needs a fairness premise (register C14; C13).

`mutations.py` holds the clients' designated mutants. Each is one change of the broadcasting
function (`producerAll`, `gateOpen`) in a client's committed translation, built in a check tree
where the sync objects' contract proofs must still build and the named declarations of the
client must fail (no other). `sync`'s `handoffAll` mutants have the prefix `io-`, `gatePair`'s
`gate-`:

| Mutant | Change | Killed by |
|---|---|---|
| `broadcast-is-signal`, `io-broadcast-is-signal` | `signal` in place of `broadcast` | the client's proof: `threadsync`'s walk has the broadcast contract's rule only; `sync`'s code structure `allCode` states the contract's `broadcast` as the producer's wake-up, so its code equation fails, and with it `handoffAll_spec` and `handoffAll_safe`, which are its results |
| `broadcast-dropped`, `io-broadcast-dropped` | no wake-up | the client's proof (the walk, the code equation), and the kernel-computed run `handoffAll_completes` (a lost wake-up: the main thread is not woken) |
| `gate-broadcast-is-signal` | `gateOpen` signals in place of `broadcast` | the client's proof: the code structure `code` states the contract's `broadcast` in `gateOpen`'s equation, so the equation fails, and with it `gatePair_spec` and `gatePair_safe`; and the kernel-computed run `gatePair_completes`: both waiters sleep, the signal wakes one, and `main`'s join of the other deadlocks |

The `handoffAll` clients have one waiter, the main thread, so `broadcast-is-signal` is still a
correct program and the differential run does not tell it from the original. `gatePair` has two,
so its signal mutant is a wrong program.

```sh
lake build air2lean
bash tests/roadmap/cond-broadcast/check.sh
bash tests/roadmap/cond-broadcast/check.sh --export    # needs the patched compilers
```

Scope: `sync`'s client has an instance per translation whose `Io.Event` has a contract
(`EventImpl`): the public 0.16.0 one and the 0.17.1 Linux case. The 0.16.0 Linux and Darwin
golden cases have `Io.Mutex` and `Io.Condition` contracts but no `Io.Event` one yet (engine
ledger, `case-walk-copies`: `IoEventCode`); their instances need only that. Timeouts and
cancellation (`Io.Condition.wait`, `waitTimeout`) stay outside the contract (register C14).
