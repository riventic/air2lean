# C14: an event and a wait group used twice

A client may `reset` an event or a wait group after a wait and use it again. The contracts are
`EventImpl` (`ZigLean/Sep/Sync/Event.lean`: `wait`, `set`, `reset`, `isSet`) and `WaitGroupImpl`
(`ZigLean/Sep/Sync/WaitGroup.lean`: `startMany`, `finish`, `wait`, `reset`, `isDone`).

| Version | Code | Result here |
|---|---|---|
| 0.17.1 | `Io.Event` over any `Io` | meets the contract; the client `twice` is proved |
| 0.16.0 | `Io.Event` over any `Io` | the same Lean files hold over its translation |
| 0.15.2, 0.14.1 | `Thread.ResetEvent`, `Thread.WaitGroup` | meet the contracts; one run completes |

## The event

`event_reuse.zig` is translated with `--io-model translated` (0.17.1: `EventReuse/Gen.lean`,
retained). `main` spawns a task and waits for its event, resets the event, spawns a second task and
waits again. The first task can still be inside `set` when the second round starts.

- `Spec.lean`: std's `Io.Mutex` and `Io.Event` meet their contracts over every `Io` whose two futex
  slots meet `IoFutexImpl`.
- `Protocol.lean`, `Steps.lean`, `Ops.lean`: the client's protocol, for every implementation of the
  mutex and event contracts.
- `Client.lean`: `twice` gives 36 under every schedule (`twice_spec`), and no schedule gives an error
  other than a stack overflow (`twice_safe`), for every such `Io`, when spawns succeed. The proof
  uses the contracts only.
- `Runs.lean`: the hand model's futex gives such an `Io` (`hand_env`). Two kernel-computed runs
  complete.
- `Neg.lean`: a first wait that also sees the second task's store has no proof.
- `mutations.py`: four changes (no reset; a reset after the second spawn; a `set` before the store; a
  std `reset` that leaves the event set). Each one breaks a proof and a run.

## The wait group

`group.zig` does the same with a `Thread.WaitGroup`, and asserts `isDone` and `!isSet` after the
reset. `GroupSpec.lean` has the instances of the two contracts, and `GroupRuns.lean` one
kernel-computed run. `check.sh` takes the futex and event instances from `Proofs/Threadsync`. There is
no proof of `group.zig`'s `twice` for every schedule.
