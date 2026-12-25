# C14: a mutex and a condition that start after a join

A program may run and join threads before it makes a mutex and a condition, and other threads may run
while it uses them. `cond_late.zig` is such a program (`late`):

1. `main` spawns a helper that gives the first value, and joins it.
2. `main` stores the `Box`: a mutex, a condition, an event and the data. The value is the helper's.
3. `main` spawns a bystander, which waits on the event only. It may sleep there from before the first use
   of the condition until `main` sets the event at the end.
4. `main` spawns a producer. The two use the mutex and the condition. `main` returns 7.

| Version | Code | Result here |
|---|---|---|
| 0.17.1 | `Io.Mutex`, `Io.Condition`, `Io.Event` over any `Io` | `late` is proved |
| 0.16.0 | the same | the same Lean files hold over its translation; `Cond016.lean` for the condition |
| 0.15.2 | `Thread.Condition` | not done |

- `Spec.lean`, `Cond.lean`: std's code meets the contracts of the mutex, the event and the condition over
  every `Io` whose two futex slots meet `IoFutexImpl`.
- `Client.lean`: `late` gives 7 under every schedule (`late_spec`), and no schedule gives an error other
  than a stack overflow (`late_safe`), for every such `Io`, when spawns succeed. The proof is `LateCode`'s
  (`Proofs/Shared/Late`: the client's protocol and walks, for every implementation of the three
  contracts).
- `Runs.lean`: the hand model's futex gives such an `Io` (`hand_env`). In one kernel-computed run the
  bystander and `main` both wait, in another only the bystander does. A wrong client that reads the seed
  before the join ends in an error, a data race; after the join it reads 3 (`early_run`).
- `Neg.lean`: the condition's contract does not give that `ready` is true after `main`'s first wait.
- `mutations.py`: four changes (the `Box` made before the join; no signal; no loop around the wait; the
  event not set). Each one breaks the proof. The kernel computes another result for three of them. The
  third has none in this program: std's condition wakes no waiter without a signal, and the only signal
  comes after `ready` is true.
- `check.sh --native`: the program gives 7 in 5200 runs with std's `Io.Threaded` on aarch64-macos, of
  which 3200 run in 32 threads at once.

## The two phases

Until the join there is no lock. This phase has a protocol of its own (`ForkJoin.first`,
`ZigLean/Sep/Sync/ForkJoinFirst.lean`), which knows only spawns and joins and works for every such first
phase. `phased` (`ZigLean/Conc/Phase.lean`) puts it before the protocol of the lock and the condition,
which starts at `main`'s stores with the helper joined (`Late.inv_of_box`).

## What this does not show

The bystander starts after the stores of the `Box`. A thread that already sleeps when the lock's bytes are
stored is refused: the lock's invariant asks that these stores happened before every sleeping thread
(`sleeper_first_refused`, `tests/roadmap/cond-start`). That is the row
`lock-start-under-sleeper` of `assurance/engine-ledger.json`. So `FCond.Inv.start` is used here with an empty
futex queue.
