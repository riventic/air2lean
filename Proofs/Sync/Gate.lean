import Proofs.Sync.Gen
import ZigLean.Conc.RunResult

/-!
# `gatePair`: two waiters, one broadcast

`gatePair` spawns two threads (`gateWaiter`). Each locks an `Io.Mutex`, waits on an
`Io.Condition` until the gate's `open` is set, counts itself (`n += 1`) and unlocks. The main
thread opens the gate (`gateOpen`: `open = true` under the mutex, then one
`Io.Condition.broadcast`), joins both waiters and returns `n`, 2. With `signal` in place of the
`broadcast` the program is wrong: when both waiters sleep in their wait before the gate opens, the
signal wakes one, and `main`'s join of the other waits for good.

`gatePair_completes` is one kernel-computed run of the translated code (std's `Io.Mutex` and
`Io.Condition`, 0.16.0; the futex under them is the model) under such a schedule: the waiters run
whenever they can until both sleep, then the main thread opens the gate. The mutant
`gate-broadcast-is-signal` (`tests/roadmap/cond-broadcast/mutations.py`) deadlocks under it. The
proof for every schedule is open (register C14).
-/

open Zig Sync

namespace Sync.Gate

/-- The waiters first: at every turn the last thread that can go on (a waiter whenever one can;
each `1` is a turn with `main` and one waiter ready), and option 0 at every other choice (a futex
wait that would sleep sleeps). So `main` runs only while no waiter can go on: before the gate
opens, both waiters sleep in the condition's wait. -/
def waitersFirst : Nat → Nat := fun i =>
  [0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1].getD i 0

/-- One schedule completes with both waiters asleep before the gate opens (`waitersFirst`):
`gatePair` returns 2 within fuel 1000, from `mem0` with the translation's spawn policy. The
kernel computes the run once the `zig_run` set has unfolded its path (`docs/proof-tools.md`,
concrete runs of programs with loops). -/
theorem gatePair_completes :
    ∃ σ, Witness.okVal (Sched.run ⟨.any, .available⟩ dispatch 1000 waitersFirst (gatePair ⟨⟩)
      (mem0 σ)) = some 2 := by
  refine ⟨.fresh, ?_⟩
  iterate 6 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

end Sync.Gate
