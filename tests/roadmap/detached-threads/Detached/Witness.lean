import Detached.Gen

/-!
# Detached threads on the translated code: run-level witnesses (C07)

The all-schedules result is `Global.lean` (`detachGlobal`: no error, result `7`). This file pins,
by kernel evaluation of `Sched.run` on the retained 0.17.1 translation (`Gen.lean`) under concrete
schedules, what the model makes of the misuses and of the detached thread's concurrency:

1. `joinAfterDetach`: the join of a consumed handle is `.illegal`.
2. `stackCaller` runs `detachStack` (a detached reader of a stack local) and stops twice. When the
   reader runs after `detachStack`'s frame exit, it reads a dead block: `.illegal`, also after
   `main`'s end. When the process exits first, the run gives `main`'s value.
3. `globalReader` runs `detachGlobal` (a detached writer of `slot`), stops and reads `slot`. When
   the writer runs at the stop, the read races with its write (a detach gives no happens-before
   edge): `.illegal` (`docs/architecture-audit/2026-12-08-detached-solo-race.md`). When `main`
   reads first and the process exits: `0`.

The translated `main` has no stop between the spawn and its end, so a detached thread runs at a stop
of a caller, here a `yield`, or after `main`'s end. No `native_decide` is used. `check.sh` also runs these
against the designated mutants of `mutations.py`.
-/

open Zig Detached

namespace Detached.Witness

/-- The outcome of a run: `ok` with its value, `.illegal`, another error or no result. -/
inductive Out where
  | ok (n : Nat) | illegal | other | none
  deriving DecidableEq

def classify : Option (Except Error (BitVec 32 × Mem)) → Out
  | some (.ok (v, _)) => .ok v.toNat
  | some (.error .illegal) => .illegal
  | some (.error _) => .other
  | none => .none

/-- The oracle that answers `cs[i]` at choice `i` (the scheduler takes it modulo the number of
options) and `0` afterwards. -/
def pick (cs : List Nat) : Nat → Nat := fun i => cs.getD i 0

/-- Irreducible for the elaborator only: the kernel evaluates it, and a refuted witness (a mutant,
`mutations.py`) reports at once instead of `decide`'s diagnosis evaluating the run again in `whnf`
(above 12 GB). -/
@[irreducible] def run (cs : List Nat) (main : ConcM Tgt (BitVec 32)) : Out :=
  classify (Sched.run ⟨.any, .available⟩ dispatch 64 (pick cs) main (mem0 .fresh)).run

def yield : ConcM Tgt Unit := ConcM.sync (Tgt := Tgt) .yield

/-- `detachStack`, then two stops. -/
def stackCaller : ConcM Tgt (BitVec 32) := do
  let r ← detachStack 5
  yield
  yield
  pure r

/-- `detachGlobal`, a stop, then a read of `slot` (block 1). -/
def globalReader : ConcM Tgt (BitVec 32) := do
  let _ ← detachGlobal 5
  yield
  ConcM.liftMem (load (BitVec 32) 4 ⟨some 1, 0⟩)

/-- `detachGlobal` returns `7` whether or not the worker runs after `main`'s end. -/
theorem detachGlobal_ok : run [] (detachGlobal 5) = .ok 7 ∧ run [1, 1, 1, 1] (detachGlobal 5) = .ok 7 := by
  decide +kernel

theorem join_after_detach_illegal :
    run [] (joinAfterDetach 5) = .illegal ∧ run [1, 1, 1, 1] (joinAfterDetach 5) = .illegal := by
  decide +kernel

/-- The reader runs after the frame exit: a use after free. -/
theorem stack_read_after_exit : run [0, 1] stackCaller = .illegal := by decide +kernel

/-- `main` ends and the process exits before the reader runs. -/
theorem stack_main_ends_first : run [] stackCaller = .ok 7 := by decide +kernel

/-- `main` ends first and the reader runs before the process exits: a use after free. -/
theorem stack_read_after_main : run [0, 0, 0, 1] stackCaller = .illegal := by decide +kernel

/-- The writer runs at `main`'s stop: `main`'s read of `slot` races with its write. -/
theorem global_read_races : run [0, 1] globalReader = .illegal := by decide +kernel

/-- `main` reads `slot` before the writer runs, and the process exits. -/
theorem global_main_first : run [] globalReader = .ok 0 := by decide +kernel

end Detached.Witness
