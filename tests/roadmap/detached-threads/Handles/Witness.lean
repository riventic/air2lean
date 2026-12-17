import Handles.Gen

/-!
# Moved join handles on the translated code: run-level witnesses (C07)

`handles.zig` (`README.md`, "Handle moves") is valid Zig: each export joins its worker exactly
once and returns `v` natively. This file pins, by kernel evaluation of `Sched.run` on the retained
0.17.1 translation (`Gen.lean`) under concrete schedules, what the model makes of the three ways
a `std.Thread` value moves:

1. `joinByArg`: a joiner receives the worker's handle as a by-value spawn argument and joins it.
   The translator emits no transfer (`Thread.transferHandle`), so the joiner does not own the
   handle and its join is `.illegal` (conservative: the native run is valid).
2. `joinByShared`: `main` stores the handle in a global and a joiner joins it from there:
   `.illegal` for the same reason.
3. `joinReturned`: a helper returns the handle to its caller on the same thread, which joins it:
   ownership is per thread, so nothing moves, and the result is `v`.

The joiner of 1 and 2 reaches its join on every schedule (`main` waits for it), so every run of
1 and 2 is `.illegal`; the two schedules here are the lowest-thread one and one that runs the
newest thread first. No `native_decide` is used.
-/

open Zig Handles

namespace Handles.Witness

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

/-- Irreducible for the elaborator only: the kernel evaluates it, and a refuted witness reports
at once instead of `decide`'s diagnosis evaluating the run again in `whnf`. -/
@[irreducible] def run (cs : List Nat) (main : ConcM Tgt (BitVec 32)) : Out :=
  classify (Sched.run ⟨.any, .available⟩ dispatch 64 (pick cs) main (mem0 .fresh)).run

/-- The joiner does not own the handle it received as a spawn argument. -/
theorem joinByArg_illegal :
    run [] (joinByArg 5) = .illegal ∧ run [1, 1, 1, 1] (joinByArg 5) = .illegal := by
  decide +kernel

/-- The joiner does not own the handle it loaded from `shared`. -/
theorem joinByShared_illegal :
    run [] (joinByShared 5) = .illegal ∧ run [1, 1, 1, 1] (joinByShared 5) = .illegal := by
  decide +kernel

/-- A handle returned on the same thread stays with its owner: the join is valid and the result
is the worker's write. -/
theorem joinReturned_ok :
    run [] (joinReturned 5) = .ok 5 ∧ run [1, 1, 1, 1] (joinReturned 5) = .ok 5 := by
  decide +kernel

end Handles.Witness
