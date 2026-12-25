import IoThreaded.Slots
import ZigLean.Conc.RunResult

/-!
# Runs of the closed clients of `Io.Threaded`

The theorems of `Twice.lean` and `Handoff.lean` are about finished runs. These are such runs, from the
program's own start memory: Lean's compiler evaluates them (`#guard`), and nothing here is a theorem.
In the kernel one run needs more than 8 GiB.

By the first schedule (always option 0) `main` runs until it sleeps. `handoff` without a producer
deadlocks by it, so there `main` sleeps in the cancelable condition wait, and in the full program the
producer wakes it.
-/

namespace IoThreaded.Runs

open Zig Zig.Conc IoThreaded.Slots

instance : Os.HasEnv := ⟨.example⟩

/-- The run of `main` whose schedule's first choices are `l` (then option 0). -/
def run (main : ConcM Tgt (Except ErrName (BitVec 32))) (l : List Nat)
    (disp : Tgt → ConcM Tgt Unit := dispatch) :=
  Sched.run ⟨.any, .available⟩ disp 2000 (fun n => l.getD n 0) main (mem0 .fresh)

/-- `main` first, the threads first, and a mix. -/
def schedules : List (List Nat) :=
  [[], List.replicate 40 1, (List.range 60).map (· % 2), (List.range 60).map (· / 3 % 2)]

#guard schedules.all fun l => Witness.okVal (run iothreaded_threadedTwice l) == some 36
#guard schedules.all fun l => Witness.okVal (run (iothreaded_threadedHandoff false) l) == some 7
#guard schedules.all fun l => Witness.okVal (run (iothreaded_threadedHandoff true) l) == some 7
#guard Witness.errOf (run (iothreaded_threadedHandoff false) [] fun _ => pure ()) matches
  some .deadlock

end IoThreaded.Runs
