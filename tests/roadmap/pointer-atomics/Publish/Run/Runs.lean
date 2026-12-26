import Publish.Run.Gen
import ZigLean.Conc.RunResult

/-!
# `publishRead` over std's `FixedBufferAllocator`

Runs of the closed program `publishRun` (publish_run.zig), evaluated by the kernel, so both values of
`publishRead_spec` occur: one schedule reads the published 42, another one reads nothing, and an
allocator without room gives 0. (That the hypotheses of the theorems hold together is
`Publish.Admission.admitted`.) The mutants fail on such schedules
(`Publish/Mutant/*/Fails.lean`): `RelaxedPublish` on the one of `reads`.
-/

open Zig

namespace Publish.Run

/-- The run of `publishRun room` in which the scheduler takes option 1 at the choices `ones` and
option 0 at every other one. -/
def run (room : BitVec 8) (ones : List Nat) : Result (Except ErrName (BitVec 32) × Mem) :=
  Sched.run ⟨.any, .available⟩ dispatch 1000 (fun n => if n ∈ ones then 1 else 0)
    (Except.ok <$> publishRun room) (mem0 .fresh #[])

/-- The producer runs first and `main` reads what it published. -/
theorem reads : Witness.okVal (run 8 [1, 2]) = some 42 := by
  simp (config := { singlePass := true, unfoldPartialApp := true }) only [run, zig_run]
  decide +kernel

/-- `main` loads the slot first. -/
theorem reads_nothing : Witness.okVal (run 8 []) = some 0 := by
  simp (config := { singlePass := true, unfoldPartialApp := true }) only [run, zig_run]
  decide +kernel

/-- No room for the node: nothing is published. -/
theorem no_room : Witness.okVal (run 3 [1, 2]) = some 0 := by
  simp (config := { singlePass := true, unfoldPartialApp := true }) only [run, zig_run]
  decide +kernel

end Publish.Run
