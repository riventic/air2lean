import Publish.Mutant.RelaxedPublish.Gen
import ZigLean.Conc.RunResult

/-!
# Mutant `relaxed_publish`: the producer publishes with a relaxed store

The statement of `publishRead_safe` is false for the mutant's translation: under the schedule in which
the clean program reads 42 (`Publish.Run.reads`), `main` gets the pointer, but the producer's write of
42 did not happen before its read, which is a data race (`.illegal`).
-/

open Zig

namespace Publish.Mutant.RelaxedPublish

theorem fails : Witness.errOf (Sched.run ⟨.any, .available⟩ dispatch 1000
    (fun n => if n ∈ [1, 2] then 1 else 0) (publishRun 8) (mem0 .fresh #[])) = some .illegal := by
  simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run]
  decide +kernel

end Publish.Mutant.RelaxedPublish
