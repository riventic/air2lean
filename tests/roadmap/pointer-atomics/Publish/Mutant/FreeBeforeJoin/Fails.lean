import Publish.Mutant.FreeBeforeJoin.Gen
import ZigLean.Conc.RunResult

/-!
# Mutant `free_before_join`: `main` destroys the node before the join

The statement of `publishRead_safe` is false for the mutant's translation: under a schedule in which
`main`'s last load, which is relaxed, reads the pointer before the join, its call of the allocator races
with the producer's (`.illegal`).
-/

open Zig

namespace Publish.Mutant.FreeBeforeJoin

theorem fails : Witness.errOf (Sched.run ⟨.any, .available⟩ dispatch 1000
    (fun n => if n ∈ [1, 4] then 1 else 0) (publishRun 8) (mem0 .fresh #[])) = some .illegal := by
  simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run]
  decide +kernel

end Publish.Mutant.FreeBeforeJoin
