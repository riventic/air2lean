import StoreBuffer.Mutant.ReleaseAcquire.Gen
import ZigLean.Conc.RunResult

/-!
# Mutant `release_acquire`: the stores are `.release` and the loads `.acquire`

The statement of `storeBuffer_ne_zero` is false for the mutant's translation: under the schedule that
takes option 1 at its choices 1, 2, 4 and 9 and option 0 at every other one, the last load to run reads
the message before the store that already ran, and both threads read 0.
-/

open Zig

namespace StoreBuffer.Mutant.ReleaseAcquire

theorem fails : ∃ σ, Witness.okVal (Sched.run ⟨.any, .available⟩ dispatch 1000
    (fun n => if n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 9 then 1 else 0) storeBuffer (mem0 σ)) = some 0 := by
  refine ⟨.fresh, ?_⟩
  simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run]
  decide +kernel

end StoreBuffer.Mutant.ReleaseAcquire
