import StoreBuffer.Mutant.EarlyRead.Gen
import ZigLean.Conc.RunResult

/-!
# Mutant `early_read`: `main` reads `r1` before the join

The statement of `storeBuffer_safe` is false for the mutant's translation: under the schedule that
always takes option 0 `main`'s read of `r1` races with the child's store of it (`.illegal`).
-/

open Zig

namespace StoreBuffer.Mutant.EarlyRead

theorem fails : ∃ σ, Witness.errOf (Sched.run ⟨.any, .available⟩ dispatch 1000
    (fun _ => 0) storeBuffer (mem0 σ)) = some .illegal := by
  refine ⟨.fresh, ?_⟩
  simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run]
  decide +kernel

end StoreBuffer.Mutant.EarlyRead
