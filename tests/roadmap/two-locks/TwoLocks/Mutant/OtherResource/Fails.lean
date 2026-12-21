import TwoLocks.Mutant.OtherResource.Gen
import ZigLean.Conc.RunResult

/-!
# Mutant `other_resource`: `both` writes `y` under `a`, before it takes `b`

The statement of `twoLocks_safe` is false for the mutant's translation: under the schedule that
always takes option 0 one thread's `y += 1` under `a` races with the other's under `b`
(`.illegal`).
-/

open Zig

namespace TwoLocks.Mutant.OtherResource

theorem fails : ∃ σ, Witness.errOf (Sched.run ⟨.any, .available⟩ dispatch 1000 (fun _ => 0)
    (twoLocks ⟨⟩) (mem0 σ)) = some .illegal := by
  refine ⟨.fresh, ?_⟩
  iterate 5 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

end TwoLocks.Mutant.OtherResource
