import TwoLocks.Mutant.WrongRelease.Gen
import ZigLean.Conc.RunResult

/-!
# Mutant `wrong_release`: the holder of `b` unlocks `a`

The statement of `twoLocks_safe` is false for the mutant's translation: under the schedule that
always takes option 0 the `unlock` of the free mutex `a` reaches `unreachable`.
-/

open Zig

namespace TwoLocks.Mutant.WrongRelease

theorem fails : ∃ σ, Witness.errOf (Sched.run ⟨.any, .available⟩ dispatch 1000 (fun _ => 0)
    (twoLocks ⟨⟩) (mem0 σ)) = some .unreachable := by
  refine ⟨.fresh, ?_⟩
  iterate 5 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

end TwoLocks.Mutant.WrongRelease
