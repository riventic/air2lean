import TwoLocks.Mutant.LockOrder.Gen
import ZigLean.Conc.RunResult

/-!
# Mutant `lock_order`: `inner` takes `a` while it holds `b`

The statement of `twoLocks_safe` is false for the mutant's translation: under the schedule that
takes option 1 at its choices 9 and 10 and option 0 at every other one, one thread holds `a` and
waits for `b` while the other holds `b` and waits for `a` (`.deadlock`).
-/

open Zig

namespace TwoLocks.Mutant.LockOrder

theorem fails : ∃ σ, Witness.errOf (Sched.run ⟨.any, .available⟩ dispatch 1000
    (fun n => if 9 ≤ n ∧ n < 11 then 1 else 0) (twoLocks ⟨⟩) (mem0 σ)) = some .deadlock := by
  refine ⟨.fresh, ?_⟩
  iterate 5 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

end TwoLocks.Mutant.LockOrder
