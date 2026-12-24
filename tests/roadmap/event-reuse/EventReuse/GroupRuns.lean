import EventReuse.GroupSpec
import ZigLean.Conc.RunResult
import ZigLean.Witness

/-!
# A run of the program that uses one `Thread.WaitGroup` twice

`twice_completes`: by the schedule that always takes option 0, `group.zig`'s `twice` ends with 2 in
the example OS environment. No assertion on `isDone` or on the event's `isSet` fails.
-/

namespace EventReuse.GroupRuns

open Zig Zig.Conc EventReuse.Group

theorem twice_completes :
    Witness.okVal (Sched.run ⟨.any, .available⟩ dispatch 1000 (fun _ => 0)
      (@twice ⟨Os.Env.example⟩) (mem0 .fresh)) = some 2 := by
  iterate 8 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

end EventReuse.GroupRuns
