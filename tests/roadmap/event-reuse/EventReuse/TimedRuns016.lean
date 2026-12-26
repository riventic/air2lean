import EventReuse.Timed016
import EventReuse.Runs

/-!
# Runs of std's `Io.Event.waitTimeout` of Zig 0.16.0 through a vtable

`TimedRuns.lean` for 0.16.0, whose wait reads no clock. `check.sh` checks it over 0.16.0's
translation.

* `timed_safe`: the start memory has all that `TimedClient.lean`'s results ask for.
* `timeout_run`, `late_set_run`, `woken_run`, `alone_run`, `twice_expired`: as for 0.17.1.
* `spurious_run`: a wait **without a timeout** gives `error.Timeout`. A wake left over from an earlier
  futex wait ends the futex wait, and std takes each wake-up that finds the event not set for the end
  of the timeout. So the contract of 0.16.0's wait says nothing about time after `error.Timeout`.
-/

namespace EventReuse.TimedRuns

open Zig Zig.Conc Zig.FAssn EventReuse EventReuse.Spec EventReuse.Client EventReuse.Runs

attribute [local instance] handExt

/-- **No run of `twiceTimed` over this `Io` gives an error**, for every timeout. -/
theorem timed_safe {env : Env} (henv : env.spawn = .available) {σ : Placement} {fuel : Nat}
    {o : Nat → Nat} (to : Io_Timeout) {e : Error} (he : e ≠ .stackOverflow) :
    (Sched.run env dispatch fuel o (twiceTimed io to) (Mem.ofGlobals σ gs)).run ≠ some (.error e) :=
  twiceTimed_safe (V := ⟨fun _ => True, fun _ _ => True⟩) (R := emp) env henv (by decide +kernel)
    (timed_env σ [] rfl rfl)
    (Mem.Has.emp (Mem.noStack_of_stacks (Mem.ofGlobals_stacks σ gs).1))
    (fun _ _ _ _ _ _ _ => trivial) trivial he

attribute [local zig_run] handCall waitCall beside mainWait run

/-- **The wait times out**, and no task has set the event. -/
theorem timeout_run : outcome (run (mainWait (at_ 5)) []) =
    some ((.error "Timeout", false), [0, 1, 2]) := by
  iterate 6 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-- **`error.Timeout` does not say that the event is not set**. -/
theorem late_set_run :
    outcome (run (mainWait (at_ 5)) [0, 1, 0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 1]) =
      some ((.error "Timeout", true), [0, 1, 2]) := by
  iterate 6 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-- **The event is set while the waiter waits**. -/
theorem woken_run :
    outcome (run (mainWait (at_ 5)) [0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1]) =
      some ((.ok (), true), [0, 1, 2]) := by
  iterate 6 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-- **A wait without a timeout that no task ends is a deadlock**. -/
theorem alone_run :
    Witness.errOf (run (Io_Event_waitTimeout (box 4) io .none) []) = some .deadlock := by
  iterate 6 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-- **`twiceTimed` gives 36** also when a wait times out. -/
theorem twice_expired : Witness.okVal (run (twiceTimed io (at_ 5)) [] gs) = some 36 := by
  iterate 6 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-- **A wait without a timeout gives `error.Timeout`** when the thread has a wake left over from an
earlier futex wait. -/
theorem spurious_run :
    outcome (run (Io_Event_waitTimeout (box 4) io .none) [] gsB #[0]) =
      some (.error "Timeout", [0, 1]) := by
  iterate 6 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

end EventReuse.TimedRuns
