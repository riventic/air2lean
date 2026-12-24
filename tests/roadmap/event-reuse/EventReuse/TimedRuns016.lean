import EventReuse.Runs

/-!
# Runs of std's `Io.Event.waitTimeout` of Zig 0.16.0 through a vtable

`TimedRuns.lean` for 0.16.0, whose wait reads no clock. It is checked over 0.16.0's translation as the
module `EventReuse.TimedRuns` (`check.sh`).

* `timed_safe`: the start memory has all that `TimedClient.lean`'s results ask for.
* `timeout_run`, `late_set_run`, `woken_run`, `twice_expired`: as for 0.17.1.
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
  twiceTimed_safe (V := fun _ _ => True) (R := emp) env henv (by decide +kernel)
    (timed_env rfl rfl σ)
    (Mem.Has.emp (Mem.noStack_of_stacks (Mem.ofGlobals_stacks σ gs).1)) trivial he

/-- The value of a run. -/
def outcome {α : Type} (r : Result (α × Mem)) : Option α :=
  match r.run with
  | some (.ok (v, _)) => some v
  | _ => none

attribute [local zig_run] handCall waitCall mainWait run

/-- **The wait times out**, and no task has set the event. -/
theorem timeout_run : outcome (run (mainWait (at_ 5)) []) = some (.error "Timeout", false) := by
  iterate 6 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-- **`error.Timeout` does not say that the event is not set**. -/
theorem late_set_run : outcome (run (mainWait (at_ 5)) []) = some (.error "Timeout", true) := by
  iterate 6 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-- **The waiter is woken**. -/
theorem woken_run : outcome (run (mainWait (at_ 5)) []) = some (.ok (), true) := by
  iterate 6 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-- **`twiceTimed` gives 36** also when its waits time out. -/
theorem twice_expired : Witness.okVal (run (twiceTimed io (at_ 5)) [] gs) = some 36 := by
  iterate 6 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-- **A wait without a timeout gives `error.Timeout`** when the thread has a wake left over from an
earlier futex wait. -/
theorem spurious_run :
    outcome (Sched.run ⟨.any, .available⟩ dispatch 100 (fun _ => 0)
      (Io_Event_waitTimeout (box 4) io .none)
      { Mem.ofGlobals .fresh gsB with woken := #[0] }) = some (.error "Timeout") := by
  iterate 6 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

end EventReuse.TimedRuns
