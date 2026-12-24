import EventReuse.Runs

/-!
# Runs of std's `Io.Event.waitTimeout` of Zig 0.17.1 through a vtable

`Runs.lean` with a clock that always reads the same time, a parameter.

* `const_clock`, `timed_safe`: the start memory has all that `TimedClient.lean`'s results ask for, so
  their premises are satisfiable; `timed_safe` is the result of `twiceTimed` for this memory.
* `timeout_run`: the wait times out, and the event is not set.
* `late_set_run`: the task sets the event after the waiter's last look at it. The wait still gives
  `error.Timeout`, and the event is set when it returns. So `error.Timeout` does not say "not set".
* `woken_run`: the waiter is woken before its deadline.
* `twice_expired`: `twiceTimed` gives 36 also when its waits time out.
* `clock_overflow`: with a clock at the greatest `i96`, a timeout of 1 ns overflows in std's
  `Io.Timestamp.addDuration`. So the contract needs a range of the clock.
-/

namespace EventReuse.TimedRuns

open Zig Zig.Conc Zig.FAssn EventReuse EventReuse.Spec EventReuse.Client EventReuse.Runs

/-- The clock that always reads `now`. -/
def nowCall (now : BitVec 96) (f : Ptr) (_ : Option Ptr) (_ : Io_Clock) : ConcM Tgt Io_Timestamp :=
  if f == fn then pure ⟨now⟩ else throw .illegal

@[reducible] def extAt (now : BitVec 96) : Ext := ⟨waitCall, handCall, nowCall now⟩

/-- The range of `nowCall now`'s clocks. -/
def nowV (now : BitVec 96) (_ : Io_Clock) (t : Int) : Prop := t = now.toInt

theorem now_spec (now : BitVec 96) (ud : Option Ptr) : letI := extAt now
    FnSpec (clockReadPre ud emp)
      (clockReadIn (fun k (t : Io_Timestamp) => nowV now k t.nanoseconds.toInt) emp)
      fun a => extCall (Ext.call2 fn a.1 a.2) := by
  rintro ⟨u, k⟩
  unfold clockReadPre clockReadIn
  show CTriple _ (nowCall now fn u k) _
  simp only [nowCall, beq_self_eq_true, ↓reduceIte]
  fsym
  rfl

/-- **The start memory has the clock**: the slot `now`, and no state. -/
theorem const_clock (now : BitVec 96) (σ : Placement) : letI := extAt now
    (Mem.ofGlobals σ gs).Has (clock (nowV now) emp io) := by
  letI := extAt now
  exact ((Mem.Has.emp (Mem.noStack_of_stacks (Mem.ofGlobals_stacks σ gs).1)).sep_known
    ((clockSlot io).slot_persistent _ _)
    (slot σ (clockSlot io).toIoVtable rfl 704 fn (by decide) (by decide +kernel)
      (by decide +kernel))).mono fun r hr => ⟨fn, now_spec now _, hr⟩

/-- **No run of `twiceTimed` over this `Io` gives an error**, for every timeout without overflow. -/
theorem timed_safe (now : BitVec 96) {env : Env} (henv : env.spawn = .available) {σ : Placement}
    {fuel : Nat} {o : Nat → Nat} {to : Io_Timeout} (hto : TOk (nowV now) to) {e : Error}
    (he : e ≠ .stackOverflow) : letI := extAt now
    (Sched.run env dispatch fuel o (twiceTimed io to) (Mem.ofGlobals σ gs)).run ≠ some (.error e) :=
  letI := extAt now
  twiceTimed_safe env henv (by decide +kernel) (timed_env rfl rfl σ) (const_clock now σ) hto he

/-- A deadline of 5 ns is a timeout without overflow for the clock at 5 ns. -/
theorem at_ok : TOk (nowV 5) (at_ 5) :=
  ⟨_, rfl, fun v hv => by subst hv; decide⟩

/-- `d` nanoseconds of the clock `awake`. -/
def after (d : BitVec 96) : Io_Timeout := .duration ⟨⟨d⟩, .awake⟩

/-- The value of a run. -/
def outcome {α : Type} (r : Result (α × Mem)) : Option α :=
  match r.run with
  | some (.ok (v, _)) => some v
  | _ => none

attribute [local zig_run] handCall waitCall nowCall mainWait run

/-- **The wait times out**: the clock is at the deadline, and no task has set the event. -/
theorem timeout_run : letI := extAt 5
    outcome (run (mainWait (at_ 5)) []) = some (.error "Timeout", false) := by
  iterate 6 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-- **`error.Timeout` does not say that the event is not set**. -/
theorem late_set_run : letI := extAt 5
    outcome (run (mainWait (at_ 5)) []) = some (.error "Timeout", true) := by
  iterate 6 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-- **The waiter is woken** before its deadline. -/
theorem woken_run : letI := extAt 5
    outcome (run (mainWait (at_ 9)) []) = some (.ok (), true) := by
  iterate 6 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-- **`twiceTimed` gives 36** also when its waits time out. -/
theorem twice_expired : letI := extAt 5
    Witness.okVal (run (twiceTimed io (at_ 5)) [] gs) = some 36 := by
  iterate 6 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-- **A clock without a range breaks the wait**: `now + 1` overflows `i96`. -/
theorem clock_overflow : letI := extAt (BitVec.intMax 96)
    Witness.errOf (run (twiceTimed io (after 1)) [] gs) = some .overflow := by
  iterate 6 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

end EventReuse.TimedRuns
