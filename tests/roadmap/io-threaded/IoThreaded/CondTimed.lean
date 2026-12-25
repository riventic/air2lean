import IoThreaded.Cond
import IoThreaded.TimedEvent

/-!
# std's `Io.Condition.waitTimeout` over `Io.Threaded`: Zig 0.17.1

`ioCondTimed`: std's translated `Io.Condition` with its wait with a timeout is the contract's condition
(`CondTimedImpl`), over the futex slots and the clock of `Io.Threaded`'s vtable, down to the OS futex
(OSF-01, OSF-02) and clock (OSK-01). 0.16.0's condition has no such wait.

The wait makes the timeout a deadline (`toDeadline`), and after a wake-up that left no signal it reads the
clock: at or past the deadline it leaves with `error.Timeout`. It computes `now - deadline`, and the
slot `futexWait` below it `deadline - now`. The ranges of the two differ at one end of `i96`, so the
wait's timeouts `Ok` ask for both.

The proofs are `tests/roadmap/cond-timeout`'s `Spec.lean` with this program's clock slot, and the wait is the
library's code structure `IoCondTimedCode`.
-/

namespace IoThreaded.CondTimed

open Zig Zig.Conc Zig.FAssn IoThreaded.Slots IoThreaded.Futex IoThreaded.Client IoThreaded.Twice
open IoThreaded.Clock IoThreaded.Cond
open IoThreaded.TimedEvent (timedEnv toDeadline_spec)

variable [Os.HasEnv]

/-- The timeouts of the wait: the clock is one of OSK-01, and neither the condition's arithmetic nor the
slot's overflows, whatever the clock reads. -/
def Ok (to : Io_Timeout) : Prop :=
  TimedEvent.Ok to ∧ ∃ t, dec to = some t ∧ t.Ok threadedClocks

/-- Every duration up to `2^94` ns (6 * 10^11 years) on a clock of OSK-01 is one of the timeouts. -/
theorem duration_ok {d : Io_Clock_Duration} (hc : (osClock d.clock).isSome)
    (h₀ : 0 ≤ d.raw.nanoseconds.toInt) (hd : d.raw.nanoseconds.toInt ≤ 2 ^ 94) : Ok (.duration d) := by
  refine ⟨TimedEvent.duration_ok hc h₀ hd, _, rfl, hc, fun s ⟨_, _⟩ => ⟨?_, fun v ⟨_, _⟩ => ?_⟩⟩ <;>
    simp only [Os.timespecLimit, IoTimeout.Fits] at * <;> omega

/-- `dl` is what `Io.Timeout.toDeadline` returns for `to`. -/
def Deadline (to dl : Io_Timeout) : Prop := TimedEvent.Deadline to dl ∧ Ok to

/-- The check of `waitTimeout` after a wake-up that left no signal: is the clock at or past the
deadline? -/
def past (dl : Io_Timeout) (v : Slots.Io) : ConcM Tgt Bool :=
  match dl.tag with
  | .none => pure false
  | .deadline => do
    let t ← ConcM.liftMem (StateT.lift (Io_Timeout.get_deadline dl))
    let d ← Io_Clock_Timestamp_untilNow t v
    pure (Zig.ge true d.raw.nanoseconds (0 : BitVec 96))
  | .duration => throw (.site Io_Condition_waitTimeoutLocals 106 .unreachable)

/-- std's translated `Io.Clock.Timestamp.now` is the slot's clock read, with its clock. -/
theorem tnow_eq (v : Slots.Io) (k : Io_Clock) :
    Io_Clock_Timestamp_now v k = (do let t ← (clockSlot v).now k; pure ⟨t, k⟩) := by
  simp only [Io_Clock_Timestamp_now, clockSlot, fnow, IoClockSlot.now, IoVtable.read, fsym_norm,
    StateT.run'_eq, StateT.run_bind, StateT.run_pure, StateT.run_modify, StateT.run_get,
    CNorm.run_callMC, CNorm.run_callC, CNorm.run_ite, Norm.ite_bind, bind_assoc, pure_bind, map_bind,
    map_pure]
  rfl

/-- **The check** says `true` only when the clock is at or past the deadline. -/
theorem past_spec (v : Slots.Io) (to dl : Io_Timeout) (h : Deadline to dl) :
    CTriple (clock v) (past dl v) (fun b => ⟪b = true → TimedEvent.Expired to⟫ ⋆ clock v) := by
  obtain ⟨⟨t, d, ht, hd, -, hD⟩, -, t', ht', hok⟩ := h
  cases ht.symm.trans ht'
  cases dl <;> cases hd <;>
    simp only [past, Io_Timeout.tag, Io_Timeout.get_deadline, Io_Clock_Timestamp_untilNow, tnow_eq,
      Io_Clock_Timestamp_durationTo, Io_Timestamp_durationTo]
  · fsym
  · cases t <;> simp [IoTimeout.Deadline] at hD
  · obtain ⟨hon, hf⟩ := hD.ok hok
    fsym [now_spec v _ hon]
    · exact fun h => ⟨t, ht, hD.expired ⟨_, ‹_›, (hf _ ‹_›).past h⟩⟩
    all_goals exact absurd (hf _ ‹_›).sub.1 ‹_›

-- so that a wait without one of these calls fails at the call's name (timed_mutations.py)
seal Io_Condition_deregister Io_Mutex_lockUncancelable in
/-- `Io.Condition.waitTimeout`'s code in this program, over the futex slots of its `Io` values. -/
noncomputable def ioCondTimedCode :
    IoCondTimedCode Tgt (IoFutexSlots.ops slots) fun to v => (tslot v).wait to where
  toIoCondDeregCode := ioCondCancelCode.toIoCondDeregCode
  toDl := Io_Timeout_toDeadline
  past := past
  outer dl p io q := Io_Condition_waitTimeout.loop24 p io q dl
  outer_eq := ⟨_, fun _ _ _ _ => by
    simp only [Io_Condition_waitTimeout.loop24, twait_eq, IoCondCancelCode.outerOf, bind_assoc,
      pure_bind, Norm.ite_bind]
    rfl, fun dl _ _ _ => by
      have h : ioCondCancelCode.istop = .br49 := rfl
      cases dl <;>
        simp only [h, Io_Timeout.tag, past, Io_Timeout.get_deadline, callC_bind, callC_pure,
          bind_assoc, Norm.ite_bind, pure_bind] <;> rfl, fun _ _ _ _ => by rfl⟩
  waitTimeout p io q to := Io_Condition_waitTimeout p io q to
  wait_eq := ⟨_, fun _ _ _ _ => by
    simp only [Io_Condition_waitTimeout, run'_callC_bind, IoCondCode.coreOf, bind_assoc, pure_bind]
    rfl, by rfl, fun _ => by rfl⟩

/-- **std's translated `Io.Condition` over `Io.Threaded`'s futex and clock** is a condition with a wait
that can time out (`CondTimedImpl`). -/
noncomputable def ioCondTimed : CondTimedImpl Tgt Slots.Io Ok TimedEvent.Expired :=
  ioCondTimedCode.implOf Deadline futex clock timedWord ioCond rfl rfl rfl timedEnv
    (fun v => (futex.env_persistent slots v).sep (IoFutexImpl.timedEnv_persistent (timedWord v) tslot v))
    (fun _ _ h => futex.env_agreesAt h.left)
    (fun v _ h to p e n => IoFutexImpl.timedEnv_wait (W := timedWord v) h.right to p e n)
    (fun _ _ h => h.left)
    (fun _ _ _ ⟨⟨_, d, _, hd, hok, hD⟩, _⟩ => ⟨d, hd, (hD.okLeft hok).futex⟩)
    (fun v to h => (toDeadline_spec v to h.1).post fun _ _ hr =>
      let ⟨hd, hr⟩ := sep_lift.1 hr
      sep_lift.2 ⟨⟨hd, h⟩, hr⟩)
    past_spec fun _ _ ⟨⟨t, _, ht, hd, _, hD⟩, _⟩ ⟨t', ht', he⟩ hn => by
      cases ht.symm.trans ht'
      subst hn; cases hd
      exact hD.ne_none he rfl

end IoThreaded.CondTimed
