import IoThreaded.Clock
import ZigLean.Sep.Std.IoCondTimed
import ZigLean.Sep.Std.IoEventTimed

/-!
# std's `Io.Event.waitTimeout` over `Io.Threaded`: Zig 0.17.1

`Event0_16.lean` has the same names for 0.16.0, and `check-timed.sh` compiles the version's file as
`IoThreaded.TimedEvent`, so `TwiceTimed.lean` is one text. 0.17.1's wait makes the timeout a deadline first,
and after a wake-up that finds the event not set it reads the clock again to decide whether to wait on.
So it does arithmetic of its own next to the slot's, and `Ok` asks for both (`IoTimeout.OkLeft`).

The proofs are `tests/roadmap/event-reuse`'s `Timed.lean` with this program's clock slot, and the wait is
the library's code structure `IoEventTimedCode`.
-/

namespace IoThreaded.TimedEvent

open Zig Zig.Conc Zig.FAssn IoThreaded.Slots IoThreaded.Futex IoThreaded.Client IoThreaded.Twice
open IoThreaded.Clock

variable [Os.HasEnv]

/-! ## The clock -/

/-- The timeouts of the wait: the clock is one of OSK-01, and std's arithmetic does not overflow
whatever the clock reads. -/
def Ok (to : Io_Timeout) : Prop := ∃ t, dec to = some t ∧ t.OkLeft threadedClocks

theorem Ok.futex {to : Io_Timeout} : Ok to → FutOk to := fun ⟨t, ht, h⟩ => ⟨t, ht, h.futex⟩

/-- `error.Timeout`: the clock returned values at or past the timeout's deadline. -/
def Expired (to : Io_Timeout) : Prop := ∃ t, dec to = some t ∧ t.Expired threadedClocks

/-- Every duration up to `2^94` ns (6 * 10^11 years) on a clock of OSK-01 is one of the timeouts. -/
theorem duration_ok {d : Io_Clock_Duration} (hc : (osClock d.clock).isSome)
    (h₀ : 0 ≤ d.raw.nanoseconds.toInt) (hd : d.raw.nanoseconds.toInt ≤ 2 ^ 94) : Ok (.duration d) := by
  refine ⟨_, rfl, hc, fun s ⟨_, _⟩ => ⟨?_, fun v ⟨_, _⟩ => ?_⟩⟩ <;>
    simp only [Os.timespecLimit, IoTimeout.Fits] at * <;> omega

/-- `dl` is what `Io.Timeout.toDeadline` returns for `to`. -/
def Deadline (to dl : Io_Timeout) : Prop :=
  ∃ t d, dec to = some t ∧ dec dl = some d ∧ t.OkLeft threadedClocks ∧
    IoTimeout.Deadline threadedClocks t d

/-- The decision of `waitTimeout` after a wake-up that found the event not set: is no time left until
the deadline? -/
def past (dl : Io_Timeout) (v : Slots.Io) : ConcM Tgt Bool := do
  let r ← Io_Timeout_toDurationFromNow dl v
  pure (r.elim false fun d => Zig.le true d.raw.nanoseconds (0 : BitVec 96))

/-- **`Io.Timeout.toDeadline`** returns the timeout, or for a duration the clock's time plus it. -/
theorem toDeadline_spec (v : Slots.Io) (to : Io_Timeout) (h : Ok to) :
    CTriple (clock v) (Io_Timeout_toDeadline to v) (fun dl => ⟪Deadline to dl⟫ ⋆ clock v) := by
  obtain ⟨t, ht, hok⟩ := h
  cases to <;> cases ht <;>
    simp only [Io_Timeout_toDeadline, Io_Timeout.tag, Io_Clock_Timestamp_fromNow, now_eq]
  · fsym
    exact ⟨_, _, rfl, rfl, hok, rfl⟩
  · obtain ⟨hon, hr⟩ := id hok
    fsym [now_spec v _ hon]
    · obtain ⟨-, e⟩ := (hr _ ‹_›).1.add
      exact ⟨_, _, rfl, rfl, hok, _, ‹_›, by rw [← e]⟩
    all_goals exact absurd (hr _ ‹_›).1.add.1 ‹_›
  · fsym
    exact ⟨_, _, rfl, rfl, hok, rfl⟩

/-- **The decision** says `true` only when the clock is at or past the deadline. -/
theorem past_spec (v : Slots.Io) (to dl : Io_Timeout) (h : Deadline to dl) :
    CTriple (clock v) (past dl v) (fun b => ⟪b = true → Expired to⟫ ⋆ clock v) := by
  obtain ⟨t, d, ht, hd, hok, hD⟩ := h
  cases dl <;> cases hd <;>
    simp only [past, Io_Timeout_toDurationFromNow, Io_Timeout.tag, Io_Timeout.get_deadline,
      Io_Clock_Timestamp_durationFromNow, now_eq, Io_Timestamp_durationTo]
  · fsym
  · cases t <;> simp [IoTimeout.Deadline] at hD
  · obtain ⟨hon, hf⟩ := hD.okLeft hok
    fsym [now_spec v _ hon]
    · exact fun h => ⟨t, ht, hD.expired ⟨_, ‹_›, (hf _ ‹_›).due h⟩⟩
    all_goals exact absurd (hf _ ‹_›).sub.1 ‹_›

/-! ## The wait -/

/-- `Io.Event.waitTimeout`'s code in this program, over the futex slots of its `Io` values. -/
def ioEventTimedCode : IoEventTimedCode Tgt (IoFutexSlots.ops slots) fun to v => (tslot v).wait to
    where
  toIoEventCode := ioEventCode
  τ := Io_Event_waitTimeoutLocals
  X := Io_Event_waitTimeoutExit
  xret := .ret
  xmid := .br3
  xrep := .rep19
  past := past
  kT dl v
    | .unset => throw (.site Io_Event_waitTimeoutLocals 34 .unreachable)
    | .waiting => do
      let b ← callC (past dl v)
      pure (if b = true then .ret (.error "Timeout") else .rep19)
    | .is_set => pure (.ret (.ok ()))
  rest to p v := do
    let dl ← callC (Io_Timeout_toDeadline to v)
    Zig.loop (Io_Event_waitTimeout.loop19 p v to dl) Io_Event_waitTimeout.again19
  waitTimeout := Io_Event_waitTimeout
  timed_eq := ⟨_, _, _, fun _ _ _ => by
    simp only [Io_Event_waitTimeout, IoEventCode.waitOf, bind_assoc, pure_bind]
    rfl, by rfl, by rfl, by intros; rfl, by intros; rfl, by intros; rfl⟩

/-- The generated loop's body is a tick and a pass. -/
theorem loop_eq (p : Ptr) (v : Slots.Io) (to dl : Io_Timeout) :
    Io_Event_waitTimeout.loop19 p v to dl = (do
      callMC tick
      ioEventTimedCode.pass to dl p v) := by
  simp only [Io_Event_waitTimeout.loop19, twait_eq, IoEventTimedCode.pass, bind_assoc, pure_bind]
  refine congrArg (callMC tick >>= ·) (funext fun _ => ?_)
  refine congrArg (callC ((tslot v).wait to p (IoFutexImpl.bits32 Io_Event.waiting)) >>= ·)
    (funext fun r => ?_)
  rcases r with e | _
  · rfl
  simp only [bind_assoc]
  refine congrArg (atomicLoadAsC Io_Event .acquire 4 p >>= ·) (funext fun x => ?_)
  cases x
  · rfl
  · simp only [ioEventTimedCode, past, callC_bind, callC_pure, bind_assoc, pure_bind]
    refine congrArg (callC (Io_Timeout_toDurationFromNow dl v) >>= ·) (funext fun r => ?_)
    cases r with
    | none => rfl
    | some d =>
      have hd : (liftM (optPayload (some d)) :
        CM Tgt Io_Event_waitTimeoutLocals Io_Clock_Duration) = pure d := rfl
      simp only [Option.isSome_some, ↓reduceIte, hd, Option.elim_some, pure_bind]
      by_cases h : Zig.le true d.raw.nanoseconds (0 : BitVec 96) = true <;>
        simp only [h, ↓reduceIte] <;> rfl
  · rfl

/-- What the vtable of `v` holds: the three futex slots' functions. -/
def timedEnv (v : Slots.Io) : FAssn := futex.Env slots v ⋆ IoFutexImpl.TimedEnv (timedWord v) tslot v

/-- **std's translated `Io.Event` over `Io.Threaded`'s futex and clock** is an event with a wait that
can time out (`EventTimedImpl`). -/
noncomputable def ioEventTimed : EventTimedImpl Tgt Slots.Io Ok TEnds Expired :=
  ioEventTimedCode.implOf futex ioEvent timedEnv
    (fun v => (futex.env_persistent slots v).sep (IoFutexImpl.timedEnv_persistent (timedWord v) tslot v))
    clock <| IoEventTimedCode.loops_ok (K := ioEventTimedCode) (fun v => (timedWord v).imp fun _ => Ok.futex)
      (fun v _ h to p e n => IoFutexImpl.timedEnv_wait (W := timedWord v) h.right to p e n)
      (toDl := Io_Timeout_toDeadline) (again := Io_Event_waitTimeout.again19)
      ⟨fun to p v => by
        show (do
          let dl ← callC (Io_Timeout_toDeadline to v)
          Zig.loop (Io_Event_waitTimeout.loop19 p v to dl) Io_Event_waitTimeout.again19) = _
        simp only [loop_eq]
        rfl, rfl, fun _ => rfl⟩
      Deadline (fun v to h => toDeadline_spec v to h) fun v to dl h => past_spec v to dl h

/-- `Io.Threaded`'s own `Io` value in this version's programs, which every closed one makes: its userdata
is the global `threaded`, and its vtable a `const` global. -/
def threadedIo : Slots.Io := ⟨some ⟨some 107, 0⟩, ⟨some 108, 0⟩⟩

/-! ## Two schedules

The first choices of the scheduler in this version, for `TimedRuns.lean`. -/

/-- The task sets the event after the waiter timed out, before the wait returns. -/
def late : List Nat := [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1]

/-- The task sets the event while the waiter waits. -/
def woken : List Nat := [0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1]

end IoThreaded.TimedEvent
