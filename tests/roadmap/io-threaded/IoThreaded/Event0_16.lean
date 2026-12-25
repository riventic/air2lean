import IoThreaded.Clock
import ZigLean.Sep.Std.IoEventTimed

/-!
# std's `Io.Event.waitTimeout` over `Io.Threaded`: Zig 0.16.0

`Event0_17.lean` for 0.16.0, with the same names. The wait makes one pass: a futex wait with the timeout,
then `error.Timeout` unless the event is set. It reads no clock and computes no time of its own, so `Ok` is
what the slot asks for (`FutOk`), and `error.Timeout` says nothing (`Expired`; `tests/roadmap/event-reuse`,
`TimedRuns016.lean`, `spurious_run`).
-/

namespace IoThreaded.TimedEvent

open Zig Zig.Conc Zig.FAssn IoThreaded.Slots IoThreaded.Futex IoThreaded.Client IoThreaded.Twice
open IoThreaded.Clock

variable [Os.HasEnv]

/-- The timeouts of the wait. -/
abbrev Ok (to : Io_Timeout) : Prop := FutOk to

/-- What `error.Timeout` says (module doc). -/
def Expired (_ : Io_Timeout) : Prop := True

/-- Every duration is one of the timeouts: the clock is not read for it. The hypotheses are 0.17.1's. -/
theorem duration_ok {d : Io_Clock_Duration} (_ : (osClock d.clock).isSome)
    (_ : 0 ≤ d.raw.nanoseconds.toInt) (_ : d.raw.nanoseconds.toInt ≤ 2 ^ 94) : Ok (.duration d) :=
  ⟨_, rfl, trivial⟩

/-- The generated match on the value that the wait loads after its futex wait. -/
def look : Io_Event → CM Tgt Io_Event_waitTimeoutLocals Io_Event_waitTimeoutExit
  | .unset => throw (.site Io_Event_waitTimeoutLocals 30 .unreachable)
  | .waiting => pure (.ret (.error "Timeout"))
  | .is_set => pure (.ret (.ok ()))

/-- `Io.Event.waitTimeout`'s code in this program, over the futex slots of its `Io` values. -/
def ioEventTimedCode : IoEventTimedCode Tgt (IoFutexSlots.ops slots) fun to v => (tslot v).wait to
    where
  toIoEventCode := ioEventCode
  τ := Io_Event_waitTimeoutLocals
  X := Io_Event_waitTimeoutExit
  xret := .ret
  xmid := .br3
  xrep := .br3
  past := fun _ _ => pure true
  kT _ _ := look
  rest to p v := do
    let r ← callC ((tslot v).wait to p (IoFutexImpl.bits32 Io_Event.waiting))
    match r with
    | .error e => pure (.ret (.error e))
    | .ok () => do
      let x ← atomicLoadAsC Io_Event .acquire 4 p
      look x
  waitTimeout := Io_Event_waitTimeout
  timed_eq := ⟨_, _, _, fun _ _ _ => by
    simp only [Io_Event_waitTimeout, twait_eq, IoEventCode.waitOf, bind_assoc, pure_bind]
    rfl, by rfl, by rfl, fun to p v => by
      refine congrArg (callC ((tslot v).wait to p (IoFutexImpl.bits32 Io_Event.waiting)) >>= ·)
        (funext fun r => ?_)
      rcases r with e | _
      · rfl
      · exact congrArg (atomicLoadAsC Io_Event .acquire 4 p >>= ·) (funext fun x => by cases x <;> rfl),
    by intros; rfl, by intros; rfl⟩

/-- What the vtable of `v` holds: the three futex slots' functions. -/
def timedEnv (v : Slots.Io) : FAssn := futex.Env slots v ⋆ IoFutexImpl.TimedEnv (timedWord v) tslot v

/-- **std's translated `Io.Event` over `Io.Threaded`'s futex and clock** is an event with a wait that
can time out (`EventTimedImpl`). -/
noncomputable def ioEventTimed : EventTimedImpl Tgt Slots.Io Ok TEnds Expired :=
  ioEventTimedCode.implOf futex ioEvent timedEnv
    (fun v => (futex.env_persistent slots v).sep (IoFutexImpl.timedEnv_persistent (timedWord v) tslot v))
    clock <| IoEventTimedCode.once_ok timedWord
      (fun v _ h to p e n => IoFutexImpl.timedEnv_wait (W := timedWord v) h.right to p e n)
      ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩ fun _ => trivial

/-- `Io.Threaded`'s own `Io` value in this version's programs, which every closed one makes: its userdata
is the global `threaded`, and its vtable a `const` global. -/
def threadedIo : Slots.Io := ⟨some ⟨some 110, 0⟩, ⟨some 111, 0⟩⟩

/-! ## Two schedules

The first choices of the scheduler in this version, for `TimedRuns.lean`. -/

/-- The task sets the event after the waiter timed out, before the wait returns. -/
def late : List Nat := [0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1]

/-- The task sets the event while the waiter waits. -/
def woken : List Nat := [0, 1, 1, 0, 0, 0, 1, 0, 1]

end IoThreaded.TimedEvent
