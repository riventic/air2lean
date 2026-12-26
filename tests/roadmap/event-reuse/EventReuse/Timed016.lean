import EventReuse.Spec016
import ZigLean.Sep.Std.IoEventTimed
import ZigLean.Sep.Std.IoTimeout

/-!
# std's `Io.Event.waitTimeout`, over every `std.Io`: Zig 0.16.0

`Timed.lean` for 0.16.0, with the same names, so `TimedClient.lean` is checked over both. The wait
makes one pass: a futex wait with the timeout, then `error.Timeout` unless the event is set.

`check.sh` checks this file over 0.16.0's translation. There `EventReuse.Spec016` is `Spec.lean` over that
translation, and `EventReuse.Timed` is this file.
-/

namespace EventReuse.Spec

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn

variable [Ext]

/-- The slot `futexWait` (at 96) of the `Io` value `v`, called with any timeout. -/
def tslot (v : EventReuse.Io) : IoTimedSlot Tgt Io_Timeout where
  toIoVtable := ⟨v.userdata, v.vtable⟩
  offWait := 96
  call f a := extCall (Ext.call0 f a.1 a.2.1 a.2.2.1 a.2.2.2)

/-- std's translated `Io.futexWaitTimeout` is the slot's wait with that timeout. -/
theorem twait_eq (v : EventReuse.Io) (p : Ptr) (e : Io_Event) (to : Io_Timeout) :
    Io_futexWaitTimeout__anon_789ef504e0d5 v p e to =
      (tslot v).wait to p (IoFutexImpl.bits32 e) := by
  simp only [Io_futexWaitTimeout__anon_789ef504e0d5, tslot, IoTimedSlot.wait, IoVtable.read,
    StateT.run'_eq, StateT.run_bind, StateT.run_pure, CNorm.run_callMC, CNorm.run_callC,
    CNorm.run_liftM, bind_assoc, pure_bind, map_bind, map_pure, bind_pure, extCall]
  rfl

/-! ## What the wait asks and says

The names of `Timed.lean`. 0.16.0's `waitTimeout` reads no clock and computes no time. -/

/-- The timeout can end the wait. -/
def TEnds (to : Io_Timeout) : Prop := to ≠ .none

/-- What the futex wait behind the vtable asks for: its timeouts, and what it needs of its caller to
read a clock (`IoFutexImpl.TimedWord`). The event's wait adds nothing to it. -/
structure Timing where
  Ok : Io_Timeout → Prop
  clock : EventReuse.Io → FAssn

/-- A futex wait that reads the clocks `V` with the state `R`, at the timeouts whose arithmetic does not
overflow (the name for both versions). -/
abbrev Timing.of (V : IoClocks Io_Clock) (R : FAssn) : Timing := ⟨TOk V, Spec.clock V R⟩

/-- `error.Timeout` says nothing: also a wait without a timeout returns it, after a wake-up that finds
the event not set (`TimedRuns016.lean`, `spurious_run`). -/
def Timing.Expired (_ : Timing) (_to : Io_Timeout) : Prop := True

/-! ## The wait with a timeout -/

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

section Impl

variable (F : IoFutexImpl Tgt) {T : Timing}
  (hFt : ∀ v, F.TimedWord Io_Timeout TEnds T.Ok (T.clock v))

/-- What the vtable of `v` must hold for the wait with a timeout: the three futex slots' functions. -/
def timedEnv (v : EventReuse.Io) : FAssn := F.Env slots v ⋆ IoFutexImpl.TimedEnv (hFt v) tslot v

/-- **std's translated `Io.Event` is an event with a wait that can time out** (`EventTimedImpl`),
over every implementation `F` of the futex contract behind the vtable that has a wait with a timeout
at a word next to a lock. -/
def ioEventTimed : EventTimedImpl Tgt EventReuse.Io T.Ok TEnds T.Expired :=
  ioEventTimedCode.implOf F (ioEvent F) (timedEnv F hFt)
    (fun v => (F.env_persistent slots v).sep (IoFutexImpl.timedEnv_persistent (hFt v) tslot v))
    T.clock <| IoEventTimedCode.once_ok hFt
      (fun _ _ h to p e n => IoFutexImpl.timedEnv_wait h.right to p e n)
      ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩ fun _ => trivial

end Impl

end EventReuse.Spec
