import Proofs.Threadsync.DeadlineInit
import Proofs.Threadsync.Futex
import Proofs.Threadsync.EventCode

/-!
# `Thread.ResetEvent` of `examples/threadsync` as an event (`EventImpl`)

The per-item obligation of `Thread.ResetEvent` (`FutexImpl`) in this program's generated code:
its names and the equations of its functions (`eventCode`, a `ThreadEventCode`,
`ZigLean/Sep/Full/ThreadEvent.lean`) with the program's futex code (`futexCode`), and the target's
wake of the setter. The event contract is proved once over the code (`ThreadEventCode.impl`,
`Proofs/Threadsync/EventCode.lean`): `wait` (`isSet`, then `waitUntilSet` with no timeout, whose
`Deadline` block is on the waiter's stack) and `set`, for every protocol that has the event next to
a lock. `waitUntilSet` reaches the translated `std.time.Timer` (OSK-01), so it takes the OS
environment: the results hold for every `[Zig.Os.HasEnv]`.

The instance's text is the same for 0.14.1 and 0.15.2: 0.14.1's payload unwrap after a successful
`FutexImpl.wait` is in the continuation `wait_eq`'s `kok`, so CI's 0.14.1 check trees build this
module and its client `Proofs/Threadsync/WaitGroup.lean` too. The golden cases' instances are in
`Proofs/Threadsync/EventCases.lean`.
-/

open Zig Zig.Conc Zig.Full Zig.Full.FAssn Zig.Conc.Proto

namespace Threadsync

-- Unification must not unfold `WP` into the generated program.
attribute [local irreducible] Proto.WP

/-- `Thread.ResetEvent`'s code in this program's translation (`ThreadEventCode`,
`ZigLean/Sep/Full/ThreadEvent.lean`): its names and the equations of its functions. -/
def eventCode [Zig.Os.HasEnv] : ThreadEventCode Tgt where
  toThreadFutexCode := futexCode
  σi := Thread_ResetEvent_FutexImpl_isSetLocals
  Ei := Thread_ResetEvent_FutexImpl_isSetExit
  iret := .ret
  isSet := Thread_ResetEvent_FutexImpl_isSet
  isSet_eq := ⟨_, fun _ => by
    simp only [Thread_ResetEvent_FutexImpl_isSet, ThreadEventCode.isSetOf, bind_assoc,
      pure_bind] <;> rfl, fun _ => by rfl⟩
  σs := Thread_ResetEvent_FutexImpl_setLocals
  Es := Thread_ResetEvent_FutexImpl_setExit
  sret := .ret
  fset := Thread_ResetEvent_FutexImpl_set
  fset_eq := ⟨_, fun _ => by
    simp only [Thread_ResetEvent_FutexImpl_set, ThreadEventCode.fsetOf, bind_assoc, pure_bind,
      Norm.ite_bind] <;> rfl, by rfl⟩
  FS := { σ := Thread_ResetEvent_setLocals, E := Thread_ResetEvent_setExit, ret := .ret,
          fin := fun | .ret => pure () }
  set := Thread_ResetEvent_set
  set_eq _ := by
    simp only [Thread_ResetEvent_set, ThreadMutexCode.wrapOf, pure_bind] <;> rfl
  σ := Thread_ResetEvent_FutexImpl_waitUntilSetLocals
  E := Thread_ResetEvent_FutexImpl_waitUntilSetExit
  st := Thread_ResetEvent_FutexImpl_waitUntilSetLocals.state
  fd := Thread_ResetEvent_FutexImpl_waitUntilSetLocals.futex_deadline
  setSt s v := { s with state := v }
  setFd s v := { s with futex_deadline := v }
  ret := .ret
  stop := .br36
  rep := .rep37
  again := Thread_ResetEvent_FutexImpl_waitUntilSet.again37
  body := Thread_ResetEvent_FutexImpl_waitUntilSet.loop37
  body_eq := ⟨_, fun _ _ => by
    simp only [Thread_ResetEvent_FutexImpl_waitUntilSet.loop37, ThreadEventCode.wusBodyOf,
      bind_assoc, pure_bind, Norm.ite_bind] <;> rfl, by rfl⟩
  wus := Thread_ResetEvent_FutexImpl_waitUntilSet
  wus_eq := ⟨_, _, fun _ _ => by
    simp only [Thread_ResetEvent_FutexImpl_waitUntilSet, ThreadEventCode.wusOf,
      ThreadEventCode.wusTailOf, ThreadEventCode.wusFinOf, bind_assoc, pure_bind,
      Norm.ite_bind] <;> rfl, by rfl, fun _ => by rfl⟩
  σf := Thread_ResetEvent_FutexImpl_waitLocals
  Ef := Thread_ResetEvent_FutexImpl_waitExit
  fret := .ret
  fwait := Thread_ResetEvent_FutexImpl_wait
  fwait_eq := ⟨_, fun _ _ => by
    simp only [Thread_ResetEvent_FutexImpl_wait, ThreadEventCode.fwaitOf, bind_assoc,
      pure_bind, Norm.ite_bind] <;> rfl, fun _ => by rfl⟩
  σw := Thread_ResetEvent_waitLocals
  Ew := Thread_ResetEvent_waitExit
  wret := .ret
  wait := Thread_ResetEvent_wait
  wait_eq := ⟨_, _, _, fun _ => by
    simp only [Thread_ResetEvent_wait, ThreadEventCode.waitOf, bind_assoc, pure_bind,
      Norm.ite_bind] <;> rfl, by rfl, by rfl⟩

when_defined Thread_Futex_LinuxImpl_wake

/-- **`Thread.ResetEvent` is an event** (`EventImpl`) in this program; Linux: the setter's wake
is the library's (`LinuxWakeCode.swWake_wp` at the program's `Futex.linuxWake`). -/
def resetEvent [Zig.Os.HasEnv] : EventImpl Tgt :=
  eventCode.impl fun hE hcost => Futex.linuxWake.swWake_wp hE hcost

end_when

when_defined Thread_Futex_DarwinImpl_wake

/-- **`Thread.ResetEvent` is an event** (`EventImpl`) in this program; macOS: the setter's wake
is the library's (`DarwinWakeCode.swWake_wp` at the program's `Futex.darwinWake`). -/
def resetEvent [Zig.Os.HasEnv] : EventImpl Tgt :=
  eventCode.impl fun hE hcost => Futex.darwinWake.swWake_wp hE hcost

end_when

end Threadsync
