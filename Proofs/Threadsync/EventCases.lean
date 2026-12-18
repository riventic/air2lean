import Proofs.Threadsync.CondCases
import Proofs.Threadsync.EventCode

/-!
# `Thread.ResetEvent`'s code in the Zig 0.14.1 threadsync golden cases

Each instance supplies only its generated names and code equations to `ThreadEventCode`
(`ZigLean/Sep/Full/ThreadEvent.lean`), with its profile's futex code (`futexCode`,
`Proofs/Threadsync/CondCases.lean`). 0.14.1 differs from 0.15.2 (the public instance
`Threadsync.eventCode`, `Proofs/Threadsync/Event.lean`) only in `ResetEvent.wait`'s payload unwrap
after a successful `FutexImpl.wait`, which the continuation `wait_eq`'s `kok` holds, so the text is
the public one's. Each case's `event` is the contract (`EventImpl`) from the generic proof
(`ThreadEventCode.impl`, `Proofs/Threadsync/EventCode.lean`) with Linux's wake of the setter.
-/

open Zig Zig.Conc Zig.Full

namespace Threadsync.CaseContracts.V0_14_1.H_6c696e7578

open Threadsync.Gen.V0_14_1.H_6c696e7578

-- BEGIN case instances source event
/-- `Thread.ResetEvent`'s code in this profile. -/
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

/-- **`Thread.ResetEvent` is an event** (`EventImpl`) in this profile: the generic proof
(`ThreadEventCode.impl`) with Linux's wake of the setter (`LinuxWakeCode.swWake_wp` at this
profile's `linuxWake`). -/
def event [Zig.Os.HasEnv] : EventImpl Tgt :=
  eventCode.impl fun hE hcost => linuxWake.swWake_wp hE hcost
-- END case instances

end Threadsync.CaseContracts.V0_14_1.H_6c696e7578

namespace Threadsync.CaseContracts.V0_14_1.H_6c696e75782d61617263683634

open Threadsync.Gen.V0_14_1.H_6c696e75782d61617263683634

-- BEGIN case instances from event
/-- `Thread.ResetEvent`'s code in this profile. -/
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

/-- **`Thread.ResetEvent` is an event** (`EventImpl`) in this profile: the generic proof
(`ThreadEventCode.impl`) with Linux's wake of the setter (`LinuxWakeCode.swWake_wp` at this
profile's `linuxWake`). -/
def event [Zig.Os.HasEnv] : EventImpl Tgt :=
  eventCode.impl fun hE hcost => linuxWake.swWake_wp hE hcost
-- END case instances

end Threadsync.CaseContracts.V0_14_1.H_6c696e75782d61617263683634
