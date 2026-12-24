import Proofs.Threadsync.FutexCases
import Proofs.Threadsync.DeadlineInitCases
import Proofs.Threadsync.EventCode

/-! Every enrolled `Thread.ResetEvent` implements `EventImpl`. Each instance is
derived from `Event.lean` and uses its own translated deadline and OS wake. -/

open Zig Zig.Conc Zig.FAssn Zig.Conc.Proto

namespace Threadsync.CaseContracts.V0_14_1.H_6c696e7578

open Threadsync.Gen.V0_14_1.H_6c696e7578

-- BEGIN case instances
/-- `Thread.ResetEvent`'s code in this program's translation (`ThreadEventCode`,
`ZigLean/Sep/Std/ThreadEvent.lean`): its names and the equations of its functions. -/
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
      bind_assoc, pure_bind, Norm.ite_bind] <;> rfl, by rfl, fun _ => by rfl⟩
  wus := Thread_ResetEvent_FutexImpl_waitUntilSet
  wus_eq := ⟨_, _, fun _ _ => by
    simp only [Thread_ResetEvent_FutexImpl_waitUntilSet, ThreadEventCode.wusOf,
      ThreadEventCode.wusTailOf, ThreadEventCode.wusFinOf, bind_assoc, pure_bind,
      Norm.ite_bind] <;> rfl, by rfl, fun _ => by rfl, fun _ => by rfl⟩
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

/-- The setter uses the OS-specific wake proof of the translated futex code. -/
def event [Zig.Os.HasEnv] : EventImpl Tgt :=
  eventCode.impl fun hE hcost => Futex.wakeCode.swWake_wp hE hcost

-- END case instances

end Threadsync.CaseContracts.V0_14_1.H_6c696e7578

namespace Threadsync.CaseContracts.V0_14_1.H_6c696e75782d61617263683634

open Threadsync.Gen.V0_14_1.H_6c696e75782d61617263683634

-- BEGIN case instances
/-- `Thread.ResetEvent`'s code in this program's translation (`ThreadEventCode`,
`ZigLean/Sep/Std/ThreadEvent.lean`): its names and the equations of its functions. -/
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
      bind_assoc, pure_bind, Norm.ite_bind] <;> rfl, by rfl, fun _ => by rfl⟩
  wus := Thread_ResetEvent_FutexImpl_waitUntilSet
  wus_eq := ⟨_, _, fun _ _ => by
    simp only [Thread_ResetEvent_FutexImpl_waitUntilSet, ThreadEventCode.wusOf,
      ThreadEventCode.wusTailOf, ThreadEventCode.wusFinOf, bind_assoc, pure_bind,
      Norm.ite_bind] <;> rfl, by rfl, fun _ => by rfl, fun _ => by rfl⟩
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

/-- The setter uses the OS-specific wake proof of the translated futex code. -/
def event [Zig.Os.HasEnv] : EventImpl Tgt :=
  eventCode.impl fun hE hcost => Futex.wakeCode.swWake_wp hE hcost

-- END case instances

end Threadsync.CaseContracts.V0_14_1.H_6c696e75782d61617263683634

namespace Threadsync.CaseContracts.V0_15_2.H_64617277696e

open Threadsync.Gen.V0_15_2.H_64617277696e

-- BEGIN case instances
/-- `Thread.ResetEvent`'s code in this program's translation (`ThreadEventCode`,
`ZigLean/Sep/Std/ThreadEvent.lean`): its names and the equations of its functions. -/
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
      bind_assoc, pure_bind, Norm.ite_bind] <;> rfl, by rfl, fun _ => by rfl⟩
  wus := Thread_ResetEvent_FutexImpl_waitUntilSet
  wus_eq := ⟨_, _, fun _ _ => by
    simp only [Thread_ResetEvent_FutexImpl_waitUntilSet, ThreadEventCode.wusOf,
      ThreadEventCode.wusTailOf, ThreadEventCode.wusFinOf, bind_assoc, pure_bind,
      Norm.ite_bind] <;> rfl, by rfl, fun _ => by rfl, fun _ => by rfl⟩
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

/-- The setter uses the OS-specific wake proof of the translated futex code. -/
def event [Zig.Os.HasEnv] : EventImpl Tgt :=
  eventCode.impl fun hE hcost => Futex.wakeCode.swWake_wp hE hcost

-- END case instances

end Threadsync.CaseContracts.V0_15_2.H_64617277696e

namespace Threadsync.CaseContracts.V0_15_2.H_6c696e7578

open Threadsync.Gen.V0_15_2.H_6c696e7578

-- BEGIN case instances
/-- `Thread.ResetEvent`'s code in this program's translation (`ThreadEventCode`,
`ZigLean/Sep/Std/ThreadEvent.lean`): its names and the equations of its functions. -/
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
      bind_assoc, pure_bind, Norm.ite_bind] <;> rfl, by rfl, fun _ => by rfl⟩
  wus := Thread_ResetEvent_FutexImpl_waitUntilSet
  wus_eq := ⟨_, _, fun _ _ => by
    simp only [Thread_ResetEvent_FutexImpl_waitUntilSet, ThreadEventCode.wusOf,
      ThreadEventCode.wusTailOf, ThreadEventCode.wusFinOf, bind_assoc, pure_bind,
      Norm.ite_bind] <;> rfl, by rfl, fun _ => by rfl, fun _ => by rfl⟩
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

/-- The setter uses the OS-specific wake proof of the translated futex code. -/
def event [Zig.Os.HasEnv] : EventImpl Tgt :=
  eventCode.impl fun hE hcost => Futex.wakeCode.swWake_wp hE hcost

-- END case instances

end Threadsync.CaseContracts.V0_15_2.H_6c696e7578

namespace Threadsync.CaseContracts.V0_15_2.H_6c696e75782d61617263683634

open Threadsync.Gen.V0_15_2.H_6c696e75782d61617263683634

-- BEGIN case instances
/-- `Thread.ResetEvent`'s code in this program's translation (`ThreadEventCode`,
`ZigLean/Sep/Std/ThreadEvent.lean`): its names and the equations of its functions. -/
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
      bind_assoc, pure_bind, Norm.ite_bind] <;> rfl, by rfl, fun _ => by rfl⟩
  wus := Thread_ResetEvent_FutexImpl_waitUntilSet
  wus_eq := ⟨_, _, fun _ _ => by
    simp only [Thread_ResetEvent_FutexImpl_waitUntilSet, ThreadEventCode.wusOf,
      ThreadEventCode.wusTailOf, ThreadEventCode.wusFinOf, bind_assoc, pure_bind,
      Norm.ite_bind] <;> rfl, by rfl, fun _ => by rfl, fun _ => by rfl⟩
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

/-- The setter uses the OS-specific wake proof of the translated futex code. -/
def event [Zig.Os.HasEnv] : EventImpl Tgt :=
  eventCode.impl fun hE hcost => Futex.wakeCode.swWake_wp hE hcost

-- END case instances

end Threadsync.CaseContracts.V0_15_2.H_6c696e75782d61617263683634
