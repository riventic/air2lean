import Proofs.Threadsync.Cases
import Proofs.Threadsync.Deadline
import Proofs.Threadsync.FutexCases

/-! Deadline initialization and the shared futex code of every translated profile,
from the checked block of `DeadlineInit.lean`. -/

open Zig Zig.Conc

namespace Threadsync.CaseContracts.V0_14_1.H_6c696e7578

open Threadsync.Gen.V0_14_1.H_6c696e7578

-- BEGIN case instances
/-- `Deadline.init(null)`'s bytes after its store of `timeout`. -/
theorem dinit_bytes : Bytes.set (Bytes.setUndef Thread_Futex_Deadline (Bytes.undef Thread_Futex_Deadline) 0) 0
    (none : Option (BitVec 64)) = Threadsync.dl0 := by
  decide +kernel

/-- `started` stays undefined: a read of it throws `.unspecified`. -/
theorem dinit_started : (Bytes.get time_Timer (α := Thread_Futex_Deadline) Threadsync.dl0 16 : Result time_Timer).run = some (.error .unspecified) := by
  have h : (match (Bytes.get time_Timer (α := Thread_Futex_Deadline) Threadsync.dl0 16 : Result time_Timer).run with
    | some (.error .unspecified) => true
    | _ => false) = true := by decide +kernel
  revert h
  generalize (Bytes.get time_Timer (α := Thread_Futex_Deadline) Threadsync.dl0 16 : Result time_Timer).run = r
  intro h
  split at h
  · rfl
  · cases h

theorem dinit_eq [Zig.Os.HasEnv] : Thread_Futex_Deadline_init none = (pure Threadsync.dl0 : ConcM Tgt _) := by
  unfold Thread_Futex_Deadline_init
  simp only [StateT.run'_eq, StateT.run_bind, pure_bind, StateT.run_modify, StateT.run_get,
    map_pure, bind_pure_comp, dinit_bytes, Threadsync.dinit_timeout, liftM, monadLift, MonadLift.monadLift]
  rfl

/-- The futex code of this program's translation (`ThreadFutexCode`,
`ZigLean/Sep/Full/ThreadFutex.lean`): `Thread.Futex.wake` and `wait`, `debug.assert`, and
`Thread.Futex.Deadline`'s `init` and `wait`, which `Thread.Condition` and `Thread.ResetEvent` call
(`condCode`, `eventCode`). -/
def futexCode [Zig.Os.HasEnv] : Zig.Full.ThreadFutexCode Tgt where
  wake := Thread_Futex_wake
  FW := Futex.futexWait
  dassert := debug_assert
  dinit := Thread_Futex_Deadline_init
  dinit_eq := dinit_eq
  σd := Thread_Futex_Deadline_waitLocals
  Ed := Thread_Futex_Deadline_waitExit
  dret := .ret
  dwait := Thread_Futex_Deadline_wait
  dwait_eq := ⟨_, _, fun _ _ _ => by
    simp only [Thread_Futex_Deadline_wait, Zig.Full.ThreadFutexCode.dwaitOf, bind_assoc,
      pure_bind, Norm.ite_bind] <;> rfl, fun _ => by rfl⟩

-- END case instances

end Threadsync.CaseContracts.V0_14_1.H_6c696e7578

namespace Threadsync.CaseContracts.V0_14_1.H_6c696e75782d61617263683634

open Threadsync.Gen.V0_14_1.H_6c696e75782d61617263683634

-- BEGIN case instances
/-- `Deadline.init(null)`'s bytes after its store of `timeout`. -/
theorem dinit_bytes : Bytes.set (Bytes.setUndef Thread_Futex_Deadline (Bytes.undef Thread_Futex_Deadline) 0) 0
    (none : Option (BitVec 64)) = Threadsync.dl0 := by
  decide +kernel

/-- `started` stays undefined: a read of it throws `.unspecified`. -/
theorem dinit_started : (Bytes.get time_Timer (α := Thread_Futex_Deadline) Threadsync.dl0 16 : Result time_Timer).run = some (.error .unspecified) := by
  have h : (match (Bytes.get time_Timer (α := Thread_Futex_Deadline) Threadsync.dl0 16 : Result time_Timer).run with
    | some (.error .unspecified) => true
    | _ => false) = true := by decide +kernel
  revert h
  generalize (Bytes.get time_Timer (α := Thread_Futex_Deadline) Threadsync.dl0 16 : Result time_Timer).run = r
  intro h
  split at h
  · rfl
  · cases h

theorem dinit_eq [Zig.Os.HasEnv] : Thread_Futex_Deadline_init none = (pure Threadsync.dl0 : ConcM Tgt _) := by
  unfold Thread_Futex_Deadline_init
  simp only [StateT.run'_eq, StateT.run_bind, pure_bind, StateT.run_modify, StateT.run_get,
    map_pure, bind_pure_comp, dinit_bytes, Threadsync.dinit_timeout, liftM, monadLift, MonadLift.monadLift]
  rfl

/-- The futex code of this program's translation (`ThreadFutexCode`,
`ZigLean/Sep/Full/ThreadFutex.lean`): `Thread.Futex.wake` and `wait`, `debug.assert`, and
`Thread.Futex.Deadline`'s `init` and `wait`, which `Thread.Condition` and `Thread.ResetEvent` call
(`condCode`, `eventCode`). -/
def futexCode [Zig.Os.HasEnv] : Zig.Full.ThreadFutexCode Tgt where
  wake := Thread_Futex_wake
  FW := Futex.futexWait
  dassert := debug_assert
  dinit := Thread_Futex_Deadline_init
  dinit_eq := dinit_eq
  σd := Thread_Futex_Deadline_waitLocals
  Ed := Thread_Futex_Deadline_waitExit
  dret := .ret
  dwait := Thread_Futex_Deadline_wait
  dwait_eq := ⟨_, _, fun _ _ _ => by
    simp only [Thread_Futex_Deadline_wait, Zig.Full.ThreadFutexCode.dwaitOf, bind_assoc,
      pure_bind, Norm.ite_bind] <;> rfl, fun _ => by rfl⟩

-- END case instances

end Threadsync.CaseContracts.V0_14_1.H_6c696e75782d61617263683634

namespace Threadsync.CaseContracts.V0_15_2.H_64617277696e

open Threadsync.Gen.V0_15_2.H_64617277696e

-- BEGIN case instances
/-- `Deadline.init(null)`'s bytes after its store of `timeout`. -/
theorem dinit_bytes : Bytes.set (Bytes.setUndef Thread_Futex_Deadline (Bytes.undef Thread_Futex_Deadline) 0) 0
    (none : Option (BitVec 64)) = Threadsync.dl0 := by
  decide +kernel

/-- `started` stays undefined: a read of it throws `.unspecified`. -/
theorem dinit_started : (Bytes.get time_Timer (α := Thread_Futex_Deadline) Threadsync.dl0 16 : Result time_Timer).run = some (.error .unspecified) := by
  have h : (match (Bytes.get time_Timer (α := Thread_Futex_Deadline) Threadsync.dl0 16 : Result time_Timer).run with
    | some (.error .unspecified) => true
    | _ => false) = true := by decide +kernel
  revert h
  generalize (Bytes.get time_Timer (α := Thread_Futex_Deadline) Threadsync.dl0 16 : Result time_Timer).run = r
  intro h
  split at h
  · rfl
  · cases h

theorem dinit_eq [Zig.Os.HasEnv] : Thread_Futex_Deadline_init none = (pure Threadsync.dl0 : ConcM Tgt _) := by
  unfold Thread_Futex_Deadline_init
  simp only [StateT.run'_eq, StateT.run_bind, pure_bind, StateT.run_modify, StateT.run_get,
    map_pure, bind_pure_comp, dinit_bytes, Threadsync.dinit_timeout, liftM, monadLift, MonadLift.monadLift]
  rfl

/-- The futex code of this program's translation (`ThreadFutexCode`,
`ZigLean/Sep/Full/ThreadFutex.lean`): `Thread.Futex.wake` and `wait`, `debug.assert`, and
`Thread.Futex.Deadline`'s `init` and `wait`, which `Thread.Condition` and `Thread.ResetEvent` call
(`condCode`, `eventCode`). -/
def futexCode [Zig.Os.HasEnv] : Zig.Full.ThreadFutexCode Tgt where
  wake := Thread_Futex_wake
  FW := Futex.futexWait
  dassert := debug_assert
  dinit := Thread_Futex_Deadline_init
  dinit_eq := dinit_eq
  σd := Thread_Futex_Deadline_waitLocals
  Ed := Thread_Futex_Deadline_waitExit
  dret := .ret
  dwait := Thread_Futex_Deadline_wait
  dwait_eq := ⟨_, _, fun _ _ _ => by
    simp only [Thread_Futex_Deadline_wait, Zig.Full.ThreadFutexCode.dwaitOf, bind_assoc,
      pure_bind, Norm.ite_bind] <;> rfl, fun _ => by rfl⟩

-- END case instances

end Threadsync.CaseContracts.V0_15_2.H_64617277696e

namespace Threadsync.CaseContracts.V0_15_2.H_6c696e7578

open Threadsync.Gen.V0_15_2.H_6c696e7578

-- BEGIN case instances
/-- `Deadline.init(null)`'s bytes after its store of `timeout`. -/
theorem dinit_bytes : Bytes.set (Bytes.setUndef Thread_Futex_Deadline (Bytes.undef Thread_Futex_Deadline) 0) 0
    (none : Option (BitVec 64)) = Threadsync.dl0 := by
  decide +kernel

/-- `started` stays undefined: a read of it throws `.unspecified`. -/
theorem dinit_started : (Bytes.get time_Timer (α := Thread_Futex_Deadline) Threadsync.dl0 16 : Result time_Timer).run = some (.error .unspecified) := by
  have h : (match (Bytes.get time_Timer (α := Thread_Futex_Deadline) Threadsync.dl0 16 : Result time_Timer).run with
    | some (.error .unspecified) => true
    | _ => false) = true := by decide +kernel
  revert h
  generalize (Bytes.get time_Timer (α := Thread_Futex_Deadline) Threadsync.dl0 16 : Result time_Timer).run = r
  intro h
  split at h
  · rfl
  · cases h

theorem dinit_eq [Zig.Os.HasEnv] : Thread_Futex_Deadline_init none = (pure Threadsync.dl0 : ConcM Tgt _) := by
  unfold Thread_Futex_Deadline_init
  simp only [StateT.run'_eq, StateT.run_bind, pure_bind, StateT.run_modify, StateT.run_get,
    map_pure, bind_pure_comp, dinit_bytes, Threadsync.dinit_timeout, liftM, monadLift, MonadLift.monadLift]
  rfl

/-- The futex code of this program's translation (`ThreadFutexCode`,
`ZigLean/Sep/Full/ThreadFutex.lean`): `Thread.Futex.wake` and `wait`, `debug.assert`, and
`Thread.Futex.Deadline`'s `init` and `wait`, which `Thread.Condition` and `Thread.ResetEvent` call
(`condCode`, `eventCode`). -/
def futexCode [Zig.Os.HasEnv] : Zig.Full.ThreadFutexCode Tgt where
  wake := Thread_Futex_wake
  FW := Futex.futexWait
  dassert := debug_assert
  dinit := Thread_Futex_Deadline_init
  dinit_eq := dinit_eq
  σd := Thread_Futex_Deadline_waitLocals
  Ed := Thread_Futex_Deadline_waitExit
  dret := .ret
  dwait := Thread_Futex_Deadline_wait
  dwait_eq := ⟨_, _, fun _ _ _ => by
    simp only [Thread_Futex_Deadline_wait, Zig.Full.ThreadFutexCode.dwaitOf, bind_assoc,
      pure_bind, Norm.ite_bind] <;> rfl, fun _ => by rfl⟩

-- END case instances

end Threadsync.CaseContracts.V0_15_2.H_6c696e7578

namespace Threadsync.CaseContracts.V0_15_2.H_6c696e75782d61617263683634

open Threadsync.Gen.V0_15_2.H_6c696e75782d61617263683634

-- BEGIN case instances
/-- `Deadline.init(null)`'s bytes after its store of `timeout`. -/
theorem dinit_bytes : Bytes.set (Bytes.setUndef Thread_Futex_Deadline (Bytes.undef Thread_Futex_Deadline) 0) 0
    (none : Option (BitVec 64)) = Threadsync.dl0 := by
  decide +kernel

/-- `started` stays undefined: a read of it throws `.unspecified`. -/
theorem dinit_started : (Bytes.get time_Timer (α := Thread_Futex_Deadline) Threadsync.dl0 16 : Result time_Timer).run = some (.error .unspecified) := by
  have h : (match (Bytes.get time_Timer (α := Thread_Futex_Deadline) Threadsync.dl0 16 : Result time_Timer).run with
    | some (.error .unspecified) => true
    | _ => false) = true := by decide +kernel
  revert h
  generalize (Bytes.get time_Timer (α := Thread_Futex_Deadline) Threadsync.dl0 16 : Result time_Timer).run = r
  intro h
  split at h
  · rfl
  · cases h

theorem dinit_eq [Zig.Os.HasEnv] : Thread_Futex_Deadline_init none = (pure Threadsync.dl0 : ConcM Tgt _) := by
  unfold Thread_Futex_Deadline_init
  simp only [StateT.run'_eq, StateT.run_bind, pure_bind, StateT.run_modify, StateT.run_get,
    map_pure, bind_pure_comp, dinit_bytes, Threadsync.dinit_timeout, liftM, monadLift, MonadLift.monadLift]
  rfl

/-- The futex code of this program's translation (`ThreadFutexCode`,
`ZigLean/Sep/Full/ThreadFutex.lean`): `Thread.Futex.wake` and `wait`, `debug.assert`, and
`Thread.Futex.Deadline`'s `init` and `wait`, which `Thread.Condition` and `Thread.ResetEvent` call
(`condCode`, `eventCode`). -/
def futexCode [Zig.Os.HasEnv] : Zig.Full.ThreadFutexCode Tgt where
  wake := Thread_Futex_wake
  FW := Futex.futexWait
  dassert := debug_assert
  dinit := Thread_Futex_Deadline_init
  dinit_eq := dinit_eq
  σd := Thread_Futex_Deadline_waitLocals
  Ed := Thread_Futex_Deadline_waitExit
  dret := .ret
  dwait := Thread_Futex_Deadline_wait
  dwait_eq := ⟨_, _, fun _ _ _ => by
    simp only [Thread_Futex_Deadline_wait, Zig.Full.ThreadFutexCode.dwaitOf, bind_assoc,
      pure_bind, Norm.ite_bind] <;> rfl, fun _ => by rfl⟩

-- END case instances

end Threadsync.CaseContracts.V0_15_2.H_6c696e75782d61617263683634
