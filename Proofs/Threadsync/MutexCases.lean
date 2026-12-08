import Proofs.Threadsync.Cases
import ZigLean.Sep.Full.ThreadMutex
import ZigLean.Sep.Full.Parts

/-!
# `Thread.Mutex` as a mutex for every enrolled Linux threadsync profile (0.15.2)

Each instance supplies only its generated names and code equations to `ThreadMutexCode`
(`ZigLean/Sep/Full/ThreadMutex.lean`) and its `Thread.Futex.wake` to `LinuxWakeCode`
(`ZigLean/Sep/Full/ThreadFutex.lean`); the walks of both are shared, and `mutex` is the
resulting `MutexImpl`. The two Linux cases differ only in `tryLock` (an `or(1)` on x86_64, a weak
`cmpxchg` on aarch64), which the instance's `tryLock_eq` takes. The public instance is
`Threadsync.ThreadMutex.mutexCode` (`Proofs/Threadsync/ThreadMutex.lean`). The macOS case
(`DarwinImpl`, `os_unfair_lock`) is not an instance of this code.
-/

open Zig Zig.Conc Zig.Full

namespace Threadsync.CaseContracts.V0_15_2.H_6c696e7578

open Threadsync.Gen.V0_15_2.H_6c696e7578

/-- A syscall result that is not negative as an `isize` is no errno: `errnoFromSyscall` is
`SUCCESS`. -/
theorem errno_nonneg {x : BitVec 64} (h : Zig.lt true x (0 : BitVec 64) = false) :
    os_linux_errnoFromSyscall x = pure os_linux_E__enum_1.SUCCESS := by
  unfold os_linux_errnoFromSyscall
  cases hg : Zig.gt true x (-(4096 : BitVec 64)) <;> simp only [pure_bind, h, hg] <;> rfl

/-- `Thread.Futex.wake`'s Linux code in this profile. -/
def linuxWake : LinuxWakeCode Tgt where
  Er := os_linux_E__enum_1
  success := os_linux_E__enum_1.SUCCESS
  inval := os_linux_E__enum_1.INVAL
  fault := os_linux_E__enum_1.FAULT
  errno := os_linux_errnoFromSyscall
  errno_ok _ h := errno_nonneg h
  op := Zig.Packed.toBits ({ cmd := os_linux_FUTEX_COMMAND.WAKE, «private» := true,
    realtime := false, _reserved := (0 : BitVec 23) } : os_linux_FUTEX_OP)
  σi := Thread_Futex_LinuxImpl_wakeLocals
  Ei := Thread_Futex_LinuxImpl_wakeExit
  imid := .br9
  iret := .ret
  ik
    | .br9 => pure .ret
    | e => pure e
  ifin
    | .ret => pure ()
    | _ => throw .panic
  impl := Thread_Futex_LinuxImpl_wake
  impl_eq _ _ := by
    simp only [Thread_Futex_LinuxImpl_wake, LinuxWakeCode.implOf, pure_bind]; rfl
  σ := Thread_Futex_wakeLocals
  E := Thread_Futex_wakeExit
  ret := .ret
  fin
    | .ret => pure ()
    | _ => throw .panic
  wake := Thread_Futex_wake
  wake_eq _ _ := by
    simp only [Thread_Futex_wake, LinuxWakeCode.wakeOf, pure_bind, bind_assoc, Norm.ite_bind]; rfl

/-- `Thread.Mutex`'s code in this profile (`tryLock`: an acquire `or(1)`). -/
def mutexCode : ThreadMutexCode Tgt where
  M := Thread_Mutex
  mutexOf w := { impl := { state := { raw := w } } }
  mutexOf_bytes w := by
    have h : (Enc.encode w).size = 4 := LawfulEnc.size_encode w
    show Enc.fields 4 [(0, Enc.fields 4 [(0, Enc.fields 4 [(0, Enc.encode w)])])] = _
    rw [fields_whole h, fields_whole h, fields_whole h]
  dassert := debug_assert
  dassert_true := rfl
  W := linuxWake
  σt := Thread_Mutex_FutexImpl_tryLockLocals
  Et := Thread_Mutex_FutexImpl_tryLockExit
  tret := .ret
  tfin
    | .ret v => pure v
    | _ => throw .panic
  tryLock := Thread_Mutex_FutexImpl_tryLock
  tryLock_eq := .inl fun _ => by
    simp only [Thread_Mutex_FutexImpl_tryLock, ThreadMutexCode.tryOrOf, bind_assoc, pure_bind]
    rfl
  σs := Thread_Mutex_FutexImpl_lockSlowLocals
  Es := Thread_Mutex_FutexImpl_lockSlowExit
  sret := .ret
  stop := .br15
  rep := .rep16
  again := Thread_Mutex_FutexImpl_lockSlow.again16
  body := Thread_Mutex_FutexImpl_lockSlow.loop16
  body_eq _ := by
    simp only [Thread_Mutex_FutexImpl_lockSlow.loop16, ThreadMutexCode.bodyOf, bind_assoc,
      pure_bind, Norm.ite_bind]
    rfl
  sk
    | .br15 => pure .ret
    | e => pure e
  sfin
    | .ret => pure ()
    | _ => throw .panic
  lockSlow := Thread_Mutex_FutexImpl_lockSlow
  lockSlow_eq _ := by
    simp only [Thread_Mutex_FutexImpl_lockSlow, ThreadMutexCode.slowOf, bind_assoc, pure_bind,
      Norm.ite_bind]
    rfl
  F := { σ := Thread_Mutex_FutexImpl_lockLocals, E := Thread_Mutex_FutexImpl_lockExit, ret := .ret,
         fin := fun | .ret => pure () | _ => throw .panic }
  futexLock := Thread_Mutex_FutexImpl_lock
  futexLock_eq _ := by
    simp only [Thread_Mutex_FutexImpl_lock, ThreadMutexCode.futexLockOf, bind_assoc, pure_bind,
      Norm.ite_bind]
    rfl
  FL := { σ := Thread_Mutex_lockLocals, E := Thread_Mutex_lockExit, ret := .ret,
          fin := fun | .ret => pure () }
  lock := Thread_Mutex_lock
  lock_eq _ := by
    simp only [Thread_Mutex_lock, ThreadMutexCode.wrapOf, bind_assoc, pure_bind]
    rfl
  FU := { σ := Thread_Mutex_FutexImpl_unlockLocals, E := Thread_Mutex_FutexImpl_unlockExit,
          ret := .ret, fin := fun | .ret => pure () | _ => throw .panic }
  futexUnlock := Thread_Mutex_FutexImpl_unlock
  futexUnlock_eq _ := by
    simp only [Thread_Mutex_FutexImpl_unlock, ThreadMutexCode.futexUnlockOf, bind_assoc, pure_bind,
      Norm.ite_bind]
    rfl
  FV := { σ := Thread_Mutex_unlockLocals, E := Thread_Mutex_unlockExit, ret := .ret,
          fin := fun | .ret => pure () }
  unlock := Thread_Mutex_unlock
  unlock_eq _ := by
    simp only [Thread_Mutex_unlock, ThreadMutexCode.wrapOf, bind_assoc, pure_bind]
    rfl

/-- This profile's `Thread.Mutex` is a mutex (`MutexImpl`). -/
def mutex : MutexImpl Tgt := mutexCode.impl

end Threadsync.CaseContracts.V0_15_2.H_6c696e7578

namespace Threadsync.CaseContracts.V0_15_2.H_6c696e75782d61617263683634

open Threadsync.Gen.V0_15_2.H_6c696e75782d61617263683634

/-- A syscall result that is not negative as an `isize` is no errno: `errnoFromSyscall` is
`SUCCESS`. -/
theorem errno_nonneg {x : BitVec 64} (h : Zig.lt true x (0 : BitVec 64) = false) :
    os_linux_errnoFromSyscall x = pure os_linux_E__enum_1.SUCCESS := by
  unfold os_linux_errnoFromSyscall
  cases hg : Zig.gt true x (-(4096 : BitVec 64)) <;> simp only [pure_bind, h, hg] <;> rfl

/-- `Thread.Futex.wake`'s Linux code in this profile. -/
def linuxWake : LinuxWakeCode Tgt where
  Er := os_linux_E__enum_1
  success := os_linux_E__enum_1.SUCCESS
  inval := os_linux_E__enum_1.INVAL
  fault := os_linux_E__enum_1.FAULT
  errno := os_linux_errnoFromSyscall
  errno_ok _ h := errno_nonneg h
  op := Zig.Packed.toBits ({ cmd := os_linux_FUTEX_COMMAND.WAKE, «private» := true,
    realtime := false, _reserved := (0 : BitVec 23) } : os_linux_FUTEX_OP)
  σi := Thread_Futex_LinuxImpl_wakeLocals
  Ei := Thread_Futex_LinuxImpl_wakeExit
  imid := .br9
  iret := .ret
  ik
    | .br9 => pure .ret
    | e => pure e
  ifin
    | .ret => pure ()
    | _ => throw .panic
  impl := Thread_Futex_LinuxImpl_wake
  impl_eq _ _ := by
    simp only [Thread_Futex_LinuxImpl_wake, LinuxWakeCode.implOf, pure_bind]; rfl
  σ := Thread_Futex_wakeLocals
  E := Thread_Futex_wakeExit
  ret := .ret
  fin
    | .ret => pure ()
    | _ => throw .panic
  wake := Thread_Futex_wake
  wake_eq _ _ := by
    simp only [Thread_Futex_wake, LinuxWakeCode.wakeOf, pure_bind, bind_assoc, Norm.ite_bind]; rfl

/-- `Thread.Mutex`'s code in this profile (`tryLock`: a weak acquire `cmpxchg 0 → 1`). -/
def mutexCode : ThreadMutexCode Tgt where
  M := Thread_Mutex
  mutexOf w := { impl := { state := { raw := w } } }
  mutexOf_bytes w := by
    have h : (Enc.encode w).size = 4 := LawfulEnc.size_encode w
    show Enc.fields 4 [(0, Enc.fields 4 [(0, Enc.fields 4 [(0, Enc.encode w)])])] = _
    rw [fields_whole h, fields_whole h, fields_whole h]
  dassert := debug_assert
  dassert_true := rfl
  W := linuxWake
  σt := Thread_Mutex_FutexImpl_tryLockLocals
  Et := Thread_Mutex_FutexImpl_tryLockExit
  tret := .ret
  tfin
    | .ret v => pure v
    | _ => throw .panic
  tryLock := Thread_Mutex_FutexImpl_tryLock
  tryLock_eq := .inr fun _ => by
    simp only [Thread_Mutex_FutexImpl_tryLock, ThreadMutexCode.tryCasOf, bind_assoc, pure_bind]
    rfl
  σs := Thread_Mutex_FutexImpl_lockSlowLocals
  Es := Thread_Mutex_FutexImpl_lockSlowExit
  sret := .ret
  stop := .br15
  rep := .rep16
  again := Thread_Mutex_FutexImpl_lockSlow.again16
  body := Thread_Mutex_FutexImpl_lockSlow.loop16
  body_eq _ := by
    simp only [Thread_Mutex_FutexImpl_lockSlow.loop16, ThreadMutexCode.bodyOf, bind_assoc,
      pure_bind, Norm.ite_bind]
    rfl
  sk
    | .br15 => pure .ret
    | e => pure e
  sfin
    | .ret => pure ()
    | _ => throw .panic
  lockSlow := Thread_Mutex_FutexImpl_lockSlow
  lockSlow_eq _ := by
    simp only [Thread_Mutex_FutexImpl_lockSlow, ThreadMutexCode.slowOf, bind_assoc, pure_bind,
      Norm.ite_bind]
    rfl
  F := { σ := Thread_Mutex_FutexImpl_lockLocals, E := Thread_Mutex_FutexImpl_lockExit, ret := .ret,
         fin := fun | .ret => pure () | _ => throw .panic }
  futexLock := Thread_Mutex_FutexImpl_lock
  futexLock_eq _ := by
    simp only [Thread_Mutex_FutexImpl_lock, ThreadMutexCode.futexLockOf, bind_assoc, pure_bind,
      Norm.ite_bind]
    rfl
  FL := { σ := Thread_Mutex_lockLocals, E := Thread_Mutex_lockExit, ret := .ret,
          fin := fun | .ret => pure () }
  lock := Thread_Mutex_lock
  lock_eq _ := by
    simp only [Thread_Mutex_lock, ThreadMutexCode.wrapOf, bind_assoc, pure_bind]
    rfl
  FU := { σ := Thread_Mutex_FutexImpl_unlockLocals, E := Thread_Mutex_FutexImpl_unlockExit,
          ret := .ret, fin := fun | .ret => pure () | _ => throw .panic }
  futexUnlock := Thread_Mutex_FutexImpl_unlock
  futexUnlock_eq _ := by
    simp only [Thread_Mutex_FutexImpl_unlock, ThreadMutexCode.futexUnlockOf, bind_assoc, pure_bind,
      Norm.ite_bind]
    rfl
  FV := { σ := Thread_Mutex_unlockLocals, E := Thread_Mutex_unlockExit, ret := .ret,
          fin := fun | .ret => pure () }
  unlock := Thread_Mutex_unlock
  unlock_eq _ := by
    simp only [Thread_Mutex_unlock, ThreadMutexCode.wrapOf, bind_assoc, pure_bind]
    rfl

/-- This profile's `Thread.Mutex` is a mutex (`MutexImpl`). -/
def mutex : MutexImpl Tgt := mutexCode.impl

end Threadsync.CaseContracts.V0_15_2.H_6c696e75782d61617263683634
