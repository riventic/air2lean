import Proofs.Threadsync.Cases
import ZigLean.Sep.Full.ThreadMutex
import Proofs.MutexCounter.ThreadCode

/-!
# `Thread.Mutex` as a mutex for every enrolled Linux threadsync profile (0.14.1, 0.15.2)

Each instance supplies only its generated names and code equations to `ThreadMutexCode`
(`ZigLean/Sep/Full/ThreadMutex.lean`) and its `Thread.Futex.wake` to `LinuxWakeCode`
(`ZigLean/Sep/Full/ThreadFutex.lean`); the walks of both are shared, and `mutex` is the
resulting `MutexImpl`. The two Linux cases differ only in `tryLock` (an `or(1)` on x86_64, a weak
`cmpxchg` on aarch64), which the instance's `tryLock_eq` takes; 0.14.1's `Thread.Futex.wake`
clamps with `math.cast`, which `LinuxWakeCode`'s normal form absorbs. The public instance is
`Threadsync.ThreadMutex.mutexCode` (`Proofs/Threadsync/ThreadMutex.lean`). The macOS case
(`DarwinImpl`, `os_unfair_lock`) is not an instance of this code.

The client `threadsync.mutexCounter` in the Zig 0.14.1 cases: each case's `MutexCounter`
namespace supplies its generated names and code equations to `ThreadMutexCounterCode`
(`Proofs/MutexCounter/ThreadCode.lean`) with the case's `mutex`; the program's code of 0.14.1 is
0.15.2's (the public instance `Threadsync.MutexCounter.code`, `Proofs/Threadsync/Mutex.lean`) up to
the namespace and the `Counter`'s mutex (here the `FutexImpl` record itself, there `mutexOf`).
`mutexCounter_spec` and `mutexCounter_safe` are the structure's results at it, with the public
statements over the case's translation (as `scripts/theorem-inventory.py`'s `derived_case` names
them); the kernel-computed run (`mutexCounter_completes`) is the public module's only.
-/

open Zig Zig.Conc Zig.Full

namespace Threadsync.CaseContracts.V0_15_2.H_6c696e7578

open Threadsync.Gen.V0_15_2.H_6c696e7578

-- BEGIN case instances source orLock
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
  impl := Thread_Futex_LinuxImpl_wake
  -- the steps of `Threadsync.Futex.linuxWake` (`Proofs/Threadsync/Futex.lean`)
  impl_eq _ c := by
    unfold Thread_Futex_LinuxImpl_wake LinuxWakeCode.implOf
    simp only [fsym_norm, StateT.run'_eq, bind_assoc, pure_bind, Norm.ite_bind]
    simp (config := { failIfUnchanged := false }) only [LinuxWakeCode.min_count,
      LinuxWakeCode.intCast31_count, Zig.intCast_unsigned_widen _ 32 (by decide : 31 ≤ 32),
      LinuxWakeCode.setWidth_count, CNorm.liftMem_lift_pure, pure_bind]
    rcases hg : Zig.gt false c (2147483647 : BitVec 32) <;>
      simp only [zig_run, hg, LinuxWakeCode.count_of_gt, LinuxWakeCode.count_of_not_gt,
        LinuxWakeCode.intCastSigned_of_not_gt, StateT.run'_eq, StateT.run_pure,
        StateT.run_bind, fsym_norm, bind_assoc, pure_bind, Option.isSome_none,
        Option.isSome_some, Bool.false_eq_true, ↓reduceIte] <;> rfl
  wake := Thread_Futex_wake
  wake_eq _ _ := by
    unfold Thread_Futex_wake LinuxWakeCode.wakeOf
    simp only [fsym_norm, StateT.run'_eq, bind_assoc, pure_bind, Norm.ite_bind]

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
    exact rfl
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
    exact rfl
  F := { σ := Thread_Mutex_FutexImpl_lockLocals, E := Thread_Mutex_FutexImpl_lockExit, ret := .ret,
         fin := fun | .ret => pure () | _ => throw .panic }
  futexLock := Thread_Mutex_FutexImpl_lock
  futexLock_eq _ := by
    simp only [Thread_Mutex_FutexImpl_lock, ThreadMutexCode.futexLockOf, bind_assoc, pure_bind,
      Norm.ite_bind]
    exact rfl
  FL := { σ := Thread_Mutex_lockLocals, E := Thread_Mutex_lockExit, ret := .ret,
          fin := fun | .ret => pure () }
  lock := Thread_Mutex_lock
  lock_eq _ := by
    simp only [Thread_Mutex_lock, ThreadMutexCode.wrapOf, pure_bind]
  FU := { σ := Thread_Mutex_FutexImpl_unlockLocals, E := Thread_Mutex_FutexImpl_unlockExit,
          ret := .ret, fin := fun | .ret => pure () | _ => throw .panic }
  futexUnlock := Thread_Mutex_FutexImpl_unlock
  futexUnlock_eq _ := by
    simp only [Thread_Mutex_FutexImpl_unlock, ThreadMutexCode.futexUnlockOf, bind_assoc, pure_bind,
      Norm.ite_bind]
    exact rfl
  FV := { σ := Thread_Mutex_unlockLocals, E := Thread_Mutex_unlockExit, ret := .ret,
          fin := fun | .ret => pure () }
  unlock := Thread_Mutex_unlock
  unlock_eq _ := by
    simp only [Thread_Mutex_unlock, ThreadMutexCode.wrapOf, pure_bind]

/-- This profile's `Thread.Mutex` is a mutex (`MutexImpl`). -/
def mutex : MutexImpl Tgt := mutexCode.impl
-- END case instances

end Threadsync.CaseContracts.V0_15_2.H_6c696e7578

namespace Threadsync.CaseContracts.V0_15_2.H_6c696e75782d61617263683634

open Threadsync.Gen.V0_15_2.H_6c696e75782d61617263683634

-- BEGIN case instances source casLock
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
  impl := Thread_Futex_LinuxImpl_wake
  -- the steps of `Threadsync.Futex.linuxWake` (`Proofs/Threadsync/Futex.lean`)
  impl_eq _ c := by
    unfold Thread_Futex_LinuxImpl_wake LinuxWakeCode.implOf
    simp only [fsym_norm, StateT.run'_eq, bind_assoc, pure_bind, Norm.ite_bind]
    simp (config := { failIfUnchanged := false }) only [LinuxWakeCode.min_count,
      LinuxWakeCode.intCast31_count, Zig.intCast_unsigned_widen _ 32 (by decide : 31 ≤ 32),
      LinuxWakeCode.setWidth_count, CNorm.liftMem_lift_pure, pure_bind]
    rcases hg : Zig.gt false c (2147483647 : BitVec 32) <;>
      simp only [zig_run, hg, LinuxWakeCode.count_of_gt, LinuxWakeCode.count_of_not_gt,
        LinuxWakeCode.intCastSigned_of_not_gt, StateT.run'_eq, StateT.run_pure,
        StateT.run_bind, fsym_norm, bind_assoc, pure_bind, Option.isSome_none,
        Option.isSome_some, Bool.false_eq_true, ↓reduceIte] <;> rfl
  wake := Thread_Futex_wake
  wake_eq _ _ := by
    unfold Thread_Futex_wake LinuxWakeCode.wakeOf
    simp only [fsym_norm, StateT.run'_eq, bind_assoc, pure_bind, Norm.ite_bind]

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
    exact rfl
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
    exact rfl
  F := { σ := Thread_Mutex_FutexImpl_lockLocals, E := Thread_Mutex_FutexImpl_lockExit, ret := .ret,
         fin := fun | .ret => pure () | _ => throw .panic }
  futexLock := Thread_Mutex_FutexImpl_lock
  futexLock_eq _ := by
    simp only [Thread_Mutex_FutexImpl_lock, ThreadMutexCode.futexLockOf, bind_assoc, pure_bind,
      Norm.ite_bind]
    exact rfl
  FL := { σ := Thread_Mutex_lockLocals, E := Thread_Mutex_lockExit, ret := .ret,
          fin := fun | .ret => pure () }
  lock := Thread_Mutex_lock
  lock_eq _ := by
    simp only [Thread_Mutex_lock, ThreadMutexCode.wrapOf, pure_bind]
  FU := { σ := Thread_Mutex_FutexImpl_unlockLocals, E := Thread_Mutex_FutexImpl_unlockExit,
          ret := .ret, fin := fun | .ret => pure () | _ => throw .panic }
  futexUnlock := Thread_Mutex_FutexImpl_unlock
  futexUnlock_eq _ := by
    simp only [Thread_Mutex_FutexImpl_unlock, ThreadMutexCode.futexUnlockOf, bind_assoc, pure_bind,
      Norm.ite_bind]
    exact rfl
  FV := { σ := Thread_Mutex_unlockLocals, E := Thread_Mutex_unlockExit, ret := .ret,
          fin := fun | .ret => pure () }
  unlock := Thread_Mutex_unlock
  unlock_eq _ := by
    simp only [Thread_Mutex_unlock, ThreadMutexCode.wrapOf, pure_bind]

/-- This profile's `Thread.Mutex` is a mutex (`MutexImpl`). -/
def mutex : MutexImpl Tgt := mutexCode.impl
-- END case instances

end Threadsync.CaseContracts.V0_15_2.H_6c696e75782d61617263683634

namespace Threadsync.CaseContracts.V0_14_1.H_6c696e7578

open Threadsync.Gen.V0_14_1.H_6c696e7578

-- BEGIN case instances from orLock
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
  impl := Thread_Futex_LinuxImpl_wake
  -- the steps of `Threadsync.Futex.linuxWake` (`Proofs/Threadsync/Futex.lean`)
  impl_eq _ c := by
    unfold Thread_Futex_LinuxImpl_wake LinuxWakeCode.implOf
    simp only [fsym_norm, StateT.run'_eq, bind_assoc, pure_bind, Norm.ite_bind]
    simp (config := { failIfUnchanged := false }) only [LinuxWakeCode.min_count,
      LinuxWakeCode.intCast31_count, Zig.intCast_unsigned_widen _ 32 (by decide : 31 ≤ 32),
      LinuxWakeCode.setWidth_count, CNorm.liftMem_lift_pure, pure_bind]
    rcases hg : Zig.gt false c (2147483647 : BitVec 32) <;>
      simp only [zig_run, hg, LinuxWakeCode.count_of_gt, LinuxWakeCode.count_of_not_gt,
        LinuxWakeCode.intCastSigned_of_not_gt, StateT.run'_eq, StateT.run_pure,
        StateT.run_bind, fsym_norm, bind_assoc, pure_bind, Option.isSome_none,
        Option.isSome_some, Bool.false_eq_true, ↓reduceIte] <;> rfl
  wake := Thread_Futex_wake
  wake_eq _ _ := by
    unfold Thread_Futex_wake LinuxWakeCode.wakeOf
    simp only [fsym_norm, StateT.run'_eq, bind_assoc, pure_bind, Norm.ite_bind]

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
    exact rfl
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
    exact rfl
  F := { σ := Thread_Mutex_FutexImpl_lockLocals, E := Thread_Mutex_FutexImpl_lockExit, ret := .ret,
         fin := fun | .ret => pure () | _ => throw .panic }
  futexLock := Thread_Mutex_FutexImpl_lock
  futexLock_eq _ := by
    simp only [Thread_Mutex_FutexImpl_lock, ThreadMutexCode.futexLockOf, bind_assoc, pure_bind,
      Norm.ite_bind]
    exact rfl
  FL := { σ := Thread_Mutex_lockLocals, E := Thread_Mutex_lockExit, ret := .ret,
          fin := fun | .ret => pure () }
  lock := Thread_Mutex_lock
  lock_eq _ := by
    simp only [Thread_Mutex_lock, ThreadMutexCode.wrapOf, pure_bind]
  FU := { σ := Thread_Mutex_FutexImpl_unlockLocals, E := Thread_Mutex_FutexImpl_unlockExit,
          ret := .ret, fin := fun | .ret => pure () | _ => throw .panic }
  futexUnlock := Thread_Mutex_FutexImpl_unlock
  futexUnlock_eq _ := by
    simp only [Thread_Mutex_FutexImpl_unlock, ThreadMutexCode.futexUnlockOf, bind_assoc, pure_bind,
      Norm.ite_bind]
    exact rfl
  FV := { σ := Thread_Mutex_unlockLocals, E := Thread_Mutex_unlockExit, ret := .ret,
          fin := fun | .ret => pure () }
  unlock := Thread_Mutex_unlock
  unlock_eq _ := by
    simp only [Thread_Mutex_unlock, ThreadMutexCode.wrapOf, pure_bind]

/-- This profile's `Thread.Mutex` is a mutex (`MutexImpl`). -/
def mutex : MutexImpl Tgt := mutexCode.impl
-- END case instances

end Threadsync.CaseContracts.V0_14_1.H_6c696e7578

namespace Threadsync.CaseContracts.V0_14_1.H_6c696e75782d61617263683634

open Threadsync.Gen.V0_14_1.H_6c696e75782d61617263683634

-- BEGIN case instances from casLock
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
  impl := Thread_Futex_LinuxImpl_wake
  -- the steps of `Threadsync.Futex.linuxWake` (`Proofs/Threadsync/Futex.lean`)
  impl_eq _ c := by
    unfold Thread_Futex_LinuxImpl_wake LinuxWakeCode.implOf
    simp only [fsym_norm, StateT.run'_eq, bind_assoc, pure_bind, Norm.ite_bind]
    simp (config := { failIfUnchanged := false }) only [LinuxWakeCode.min_count,
      LinuxWakeCode.intCast31_count, Zig.intCast_unsigned_widen _ 32 (by decide : 31 ≤ 32),
      LinuxWakeCode.setWidth_count, CNorm.liftMem_lift_pure, pure_bind]
    rcases hg : Zig.gt false c (2147483647 : BitVec 32) <;>
      simp only [zig_run, hg, LinuxWakeCode.count_of_gt, LinuxWakeCode.count_of_not_gt,
        LinuxWakeCode.intCastSigned_of_not_gt, StateT.run'_eq, StateT.run_pure,
        StateT.run_bind, fsym_norm, bind_assoc, pure_bind, Option.isSome_none,
        Option.isSome_some, Bool.false_eq_true, ↓reduceIte] <;> rfl
  wake := Thread_Futex_wake
  wake_eq _ _ := by
    unfold Thread_Futex_wake LinuxWakeCode.wakeOf
    simp only [fsym_norm, StateT.run'_eq, bind_assoc, pure_bind, Norm.ite_bind]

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
    exact rfl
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
    exact rfl
  F := { σ := Thread_Mutex_FutexImpl_lockLocals, E := Thread_Mutex_FutexImpl_lockExit, ret := .ret,
         fin := fun | .ret => pure () | _ => throw .panic }
  futexLock := Thread_Mutex_FutexImpl_lock
  futexLock_eq _ := by
    simp only [Thread_Mutex_FutexImpl_lock, ThreadMutexCode.futexLockOf, bind_assoc, pure_bind,
      Norm.ite_bind]
    exact rfl
  FL := { σ := Thread_Mutex_lockLocals, E := Thread_Mutex_lockExit, ret := .ret,
          fin := fun | .ret => pure () }
  lock := Thread_Mutex_lock
  lock_eq _ := by
    simp only [Thread_Mutex_lock, ThreadMutexCode.wrapOf, pure_bind]
  FU := { σ := Thread_Mutex_FutexImpl_unlockLocals, E := Thread_Mutex_FutexImpl_unlockExit,
          ret := .ret, fin := fun | .ret => pure () | _ => throw .panic }
  futexUnlock := Thread_Mutex_FutexImpl_unlock
  futexUnlock_eq _ := by
    simp only [Thread_Mutex_FutexImpl_unlock, ThreadMutexCode.futexUnlockOf, bind_assoc, pure_bind,
      Norm.ite_bind]
    exact rfl
  FV := { σ := Thread_Mutex_unlockLocals, E := Thread_Mutex_unlockExit, ret := .ret,
          fin := fun | .ret => pure () }
  unlock := Thread_Mutex_unlock
  unlock_eq _ := by
    simp only [Thread_Mutex_unlock, ThreadMutexCode.wrapOf, pure_bind]

/-- This profile's `Thread.Mutex` is a mutex (`MutexImpl`). -/
def mutex : MutexImpl Tgt := mutexCode.impl
-- END case instances

end Threadsync.CaseContracts.V0_14_1.H_6c696e75782d61617263683634

namespace Threadsync.CaseContracts.V0_14_1.H_6c696e7578.MutexCounter

open Threadsync.Gen.V0_14_1.H_6c696e7578 Zig.MutexCounter

-- BEGIN case instances source counter
theorem dispatch_work (p : Ptr) : dispatch (Tgt.work p) = (fun _ => ()) <$> work p :=
  (fun x => (rfl : discard x = (fun _ => ()) <$> x)) (work p)

/-- `work`'s match after its loop: at the loop's end, the return. -/
def kW : workExit → CM Tgt workLocals workExit
  | .br3 => pure .ret
  | e => pure e

/-- `work`'s match on its exit. -/
def finW : workExit → ConcM Tgt Unit
  | .ret => pure ()
  | _ => throw .panic

/-- `mutexCounter`'s match on its exit. -/
def finM : mutexCounterExit → ConcM Tgt (Except ErrName (BitVec 32))
  | .ret v => pure v

theorem body_eq (p : Ptr) : work.loop4 p = ThreadMutexCounterCode.bodyOf mutex.lock
    mutex.unlock (fun s => s.local1) (fun s v => { s with local1 := v }) .rep4 .br3 p := by
  simp only [work.loop4, ThreadMutexCounterCode.bodyOf, bind_assoc, pure_bind, Norm.ite_bind]
  rfl

theorem work_eq (p : Ptr) : work p = ThreadMutexCounterCode.workFn
    (fun s v => { s with local1 := v }) work.loop4 work.again4 kW finW p := by
  simp only [work, ThreadMutexCounterCode.workFn, pure_bind]
  rfl

theorem mutexCounter_eq : mutexCounter = ThreadMutexCounterCode.mainOf Tgt.work
    ({ m := { impl := { state := { raw := 0 } } }, n := 0 } : Counter) work (fun c => c.n)
    mutexCounterExit.ret finM (fun p => { (default : mutexCounterLocals) with c := p })
    (fun s => s.c) := by
  simp only [mutexCounter, ThreadMutexCounterCode.mainOf, pure_bind]
  rfl

/-- `mutexCounter`'s generated code in this profile. -/
def code : ThreadMutexCounterCode Tgt where
  M := mutex
  c_ok := by decide
  μC := Counter
  zC := { m := { impl := { state := { raw := 0 } } }, n := 0 }
  zC_bytes := by decide +kernel
  nOf c := c.n
  size_eq := rfl
  decode := fun {bs} {w} _ hw hn => by
    have hw2 : intOfBytes 32 (bs.extract 0 4) = pure w := ExceptT.ext (by rw [hw]; rfl)
    have hn2 : intOfBytes 32 (bs.extract 4 8) = pure (BitVec.ofNat 32 4) :=
      ExceptT.ext (by rw [hn]; rfl)
    have h4 : alignUp ((32 + 7) / 8) (intAlign 32) = 4 := by decide
    refine ⟨{ m := { impl := { state := { raw := w } } }, n := BitVec.ofNat 32 4 }, ?_, rfl⟩
    simp only [Enc.decode, Enc.decodeAt, Enc.size, intSize, Array.extract_extract, Nat.zero_add,
      Nat.add_zero, Nat.min_def, h4, Nat.le_refl, ↓reduceIte, show (4 : Nat) ≤ 8 by decide,
      show (4 + 4 : Nat) ≤ 8 by decide, show (4 + 4 : Nat) = 8 by rfl, hw2, hn2, pure_bind]
  sw := Tgt.work
  workOf
    | .work p => some p
    | _ => none
  σw := workLocals
  get1 s := s.local1
  set1 s v := { s with local1 := v }
  Ew := workExit
  rep := .rep4
  stop := .br3
  wret := .ret
  again := work.again4
  body := work.loop4
  body_eq := body_eq
  kw := kW
  wfin := finW
  work := work
  work_eq := work_eq
  dispatch := dispatch
  dispatch_eq tgt p h := by cases tgt <;> cases h; exact dispatch_work _
  σ := mutexCounterLocals
  init p := { (default : mutexCounterLocals) with c := p }
  bOf s := s.c
  E := mutexCounterExit
  ret := .ret
  fin := finM
  main := mutexCounter
  main_eq := mutexCounter_eq
-- END case instances

/-- **`threadsync.mutexCounter` gives 4 under every schedule** in this profile. -/
theorem mutexCounter_spec (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env dispatch fuel o mutexCounter (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 4 :=
  code.run_spec env henv h

/-- **No run of `threadsync.mutexCounter` gives an error** in this profile. -/
theorem mutexCounter_safe (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {e : Error} :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o mutexCounter (mem0 σ)).run ≠ some (.error e) :=
  code.run_safe env henv

end Threadsync.CaseContracts.V0_14_1.H_6c696e7578.MutexCounter

namespace Threadsync.CaseContracts.V0_14_1.H_6c696e75782d61617263683634.MutexCounter

open Threadsync.Gen.V0_14_1.H_6c696e75782d61617263683634 Zig.MutexCounter

-- BEGIN case instances from counter
theorem dispatch_work (p : Ptr) : dispatch (Tgt.work p) = (fun _ => ()) <$> work p :=
  (fun x => (rfl : discard x = (fun _ => ()) <$> x)) (work p)

/-- `work`'s match after its loop: at the loop's end, the return. -/
def kW : workExit → CM Tgt workLocals workExit
  | .br3 => pure .ret
  | e => pure e

/-- `work`'s match on its exit. -/
def finW : workExit → ConcM Tgt Unit
  | .ret => pure ()
  | _ => throw .panic

/-- `mutexCounter`'s match on its exit. -/
def finM : mutexCounterExit → ConcM Tgt (Except ErrName (BitVec 32))
  | .ret v => pure v

theorem body_eq (p : Ptr) : work.loop4 p = ThreadMutexCounterCode.bodyOf mutex.lock
    mutex.unlock (fun s => s.local1) (fun s v => { s with local1 := v }) .rep4 .br3 p := by
  simp only [work.loop4, ThreadMutexCounterCode.bodyOf, bind_assoc, pure_bind, Norm.ite_bind]
  rfl

theorem work_eq (p : Ptr) : work p = ThreadMutexCounterCode.workFn
    (fun s v => { s with local1 := v }) work.loop4 work.again4 kW finW p := by
  simp only [work, ThreadMutexCounterCode.workFn, pure_bind]
  rfl

theorem mutexCounter_eq : mutexCounter = ThreadMutexCounterCode.mainOf Tgt.work
    ({ m := { impl := { state := { raw := 0 } } }, n := 0 } : Counter) work (fun c => c.n)
    mutexCounterExit.ret finM (fun p => { (default : mutexCounterLocals) with c := p })
    (fun s => s.c) := by
  simp only [mutexCounter, ThreadMutexCounterCode.mainOf, pure_bind]
  rfl

/-- `mutexCounter`'s generated code in this profile. -/
def code : ThreadMutexCounterCode Tgt where
  M := mutex
  c_ok := by decide
  μC := Counter
  zC := { m := { impl := { state := { raw := 0 } } }, n := 0 }
  zC_bytes := by decide +kernel
  nOf c := c.n
  size_eq := rfl
  decode := fun {bs} {w} _ hw hn => by
    have hw2 : intOfBytes 32 (bs.extract 0 4) = pure w := ExceptT.ext (by rw [hw]; rfl)
    have hn2 : intOfBytes 32 (bs.extract 4 8) = pure (BitVec.ofNat 32 4) :=
      ExceptT.ext (by rw [hn]; rfl)
    have h4 : alignUp ((32 + 7) / 8) (intAlign 32) = 4 := by decide
    refine ⟨{ m := { impl := { state := { raw := w } } }, n := BitVec.ofNat 32 4 }, ?_, rfl⟩
    simp only [Enc.decode, Enc.decodeAt, Enc.size, intSize, Array.extract_extract, Nat.zero_add,
      Nat.add_zero, Nat.min_def, h4, Nat.le_refl, ↓reduceIte, show (4 : Nat) ≤ 8 by decide,
      show (4 + 4 : Nat) ≤ 8 by decide, show (4 + 4 : Nat) = 8 by rfl, hw2, hn2, pure_bind]
  sw := Tgt.work
  workOf
    | .work p => some p
    | _ => none
  σw := workLocals
  get1 s := s.local1
  set1 s v := { s with local1 := v }
  Ew := workExit
  rep := .rep4
  stop := .br3
  wret := .ret
  again := work.again4
  body := work.loop4
  body_eq := body_eq
  kw := kW
  wfin := finW
  work := work
  work_eq := work_eq
  dispatch := dispatch
  dispatch_eq tgt p h := by cases tgt <;> cases h; exact dispatch_work _
  σ := mutexCounterLocals
  init p := { (default : mutexCounterLocals) with c := p }
  bOf s := s.c
  E := mutexCounterExit
  ret := .ret
  fin := finM
  main := mutexCounter
  main_eq := mutexCounter_eq
-- END case instances

/-- **`threadsync.mutexCounter` gives 4 under every schedule** in this profile. -/
theorem mutexCounter_spec (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env dispatch fuel o mutexCounter (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 4 :=
  code.run_spec env henv h

/-- **No run of `threadsync.mutexCounter` gives an error** in this profile. -/
theorem mutexCounter_safe (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {e : Error} :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o mutexCounter (mem0 σ)).run ≠ some (.error e) :=
  code.run_safe env henv

end Threadsync.CaseContracts.V0_14_1.H_6c696e75782d61617263683634.MutexCounter
