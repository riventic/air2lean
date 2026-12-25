import Proofs.Threadsync.Cases
import ZigLean.Sep.Std.ThreadFutexTimed

/-! Each translated wake and wait, also the wait with a timeout, satisfies the equations of its OS
implementation. The Linux instance bodies come from the checked public block of `Futex.lean`; the macOS
instances (`DarwinWakeCode`, `DarwinTimedCode`) are their own source here, over the 0.15.2 macOS
translation. -/

open Zig Zig.Conc Zig.Conc.Proto

namespace Threadsync.CaseContracts.V0_14_1.H_6c696e7578

open Threadsync.Gen.V0_14_1.H_6c696e7578

-- BEGIN case instances from linux
/-- A syscall result that is not negative as an `isize` is no errno: `errnoFromSyscall` is
`SUCCESS`. -/
theorem errno_nonneg {x : BitVec 64} (h : Zig.lt true x (0 : BitVec 64) = false) :
    os_linux_errnoFromSyscall x = pure os_linux_E__enum_1.SUCCESS := by
  unfold os_linux_errnoFromSyscall
  cases hg : Zig.gt true x (-(4096 : BitVec 64)) <;> simp only [pure_bind, h, hg] <;> rfl

/-- `Thread.Futex.wake`'s Linux code in this program (`LinuxWakeCode`). -/
def Futex.wakeCode : LinuxWakeCode Tgt where
  Er := os_linux_E__enum_1
  success := os_linux_E__enum_1.SUCCESS
  sw x := if x == os_linux_E__enum_1.SUCCESS then pure ()
    else if x == os_linux_E__enum_1.INVAL then pure ()
    else if x == os_linux_E__enum_1.FAULT then pure ()
    else throw .unreachable
  errno := os_linux_errnoFromSyscall
  errno_ok _ h := errno_nonneg h
  impl := Thread_Futex_LinuxImpl_wake
  -- The same steps for every translation: the generated binds, exits and matches normalized
  -- (`fsym_norm`), each version's clamp rewritten to `count c` (`LinuxWakeCode.min_count`, …: a
  -- clamp the code does not have is not rewritten), the code of `math.cast` run on each side of
  -- `maxInt(i32)`; the futex op (a `FUTEX_OP` packed struct, or the literal `129`) is
  -- `WAKE | PRIVATE` by `rfl`.
  impl_eq _ c _ := by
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

/-- `Thread.Futex.wait`'s Linux code in this program (`LinuxWaitCode`). The errnos past `AGAIN`
and the error branch are the translation's (`rest`, `kerr`), found by unification. -/
def Futex.waitCode : LinuxWaitCode Tgt where
  Er := os_linux_E__enum_1
  success := os_linux_E__enum_1.SUCCESS
  intr := os_linux_E__enum_1.INTR
  again := os_linux_E__enum_1.AGAIN
  errno := os_linux_errnoFromSyscall
  errno_woken := errno_nonneg (by decide)
  errno_mismatch := by unfold os_linux_errnoFromSyscall; rfl
  errno_interrupted := by unfold os_linux_errnoFromSyscall; rfl
  impl := Thread_Futex_LinuxImpl_wait
  -- The generated binds, exits and matches normalized (`fsym_norm`); the futex op (a `FUTEX_OP`
  -- packed struct, or the literal `128`) is `WAIT | PRIVATE` and the `timespec`'s size `16` by
  -- `rfl`.
  impl_eq := ⟨_, fun _ _ => by
    unfold Thread_Futex_LinuxImpl_wait LinuxWaitCode.implOf
    simp only [fsym_norm, StateT.run'_eq, bind_assoc, pure_bind, Norm.ite_bind, StateT.run_bind,
      StateT.run_get, StateT.run_pure, StateT.run_modify, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte]
    rfl⟩
  wait := Thread_Futex_wait
  -- The payload's tail (0.15.2 returns, 0.14.1 unwraps the payload) and the error branch are
  -- found by unification.
  wait_eq := ⟨_, _, fun _ _ => by
    unfold Thread_Futex_wait LinuxWaitCode.waitOf
    simp only [fsym_norm, StateT.run'_eq, bind_assoc, pure_bind, Norm.ite_bind]
    rfl, by first | rfl | simp only [Zig.unwrapPayload, CNorm.liftMem_lift_pure]⟩

/-- `Thread.Futex.wait`'s code in this program as the futex code takes it (`FutexWaitCode`). -/
def Futex.futexWait : FutexWaitCode Tgt := .linux Futex.waitCode

/-- `LinuxImpl.wait` with a timeout in normal form. The errnos past `TIMEDOUT` are the translation's
(`rest`), found by unification. -/
theorem timed_eq : ∃ rest, ∀ p e ns, Thread_Futex_LinuxImpl_wait p e (some ns) =
    LinuxWaitCode.timedOf os_linux_errnoFromSyscall os_linux_E__enum_1.SUCCESS os_linux_E__enum_1.INTR
      os_linux_E__enum_1.AGAIN os_linux_E__enum_1.TIMEDOUT debug_assert rest p e ns :=
  ⟨_, fun _ _ _ => by
    unfold Thread_Futex_LinuxImpl_wait LinuxWaitCode.timedOf
    -- a step that unfolds the literal does not end
    generalize (1000000000 : BitVec 64) = k
    simp only [StateT.run'_eq, bind_assoc, pure_bind, Norm.ite_bind, StateT.run_bind, StateT.run_get,
      Option.isSome_some, Zig.optPayload, ↓reduceIte]
    -- apart: with the lemmas above in one step the kernel's check of the proof is too deep
    simp only [fsym_norm]
    -- the branches' instances still name the earlier steps' results, which `rest` does not take
    dsimp +instances only
    repeat refine bind_congr fun _ => ?_
    rfl⟩

/-- `LinuxImpl.wait` with a timeout in this program (`LinuxTimedCode`). -/
def Futex.timedCode : LinuxTimedCode Tgt where
  toLinuxWaitCode := Futex.waitCode
  timedOut := os_linux_E__enum_1.TIMEDOUT
  errno_timedOut := by
    show os_linux_errnoFromSyscall _ = _
    unfold os_linux_errnoFromSyscall; rfl
  dassert := debug_assert
  timed_eq := timed_eq

/-- `Thread.Futex.timedWait`'s code in this program (`FutexTimedCode`). -/
def Futex.futexTimed : FutexTimedCode Tgt where
  os := .linux Futex.timedCode
  σ := Thread_Futex_timedWaitLocals
  E := Thread_Futex_timedWaitExit
  ret := .ret
  timedWait := Thread_Futex_timedWait
  timedWait_eq := ⟨_, fun _ _ _ => by
    simp only [Thread_Futex_timedWait, LinuxWaitCode.timedWaitOf, bind_assoc, pure_bind,
      Norm.ite_bind] <;> rfl, fun _ => by rfl⟩

-- END case instances

end Threadsync.CaseContracts.V0_14_1.H_6c696e7578

namespace Threadsync.CaseContracts.V0_14_1.H_6c696e75782d61617263683634

open Threadsync.Gen.V0_14_1.H_6c696e75782d61617263683634

-- BEGIN case instances from linux
/-- A syscall result that is not negative as an `isize` is no errno: `errnoFromSyscall` is
`SUCCESS`. -/
theorem errno_nonneg {x : BitVec 64} (h : Zig.lt true x (0 : BitVec 64) = false) :
    os_linux_errnoFromSyscall x = pure os_linux_E__enum_1.SUCCESS := by
  unfold os_linux_errnoFromSyscall
  cases hg : Zig.gt true x (-(4096 : BitVec 64)) <;> simp only [pure_bind, h, hg] <;> rfl

/-- `Thread.Futex.wake`'s Linux code in this program (`LinuxWakeCode`). -/
def Futex.wakeCode : LinuxWakeCode Tgt where
  Er := os_linux_E__enum_1
  success := os_linux_E__enum_1.SUCCESS
  sw x := if x == os_linux_E__enum_1.SUCCESS then pure ()
    else if x == os_linux_E__enum_1.INVAL then pure ()
    else if x == os_linux_E__enum_1.FAULT then pure ()
    else throw .unreachable
  errno := os_linux_errnoFromSyscall
  errno_ok _ h := errno_nonneg h
  impl := Thread_Futex_LinuxImpl_wake
  -- The same steps for every translation: the generated binds, exits and matches normalized
  -- (`fsym_norm`), each version's clamp rewritten to `count c` (`LinuxWakeCode.min_count`, …: a
  -- clamp the code does not have is not rewritten), the code of `math.cast` run on each side of
  -- `maxInt(i32)`; the futex op (a `FUTEX_OP` packed struct, or the literal `129`) is
  -- `WAKE | PRIVATE` by `rfl`.
  impl_eq _ c _ := by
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

/-- `Thread.Futex.wait`'s Linux code in this program (`LinuxWaitCode`). The errnos past `AGAIN`
and the error branch are the translation's (`rest`, `kerr`), found by unification. -/
def Futex.waitCode : LinuxWaitCode Tgt where
  Er := os_linux_E__enum_1
  success := os_linux_E__enum_1.SUCCESS
  intr := os_linux_E__enum_1.INTR
  again := os_linux_E__enum_1.AGAIN
  errno := os_linux_errnoFromSyscall
  errno_woken := errno_nonneg (by decide)
  errno_mismatch := by unfold os_linux_errnoFromSyscall; rfl
  errno_interrupted := by unfold os_linux_errnoFromSyscall; rfl
  impl := Thread_Futex_LinuxImpl_wait
  -- The generated binds, exits and matches normalized (`fsym_norm`); the futex op (a `FUTEX_OP`
  -- packed struct, or the literal `128`) is `WAIT | PRIVATE` and the `timespec`'s size `16` by
  -- `rfl`.
  impl_eq := ⟨_, fun _ _ => by
    unfold Thread_Futex_LinuxImpl_wait LinuxWaitCode.implOf
    simp only [fsym_norm, StateT.run'_eq, bind_assoc, pure_bind, Norm.ite_bind, StateT.run_bind,
      StateT.run_get, StateT.run_pure, StateT.run_modify, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte]
    rfl⟩
  wait := Thread_Futex_wait
  -- The payload's tail (0.15.2 returns, 0.14.1 unwraps the payload) and the error branch are
  -- found by unification.
  wait_eq := ⟨_, _, fun _ _ => by
    unfold Thread_Futex_wait LinuxWaitCode.waitOf
    simp only [fsym_norm, StateT.run'_eq, bind_assoc, pure_bind, Norm.ite_bind]
    rfl, by first | rfl | simp only [Zig.unwrapPayload, CNorm.liftMem_lift_pure]⟩

/-- `Thread.Futex.wait`'s code in this program as the futex code takes it (`FutexWaitCode`). -/
def Futex.futexWait : FutexWaitCode Tgt := .linux Futex.waitCode

/-- `LinuxImpl.wait` with a timeout in normal form. The errnos past `TIMEDOUT` are the translation's
(`rest`), found by unification. -/
theorem timed_eq : ∃ rest, ∀ p e ns, Thread_Futex_LinuxImpl_wait p e (some ns) =
    LinuxWaitCode.timedOf os_linux_errnoFromSyscall os_linux_E__enum_1.SUCCESS os_linux_E__enum_1.INTR
      os_linux_E__enum_1.AGAIN os_linux_E__enum_1.TIMEDOUT debug_assert rest p e ns :=
  ⟨_, fun _ _ _ => by
    unfold Thread_Futex_LinuxImpl_wait LinuxWaitCode.timedOf
    -- a step that unfolds the literal does not end
    generalize (1000000000 : BitVec 64) = k
    simp only [StateT.run'_eq, bind_assoc, pure_bind, Norm.ite_bind, StateT.run_bind, StateT.run_get,
      Option.isSome_some, Zig.optPayload, ↓reduceIte]
    -- apart: with the lemmas above in one step the kernel's check of the proof is too deep
    simp only [fsym_norm]
    -- the branches' instances still name the earlier steps' results, which `rest` does not take
    dsimp +instances only
    repeat refine bind_congr fun _ => ?_
    rfl⟩

/-- `LinuxImpl.wait` with a timeout in this program (`LinuxTimedCode`). -/
def Futex.timedCode : LinuxTimedCode Tgt where
  toLinuxWaitCode := Futex.waitCode
  timedOut := os_linux_E__enum_1.TIMEDOUT
  errno_timedOut := by
    show os_linux_errnoFromSyscall _ = _
    unfold os_linux_errnoFromSyscall; rfl
  dassert := debug_assert
  timed_eq := timed_eq

/-- `Thread.Futex.timedWait`'s code in this program (`FutexTimedCode`). -/
def Futex.futexTimed : FutexTimedCode Tgt where
  os := .linux Futex.timedCode
  σ := Thread_Futex_timedWaitLocals
  E := Thread_Futex_timedWaitExit
  ret := .ret
  timedWait := Thread_Futex_timedWait
  timedWait_eq := ⟨_, fun _ _ _ => by
    simp only [Thread_Futex_timedWait, LinuxWaitCode.timedWaitOf, bind_assoc, pure_bind,
      Norm.ite_bind] <;> rfl, fun _ => by rfl⟩

-- END case instances

end Threadsync.CaseContracts.V0_14_1.H_6c696e75782d61617263683634

namespace Threadsync.CaseContracts.V0_15_2.H_64617277696e

open Threadsync.Gen.V0_15_2.H_64617277696e

-- BEGIN case instances source darwin
/-- `UL{ .op = .COMPARE_AND_WAIT, .NO_ERRNO = true, .WAKE_ALL = all }` as the `u32` the kernel
reads: the request `DarwinWakeCode.ulOp all`. -/
theorem ul_bits (all : Bool) :
    Zig.Packed.toBits
      (⟨c_darwin_UL_Op.COMPARE_AND_WAIT, all, false, 0, false, false, false, 0, true, 0⟩ :
        c_darwin_UL) = DarwinWakeCode.ulOp all := by
  cases all <;> decide

/-- `Thread.Futex.wake`'s macOS code in this program (`DarwinWakeCode`). -/
def Futex.wakeCode : DarwinWakeCode Tgt where
  σ := Thread_Futex_DarwinImpl_wakeLocals
  E := Thread_Futex_DarwinImpl_wakeExit
  ret := .ret
  rep := .rep25
  again := Thread_Futex_DarwinImpl_wake.again25
  fin e := match e with
    | .ret => pure ()
    | _ => throw .panic
  Er := c_darwin_E
  errOf x := Zig.enumOf (c_darwin_E.ofInt? (Zig.val true x))
  sw e := if e == c_darwin_E.INTR then pure .rep25
    else if e == c_darwin_E.FAULT then throw .unreachable
    else if e == c_darwin_E.NOENT then pure .ret
    else if e == c_darwin_E.ALREADY then throw .unreachable
    else throw .unreachable
  intr := c_darwin_E.INTR
  noent := c_darwin_E.NOENT
  err_intr := rfl
  err_noent := rfl
  opOf s := Zig.Packed.toBits s.local2
  pre c s := { s with local2 :=
    ⟨c_darwin_UL_Op.COMPARE_AND_WAIT, Zig.gt false c (1 : BitVec 32), false, 0, false, false, false,
      0, true, 0⟩ }
  op_pre _ _ := ul_bits _
  body := Thread_Futex_DarwinImpl_wake.loop25
  body_eq _ := by
    simp only [Thread_Futex_DarwinImpl_wake.loop25, DarwinWakeCode.bodyOf, bind_assoc,
      pure_bind, Norm.ite_bind] <;> rfl
  impl := Thread_Futex_DarwinImpl_wake
  impl_eq _ _ _ := by
    simp only [Thread_Futex_DarwinImpl_wake, DarwinWakeCode.implOf, pure_bind] <;> rfl
  wake := Thread_Futex_wake
  wake_eq _ _ := by
    unfold Thread_Futex_wake LinuxWakeCode.wakeOf
    simp only [fsym_norm, StateT.run'_eq, bind_assoc, pure_bind, Norm.ite_bind]

/-- `Thread.Futex.wait`'s macOS code in this program (`DarwinWaitCode`). The errnos past `EFAULT`
and the error branch are the translation's (`rest`, `kerr`). `kerr` is found by unification;
`rest` is written out, since `fsym_norm` unfolds the enum of the errno (`unfoldEnumOfUser`) and
its application to that value is no unification pattern. -/
def Futex.waitCode : DarwinWaitCode Tgt where
  Er := c_darwin_E
  errOf x := Zig.enumOf (c_darwin_E.ofInt? (Zig.val true x))
  intr := c_darwin_E.INTR
  fault := c_darwin_E.FAULT
  err_intr := rfl
  err_fault := rfl
  impl := Thread_Futex_DarwinImpl_wait
  impl_eq := ⟨fun _ _ x => if x == c_darwin_E.TIMEDOUT then
      (do ConcM.liftMem (StateT.lift (debug_assert false)); pure (.error "Timeout"))
    else throw .unreachable, fun _ _ => by
    unfold Thread_Futex_DarwinImpl_wait DarwinWaitCode.implOf
    simp only [fsym_norm, StateT.run'_eq, bind_assoc, pure_bind, Norm.ite_bind, StateT.run_bind,
      StateT.run_get, StateT.run_pure, StateT.run_modify, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte, Zig.intCast_unsigned_widen _ 64 (by decide : 32 ≤ 64),
      CNorm.liftMem_lift_pure]
    rfl⟩
  wait := Thread_Futex_wait
  wait_eq := ⟨_, _, fun _ _ => by
    unfold Thread_Futex_wait LinuxWaitCode.waitOf
    simp only [fsym_norm, StateT.run'_eq, bind_assoc, pure_bind, Norm.ite_bind]
    rfl, rfl⟩

/-- `Thread.Futex.wait`'s code in this program as the futex code takes it (`FutexWaitCode`). -/
def Futex.futexWait : FutexWaitCode Tgt := .darwin Futex.waitCode

/-- `DarwinImpl.wait` with a timeout in normal form. The errnos past `TIMEDOUT` are std's `unreachable`
(`rest`). std's `timeout_overflowed` stays `false`: with `__ulock_wait2` the nanoseconds go to the OS as
they are. -/
theorem Futex.timed_eq : ∃ rest, ∀ p e ns, Thread_Futex_DarwinImpl_wait p e (some ns) =
    DarwinWaitCode.timedOf (fun x => Zig.enumOf (c_darwin_E.ofInt? (Zig.val true x))) c_darwin_E.INTR
      c_darwin_E.FAULT c_darwin_E.TIMEDOUT debug_assert rest p e ns :=
  ⟨fun _ _ _ => throw .unreachable, fun _ _ _ => by
    unfold Thread_Futex_DarwinImpl_wait DarwinWaitCode.timedOf
    simp only [fsym_norm, StateT.run'_eq, bind_assoc, pure_bind, Norm.ite_bind, StateT.run_bind,
      StateT.run_get, StateT.run_pure, StateT.run_modify, Option.isSome_some, Zig.optPayload,
      Bool.not_false, ↓reduceIte, Zig.intCast_unsigned_widen _ 64 (by decide : 32 ≤ 64),
      CNorm.liftMem_lift_pure]
    rfl⟩

/-- `DarwinImpl.wait` with a timeout in this program (`DarwinTimedCode`). -/
def Futex.timedCode : DarwinTimedCode Tgt where
  toDarwinWaitCode := Futex.waitCode
  timedOut := c_darwin_E.TIMEDOUT
  err_timedOut := rfl
  dassert := debug_assert
  timed_eq := Futex.timed_eq

/-- `Thread.Futex.timedWait`'s code in this program (`FutexTimedCode`). -/
def Futex.futexTimed : FutexTimedCode Tgt where
  os := .darwin Futex.timedCode
  σ := Thread_Futex_timedWaitLocals
  E := Thread_Futex_timedWaitExit
  ret := .ret
  timedWait := Thread_Futex_timedWait
  timedWait_eq := ⟨_, fun _ _ _ => by
    simp only [Thread_Futex_timedWait, LinuxWaitCode.timedWaitOf, bind_assoc, pure_bind,
      Norm.ite_bind] <;> rfl, fun _ => by rfl⟩

-- END case instances

end Threadsync.CaseContracts.V0_15_2.H_64617277696e

namespace Threadsync.CaseContracts.V0_15_2.H_6c696e7578

open Threadsync.Gen.V0_15_2.H_6c696e7578

-- BEGIN case instances from linux
/-- A syscall result that is not negative as an `isize` is no errno: `errnoFromSyscall` is
`SUCCESS`. -/
theorem errno_nonneg {x : BitVec 64} (h : Zig.lt true x (0 : BitVec 64) = false) :
    os_linux_errnoFromSyscall x = pure os_linux_E__enum_1.SUCCESS := by
  unfold os_linux_errnoFromSyscall
  cases hg : Zig.gt true x (-(4096 : BitVec 64)) <;> simp only [pure_bind, h, hg] <;> rfl

/-- `Thread.Futex.wake`'s Linux code in this program (`LinuxWakeCode`). -/
def Futex.wakeCode : LinuxWakeCode Tgt where
  Er := os_linux_E__enum_1
  success := os_linux_E__enum_1.SUCCESS
  sw x := if x == os_linux_E__enum_1.SUCCESS then pure ()
    else if x == os_linux_E__enum_1.INVAL then pure ()
    else if x == os_linux_E__enum_1.FAULT then pure ()
    else throw .unreachable
  errno := os_linux_errnoFromSyscall
  errno_ok _ h := errno_nonneg h
  impl := Thread_Futex_LinuxImpl_wake
  -- The same steps for every translation: the generated binds, exits and matches normalized
  -- (`fsym_norm`), each version's clamp rewritten to `count c` (`LinuxWakeCode.min_count`, …: a
  -- clamp the code does not have is not rewritten), the code of `math.cast` run on each side of
  -- `maxInt(i32)`; the futex op (a `FUTEX_OP` packed struct, or the literal `129`) is
  -- `WAKE | PRIVATE` by `rfl`.
  impl_eq _ c _ := by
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

/-- `Thread.Futex.wait`'s Linux code in this program (`LinuxWaitCode`). The errnos past `AGAIN`
and the error branch are the translation's (`rest`, `kerr`), found by unification. -/
def Futex.waitCode : LinuxWaitCode Tgt where
  Er := os_linux_E__enum_1
  success := os_linux_E__enum_1.SUCCESS
  intr := os_linux_E__enum_1.INTR
  again := os_linux_E__enum_1.AGAIN
  errno := os_linux_errnoFromSyscall
  errno_woken := errno_nonneg (by decide)
  errno_mismatch := by unfold os_linux_errnoFromSyscall; rfl
  errno_interrupted := by unfold os_linux_errnoFromSyscall; rfl
  impl := Thread_Futex_LinuxImpl_wait
  -- The generated binds, exits and matches normalized (`fsym_norm`); the futex op (a `FUTEX_OP`
  -- packed struct, or the literal `128`) is `WAIT | PRIVATE` and the `timespec`'s size `16` by
  -- `rfl`.
  impl_eq := ⟨_, fun _ _ => by
    unfold Thread_Futex_LinuxImpl_wait LinuxWaitCode.implOf
    simp only [fsym_norm, StateT.run'_eq, bind_assoc, pure_bind, Norm.ite_bind, StateT.run_bind,
      StateT.run_get, StateT.run_pure, StateT.run_modify, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte]
    rfl⟩
  wait := Thread_Futex_wait
  -- The payload's tail (0.15.2 returns, 0.14.1 unwraps the payload) and the error branch are
  -- found by unification.
  wait_eq := ⟨_, _, fun _ _ => by
    unfold Thread_Futex_wait LinuxWaitCode.waitOf
    simp only [fsym_norm, StateT.run'_eq, bind_assoc, pure_bind, Norm.ite_bind]
    rfl, by first | rfl | simp only [Zig.unwrapPayload, CNorm.liftMem_lift_pure]⟩

/-- `Thread.Futex.wait`'s code in this program as the futex code takes it (`FutexWaitCode`). -/
def Futex.futexWait : FutexWaitCode Tgt := .linux Futex.waitCode

/-- `LinuxImpl.wait` with a timeout in normal form. The errnos past `TIMEDOUT` are the translation's
(`rest`), found by unification. -/
theorem timed_eq : ∃ rest, ∀ p e ns, Thread_Futex_LinuxImpl_wait p e (some ns) =
    LinuxWaitCode.timedOf os_linux_errnoFromSyscall os_linux_E__enum_1.SUCCESS os_linux_E__enum_1.INTR
      os_linux_E__enum_1.AGAIN os_linux_E__enum_1.TIMEDOUT debug_assert rest p e ns :=
  ⟨_, fun _ _ _ => by
    unfold Thread_Futex_LinuxImpl_wait LinuxWaitCode.timedOf
    -- a step that unfolds the literal does not end
    generalize (1000000000 : BitVec 64) = k
    simp only [StateT.run'_eq, bind_assoc, pure_bind, Norm.ite_bind, StateT.run_bind, StateT.run_get,
      Option.isSome_some, Zig.optPayload, ↓reduceIte]
    -- apart: with the lemmas above in one step the kernel's check of the proof is too deep
    simp only [fsym_norm]
    -- the branches' instances still name the earlier steps' results, which `rest` does not take
    dsimp +instances only
    repeat refine bind_congr fun _ => ?_
    rfl⟩

/-- `LinuxImpl.wait` with a timeout in this program (`LinuxTimedCode`). -/
def Futex.timedCode : LinuxTimedCode Tgt where
  toLinuxWaitCode := Futex.waitCode
  timedOut := os_linux_E__enum_1.TIMEDOUT
  errno_timedOut := by
    show os_linux_errnoFromSyscall _ = _
    unfold os_linux_errnoFromSyscall; rfl
  dassert := debug_assert
  timed_eq := timed_eq

/-- `Thread.Futex.timedWait`'s code in this program (`FutexTimedCode`). -/
def Futex.futexTimed : FutexTimedCode Tgt where
  os := .linux Futex.timedCode
  σ := Thread_Futex_timedWaitLocals
  E := Thread_Futex_timedWaitExit
  ret := .ret
  timedWait := Thread_Futex_timedWait
  timedWait_eq := ⟨_, fun _ _ _ => by
    simp only [Thread_Futex_timedWait, LinuxWaitCode.timedWaitOf, bind_assoc, pure_bind,
      Norm.ite_bind] <;> rfl, fun _ => by rfl⟩

-- END case instances

end Threadsync.CaseContracts.V0_15_2.H_6c696e7578

namespace Threadsync.CaseContracts.V0_15_2.H_6c696e75782d61617263683634

open Threadsync.Gen.V0_15_2.H_6c696e75782d61617263683634

-- BEGIN case instances from linux
/-- A syscall result that is not negative as an `isize` is no errno: `errnoFromSyscall` is
`SUCCESS`. -/
theorem errno_nonneg {x : BitVec 64} (h : Zig.lt true x (0 : BitVec 64) = false) :
    os_linux_errnoFromSyscall x = pure os_linux_E__enum_1.SUCCESS := by
  unfold os_linux_errnoFromSyscall
  cases hg : Zig.gt true x (-(4096 : BitVec 64)) <;> simp only [pure_bind, h, hg] <;> rfl

/-- `Thread.Futex.wake`'s Linux code in this program (`LinuxWakeCode`). -/
def Futex.wakeCode : LinuxWakeCode Tgt where
  Er := os_linux_E__enum_1
  success := os_linux_E__enum_1.SUCCESS
  sw x := if x == os_linux_E__enum_1.SUCCESS then pure ()
    else if x == os_linux_E__enum_1.INVAL then pure ()
    else if x == os_linux_E__enum_1.FAULT then pure ()
    else throw .unreachable
  errno := os_linux_errnoFromSyscall
  errno_ok _ h := errno_nonneg h
  impl := Thread_Futex_LinuxImpl_wake
  -- The same steps for every translation: the generated binds, exits and matches normalized
  -- (`fsym_norm`), each version's clamp rewritten to `count c` (`LinuxWakeCode.min_count`, …: a
  -- clamp the code does not have is not rewritten), the code of `math.cast` run on each side of
  -- `maxInt(i32)`; the futex op (a `FUTEX_OP` packed struct, or the literal `129`) is
  -- `WAKE | PRIVATE` by `rfl`.
  impl_eq _ c _ := by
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

/-- `Thread.Futex.wait`'s Linux code in this program (`LinuxWaitCode`). The errnos past `AGAIN`
and the error branch are the translation's (`rest`, `kerr`), found by unification. -/
def Futex.waitCode : LinuxWaitCode Tgt where
  Er := os_linux_E__enum_1
  success := os_linux_E__enum_1.SUCCESS
  intr := os_linux_E__enum_1.INTR
  again := os_linux_E__enum_1.AGAIN
  errno := os_linux_errnoFromSyscall
  errno_woken := errno_nonneg (by decide)
  errno_mismatch := by unfold os_linux_errnoFromSyscall; rfl
  errno_interrupted := by unfold os_linux_errnoFromSyscall; rfl
  impl := Thread_Futex_LinuxImpl_wait
  -- The generated binds, exits and matches normalized (`fsym_norm`); the futex op (a `FUTEX_OP`
  -- packed struct, or the literal `128`) is `WAIT | PRIVATE` and the `timespec`'s size `16` by
  -- `rfl`.
  impl_eq := ⟨_, fun _ _ => by
    unfold Thread_Futex_LinuxImpl_wait LinuxWaitCode.implOf
    simp only [fsym_norm, StateT.run'_eq, bind_assoc, pure_bind, Norm.ite_bind, StateT.run_bind,
      StateT.run_get, StateT.run_pure, StateT.run_modify, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte]
    rfl⟩
  wait := Thread_Futex_wait
  -- The payload's tail (0.15.2 returns, 0.14.1 unwraps the payload) and the error branch are
  -- found by unification.
  wait_eq := ⟨_, _, fun _ _ => by
    unfold Thread_Futex_wait LinuxWaitCode.waitOf
    simp only [fsym_norm, StateT.run'_eq, bind_assoc, pure_bind, Norm.ite_bind]
    rfl, by first | rfl | simp only [Zig.unwrapPayload, CNorm.liftMem_lift_pure]⟩

/-- `Thread.Futex.wait`'s code in this program as the futex code takes it (`FutexWaitCode`). -/
def Futex.futexWait : FutexWaitCode Tgt := .linux Futex.waitCode

/-- `LinuxImpl.wait` with a timeout in normal form. The errnos past `TIMEDOUT` are the translation's
(`rest`), found by unification. -/
theorem timed_eq : ∃ rest, ∀ p e ns, Thread_Futex_LinuxImpl_wait p e (some ns) =
    LinuxWaitCode.timedOf os_linux_errnoFromSyscall os_linux_E__enum_1.SUCCESS os_linux_E__enum_1.INTR
      os_linux_E__enum_1.AGAIN os_linux_E__enum_1.TIMEDOUT debug_assert rest p e ns :=
  ⟨_, fun _ _ _ => by
    unfold Thread_Futex_LinuxImpl_wait LinuxWaitCode.timedOf
    -- a step that unfolds the literal does not end
    generalize (1000000000 : BitVec 64) = k
    simp only [StateT.run'_eq, bind_assoc, pure_bind, Norm.ite_bind, StateT.run_bind, StateT.run_get,
      Option.isSome_some, Zig.optPayload, ↓reduceIte]
    -- apart: with the lemmas above in one step the kernel's check of the proof is too deep
    simp only [fsym_norm]
    -- the branches' instances still name the earlier steps' results, which `rest` does not take
    dsimp +instances only
    repeat refine bind_congr fun _ => ?_
    rfl⟩

/-- `LinuxImpl.wait` with a timeout in this program (`LinuxTimedCode`). -/
def Futex.timedCode : LinuxTimedCode Tgt where
  toLinuxWaitCode := Futex.waitCode
  timedOut := os_linux_E__enum_1.TIMEDOUT
  errno_timedOut := by
    show os_linux_errnoFromSyscall _ = _
    unfold os_linux_errnoFromSyscall; rfl
  dassert := debug_assert
  timed_eq := timed_eq

/-- `Thread.Futex.timedWait`'s code in this program (`FutexTimedCode`). -/
def Futex.futexTimed : FutexTimedCode Tgt where
  os := .linux Futex.timedCode
  σ := Thread_Futex_timedWaitLocals
  E := Thread_Futex_timedWaitExit
  ret := .ret
  timedWait := Thread_Futex_timedWait
  timedWait_eq := ⟨_, fun _ _ _ => by
    simp only [Thread_Futex_timedWait, LinuxWaitCode.timedWaitOf, bind_assoc, pure_bind,
      Norm.ite_bind] <;> rfl, fun _ => by rfl⟩

-- END case instances

end Threadsync.CaseContracts.V0_15_2.H_6c696e75782d61617263683634
