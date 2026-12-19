import Proofs.Threadsync.Variant
import ZigLean.Sep.Full.ThreadFutex

/-!
# `Thread.Futex.wake` of `examples/threadsync` down to the OS wake (0.15.2, premise OSF-02)

`Thread.Futex.wake` is translated std code (audit soundness-2026-10-14 §S6 finding 4, step D): it
reaches the kernel's futex queue only through the OS row of its target. This file reduces a call
of it at a live word to the OS wake (`Os.futexWake`), for every protocol; the callers
(`Thread.Mutex.unlock`, `ResetEvent.set`, `Condition.signal`) then take the step with the rule of
their primitive at the OS wake (`FLock.wp_osWake`, `FEvent.wp_osWake`, `FCond.wp_osWakeEp`).

- **Linux** (`LinuxImpl.wake`): `futex_3arg(ptr, WAKE | PRIVATE, @min(max_waiters, maxInt(i32)))`,
  so it wakes at most `min(max_waiters, 2^31 − 1)` threads; the count the kernel returns is not an
  errno (`errno_nonneg`), so the `else => unreachable` of std's `switch` is not reached. The walk
  is `LinuxWakeCode.wake_wp` (`ZigLean/Sep/Full/ThreadFutex.lean`), once for every program; this
  file gives the program's code as its instance (`wakeCode`). The instance's proofs name no
  exit, block or `FUTEX_OP` of the translation, so the same text holds for 0.15.2 (`@min` and two
  casts, a packed `FUTEX_OP`) and 0.14.1 (`math.cast(i32, …) orelse maxInt(i32)`, the literal
  op `129`). Each Linux and Darwin profile has its own instance in `Proofs/Threadsync/FutexCases.lean`.
- **macOS** (`DarwinImpl.wake`): a loop of `__ulock_wake` with `COMPARE_AND_WAIT | NO_ERRNO`
  (and `WAKE_ALL` for more than one waiter), again after a spurious `EINTR`. The walk is
  `DarwinWakeCode.wake_wp` (`ZigLean/Sep/Full/ThreadFutex.lean`), once for every program; this
  file gives the program's code as its instance (`wakeCode`: its locals, exits, `c.darwin.E`
  and the `UL` request `ul_bits`).
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.Full

namespace Threadsync

namespace Futex

variable {γ : Type} {P : Proto Tgt γ}

when_defined Thread_Futex_LinuxImpl_wake

-- BEGIN case instances source linux
/-- A syscall result that is not negative as an `isize` is no errno: `errnoFromSyscall` is
`SUCCESS`. -/
theorem errno_nonneg {x : BitVec 64} (h : Zig.lt true x (0 : BitVec 64) = false) :
    os_linux_errnoFromSyscall x = pure os_linux_E__enum_1.SUCCESS := by
  unfold os_linux_errnoFromSyscall
  cases hg : Zig.gt true x (-(4096 : BitVec 64)) <;> simp only [pure_bind, h, hg] <;> rfl

/-- `Thread.Futex.wake`'s Linux code in this program (`LinuxWakeCode`). -/
def wakeCode : LinuxWakeCode Tgt where
  Er := os_linux_E__enum_1
  success := os_linux_E__enum_1.SUCCESS
  inval := os_linux_E__enum_1.INVAL
  fault := os_linux_E__enum_1.FAULT
  errno := os_linux_errnoFromSyscall
  errno_ok _ h := errno_nonneg h
  impl := Thread_Futex_LinuxImpl_wake
  -- The same steps for every translation: the generated binds, exits and matches normalized
  -- (`fsym_norm`), each version's clamp rewritten to `count c` (`LinuxWakeCode.min_count`, …: a
  -- clamp the code does not have is not rewritten), the code of `math.cast` run on each side of
  -- `maxInt(i32)`; the futex op (a `FUTEX_OP` packed struct, or the literal `129`) is
  -- `WAKE | PRIVATE` by `rfl`.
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

-- END case instances

/-- **`Thread.Futex.wake(p, c)`** (Linux, `c ≠ 0`) at a live word `p`: the OS wake of up to
`wakeLimit v` waiters at `p`'s private key, where `v = min(c, maxInt(i32))`; it returns after a
wake of `j ≤ 2^31 − 1` threads (`LinuxWakeCode.wake_wp` at `wakeCode`). -/
theorem wake_wp (hcost : P.cost = none) {t : ThreadId} {G : ThreadId → γ} {m : Mem} {n : Nat}
    {p : Ptr} {c : BitVec 32} (hc : c ≠ 0) (hword : m.wordAt p = true)
    {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ v : BitVec 32, v.toNat = min c.toNat (2 ^ 31 - 1) →
      P.WP t (Os.futexWake p false (some (Os.Linux.wakeLimit v)) false : ConcM Tgt (Option Nat))
        (fun r G' m' d' => ∃ j, r = some j ∧ j ≤ 2 ^ 31 - 1 ∧ Q () G' m' d') G m n) :
    P.WP t (Thread_Futex_wake p c) Q G m n :=
  wakeCode.wake_wp hcost hc hword h

end_when

when_defined Thread_Futex_DarwinImpl_wake

-- BEGIN case instances source darwin
/-- `UL{ .op = .COMPARE_AND_WAIT, .NO_ERRNO = true, .WAKE_ALL = all }` as the `u32` the kernel
reads: the request `DarwinWakeCode.ulOp all`. -/
theorem ul_bits (all : Bool) :
    Zig.Packed.toBits
      (⟨c_darwin_UL_Op.COMPARE_AND_WAIT, all, false, 0, false, false, false, 0, true, 0⟩ :
        c_darwin_UL) = DarwinWakeCode.ulOp all := by
  cases all <;> decide

/-- `Thread.Futex.wake`'s macOS code in this program (`DarwinWakeCode`). -/
def wakeCode : DarwinWakeCode Tgt where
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
  intr := c_darwin_E.INTR
  fault := c_darwin_E.FAULT
  noent := c_darwin_E.NOENT
  already := c_darwin_E.ALREADY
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
  impl_eq _ _ := by
    simp only [Thread_Futex_DarwinImpl_wake, DarwinWakeCode.implOf, pure_bind] <;> rfl
  wake := Thread_Futex_wake
  wake_eq _ _ := by
    unfold Thread_Futex_wake LinuxWakeCode.wakeOf
    simp only [fsym_norm, StateT.run'_eq, bind_assoc, pure_bind, Norm.ite_bind]

-- END case instances
end_when

end Futex

end Threadsync
