import Proofs.Threadsync.Gen
import ZigLean.Sep.Std.ThreadFutexTimed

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
  is `LinuxWakeCode.wake_wp` (`ZigLean/Sep/Std/ThreadFutex.lean`), once for every program; this
  file gives the program's code as its instance (`wakeCode`). The instance's proofs name no
  exit, block or `FUTEX_OP` of the translation, so the same text holds for 0.15.2 (`@min` and two
  casts, a packed `FUTEX_OP`) and 0.14.1 (`math.cast(i32, …) orelse maxInt(i32)`, the literal
  op `129`). Each Linux profile's instance in `Proofs/Threadsync/FutexCases.lean` is this text
  over its own translation.
- **macOS** (`DarwinImpl.wake`): a loop of `__ulock_wake` with `COMPARE_AND_WAIT | NO_ERRNO`
  (and `WAKE_ALL` for more than one waiter), again after a spurious `EINTR`. The walk is
  `DarwinWakeCode.wake_wp` (`ZigLean/Sep/Std/ThreadFutex.lean`), once for every program; the
  0.15.2 macOS profile's instance (its locals, exits, `c.darwin.E` and the `UL` request
  `ul_bits`) is in `Proofs/Threadsync/FutexCases.lean`, over that profile's translation.
-/

open Zig Zig.Conc Zig.Conc.Proto

namespace Threadsync

namespace Futex

variable {γ : Type} {P : Proto Tgt γ}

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
def waitCode : LinuxWaitCode Tgt where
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
def futexWait : FutexWaitCode Tgt := .linux waitCode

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
def timedCode : LinuxTimedCode Tgt where
  toLinuxWaitCode := waitCode
  timedOut := os_linux_E__enum_1.TIMEDOUT
  errno_timedOut := by
    show os_linux_errnoFromSyscall _ = _
    unfold os_linux_errnoFromSyscall; rfl
  dassert := debug_assert
  timed_eq := timed_eq

/-- `Thread.Futex.timedWait`'s code in this program (`FutexTimedCode`). -/
def futexTimed : FutexTimedCode Tgt where
  os := .linux timedCode
  σ := Thread_Futex_timedWaitLocals
  E := Thread_Futex_timedWaitExit
  ret := .ret
  timedWait := Thread_Futex_timedWait
  timedWait_eq := ⟨_, fun _ _ _ => by
    simp only [Thread_Futex_timedWait, LinuxWaitCode.timedWaitOf, bind_assoc, pure_bind,
      Norm.ite_bind] <;> rfl, fun _ => by rfl⟩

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

end Futex

end Threadsync
