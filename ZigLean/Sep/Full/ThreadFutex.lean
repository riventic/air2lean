import ZigLean.Sep.Full.OsFutex
import ZigLean.Sep.Full.AutoWP

/-!
# `Thread.Futex.wake` on Linux, once for every program

`Thread.Futex.wake` with its `LinuxImpl.wake` (Zig 0.15.2: the x86_64 and aarch64 Linux
translations) is the same code in every program that uses it, up to names: each program's `Gen` defines its own
`os.linux.E`, `FUTEX_OP`, `errnoFromSyscall`, locals and exits. `LinuxWakeCode Tgt` is that code
passed as parameters, as `IoMutexCode` is for `Io.Mutex`: the two functions with their unfolding
equations over the code's normal form (`wakeOf`, `implOf`), the generated matches on their own
exits as continuations with their values at the exits the code takes, and the facts of the
program's `errnoFromSyscall` and `FUTEX_OP` the code needs (`errno_ok`, `op_eq`).

`wake_wp` reduces a call of `wake(p, c)` (`c ≠ 0`) at a live word to the OS wake
(`Os.futexWake`, premise OSF-02), for every protocol: `futex_3arg(ptr, WAKE | PRIVATE,
@min(c, maxInt(i32)))` wakes at most `min(c, 2^31 − 1)` threads, and the count the kernel returns
is not an errno, so std's `else => unreachable` is not reached. A caller then takes the step with
the rule of its primitive at the OS wake (`FLock.wp_osWake`, `FEvent.wp_osWake`,
`FCond.wp_osWakeEp`). A program instantiates it with its names and `rfl`/`simp` proofs of the
equations (`Proofs/Threadsync/Futex.lean`, `Proofs/Threadsync/MutexCases.lean`). macOS's
`DarwinImpl.wake` (a loop over `__ulock_wake`) is not this code.
-/

namespace Zig
namespace Full

open Conc Proto

namespace LinuxWakeCode

variable {Tgt σ E Er : Type}

/-- `LinuxImpl.wake` in normal form: the count `@min(c, maxInt(i32))` and its two casts, the OS
call `futex_3arg(p, op, count)`, `errnoFromSyscall` of its result, std's `switch` on the errno
(`SUCCESS`, `INVAL`, `FAULT`: `mid`; else `unreachable`), then `k`, the generated match after the
`switch`; `fin` is the one on the function's exit. -/
def implOf [Inhabited σ] [BEq Er] (op : BitVec 32) (errno : BitVec 64 → Result Er)
    (success inval fault : Er) (mid : E) (k : E → CM Tgt σ E) (fin : E → ConcM Tgt Unit)
    (p : Ptr) (c : BitVec 32) : ConcM Tgt Unit := do
  let e ← StateT.run' ((do
      let w ← Zig.intCast false false 31 (Zig.min false (2147483647 : BitVec 32) c) (safe := false)
      let w' ← Zig.intCast false false 32 w (safe := false)
      let r ← callC (Os.Linux.futex_3arg p op w')
      let x ← callRC (errno r)
      let y ← ((if x == success then pure mid
        else if x == inval then pure mid
        else if x == fault then pure mid
        else throw .unreachable) : CM Tgt σ E)
      k y) : CM Tgt σ E) default
  fin e

/-- `Thread.Futex.wake` in normal form: nothing for `c = 0`, else `LinuxImpl.wake` (`impl`); `fin`
is the generated match on the function's exit. -/
def wakeOf [Inhabited σ] (impl : Ptr → BitVec 32 → ConcM Tgt Unit) (ret : E)
    (fin : E → ConcM Tgt Unit) (p : Ptr) (c : BitVec 32) : ConcM Tgt Unit := do
  let e ← StateT.run' ((if c == (0 : BitVec 32) then pure ret else do
      let _ ← callC (impl p c)
      pure ret) : CM Tgt σ E) default
  fin e

end LinuxWakeCode

/-- `Thread.Futex.wake`'s Linux code in a program's generated code (module doc). -/
structure LinuxWakeCode (Tgt : Type) where
  /-- `os.linux.E` with the values std's `switch` names, and `errnoFromSyscall`: a result that is
  not negative as an `isize` is `SUCCESS`. -/
  Er : Type
  [beq : BEq Er]
  success : Er
  inval : Er
  fault : Er
  success_beq : (success == success) = true := by decide
  errno : BitVec 64 → Result Er
  errno_ok : ∀ x, Zig.lt true x (0 : BitVec 64) = false → errno x = pure success
  /-- The `FUTEX_OP` std passes: `WAKE | PRIVATE`. -/
  op : BitVec 32
  op_eq : op = Os.Linux.FUTEX_WAKE ||| Os.Linux.FUTEX_PRIVATE := by decide
  /-- `LinuxImpl.wake`: its locals and exits (the end of the `switch`, the return), the generated
  matches after the `switch` and on the function's exit. -/
  σi : Type
  [inhi : Inhabited σi]
  Ei : Type
  imid : Ei
  iret : Ei
  ik : Ei → CM Tgt σi Ei
  ik_mid : ik imid = pure iret := by rfl
  ifin : Ei → ConcM Tgt Unit
  ifin_ret : ifin iret = pure () := by rfl
  impl : Ptr → BitVec 32 → ConcM Tgt Unit
  impl_eq : ∀ p c, impl p c = LinuxWakeCode.implOf op errno success inval fault imid ik ifin p c
  /-- `Thread.Futex.wake`: its locals and exit, the generated match on the function's exit. -/
  σ : Type
  [inh : Inhabited σ]
  E : Type
  ret : E
  fin : E → ConcM Tgt Unit
  fin_ret : fin ret = pure () := by rfl
  wake : Ptr → BitVec 32 → ConcM Tgt Unit
  wake_eq : ∀ p c, wake p c = LinuxWakeCode.wakeOf (σ := σ) impl ret fin p c

namespace LinuxWakeCode

attribute [instance] LinuxWakeCode.beq LinuxWakeCode.inhi LinuxWakeCode.inh

-- Unification must not unfold `WP` into the program (as in `ZigLean/Sep/Full/IoMutex.lean`).
attribute [local irreducible] Proto.WP

/-- A count of woken threads within the kernel's `int` is not negative as an `isize`. -/
theorem lt_count {j : Nat} (hj : j ≤ 2 ^ 31 - 1) :
    Zig.lt true (BitVec.ofNat 64 j) (0 : BitVec 64) = false := by
  have hn : (BitVec.ofNat 64 j).toNat = j := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hi : (BitVec.ofNat 64 j).toInt = (j : Int) := by
    rw [BitVec.toInt_eq_toNat_of_lt (by rw [hn]; omega), hn]
  show (BitVec.ofNat 64 j).slt 0 = false
  rw [BitVec.slt, hi]
  exact decide_eq_false (by show ¬ ((j : Int) < (0 : BitVec 64).toInt); simp)

/-- `@min(max_waiters, maxInt(i32))` as a number. -/
theorem min_toNat (c : BitVec 32) :
    (Zig.min false (2147483647 : BitVec 32) c).toNat = Min.min c.toNat (2 ^ 31 - 1) := by
  have h2 : (2147483647 : BitVec 32).toNat = 2147483647 := rfl
  show (if (2147483647 : BitVec 32).ule c = true then (2147483647 : BitVec 32) else c).toNat = _
  by_cases hle : (2147483647 : BitVec 32).ule c = true
  · have hn : (2147483647 : BitVec 32).toNat ≤ c.toNat := by simpa [BitVec.ule] using hle
    simp only [hle, ↓reduceIte]; rw [h2] at hn ⊢; omega
  · have hn : ¬ (2147483647 : BitVec 32).toNat ≤ c.toNat := by simpa [BitVec.ule] using hle
    simp only [hle, Bool.false_eq_true, ↓reduceIte]; rw [h2] at hn; omega

variable {Tgt : Type} (K : LinuxWakeCode Tgt) {γ : Type} {P : Proto Tgt γ}

/-- **`Thread.Futex.wake(p, c)`** (Linux, `c ≠ 0`) at a live word `p`: the OS wake of up to
`wakeLimit v` waiters at `p`'s private key, where `v = min(c, maxInt(i32))`; it returns after a
wake of `j ≤ 2^31 − 1` threads. -/
theorem wake_wp (hcost : P.cost = none) {t : ThreadId} {G : ThreadId → γ} {m : Mem} {n : Nat}
    {p : Ptr} {c : BitVec 32} (hc : c ≠ 0) (hword : m.wordAt p = true)
    {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ v : BitVec 32, v.toNat = Min.min c.toNat (2 ^ 31 - 1) →
      P.WP t (Os.futexWake p false (some (Os.Linux.wakeLimit v)) false : ConcM Tgt (Option Nat))
        (fun r G' m' d' => ∃ j, r = some j ∧ j ≤ 2 ^ 31 - 1 ∧ Q () G' m' d') G m n) :
    P.WP t (K.wake p c) Q G m n := by
  have hc' : (c == (0 : BitVec 32)) = false := beq_false_of_ne hc
  have hM := min_toNat c
  generalize hMe : Zig.min false (2147483647 : BitVec 32) c = M at hM
  -- the two casts of the count (`u32` to `u31` to `u32`) keep its value
  have h31 : Zig.intCast false false 31 M false = pure (BitVec.ofNat 31 M.toNat) :=
    Zig.intCast_unsigned_of_lt (by rw [hM]; omega)
  have hv : ((BitVec.ofNat 31 M.toNat).setWidth 32).toNat = Min.min c.toNat (2 ^ 31 - 1) := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hM]; omega
  have hcast1 : ∀ {Q' : BitVec 31 → (ThreadId → γ) → Mem → Nat → Prop} {G' : ThreadId → γ}
      {m' : Mem} {n' : Nat}, Q' (BitVec.ofNat 31 M.toNat) G' m' n' →
      P.WP t (ConcM.liftMem (StateT.lift (Zig.intCast false false 31 M false)) :
        ConcM Tgt (BitVec 31)) Q' G' m' n' :=
    fun hq => WP.liftMem_pure (by rw [h31]; rfl) rfl hq
  have hcast2 : ∀ {Q' : BitVec 32 → (ThreadId → γ) → Mem → Nat → Prop} {G' : ThreadId → γ}
      {m' : Mem} {n' : Nat}, Q' ((BitVec.ofNat 31 M.toNat).setWidth 32) G' m' n' →
      P.WP t (ConcM.liftMem (StateT.lift
        (Zig.intCast false false 32 (BitVec.ofNat 31 M.toNat) false)) :
        ConcM Tgt (BitVec 32)) Q' G' m' n' :=
    fun hq => WP.liftMem_pure
      (by rw [Zig.intCast_unsigned_widen _ 32 (by decide)]; rfl) rfl hq
  have herrno : ∀ {j : Nat}
      {Q' : K.Er → (ThreadId → γ) → Mem → Nat → Prop} {G' : ThreadId → γ}
      {m' : Mem} {n' : Nat}, j ≤ 2 ^ 31 - 1 → Q' K.success G' m' n' →
      P.WP t (ConcM.liftMem (StateT.lift (K.errno (BitVec.ofNat 64 j))) :
        ConcM Tgt K.Er) Q' G' m' n' :=
    fun hj hq => WP.liftMem_pure (by rw [K.errno_ok _ (lt_count hj)]; rfl) rfl hq
  have h' := h _ hv
  subst hMe
  rw [K.wake_eq, wakeOf, K.impl_eq, implOf, K.op_eq]
  fsym [h', hcast1, hcast2, herrno, hc', K.success_beq, K.ik_mid, K.ifin_ret, K.fin_ret]
  -- the woken count `(some j).getD 0` is `j`
  assumption

end LinuxWakeCode

end Full
end Zig
