import ZigLean.Sep.Full.OsFutex
import ZigLean.Sep.Full.AutoWP

/-!
# `Thread.Futex.wake` on Linux, once for every program

`Thread.Futex.wake` with its `LinuxImpl.wake` (the x86_64 and aarch64 Linux translations) is
the contract `LinuxWakeCode Tgt`: the two functions with their equations to the programs the
contract states (`wakeOf`, `implOf`), and the facts of the program's `errnoFromSyscall` the code
needs (`errno_ok`). `implOf` fixes what every version's code does: the OS call
`futex_3arg(p, WAKE | PRIVATE, count c)` with `count c = min(c, 2^31 − 1)`, std's `switch` on
the errno and nothing else; it names no local, exit or block of a translation. The versions'
translations differ in exactly those (0.15.2 clamps with `@min` and two casts and packs a
`FUTEX_OP`; 0.14.1 with `math.cast(i32, c) orelse maxInt(i32)` and passes the literal `129`), so
each program proves the equations over its own code; the rewrites of both clamps to `count` are
here (`min_count`, …, `count_of_gt`, …).

`wake_wp` reduces a call of `wake(p, c)` (`c ≠ 0`) at a live word to the OS wake
(`Os.futexWake`, premise OSF-02), for every protocol: `futex_3arg(ptr, WAKE | PRIVATE,
count c)` wakes at most `min(c, 2^31 − 1)` threads, and the count the kernel returns is not an
errno, so std's `else => unreachable` is not reached. A caller then takes the step with the rule
of its primitive at the OS wake (`FLock.wp_osWake`, `FEvent.wp_osWake`, `FCond.wp_osWakeEp`). A
program instantiates the contract with its `os.linux.E` and the equations over its code
(`Proofs/Threadsync/Futex.lean`, `Proofs/Threadsync/MutexCases.lean`). macOS's
`DarwinImpl.wake` (a loop over `__ulock_wake`) is not this code.
-/

namespace Zig
namespace Full

open Conc Proto

namespace LinuxWakeCode

variable {Tgt Er : Type}

/-- The count std's Linux wake passes to the kernel: `min(c, maxInt(i32))` (0.15.2:
`@min(c, maxInt(i32))` and two casts; 0.14.1: `math.cast(i32, c) orelse maxInt(i32)`). -/
def count (c : BitVec 32) : BitVec 32 := BitVec.ofNat 32 (Min.min c.toNat (2 ^ 31 - 1))

/-- `LinuxImpl.wake` as the contract states it: the OS call `futex_3arg(p, WAKE | PRIVATE,
count c)`, `errnoFromSyscall` of its result and std's `switch` on the errno (`SUCCESS`, `INVAL`,
`FAULT` return; any other errno is `unreachable`). No locals and no exits of a translation. -/
def implOf [BEq Er] (errno : BitVec 64 → Result Er) (success inval fault : Er) (p : Ptr)
    (c : BitVec 32) : ConcM Tgt Unit := do
  let r ← Os.Linux.futex_3arg p (Os.Linux.FUTEX_WAKE ||| Os.Linux.FUTEX_PRIVATE) (count c)
  let x ← ConcM.liftMem (StateT.lift (errno r))
  if x == success then pure ()
  else if x == inval then pure ()
  else if x == fault then pure ()
  else throw .unreachable

/-- `Thread.Futex.wake` as the contract states it: nothing for `c = 0`, else `LinuxImpl.wake`
(`impl`). -/
def wakeOf (impl : Ptr → BitVec 32 → ConcM Tgt Unit) (p : Ptr) (c : BitVec 32) :
    ConcM Tgt Unit :=
  if c == (0 : BitVec 32) then pure () else impl p c

end LinuxWakeCode

/-- `Thread.Futex.wake`'s Linux code in a program's generated code (module doc): what every
version's translation of it must be, up to the program's `os.linux.E` and `errnoFromSyscall`.
The equations are between programs, so a translation's locals, exits, block numbering, the way it
clamps the count and the way it spells the futex op are its own: `impl_eq` and `wake_eq` are
proved over its code (`Proofs/Threadsync/Futex.lean`, `wakeCode_eqs`). -/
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
  /-- `LinuxImpl.wake`: the futex op `WAKE | PRIVATE` (`129`) with the count `count c`. -/
  impl : Ptr → BitVec 32 → ConcM Tgt Unit
  impl_eq : ∀ p c, impl p c = LinuxWakeCode.implOf errno success inval fault p c
  /-- `Thread.Futex.wake`. -/
  wake : Ptr → BitVec 32 → ConcM Tgt Unit
  wake_eq : ∀ p c, wake p c = LinuxWakeCode.wakeOf impl p c

namespace LinuxWakeCode

attribute [instance] LinuxWakeCode.beq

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

theorem count_toNat (c : BitVec 32) : (count c).toNat = Min.min c.toNat (2 ^ 31 - 1) := by
  rw [count, BitVec.toNat_ofNat]; omega

/-! The clamps of std's versions, as `count`: the rewrites an instance's `impl_eq` takes over every
translation (`Threadsync.Futex.linuxWake`, `Proofs/Threadsync/Futex.lean`). -/

/-- `@min(c, maxInt(i32))` (0.15.2) is `count c`. -/
theorem min_count (c : BitVec 32) : Zig.min false (2147483647 : BitVec 32) c = count c := by
  have h2 : (2147483647 : BitVec 32).toNat = 2147483647 := rfl
  apply BitVec.eq_of_toNat_eq
  rw [count_toNat]
  show (if (2147483647 : BitVec 32).ule c = true then (2147483647 : BitVec 32) else c).toNat = _
  by_cases hle : (2147483647 : BitVec 32).ule c = true
  · have hn : (2147483647 : BitVec 32).toNat ≤ c.toNat := by simpa [BitVec.ule] using hle
    simp only [hle, ↓reduceIte]; rw [h2] at hn ⊢; omega
  · have hn : ¬ (2147483647 : BitVec 32).toNat ≤ c.toNat := by simpa [BitVec.ule] using hle
    simp only [hle, Bool.false_eq_true, ↓reduceIte]; rw [h2] at hn; omega

/-- The narrowing to `u31` of 0.15.2's clamped count keeps it. -/
theorem intCast31_count (c : BitVec 32) (safe : Bool) :
    Zig.intCast false false 31 (count c) safe = pure ((count c).setWidth 31) := by
  rw [Zig.intCast_unsigned_of_lt (by rw [count_toNat]; omega), BitVec.ofNat_toNat]

/-- The widening back to `u32` is `count c` again. -/
theorem setWidth_count (c : BitVec 32) : ((count c).setWidth 31).setWidth 32 = count c := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, count_toNat]; omega

/-- `math.cast(i32, c) orelse maxInt(i32)` (0.14.1) with `c > maxInt(i32)`: `maxInt(i32)`. -/
theorem count_of_gt {c : BitVec 32} (h : Zig.gt false c (2147483647 : BitVec 32) = true) :
    count c = (2147483647 : BitVec 32) := by
  have hn : 2147483647 < c.toNat := by
    simpa [Zig.gt, Zig.lt, BitVec.ult] using h
  apply BitVec.eq_of_toNat_eq
  rw [count_toNat]; show _ = 2147483647; omega

/-- `math.cast(i32, c)` (0.14.1) with `c ≤ maxInt(i32)`: `c`. -/
theorem count_of_not_gt {c : BitVec 32} (h : Zig.gt false c (2147483647 : BitVec 32) = false) :
    count c = c := by
  have hn : c.toNat ≤ 2147483647 := by
    simpa [Zig.gt, Zig.lt, BitVec.ult] using h
  apply BitVec.eq_of_toNat_eq
  rw [count_toNat]; omega

/-- A generated function's pure `Result` step in a concurrent function is no step. -/
theorem lift_pure {σ α : Type} (x : α) : (monadLift (pure x : Result α) : CM Tgt σ α) = pure x :=
  rfl

/-- The cast of `math.cast(i32, c)` (0.14.1) of a `c ≤ maxInt(i32)` keeps it. -/
theorem intCastSigned_of_not_gt {c : BitVec 32} {safe : Bool}
    (h : Zig.gt false c (2147483647 : BitVec 32) = false) :
    Zig.intCast false true 32 c safe = pure c := by
  have hn : c.toNat ≤ 2147483647 := by
    simpa [Zig.gt, Zig.lt, BitVec.ult] using h
  have h1 : Zig.intLo true 32 ≤ Zig.val false c ∧ Zig.val false c ≤ Zig.intHi true 32 := by
    simp only [Zig.intLo, Zig.intHi, Zig.val, Bool.false_eq_true, ↓reduceIte]; omega
  unfold Zig.intCast
  rw [if_pos h1]
  simp only [Zig.val, Bool.false_eq_true, ↓reduceIte, BitVec.ofInt_natCast, BitVec.ofNat_toNat,
    BitVec.setWidth_eq]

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
  have herrno : ∀ {j : Nat}
      {Q' : K.Er → (ThreadId → γ) → Mem → Nat → Prop} {G' : ThreadId → γ}
      {m' : Mem} {n' : Nat}, j ≤ 2 ^ 31 - 1 → Q' K.success G' m' n' →
      P.WP t (ConcM.liftMem (StateT.lift (K.errno (BitVec.ofNat 64 j))) :
        ConcM Tgt K.Er) Q' G' m' n' :=
    fun hj hq => WP.liftMem_pure (by rw [K.errno_ok _ (lt_count hj)]; rfl) rfl hq
  have h' := h _ (count_toNat c)
  rw [K.wake_eq, wakeOf, hc', if_neg Bool.false_ne_true, K.impl_eq, implOf]
  fsym [h', herrno, K.success_beq]
  -- the woken count `(some j).getD 0` is `j`
  assumption

end LinuxWakeCode

end Full
end Zig
