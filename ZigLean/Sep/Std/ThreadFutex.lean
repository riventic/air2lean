import ZigLean.Sep.Os.OsFutexTimed

/-!
# `Thread.Futex.wake` on Linux and macOS, once for every program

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
errno, so std's `switch` returns at `SUCCESS`. A caller then takes the step with the rule
of its primitive at the OS wake (`FLock.wp_osWake`, `FEvent.wp_osWake`, `FCond.wp_osWakeEp`). A
program instantiates the contract with its `os.linux.E` and the equations over its code
(`Proofs/Threadsync/Futex.lean`, `Proofs/Threadsync/MutexCases.lean`).

`DarwinWakeCode` is the same for macOS's `DarwinImpl.wake`, a loop over `__ulock_wake`: the
loop's body (`bodyOf`: the tick, `__ulock_wake(op, p, 0)` and std's `switch` on the negated
code), its set-up (`implOf`: the `UL` request, `COMPARE_AND_WAIT | NO_ERRNO` with `WAKE_ALL` for
`c > 1`) and `Thread.Futex.wake` (`LinuxWakeCode.wakeOf`, which names no OS). A translation's
locals, exits, `c.darwin.E` and `c.darwin.UL` are fields. Its `wake_wp` walks the loop once for
every program, with the caller's steps at an invariant of the wake's place (the tick, the oracle
stop of `__ulock_wake`, the OS wake), repeating after a spurious `EINTR`.

`ThreadFutexCode` (every OS) is the futex code each `Thread.*` primitive of a program calls: its
`Thread.Futex.wake`, `debug.assert`, and `Thread.Futex.Deadline`'s `init` (`dl0`) and `wait`
(`dwaitOf`); `ThreadCondCode` and `ThreadEventCode` extend it.
-/

namespace Zig

open Conc Proto

namespace LinuxWakeCode

variable {Tgt Er : Type}

/-- The count std's Linux wake passes to the kernel: `min(c, maxInt(i32))` (0.15.2:
`@min(c, maxInt(i32))` and two casts; 0.14.1: `math.cast(i32, c) orelse maxInt(i32)`). -/
def count (c : BitVec 32) : BitVec 32 := BitVec.ofNat 32 (Min.min c.toNat (2 ^ 31 - 1))

/-- `LinuxImpl.wake` as the contract states it: the OS call `futex_3arg(p, WAKE | PRIVATE,
count c)`, `errnoFromSyscall` of its result and std's `switch` on the errno (`sw`). No locals and
no exits of a translation. -/
def implOf (errno : BitVec 64 → Result Er) (sw : Er → ConcM Tgt Unit) (p : Ptr)
    (c : BitVec 32) : ConcM Tgt Unit := do
  let r ← Os.Linux.futex_3arg p (Os.Linux.FUTEX_WAKE ||| Os.Linux.FUTEX_PRIVATE) (count c)
  let x ← ConcM.liftMem (StateT.lift (errno r))
  sw x

/-- `Thread.Futex.wake` as the contract states it: nothing for `c = 0`, else the OS's wake
(`impl`: `LinuxImpl.wake` here, `DarwinImpl.wake` in `DarwinWakeCode`). -/
def wakeOf (impl : Ptr → BitVec 32 → ConcM Tgt Unit) (p : Ptr) (c : BitVec 32) :
    ConcM Tgt Unit :=
  if c == (0 : BitVec 32) then pure () else impl p c

end LinuxWakeCode

/-- `Thread.Futex.wake`'s Linux code in a program's generated code (module doc): what every
version's translation of it must be, up to the program's `os.linux.E` and `errnoFromSyscall`.
The equations are between programs, so a translation's locals, exits, block numbering, the way it
clamps the count and the way it spells the futex op are its own: `impl_eq` and `wake_eq` are
proved over its code (`Threadsync.Futex.wakeCode`, `Proofs/Threadsync/Futex.lean`). -/
structure LinuxWakeCode (Tgt : Type) where
  /-- `os.linux.E`, std's `switch` on it (it returns at `SUCCESS`; the other errnos, `unreachable`
  in `Thread.Futex` and a reported OS bug in `Io.Threaded`, are the code's own: no wake at a live
  word returns them) and `errnoFromSyscall`: a result that is not negative as an `isize` is
  `SUCCESS`. -/
  Er : Type
  success : Er
  sw : Er → ConcM Tgt Unit
  sw_success : sw success = pure () := by rfl
  errno : BitVec 64 → Result Er
  errno_ok : ∀ x, Zig.lt true x (0 : BitVec 64) = false → errno x = pure success
  /-- `LinuxImpl.wake`: the futex op `WAKE | PRIVATE` (`129`) with the count `count c`. -/
  impl : Ptr → BitVec 32 → ConcM Tgt Unit
  impl_eq : ∀ p c, c ≠ 0 → impl p c = LinuxWakeCode.implOf errno sw p c
  /-- `Thread.Futex.wake`. -/
  wake : Ptr → BitVec 32 → ConcM Tgt Unit
  wake_eq : ∀ p c, wake p c = LinuxWakeCode.wakeOf impl p c

namespace LinuxWakeCode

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

/-- `count c` as a number. -/
theorem count_toNat (c : BitVec 32) : (count c).toNat = Min.min c.toNat (2 ^ 31 - 1) := by
  rw [count, BitVec.toNat_ofNat]; omega

/-! The clamps of std's versions, as `count`: the rewrites an instance's `impl_eq` takes over every
translation (`Threadsync.Futex.wakeCode`, `Proofs/Threadsync/Futex.lean`). -/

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
  rw [K.wake_eq, wakeOf, hc', if_neg Bool.false_ne_true, K.impl_eq _ _ hc, implOf]
  fsym [h', herrno, K.sw_success]
  -- the woken count `(some j).getD 0` is `j`
  assumption

end LinuxWakeCode

namespace LinuxWaitCode

variable {Tgt Er : Type}

/-- `LinuxImpl.wait(p, e, null)` as the contract states it: the `timespec` std declares on the
stack (`var ts: linux.timespec = undefined`, pushed also for a null timeout), the OS call
`futex_4arg(p, WAIT | PRIVATE, e, null)`, `errnoFromSyscall` of its result and std's `switch`:
`SUCCESS`, `INTR` and `AGAIN` free the block and return; the other errnos go to `rest` (the
timeout's `TIMEDOUT`, `INVAL`, `FAULT`, `unreachable`), which an untimed wait at a live word never
reaches. No locals and no exits of a translation. `rest` takes every value bound before it (the
block, the store's unit, the OS result, the errno): a translation's arms may mention them through
its locals, and with all of them `rest` is a pattern the instance's equation finds by
unification. -/
def implOf [BEq Er] (errno : BitVec 64 → Result Er) (success intr again : Er)
    (rest : Ptr → Unit → BitVec 64 → Er → ConcM Tgt (Except ErrName Unit)) (p : Ptr)
    (e : BitVec 32) : ConcM Tgt (Except ErrName Unit) := do
  let s ← ConcM.liftMem (allocStack 16 8)
  let u ← ConcM.liftMem (storeBytes s 8 (Array.replicate 16 Byte.undef))
  let r ← Os.Linux.futex_4arg p (Os.Linux.FUTEX_WAIT ||| Os.Linux.FUTEX_PRIVATE) e none
  let x ← ConcM.liftMem (StateT.lift (errno r))
  if x == success then do ConcM.liftMem (free s); pure (.ok ())
  else if x == intr then do ConcM.liftMem (free s); pure (.ok ())
  else if x == again then do ConcM.liftMem (free s); pure (.ok ())
  else rest s u r x

/-- The store of a timeout of `d` nanoseconds in the `timespec` block at `s`; none without a timeout. -/
def setTime : Option (BitVec 64) → Ptr → ConcM Tgt Unit
  | none, _ => pure ()
  | some d, s => ConcM.liftMem (storeBytes s 8 (timespecOf d))

/-- `LinuxImpl.wait(p, e, ns)` inside a syscall that a cancelation request can end (`Io.Threaded`'s
`Syscall`), for every timeout `ns` in nanoseconds or none: the `timespec` block has the timeout and the
OS call gets it (`setTime`); `start` registers the thread, or gives an error, with which the wait
returns; `finish` takes the registration back after the OS call. -/
def sysOf [BEq Er] {Sc : Type} (start : ConcM Tgt (Except ErrName Sc)) (finish : Sc → ConcM Tgt Unit)
    (errno : BitVec 64 → Result Er) (success intr again : Er)
    (rest : Ptr → Unit → Sc → BitVec 64 → Er → ConcM Tgt (Except ErrName Unit))
    (ns : Option (BitVec 64)) (p : Ptr) (e : BitVec 32) : ConcM Tgt (Except ErrName Unit) := do
  let s ← ConcM.liftMem (allocStack 16 8)
  let u ← ConcM.liftMem (storeBytes s 8 (Array.replicate 16 Byte.undef))
  setTime ns s
  match ← start with
  | .error er => do ConcM.liftMem (free s); pure (.error er)
  | .ok c => do
    let r ← Os.Linux.futex_4arg p (Os.Linux.FUTEX_WAIT ||| Os.Linux.FUTEX_PRIVATE) e
      (ns.map fun _ => s)
    finish c
    let x ← ConcM.liftMem (StateT.lift (errno r))
    if x == success then do ConcM.liftMem (free s); pure (.ok ())
    else if x == intr then do ConcM.liftMem (free s); pure (.ok ())
    else if x == again then do ConcM.liftMem (free s); pure (.ok ())
    else rest s u c r x

/-- std's `switch` returns at the errno of a timeout, `TIMEDOUT`: `rest` frees the block and gives `ok`
(`Io.Threaded`'s wait does not tell its caller why it ended). -/
def TimedOutOk [BEq Er] {Sc : Type} (errno : BitVec 64 → Result Er) (success intr again : Er)
    (rest : Ptr → Unit → Sc → BitVec 64 → Er → ConcM Tgt (Except ErrName Unit)) : Prop :=
  ∃ x, errno (Os.Linux.waitCode .timedOut) = pure x ∧ (x == success) = false ∧
    (x == intr) = false ∧ (x == again) = false ∧ ∀ s c,
      rest s () c (Os.Linux.waitCode .timedOut) x = do ConcM.liftMem (free s); pure (.ok ())

/-- The wait without a timeout and outside a syscall registration. -/
theorem implOf_eq [BEq Er] {errno : BitVec 64 → Result Er} {success intr again : Er}
    {rest : Ptr → Unit → BitVec 64 → Er → ConcM Tgt (Except ErrName Unit)} {p : Ptr} {e : BitVec 32} :
    implOf errno success intr again rest p e = sysOf (pure (.ok ())) (fun _ => pure ()) errno success
      intr again (fun s u _ => rest s u) none p e := by
  simp only [implOf, sysOf, setTime, pure_bind, Option.map_none]

/-- `Thread.Futex.wait(p, e)` as the contract states it: the OS's wait with no timeout (`impl`:
`LinuxImpl.wait` here, `DarwinImpl.wait` in `DarwinWaitCode`); its result's payload is `kok`'s
(0.15.2 returns, 0.14.1 unwraps it) and its error (`Timeout`, which no untimed wait returns)
`kerr`'s. -/
def waitOf (impl : Ptr → BitVec 32 → Option (BitVec 64) → ConcM Tgt (Except ErrName Unit))
    (kok kerr : Except ErrName Unit → ConcM Tgt Unit) (p : Ptr) (e : BitVec 32) :
    ConcM Tgt Unit := do
  let x ← impl p e none
  if Zig.isNonErr x then kok x else kerr x

end LinuxWaitCode

/-- `Thread.Futex.wait`'s Linux code in a program's generated code: what every version's
translation of it must be, up to the program's `os.linux.E` and `errnoFromSyscall` (as
`LinuxWakeCode`). The errnos past `AGAIN` (`rest`) and the error branch of `Thread.Futex.wait`
(`kerr`) are the translation's own: no untimed wait reaches them. -/
structure LinuxWaitCode (Tgt : Type) where
  /-- `os.linux.E` with the values std's `switch` names first, and `errnoFromSyscall` at the
  three return codes of an untimed wait (`Os.Linux.waitCode`). -/
  Er : Type
  [beq : BEq Er]
  success : Er
  intr : Er
  again : Er
  success_beq : (success == success) = true := by decide
  intr_beq : (intr == intr) = true := by decide
  again_beq : (again == again) = true := by decide
  intr_success : (intr == success) = false := by decide
  again_success : (again == success) = false := by decide
  again_intr : (again == intr) = false := by decide
  errno : BitVec 64 → Result Er
  errno_woken : errno (Os.Linux.waitCode .woken) = pure success
  errno_mismatch : errno (Os.Linux.waitCode .mismatch) = pure again
  errno_interrupted : errno (Os.Linux.waitCode .interrupted) = pure intr
  /-- `LinuxImpl.wait`. -/
  impl : Ptr → BitVec 32 → Option (BitVec 64) → ConcM Tgt (Except ErrName Unit)
  impl_eq : ∃ rest, ∀ p e, impl p e none = LinuxWaitCode.implOf errno success intr again rest p e
  /-- `Thread.Futex.wait`. -/
  wait : Ptr → BitVec 32 → ConcM Tgt Unit
  wait_eq : ∃ kok kerr, (∀ p e, wait p e = LinuxWaitCode.waitOf impl kok kerr p e) ∧
    kok (.ok ()) = pure ()

namespace LinuxWaitCode

attribute [instance] LinuxWaitCode.beq

variable {Tgt : Type} (K : LinuxWaitCode Tgt) {γ : Type} {P : Proto Tgt γ}

/-- **The kernel's futex wait for every timeout** (`futex_4arg`, premise OSF-01) at a live word: with a
timeout the kernel reads the `timespec` at `s`, a step of the caller that finds it valid (`hread`);
then the OS wait, timed where there is a timeout. -/
theorem futexCall_wp {t : ThreadId} {ns : Option (BitVec 64)} {s p : Ptr} {e : BitVec 32}
    (J : (ThreadId → γ) → Mem → Nat → Prop) (hword : ∀ {G m n}, J G m n → m.wordAt p = true)
    (hread : ns.isSome = true → ∀ {G m n} {Q : Option Nat → (ThreadId → γ) → Mem → Nat → Prop},
      J G m n → (∀ v G' m' n', v.isSome = true → J G' m' n' → Q v G' m' n') →
      P.WP t (ConcM.liftMem (Os.readTimespec s) : ConcM Tgt (Option Nat)) Q G m n)
    {G : ThreadId → γ} {m : Mem} {n : Nat} {Q : BitVec 64 → (ThreadId → γ) → Mem → Nat → Prop}
    (hJ : J G m n) (h : ∀ {G m n}, J G m n →
      P.WP t (Os.futexWait p e ns.isSome false : ConcM Tgt Os.WaitResult)
        (fun w => Q (Os.Linux.waitCode w)) G m n) :
    P.WP t (Os.Linux.futex_4arg p (Os.Linux.FUTEX_WAIT ||| Os.Linux.FUTEX_PRIVATE) e
      (ns.map fun _ => s) : ConcM Tgt (BitVec 64)) Q G m n := by
  have hop : decide (Os.Linux.FUTEX_WAIT ||| Os.Linux.FUTEX_PRIVATE = Os.Linux.FUTEX_WAIT) =
      false := by decide
  cases ns with
  | none =>
    refine WP.futex_4arg_of_aligned (.inr rfl) (hword hJ) (fun h => absurd h (by decide)) ?_
    rw [hop]; exact h hJ
  | some d =>
    refine WP.futex_4arg_timed (.inr rfl) (hread rfl hJ fun v G' m' n' hv hJ' =>
      ⟨fun hn => by simp [hn] at hv, fun _ => ⟨hword hJ', fun h => absurd h (by decide), ?_⟩⟩)
    rw [hop]; exact h hJ'

/-- **The Linux wait inside a syscall registration, for every timeout** (`sysOf`) and every protocol,
with the caller's steps as hooks: those of `wait_wp`, the store of the timeout in the block from
`B₀ s` to `B₁ s` (`htime`), the `start` of the registration from `B₁ s` to `C c s` or with an error to
`B₂` (`hstart`), the kernel's read of the timeout (`hread`), and the registration's `finish` from
`C' c s` (`hfinish`). A wait without a timeout does not time out; one with a timeout returns then
(`hto`). It returns `v` at `A' v`: `ok`, or the error of `start`. -/
theorem sys_wp {Sc : Type} {start : ConcM Tgt (Except ErrName Sc)} {finish : Sc → ConcM Tgt Unit}
    {rest : Ptr → Unit → Sc → BitVec 64 → K.Er → ConcM Tgt (Except ErrName Unit)}
    {ns : Option (BitVec 64)}
    (hto : ns.isSome = true → TimedOutOk K.errno K.success K.intr K.again rest)
    {t : ThreadId} {p : Ptr} {e : BitVec 32}
    (A : (ThreadId → γ) → Mem → Nat → Prop)
    (A' : Except ErrName Unit → (ThreadId → γ) → Mem → Nat → Prop)
    (B₀ B₁ : Ptr → (ThreadId → γ) → Mem → Nat → Prop)
    (C C' : Sc → Ptr → (ThreadId → γ) → Mem → Nat → Prop)
    (B₂ : Except ErrName Unit → Ptr → (ThreadId → γ) → Mem → Nat → Prop)
    (halloc : ∀ {G m n} {Q : Ptr → (ThreadId → γ) → Mem → Nat → Prop}, A G m n →
      (∀ s G' m' n', B₀ s G' m' n' → Q s G' m' n') →
      P.WP t (ConcM.liftMem (allocStack 16 8) : ConcM Tgt Ptr) Q G m n)
    (hstore : ∀ {s G m n} {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}, B₀ s G m n →
      (∀ G' m' n', B₀ s G' m' n' → Q () G' m' n') →
      P.WP t (ConcM.liftMem (storeBytes s 8 (Array.replicate 16 Byte.undef)) : ConcM Tgt Unit)
        Q G m n)
    (htime : ∀ {s G m n} {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}, B₀ s G m n →
      (∀ G' m' n', B₁ s G' m' n' → Q () G' m' n') → P.WP t (setTime ns s : ConcM Tgt Unit) Q G m n)
    (hstart : ∀ {s G m n} {Q : Except ErrName Sc → (ThreadId → γ) → Mem → Nat → Prop}, B₁ s G m n →
      (∀ c G' m' n', C c s G' m' n' → Q (.ok c) G' m' n') →
      (∀ er G' m' n', B₂ (.error er) s G' m' n' → Q (.error er) G' m' n') → P.WP t start Q G m n)
    (hword : ∀ {c s G m n}, C c s G m n → m.wordAt p = true)
    (hread : ns.isSome = true → ∀ {c s G m n} {Q : Option Nat → (ThreadId → γ) → Mem → Nat → Prop},
      C c s G m n → (∀ v G' m' n', v.isSome = true → C c s G' m' n' → Q v G' m' n') →
      P.WP t (ConcM.liftMem (Os.readTimespec s) : ConcM Tgt (Option Nat)) Q G m n)
    (hwait : ∀ {c s G m n} {Q : Os.WaitResult → (ThreadId → γ) → Mem → Nat → Prop}, C c s G m n →
      (∀ w G' m' n', (ns.isSome = false → w ≠ .timedOut) → C' c s G' m' n' → Q w G' m' n') →
      P.WP t (Os.futexWait p e ns.isSome false : ConcM Tgt Os.WaitResult) Q G m n)
    (hfinish : ∀ {c s G m n} {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}, C' c s G m n →
      (∀ G' m' n', B₂ (.ok ()) s G' m' n' → Q () G' m' n') → P.WP t (finish c) Q G m n)
    (hfree : ∀ {v s G m n} {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}, B₂ v s G m n →
      (∀ G' m' n', A' v G' m' n' → Q () G' m' n') →
      P.WP t (ConcM.liftMem (free s) : ConcM Tgt Unit) Q G m n)
    {G : ThreadId → γ} {m : Mem} {n : Nat}
    {Q : Except ErrName Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (hA : A G m n) (h : ∀ v G' m' n', A' v G' m' n' → Q v G' m' n') :
    P.WP t (sysOf start finish K.errno K.success K.intr K.again rest ns p e) Q G m n := by
  unfold sysOf
  refine WP.bind (halloc hA fun s G₁ m₁ n₁ hB₁ => ?_)
  refine WP.bind (hstore hB₁ fun G₂ m₂ n₂ hB₂ => ?_)
  refine WP.bind (htime hB₂ fun G₂ m₂ n₂ hB₂ => ?_)
  have hfr : ∀ {v G m n}, B₂ v s G m n → P.WP t (ConcM.liftMem (free s) >>= fun _ =>
      (pure v : ConcM Tgt (Except ErrName Unit))) Q G m n := fun hB =>
    WP.bind (hfree hB fun G₄ m₄ n₄ hA' => WP.pure' (h _ G₄ m₄ n₄ hA'))
  refine WP.bind (hstart hB₂ (fun c G₃ m₃ n₃ hC => ?_) fun er G₃ m₃ n₃ hB => hfr hB)
  refine WP.bind (futexCall_wp (C c s) hword (fun h => hread h) hC fun hC => ?_)
  refine hwait hC fun w G₄ m₄ n₄ hw hC' => WP.bind (hfinish hC' fun G₅ m₅ n₅ hB₅ => ?_)
  -- the result's errno: `SUCCESS`, `AGAIN` or `INTR`; each frees the block and returns
  have hret : ∀ x : K.Er, (x == K.success) = true ∨ (x == K.intr) = true ∨
      (x == K.again) = true → K.errno (Os.Linux.waitCode w) = pure x →
      P.WP t (ConcM.liftMem (StateT.lift (K.errno (Os.Linux.waitCode w))) >>= fun x =>
        if (x == K.success) = true then ConcM.liftMem (free s) >>= fun _ =>
            (pure (.ok ()) : ConcM Tgt (Except ErrName Unit))
          else if (x == K.intr) = true then ConcM.liftMem (free s) >>= fun _ => pure (.ok ())
          else if (x == K.again) = true then ConcM.liftMem (free s) >>= fun _ => pure (.ok ())
          else rest s () c (Os.Linux.waitCode w) x) Q G₅ m₅ n₅ := by
    intro x hx he
    refine WP.bind (WP.liftMem_pure (by rw [he]; rfl) rfl ?_)
    by_cases h1 : (x == K.success) = true
    · simp only [h1, ↓reduceIte]; exact hfr hB₅
    by_cases h2 : (x == K.intr) = true
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]; exact hfr hB₅
    have h3 := (hx.resolve_left h1).resolve_left h2
    simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]; exact hfr hB₅
  cases w with
  | woken => exact hret _ (.inl K.success_beq) K.errno_woken
  | mismatch => exact hret _ (.inr (.inr K.again_beq)) K.errno_mismatch
  | interrupted => exact hret _ (.inr (.inl K.intr_beq)) K.errno_interrupted
  | timedOut =>
    obtain ⟨x, he, h1, h2, h3, hr⟩ := hto (by
      cases h : ns.isSome with
      | true => rfl
      | false => exact absurd rfl (hw h))
    refine WP.bind (WP.liftMem_pure (by rw [he]; rfl) rfl ?_)
    simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, hr]
    exact hfr hB₅

/-- **`Thread.Futex.wait(p, e)`** (Linux), for every protocol, with the caller's steps as
hooks: the push of the `timespec` block from `A` (`halloc`) to `B₁ s`, its undefined store
(`hstore`), the untimed OS wait at the live word `p` (`hword`, `hwait`: premise OSF-01, a result
other than `timedOut`) to `B₂ s`, and the block's `free` (`hfree`) to `A'`. The three return
codes of the wait are `SUCCESS`, `AGAIN` and `INTR`, which std's `switch` returns at, so the wait
returns at `A'`. The hooks are the caller's rules on its own part at its place (a stack block in
the event's or the condition's code: `FEvent.wp_liftPartCur`, `FCond.wp_liftPartCur`) and of its
primitive at the OS wait (`FEvent.wp_osWait`, `FCond.wp_osWaitEp`, `FLock.wp_osWait`). -/
theorem wait_wp {t : ThreadId} {p : Ptr} {e : BitVec 32}
    (A A' : (ThreadId → γ) → Mem → Nat → Prop) (B₁ B₂ : Ptr → (ThreadId → γ) → Mem → Nat → Prop)
    (halloc : ∀ {G m n} {Q : Ptr → (ThreadId → γ) → Mem → Nat → Prop}, A G m n →
      (∀ s G' m' n', B₁ s G' m' n' → Q s G' m' n') →
      P.WP t (ConcM.liftMem (allocStack 16 8) : ConcM Tgt Ptr) Q G m n)
    (hstore : ∀ {s G m n} {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}, B₁ s G m n →
      (∀ G' m' n', B₁ s G' m' n' → Q () G' m' n') →
      P.WP t (ConcM.liftMem (storeBytes s 8 (Array.replicate 16 Byte.undef)) : ConcM Tgt Unit)
        Q G m n)
    (hword : ∀ {s G m n}, B₁ s G m n → m.wordAt p = true)
    (hwait : ∀ {s G m n} {Q : Os.WaitResult → (ThreadId → γ) → Mem → Nat → Prop}, B₁ s G m n →
      (∀ w G' m' n', w ≠ .timedOut → B₂ s G' m' n' → Q w G' m' n') →
      P.WP t (Os.futexWait p e false false : ConcM Tgt Os.WaitResult) Q G m n)
    (hfree : ∀ {s G m n} {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}, B₂ s G m n →
      (∀ G' m' n', A' G' m' n' → Q () G' m' n') →
      P.WP t (ConcM.liftMem (free s) : ConcM Tgt Unit) Q G m n)
    {G : ThreadId → γ} {m : Mem} {n : Nat} {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (hA : A G m n) (h : ∀ G' m' n', A' G' m' n' → Q () G' m' n') :
    P.WP t (K.wait p e) Q G m n := by
  obtain ⟨kok, kerr, hw, hkok⟩ := K.wait_eq
  obtain ⟨rest, hi⟩ := K.impl_eq
  rw [hw, waitOf, hi, implOf_eq]
  refine WP.bind (K.sys_wp (ns := none) (fun h => nomatch h) A (fun v G m n => v = .ok () ∧ A' G m n)
    B₁ B₁ (fun _ => B₁) (fun _ => B₂) (fun v s G m n => v = .ok () ∧ B₂ s G m n) halloc hstore
    (fun hB hk => WP.pure' (hk _ _ _ hB)) (fun hB hk _ => WP.pure' (hk _ _ _ _ hB))
    hword (fun h => nomatch h) (fun hB hk => hwait hB fun w G' m' n' hw => hk w G' m' n' fun _ => hw)
    (fun hB hk => WP.pure' (hk _ _ _ ⟨rfl, hB⟩))
    (fun ⟨hv, hB⟩ hk => hfree hB fun _ _ _ hA' => hk _ _ _ ⟨hv, hA'⟩) hA ?_)
  rintro _ G₁ m₁ n₁ ⟨rfl, hA'⟩
  show P.WP t (kok (.ok ())) Q G₁ m₁ n₁
  rw [hkok]
  exact WP.pure' (h _ _ _ hA')

end LinuxWaitCode

namespace DarwinWaitCode

variable {Tgt Er : Type}

/-- `DarwinImpl.wait(p, e, null)` as the contract states it: `__ulock_wait2(COMPARE_AND_WAIT |
NO_ERRNO, p, e, 0, 0)` (no stack block) and std's `switch` on the negated code (`errOf`: the
program's `c.darwin.E` of it): a code `≥ 0` returns, and so do `EINTR` and `EFAULT`; the other
errnos go to `rest` (the timeout's `TIMEDOUT`, `unreachable`), which an untimed wait never
reaches. `rest` takes every value bound before it, as in `LinuxWaitCode.implOf`. -/
def implOf [BEq Er] (errOf : BitVec 32 → Result Er) (intr fault : Er)
    (rest : BitVec 32 → BitVec 32 → Er → ConcM Tgt (Except ErrName Unit)) (p : Ptr)
    (e : BitVec 32) : ConcM Tgt (Except ErrName Unit) := do
  let r ← Os.Darwin.__ulock_wait2 Os.Darwin.UL_COMPARE_AND_WAIT_NO_ERRNO (some p)
    (e.setWidth 64) 0 0
  if Zig.ge true r (0 : BitVec 32) then pure (.ok ())
  else do
    let c ← ConcM.liftMem (StateT.lift (Zig.sub true (0 : BitVec 32) r))
    let x ← ConcM.liftMem (StateT.lift (errOf c))
    if x == intr then pure (.ok ())
    else if x == fault then pure (.ok ())
    else rest r c x

/-- The timeout that std gives `__ulock_wait2`: `0` is no timeout there, so std waits 1 ns for a
timeout of 0. -/
def timeoutOf : Option (BitVec 64) → BitVec 64
  | none => 0
  | some d => if d == 0 then 1 else d

theorem timeoutOf_some (d : BitVec 64) : timeoutOf (some d) ≠ 0 := by
  unfold timeoutOf
  by_cases h : d = 0
  · subst h; decide
  · show (if (d == 0) = true then 1 else d) ≠ 0
    rw [ite_eq_right (by simpa using h)]; exact h

/-- `DarwinImpl.wait(p, e, ns)` inside a syscall that a cancelation request can end, for every timeout
`ns` in nanoseconds or none (`LinuxWaitCode.sysOf`). -/
def sysOf [BEq Er] {Sc : Type} (start : ConcM Tgt (Except ErrName Sc)) (finish : Sc → ConcM Tgt Unit)
    (errOf : BitVec 32 → Result Er) (intr fault : Er)
    (rest : Sc → BitVec 32 → BitVec 32 → Er → ConcM Tgt (Except ErrName Unit))
    (ns : Option (BitVec 64)) (p : Ptr) (e : BitVec 32) : ConcM Tgt (Except ErrName Unit) := do
  match ← start with
  | .error er => pure (.error er)
  | .ok a => do
    let r ← Os.Darwin.__ulock_wait2 Os.Darwin.UL_COMPARE_AND_WAIT_NO_ERRNO (some p)
      (e.setWidth 64) (timeoutOf ns) 0
    finish a
    if Zig.ge true r (0 : BitVec 32) then pure (.ok ())
    else do
      let c ← ConcM.liftMem (StateT.lift (Zig.sub true (0 : BitVec 32) r))
      let x ← ConcM.liftMem (StateT.lift (errOf c))
      if x == intr then pure (.ok ())
      else if x == fault then pure (.ok ())
      else rest a r c x

/-- std's `switch` returns at the errno of a timeout, `TIMEDOUT` (`LinuxWaitCode.TimedOutOk`). -/
def TimedOutOk [BEq Er] {Sc : Type} (errOf : BitVec 32 → Result Er) (intr fault : Er)
    (rest : Sc → BitVec 32 → BitVec 32 → Er → ConcM Tgt (Except ErrName Unit)) : Prop :=
  ∃ x, errOf (BitVec.ofNat 32 Os.Darwin.E.TIMEDOUT) = pure x ∧ (x == intr) = false ∧
    (x == fault) = false ∧ ∀ a, rest a (Os.negErrno32 Os.Darwin.E.TIMEDOUT)
      (BitVec.ofNat 32 Os.Darwin.E.TIMEDOUT) x = pure (.ok ())

/-- The wait without a timeout and outside a syscall registration. -/
theorem implOf_eq [BEq Er] {errOf : BitVec 32 → Result Er} {intr fault : Er}
    {rest : BitVec 32 → BitVec 32 → Er → ConcM Tgt (Except ErrName Unit)} {p : Ptr} {e : BitVec 32} :
    implOf errOf intr fault rest p e =
      sysOf (pure (.ok ())) (fun _ => pure ()) errOf intr fault (fun _ => rest) none p e := by
  simp only [implOf, sysOf, timeoutOf, pure_bind]

end DarwinWaitCode

/-- `Thread.Futex.wait`'s macOS code in a program's generated code (as `LinuxWaitCode`). -/
structure DarwinWaitCode (Tgt : Type) where
  /-- `c.darwin.E` of a negated code, and the values std's `switch` returns at. -/
  Er : Type
  [beq : BEq Er]
  errOf : BitVec 32 → Result Er
  intr : Er
  fault : Er
  err_intr : errOf 4#32 = pure intr
  err_fault : errOf 14#32 = pure fault
  intr_beq : (intr == intr) = true := by decide
  fault_beq : (fault == fault) = true := by decide
  fault_intr : (fault == intr) = false := by decide
  /-- `DarwinImpl.wait`. -/
  impl : Ptr → BitVec 32 → Option (BitVec 64) → ConcM Tgt (Except ErrName Unit)
  impl_eq : ∃ rest, ∀ p e, impl p e none = DarwinWaitCode.implOf errOf intr fault rest p e
  /-- `Thread.Futex.wait`. -/
  wait : Ptr → BitVec 32 → ConcM Tgt Unit
  wait_eq : ∃ kok kerr, (∀ p e, wait p e = LinuxWaitCode.waitOf impl kok kerr p e) ∧
    kok (.ok ()) = pure ()

namespace DarwinWaitCode

attribute [instance] DarwinWaitCode.beq

/-- A non-negative return code is `≥ 0` as a `c_int`. -/
theorem ge_of_nonneg {s : BitVec 32} (h : 0 ≤ s.toInt) : Zig.ge true s (0 : BitVec 32) = true := by
  simp only [Zig.ge, Zig.le, ↓reduceIte, BitVec.sle, decide_eq_true_eq]
  simpa using h

variable {Tgt : Type} (K : DarwinWaitCode Tgt) {γ : Type} {P : Proto Tgt γ}

/-- **The macOS wait inside a syscall registration, for every timeout** (`sysOf`) and every protocol,
with the caller's steps as hooks: those of `wait_wp`, the `start` of the registration from `A` to
`C c`, or with an error to `A'` (`hstart`), and its `finish` from `C' c` (`hfinish`). A wait without a
timeout does not time out; one with a timeout returns then (`hto`). -/
theorem sys_wp {Sc : Type} {start : ConcM Tgt (Except ErrName Sc)} {finish : Sc → ConcM Tgt Unit}
    {rest : Sc → BitVec 32 → BitVec 32 → K.Er → ConcM Tgt (Except ErrName Unit)}
    {ns : Option (BitVec 64)} (hto : ns.isSome = true → TimedOutOk K.errOf K.intr K.fault rest)
    {t : ThreadId} {p : Ptr} {e : BitVec 32}
    (A : (ThreadId → γ) → Mem → Nat → Prop)
    (A' : Except ErrName Unit → (ThreadId → γ) → Mem → Nat → Prop)
    (C C' : Sc → (ThreadId → γ) → Mem → Nat → Prop)
    (B : Sc → Os.WaitResult → (ThreadId → γ) → Mem → Nat → Prop)
    (hstart : ∀ {G m n} {Q : Except ErrName Sc → (ThreadId → γ) → Mem → Nat → Prop}, A G m n →
      (∀ c G' m' n', C c G' m' n' → Q (.ok c) G' m' n') →
      (∀ er G' m' n', A' (.error er) G' m' n' → Q (.error er) G' m' n') → P.WP t start Q G m n)
    (hword : ∀ {c G m n}, C c G m n → m.wordAt p = true)
    (hwait : ∀ {c G m n} {Q : Os.WaitResult → (ThreadId → γ) → Mem → Nat → Prop}, C c G m n →
      (∀ w G' m' n', (ns.isSome = false → w ≠ .timedOut) → B c w G' m' n' → Q w G' m' n') →
      P.WP t (Os.futexWait p e ns.isSome : ConcM Tgt Os.WaitResult) Q G m n)
    (hres : ∀ {c w G m n} {Q : BitVec 32 → (ThreadId → γ) → Mem → Nat → Prop}, B c w G m n →
      (∀ s G' m' n', Os.Darwin.WaitCode w s → C' c G' m' n' → Q s G' m' n') →
      P.WP t (Os.Darwin.ulockResult w : ConcM Tgt (BitVec 32)) Q G m n)
    (hfinish : ∀ {c G m n} {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}, C' c G m n →
      (∀ G' m' n', A' (.ok ()) G' m' n' → Q () G' m' n') → P.WP t (finish c) Q G m n)
    {G : ThreadId → γ} {m : Mem} {n : Nat}
    {Q : Except ErrName Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (hA : A G m n) (h : ∀ v G' m' n', A' v G' m' n' → Q v G' m' n') :
    P.WP t (sysOf start finish K.errOf K.intr K.fault rest ns p e) Q G m n := by
  unfold sysOf
  refine WP.bind (hstart hA (fun a G₀ m₀ n₀ hC => ?_) fun er G₀ m₀ n₀ hA' =>
    WP.pure' (h _ _ _ _ hA'))
  have hv : (e.setWidth 64).toNat < 2 ^ 32 := by
    rw [BitVec.toNat_setWidth]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) e.isLt
  have he : (e.setWidth 64).setWidth 32 = e := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_mod_of_dvd _ (by decide)]
    exact Nat.mod_eq_of_lt e.isLt
  have hcall : ∀ {Q : BitVec 32 → (ThreadId → γ) → Mem → Nat → Prop},
      P.WP t (Os.futexWait p e ns.isSome : ConcM Tgt Os.WaitResult)
        (fun r => P.WP t (Os.Darwin.ulockResult r : ConcM Tgt (BitVec 32)) Q) G₀ m₀ n₀ →
      P.WP t (Os.Darwin.__ulock_wait2 Os.Darwin.UL_COMPARE_AND_WAIT_NO_ERRNO (some p)
        (e.setWidth 64) (timeoutOf ns) 0) Q G₀ m₀ n₀ := fun h => by
    cases ns with
    | none => exact WP.ulock_wait2 rfl hv (hword hC) (by rw [he]; exact h)
    | some d => exact WP.ulock_wait2_timed rfl hv (timeoutOf_some d) (hword hC) (by rw [he]; exact h)
  refine WP.bind (hcall ?_)
  refine hwait hC fun w G₁ m₁ n₁ hw hB => hres hB fun s G₂ m₂ n₂ hs hC' =>
    WP.bind (hfinish hC' fun G₃ m₃ n₃ hA' => ?_)
  have hok : P.WP t (pure (.ok ()) : ConcM Tgt (Except ErrName Unit)) Q G₃ m₃ n₃ :=
    WP.pure' (h _ G₃ m₃ n₃ hA')
  -- a negated errno `-c` with `errOf c = pure x`, where std's `switch` returns at `x`
  have herr : ∀ (c : Nat) (x : K.Er), Zig.ge true (Os.negErrno32 c) (0 : BitVec 32) = false →
      Zig.sub true (0 : BitVec 32) (Os.negErrno32 c) = pure (BitVec.ofNat 32 c) →
      K.errOf (BitVec.ofNat 32 c) = pure x → ((x == K.intr) = true ∨ (x == K.fault) = true) →
      P.WP t (if Zig.ge true (Os.negErrno32 c) (0 : BitVec 32) = true then
          (pure (.ok ()) : ConcM Tgt (Except ErrName Unit))
        else do
          let c' ← ConcM.liftMem (StateT.lift (Zig.sub true (0 : BitVec 32) (Os.negErrno32 c)))
          let x ← ConcM.liftMem (StateT.lift (K.errOf c'))
          if (x == K.intr) = true then pure (.ok ())
          else if (x == K.fault) = true then pure (.ok ())
          else rest a (Os.negErrno32 c) c' x) Q G₃ m₃ n₃ := by
    intro c x hge hsub hx hsw
    simp only [hge, Bool.false_eq_true, ↓reduceIte]
    refine WP.bind (WP.liftMem_pure (by rw [hsub]; rfl) rfl ?_)
    refine WP.bind (WP.liftMem_pure (by rw [hx]; rfl) rfl ?_)
    by_cases h1 : (x == K.intr) = true
    · simp only [h1, ↓reduceIte]; exact hok
    · simp only [h1, hsw.resolve_left h1, Bool.false_eq_true, ↓reduceIte]; exact hok
  have hfault := herr Os.Darwin.E.FAULT K.fault (by decide) rfl K.err_fault
    (.inr K.fault_beq)
  cases w with
  | woken | mismatch =>
    rcases hs with rfl | hs
    · exact hfault
    · simp only [ge_of_nonneg hs, ↓reduceIte]; exact hok
  | interrupted =>
    subst hs
    exact herr Os.Darwin.E.INTR K.intr (by decide) rfl K.err_intr (.inl K.intr_beq)
  | timedOut =>
    subst hs
    obtain ⟨x, hx, h1, h2, hr⟩ := hto (by
      cases h : ns.isSome with
      | true => rfl
      | false => exact absurd rfl (hw h))
    simp only [show Zig.ge true (Os.negErrno32 Os.Darwin.E.TIMEDOUT) (0 : BitVec 32) = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    refine WP.bind (WP.liftMem_pure (v := BitVec.ofNat 32 Os.Darwin.E.TIMEDOUT)
      (by rw [show Zig.sub true (0 : BitVec 32) (Os.negErrno32 Os.Darwin.E.TIMEDOUT) =
        pure (BitVec.ofNat 32 Os.Darwin.E.TIMEDOUT) from rfl]; rfl) rfl ?_)
    refine WP.bind (WP.liftMem_pure (by rw [hx]; rfl) rfl ?_)
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, hr]
    exact hok

/-- **`Thread.Futex.wait(p, e)`** (macOS), for every protocol, with the caller's steps as hooks:
the untimed OS wait at the live word `p` from `A` (`hword`, `hwait`: premise OSF-01, a result
other than `timedOut`) to `B w`, and the oracle's stop for its return code (`hres`:
`Darwin.ulockResult`, one of the codes `Darwin.WaitCode w`) to `A'`. Each such code is `≥ 0`,
`-EINTR` or `-EFAULT`, which std's `switch` returns at, so the wait returns at `A'`. The hooks are
the caller's primitive's rules (`FEvent.wp_osWait`, `FCond.wp_osWaitEp`, `FLock.wp_osWait`;
`FLock.wp_ulockResult`). -/
theorem wait_wp {t : ThreadId} {p : Ptr} {e : BitVec 32}
    (A A' : (ThreadId → γ) → Mem → Nat → Prop) (B : Os.WaitResult → (ThreadId → γ) → Mem → Nat → Prop)
    (hword : ∀ {G m n}, A G m n → m.wordAt p = true)
    (hwait : ∀ {G m n} {Q : Os.WaitResult → (ThreadId → γ) → Mem → Nat → Prop}, A G m n →
      (∀ w G' m' n', w ≠ .timedOut → B w G' m' n' → Q w G' m' n') →
      P.WP t (Os.futexWait p e false : ConcM Tgt Os.WaitResult) Q G m n)
    (hres : ∀ {w G m n} {Q : BitVec 32 → (ThreadId → γ) → Mem → Nat → Prop}, B w G m n →
      (∀ s G' m' n', Os.Darwin.WaitCode w s → A' G' m' n' → Q s G' m' n') →
      P.WP t (Os.Darwin.ulockResult w : ConcM Tgt (BitVec 32)) Q G m n)
    {G : ThreadId → γ} {m : Mem} {n : Nat} {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (hA : A G m n) (h : ∀ G' m' n', A' G' m' n' → Q () G' m' n') :
    P.WP t (K.wait p e) Q G m n := by
  obtain ⟨kok, kerr, hw, hkok⟩ := K.wait_eq
  obtain ⟨rest, hi⟩ := K.impl_eq
  rw [hw, LinuxWaitCode.waitOf, hi, implOf_eq]
  refine WP.bind (K.sys_wp (ns := none) (fun h => nomatch h) A (fun v G m n => v = .ok () ∧ A' G m n)
    (fun _ => A) (fun _ => A') (fun _ => B) (fun hA hk _ => WP.pure' (hk _ _ _ _ hA)) hword
    (fun hA hk => hwait hA fun w G' m' n' hw => hk w G' m' n' fun _ => hw) hres
    (fun hA' hk => WP.pure' (hk _ _ _ ⟨rfl, hA'⟩)) hA ?_)
  rintro _ G₁ m₁ n₁ ⟨rfl, hA'⟩
  show P.WP t (kok (.ok ())) Q G₁ m₁ n₁
  rw [hkok]
  exact WP.pure' (h _ _ _ hA')

end DarwinWaitCode

/-- `Thread.Futex.wait`'s code in a program: its target's (`LinuxWaitCode` on Linux,
`DarwinWaitCode` on macOS). A primitive's code that runs on both (`ThreadFutexCode`: the
condition's and the event's `Deadline.wait`) takes it as this value and walks it with
`FutexWaitCode.wait_wp`, once for both targets. -/
inductive FutexWaitCode (Tgt : Type) where
  | linux (K : LinuxWaitCode Tgt)
  | darwin (K : DarwinWaitCode Tgt)

namespace FutexWaitCode

variable {Tgt : Type}

/-- `Thread.Futex.wait`. -/
def wait : FutexWaitCode Tgt → Ptr → BitVec 32 → ConcM Tgt Unit
  | .linux K => K.wait
  | .darwin K => K.wait

variable {γ : Type} {P : Proto Tgt γ}

/-- **`Thread.Futex.wait(p, e)`** on either target, with the caller's steps as hooks: Linux's
(`LinuxWaitCode.wait_wp`: the `timespec` block's push `halloc`, store `hstore` and `free` `hfree`
around the OS wait `hwait`) and macOS's (`DarwinWaitCode.wait_wp`: the OS wait `hwaitD` and the
oracle's return code `hres`). Each returns at `A'`. -/
theorem wait_wp (W : FutexWaitCode Tgt) {t : ThreadId} {p : Ptr} {e : BitVec 32}
    (A A' : (ThreadId → γ) → Mem → Nat → Prop) (B₁ B₂ : Ptr → (ThreadId → γ) → Mem → Nat → Prop)
    (D : Os.WaitResult → (ThreadId → γ) → Mem → Nat → Prop)
    (halloc : ∀ {G m n} {Q : Ptr → (ThreadId → γ) → Mem → Nat → Prop}, A G m n →
      (∀ s G' m' n', B₁ s G' m' n' → Q s G' m' n') →
      P.WP t (ConcM.liftMem (allocStack 16 8) : ConcM Tgt Ptr) Q G m n)
    (hstore : ∀ {s G m n} {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}, B₁ s G m n →
      (∀ G' m' n', B₁ s G' m' n' → Q () G' m' n') →
      P.WP t (ConcM.liftMem (storeBytes s 8 (Array.replicate 16 Byte.undef)) : ConcM Tgt Unit)
        Q G m n)
    (hword : ∀ {s G m n}, B₁ s G m n → m.wordAt p = true)
    (hwait : ∀ {s G m n} {Q : Os.WaitResult → (ThreadId → γ) → Mem → Nat → Prop}, B₁ s G m n →
      (∀ w G' m' n', w ≠ .timedOut → B₂ s G' m' n' → Q w G' m' n') →
      P.WP t (Os.futexWait p e false false : ConcM Tgt Os.WaitResult) Q G m n)
    (hfree : ∀ {s G m n} {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}, B₂ s G m n →
      (∀ G' m' n', A' G' m' n' → Q () G' m' n') →
      P.WP t (ConcM.liftMem (free s) : ConcM Tgt Unit) Q G m n)
    (hwordD : ∀ {G m n}, A G m n → m.wordAt p = true)
    (hwaitD : ∀ {G m n} {Q : Os.WaitResult → (ThreadId → γ) → Mem → Nat → Prop}, A G m n →
      (∀ w G' m' n', w ≠ .timedOut → D w G' m' n' → Q w G' m' n') →
      P.WP t (Os.futexWait p e false : ConcM Tgt Os.WaitResult) Q G m n)
    (hres : ∀ {w G m n} {Q : BitVec 32 → (ThreadId → γ) → Mem → Nat → Prop}, D w G m n →
      (∀ s G' m' n', Os.Darwin.WaitCode w s → A' G' m' n' → Q s G' m' n') →
      P.WP t (Os.Darwin.ulockResult w : ConcM Tgt (BitVec 32)) Q G m n)
    {G : ThreadId → γ} {m : Mem} {n : Nat} {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (hA : A G m n) (h : ∀ G' m' n', A' G' m' n' → Q () G' m' n') :
    P.WP t (W.wait p e) Q G m n := by
  cases W with
  | linux K => exact K.wait_wp A A' B₁ B₂ halloc hstore hword hwait hfree hA h
  | darwin K => exact K.wait_wp A A' D hwordD hwaitD hres hA h

end FutexWaitCode

namespace DarwinWakeCode

variable {Tgt σ E Er : Type}

/-- The `UL` request of a macOS wake of `c ≠ 0` waiters: `COMPARE_AND_WAIT | NO_ERRNO`, with
`WAKE_ALL` for more than one. -/
def ulOp (all : Bool) : BitVec 32 :=
  if all then Os.Darwin.UL_COMPARE_AND_WAIT_NO_ERRNO ||| Os.Darwin.UL_WAKE_ALL
  else Os.Darwin.UL_COMPARE_AND_WAIT_NO_ERRNO

/-- One run of `DarwinImpl.wake`'s loop as the contract states it: the tick,
`__ulock_wake(op, p, 0)` with the request the locals hold (`opOf`), done (`ret`) at a code `≥ 0`,
and otherwise std's `switch` (`sw`) on the negated code (`errOf`: the program's `c.darwin.E` of
it). -/
def bodyOf (errOf : BitVec 32 → Result Er) (sw : Er → CM Tgt σ E) (ret : E)
    (opOf : σ → BitVec 32) (p : Ptr) : CM Tgt σ E := do
  Zig.callMC Zig.tick
  let s ← get
  let r ← Zig.callC (Os.Darwin.__ulock_wake (opOf s) (some p) (0 : BitVec 64))
  if Zig.ge true r (0 : BitVec 32) then pure ret
  else do
    let x ← Zig.sub true (0 : BitVec 32) r
    let e ← errOf x
    sw e

/-- `DarwinImpl.wake` as the contract states it: the request in the locals (`pre c`), the loop of
`body`, and the generated match on its exit (`fin`). -/
def implOf [Inhabited σ] (pre : BitVec 32 → σ → σ) (body : Ptr → CM Tgt σ E)
    (again : E → Bool) (fin : E → ConcM Tgt Unit) (p : Ptr) (c : BitVec 32) : ConcM Tgt Unit := do
  let e ← StateT.run' ((do
      modify (pre c)
      Zig.loop (body p) again) : CM Tgt σ E) default
  fin e

end DarwinWakeCode

/-- `Thread.Futex.wake`'s macOS code in a program's generated code (module doc). -/
structure DarwinWakeCode (Tgt : Type) where
  /-- The loop's locals and exits. -/
  σ : Type
  [inh : Inhabited σ]
  E : Type
  ret : E
  rep : E
  again : E → Bool
  again_rep : again rep = true := by rfl
  again_ret : again ret = false := by rfl
  /-- The generated match on the loop's exit. -/
  fin : E → ConcM Tgt Unit
  fin_ret : fin ret = pure () := by rfl
  /-- `c.darwin.E` of a negated code, and std's `switch` on it: again at `EINTR`, done at
  `ENOENT`. The other errnos (`unreachable` in `Thread.Futex`; `Io.Threaded` also repeats at
  `ECANCELED`) are the code's own: no wake at a live word returns them. -/
  Er : Type
  errOf : BitVec 32 → Result Er
  sw : Er → CM Tgt σ E
  intr : Er
  noent : Er
  err_intr : errOf 4#32 = pure intr
  err_noent : errOf 2#32 = pure noent
  sw_intr : sw intr = pure rep := by rfl
  sw_noent : sw noent = pure ret := by rfl
  /-- The `UL` request the locals hold, and the set-up that stores it. -/
  opOf : σ → BitVec 32
  pre : BitVec 32 → σ → σ
  op_pre : ∀ c s, opOf (pre c s) = DarwinWakeCode.ulOp (Zig.gt false c (1 : BitVec 32))
  /-- The loop's body. -/
  body : Ptr → CM Tgt σ E
  body_eq : ∀ p, body p = DarwinWakeCode.bodyOf errOf sw ret opOf p
  /-- `DarwinImpl.wake`. -/
  impl : Ptr → BitVec 32 → ConcM Tgt Unit
  impl_eq : ∀ p c, c ≠ 0 → impl p c = DarwinWakeCode.implOf pre body again fin p c
  /-- `Thread.Futex.wake`. -/
  wake : Ptr → BitVec 32 → ConcM Tgt Unit
  wake_eq : ∀ p c, wake p c = LinuxWakeCode.wakeOf impl p c

namespace DarwinWakeCode

attribute [instance] DarwinWakeCode.inh

/-- The request of a macOS wake of `c ≠ 0` waiters: one waiter, or all (`WAKE_ALL`). -/
theorem wakeMax_ulOp (all : Bool) :
    Os.Darwin.wakeMax (ulOp all) = if all then none else some 1 := by
  cases all <;> decide

variable {Tgt : Type} (K : DarwinWakeCode Tgt) {γ : Type} {P : Proto Tgt γ}

/-- **`__ulock_wake`** of std's macOS wake, by a caller that supplies the steps of its primitive
at an invariant `I` of the wake's place: the oracle stop before the wake (`hpick`) and the OS
wake (`hwake`: done, `D`, after a wake of some `j` waiters; still at `I` after a spurious
`EINTR`). Its code is `0` or `-ENOENT` (`0xfffffffe`) when done, `-EINTR` (`0xfffffffc`) at
`I`. -/
theorem ulock_wake_wp {t : ThreadId} {p : Ptr} {all : Bool} {op : BitVec 32}
    {I D : (ThreadId → γ) → Mem → Prop} (hop : op = ulOp all)
    (hword : ∀ G m, I G m → m.wordAt p = true)
    (hpick : ∀ {G : ThreadId → γ} {m : Mem} {d : Nat}
      {Q : Nat → (ThreadId → γ) → Mem → Nat → Prop}, I G m →
      (∀ k, d = k + 1 → ∀ a G₁ m', I G₁ m' → Q a G₁ m' k) →
      P.WP t (Os.pick (fun _ => 2) : ConcM Tgt Nat) Q G m d)
    (hwake : ∀ {G : ThreadId → γ} {m : Mem} {d : Nat}
      {Q : Option Nat → (ThreadId → γ) → Mem → Nat → Prop}, I G m →
      (∀ k, d = k + 1 → ∀ r G₁ m', ((∃ j, r = some j) ∧ D G₁ m' ∨ r = none ∧ I G₁ m') →
        Q r G₁ m' k) →
      P.WP t (Os.futexWake p false (if all then none else some 1) true :
        ConcM Tgt (Option Nat)) Q G m d)
    {G : ThreadId → γ} {m : Mem} {d : Nat} {Q : BitVec 32 → (ThreadId → γ) → Mem → Nat → Prop}
    (hI : I G m)
    (h : ∀ k, k < d → ∀ s G₁ m',
      ((s = 0 ∨ s = (0xfffffffe : BitVec 32)) ∧ D G₁ m' ∨
       s = (0xfffffffc : BitVec 32) ∧ I G₁ m') → Q s G₁ m' k) :
    P.WP t (Os.Darwin.__ulock_wake op (some p) 0 : ConcM Tgt (BitVec 32)) Q G m d := by
  subst hop
  refine WP.ulock_wake (by cases all <;> simp [ulOp]) (hword G m hI)
    (hpick hI fun k hk live G₁ m₁ hI₁ => ?_)
  rw [wakeMax_ulOp]
  refine hwake hI₁ fun k' hk' r G₂ m₂ hr => h k' (by omega) _ G₂ m₂ ?_
  rcases hr with ⟨⟨j, rfl⟩, hD⟩ | ⟨rfl, hI₂⟩
  · refine .inl ⟨?_, hD⟩
    rcases j with _ | j
    · by_cases hl : live = 0
      · subst hl
        refine .inr ?_
        show Os.negErrno32 Os.Darwin.E.NOENT = _
        decide
      · exact .inl (by simp [Os.Darwin.wakeCode, hl])
    · exact .inl rfl
  · refine .inr ⟨?_, hI₂⟩
    show Os.negErrno32 Os.Darwin.E.INTR = _
    decide

/-- One run of the loop of `DarwinImpl.wake`: the tick (`htick`, paid by the caller at `I`), then
`__ulock_wake` (`ulock_wake_wp`); again after `EINTR`. -/
theorem wake_body {t : ThreadId} {p : Ptr} {all : Bool} {I D : (ThreadId → γ) → Mem → Prop}
    (hword : ∀ G m, I G m → m.wordAt p = true)
    (htick : ∀ {G : ThreadId → γ} {m : Mem} {d : Nat}
      {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}, I G m →
      (∀ m', I G m' → Q () G m' d) → P.WP t (ConcM.liftMem Zig.tick : ConcM Tgt Unit) Q G m d)
    (hpick : ∀ {G : ThreadId → γ} {m : Mem} {d : Nat}
      {Q : Nat → (ThreadId → γ) → Mem → Nat → Prop}, I G m →
      (∀ k, d = k + 1 → ∀ a G₁ m', I G₁ m' → Q a G₁ m' k) →
      P.WP t (Os.pick (fun _ => 2) : ConcM Tgt Nat) Q G m d)
    (hwake : ∀ {G : ThreadId → γ} {m : Mem} {d : Nat}
      {Q : Option Nat → (ThreadId → γ) → Mem → Nat → Prop}, I G m →
      (∀ k, d = k + 1 → ∀ r G₁ m', ((∃ j, r = some j) ∧ D G₁ m' ∨ r = none ∧ I G₁ m') →
        Q r G₁ m' k) →
      P.WP t (Os.futexWake p false (if all then none else some 1) true :
        ConcM Tgt (Option Nat)) Q G m d)
    (N : Nat) (s : K.σ) (G : ThreadId → γ) (m : Mem) (d : Nat)
    (hs : K.opOf s = ulOp all ∧ d ≤ N ∧ I G m) :
    P.WP t ((K.body p).run s) (fun r G' m' d' =>
      if K.again r.1 then (K.opOf r.2 = ulOp all ∧ d' ≤ N ∧ I G' m') ∧
        (d' < d ∨ d' = d ∧ (fun _ => 0) r.2 < (fun (_ : K.σ) => 0) s)
      else r.1 = K.ret ∧ d' < N ∧ D G' m') G m d := by
  obtain ⟨hbits, hd, hI⟩ := hs
  rw [K.body_eq, bodyOf, StateT.run_bind]
  refine WP.bind ?_
  show P.WP t (ConcM.liftMem Zig.tick >>= fun a => pure (a, s)) _ _ _ _
  refine WP.bind (htick hI fun m₁ hI₁ => WP.pure' ?_)
  -- the errno of a negative code: `0 - (-EINTR) = 4`, `0 - (-ENOENT) = 2`
  have hsub : ∀ (x y : BitVec 32), Zig.sub true (0 : BitVec 32) x = pure y →
      ∀ {Q' : BitVec 32 → (ThreadId → γ) → Mem → Nat → Prop} {G' : ThreadId → γ}
        {m' : Mem} {n' : Nat}, Q' y G' m' n' →
      P.WP t (ConcM.liftMem (StateT.lift (Zig.sub true (0 : BitVec 32) x)) :
        ConcM Tgt (BitVec 32)) Q' G' m' n' :=
    fun x y hx _ _ _ _ hq => WP.liftMem_pure (by rw [hx]; rfl) rfl hq
  have herr : ∀ (x : BitVec 32) (e : K.Er), K.errOf x = pure e →
      ∀ {Q' : K.Er → (ThreadId → γ) → Mem → Nat → Prop} {G' : ThreadId → γ}
        {m' : Mem} {n' : Nat}, Q' e G' m' n' →
      P.WP t (ConcM.liftMem (StateT.lift (K.errOf x)) : ConcM Tgt K.Er) Q' G' m' n' :=
    fun x e hx _ _ _ _ hq => WP.liftMem_pure (by rw [hx]; rfl) rfl hq
  fsym [ulock_wake_wp (P := P) (t := t) (p := p) (all := all) hbits hword hpick hwake,
    hsub _ _ (show Zig.sub true (0 : BitVec 32) 4294967292#32 = pure 4#32 from rfl),
    hsub _ _ (show Zig.sub true (0 : BitVec 32) 4294967294#32 = pure 2#32 from rfl),
    herr _ _ K.err_intr, herr _ _ K.err_noent, K.sw_intr, K.sw_noent, K.again_rep, K.again_ret]

/-- **`Thread.Futex.wake(p, c)`** (macOS, `c ≠ 0`) at a live word `p`, by a caller that supplies
the steps of its primitive at an invariant `I` of the wake's place: the loop's tick (`htick`,
paid from the caller's part), the oracle stop before each wake (`hpick`) and the OS wake of one
waiter, or of all for `c > 1` (`hwake`: done, `D`, after a wake of some `j` waiters; still at
`I` after a spurious `EINTR`, when std wakes again). -/
theorem wake_wp (_hcost : P.cost = none) {t : ThreadId} {p : Ptr} {c : BitVec 32} (hc : c ≠ 0)
    {I D : (ThreadId → γ) → Mem → Prop}
    (hword : ∀ G m, I G m → m.wordAt p = true)
    (htick : ∀ {G : ThreadId → γ} {m : Mem} {d : Nat}
      {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}, I G m →
      (∀ m', I G m' → Q () G m' d) → P.WP t (ConcM.liftMem Zig.tick : ConcM Tgt Unit) Q G m d)
    (hpick : ∀ {G : ThreadId → γ} {m : Mem} {d : Nat}
      {Q : Nat → (ThreadId → γ) → Mem → Nat → Prop}, I G m →
      (∀ k, d = k + 1 → ∀ a G₁ m', I G₁ m' → Q a G₁ m' k) →
      P.WP t (Os.pick (fun _ => 2) : ConcM Tgt Nat) Q G m d)
    (hwake : ∀ {G : ThreadId → γ} {m : Mem} {d : Nat}
      {Q : Option Nat → (ThreadId → γ) → Mem → Nat → Prop}, I G m →
      (∀ k, d = k + 1 → ∀ r G₁ m', ((∃ j, r = some j) ∧ D G₁ m' ∨ r = none ∧ I G₁ m') →
        Q r G₁ m' k) →
      P.WP t (Os.futexWake p false (if Zig.gt false c (1 : BitVec 32) then none else some 1) true :
        ConcM Tgt (Option Nat)) Q G m d)
    {G : ThreadId → γ} {m : Mem} {n : Nat} {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (hI : I G m) (h : ∀ G' m' d', d' < n → D G' m' → Q () G' m' d') :
    P.WP t (K.wake p c) Q G m n := by
  have hc' : (c == (0 : BitVec 32)) = false := beq_false_of_ne hc
  rw [K.wake_eq, LinuxWakeCode.wakeOf, hc', if_neg Bool.false_ne_true, K.impl_eq _ _ hc, implOf]
  fsym [WP.loop (P := P) (t := t) (K.body p) K.again
      (fun (s : K.σ) G' m' d' => K.opOf s = ulOp (Zig.gt false c (1 : BitVec 32)) ∧ d' ≤ n ∧ I G' m')
      (fun _ => 0)
      (fun r G' m' d' => r.1 = K.ret ∧ d' < n ∧ D G' m')
      (K.wake_body (P := P) (t := t) (p := p) (all := Zig.gt false c (1 : BitVec 32))
        hword htick hpick hwake n),
    K.op_pre, K.fin_ret, h]

end DarwinWakeCode

namespace ThreadFutexCode

/-- The bytes of `Deadline.init(null)`: `timeout = null`, `started` undefined. -/
def dl0 : Array Byte :=
  writeBytes (Array.replicate 48 Byte.undef) 0 (Enc.encode (none : Option (BitVec 64)))

variable {Tgt σ E : Type}

/-- `Deadline.wait` in normal form: the load of `timeout`; with none, one call of
`Thread.Futex.wait(p, e)` (`fw`); with a timeout, `kT` (the timed wait, never taken by the proofs
over this code). -/
def dwaitOf [Inhabited σ] (kT : Ptr → Ptr → BitVec 32 → Option (BitVec 64) → CM Tgt σ E)
    (ret : Except ErrName Unit → E) (fin : E → ConcM Tgt (Except ErrName Unit))
    (fw : Ptr → BitVec 32 → ConcM Tgt Unit) (q p : Ptr) (e : BitVec 32) :
    ConcM Tgt (Except ErrName Unit) := do
  let r ← StateT.run' (do
      let x ← load (Option (BitVec 64)) 8 q
      if Option.isSome x then kT q p e x
      else do
        let _ ← callC (fw p e)
        pure (ret (.ok ()))) default
  fin r

end ThreadFutexCode

/-- The futex code every `Thread.*` primitive of a program calls (`ThreadCondCode`,
`ThreadEventCode`): the program's `Thread.Futex.wake` (on Linux a `LinuxWakeCode`'s `wake`; on
macOS a `DarwinWakeCode`'s `wake`) and `Thread.Futex.wait` (`FW`: a `LinuxWaitCode` or a
`DarwinWaitCode`), its `debug.assert`, and `Thread.Futex.Deadline`'s `init` and `wait` (with no
timeout `wait` is one call of `Thread.Futex.wait`; its timeout branch is a continuation the proofs
never take). The fields are programs and equations between programs; a translation gives them
once (`Threadsync.futexCode`, `Proofs/Threadsync/DeadlineInit.lean`; the cases' `futexCode`,
`Proofs/Threadsync/DeadlineInitCases.lean`), and each primitive's code structure extends it. -/
structure ThreadFutexCode (Tgt : Type) where
  /-- The program's `Thread.Futex.wake` and `debug.assert`. -/
  wake : Ptr → BitVec 32 → ConcM Tgt Unit
  /-- The program's `Thread.Futex.wait`. -/
  FW : FutexWaitCode Tgt
  dassert : Bool → Result Unit
  dassert_true : (dassert true).run = some (.ok ()) := by rfl
  /-- `Thread.Futex.Deadline.init`: with no timeout, the bytes `dl0`. -/
  dinit : Option (BitVec 64) → ConcM Tgt (Array Byte)
  dinit_eq : dinit none = pure ThreadFutexCode.dl0
  /-- `Thread.Futex.Deadline.wait`: its locals and exits, its return. -/
  σd : Type
  [inhd : Inhabited σd]
  Ed : Type
  dret : Except ErrName Unit → Ed
  dwait : Ptr → Ptr → BitVec 32 → ConcM Tgt (Except ErrName Unit)
  dwait_eq : ∃ (kT : Ptr → Ptr → BitVec 32 → Option (BitVec 64) → CM Tgt σd Ed)
      (fin : Ed → ConcM Tgt (Except ErrName Unit)),
    (∀ q p e, dwait q p e = ThreadFutexCode.dwaitOf kT dret fin FW.wait q p e) ∧
      ∀ v, fin (dret v) = pure v

attribute [instance] ThreadFutexCode.inhd

namespace ThreadFutexCode

/-- The code's `debug.assert(b)` with `b` true, as a thread's step: no stop, the same memory. -/
theorem wp_dassert {Tgt : Type} (X : ThreadFutexCode Tgt) {γ : Type} {P : Proto Tgt γ}
    {t : ThreadId} {b : Bool} (hb : b = true) {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    {G : ThreadId → γ} {m : Mem} {n : Nat} (h : Q () G m n) :
    P.WP t (ConcM.liftMem (StateT.lift (X.dassert b)) : ConcM Tgt Unit) Q G m n := by
  subst hb
  have hx : X.dassert true = pure () := X.dassert_true
  exact WP.liftMem_pure (x := StateT.lift (X.dassert true)) (by rw [hx]; rfl) rfl h

end ThreadFutexCode

end Zig
