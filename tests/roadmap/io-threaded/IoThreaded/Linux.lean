import IoThreaded.Slots
import ZigLean.Sep.Std.ThreadFutexLock

/-!
# The Linux futex slots of `Io.Threaded` (0.16.0, 0.17.1) at a lock's word and at a word next to it

`Io.Threaded.Thread.futexWaitUncancelable` and `futexWake` as translated from std, down to the
kernel's futex (OSF-01, OSF-02). They are instances of the futex code of
`ZigLean/Sep/Std/ThreadFutex.lean`, so the walks are the library's; this file only shows that the
translation is that code. One text for both versions.
-/

open Zig Zig.Conc Zig.Conc.Proto

namespace IoThreaded.Linux

open IoThreaded.Slots

/-- `os.linux.errno`, whose generated name depends on the version. -/
abbrev errno : BitVec 64 → Zig.Result os_linux_E__enum_1 := by
  first | exact os_linux_errno | exact os_linux_errno__anon_e364564323c2

/-- A syscall result that is not negative as an `isize` is `SUCCESS`. -/
theorem errno_nonneg {x : BitVec 64} (h : Zig.lt true x (0 : BitVec 64) = false) :
    errno x = pure os_linux_E__enum_1.SUCCESS := by
  first | unfold errno os_linux_errno | unfold errno os_linux_errno__anon_e364564323c2
  cases hg : Zig.gt true x (-(4096 : BitVec 64)) <;> simp only [pure_bind, h, hg] <;> rfl

/-- The uncancelable wait registers no syscall: `Syscall.finish` does nothing. -/
theorem finish_none (s : Io_Threaded_Syscall) (h : s.thread = none) :
    Io_Threaded_Syscall_finish s = pure () := by
  unfold Io_Threaded_Syscall_finish
  rw [h]; rfl

/-- `Io.Threaded`'s untimed wait is the Linux wait code. -/
def waitCode : LinuxWaitCode Tgt where
  Er := os_linux_E__enum_1
  success := os_linux_E__enum_1.SUCCESS
  intr := os_linux_E__enum_1.INTR
  again := os_linux_E__enum_1.AGAIN
  errno := errno
  errno_woken := errno_nonneg (by decide)
  errno_mismatch := by rfl
  errno_interrupted := by rfl
  impl p e timeout := Io_Threaded_Thread_futexWaitInner p e true timeout
  impl_eq := ⟨_, fun _ _ => by
    unfold Io_Threaded_Thread_futexWaitInner LinuxWaitCode.implOf
    simp only [fsym_norm, StateT.run'_eq, bind_assoc, pure_bind, Norm.ite_bind, StateT.run_bind,
      StateT.run_get, StateT.run_pure, StateT.run_modify, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte, finish_none]
    rfl⟩
  wait p e := Io_Threaded_Thread_futexWaitUncancelable p e none
  wait_eq := ⟨_, _, fun _ _ => by
    unfold Io_Threaded_Thread_futexWaitUncancelable LinuxWaitCode.waitOf
    simp only [fsym_norm, StateT.run'_eq, bind_assoc, pure_bind, Norm.ite_bind]
    rfl, rfl⟩

/-- `Io.Threaded`'s wake (which asserts `c ≠ 0`; `Io.futexWake` returns at once for `0`) is the
Linux wake code. -/
def wakeCode : LinuxWakeCode Tgt where
  Er := os_linux_E__enum_1
  success := os_linux_E__enum_1.SUCCESS
  sw _ := pure ()
  errno := errno
  errno_ok _ h := errno_nonneg h
  impl := Io_Threaded_Thread_futexWake
  impl_eq _ c hc := by
    have hc' : (c != (0 : BitVec 32)) = true := bne_iff_ne.mpr hc
    unfold Io_Threaded_Thread_futexWake LinuxWakeCode.implOf
    simp only [hc', fsym_norm, zig_run, StateT.run'_eq, bind_assoc, pure_bind, Norm.ite_bind,
      LinuxWakeCode.min_count, LinuxWakeCode.intCast31_count,
      Zig.intCast_unsigned_widen _ 32 (by decide : 31 ≤ 32), LinuxWakeCode.setWidth_count,
      CNorm.liftMem_lift_pure, ite_self]
    rfl
  wake := LinuxWakeCode.wakeOf Io_Threaded_Thread_futexWake
  wake_eq _ _ := rfl

variable {γ : Type} {L : FLock γ} {K : FPrim γ} {P : Proto Tgt γ}
  {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}
  {t : ThreadId} {G : ThreadId → γ} {m : Mem} {n : Nat} {g : γ}

/-- **`IoFutexImpl.waitLock_wp`** of the translated `futexWaitUncancelable`, with
`waitPre := stackPre 24`. -/
theorem waitLock_wp {e : BitVec 32} {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (hP : L.Fits K P U ok) (hcost : P.cost = none) (hc1 : L.c ≠ 1) (he : e = BitVec.ofNat 32 L.c)
    (hcur : m.current = t) (hg : L.ph g = .spin) (hok : ok g) (hpre : stackPre 24 t (L.part g))
    (hi : P.inv (upd G t g) m)
    (h : ∀ d, d < n → ∀ G₁ m', m'.current = t → P.inv (upd G₁ t g) m' → Q () G₁ m' d) :
    P.WP t (Io_Threaded_Thread_futexWaitUncancelable L.ptr e none) Q G m n :=
  FutexWaitCode.lock_wp (.linux waitCode) hP hcost hc1 he hg hok hpre hcur hi h

/-- **`IoFutexImpl.wakeLock_wp`** of the translated `futexWake`. -/
theorem wakeLock_wp {c : BitVec 32} {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (hP : L.Fits K P U ok) (hcost : P.cost = none) (hc : 1 ≤ c.toNat) (hg : L.ph g = .wake)
    (hok : ok g) (hi : P.inv (upd G t g) m)
    (h : ∀ d, d < n → ∀ G₁ m', m'.current = t → P.inv (upd G₁ t (L.set g .out rnil)) m' →
      Q () G₁ m' d) :
    P.WP t (Io_Threaded_Thread_futexWake L.ptr c) Q G m n := by
  have := wakeCode.lock_wp hP hcost hc hg hok hi h
  rwa [show wakeCode.wake L.ptr c = Io_Threaded_Thread_futexWake L.ptr c from
    ite_eq_right (by rw [beq_iff_eq]; rintro rfl; simp at hc)] at this

variable {A : γ → Prop} {W : Conc.Word 32 4}

/-- **`IoFutexImpl.waitWord_wp`** of the translated `futexWaitUncancelable`, with the client's facts
of the OS wait at every part of the thread (`FLock.WordWait`). It sleeps with
its `timespec` block on that part. -/
theorem waitWord_wp {e : BitVec 32} (p : K.Ph) {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (hP : L.Fits K P U ok) (hW : W.InRest U A) (hap : W.ApartL L.toLockWord) (hcost : P.cost = none)
    (hg : L.ph g = .out) (hcur : m.current = t) (hpre : stackPre 24 t (L.part g))
    (hi : P.inv (upd G t g) m) (hw : ∀ r, L.WordWait K P U A W e t (L.setPart g r) p)
    (h : ∀ d, d < n → ∀ G₁ m', m'.current = t → P.inv (upd G₁ t (K.pl.set g p)) m' →
      Q () G₁ m' d) :
    P.WP t (Io_Threaded_Thread_futexWaitUncancelable W.ptr e none) Q G m n :=
  FutexWaitCode.word_wp (.linux waitCode) hP hcost hW hap p hg hpre hcur hi hw h

/-- **`IoFutexImpl.wakeWord_wp`** of the translated `futexWake`, for `c ≥ 1`: it wakes at least
`min c k` of the `k` waiters below std's clamp `maxInt(i32)`. -/
theorem wakeWord_wp {c : BitVec 32} {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (hP : L.Fits K P U ok) (hW : W.InRest U A) (hap : W.ApartL L.toLockWord) (hcost : P.cost = none)
    (hc : 1 ≤ c.toNat) (hi : P.inv (upd G t g) m)
    (h : ∀ d, d < n → ∀ G₁ rX m₁ (j : Nat) cs m', G₁ t = g → U G₁ rX m₁ → L.WInv (L.pl G₁) m₁ →
      Min.min (Min.min c.toNat (2 ^ 31 - 1)) (Thread.waitersAt m₁.waiters (W.key m₁)) ≤ j →
      ((Thread.futexWake (W.key m₁) j cs).run { m₁ with current := t }).run =
        some (.ok ((), m')) → L.Inv G₁ rX m' → Q () G₁ m' d) :
    P.WP t (Io_Threaded_Thread_futexWake W.ptr c) Q G m n := by
  have := wakeCode.word_wp hP hcost hW hap hc hi h
  rwa [show wakeCode.wake W.ptr c = Io_Threaded_Thread_futexWake W.ptr c from
    ite_eq_right (by rw [beq_iff_eq]; rintro rfl; simp at hc)] at this

/-- **The Linux wake does not reach every waiter it is asked for**, so it cannot meet
`IoFutexImpl.wakeWord_wp`, which promises at least `min c k` of `k` waiters: std clamps the
request to `maxInt(i32)`. -/
theorem wake_clamps : ∃ (c : BitVec 32) (k : Nat),
    Os.wakeSize (some (Os.Linux.wakeLimit (LinuxWakeCode.count c))) k < min c.toNat k :=
  ⟨4294967295, 4294967295, by decide⟩

end IoThreaded.Linux
