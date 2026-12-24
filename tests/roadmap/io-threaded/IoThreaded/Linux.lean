import IoThreaded.Slots
import ZigLean.Sep.Std.ThreadFutexLock
import ZigLean.Sep.Sync.IoFutex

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

/-- **`IoFutexImpl.waitWord_wp`** of the translated `futexWaitUncancelable`, from the client's rule
of the OS wait at every part of the thread (`FLock.wp_wordOsWaitTo` from the rule's facts there): it
sleeps with its `timespec` block on that part. -/
theorem waitWord_wp {e : BitVec 32} (p : K.Ph) {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (hP : L.Fits K P U ok) (hW : W.InRest U A) (hcost : P.cost = none)
    (hg : L.ph g = .out) (hcur : m.current = t) (hpre : stackPre 24 t (L.part g))
    (hi : P.inv (upd G t g) m)
    (hwait : ∀ (r : Res) {G m n} {Q : Os.WaitResult → (ThreadId → γ) → Mem → Nat → Prop},
      m.current = t → P.inv (upd G t (L.setPart g r)) m →
      (∀ d, d < n → ∀ w G₁ m', m'.current = t → w ≠ .timedOut →
        P.inv (upd G₁ t (K.pl.set (L.setPart g r) p)) m' → Q w G₁ m' d) →
      P.WP t (Os.futexWait W.ptr e false : ConcM Tgt Os.WaitResult) Q G m n)
    (h : ∀ d, d < n → ∀ G₁ m', m'.current = t → P.inv (upd G₁ t (K.pl.set g p)) m' →
      Q () G₁ m' d) :
    P.WP t (Io_Threaded_Thread_futexWaitUncancelable W.ptr e none) Q G m n :=
  FutexWaitCode.word_wp (.linux waitCode) hP hcost hW p hg hpre hcur hi hwait h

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

/-! ## The wait at a protocol without a lock (`IoFutexImpl.waitSched_wp`)

The Linux wait frees its `timespec` block after the kernel's wait. In between any thread may run,
and a protocol of this family has no part that says which block is the wait's own. So the
implementation's own steps (`Admin`) have to include the `free` of a block that the client cannot
tell from one it relies on. -/

/-- The word: the first four bytes of block `0`. -/
def word : Ptr := ⟨some 0, 0⟩

/-- A word that holds `0`, before the wait. -/
def start : Mem :=
  ((do let b ← Zig.alloc .global 4 4
       store (α := BitVec 32) 4 b 0) : MemM Unit).run {}
    |>.run.elim {} fun r => r.toOption.elim {} (·.2)

/-- The protocol that asks for a word that holds `0` and for no dead block. -/
def liveP : Proto Tgt Unit where
  inv _ m := curBytes m 0 0 4 = Enc.encode (0 : BitVec 32) ∧ m.blocks.all (·.live) = true
  init _ _ := True
  fin _ := True

/-- The run is at its first stop, an oracle's pick, and returns with a dead block when it goes on
at once with the first option. -/
def pickFrees {α : Type} : {n : Nat} → CoN Tgt (α × Mem) n → Bool
  | _, .sync (.pick _) m k =>
    match k (0 : Nat) { m with current := 0 } with
    | .leaf (some (.ok (_, m'))) => !m'.blocks.all (·.live)
    | _ => false
  | _, _ => false

/-- The translated wait for `1` finds `0` and returns; its `timespec` block is dead. -/
theorem wait_frees :
    pickFrees (Io_Threaded_Thread_futexWaitUncancelable word 1 none 1 start) = true := by
  decide +kernel

/-- Such a run does not keep `liveP`. -/
theorem not_safe {α : Type} {G : ThreadId → Unit} {n : Nat} (x : CoN Tgt (α × Mem) n)
    (hu : pickFrees x = true) :
    ¬ liveP.Safe 0 (fun _ G m _ => liveP.inv G m) start.threads.size G x := by
  intro h
  cases x with
  | leaf => cases hu
  | sync op m₀ k =>
    cases op with
    | pick count =>
      obtain ⟨hN, g, hi, -, hs⟩ := h
      have hs := hs (fun _ => ()) m₀ rfl hi (by rw [hN]; decide +kernel) 0 (by omega)
      unfold pickFrees at hu
      dsimp only at hu hs
      split at hu
      · rename_i hk
        rw [hk] at hs
        simp only [Proto.Safe] at hs
        rw [hs.2.2] at hu
        cases hu
      · cases hu
    | _ => cases hu

/-- **No instance of `IoFutexImpl` has the translated Linux `futexWaitUncancelable` as its wait and
an `Admin` that keeps live blocks live**: a client that relies on a block of its own could not use
an instance whose `Admin` frees one. -/
theorem no_impl (F : IoFutexImpl Tgt)
    (hF : ∀ io p e, F.wait io p e = Io_Threaded_Thread_futexWaitUncancelable p e none)
    (hA : ∀ t G m₁ m₂, liveP.inv G m₁ → F.Admin t m₁ m₂ → liveP.inv G m₂) : False := by
  have h := F.waitSched_wp (P := liveP) (p := word) (e := 1) (t := 0)
    (G := fun _ => ()) (m := start) (n := 1) (g := ())
    (Q := fun _ G m _ => liveP.inv G m) ⟨⟩
    rfl rfl (by decide +kernel) (by constructor <;> decide +kernel)
    (fun _ m₁ m₂ _ hi hs => by
      show curBytes m₂ 0 0 4 = _ ∧ _
      unfold curBytes; rw [hs.1]; exact hi)
    (fun G₁ m₁ m₂ _ hi ha => hA 0 G₁ m₁ m₂ hi ha)
    (fun _ m₁ _ hi => ⟨0, fun b hb => by cases hb; exact hi.1⟩)
    (fun _ m₁ m₂ bid blk o _ hi _ _ hr => by
      show curBytes m₂ 0 0 4 = _ ∧ _
      unfold curBytes; rw [External.recordAccess_blocks hr]; exact hi)
    (fun _ _ _ _ _ hi => hi)
  rw [hF] at h
  unfold Proto.WP at h
  exact not_safe _ wait_frees h

end IoThreaded.Linux
