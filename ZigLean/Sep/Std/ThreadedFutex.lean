import ZigLean.Sep.Std.ThreadFutexLock
import ZigLean.Sep.Std.ThreadFutexSched
import ZigLean.Sep.Sync.IoFutex
import ZigLean.Sep.Sync.StructRest

/-!
# `Io.Threaded`'s futex slots prove the contract `IoFutexImpl`

`Io.Threaded.Thread.futexWaitUncancelable`, `futexWait` without a timeout and `futexWake` are std's
futex code (`ThreadFutex.lean`), the cancelable wait inside a syscall registration
(`ThreadedSyscall.lean`). `ThreadedFutexCode` is that code in a program's translation, and
`ThreadedFutexCode.impl` is the instance, once for every program, OS and version, down to the OS
futex (OSF-01, OSF-02). A program shows only that its translation is the code
(`tests/roadmap/io-threaded`).

* A wait needs stack for the `timespec` block of the Linux code and the blocks of `Syscall.start`
  (`stackPre`), a wake an unmetered part for the macOS loop (`payUnmetered`).
* `Ready`: the calling thread is not registered with `Io.Threaded` (`SyscallCode.Ready`). Std's
  start of a thread establishes it (`SyscallCode.ready_of_tlsEnter`), and the start memory of the
  program for the main thread (`SyscallCode.ready_main`, and `ready_of_main` in every later state).
  No cancelation request reaches such a thread, so none is pending (`Pending`), and the cancelable wait
  returns `ok`.
* `ThreadedFutexCode.cancelWord`: the cancelable wait at a word next to a lock.
-/

namespace Zig

open Conc Proto FAssn

/-- **The main thread is unregistered** in every state where its record lists the globals themselves
as its `threadlocal` instances (`Mem.mainTls`) and its part has a `Thread.current` that is `null`. -/
theorem SyscallCode.ready_of_main {Tgt : Type} (S : SyscallCode Tgt) {m : Mem} {keys : Array BlockId}
    (hm : m.tlsOf 0 = keys.map fun k => (k, k)) (hk : S.key ∈ keys) {r : Res}
    (h : idleCell S.key r) : S.Ready 0 r m := by
  refine ⟨S.key, ?_, h⟩
  rw [Mem.tlsInstance_toList, hm]
  obtain ⟨⟨k, k'⟩, hf⟩ := Option.isSome_iff_exists.mp (List.find?_isSome
    (xs := (keys.map fun k => (k, k)).toList) (p := (·.1 == S.key)) |>.mpr
    ⟨(S.key, S.key), by simpa using hk, beq_self_eq_true S.key⟩)
  rw [hf]
  have h₁ := List.find?_some hf
  obtain ⟨x, -, hx⟩ := Array.mem_map.mp (Array.mem_toList_iff.mp (List.mem_of_find?_eq_some hf))
  cases hx
  exact congrArg some (eq_of_beq h₁)

/-- **The main thread starts unregistered**: the program's start memory has its `Thread.current`,
which is `null`, for `main`'s part (`FOwned.start_globals_own`), and with it in its part the thread
is ready for a cancelable wait. -/
theorem SyscallCode.ready_main {Tgt : Type} (S : SyscallCode Tgt) {σ : Placement}
    {gs : List (Array Byte × Nat × BlockKind)} (hK0 : ∀ g ∈ gs, g.2.2.mappedLo = 0)
    (hj : gs[S.key]? = some (Enc.encode (none : Option Ptr), 8, .global)) {keys : Array BlockId}
    (hk : S.key ∈ keys) : (Mem.ofGlobals σ gs).Has (idleCell S.key) ∧
      ∀ r, idleCell S.key r → S.Ready 0 r ((Mem.ofGlobals σ gs).mainTls keys) := by
  exact ⟨(Mem.Has.of_global hK0 hj (LawfulEnc.size_encode _) (LawfulEnc.decode_encode _) (by decide)
    (by decide)).mono fun r h => ⟨r, rnil, fun _ => .inr rfl, (rsum_rnil r).symm, h, trivial⟩,
    fun r h => S.ready_of_main (by rw [Mem.mainTls, Mem.tlsOf_setTls _ _ _ _ (by simp),
      ite_eq_left rfl]) hk h⟩

/-- **std's futex wake** in a program's generated code: its target's code. -/
inductive FutexWakeCode (Tgt : Type) where
  | linux (K : LinuxWakeCode Tgt)
  | darwin (K : DarwinWakeCode Tgt)

/-- The futex code of `Io.Threaded` in a program's generated code. -/
structure ThreadedFutexCode (Tgt : Type) where
  sys : SyscallCode Tgt
  /-- `Thread.futexWaitUncancelable`, without a timeout. -/
  waitCode : FutexWaitCode Tgt
  /-- `Thread.futexWait`, without a timeout. -/
  cancelCode : FutexCancelCode sys
  /-- `Thread.futexWake`. -/
  wakeCode : FutexWakeCode Tgt

variable {Tgt γ : Type} {L : FLock γ} {K : FPrim γ} {P : Proto Tgt γ}
  {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop} {A : γ → Prop} {W : Word 32 4}
  {t : ThreadId} {G : ThreadId → γ} {m : Mem} {n : Nat} {g : γ} {c : BitVec 32}
  {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}

namespace FutexWakeCode

/-- The wake: std's function under `Io.futexWake`, whose request is at least one waiter. -/
def wake : FutexWakeCode Tgt → Ptr → BitVec 32 → ConcM Tgt Unit
  | .linux K => K.impl
  | .darwin K => K.impl

theorem wakeOf_impl (impl : Ptr → BitVec 32 → ConcM Tgt Unit) (p : Ptr) (hc : 1 ≤ c.toNat) :
    LinuxWakeCode.wakeOf impl p c = impl p c :=
  ite_eq_right (by rw [beq_iff_eq]; rintro rfl; simp at hc)

/-- `LinuxWakeCode.lock_wp`, `DarwinWakeCode.lock_wp`. -/
theorem lock_wp (C : FutexWakeCode Tgt) (hP : L.Fits K P U ok) (hcost : P.cost = none)
    (hc : 1 ≤ c.toNat) (hcur : m.current = t) (hg : L.ph g = .wake) (hok : ok g)
    (hu : payUnmetered t (L.part g)) (hi : P.inv (upd G t g) m)
    (h : ∀ d, d < n → ∀ G₁ m', m'.current = t → P.inv (upd G₁ t (L.set g .out rnil)) m' →
      Q () G₁ m' d) :
    P.WP t (C.wake L.ptr c) Q G m n := by
  cases C with
  | linux K =>
    have := K.lock_wp hP hcost hc hg hok hi h
    rwa [K.wake_eq, wakeOf_impl _ _ hc] at this
  | darwin K =>
    have := K.lock_wp hP hcost hc hg hok hu hcur hi h
    rwa [K.wake_eq, wakeOf_impl _ _ hc] at this

/-- `LinuxWakeCode.word_wp`, `DarwinWakeCode.word_wp`. -/
theorem word_wp (C : FutexWakeCode Tgt) (hP : L.Fits K P U ok) (hW : W.InRest U A)
    (hap : W.ApartL L.toLockWord) (hcost : P.cost = none) (hc : 1 ≤ c.toNat)
    (hu : payUnmetered t (L.part g))
    (hlive : L.ph g = .gone → ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ →
      t < m₁.threads.size ∧ joinedB m₁ t = false)
    (hcur : m.current = t) (hi : P.inv (upd G t g) m)
    (h : ∀ d, d < n → ∀ G₁ rX m₁ (j : Nat) cs m', G₁ t = g → U G₁ rX m₁ → L.WInv (L.pl G₁) m₁ →
      Min.min (Min.min c.toNat (2 ^ 31 - 1)) (Thread.waitersAt m₁.waiters (W.key m₁)) ≤ j →
      ((Thread.futexWake (W.key m₁) j cs).run { m₁ with current := t }).run =
        some (.ok ((), m')) → L.Inv G₁ rX m' → Q () G₁ m' d) :
    P.WP t (C.wake W.ptr c) Q G m n := by
  cases C with
  | linux K =>
    have := K.word_wp hP hcost hW hap hc hi h
    rwa [K.wake_eq, wakeOf_impl _ _ hc] at this
  | darwin K =>
    have := K.word_wp hP hcost hW hap hc hu hlive hcur hi h
    rwa [K.wake_eq, wakeOf_impl _ _ hc] at this

end FutexWakeCode

namespace ThreadedFutexCode

variable (C : ThreadedFutexCode Tgt)

/-- **`Io.Threaded`'s futex slots are an implementation of the contract** (module doc). -/
def impl : IoFutexImpl Tgt where
  wait _ := C.waitCode.wait
  waitCancelable _ := C.cancelCode.wait
  wake _ := C.wakeCode.wake
  Pending _ _ := False
  Ready := C.sys.Ready
  waitPre := stackPre (24 + C.sys.room)
  waitPre_plain _ _ := .inl
  wakePre := payUnmetered
  wakePre_unmetered _ _ h := h
  waitLock_wp _ hP hcost hc1 he hcur hg hok hpre hi h :=
    C.waitCode.lock_wp hP hcost hc1 he hg hok (hpre.mono (Nat.le_add_right ..)) hcur hi h
  wakeLock_wp _ hP hcost hc hcur hg hok hu hi h := C.wakeCode.lock_wp hP hcost hc hcur hg hok hu hi h
  waitWord_wp _ p hP hW hap hcost hg hcur hpre hi hos hret hrd hUa hlive hUs hUo hlv hlva h :=
    C.waitCode.word_wp hP hcost hW p hg (hpre.mono (Nat.le_add_right ..)) hcur hi
      (fun r _ _ _ _ hc' hi' h' => FLock.wp_wordOsWaitTo hP hW hap p (by rw [FLock.ph_setPart, hg])
        hc' hi' (hos r) (hret r) (hrd r) (hUa r) (hlive r) (hUs r) (hUo r) h' hcost (hlv r) (hlva r)) h
  wakeWord_wp _ hP hW hap hcost hc hu hlive hcur hi h :=
    C.wakeCode.word_wp hP hW hap hcost hc hu hlive hcur hi h
  waitSched_wp _ hcost hns hcur hpre hi hpart hkeep hbytes hread hcmp h :=
    C.waitCode.sched_wp hcost hns hcur (hpre.mono (Nat.le_add_right ..)) hi hpart hkeep hbytes hread
      hcmp h
  waitCancelableSched_wp _ hcost hns hcur hpre hrdy hi hpart hkeep hbytes hread hcmp h :=
    C.cancelCode.sched_wp hcost hns hcur hpre hrdy hi hpart hkeep hbytes hread hcmp
      fun d hd G₁ m' hc hi' => h d hd _ G₁ m' hc hi' (.inl rfl)

/-- **`Io.Threaded`'s cancelable wait at a word next to a lock.** -/
theorem cancelWord : C.impl.CancelWord where
  wait_wp _ p hP hW hap hcost hg hcur hC hdis hpart hpre hrdy hi hos hret hrd hUa hlive hUs hUo _ _
      hlv hlva h := by
    have hs := FLock.setPart_self _ _ ▸ congrArg (FLock.setPart _ _) hpart
    exact C.cancelCode.word_wp hP hcost hW p hg (hpart ▸ hpre _ hC hdis)
      (hpart ▸ hrdy _ _ _ hC hdis ((upd_self _ _ _).trans hs) hcur hi) hcur hi
      (fun r _ _ _ _ hc' hi' h' => FLock.wp_wordOsWaitTo hP hW hap p (by rw [FLock.ph_setPart, hg])
        hc' hi' (fun G₁ m₁ b o hg₁ hc₁ hi₁ ho => hos r G₁ m₁ b o m₁.cancels hg₁ hc₁ hi₁ ho) (hret r)
        (hrd r) (hUa r) (hlive (fun h => h) r) (hUs r) (hUo r) h' hcost (hlv r) (hlva r))
      fun d hd G₁ m' hc hi' => h d (Nat.le_of_lt hd) _ _ G₁ m' hC hdis hc (hs ▸ hi') (.inl ⟨rfl, hd⟩)

end ThreadedFutexCode

end Zig
