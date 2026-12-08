import Proofs.Threadsync.Futex
import ZigLean.Sep.Full.ThreadMutex
import ZigLean.Sep.Full.Parts
import ZigLean.Sep.Full.Mutex
import ZigLean.Sep.Full.LockSteps
import ZigLean.Sep.Full.AutoWP

/-!
# `Thread.Mutex` of `examples/threadsync` as a mutex (`MutexImpl`, 0.15.2, Linux and macOS)

The per-item obligation of `Thread.Mutex` (Zig 0.15.2's std code) in this program's generated
code: `Thread_Mutex_lock` and `Thread_Mutex_unlock` satisfy the mutex contract
(`ZigLean/Sep/Full/Mutex.lean`) for every protocol that has the lock (`FLock.Fits`). The
translation depends on the target (`Proofs/Threadsync/Variant.lean`):

- **Linux** (`FutexImpl`, the committed `Gen.lean`): the program's code is an instance of
  `ThreadMutexCode` (`ZigLean/Sep/Full/ThreadMutex.lean`), which proves the contract once for
  every program: `mutexCode` names the generated functions and proves their equations. Its
  `tryLock` is an acquire `or(1)`, or on aarch64-linux
  (`tests/golden/0.15.2/threadsync/Gen-linux-aarch64.lean`) a weak acquire `cmpxchg` `0 → 1`; the
  same instance text covers both. The contended value is `3`. The per-case instances are in
  `Proofs/Threadsync/MutexCases.lean`.
- **macOS** (`DarwinImpl`): `lock` is `os_unfair_lock_lock` (`Zig.osUnfairLockC`): a loop of an
  acquire `cmpxchg 0 → 1` with a futex wait while the word is `1`; `unlock` the owner check, a
  release `xchg 0` and a wake. The contended value is `1`. This file follows the generated
  control flow with the rules of a lock's code (`ZigLean/Sep/Full/LockRules.lean`).
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.Full Zig.Full.FLock

namespace Threadsync

-- Unification must not unfold `WP` into the generated program.
attribute [local irreducible] Proto.WP

namespace ThreadMutex

variable {γ : Type} {L : FLock γ} {K : FPrim γ} {P : Proto Tgt γ}
  {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}

when_defined Thread_Mutex_FutexImpl_lock

/-- `Thread.Mutex`'s code in this program (`ThreadMutexCode`, Linux `FutexImpl`). `tryLock_eq`
takes the acquire this target's translation has. -/
def mutexCode : ThreadMutexCode Tgt where
  M := Thread_Mutex
  mutexOf := mutexOf
  mutexOf_bytes w := by
    have h : (Enc.encode w).size = 4 := LawfulEnc.size_encode w
    show Enc.fields 4 [(0, Enc.fields 4 [(0, Enc.fields 4 [(0, Enc.encode w)])])] = _
    rw [fields_whole h, fields_whole h, fields_whole h]
  dassert := debug_assert
  dassert_true := rfl
  W := Futex.linuxWake
  σt := Thread_Mutex_FutexImpl_tryLockLocals
  Et := Thread_Mutex_FutexImpl_tryLockExit
  tret := .ret
  tfin
    | .ret v => pure v
    | _ => throw .panic
  tryLock := Thread_Mutex_FutexImpl_tryLock
  tryLock_eq := by
    first
    | exact .inl fun _ => by
        simp only [Thread_Mutex_FutexImpl_tryLock, ThreadMutexCode.tryOrOf, bind_assoc, pure_bind]
        rfl
    | exact .inr fun _ => by
        simp only [Thread_Mutex_FutexImpl_tryLock, ThreadMutexCode.tryCasOf, bind_assoc, pure_bind]
        rfl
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
    rfl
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
    rfl
  F := { σ := Thread_Mutex_FutexImpl_lockLocals, E := Thread_Mutex_FutexImpl_lockExit, ret := .ret,
         fin := fun | .ret => pure () | _ => throw .panic }
  futexLock := Thread_Mutex_FutexImpl_lock
  futexLock_eq _ := by
    simp only [Thread_Mutex_FutexImpl_lock, ThreadMutexCode.futexLockOf, bind_assoc, pure_bind,
      Norm.ite_bind]
    rfl
  FL := { σ := Thread_Mutex_lockLocals, E := Thread_Mutex_lockExit, ret := .ret,
          fin := fun | .ret => pure () }
  lock := Thread_Mutex_lock
  lock_eq _ := by
    simp only [Thread_Mutex_lock, ThreadMutexCode.wrapOf, bind_assoc, pure_bind]
    rfl
  FU := { σ := Thread_Mutex_FutexImpl_unlockLocals, E := Thread_Mutex_FutexImpl_unlockExit,
          ret := .ret, fin := fun | .ret => pure () | _ => throw .panic }
  futexUnlock := Thread_Mutex_FutexImpl_unlock
  futexUnlock_eq _ := by
    simp only [Thread_Mutex_FutexImpl_unlock, ThreadMutexCode.futexUnlockOf, bind_assoc, pure_bind,
      Norm.ite_bind]
    rfl
  FV := { σ := Thread_Mutex_unlockLocals, E := Thread_Mutex_unlockExit, ret := .ret,
          fin := fun | .ret => pure () }
  unlock := Thread_Mutex_unlock
  unlock_eq _ := by
    simp only [Thread_Mutex_unlock, ThreadMutexCode.wrapOf, bind_assoc, pure_bind]
    rfl

/-- `lock` (Linux) by thread `t` at `out` (`g`), at an entry place of the primitive, whose part
pays the loop's ticks from its unmetered fragment: it holds the mutex, with a resource `rL`
(`ThreadMutexCode.lock_wp` at `mutexCode`). -/
theorem lock_wp (hP : L.Fits K P U ok) (hcost : P.cost = none) {p : Ptr} (hp : p = L.ptr)
    (hc : L.c = mutexC) (t : ThreadId) (g : γ) (hg : L.ph g = .out) (hok : ok g)
    (hen : K.enter (K.pl.ph g)) (hu : 0 < (L.part g).gh.ac.frag .unmetered) (_ : Io)
    (G : ThreadId → γ) (m : Mem) (d : Nat) (hi : P.inv (upd G t g) m) :
    P.WP t (Thread_Mutex_lock p) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
      ∃ rL, P.inv (upd G' t (L.set g .holds rL)) m') G m d :=
  mutexCode.lock_wp hP hcost hp hc t g hg hok hen hu ‹_› G m d hi

/-- The actual Linux emitted loop pays each reachable tick from an unmetered caller part;
all remaining caller fragments, including stack resources, keep their exact values. -/
def lockPre : ThreadId → FAssn := payUnmetered

theorem lockPre_unmetered {t : ThreadId} {r : Res} (h : 0 < r.gh.ac.frag .unmetered) :
    lockPre t r := h

theorem lock_wp_resource (hP : L.Fits K P U ok) (hcost : P.cost = none) {p : Ptr} (hp : p = L.ptr)
    (hc : L.c = mutexC) (t : ThreadId) (g : γ) (hg : L.ph g = .out) (hok : ok g)
    (hen : K.enter (K.pl.ph g)) (hu : lockPre t (L.part g)) (io : Io)
    (G : ThreadId → γ) (m : Mem) (d : Nat) (hi : P.inv (upd G t g) m) :
    P.WP t (Thread_Mutex_lock p) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
      ∃ r rL, keepPart t (L.part g) r ∧
        P.inv (upd G' t (L.set (L.setPart g r) .holds rL)) m') G m d :=
  mutexCode.lock_wp_resource hP hcost hp hc t g hg hok hen hu io G m d hi

/-- `unlock` (Linux) by the holder `t` (`g`), the current thread: the owner check passes, and it
goes to `out` (`ThreadMutexCode.unlock_wp` at `mutexCode`). -/
theorem unlock_wp (hP : L.Fits K P U ok) (hcost : P.cost = none) {p : Ptr} (hp : p = L.ptr)
    (hc : L.c = mutexC) (t : ThreadId) (g : γ) (hg : L.ph g = .holds) (hok : ok g) (_ : Io)
    (G : ThreadId → γ) (m : Mem) (d : Nat) (hi : P.inv (upd G t g) m) (hcur : m.current = t) :
    P.WP t (Thread_Mutex_unlock p) (fun _ G' m' d' => d' ≤ d ∧ m'.current = t ∧
      P.inv (upd G' t (L.set g .out rnil)) m') G m d :=
  mutexCode.unlock_wp hP hcost hp hc t g hg hok ‹_› G m d hi hcur

end_when

when_defined Thread_Mutex_DarwinImpl

/-- The loop invariant of `os_unfair_lock_lock`: thread `t` is at `out` (`g`, the first try) or at
`spin` (after a futex wait). The protocol's invariant comes before the disjunction over `g₀`:
`fsym` picks the witness by the disjunction when it comes first (workaround for ledger
#fsym-or-witness-order). -/
def lockInvD (P : Proto Tgt γ) (L : FLock γ) (t : ThreadId) (g : γ) (D : Nat)
    (_ : Thread_Mutex_lockLocals) (G : ThreadId → γ) (m : Mem) (d : Nat) : Prop :=
  d ≤ D ∧ ∃ g₀, P.inv (upd G t g₀) m ∧ (g₀ = g ∨ g₀ = L.set g .spin rnil)

/-- The loop ends when thread `t` holds the mutex. -/
def lockPostD (P : Proto Tgt γ) (L : FLock γ) (t : ThreadId) (g : γ) (D : Nat)
    (r : Bool × Thread_Mutex_lockLocals) (G : ThreadId → γ) (m : Mem) (d : Nat) : Prop :=
  r.1 = false ∧ d < D ∧ m.current = t ∧ ∃ rL, P.inv (upd G t (L.set g .holds rL)) m

/-- One repeat of the loop: the `cmpxchg 0 → 1`; the thread holds the mutex, or it waits at the
futex (a stop, so the depth gets smaller). -/
theorem loopD_body (hP : L.Fits K P U ok) (hcost : P.cost = none) (hc1 : L.c = 1) (t : ThreadId)
    (g : γ) (hg : L.ph g = .out) (hok : ok g) (hen : K.enter (K.pl.ph g)) (D : Nat)
    (s : Thread_Mutex_lockLocals)
    (G : ThreadId → γ) (m : Mem) (d : Nat) (h : lockInvD P L t g D s G m d) :
    P.WP t ((osUnfairLockTry L.ptr : CM Tgt Thread_Mutex_lockLocals Bool).run s) (fun r G' m' d' =>
      if id r.1 then lockInvD P L t g D r.2 G' m' d' ∧
        (d' < d ∨ d' = d ∧ (fun _ => 0) r.2 < (fun (_ : Thread_Mutex_lockLocals) => 0) s)
      else lockPostD P L t g D r G' m' d') G m d := by
  unfold osUnfairLockTry
  fsym [wp_casD hP hc1, wp_waitD hP, L.ph_set, L.set_set, hP.ok_set, lockInvD, lockPostD]

/-- The unticked native macOS lock preserves every actual caller-part assertion as a
spatial frame beside its returned protected resource. No mode/payment admission is needed. -/
theorem lock_wp_part (hP : L.Fits K P U ok) (hcost : P.cost = none) {p : Ptr} (hp : p = L.ptr)
    (hc : L.c = mutexC) (t : ThreadId) (g : γ) (hg : L.ph g = .out) (hok : ok g)
    (hen : K.enter (K.pl.ph g)) (A : FAssn) (hA : A (L.part g)) (_ : Io)
    (G : ThreadId → γ) (m : Mem) (d : Nat) (hi : P.inv (upd G t g) m) :
    P.WP t (Thread_Mutex_lock p) (fun _ G' m' d' => (d' < d ∧ m'.current = t) ∧
      ∃ rL, P.inv (upd G' t (L.set g .holds rL)) m' ∧
        (A ⋆ fun r => r = rL) (L.own (upd G' t (L.set g .holds rL)) m' t)) G m d := by
  subst hp
  have hc1 : L.c = 1 := hc
  refine hP.wp_preservePart (p := .holds) (A := A)
    (B := fun _ _ m' d' => d' < d ∧ m'.current = t) (by decide) hA ?_
  unfold Thread_Mutex_lock osUnfairLockC
  fsym [WP.loop _ _ (lockInvD P L t g d) (fun _ => 0) (lockPostD P L t g d)
    (loopD_body hP hcost hc1 t g hg hok hen d), lockInvD, lockPostD]

/-- This native wrapper performs no emitted tick and preserves the exact arbitrary caller
part. Its profile imposes no payment closure or unmetered guard. -/
def lockPre : ThreadId → FAssn := anyPart

theorem lockPre_unmetered {t : ThreadId} {r : Res} (_ : 0 < r.gh.ac.frag .unmetered) :
    lockPre t r := True.intro

theorem lock_wp_resource (hP : L.Fits K P U ok) (hcost : P.cost = none) {p : Ptr} (hp : p = L.ptr)
    (hc : L.c = mutexC) (t : ThreadId) (g : γ) (hg : L.ph g = .out) (hok : ok g)
    (hen : K.enter (K.pl.ph g)) (_hpre : lockPre t (L.part g)) (io : Io)
    (G : ThreadId → γ) (m : Mem) (d : Nat) (hi : P.inv (upd G t g) m) :
    P.WP t (Thread_Mutex_lock p) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
      ∃ r rL, keepPart t (L.part g) r ∧
        P.inv (upd G' t (L.set (L.setPart g r) .holds rL)) m') G m d := by
  refine WP.mono ?_ (lock_wp_part hP hcost hp hc t g hg hok hen (fun r => r = L.part g)
    rfl io G m d hi)
  rintro _ G' m' d' ⟨⟨hd, hcur⟩, rL, hi', _⟩
  exact ⟨hd, hcur, L.part g, rL, rfl, by simpa only [L.setPart_self] using hi'⟩

/-- `lock` (macOS) by thread `t` at `out` (`g`): it holds the mutex, with a resource `rL`. The
native lock ticks nowhere and needs no caller resource; it takes the Linux rule's unmetered
premise (unused) so that one client proof walks both targets' `Thread_Mutex_lock`. -/
theorem lock_wp (hP : L.Fits K P U ok) (hcost : P.cost = none) {p : Ptr} (hp : p = L.ptr)
    (hc : L.c = mutexC) (t : ThreadId) (g : γ) (hg : L.ph g = .out) (hok : ok g)
    (hen : K.enter (K.pl.ph g)) (_hu : 0 < (L.part g).gh.ac.frag .unmetered) (io : Io)
    (G : ThreadId → γ) (m : Mem) (d : Nat) (hi : P.inv (upd G t g) m) :
    P.WP t (Thread_Mutex_lock p) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
      ∃ rL, P.inv (upd G' t (L.set g .holds rL)) m') G m d :=
  WP.mono (fun _ _ _ _ ⟨⟨hd, hcur⟩, rL, hi', _⟩ => ⟨hd, hcur, rL, hi'⟩)
    (lock_wp_part hP hcost hp hc t g hg hok hen (fun r => r = L.part g) rfl io G m d hi)

/-- `unlock` (macOS) by the holder `t` (`g`), the current thread: it goes to `out`. -/
theorem unlock_wp (hP : L.Fits K P U ok) (hcost : P.cost = none) {p : Ptr} (hp : p = L.ptr)
    (hc : L.c = mutexC) (t : ThreadId) (g : γ) (hg : L.ph g = .holds) (hok : ok g) (_ : Io)
    (G : ThreadId → γ) (m : Mem) (d : Nat) (hi : P.inv (upd G t g) m) (hcur : m.current = t) :
    P.WP t (Thread_Mutex_unlock p) (fun _ G' m' d' => d' ≤ d ∧ m'.current = t ∧
      P.inv (upd G' t (L.set g .out rnil)) m') G m d := by
  subst hp
  have hc1 : L.c = 1 := hc
  obtain ⟨rX, hiL, -⟩ := (hP.inv _ _).mp hi
  have hrun := hiL.w.ownerCheck (t := t)
    (by show L.ph (upd G t g t) = _; rw [upd_self]; exact hg) hcur
  unfold Thread_Mutex_unlock osUnfairUnlockC
  fsym [WP.liftMem_pure (x := Thread.mutexOwnerCheck L.ptr) hrun rfl,
    wp_xchgRel hP hc1, wp_wakeOn hP, threadFutexWakeC_eq,
    L.ph_set, L.set_set, hP.ok_set]

end_when

end ThreadMutex

/-- **`Thread.Mutex` of this program is a mutex** (`MutexImpl`), on Linux and on macOS. -/
def threadMutex : MutexImpl Tgt where
  lock p _ := Thread_Mutex_lock p
  unlock p _ := Thread_Mutex_unlock p
  c := mutexC
  lock_pre := ThreadMutex.lockPre
  lock_post := keepPart
  lock_unmetered_pre _ _ := ThreadMutex.lockPre_unmetered
  lock_unmetered_post _ _ _ _ hr := hr
  lock_wp_resource hP hcost := ThreadMutex.lock_wp_resource hP hcost
  unlock_wp hP hcost := ThreadMutex.unlock_wp hP hcost

end Threadsync
