import ZigLean.Sep.Std.ThreadFutexLock
import ZigLean.Sep.Sync.Mutex
import ZigLean.Sep.Sync.LockSteps
import ZigLean.Sep.Thread.StackPart

/-!
# `Thread.Mutex` (`FutexImpl`) as a mutex (`MutexImpl`), once for every program

`Thread.Mutex` with its Linux `FutexImpl` (Zig 0.15.2: the x86_64 and aarch64 Linux translations) is the same code in
every program that uses it, up to names and one target delta: `tryLock` is an acquire `or(1)` on
x86 (`tryOrOf`) and a weak acquire `cmpxchg 0 → 1` elsewhere (`tryCasOf`; aarch64-linux).
`ThreadMutexCode Tgt` is that code passed as parameters, as `IoMutexCode` is for `Io.Mutex`: the
program's `Thread.Mutex` value with the word `w` (`mutexOf`; the word is the whole value), its
functions with their unfolding equations over the code's normal form (`tryLock` with the shape
predicate `tryLock_eq` over both acquires, `lockSlow` with its loop, `FutexImpl.lock`/`unlock`,
the `Thread.Mutex` wrappers), the generated matches on their exits as continuations with their
values at the exits the code takes, the program's `debug.assert` (`dassert_true`) and its
`Thread.Futex.wake` (`LinuxWakeCode`). The contended value of the word is `3` (`c`).

`ThreadMutexCode.impl` proves the mutex contract (`ZigLean/Sep/Sync/Mutex.lean`) once, for every
target type and every protocol that has the lock (`FLock.Fits`), from the rules of a lock's code
(`ZigLean/Sep/Sync/LockRules.lean`); each function is walked by `fsym` from the field equations.
A program instantiates it with its names and `rfl`/`simp` proofs of the equations
(`Proofs/Threadsync/ThreadMutex.lean`, `Proofs/Threadsync/MutexCases.lean`). macOS's
`DarwinImpl` (over the OS rows `os_unfair_lock_*`, premise OSL-01: in-use state `1`, whose bytes
are opaque) is the second code structure of this file, `DarwinMutexCode`, with its own
representation and resource proof; both give a `MutexImpl`, the one contract clients use.
-/

namespace Zig

open Conc Proto FLock

/-- A struct of one part that fills it: its encoding is the part's (an instance's
`mutexOf_bytes`). -/
theorem fields_whole {N : Nat} {cs : Array Byte} (hs : cs.size = N) :
    Enc.fields N [(0, cs)] = cs := by
  have hle : 0 + cs.size ≤ (Array.replicate N Byte.undef).size := by simp [hs]
  show writeBytes (Array.replicate N .undef) 0 cs = cs
  apply Array.ext_getElem?
  intro i
  rw [writeBytes_getElem? _ 0 cs hle i]
  by_cases hi : i < cs.size
  · simp [hi]
  · simp only [Nat.zero_le, true_and, Nat.zero_add, hi, ↓reduceIte]
    rw [Array.getElem?_eq_none (by simp; omega), Array.getElem?_eq_none (by omega)]

namespace ThreadMutexCode

variable {Tgt σ E : Type}

/-- The word's states of `Thread.Mutex.FutexImpl`: `unlocked`, `locked`, `contended` (`3`). -/
def states : LockWord.States (BitVec 32) where
  unl := 0
  one := 1
  two := 3
  c := 3
  bits0 := rfl
  bits1 := rfl
  bits2 := rfl
  dec0 := rfl
  dec1 := rfl
  dec2 := rfl
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

/-- The contended value of `FutexImpl`'s word. -/
abbrev c : Nat := 3

/-- `tryLock` on x86 in normal form: `or(1)` with an acquire; the lock is taken when the old
value's bit 0 was clear. `fin` is the generated match on the function's exit. -/
def tryOrOf [Inhabited σ] (ret : Bool → E) (fin : E → ConcM Tgt Bool) (p : Ptr) :
    ConcM Tgt Bool := do
  let e ← StateT.run' ((do
      let v ← atomicRmwC RmwOp.or false AtomicOrder.acquire 4 p (1 : BitVec 32)
      pure (ret ((if (v &&& (1 : BitVec 32)) != (0 : BitVec 32) then 1 else 0 : BitVec 1) ==
        (0 : BitVec 1)))) : CM Tgt σ E) default
  fin e

/-- `tryLock` off x86 in normal form: a weak acquire `cmpxchg 0 → 1`; the lock is taken when it
succeeded. -/
def tryCasOf [Inhabited σ] (ret : Bool → E) (fin : E → ConcM Tgt Bool) (p : Ptr) :
    ConcM Tgt Bool := do
  let e ← StateT.run' ((do
      let r ← cmpxchgWeakC AtomicOrder.acquire AtomicOrder.relaxed 4 p (0 : BitVec 32)
        (1 : BitVec 32)
      pure (ret r.isNone)) : CM Tgt σ E) default
  fin e

/-- `lockSlow`'s loop body in normal form: the loop-entry tick, `xchg(3)` with an acquire, and the
call of `Thread.Futex.wait(p, 3)` (`fw`) if the word was not `unlocked`. -/
def bodyOf (fw : Ptr → BitVec 32 → ConcM Tgt Unit) (rep stop : E) (p : Ptr) : CM Tgt σ E := do
  callMC tick
  let v ← atomicRmwC RmwOp.xchg false AtomicOrder.acquire 4 p (3 : BitVec 32)
  if v != (0 : BitVec 32) then do
    let _ ← callC (fw p (3 : BitVec 32))
    pure rep
  else pure stop

/-- `lockSlow` in normal form: a relaxed load, the call of `Thread.Futex.wait(p, 3)` (`fw`) if the
word was `3`, then the loop and `k`, the generated match after it; `fin` is the one on the
function's exit. -/
def slowOf [Inhabited σ] (fw : Ptr → BitVec 32 → ConcM Tgt Unit) (body : Ptr → CM Tgt σ E)
    (again : E → Bool) (k : E → CM Tgt σ E) (fin : E → ConcM Tgt Unit) (p : Ptr) :
    ConcM Tgt Unit := do
  let e ← StateT.run' ((do
      let v ← atomicLoadC (n := 32) AtomicOrder.relaxed 4 p
      if v == (3 : BitVec 32) then do
        let _ ← callC (fw p (3 : BitVec 32))
        let y ← loop (body p) again
        k y
      else do
        let y ← loop (body p) again
        k y) : CM Tgt σ E) default
  fin e

/-- `FutexImpl.lock` in normal form: `tryLock`, and `lockSlow` if it failed. -/
def futexLockOf [Inhabited σ] (tryL : Ptr → ConcM Tgt Bool) (slow : Ptr → ConcM Tgt Unit)
    (ret : E) (fin : E → ConcM Tgt Unit) (p : Ptr) : ConcM Tgt Unit := do
  let e ← StateT.run' ((do
      let b ← callC (tryL p)
      if !b then do
        let _ ← callC (slow p)
        pure ret
      else pure ret) : CM Tgt σ E) default
  fin e

/-- `FutexImpl.unlock` in normal form: the owner check, `xchg(0)` with a release, the program's
`debug.assert` that the word was not `unlocked`, and the futex wake of one waiter (`wake`) if it
was `3`. -/
def futexUnlockOf [Inhabited σ] (dassert : Bool → Result Unit)
    (wake : Ptr → BitVec 32 → ConcM Tgt Unit) (ret : E) (fin : E → ConcM Tgt Unit) (p : Ptr) :
    ConcM Tgt Unit := do
  mutexOwnerCheck p
  let e ← StateT.run' ((do
      let v ← atomicRmwC RmwOp.xchg false AtomicOrder.release 4 p (0 : BitVec 32)
      let _ ← callRC (dassert (v != (0 : BitVec 32)))
      if v == (3 : BitVec 32) then do
        let _ ← callC (wake p (1 : BitVec 32))
        pure ret
      else pure ret) : CM Tgt σ E) default
  fin e

/-- `Thread.Mutex.lock`/`unlock` in normal form: the call of the implementation's function
(`inner`). -/
def wrapOf [Inhabited σ] (inner : Ptr → ConcM Tgt Unit) (ret : E) (fin : E → ConcM Tgt Unit)
    (p : Ptr) : ConcM Tgt Unit := do
  let e ← StateT.run' ((do
      let _ ← callC (inner p)
      pure ret) : CM Tgt σ E) default
  fin e

end ThreadMutexCode

/-- A generated function's locals and exits with its return `ret`, and the generated match on its
exit (`fin`). -/
structure UnitFrame (Tgt : Type) where
  σ : Type
  [inh : Inhabited σ]
  E : Type
  ret : E
  fin : E → ConcM Tgt Unit
  fin_ret : fin ret = pure () := by rfl

attribute [instance] UnitFrame.inh

/-- A function that only calls another one is that function, so a contract over the called function's
code serves the caller too: `ret` is the caller's exit, `fin` the generated match on it. -/
theorem wrapV_eq {σ E α : Type} [Inhabited σ] (x : ConcM Tgt α) (ret : α → E)
    (fin : E → ConcM Tgt α) (h : ∀ v, fin (ret v) = pure v) :
    (do let e ← StateT.run' ((do let v ← callC x; pure (ret v)) : CM Tgt σ E) default; fin e) =
      x := by
  simp only [callC, StateT.run'_eq, StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc,
    pure_bind, map_pure, map_bind, h, bind_pure]

/-- `wrapV_eq` for a function that returns nothing. -/
theorem UnitFrame.wrapOf_eq (F : UnitFrame Tgt) (inner : Ptr → ConcM Tgt Unit) (p : Ptr) :
    ThreadMutexCode.wrapOf (σ := F.σ) inner F.ret F.fin p = inner p :=
  wrapV_eq (inner p) (fun _ => F.ret) F.fin fun _ => F.fin_ret

/-- `Thread.Mutex`'s (`FutexImpl`) code in a program's generated code (module doc). -/
structure ThreadMutexCode (Tgt : Type) where
  /-- `Thread.Mutex` with the word `w`: the word is the whole value. -/
  M : Type
  [encM : Enc M]
  mutexOf : BitVec 32 → M
  mutexOf_bytes : ∀ w, Enc.encode (mutexOf w) = Enc.encode w
  /-- The program's `debug.assert`. -/
  dassert : Bool → Result Unit
  dassert_true : dassert true = pure ()
  /-- The program's `Thread.Futex.wake` and `Thread.Futex.wait`. -/
  W : LinuxWakeCode Tgt
  FW : LinuxWaitCode Tgt
  /-- `tryLock`: its locals and exits, the generated match on its exit, and its code (one of the
  two acquires). -/
  σt : Type
  [inht : Inhabited σt]
  Et : Type
  tret : Bool → Et
  tfin : Et → ConcM Tgt Bool
  tfin_ret : ∀ v, tfin (tret v) = pure v := by intros; rfl
  tryLock : Ptr → ConcM Tgt Bool
  tryLock_eq : (∀ p, tryLock p = ThreadMutexCode.tryOrOf (σ := σt) tret tfin p) ∨
    (∀ p, tryLock p = ThreadMutexCode.tryCasOf (σ := σt) tret tfin p)
  /-- `lockSlow`: its locals and exits (the return, the loop's end and repeat), the loop body, the
  generated matches after the loop and on the function's exit. -/
  σs : Type
  [inhs : Inhabited σs]
  Es : Type
  sret : Es
  stop : Es
  rep : Es
  again : Es → Bool
  again_rep : again rep = true := by rfl
  again_stop : again stop = false := by rfl
  body : Ptr → CM Tgt σs Es
  body_eq : ∀ p, body p = ThreadMutexCode.bodyOf FW.wait rep stop p
  sk : Es → CM Tgt σs Es
  sk_stop : sk stop = pure sret := by rfl
  sfin : Es → ConcM Tgt Unit
  sfin_ret : sfin sret = pure () := by rfl
  lockSlow : Ptr → ConcM Tgt Unit
  lockSlow_eq : ∀ p, lockSlow p = ThreadMutexCode.slowOf FW.wait body again sk sfin p
  /-- `FutexImpl.lock` and `Thread.Mutex.lock`. -/
  F : UnitFrame Tgt
  futexLock : Ptr → ConcM Tgt Unit
  futexLock_eq : ∀ p, futexLock p =
    ThreadMutexCode.futexLockOf (σ := F.σ) tryLock lockSlow F.ret F.fin p
  FL : UnitFrame Tgt
  lock : Ptr → ConcM Tgt Unit
  lock_eq : ∀ p, lock p = ThreadMutexCode.wrapOf (σ := FL.σ) futexLock FL.ret FL.fin p
  /-- `FutexImpl.unlock` and `Thread.Mutex.unlock`. -/
  FU : UnitFrame Tgt
  futexUnlock : Ptr → ConcM Tgt Unit
  futexUnlock_eq : ∀ p, futexUnlock p =
    ThreadMutexCode.futexUnlockOf (σ := FU.σ) dassert W.wake FU.ret FU.fin p
  FV : UnitFrame Tgt
  unlock : Ptr → ConcM Tgt Unit
  unlock_eq : ∀ p, unlock p = ThreadMutexCode.wrapOf (σ := FV.σ) futexUnlock FV.ret FV.fin p

namespace ThreadMutexCode

attribute [instance] ThreadMutexCode.encM ThreadMutexCode.inht ThreadMutexCode.inhs

variable {Tgt : Type} (C : ThreadMutexCode Tgt) {γ : Type} {L : FLock γ} {K : FPrim γ}
  {P : Proto Tgt γ} {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}

/-- `tryLock` by thread `t` at `out` (`g`), at an entry place of the primitive: `true` and `t`
holds the mutex, or `false` and `t` is at `f`: `spin` (it goes on in `lock`), or `out` (it gives
up). -/
theorem tryLock_wp {f : LPh} (hf : f = .spin ∨ f = .out) (hP : L.Fits K P U ok)
    (hcost : P.cost = none) (hc : L.c = c) {p : Ptr}
    (hp : p = L.ptr) (t : ThreadId) (g : γ) (hg : L.ph g = .out) (hok : ok g)
    (hen : K.enter (K.pl.ph g)) (G : ThreadId → γ)
    (m : Mem) (d : Nat) (hi : P.inv (upd G t g) m) :
    P.WP t (C.tryLock p) (fun r G' m' d' => d' < d ∧ m'.current = t ∧
      ((r = true ∧ ∃ rL, P.inv (upd G' t (L.set g .holds rL)) m') ∨
       (r = false ∧ P.inv (upd G' t (L.set g f rnil)) m'))) G m d := by
  subst hp
  have : L.HasWord := ⟨by rw [hc]; decide⟩
  obtain h | h := C.tryLock_eq <;> rw [h]
  · rw [tryOrOf]
    fsym [wp_orLock hf hP hc, L.ph_set, L.set_set, hP.ok_set, C.tfin_ret]
  · rw [tryCasOf]
    fsym [wp_casWeakLock hf hP (by rw [hc]; decide), L.ph_set, L.set_set, hP.ok_set, C.tfin_ret]

/-- The loop invariant of `lockSlow`: thread `t` is at `spin`. -/
def lockInv (P : Proto Tgt γ) (L : FLock γ) (t : ThreadId) (g : γ) (D : Nat) (_ : C.σs)
    (G : ThreadId → γ) (m : Mem) (d : Nat) : Prop :=
  d < D ∧ m.current = t ∧ P.inv (upd G t (L.set g .spin rnil)) m

/-- The loop of `lockSlow` ends when thread `t` holds the mutex. -/
def lockPost (P : Proto Tgt γ) (L : FLock γ) (t : ThreadId) (g : γ) (D : Nat) (r : C.Es × C.σs)
    (G : ThreadId → γ) (m : Mem) (d : Nat) : Prop :=
  r.1 = C.stop ∧ d < D ∧ m.current = t ∧ ∃ rL, P.inv (upd G t (L.set g .holds rL)) m

/-- The caller part `FutexImpl.lock` admits: room for the `timespec` block std's translated
`Thread.Futex.wait` pushes (`LinuxWaitCode`: `allocStack 16 8`, `stackCharge 16 8 = 24`) on a
Plain part or a stack token (`stackPre`); its unmetered fragment pays the loop's ticks. -/
abbrev lockPre : ThreadId → FAssn := stackPre 24

/-- `lockSlow`'s call of `Thread.Futex.wait(p, 3)` (`LinuxWaitCode.wait_wp`) by thread `t` at
`spin` whose part admits the `timespec` block (`lockPre`): the block's push, its store and its
`free` are steps of `t` on its own part (`Fits.wp_liftPartLiveCur`, `Fits.wp_liftPartLive`: the
protocol keeps them, `FLock.PartStep`), between them the OS wait at the lock's word
(`wp_osWait`); it goes on at `spin` with its part, at a smaller depth. -/
theorem wait_wp (hP : L.Fits K P U ok) (hcost : P.cost = none) (hc : L.c = c)
    (t : ThreadId) (g : γ) (hok : ok g) (hpre : lockPre t (L.part g))
    {G : ThreadId → γ} {m : Mem} {n : Nat} (hcur : m.current = t)
    (hi : P.inv (upd G t (L.set g .spin rnil)) m)
    {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, k < n → ∀ G₁ m', m'.current = t → P.inv (upd G₁ t (L.set g .spin rnil)) m' →
      Q () G₁ m' k) :
    P.WP t (C.FW.wait L.ptr (3 : BitVec 32)) Q G m n := by
  have hpart : L.part (L.set g .spin rnil) = L.part g := L.part_set _ _ _
  exact FutexWaitCode.lock_wp (.linux C.FW) hP hcost (by rw [hc]; decide) (by rw [hc]; rfl)
    (L.ph_set _ _ _) ((hP.ok_set _ _ _).mpr hok) (by rw [hpart]; exact hpre) hcur hi h

/-- One repeat of `lockSlow`'s loop: `xchg(3)`; the thread holds the mutex, or it waits at the
futex (a stop, so the depth gets smaller). -/
theorem body_wp (hP : L.Fits K P U ok) (hcost : P.cost = none) (hc : L.c = c)
    (t : ThreadId) (g : γ) (hok : ok g) (hpre : lockPre t (L.part g))
    (D : Nat) (s : C.σs) (G : ThreadId → γ) (m : Mem) (d : Nat) (h : C.lockInv P L t g D s G m d) :
    P.WP t ((C.body L.ptr).run s) (fun r G' m' d' =>
      if C.again r.1 then C.lockInv P L t g D r.2 G' m' d' ∧
        (d' < d ∨ d' = d ∧ (fun _ => 0) r.2 < (fun (_ : C.σs) => 0) s)
      else C.lockPost P L t g D r G' m' d') G m d := by
  obtain ⟨hD, hcur, hi⟩ := h
  have hS : states.c = L.c := hc.symm
  have hu : 0 < (L.part g).gh.ac.frag .unmetered := stackPre.unmetered hpre
  rw [C.body_eq, bodyOf]
  fsym [hP.wp_tick_unmetered, wp_xchgLockOn hP states hS (.inl rfl),
    C.wait_wp hP hcost hc t g hok hpre, atomicRmwC_eq,
    L.part_set, L.ph_set, L.set_set, hP.ok_set, states,
    lockInv, lockPost, C.again_rep, C.again_stop]

/-- `lockSlow` by thread `t` at `spin`: it holds the mutex. -/
theorem lockSlow_wp (hP : L.Fits K P U ok) (hcost : P.cost = none) (hc : L.c = c) {p : Ptr}
    (hp : p = L.ptr) (t : ThreadId) (g : γ) (hok : ok g) (hpre : lockPre t (L.part g))
    (G : ThreadId → γ) (m : Mem) (d : Nat)
    (hi : P.inv (upd G t (L.set g .spin rnil)) m) :
    P.WP t (C.lockSlow p) (fun _ G' m' d' => d' < d ∧
      m'.current = t ∧ ∃ rL, P.inv (upd G' t (L.set g .holds rL)) m') G m d := by
  subst hp
  have : L.HasWord := ⟨by rw [hc]; decide⟩
  rw [C.lockSlow_eq, slowOf]
  fsym [wp_loadLock hP (by rw [hc]; decide) (g := L.set g .spin rnil),
    C.wait_wp hP hcost hc t g hok hpre,
    WP.loop _ _ (C.lockInv P L t g d) (fun _ => 0) (C.lockPost P L t g d)
      (C.body_wp hP hcost hc t g hok hpre d),
    L.ph_set, L.set_set, hP.ok_set,
    lockInv, lockPost, C.sk_stop, C.sfin_ret]

/-- `FutexImpl.lock` by thread `t` at `out` (`g`), at an entry place of the primitive: it holds
the mutex. -/
theorem futexLock_wp (hP : L.Fits K P U ok) (hcost : P.cost = none) (hc : L.c = c) {p : Ptr}
    (hp : p = L.ptr) (t : ThreadId) (g : γ) (hg : L.ph g = .out) (hok : ok g)
    (hen : K.enter (K.pl.ph g)) (hpre : lockPre t (L.part g)) (G : ThreadId → γ)
    (m : Mem) (d : Nat) (hi : P.inv (upd G t g) m) :
    P.WP t (C.futexLock p) (fun _ G' m' d' => d' < d ∧
      m'.current = t ∧ ∃ rL, P.inv (upd G' t (L.set g .holds rL)) m') G m d := by
  subst hp
  rw [C.futexLock_eq, futexLockOf]
  fsym [C.tryLock_wp (.inl rfl) hP hcost hc rfl t g hg hok hen,
    C.lockSlow_wp hP hcost hc rfl t g hok hpre, C.F.fin_ret]

/-- `lock` by thread `t` at `out` (`g`), at an entry place of the primitive, whose part admits the
`timespec` block and pays the loop's ticks (`lockPre`): it holds the mutex, with a resource `rL`,
and its part is as before. -/
theorem lock_wp (hP : L.Fits K P U ok) (hcost : P.cost = none) {p : Ptr} (hp : p = L.ptr)
    (hc : L.c = c) (t : ThreadId) (g : γ) (hg : L.ph g = .out) (hok : ok g)
    (hen : K.enter (K.pl.ph g)) (hpre : lockPre t (L.part g)) (_ : Io)
    (G : ThreadId → γ) (m : Mem) (d : Nat) (hi : P.inv (upd G t g) m) :
    P.WP t (C.lock p) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
      ∃ rL, P.inv (upd G' t (L.set g .holds rL)) m') G m d := by
  subst hp
  rw [C.lock_eq, wrapOf]
  fsym [C.futexLock_wp hP hcost hc rfl t g hg hok hen hpre, C.FL.fin_ret]

/-- The lock admits a caller part with room for the `timespec` block (`lockPre`); it returns the
caller's part exactly (every stack block it pushes is freed before it returns). -/
theorem lock_wp_resource (hP : L.Fits K P U ok) (hcost : P.cost = none) {p : Ptr}
    (hp : p = L.ptr) (hc : L.c = c) (t : ThreadId) (g : γ) (hg : L.ph g = .out) (hok : ok g)
    (hen : K.enter (K.pl.ph g)) (hu : lockPre t (L.part g)) (io : Io)
    (G : ThreadId → γ) (m : Mem) (d : Nat) (hi : P.inv (upd G t g) m) :
    P.WP t (C.lock p) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
      ∃ r rL, keepPart t (L.part g) r ∧
        P.inv (upd G' t (L.set (L.setPart g r) .holds rL)) m') G m d := by
  refine WP.mono ?_ (C.lock_wp hP hcost hp hc t g hg hok hen hu io G m d hi)
  rintro _ G' m' d' ⟨hd, hcur, rL, hi'⟩
  exact ⟨hd, hcur, L.part g, rL, rfl, by simpa only [L.setPart_self] using hi'⟩

/-- `unlock`'s wake of one waiter (`LinuxWakeCode.wake_wp`, down to the OS wake `wp_osWake`), by
thread `t` at `wake` (`g`): it goes on at `out`. -/
theorem wake_wp (hP : L.Fits K P U ok) (hcost : P.cost = none) {t : ThreadId}
    {G : ThreadId → γ} {m : Mem} {n : Nat} {g : γ} (hg : L.ph g = .wake) (hok : ok g)
    (hi : P.inv (upd G t g) m) {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, k < n → ∀ G₁ m', m'.current = t →
      P.inv (upd G₁ t (L.set g .out rnil)) m' → Q () G₁ m' k) :
    P.WP t (C.W.wake L.ptr (1 : BitVec 32)) Q G m n :=
  C.W.lock_wp hP hcost (by decide) hg hok hi h

/-- `unlock` by the holder `t` (`g`), the current thread: the owner check passes, and it goes to
`out`. -/
theorem unlock_wp (hP : L.Fits K P U ok) (hcost : P.cost = none) {p : Ptr} (hp : p = L.ptr)
    (hc : L.c = c) (t : ThreadId) (g : γ) (hg : L.ph g = .holds) (hok : ok g) (_ : Io)
    (G : ThreadId → γ) (m : Mem) (d : Nat) (hi : P.inv (upd G t g) m) (hcur : m.current = t) :
    P.WP t (C.unlock p) (fun _ G' m' d' => d' ≤ d ∧ m'.current = t ∧
      P.inv (upd G' t (L.set g .out rnil)) m') G m d := by
  subst hp
  have hS : states.c = L.c := hc.symm
  have := states.hasWord hS
  obtain ⟨rX, hiL, -⟩ := (hP.inv _ _).mp hi
  have hrun := hiL.w.ownerCheck (t := t)
    (by show L.ph (upd G t g t) = _; rw [upd_self]; exact hg) hcur
  rw [C.unlock_eq, wrapOf, C.futexUnlock_eq, futexUnlockOf]
  unfold mutexOwnerCheck
  fsym [WP.liftMem_pure (x := Thread.mutexOwnerCheck L.ptr) hrun rfl,
    WP.liftMem_pure (x := StateT.lift (C.dassert true)) (by rw [C.dassert_true]; rfl) rfl,
    wp_xchgUnlockOn hP states hS, C.wake_wp hP hcost,
    atomicRmwC_eq, L.ph_set, L.set_set, hP.ok_set, states, C.FU.fin_ret, C.FV.fin_ret]

/-- **`Thread.Mutex` (`FutexImpl`) is a mutex** (`MutexImpl`), in every program whose code it
is: `lock` admits a part with room for the `timespec` block of its futex wait (`lockPre`) and
keeps the caller's part. -/
def impl : MutexImpl Tgt where
  lock p _ := C.lock p
  unlock p _ := C.unlock p
  c := c
  lock_pre := lockPre
  lock_post := keepPart
  lock_plain_pre _ _ := .inl
  lock_plain_post _ _ _ _ hr := hr
  lock_wp_resource hP hcost _ hp hc t g hg hok hen hu io _ :=
    C.lock_wp_resource hP hcost hp hc t g hg hok hen hu io
  unlock_pre := anyPart
  unlock_unmetered_pre _ _ _ := trivial
  unlock_wp hP hcost _ hp hc t g hg hok _ io _ := C.unlock_wp hP hcost hp hc t g hg hok io

end ThreadMutexCode

/-! ## `Thread.Mutex` (`DarwinImpl`): `os_unfair_lock`

On macOS `Thread.Mutex` is `DarwinImpl`: `Thread.Mutex.lock` and `unlock` call
`DarwinImpl.lock` and `unlock`, which are one call each of the C functions
`os_unfair_lock_lock`/`os_unfair_lock_unlock`, OS rows whose contract is the premise OSL-01
(`ZigLean/Os/UnfairLock.lean`: an acquire try from `0`, else the recursion check and a sleep
while the lock is in use; the owner check, a release to `0` and a wake of one waiter). The word is
`0` while the lock is free; in use it holds the lock's handle bytes (`unfairHeld`), so no literal
held value is promised: the one in-use state is `c = 1` (`LockWord.Bytes`). The native lock ticks
nowhere: it needs no caller resource (`anyPart`) and keeps the caller's part.

`FLock.wp_osUnfairLock` and `FLock.wp_osUnfairUnlock` are the rules of the two rows at the word of
any lock, from the rules of their operations. `DarwinMutexCode Tgt` is std's code passed as
parameters: the program's `Thread.Mutex` value with the integer word `w` (`mutexOf`, over
`oul._os_unfair_lock_opaque`; a program builds it free, `mutexOf 0`) and the four wrappers with
their unfolding equations (`ThreadMutexCode.wrapOf`); `DarwinMutexCode.impl` proves the mutex
contract once. -/

namespace DarwinMutexCode

/-- The one in-use state of `os_unfair_lock`'s word (`LockWord.Bytes`: its bytes are the lock's
handle bytes, not the integer `1`). -/
abbrev c : Nat := 1

end DarwinMutexCode

namespace FLock

variable {Tgt γ : Type} {L : FLock γ} {K : FPrim γ} {P : Proto Tgt γ}
  {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}

/-- The loop invariant of `os_unfair_lock_lock`: thread `t` is at `out` (`g`, the first try) or at
`spin` (after a sleep). -/
def unfairInv {σ : Type} (P : Proto Tgt γ) (L : FLock γ) (t : ThreadId) (g : γ) (D : Nat)
    (_ : σ) (G : ThreadId → γ) (m : Mem) (d : Nat) : Prop :=
  d ≤ D ∧ ∃ g₀, (g₀ = g ∨ g₀ = L.set g .spin rnil) ∧ P.inv (upd G t g₀) m

/-- The loop ends when thread `t` holds the lock. -/
def unfairPost {σ : Type} (P : Proto Tgt γ) (L : FLock γ) (t : ThreadId) (g : γ) (D : Nat)
    (r : Bool × σ) (G : ThreadId → γ) (m : Mem) (d : Nat) : Prop :=
  r.1 = false ∧ d < D ∧ m.current = t ∧ ∃ rL, P.inv (upd G t (L.set g .holds rL)) m

/-- One repeat of the loop: the acquire try; the thread holds the lock, or it passes the
recursion check and sleeps while the lock is in use (a stop, so the depth gets smaller). -/
theorem unfair_body {σ : Type} (hP : L.Fits K P U ok) (hcost : P.cost = none) (hc1 : L.c = 1)
    (t : ThreadId) (g : γ) (hg : L.ph g = .out) (hok : ok g) (hen : K.enter (K.pl.ph g)) (D : Nat)
    (s : σ) (G : ThreadId → γ) (m : Mem) (d : Nat) (h : unfairInv P L t g D s G m d) :
    P.WP t ((osUnfairLockTry L.ptr : CM Tgt σ Bool).run s) (fun r G' m' d' =>
      if id r.1 then unfairInv P L t g D r.2 G' m' d' ∧
        (d' < d ∨ d' = d ∧ (fun _ => 0) r.2 < (fun (_ : σ) => 0) s)
      else unfairPost P L t g D r G' m' d') G m d := by
  unfold osUnfairLockTry
  have : L.HasWord := ⟨by omega⟩
  fsym [wp_unfairTry hP hc1, wp_recursionCheck hP, wp_unfairWait hP hc1, L.ph_set, L.set_set,
    hP.ok_set, unfairInv, unfairPost]

/-- **`os_unfair_lock_lock`** (premise OSL-01) at the lock's word, by thread `t` at `out` (`g`), at
an entry place of the primitive: it holds the lock. -/
theorem wp_osUnfairLock (hP : L.Fits K P U ok) (hcost : P.cost = none) (hc1 : L.c = 1)
    {t : ThreadId} {g : γ} (hg : L.ph g = .out) (hok : ok g) (hen : K.enter (K.pl.ph g))
    {G : ThreadId → γ} {m : Mem} {d : Nat} (hi : P.inv (upd G t g) m) :
    P.WP t (Os.Darwin.os_unfair_lock_lock L.ptr) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
      ∃ rL, P.inv (upd G' t (L.set g .holds rL)) m') G m d := by
  unfold Os.Darwin.os_unfair_lock_lock
  fsym [WP.loop _ _ (unfairInv P L t g d) (fun _ => 0) (unfairPost P L t g d)
    (unfair_body hP hcost hc1 t g hg hok hen d), unfairInv, unfairPost]

/-- **`os_unfair_lock_unlock`** (premise OSL-01) at the lock's word, by the holder `t` (`g`), the
current thread: the owner check passes, and it goes to `out`. -/
theorem wp_osUnfairUnlock (hP : L.Fits K P U ok) (hcost : P.cost = none) (hc1 : L.c = 1)
    {t : ThreadId} {g : γ} (hg : L.ph g = .holds) (hok : ok g)
    {G : ThreadId → γ} {m : Mem} {d : Nat} (hi : P.inv (upd G t g) m) (hcur : m.current = t) :
    P.WP t (Os.Darwin.os_unfair_lock_unlock L.ptr) (fun _ G' m' d' => d' ≤ d ∧ m'.current = t ∧
      P.inv (upd G' t (L.set g .out rnil)) m') G m d := by
  have : L.HasWord := ⟨by rw [hc1]; decide⟩
  obtain ⟨rX, hiL, -⟩ := (hP.inv _ _).mp hi
  have hrun := hiL.w.ownerCheck (t := t)
    (by show L.ph (upd G t g t) = _; rw [upd_self]; exact hg) hcur
  unfold Os.Darwin.os_unfair_lock_unlock mutexOwnerCheck
  fsym [WP.liftMem_pure (x := Thread.mutexOwnerCheck L.ptr) hrun rfl,
    wp_unfairRelease hP hc1, wp_unfairWake hP, L.ph_set, L.set_set, hP.ok_set]

end FLock

/-- `Thread.Mutex`'s (`DarwinImpl`) code in a program's generated code (section doc). -/
structure DarwinMutexCode (Tgt : Type) where
  /-- `Thread.Mutex` with the word `w`: the word is the whole value. -/
  M : Type
  [encM : Enc M]
  mutexOf : BitVec 32 → M
  mutexOf_bytes : ∀ w, Enc.encode (mutexOf w) = Enc.encode w
  /-- `DarwinImpl.lock` and `Thread.Mutex.lock`. -/
  F : UnitFrame Tgt
  darwinLock : Ptr → ConcM Tgt Unit
  darwinLock_eq : ∀ p, darwinLock p =
    ThreadMutexCode.wrapOf (σ := F.σ) Os.Darwin.os_unfair_lock_lock F.ret F.fin p
  FL : UnitFrame Tgt
  lock : Ptr → ConcM Tgt Unit
  lock_eq : ∀ p, lock p = ThreadMutexCode.wrapOf (σ := FL.σ) darwinLock FL.ret FL.fin p
  /-- `DarwinImpl.unlock` and `Thread.Mutex.unlock`. -/
  FU : UnitFrame Tgt
  darwinUnlock : Ptr → ConcM Tgt Unit
  darwinUnlock_eq : ∀ p, darwinUnlock p =
    ThreadMutexCode.wrapOf (σ := FU.σ) Os.Darwin.os_unfair_lock_unlock FU.ret FU.fin p
  FV : UnitFrame Tgt
  unlock : Ptr → ConcM Tgt Unit
  unlock_eq : ∀ p, unlock p = ThreadMutexCode.wrapOf (σ := FV.σ) darwinUnlock FV.ret FV.fin p

namespace DarwinMutexCode

open ThreadMutexCode (wrapOf)

attribute [instance] DarwinMutexCode.encM

variable {Tgt : Type} (C : DarwinMutexCode Tgt) {γ : Type} {L : FLock γ} {K : FPrim γ}
  {P : Proto Tgt γ} {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}

/-- The unticked native lock preserves every caller-part assertion `A` as a spatial frame beside
its returned protected resource. No mode or payment admission is needed. -/
theorem lock_wp_part (hP : L.Fits K P U ok) (hcost : P.cost = none) {p : Ptr} (hp : p = L.ptr)
    (hc : L.c = c) (t : ThreadId) (g : γ) (hg : L.ph g = .out) (hok : ok g)
    (hen : K.enter (K.pl.ph g)) (A : FAssn) (hA : A (L.part g))
    (G : ThreadId → γ) (m : Mem) (d : Nat) (hi : P.inv (upd G t g) m) :
    P.WP t (C.lock p) (fun _ G' m' d' => (d' < d ∧ m'.current = t) ∧
      ∃ rL, P.inv (upd G' t (L.set g .holds rL)) m' ∧
        (A ⋆ fun r => r = rL) (L.own (upd G' t (L.set g .holds rL)) m' t)) G m d := by
  subst hp
  refine hP.wp_preservePart (p := .holds) (A := A)
    (B := fun _ _ m' d' => d' < d ∧ m'.current = t) (by decide) hA ?_
  rw [C.lock_eq, wrapOf, C.darwinLock_eq, wrapOf]
  fsym [wp_osUnfairLock hP hcost hc hg hok hen, C.F.fin_ret, C.FL.fin_ret]

/-- `lock` by thread `t` at `out` (`g`): it holds the mutex, with a resource `rL`, and keeps the
caller's part exactly; any caller part admits it (`anyPart`). -/
theorem lock_wp_resource (hP : L.Fits K P U ok) (hcost : P.cost = none) {p : Ptr}
    (hp : p = L.ptr) (hc : L.c = c) (t : ThreadId) (g : γ) (hg : L.ph g = .out) (hok : ok g)
    (hen : K.enter (K.pl.ph g)) (_ : anyPart t (L.part g)) (_ : Io)
    (G : ThreadId → γ) (m : Mem) (d : Nat) (hi : P.inv (upd G t g) m) :
    P.WP t (C.lock p) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
      ∃ r rL, keepPart t (L.part g) r ∧
        P.inv (upd G' t (L.set (L.setPart g r) .holds rL)) m') G m d := by
  refine WP.mono ?_ (C.lock_wp_part hP hcost hp hc t g hg hok hen (fun r => r = L.part g)
    rfl G m d hi)
  rintro _ G' m' d' ⟨⟨hd, hcur⟩, rL, hi', _⟩
  exact ⟨hd, hcur, L.part g, rL, rfl, by simpa only [L.setPart_self] using hi'⟩

/-- `unlock` by the holder `t` (`g`), the current thread: the owner check passes, and it goes to
`out`. -/
theorem unlock_wp (hP : L.Fits K P U ok) (hcost : P.cost = none) {p : Ptr} (hp : p = L.ptr)
    (hc : L.c = c) (t : ThreadId) (g : γ) (hg : L.ph g = .holds) (hok : ok g) (_ : Io)
    (G : ThreadId → γ) (m : Mem) (d : Nat) (hi : P.inv (upd G t g) m) (hcur : m.current = t) :
    P.WP t (C.unlock p) (fun _ G' m' d' => d' ≤ d ∧ m'.current = t ∧
      P.inv (upd G' t (L.set g .out rnil)) m') G m d := by
  subst hp
  rw [C.unlock_eq, wrapOf, C.darwinUnlock_eq, wrapOf]
  fsym [wp_osUnfairUnlock hP hcost hc hg hok, C.FU.fin_ret, C.FV.fin_ret]

/-- **`Thread.Mutex` (`DarwinImpl`) is a mutex** (`MutexImpl`), in every program whose code it
is: `lock` needs no caller resource and keeps the caller's part. -/
def impl : MutexImpl Tgt where
  lock p _ := C.lock p
  unlock p _ := C.unlock p
  c := c
  lock_pre := anyPart
  lock_post := keepPart
  lock_plain_pre _ _ _ := True.intro
  lock_plain_post _ _ _ _ hr := hr
  lock_wp_resource hP hcost _ hp hc t g hg hok hen hu io _ :=
    C.lock_wp_resource hP hcost hp hc t g hg hok hen hu io
  unlock_pre := anyPart
  unlock_unmetered_pre _ _ _ := trivial
  unlock_wp hP hcost _ hp hc t g hg hok _ io _ := C.unlock_wp hP hcost hp hc t g hg hok io

end DarwinMutexCode

end Zig
