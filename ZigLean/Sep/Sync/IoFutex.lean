import ZigLean.Sep.Sync.WordRules
import ZigLean.Sep.Sync.LockTurns

/-!
# The futex slots of `std.Io` as a contract (`IoFutexImpl`)

`std.Io`'s `futexWaitUncancelable`, `futexWait` (without a timeout) and `futexWake` call whatever
implementation the `Io` value carries. `IoFutexImpl Tgt` is their contract in the form of the
other concurrent contracts (`MutexImpl`, `EventImpl`, `CondImpl`): the three functions and their
`Proto.WP` rules, for every protocol of each family that a client's word belongs to.

* **The lock's word** (`FLock.Fits`, the word of `Io.Mutex`): `waitLock_wp` mirrors the OS wait
  `FLock.wp_osWait` (from `spin`, back at `spin`; the thread is at no queue place over the
  implementation's own steps), `wakeLock_wp` mirrors the OS wake `FLock.wp_osWake` (from `wake`
  to `out`; a spurious `EINTR` is the implementation's, which wakes again).
* **A word next to a lock** (`Word.InRest`, the event's state and the condition's epoch):
  `waitWord_wp` mirrors `FLock.wp_wordOsWaitTo` (the kernel's compare is an atomic relaxed read,
  the sleep is the scheduler's wait, a return without a sleep is the client's `hret`);
  `wakeWord_wp` mirrors `FLock.wp_wordOsWake`: it wakes at least `min c k` of the `k` waiters at
  the word's key, as the OS wake does, for a request `c` clamped to `maxInt(i32)`: std's Linux
  code asks the kernel for no more.
* **Any protocol whose invariant does not depend on the scheduler's futex state**
  (`Mem.SchedOnly`): `waitSched_wp` and `waitCancelableSched_wp`, the waits of a thread on a word
  it reads as its own (the cancelation client, `Proofs/Models/Cancel/Group.lean`). Such a protocol has
  no lock, so the client names the thread's part itself: `put r` is the thread's ghost value with
  the part `r`. The client shows that its invariant survives the thread's steps on that part, and
  what it knows of the kernel's compare (`FutexCompare`).

**The implementation's own steps are steps of the thread on its part.** An implementation may push
a block of its own and sleep with it on the thread's part (std's Linux wait keeps its `timespec`
there), so the client's facts of a wait hold at every part of the thread, not only at the one it
calls with. No step of an implementation outside that part is allowed.

Every wait may return without a wake (a spurious return): no rule says that the word changed.
The cancelable wait may return `error.Canceled`; it does so only when a cancelation request of
the thread was pending (`Pending`, abstract, at a state of the protocol's invariant), so a client
that is never canceled may rule it out from its invariant, and every other client handles it.

The cancelable wait at a word next to a lock (the epoch of a condition whose wait may be canceled)
is a part of its own, `IoFutexImpl.CancelWord`: only a client that has such a wait asks for it.
The same wait with a timeout is another, `IoFutexImpl.TimedWord`, for every value of the timeout.
What the wait and the wake at the lock's word cost in a protocol that counts turns is a third,
`IoFutexImpl.LockTurns`.

A wait's caller part pays the implementation's own stack (`waitPre`, admitted by every Plain part,
as `MutexImpl.lock_pre`), a wake's the ticks of a loop that repeats it (`wakePre`, admitted by a
positive unmetered fragment, as `CondImpl.signal_pre`), and the part comes back exactly; a wait with
a timeout gives a piece of it back changed, the state of the clock that it reads (`CancelWaitAt`). A
thread that left the lock (`gone`) pays its wake only while it exists and is not joined.

The cancelable wait reads state of its own to find the thread's requests: `Io.Threaded` a
`threadlocal` variable. `Ready t r m` says that this state is as the implementation needs it at
the call, in the thread's part `r` and the memory `m` (the thread's record names the variable's
block). A client over every implementation shows it at its calls.

A client is proved once for every `F : IoFutexImpl Tgt` and relies only on these rules. The
implementation of a program is an instance. `Io.Threaded`'s translated slots are one, down to the
OS premises (`ThreadedFutexCode.impl`, `ZigLean/Sep/Std/ThreadedFutex.lean`). The hand model of
the `Io.futex*` rows (premise STD-05, `ZigLean/Sep/Sync/IoFutexHand.lean`) is a transitional
instance that is deleted when no program takes it (engine ledger row `s6-futex-hand-rows`,
step E3; `docs/interfaces.md`).
-/

namespace Zig

/-- `m'` differs from `m` only in the scheduler's state and the thread model's bookkeeping
(`current`, the futex queue `waiters`/`woken`, the cancelation requests, the OS state): no block,
atomic location, thread, clock, recorded access or group changes, and `Mem.Aux` holds. The
scheduler's futex wait (`SyncOp.wait`: a queue entry, a pending wake taken) is such a step. -/
def Mem.SchedOnly (m m' : Mem) : Prop :=
  m'.blocks = m.blocks ∧ m'.atomics = m.atomics ∧ m'.threads = m.threads ∧
    m'.clocks = m.clocks ∧ m'.footprint = m.footprint ∧ m'.groups = m.groups ∧ m.Aux m'

/-- A scheduler wake of `j ≥ min c k` of the `k` waiters at `p`, for `c ≥ 1` below the contract's
clamp, is the run of a wake of at least one (`Os.futexWake_pos` for the contract's count): with
nobody queued, every count wakes nobody. -/
theorem Thread.futexWake_pos_of_min {p : FutexKey} {c j : Nat} (hc : 1 ≤ c) {m m' : Mem}
    {cs : List Nat} (hj : Min.min (Min.min c (2 ^ 31 - 1)) (Thread.waitersAt m.waiters p) ≤ j)
    (h : ((Thread.futexWake p j cs).run m).run = some (.ok ((), m'))) :
    ∃ c', 1 ≤ c' ∧ ((Thread.futexWake p c' cs).run m).run = some (.ok ((), m')) := by
  by_cases h0 : m.waitersAt p = []
  · exact ⟨1, Nat.le_refl _, by rw [← Thread.futexWake_none h0 j 1]; exact h⟩
  · refine ⟨j, ?_, h⟩
    have hk : 1 ≤ (m.waitersAt p).length := List.length_pos_iff.mpr h0
    rw [Os.length_waitersAt] at hk
    omega

section

open Conc Proto FAssn

/-- **What a client knows of the kernel's compare of its word `p`** while thread `t` is at `g`:
the word is live and writable, an error of the compare is one at which the native program stops
(no racing atomic access of another size), and the invariant survives the compare. The compare is
an atomic load, which records more than the read of the scheduler's wait. -/
structure FutexCompare {Tgt γ : Type} (P : Proto Tgt γ) (t : ThreadId) (g : γ) (p : Ptr) :
    Prop where
  word : ∀ G m, G t = g → P.inv G m → m.wordAt p = true
  err : ∀ G m e, G t = g → P.inv G m → m.current = t →
    ((Os.futexWord p).run m).run = some (.error e) → e.nativeStops
  keep : ∀ G m v m', G t = g → P.inv G m → m.current = t →
    ((Os.futexWord p).run m).run = some (.ok (v, m')) → P.inv G m'

/-- The futex slots of `std.Io` (module doc). `wait` is `futexWaitUncancelable`, `waitCancelable`
`futexWait` without a timeout, `wake` `futexWake`; the word is the `u32` bits of `expected`. -/
structure IoFutexImpl (Tgt : Type) where
  wait : Io → Ptr → BitVec 32 → ConcM Tgt Unit
  waitCancelable : Io → Ptr → BitVec 32 → ConcM Tgt (Except ErrName Unit)
  wake : Io → Ptr → BitVec 32 → ConcM Tgt Unit
  /-- Thread `t` has a pending cancelation request in `m`. -/
  Pending : ThreadId → Mem → Prop
  /-- The implementation's state for the cancelable wait of thread `t` with the part `r` is as the
  wait needs it (module doc). -/
  Ready : ThreadId → Res → Mem → Prop
  /-- The caller part a wait needs (the implementation's own stack). -/
  waitPre : ThreadId → FAssn
  waitPre_plain : ∀ (t : ThreadId) (r : Res), r.Plain → waitPre t r
  /-- The caller part a wake needs (the ticks of a loop that repeats it). -/
  wakePre : ThreadId → FAssn
  wakePre_unmetered : ∀ (t : ThreadId) (r : Res), 0 < r.gh.ac.frag .unmetered → wakePre t r
  /-- **The wait at the lock's word** for `c` (mirrors `FLock.wp_osWait`), by thread `t` at
  `spin`: it goes on at `spin`, at a smaller depth. -/
  waitLock_wp : ∀ {γ : Type} {L : FLock γ} {K : FPrim γ} {P : Proto Tgt γ}
    {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop} {e : BitVec 32}
    {t : ThreadId} {G : ThreadId → γ} {m : Mem} {n : Nat} {g : γ}
    {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop} (io : Io),
    L.Fits K P U ok → P.cost = none → L.c ≠ 1 → e = BitVec.ofNat 32 L.c → m.current = t →
    L.ph g = .spin → ok g → waitPre t (L.part g) → P.inv (upd G t g) m →
    (∀ d, d < n → ∀ G₁ m', m'.current = t → P.inv (upd G₁ t g) m' → Q () G₁ m' d) →
    P.WP t (wait io L.ptr e) Q G m n
  /-- **The wake at the lock's word** of `c ≥ 1` waiters (mirrors `FLock.wp_osWake`), by thread
  `t` at `wake`: it goes on at `out`. -/
  wakeLock_wp : ∀ {γ : Type} {L : FLock γ} {K : FPrim γ} {P : Proto Tgt γ}
    {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop} {c : BitVec 32}
    {t : ThreadId} {G : ThreadId → γ} {m : Mem} {n : Nat} {g : γ}
    {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop} (io : Io),
    L.Fits K P U ok → P.cost = none → 1 ≤ c.toNat → m.current = t →
    L.ph g = .wake → ok g → wakePre t (L.part g) → P.inv (upd G t g) m →
    (∀ d, d < n → ∀ G₁ m', m'.current = t → P.inv (upd G₁ t (L.set g .out rnil)) m' →
      Q () G₁ m' d) →
    P.WP t (wake io L.ptr c) Q G m n
  /-- **The wait at a word next to the lock** for `e` (mirrors `FLock.wp_wordOsWaitTo`), by
  thread `t` out of the lock's code (`g` at `out`), with the client's facts of the OS wait at every
  part `r` of the thread (module doc): it goes on at `g` with the primitive's place `p`, at a
  smaller depth. -/
  waitWord_wp : ∀ {γ : Type} {L : FLock γ} {K : FPrim γ} {P : Proto Tgt γ}
    {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop} {A : γ → Prop} {W : Word 32 4}
    {e : BitVec 32} {t : ThreadId} {G : ThreadId → γ} {m : Mem} {n : Nat} {g : γ}
    {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop} (io : Io) (p : K.Ph),
    L.Fits K P U ok → W.InRest U A → W.ApartL L.toLockWord → P.cost = none →
    L.ph g = .out → m.current = t → waitPre t (L.part g) → P.inv (upd G t g) m →
    (∀ r G₁ m₁ (b : Bool) (o : OsState),
      (G₁ t = L.setPart g r ∨ G₁ t = K.pl.set (L.setPart g r) p) → m₁.current = t → P.inv G₁ m₁ →
      o.clockReads = m₁.os.clockReads → P.inv G₁ { m₁.leaveSc b with os := o }) →
    (∀ r G₁ m₁, G₁ t = L.setPart g r → m₁.current = t → P.inv G₁ m₁ →
      P.inv (upd G₁ t (K.pl.set (L.setPart g r) p)) m₁) →
    (∀ r G₁ rY m₁ m', G₁ t = L.setPart g r → m₁.current = t → U G₁ (rsum (W.cellsR m₁) rY) m₁ →
      L.WInv (L.pl G₁) m₁ → (∀ l, W.In l → rY.heap l = none) → W.hist m' = W.hist m₁ →
      W.Ok m' (fun u => A (G₁ u)) → W.Ok m₁ (fun u => A (G₁ u)) → t < m₁.clocks.size →
      W.Run m₁ m' →
      (∀ hF, (∀ x, W.o ≤ x → x < W.o + 4 → hF (W.b, x) = none) →
        FStepIn hF m₁ m') →
      (W.Fresh m₁ → W.Fresh m' ∧ ∀ u, W.ownPos m₁ u ≤ W.ownPos m' u) →
      L.Inv G₁ (rsum (W.cellsR m') rY) m' → P.inv G₁ m') →
    (∀ r G₁ rX m₁, U (upd G₁ t (L.setPart g r)) rX m₁ →
      L.WInv (L.pl (upd G₁ t (L.setPart g r))) m₁ →
      U (upd G₁ t (L.set (L.setPart g r) .away rnil)) rX m₁) →
    (∀ r G₁ m₁, G₁ t = L.set (L.setPart g r) .away rnil → P.inv G₁ m₁ → P.Live t G₁ m₁) →
    (∀ r G₁ rY m₁ M, G₁ t = L.set (L.setPart g r) .away rnil → U G₁ (rsum (W.cellsR m₁) rY) m₁ →
      L.WInv (L.pl G₁) m₁ → (∀ l, W.In l → rY.heap l = none) → m₁.woken.contains t = false →
      m₁.waiters.any (·.1 == t) = false →
      W.Ok { m₁ with current := t } (fun u => A (G₁ u)) → t < m₁.clocks.size →
      M = ({ m₁ with current := t } : Mem).futexCompare W.b W.o →
      (M.atomics = m₁.atomics ∧ M.seen = m₁.seen ∧ M.nextMsg = m₁.nextMsg) →
      W.hist M = W.hist m₁ → W.Ok M (fun u => A (G₁ u)) → M.blocks = m₁.blocks → W.Holds m₁ e →
      U G₁ (rsum (W.cellsR m₁) rY) { M with waiters := M.waiters.push (t, W.key m₁) }) →
    (∀ r G₁ rY m₁ M, G₁ t = L.set (L.setPart g r) .away rnil → U G₁ (rsum (W.cellsR m₁) rY) m₁ →
      L.WInv (L.pl G₁) m₁ → (∀ l, W.In l → rY.heap l = none) → m₁.waiters.any (·.1 == t) = false →
      (M.atomics = m₁.atomics ∧ M.seen = m₁.seen ∧ M.nextMsg = m₁.nextMsg) →
      (M = { m₁ with current := t, woken := m₁.woken.erase t } ∨ M = { m₁ with current := t } ∨
        (W.Ok { m₁ with current := t } (fun u => A (G₁ u)) ∧ t < m₁.clocks.size ∧
          M = ({ m₁ with current := t } : Mem).futexCompare W.b W.o ∧
          W.hist M = W.hist m₁ ∧ W.Ok M (fun u => A (G₁ u)) ∧ M.blocks = m₁.blocks)) →
      U (upd G₁ t (K.pl.set (L.setPart g r) p)) (rsum (W.cellsR m₁) rY) M) →
    (∀ r, A (L.setPart g r)) → (∀ r, A (L.set (L.setPart g r) .away rnil)) →
    (∀ d, d < n → ∀ G₁ m', m'.current = t → P.inv (upd G₁ t (K.pl.set g p)) m' →
      Q () G₁ m' d) →
    P.WP t (wait io W.ptr e) Q G m n
  /-- **The wake at a word next to the lock** of `c ≥ 1` waiters (mirrors `FLock.wp_wordOsWake`), by
  thread `t` (`g`): the lock's invariant holds with the same rest after a wake of `j` of the
  waiters at the word's key, at least `min c k` of the `k` there below the clamp `maxInt(i32)`; the
  client shows its `U`. A waker that left the lock (`gone`) exists and is not joined (THR-12). -/
  wakeWord_wp : ∀ {γ : Type} {L : FLock γ} {K : FPrim γ} {P : Proto Tgt γ}
    {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop} {A : γ → Prop} {W : Word 32 4}
    {c : BitVec 32} {t : ThreadId} {G : ThreadId → γ} {m : Mem} {n : Nat} {g : γ}
    {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop} (io : Io),
    L.Fits K P U ok → W.InRest U A → W.ApartL L.toLockWord → P.cost = none →
    1 ≤ c.toNat → wakePre t (L.part g) →
    (L.ph g = .gone → ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ →
      t < m₁.threads.size ∧ joinedB m₁ t = false) →
    m.current = t → P.inv (upd G t g) m →
    (∀ d, d < n → ∀ G₁ rX m₁ (j : Nat) cs m', G₁ t = g → U G₁ rX m₁ → L.WInv (L.pl G₁) m₁ →
      Min.min (Min.min c.toNat (2 ^ 31 - 1)) (Thread.waitersAt m₁.waiters (W.key m₁)) ≤ j →
      ((Thread.futexWake (W.key m₁) j cs).run { m₁ with current := t }).run =
        some (.ok ((), m')) → L.Inv G₁ rX m' → Q () G₁ m' d) →
    P.WP t (wake io W.ptr c) Q G m n
  /-- **The wait of a thread whose protocol's invariant does not depend on the scheduler's
  futex state** (`Mem.SchedOnly`), on a word that it reads (the kernel's recorded read of the
  word), that holds a `u32` and that the kernel may compare (`FutexCompare`). The thread is at
  `put r₀`, and the invariant survives its steps on its part at every `put r` (the `FTTriple` premise,
  module doc): it goes on at `put r₀`. Partial correctness only. -/
  waitSched_wp : ∀ {γ : Type} {P : Proto Tgt γ} {put : Res → γ} {r₀ : Res} {p : Ptr}
    {e : BitVec 32} {t : ThreadId} {G : ThreadId → γ} {m : Mem} {n : Nat}
    {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop} (io : Io),
    P.cost = none → P.strict = false → m.current = t → waitPre t r₀ → P.inv (upd G t (put r₀)) m →
    (∀ {α : Type} {x : MemM α} {Pa : FAssn} {Qa : α → FAssn} {r : Res} {G₁ : ThreadId → γ}
      {m₁ : Mem} {d : Nat} {Q₁ : α → (ThreadId → γ) → Mem → Nat → Prop},
      FTTriple (Pa ⋆ cur t) x (fun a => Qa a ⋆ cur t) → m₁.current = t → Pa r →
      P.inv (upd G₁ t (put r)) m₁ →
      (∀ a m' r', (x.run m₁).run = some (.ok (a, m')) → Qa a r' → m'.current = t →
        P.inv (upd G₁ t (put r')) m' → Q₁ a G₁ m' d) →
      P.WP t (ConcM.liftMem x : ConcM Tgt α) Q₁ G₁ m₁ d) →
    (∀ r G₁ m₁ m₂, G₁ t = put r → P.inv G₁ m₁ → m₁.SchedOnly m₂ → P.inv G₁ m₂) →
    (∀ r G₁ m₁, G₁ t = put r → P.inv G₁ m₁ →
      ∃ v : BitVec 32, ∀ b, p.block = some b → curBytes m₁ b p.off.toNat 4 = Enc.encode v) →
    (∀ r G₁ m₁ m₂ bid blk o, G₁ t = put r → P.inv G₁ m₁ → m₁.current = t →
      m₁.access p 4 4 = pure (bid, blk, o) →
      ((recordAccess bid o 4 .atomicRead).run m₁).run = some (.ok ((), m₂)) → P.inv G₁ m₂) →
    (∀ r, FutexCompare P t (put r) p) →
    (∀ d, d ≤ n → ∀ G₁ m', m'.current = t → P.inv (upd G₁ t (put r₀)) m' → Q () G₁ m' d) →
    P.WP t (wait io p e) Q G m n
  /-- **The cancelable wait** (`waitSched_wp`'s protocols), from a state that is ready for it: it
  goes on at `put r₀` and returns `ok` or `error.Canceled`, the latter only when a cancelation
  request of `t` was pending at a state of the protocol's invariant with that ghost value. -/
  waitCancelableSched_wp : ∀ {γ : Type} {P : Proto Tgt γ} {put : Res → γ} {r₀ : Res} {p : Ptr}
    {e : BitVec 32} {t : ThreadId} {G : ThreadId → γ} {m : Mem} {n : Nat}
    {Q : Except ErrName Unit → (ThreadId → γ) → Mem → Nat → Prop} (io : Io),
    P.cost = none → P.strict = false → m.current = t → waitPre t r₀ → Ready t r₀ m →
    P.inv (upd G t (put r₀)) m →
    (∀ {α : Type} {x : MemM α} {Pa : FAssn} {Qa : α → FAssn} {r : Res} {G₁ : ThreadId → γ}
      {m₁ : Mem} {d : Nat} {Q₁ : α → (ThreadId → γ) → Mem → Nat → Prop},
      FTTriple (Pa ⋆ cur t) x (fun a => Qa a ⋆ cur t) → m₁.current = t → Pa r →
      P.inv (upd G₁ t (put r)) m₁ →
      (∀ a m' r', (x.run m₁).run = some (.ok (a, m')) → Qa a r' → m'.current = t →
        P.inv (upd G₁ t (put r')) m' → Q₁ a G₁ m' d) →
      P.WP t (ConcM.liftMem x : ConcM Tgt α) Q₁ G₁ m₁ d) →
    (∀ r G₁ m₁ m₂, G₁ t = put r → P.inv G₁ m₁ → m₁.SchedOnly m₂ → P.inv G₁ m₂) →
    (∀ r G₁ m₁, G₁ t = put r → P.inv G₁ m₁ →
      ∃ v : BitVec 32, ∀ b, p.block = some b → curBytes m₁ b p.off.toNat 4 = Enc.encode v) →
    (∀ r G₁ m₁ m₂ bid blk o, G₁ t = put r → P.inv G₁ m₁ → m₁.current = t →
      m₁.access p 4 4 = pure (bid, blk, o) →
      ((recordAccess bid o 4 .atomicRead).run m₁).run = some (.ok ((), m₂)) → P.inv G₁ m₂) →
    (∀ r, FutexCompare P t (put r) p) →
    (∀ d, d ≤ n → ∀ a G₁ m', m'.current = t → P.inv (upd G₁ t (put r₀)) m' →
      (a = .ok () ∨ a = .error "Canceled" ∧ ∃ G₀ m₀, P.inv (upd G₀ t (put r₀)) m₀ ∧ Pending t m₀) →
      Q a G₁ m' d) →
    P.WP t (waitCancelable io p e) Q G m n

/-- **The wait and the wake at the lock's word cost one stop each** (module doc): the contract's rules
`waitLock_wp` and `wakeLock_wp` in a protocol that counts the turns of the lock (`FLock.Counts`).
The caller covers the stop (`Proto.Covered`: it pays a turn, or another thread is due). After the
wait the thread's next stop at `spin` is covered too: another thread is due, or one thread less
waits. After the wake the thread has the turns that it had at the stop. -/
structure IoFutexImpl.LockTurns {Tgt : Type} (F : IoFutexImpl Tgt) : Prop where
  waitLock_wp : ∀ {γ : Type} {L : FLock γ} {K : FPrim γ} {P : Proto Tgt γ}
    {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop} {B : Nat} {e : BitVec 32}
    {t : ThreadId} {G : ThreadId → γ} {m : Mem} {n : Nat} {g : γ}
    {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop} (io : Io),
    L.Fits K P U ok → L.Counts P B → L.c ≠ 1 → e = BitVec.ofNat 32 L.c → m.current = t →
    L.ph g = .spin → ok g → F.waitPre t (L.part g) → P.inv (upd G t g) m →
    P.Covered t m.threads.size G (L.set g .wait rnil) →
    (∀ d, d < n → ∀ G₁ m', m'.current = t → P.Covered t m'.threads.size G₁ g →
      P.inv (upd G₁ t g) m' → Q () G₁ m' d) →
    P.WP t (F.wait io L.ptr e) Q G m n
  wakeLock_wp : ∀ {γ : Type} {L : FLock γ} {K : FPrim γ} {P : Proto Tgt γ}
    {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop} {B : Nat} {c : BitVec 32}
    {t : ThreadId} {G : ThreadId → γ} {m : Mem} {n : Nat} {g : γ}
    {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop} (io : Io),
    L.Fits K P U ok → L.Counts P B → 1 ≤ c.toNat → m.current = t →
    L.ph g = .wake → ok g → F.wakePre t (L.part g) → P.inv (upd G t g) m →
    P.Covered t m.threads.size G g →
    (∀ d, d < n → ∀ G₁ m', m'.current = t → (L.part g).turns ≤ (L.part (G₁ t)).turns →
      P.inv (upd G₁ t (L.set g .out rnil)) m' → Q () G₁ m' d) →
    P.WP t (F.wake io L.ptr c) Q G m n

/-- **A cancelable wait `w` at a word next to a lock**, which can end by itself at any time where
`expires` holds (module doc): `waitWord_wp`'s protocols, with the client's facts of that wait, whose
invariant also survives the delivery of a cancelation request to `t` (`waitWord_wp`'s interrupt is a
case of it). The thread goes on at `g` with the primitive's place `p`: with `ok`, as after
`waitWord_wp`, or with `error.Canceled`, then only when a request of `t` was pending at a state of the
protocol's invariant. An error can come without a stop, so the depth need not get smaller.

A wait that never expires needs a reason why its sleeper is not in a deadlock (`P.Live`). One that
expires needs none: its sleeper can always go on. The client shows two facts for it instead. The
first is its sleep in the turn of its own compare: a wake left over from an earlier wait of `t` does
not stop it, as it stops the scheduler's wait. The second is the end of the sleep, at any time and
for any reason: `t` goes off the queue if it is still there, and takes a wake that it has. So a
client may not conclude anything from the end of such a wait, and must show that a wake that `t`
takes with it is lost for nobody.

The wait may use a resource of its caller, `C`: the state of the clock that a wait until a deadline
reads. `C` is a piece of the thread's part, next to a rest `rF`; the wait gives a piece with `C` back,
maybe changed, and the rest exactly. A client shows the part's facts (`waitPre`, `Ready`) with every
such piece. With `emp`, the default, the part comes back exactly. -/
structure IoFutexImpl.CancelWaitAt {Tgt : Type} (F : IoFutexImpl Tgt) (expires : Prop)
    (w : Io → Ptr → BitVec 32 → ConcM Tgt (Except ErrName Unit)) (C : FAssn := FAssn.emp) :
    Prop where
  wait_wp : ∀ {γ : Type} {L : FLock γ} {K : FPrim γ} {P : Proto Tgt γ}
    {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop} {A : γ → Prop} {W : Word 32 4}
    {e : BitVec 32} {t : ThreadId} {G : ThreadId → γ} {m : Mem} {n : Nat} {g : γ} {rR rF : Res}
    {Q : Except ErrName Unit → (ThreadId → γ) → Mem → Nat → Prop} (io : Io) (p : K.Ph),
    L.Fits K P U ok → W.InRest U A → W.ApartL L.toLockWord → P.cost = none →
    L.ph g = .out → m.current = t →
    C rR → FHeap.Disjoint rR.heap rF.heap → L.part g = rsum rR rF →
    (∀ r, C r → FHeap.Disjoint r.heap rF.heap → F.waitPre t (rsum r rF)) →
    (∀ r G₁ m₁, C r → FHeap.Disjoint r.heap rF.heap → G₁ t = L.setPart g (rsum r rF) →
      m₁.current = t → P.inv G₁ m₁ → F.Ready t (rsum r rF) m₁) →
    P.inv (upd G t g) m →
    (∀ r G₁ m₁ (b : Bool) (o : OsState) (cs : Array ThreadId),
      (G₁ t = L.setPart g r ∨ G₁ t = K.pl.set (L.setPart g r) p) → m₁.current = t → P.inv G₁ m₁ →
      o.clockReads = m₁.os.clockReads → P.inv G₁ { m₁.leaveSc b with os := o, cancels := cs }) →
    (∀ r G₁ m₁, G₁ t = L.setPart g r → m₁.current = t → P.inv G₁ m₁ →
      P.inv (upd G₁ t (K.pl.set (L.setPart g r) p)) m₁) →
    (∀ r G₁ rY m₁ m', G₁ t = L.setPart g r → m₁.current = t → U G₁ (rsum (W.cellsR m₁) rY) m₁ →
      L.WInv (L.pl G₁) m₁ → (∀ l, W.In l → rY.heap l = none) → W.hist m' = W.hist m₁ →
      W.Ok m' (fun u => A (G₁ u)) → W.Ok m₁ (fun u => A (G₁ u)) → t < m₁.clocks.size →
      W.Run m₁ m' →
      (∀ hF, (∀ x, W.o ≤ x → x < W.o + 4 → hF (W.b, x) = none) →
        FStepIn hF m₁ m') →
      (W.Fresh m₁ → W.Fresh m' ∧ ∀ u, W.ownPos m₁ u ≤ W.ownPos m' u) →
      L.Inv G₁ (rsum (W.cellsR m') rY) m' → P.inv G₁ m') →
    (∀ r G₁ rX m₁, U (upd G₁ t (L.setPart g r)) rX m₁ →
      L.WInv (L.pl (upd G₁ t (L.setPart g r))) m₁ →
      U (upd G₁ t (L.set (L.setPart g r) .away rnil)) rX m₁) →
    (¬ expires → ∀ r G₁ m₁, G₁ t = L.set (L.setPart g r) .away rnil → P.inv G₁ m₁ →
      P.Live t G₁ m₁) →
    (∀ r G₁ rY m₁ M, G₁ t = L.set (L.setPart g r) .away rnil → U G₁ (rsum (W.cellsR m₁) rY) m₁ →
      L.WInv (L.pl G₁) m₁ → (∀ l, W.In l → rY.heap l = none) → m₁.woken.contains t = false →
      m₁.waiters.any (·.1 == t) = false →
      W.Ok { m₁ with current := t } (fun u => A (G₁ u)) → t < m₁.clocks.size →
      M = ({ m₁ with current := t } : Mem).futexCompare W.b W.o →
      (M.atomics = m₁.atomics ∧ M.seen = m₁.seen ∧ M.nextMsg = m₁.nextMsg) →
      W.hist M = W.hist m₁ → W.Ok M (fun u => A (G₁ u)) → M.blocks = m₁.blocks → W.Holds m₁ e →
      U G₁ (rsum (W.cellsR m₁) rY) { M with waiters := M.waiters.push (t, W.key m₁) }) →
    (∀ r G₁ rY m₁ M, G₁ t = L.set (L.setPart g r) .away rnil → U G₁ (rsum (W.cellsR m₁) rY) m₁ →
      L.WInv (L.pl G₁) m₁ → (∀ l, W.In l → rY.heap l = none) → m₁.waiters.any (·.1 == t) = false →
      (M.atomics = m₁.atomics ∧ M.seen = m₁.seen ∧ M.nextMsg = m₁.nextMsg) →
      (M = { m₁ with current := t, woken := m₁.woken.erase t } ∨ M = { m₁ with current := t } ∨
        (W.Ok { m₁ with current := t } (fun u => A (G₁ u)) ∧ t < m₁.clocks.size ∧
          M = ({ m₁ with current := t } : Mem).futexCompare W.b W.o ∧
          W.hist M = W.hist m₁ ∧ W.Ok M (fun u => A (G₁ u)) ∧ M.blocks = m₁.blocks)) →
      U (upd G₁ t (K.pl.set (L.setPart g r) p)) (rsum (W.cellsR m₁) rY) M) →
    (expires → ∀ r G₁ rY m₁, G₁ t = L.setPart g r → m₁.current = t →
      U G₁ (rsum (W.cellsR m₁) rY) m₁ →
      L.WInv (L.pl G₁) m₁ → (∀ l, W.In l → rY.heap l = none) → m₁.waiters.any (·.1 == t) = false →
      W.Ok m₁ (fun u => A (G₁ u)) → W.Holds m₁ e →
      U (upd G₁ t (L.set (L.setPart g r) .away rnil)) (rsum (W.cellsR m₁) rY)
        { m₁ with waiters := m₁.waiters.push (t, W.key m₁) }) →
    (expires → ∀ r G₁ rY m₁, G₁ t = L.set (L.setPart g r) .away rnil →
      U G₁ (rsum (W.cellsR m₁) rY) m₁ →
      L.WInv (L.pl G₁) m₁ → (∀ l, W.In l → rY.heap l = none) →
      U (upd G₁ t (K.pl.set (L.setPart g r) p)) (rsum (W.cellsR m₁) rY)
        { m₁ with
          current := t, waiters := m₁.waiters.filter (·.1 != t), woken := m₁.woken.erase t }) →
    (∀ r, A (L.setPart g r)) → (∀ r, A (L.set (L.setPart g r) .away rnil)) →
    (∀ d, d ≤ n → ∀ a r G₁ m', C r → FHeap.Disjoint r.heap rF.heap → m'.current = t →
      P.inv (upd G₁ t (K.pl.set (L.setPart g (rsum r rF)) p)) m' →
      (a = .ok () ∧ d < n ∨ a = .error "Canceled" ∧ ∃ r₀ g₀ G₀ m₀,
        (g₀ = L.setPart g r₀ ∨ g₀ = K.pl.set (L.setPart g r₀) p) ∧
        P.inv (upd G₀ t g₀) m₀ ∧ F.Pending t m₀) →
      Q a G₁ m' d) →
    P.WP t (w io W.ptr e) Q G m n

/-- **The cancelable wait without a timeout at a word next to a lock** (module doc,
`CancelWaitAt`). -/
abbrev IoFutexImpl.CancelWord {Tgt : Type} (F : IoFutexImpl Tgt) : Prop :=
  F.CancelWaitAt False F.waitCancelable

/-- **The cancelable wait at a word next to a lock, for every timeout** (module doc,
`CancelWaitAt`): the slot `futexWait` for each value of the timeout's type `T`, where `expires to`
says that the wait with `to` can end by itself. The slot does not tell the caller why it ended:
0.17.1's `futexWait` returns `ok` for a wake, a spurious return and a timeout.

An implementation turns a deadline into a duration: it reads the clock, whose state is the resource
`C`, and subtracts, which can overflow. `Ok to` says that the wait's arithmetic with `to` does not.
With the defaults every timeout is allowed and the wait uses no resource of its caller. -/
structure IoFutexImpl.TimedWord {Tgt : Type} (F : IoFutexImpl Tgt) (T : Type)
    (expires : T → Prop) (Ok : T → Prop := fun _ => True) (C : FAssn := FAssn.emp) where
  /-- `futexWait` with the timeout. -/
  wait : T → Io → Ptr → BitVec 32 → ConcM Tgt (Except ErrName Unit)
  wait_wp : ∀ to, Ok to → F.CancelWaitAt (expires to) (wait to) C

/-- Only the empty resource satisfies `emp`. -/
theorem emp_eq_rnil {r : Res} (h : FAssn.emp r) : r = rnil := (congrFun partOf_rnil r).mpr h

namespace IoFutexImpl

variable {Tgt σ : Type} (F : IoFutexImpl Tgt)

/-- **A wait that uses no resource of its caller** is one that gives any resource back
(`CancelWaitAt`). -/
theorem CancelWaitAt.frame {F : IoFutexImpl Tgt} {expires : Prop}
    {w : Io → Ptr → BitVec 32 → ConcM Tgt (Except ErrName Unit)} (h : F.CancelWaitAt expires w)
    (C : FAssn) : F.CancelWaitAt expires w C where
  wait_wp io p hP hW hap hcost hg hc hC hdis hpart hpre hrdy hi hreq hret hrd hUa hlive hUs hUo
      hsleep hend hlv hlva hQ := by
    have hr := fun r => emp_eq_rnil (r := r)
    refine h.wait_wp io p hP hW hap hcost hg hc (rR := rnil) ⟨rfl, rfl, rfl⟩
      (FHeap.disjoint_empty _).symm (hpart.trans (rnil_rsum _).symm)
      (fun r hr' _ => by rw [hr r hr', rnil_rsum]; exact hpre _ hC hdis)
      (fun r G₁ m₁ hr' _ hg₁ => by
        rw [hr r hr', rnil_rsum] at hg₁ ⊢; exact hrdy _ G₁ m₁ hC hdis hg₁) hi hreq hret hrd hUa hlive
      hUs hUo hsleep hend hlv hlva fun d hd a r G₁ m' hr' _ hc' hi' ha => ?_
    rw [hr r hr', rnil_rsum] at hi'
    exact hQ d hd a _ G₁ m' hC hdis hc' hi' ha

/-- **A wait with every timeout that uses no resource of its caller** gives any resource back. -/
def TimedWord.frame {F : IoFutexImpl Tgt} {T : Type} {expires Ok : T → Prop}
    (W : F.TimedWord T expires Ok) (C : FAssn) : F.TimedWord T expires Ok C where
  wait := W.wait
  wait_wp to h := (W.wait_wp to h).frame C

/-- The wait at fewer timeouts. -/
def TimedWord.imp {F : IoFutexImpl Tgt} {T : Type} {expires Ok Ok' : T → Prop} {C : FAssn}
    (W : F.TimedWord T expires Ok C) (h : ∀ to, Ok' to → Ok to) : F.TimedWord T expires Ok' C where
  wait := W.wait
  wait_wp to ho := W.wait_wp to (h to ho)

/-- The `u32` bits of a futex word's expected value (`@bitCast` to `u32`). -/
abbrev bits32 {α : Type} {w : Nat} [Packed α w] (e : α) : BitVec 32 := (Packed.toBits e).setWidth 32

/-- `io.futexWaitUncancelable(T, ptr, expected)` in generated code. -/
def waitC {α : Type} {w : Nat} [Packed α w] (io : Io) (p : Ptr) (e : α) : CM Tgt σ Unit :=
  callC (F.wait io p (bits32 e))

/-- `io.futexWait(T, ptr, expected)` (no timeout) in generated code. -/
def waitCancelableC {α : Type} {w : Nat} [Packed α w] (io : Io) (p : Ptr) (e : α) :
    CM Tgt σ (Except ErrName Unit) :=
  callC (F.waitCancelable io p (bits32 e))

/-- `io.futexWake(T, ptr, max_waiters)` in generated code. -/
def wakeC (io : Io) (p : Ptr) (c : BitVec 32) : CM Tgt σ Unit := callC (F.wake io p c)

/-- The caller part of a composite operation that ticks (`payUnmetered`) and waits (`waitPre`). -/
def tickWaitPre : ThreadId → FAssn := fun t r => payUnmetered t r ∧ F.waitPre t r

/-- **The implementation is ready** for a cancelable wait of thread `t` with the part `r`, at every
state of the protocol `P` in which `t` runs with that part: what a client over every implementation
assumes of it (`Ready`, module doc). -/
def ReadyAt {γ : Type} (L : FLock γ) (P : Proto Tgt γ) (t : ThreadId) (r : Res) : Prop :=
  ∀ G m, L.part (G t) = r → m.current = t → P.inv G m → F.Ready t r m

theorem tickWaitPre_plain {t : ThreadId} {r : Res} (h : r.Plain) : F.tickWaitPre t r :=
  ⟨payUnmetered_plain h, F.waitPre_plain t r h⟩

end IoFutexImpl

namespace FLock

open IoFutexImpl

variable {Tgt : Type} (F : IoFutexImpl Tgt) {γ : Type} {L : FLock γ} {K : FPrim γ}
  {P : Proto Tgt γ} {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}
  {σ : Type} {s : σ} {t : ThreadId} {G : ThreadId → γ} {m : Mem} {n : Nat} {g : γ}

/-- A lock's futex wait for `contended` (`F.waitLock_wp`, or `F.LockTurns.waitLock_wp` in a protocol
that counts turns, in generated code), by thread `t` at `spin`: it goes on at `spin`, and its next
stop is covered. -/
theorem wp_waitOn_covered {B : Nat} (hP : L.Fits K P U ok)
    (hT : P.cost = none ∨ L.Counts P B ∧ F.LockTurns) {α : Type} [Packed α 32]
    (S : LockWord.States α) (hS : S.c = L.c) {io : Io} (hc : m.current = t) (hg : L.ph g = .spin)
    (hok : ok g) (hpre : F.waitPre t (L.part g)) (hi : P.inv (upd G t g) m)
    (hch : P.Covered t m.threads.size G (L.set g .wait rnil))
    {Q : Unit × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ d, d < n → ∀ G₁ m', m'.current = t → P.Covered t m'.threads.size G₁ g →
      P.inv (upd G₁ t g) m' → Q ((), s) G₁ m' d) :
    P.WP t ((F.waitC io L.ptr S.two : CM Tgt σ Unit).run s) Q G m n := by
  have he : bits32 S.two = BitVec.ofNat 32 L.c := by
    show (Packed.toBits S.two).setWidth 32 = _; rw [S.bits2, hS, BitVec.setWidth_eq]
  rcases hT with hcost | ⟨hC, hF⟩
  · exact WP.callC (F.waitLock_wp io hP hcost (S.c_ne1 hS) he hc hg hok hpre hi
      fun d hd G₁ m' hc' => h d hd G₁ m' hc' (.of_none hcost))
  · exact WP.callC (hF.waitLock_wp io hP hC (S.c_ne1 hS) he hc hg hok hpre hi hch h)

/-- `wp_waitOn_covered` without a turn cost. -/
theorem wp_waitOn (hP : L.Fits K P U ok) {α : Type} [Packed α 32] (S : LockWord.States α)
    (hS : S.c = L.c) {io : Io} (hc : m.current = t) (hg : L.ph g = .spin) (hok : ok g)
    (hpre : F.waitPre t (L.part g)) (hi : P.inv (upd G t g) m)
    {Q : Unit × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ d, d < n → ∀ G₁ m', m'.current = t → P.inv (upd G₁ t g) m' → Q ((), s) G₁ m' d)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((F.waitC io L.ptr S.two : CM Tgt σ Unit).run s) Q G m n :=
  wp_waitOn_covered F (B := 0) hP (.inl hcost) S hS hc hg hok hpre hi (.of_none hcost)
    fun d hd G₁ m' hc' _ => h d hd G₁ m' hc'

/-- A lock's futex wake of one waiter (`F.wakeLock_wp`, or `F.LockTurns.wakeLock_wp` in a protocol
that counts turns, in generated code), by thread `t` at `wake`: it goes on at `out`. -/
theorem wp_wakeOn_covered {B : Nat} (hP : L.Fits K P U ok)
    (hT : P.cost = none ∨ L.Counts P B ∧ F.LockTurns) {io : Io} (hc : m.current = t)
    (hg : L.ph g = .wake) (hok : ok g) (hpre : F.wakePre t (L.part g)) (hi : P.inv (upd G t g) m)
    (hch : P.Covered t m.threads.size G g)
    {Q : Unit × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ d, d < n → ∀ G₁ m', m'.current = t →
      (P.cost = none ∨ (L.part g).turns ≤ (L.part (G₁ t)).turns) →
      P.inv (upd G₁ t (L.set g .out rnil)) m' → Q ((), s) G₁ m' d) :
    P.WP t ((F.wakeC io L.ptr (1 : BitVec 32) : CM Tgt σ Unit).run s) Q G m n := by
  rcases hT with hcost | ⟨hC, hF⟩
  · exact WP.callC (F.wakeLock_wp io hP hcost (by decide) hc hg hok hpre hi
      fun d hd G₁ m' hc' => h d hd G₁ m' hc' (.inl hcost))
  · exact WP.callC (hF.wakeLock_wp io hP hC (by decide) hc hg hok hpre hi hch
      fun d hd G₁ m' hc' ht => h d hd G₁ m' hc' (.inr ht))

/-- `wp_wakeOn_covered` without a turn cost. -/
theorem wp_wakeOn (hP : L.Fits K P U ok) {io : Io} (hc : m.current = t) (hg : L.ph g = .wake)
    (hok : ok g) (hpre : F.wakePre t (L.part g)) (hi : P.inv (upd G t g) m)
    {Q : Unit × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ d, d < n → ∀ G₁ m', m'.current = t → P.inv (upd G₁ t (L.set g .out rnil)) m' →
      Q ((), s) G₁ m' d)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((F.wakeC io L.ptr (1 : BitVec 32) : CM Tgt σ Unit).run s) Q G m n :=
  wp_wakeOn_covered F (B := 0) hP (.inl hcost) hc hg hok hpre hi (.of_none hcost)
    fun d hd G₁ m' hc' _ => h d hd G₁ m' hc'

end FLock

/-! ## The operations of a code structure -/

/-- The wait and wake operations of code that calls `std.Io`'s futex slots, as data: those of an
implementation of the contract (`IoFutexImpl.ops`), or std's wrappers over the slots of a vtable
(`IoFutexSlots.ops`, `ZigLean/Sep/Sync/IoSlots.lean`). `ι` is the type of the program's `Io`
values: the model handle `Io`, or the translated struct. A code structure (`IoMutexCode`) is stated
over them. -/
structure IoFutexOps (Tgt : Type) (ι : Type := Io) where
  wait : ι → Ptr → BitVec 32 → ConcM Tgt Unit
  wake : ι → Ptr → BitVec 32 → ConcM Tgt Unit

namespace IoFutexOps

variable {Tgt ι σ : Type} (O : IoFutexOps Tgt ι)

/-- `io.futexWaitUncancelable(T, ptr, expected)` in generated code. -/
def waitC {α : Type} {w : Nat} [Packed α w] (io : ι) (p : Ptr) (e : α) : CM Tgt σ Unit :=
  callC (O.wait io p (IoFutexImpl.bits32 e))

/-- `io.futexWake(T, ptr, max_waiters)` in generated code. -/
def wakeC (io : ι) (p : Ptr) (c : BitVec 32) : CM Tgt σ Unit := callC (O.wake io p c)

/-- **The operations with the `Io` value `io` are the implementation `F`'s in the memory `m`**:
their runs from `m` are the same, for a wake at a request of at least one waiter. So every rule of
the contract holds of them there (`AgreesAt.wp_waitC`, `wp_wakeC`). -/
def AgreesAt (F : IoFutexImpl Tgt) (io : ι) (m : Mem) : Prop :=
  (∀ p e n, O.wait io p e n m = F.wait ⟨⟩ p e n m) ∧
    ∀ p c n, (c == 0) = false → O.wake io p c n m = F.wake ⟨⟩ p c n m

variable {O} {F : IoFutexImpl Tgt} {γ : Type} {P : Proto Tgt γ} {t : ThreadId} {G : ThreadId → γ}
  {m : Mem} {n : Nat} {s : σ} {Q : Unit × σ → (ThreadId → γ) → Mem → Nat → Prop} {io : ι} {p : Ptr}

/-- The implementation's wait in generated code gives the operations'. -/
theorem AgreesAt.wp_waitC {α : Type} {w : Nat} [Packed α w] {e : α} (h : O.AgreesAt F io m)
    (hw : P.WP t ((F.waitC ⟨⟩ p e : CM Tgt σ Unit).run s) Q G m n) :
    P.WP t ((O.waitC io p e : CM Tgt σ Unit).run s) Q G m n := by
  unfold Proto.WP at hw ⊢
  rwa [show (O.waitC io p e : CM Tgt σ Unit).run s n m = (F.waitC ⟨⟩ p e : CM Tgt σ Unit).run s n m
    from congrArg (CoN.bind · _) (h.1 p _ n)]

/-- The implementation's wake of at least one waiter in generated code gives the operations'. -/
theorem AgreesAt.wp_wakeC {c : BitVec 32} (h : O.AgreesAt F io m)
    (hw : P.WP t ((F.wakeC ⟨⟩ p c : CM Tgt σ Unit).run s) Q G m n)
    (hc : 1 ≤ c.toNat := by decide) :
    P.WP t ((O.wakeC io p c : CM Tgt σ Unit).run s) Q G m n := by
  unfold Proto.WP at hw ⊢
  rwa [show (O.wakeC io p c : CM Tgt σ Unit).run s n m = (F.wakeC ⟨⟩ p c : CM Tgt σ Unit).run s n m
    from congrArg (CoN.bind · _) (h.2 p _ n (beq_false_of_ne fun e => by simp [e] at hc))]

end IoFutexOps

namespace IoFutexImpl

variable {Tgt : Type} (F : IoFutexImpl Tgt)

/-- The implementation's wait and wake. -/
def ops : IoFutexOps Tgt := ⟨F.wait, F.wake⟩

theorem ops_agreesAt (io : Io) (m : Mem) : F.ops.AgreesAt F io m :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

end IoFutexImpl

end
end Zig
