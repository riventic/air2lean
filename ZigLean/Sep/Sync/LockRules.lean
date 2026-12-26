import ZigLean.Sep.Core.Const
import ZigLean.Sep.Sync.Lock
import ZigLean.Sep.Os.OsFutex
import ZigLean.Sep.Thread.TurnCost

/-!
# The rules of a lock's code, over full-state resources

The steps of `Io.Mutex`'s code (`lock`, `unlock`; translated from Zig 0.16.0's std code) and of
`Thread.Mutex`'s code (0.15.2: `FutexImpl` on Linux, `os_unfair_lock` on macOS) on the word of a
lock `L : FLock γ` (`ZigLean/Sep/Sync/Lock.lean`), proved once for every protocol that has the
lock (`FLock.Fits`, with any primitive next to it). Each rule is a stop (the pick of the op, or the futex op) and
then the op; it gives the protocol's invariant with the thread's new place. The word's part of
each op is `ZigLean/Sep/Sync/LockWord.lean` (`WInv.cas`, `WInv.xchgLock`, …); the resource moves
with `Inv.acq` (into the acquiring thread's part) and `Inv.rel` (back into the rest), and each
rule tells the protocol which resource moved (`FLock.Transfer`, a premise of `Fits.stable`). The
places before and after are the code's transitions (`LPh.next`, the table); a rule that steps from
`out` takes that the thread is at an entry place of the primitive (`FPrim.enter`), as
`Fits.stable` admits a step from `out` only there.

| Rule | Op | Place before | Place after |
|---|---|---|---|
| `wp_cas` | `cmpxchg(0 → 1)`, acquire | `out` | `holds` (with the resource), `spin` (read `1`), `spin` or `wait` (read `c`) |
| `wp_orLock` | `or(1)`, acquire (`c = 3`) | `out` | `holds` (read `0`), or `spin` or `out` (read `1` or `3`) |
| `wp_casWeakLock` | weak `cmpxchg(0 → 1)`, acquire (off x86) | `out` | `holds`, or `spin` or `out` (any failure) |
| `wp_loadLock` | load, relaxed | any but `gone`, `away` and `holdsAway` | the same |
| `Fits.toWait` | (no op) | `spin` | `wait` |
| `wp_xchgLock` | `xchg(c)`, acquire | `spin` | `holds` (read `0`), or `spin` or `wait` |
| `wp_xchgUnlock` | `xchg(0)`, release | `holds` | `out` (read `1`), or `wake` (read `c`); the lock gets the resource |
| `wp_unfairTry` | `os_unfair_lock` try: acquire RMW `0 → unfairHeld` (`c = 1`, OSL-01) | `out` or `spin` | `holds`, or `wait` |
| `wp_recursionCheck` | `os_unfair_lock`'s recursion check | not holding | the same |
| `wp_unfairWait` | `os_unfair_lock`'s sleep (`SyncOp.unfairWait`) | `wait` | `spin` |
| `wp_unfairRelease` | release RMW `unfairHeld → 0` (`c = 1`) | `holds` | `wake` |
| `wp_unfairWake` | `os_unfair_lock_unlock`'s wake of one waiter | `wake` | `out` |
| `wp_osWait` | OS futex wait for `c` (`Os.futexWait`, OSF-01) | `spin` | `spin` |
| `wp_ulockResult` | macOS wait's return code (`Os.Darwin.ulockResult`, OSF-01) | any | the same |
| `wp_osWake` | OS futex wake of `w ≥ 1` or all (`Os.futexWake`, OSF-02) | `wake` | `out`, or `wake` (spurious `EINTR`) |
| `wp_pick` | oracle stop (`Os.pick`; a macOS wake's `live`, OSF-02) | any | the same |

The futex wait and wake of `std.Io` at the lock's word are the contract's (`IoFutexImpl`,
`ZigLean/Sep/Sync/IoFutex.lean`: `waitLock_wp` from `spin` to `spin`, `wakeLock_wp` from `wake`
to `out`), which mirror `wp_osWait` and `wp_osWake`.
-/

namespace Zig

open FAssn Conc Proto LockWord

/-! ## Caller parts of composite operations

A composite contract (`MutexImpl`, `CondImpl`, `EventImpl`) states, for each operation `op`, the
caller-part assertions its actual code proves, as fields of the contract itself: `op_pre t r` (the
part `r` that admits the call), `op_post t r r'` (the part `r'` it returns), and the two
entailments that admit a caller with the minimal resource the operation family needs, with its
exact part: a positive unmetered fragment for a non-blocking operation that may tick
(`signal_unmetered_pre`, `broadcast_unmetered_pre`, `set_unmetered_pre`, …), the plain mode for a
blocking one (`lock_plain_pre`, `wait_plain_pre`, `post_plain_pre`, …): a blocking operation may
reach a futex wait, and std's translated Linux `Thread.Futex.wait` pushes its `timespec` on the
stack on every call, which needs the plain mode or a stack token. A composite operation that
takes a mutex (`SemImpl.post`, the rwlock's lock paths) is blocking. An operation that wakes a
futex waiter may tick (`MutexImpl.unlock`, `EventImpl.set`, `CondImpl.signal`): the wake of std's
translated macOS `Thread.Futex` and `Io.Threaded` repeats on `EINTR`, and each repeat ticks
(decision 2026-11-24, audit S6 finding 4). They assert no tick count or repeated-payment
obligation. The assertions below are the ones the translated code families share. -/

/-- A Plain part has a positive unmetered fragment: a Plain caller meets every
`…_unmetered_pre` admission. -/
theorem Res.Plain.unmetered {r : Res} (h : r.Plain) : 0 < r.gh.ac.frag .unmetered := h.2

/-- A part with a positive unmetered fragment keeps it next to more resource (a composite
operation that adds resource to the caller's part still pays its later ticks). -/
theorem Res.unmetered_rsum_left {a b : Res} (h : 0 < a.gh.ac.frag .unmetered) :
    0 < (rsum a b).gh.ac.frag .unmetered := by
  simp only [Ghost.add_ac, ACell.add_frag]; omega

theorem Res.unmetered_rsum_right {a b : Res} (h : 0 < b.gh.ac.frag .unmetered) :
    0 < (rsum a b).gh.ac.frag .unmetered := by
  simp only [Ghost.add_ac, ACell.add_frag]; omega

/-- An unticked operation admits every caller part. -/
def anyPart : ThreadId → FAssn := fun _ _ => True

/-- The caller pays each reachable tick from a positive unmetered fragment. -/
def payUnmetered : ThreadId → FAssn := fun _ r => 0 < r.gh.ac.frag .unmetered

theorem payUnmetered_plain {t : ThreadId} {r : Res} (h : r.Plain) : payUnmetered t r :=
  h.unmetered

/-- The caller holds the plain mode (`Res.Plain`): a composite operation that blocks through
another contract's blocking operation (a mutex's `lock`, a condition's `wait`) admits it. -/
def plainPart : ThreadId → FAssn := fun _ r => r.Plain

/-- The operation returns (or holds meanwhile) the caller's exact part. -/
def keepPart : ThreadId → Res → FAssn := fun _ r r' => r' = r

/-! ## The environment of an implementation

An implementation's code may read memory that no part of its caller owns: std's `Io.Mutex` over a
`std.Io` value reads the futex functions from the value's vtable. A contract of the lock family
(`MutexImpl`, `CondImpl`, `EventImpl`, `SemImpl`, `RwLockImpl`, `WaitGroupImpl`) names what the
memory must hold for that: `env io`, persistent knowledge that may depend on the `Io` value of the
call. Each rule takes that the protocol's invariant gives it (`Proto.Gives`). An implementation
that reads no such memory has the environment `emp`, which every memory knows, so its rules hold
for every protocol. An implementation that calls others has their environments. -/

/-- **The protocol's invariant gives the environment `E`**: at each of its states the memory knows
`E`. A protocol has it from any of its resources (`Mem.Knows.of_holds`), and keeps it, since a
memory never loses knowledge (`Mem.Knows.kmono`). -/
def Conc.Proto.Gives {Tgt γ : Type} (P : Proto Tgt γ) (E : FAssn) : Prop :=
  ∀ ⦃G : ThreadId → γ⦄ ⦃m : Mem⦄, P.inv G m → m.Knows E

theorem Conc.Proto.Gives.left {Tgt γ : Type} {P : Proto Tgt γ} {E E' : FAssn}
    (h : P.Gives (E ⋆ E')) : P.Gives E := fun _ _ hi => (h hi).left

theorem Conc.Proto.Gives.right {Tgt γ : Type} {P : Proto Tgt γ} {E E' : FAssn}
    (h : P.Gives (E ⋆ E')) : P.Gives E' := fun _ _ hi => (h hi).right

/-- Every protocol gives the environment of an implementation that reads no such memory. -/
theorem Conc.Proto.Gives.emp {Tgt γ : Type} {P : Proto Tgt γ} : P.Gives FAssn.emp :=
  fun _ _ _ => .emp

namespace FLock

variable {γ : Type} {L : FLock γ} {K : FPrim γ} {Tgt : Type} {P : Proto Tgt γ}
  {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}

/-! ## A protocol with the lock -/

/-- A thread in the lock's code (`LPh.busy`) runs a lock with a word (`LockWord.WInv.hasWord`). -/
theorem Fits.hasWord (hP : L.Fits K P U ok) {t : ThreadId} {G : ThreadId → γ} {m : Mem} {g : γ}
    (hi : P.inv (upd G t g) m) (hg : (L.ph g).busy = true) : L.HasWord := by
  obtain ⟨rX, hL, -⟩ := (hP.inv _ _).mp hi
  exact hL.w.hasWord (u := t) (by show (L.ph (upd G t g t)).busy = _; rw [upd_self]; exact hg)

/-- A protocol's lock invariant makes the word a live writable word (`Mem.wordAt`), which the
futex rows' address validation needs. -/
theorem Fits.wordAt [L.HasWord] (hP : L.Fits K P U ok) {G : ThreadId → γ} {m : Mem} (hi : P.inv G m) :
    m.wordAt L.ptr = true := by
  obtain ⟨rX, hL, -⟩ := (hP.inv _ _).mp hi
  obtain ⟨blk, hb, hl, hs, ha, hk, hlo⟩ := hL.w.blk
  exact Mem.wordAt_of hb hl hs ha hk hlo

/-- If every thread has ended, sleeps at a futex or waits at a join, no thread waits at the
word. A witness asleep at another object's futex while it holds the lock is ruled out by the
protocol's `Fits.holdLive`. -/
theorem Fits.noWaits (hP : L.Fits K P U ok) {G : ThreadId → γ} {rX : Res} {m : Mem}
    (hi : L.Inv G rX m) (hU : U G rX m)
    (hall : ∀ u < m.threads.size, P.fin (G u) ∨ m.waiters.any (·.1 == u) = true ∨ P.joins (G u)) :
    ¬ L.Waits m m.waiters := fun hp => by
  obtain ⟨v, hv, hq, hb, -⟩ := hi.w.wit hp
  rcases hall v hv with h | h | h
  · have := hP.fin _ h; simp only [pl] at hb; rw [this] at hb; cases hb
  · by_cases hw : L.ph (G v) = .wait
    · rw [hq hw] at h; cases h
    by_cases hh : L.ph (G v) = .holdsAway
    · exact hP.holdLive G rX m v hi hU hh h hall
    · have ha : L.ph (G v) ≠ .away := by intro ha; simp only [pl] at hb; rw [ha] at hb; cases hb
      rw [hi.w.notQ hw ha hh] at h; cases h
  · have := hP.joins _ h; simp only [pl] at hb; rw [this] at hb; cases hb

/-- A thread at `lock`'s futex wait is not the last one (`Fits.noWaits`). -/
theorem Fits.live (hP : L.Fits K P U ok) {G : ThreadId → γ} {rX : Res} {m : Mem}
    (hi : L.Inv G rX m) (hU : U G rX m) {t : ThreadId} (ht : L.ph (G t) = .wait) :
    P.Live t G m := by
  intro hw hall
  apply hP.noWaits hi hU hall
  obtain ⟨i, hi', he⟩ := Array.any_eq_true.mp hw
  have he : (m.waiters[i]).1 = t := by simpa using he
  rcases hi.w.fq _ (Array.getElem_mem hi') with ⟨h1, -⟩ | ⟨-, h2⟩ | ⟨-, h2, -⟩
  · exact Array.any_eq_true.mpr ⟨i, hi', by simp [h1]⟩
  · simp only [pl] at h2; rw [he, ht] at h2; cases h2
  · simp only [pl] at h2; rw [he, ht] at h2; cases h2

/-- A lock step with `t`'s new place and resource, along the code's transitions (`LPh.next`) and
from `out` at an entry place of the primitive (`FPrim.enter`), keeps the protocol's invariant. -/
theorem Fits.step (hP : L.Fits K P U ok) {G : ThreadId → γ} {rX : Res} {m m' : Mem}
    {t : ThreadId} {p : LPh} {h : Res} (hi : L.Inv G rX m) (hU : U G rX m) (hok : ok (G t))
    (hn : (L.ph (G t)).next p = true) (hen : L.ph (G t) = .out → K.enter (K.pl.ph (G t)))
    (hs : L.Step t m m') (hrel : L.ph (G t) = .holds → p ≠ .holds → L.Before m' (m.clocks[t]!))
    (htr : L.Transfer G rX m m' t p h)
    (hl : L.Inv (upd G t (L.set (G t) p h)) rX m') : P.inv (upd G t (L.set (G t) p h)) m' :=
  (hP.inv _ _).mpr ⟨rX, hl, hP.stable G rX m m' t p h hok hn hen hi hU hs hrel htr⟩

/-- A step of `t`'s code to a place without the lock moves no resource. -/
theorem Transfer.none {G : ThreadId → γ} {rX : Res} {m m' : Mem} {t : ThreadId} {p : LPh}
    (hnh : (L.ph (G t)).held = false) (hp : p.held = false) : L.Transfer G rX m m' t p rnil := by
  unfold Transfer
  exact ⟨fun _ => rfl, fun h => (nomatch hnh.symm.trans h), fun _ h => (nomatch hp.symm.trans h),
    fun h => (nomatch hnh.symm.trans h)⟩

/-- A step that keeps `t`'s place keeps its resource. -/
theorem Transfer.stay {G : ThreadId → γ} {rX : Res} {m m' : Mem} {t : ThreadId}
    (hi : L.Inv G rX m) : L.Transfer G rX m m' t (L.ph (G t)) (L.held (G t)) := by
  unfold Transfer
  exact ⟨hi.idle t, fun _ _ => rfl, fun h1 h2 => (nomatch h1.symm.trans h2),
    fun h1 h2 => (nomatch h1.symm.trans h2)⟩

/-- An acquire of the free lock moves its resource before the step (`Inv.acq`). -/
theorem Transfer.acquire {G : ThreadId → γ} {rX rL : Res} {m m' : Mem} {t : ThreadId}
    (hnh : (L.ph (G t)).held = false) (hF : L.Free G) (hfr : L.FreeRes G rX m rL) :
    L.Transfer G rX m m' t .holds rL := by
  unfold Transfer
  exact ⟨fun h => (nomatch h), fun h => (nomatch hnh.symm.trans h), fun _ _ => ⟨hF, hfr⟩,
    fun h => (nomatch hnh.symm.trans h)⟩

/-- A release makes the held resource the free one after the step (`Inv.rel`). -/
theorem Transfer.release {G : ThreadId → γ} {rX : Res} {m m' : Mem} {t : ThreadId} {p : LPh}
    (hph : L.ph (G t) = .holds) (hp : p.held = false)
    (hfr : L.FreeRes (upd G t (L.set (G t) p rnil)) rX m' (L.held (G t))) :
    L.Transfer G rX m m' t p rnil := by
  unfold Transfer
  exact ⟨fun _ => rfl, fun _ h => (nomatch hp.symm.trans h),
    fun h => (nomatch (LPh.held_of_holds hph).symm.trans h), fun _ _ => hfr⟩

/-- A lock step with the same ghost values keeps the protocol's invariant. -/
theorem Fits.stay (hP : L.Fits K P U ok) {G : ThreadId → γ} {rX : Res} {m m' : Mem}
    {t : ThreadId} (hi : L.Inv G rX m) (hU : U G rX m) (hok : ok (G t))
    (hph : L.ph (G t) ≠ .gone) (hna : L.ph (G t) ≠ .away) (hz : L.ph (G t) ≠ .holdsAway)
    (hen : L.ph (G t) = .out → K.enter (K.pl.ph (G t)))
    (hs : L.Step t m m') (hl : L.Inv G rX m') : P.inv G m' := by
  have := hP.step (p := L.ph (G t)) (h := L.held (G t)) hi hU hok (LPh.next_self hph hna hz)
    hen hs (fun h1 h2 => absurd h1 h2)
    (.stay hi)
    (by rw [upd_set_self]; exact hl)
  rwa [upd_set_self] at this

/-- The lock's invariant at a stop of `t` (`current := t`). -/
theorem Inv.cur {G : ThreadId → γ} {rX : Res} {m : Mem} (hi : L.Inv G rX m) (t : ThreadId) :
    L.Inv G rX { m with current := t } :=
  hi.lstay (t := t) (Step.same rfl rfl rfl rfl rfl rfl rfl) (hi.w.current t)

/-- The protocol's invariant at a stop of `t`, a thread that exists (the scheduler resumes only
such a thread): the same, with `current := t`. -/
theorem Fits.curT (hP : L.Fits K P U ok) {G : ThreadId → γ} {m : Mem} (t : ThreadId)
    (hi : P.inv G m) (ht : t < m.threads.size) :
    ∃ rX, L.Inv G rX { m with current := t } ∧ U G rX m ∧ P.inv G { m with current := t } := by
  obtain ⟨rX, hiL, hU⟩ := (hP.inv G m).mp hi
  exact ⟨rX, hiL.cur t, hU, (hP.inv _ _).mpr ⟨rX, hiL.cur t, hP.atStop G rX m t ht hU⟩⟩

/-- The protocol's invariant at a stop of `t` (not `gone`, so it exists by the lock's invariant):
the same, with `current := t`. -/
theorem Fits.cur (hP : L.Fits K P U ok) {G : ThreadId → γ} {m : Mem} (t : ThreadId)
    (hi : P.inv G m) (hph : L.ph (G t) ≠ .gone) :
    ∃ rX, L.Inv G rX { m with current := t } ∧ U G rX m ∧ P.inv G { m with current := t } :=
  let ⟨_, hiL, _⟩ := (hP.inv G m).mp hi
  hP.curT t hi (hiL.ht hph).1

/-- The protocol's invariant at a stop of `t`, a thread that is not `gone`. -/
theorem Fits.inv_cur (hP : L.Fits K P U ok) {G : ThreadId → γ} {m : Mem} (t : ThreadId)
    (hi : P.inv G m) (hph : L.ph (G t) ≠ .gone) : P.inv G { m with current := t } := by
  obtain ⟨-, -, -, h⟩ := hP.cur t hi hph
  exact h

/-- `U` at a stop of `t`, a thread that exists. -/
theorem Fits.curU (hP : L.Fits K P U ok) {G : ThreadId → γ} {rX : Res} {m : Mem} (t : ThreadId)
    (hU : U G rX m) (ht : t < m.threads.size) : U G rX { m with current := t } :=
  hP.atStop G rX m t ht hU

/-! ## The ops in generated code (`WP`) -/

/-- A composite operation's actual caller-resource post is a spatial frame beside its
complete held resource. The actual post invariant supplies ownership and disjointness. -/
theorem Fits.wp_preservePartPost (hP : L.Fits K P U ok) {α : Type} {A : FAssn} {p : LPh}
    {g : γ} {t : ThreadId} {c : ConcM Tgt α} {G : ThreadId → γ} {m : Mem} {d : Nat}
    {B : α → (ThreadId → γ) → Mem → Nat → Prop}
    (hp : p ≠ .gone)
    (hbody : P.WP t c (fun a G' m' d' => B a G' m' d' ∧ ∃ r rH,
      A r ∧ P.inv (upd G' t (L.set (L.setPart g r) p rH)) m') G m d) :
    P.WP t c (fun a G' m' d' => B a G' m' d' ∧ ∃ r rH, A r ∧
      P.inv (upd G' t (L.set (L.setPart g r) p rH)) m' ∧
      (A ⋆ fun r => r = rH)
        (L.own (upd G' t (L.set (L.setPart g r) p rH)) m' t)) G m d := by
  refine WP.mono ?_ hbody
  rintro a G' m' d' ⟨hB, r, rH, hA, hi⟩
  obtain ⟨rX, hiL, -⟩ := (hP.inv _ _).mp hi
  have hlive : L.ph (upd G' t (L.set (L.setPart g r) p rH) t) ≠ .gone := by
    rw [upd_self, L.ph_set]; exact hp
  refine ⟨hB, r, rH, hA, hi, ?_⟩
  rw [own_live (L := L) (hiL.ht hlive).2]
  refine ⟨r, rH, ?_, ?_, hA, rfl⟩
  · simpa only [upd_self, L.part_set, L.part_setPart, L.held_set] using hiL.pdisj t
  · rw [upd_self, L.part_set, L.part_setPart, L.held_set]

/-- An operation whose post keeps the caller part through `set` preserves every assertion on
that complete part as a spatial frame beside its held resource. The post invariant supplies
actual ownership, liveness and disjointness; no tick or mode assumption is introduced. -/
theorem Fits.wp_preservePart (hP : L.Fits K P U ok) {α : Type} {A : FAssn} {p : LPh}
    {g : γ} {t : ThreadId} {c : ConcM Tgt α} {G : ThreadId → γ} {m : Mem} {d : Nat}
    {B : α → (ThreadId → γ) → Mem → Nat → Prop}
    (hp : p ≠ .gone) (hA : A (L.part g))
    (hbody : P.WP t c (fun a G' m' d' => B a G' m' d' ∧
      ∃ rH, P.inv (upd G' t (L.set g p rH)) m') G m d) :
    P.WP t c (fun a G' m' d' => B a G' m' d' ∧ ∃ rH,
      P.inv (upd G' t (L.set g p rH)) m' ∧
      (A ⋆ fun r => r = rH) (L.own (upd G' t (L.set g p rH)) m' t)) G m d := by
  refine WP.mono ?_ (hP.wp_preservePartPost (g := g) (p := p) (B := B)
    (A := fun r => r = L.part g ∧ A r) hp (WP.mono ?_ hbody))
  · rintro a G' m' d' ⟨hB, r, rH, ⟨rfl, _⟩, hi, hs⟩
    have hs' : (A ⋆ fun r => r = rH)
        (L.own (upd G' t (L.set (L.setPart g (L.part g)) p rH)) m' t) :=
      sep_mono_left (fun _ h => h.2) hs
    refine ⟨hB, rH, ?_, ?_⟩
    · simpa only [L.setPart_self] using hi
    · simpa only [L.setPart_self] using hs'
  · rintro a G' m' d' ⟨hB, rH, hi⟩
    exact ⟨hB, L.part g, rH, ⟨rfl, hA⟩, by rwa [L.setPart_self]⟩

variable {σ α : Type} [Packed α 32]

/-- A covered stop of a thread in the lock's code is charged, at an op that reserves nothing and
does not wait. -/
theorem Fits.charged (hP : L.Fits K P U ok) {t : ThreadId} {N : Nat} {G : ThreadId → γ} {g : γ}
    {op : SyncOp Tgt} (hg : L.ph g ≠ .gone) (hch : P.Covered t N G g)
    (hop : ∀ cr, ¬ P.fin g → P.StopOk cr t op g 0 := by exact fun _ h => ⟨h, trivial⟩) :
    P.Charged t op N G g :=
  hch.charged fun cr _ => hop cr fun hf => hg (hP.fin _ hf)

/-- The common shape of an op's rule: a pick, then a `MemM` op of `t` from the invariant at the
stop. The op returns (`hret`), which a protocol without a turn cost need not show (`Fits.pick`). -/
theorem Fits.pick_charged {count : Mem → Nat} {x : Nat → MemM β} (hP : L.Fits K P U ok) {s : σ}
    {t : ThreadId} {G : ThreadId → γ} {m : Mem} {n : Nat} {g : γ}
    (hi : P.inv (upd G t g) m) {Q : β × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (hch : P.Charged t (.pick count) m.threads.size G g)
    (hret : P.Partial ∨ ∀ c m, ((x c).run m).run ≠ none)
    (hnoErr : ∀ (G₁ : ThreadId → γ) (rX : Res) (m₁ : Mem) (c : Nat), G₁ t = g → L.Inv G₁ rX { m₁ with current := t } →
      (c < count { m₁ with current := t } ∨ count { m₁ with current := t } = 0 ∧ c = 0) →
      ∀ e, ((x c).run { m₁ with current := t }).run ≠ some (.error e))
    (h : ∀ k, n = k + 1 → ∀ (G₁ : ThreadId → γ) (rX : Res) (m₁ : Mem) (c : Nat) (r : β) (m' : Mem), G₁ t = g → L.Inv G₁ rX { m₁ with current := t } →
      U G₁ rX { m₁ with current := t } →
      ((x c).run { m₁ with current := t }).run = some (.ok (r, m')) → m'.threads = m₁.threads ∧
      Q (r, s) G₁ m' k) :
    P.WP t ((do let c ← (pickC count : CM Tgt σ Nat); callMC (x c)).run s) Q G m n := by
  simp only [StateT.run_bind]
  refine WP.bind (WP.pickC_charged fun k hk => ⟨g, hi, hch, fun G₁ m₁ hg₁ hi₁ ht c hcr => ?_⟩)
  obtain ⟨rX, hiL, hU, -⟩ := hP.curT t hi₁ ht
  have hU' := hP.curU t hU ht
  refine WP.callMC (fun e he => (hnoErr G₁ rX m₁ c hg₁ hiL hcr e he).elim) (fun r m' hr => ?_)
    fun hn => hret.resolve_right fun h => h _ _ hn
  obtain ⟨h1, h2⟩ := h k hk G₁ rX m₁ c r m' hg₁ hiL hU' hr
  exact ⟨by rw [h1], h2⟩

/-- `Fits.pick_charged` without a turn cost. -/
theorem Fits.pick {count : Mem → Nat} {x : Nat → MemM β} (hP : L.Fits K P U ok) {s : σ}
    {t : ThreadId} {G : ThreadId → γ} {m : Mem} {n : Nat} {g : γ} (hi : P.inv (upd G t g) m)
    {Q : β × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (hnoErr : ∀ (G₁ : ThreadId → γ) (rX : Res) (m₁ : Mem) (c : Nat), G₁ t = g → L.Inv G₁ rX { m₁ with current := t } →
      (c < count { m₁ with current := t } ∨ count { m₁ with current := t } = 0 ∧ c = 0) →
      ∀ e, ((x c).run { m₁ with current := t }).run ≠ some (.error e))
    (h : ∀ k, n = k + 1 → ∀ (G₁ : ThreadId → γ) (rX : Res) (m₁ : Mem) (c : Nat) (r : β) (m' : Mem), G₁ t = g → L.Inv G₁ rX { m₁ with current := t } →
      U G₁ rX { m₁ with current := t } →
      ((x c).run { m₁ with current := t }).run = some (.ok (r, m')) → m'.threads = m₁.threads ∧
      Q (r, s) G₁ m' k)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((do let c ← (pickC count : CM Tgt σ Nat); callMC (x c)).run s) Q G m n :=
  hP.pick_charged hi (.of_none hcost) (.inl (.inr hcost)) hnoErr h

/-- `lock`'s first try, `cmpxchg(unlocked → locked_once)`, by thread `t` at `out` (`g`), at an
entry place of the primitive (`hen`): it holds the lock, or it is at `spin`, or (it read
`contended`) at `p`, the futex wait or `spin` (as `wp_xchgLockOn`). The stop is covered; the thread
goes on with the ghost value that it stopped with. -/
theorem wp_casOn_covered (hP : L.Fits K P U ok) (S : States α) (hS : S.c = L.c) {p : LPh}
    (hp : p = .spin ∨ p = .wait) {s : σ} {t : ThreadId}
    {G : ThreadId → γ} {m : Mem} {n : Nat} {g : γ} (hg : L.ph g = .out) (hok : ok g)
    (hen : K.enter (K.pl.ph g))
    (hi : P.inv (upd G t g) m) {Q : Option α × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (hch : P.Covered t m.threads.size G g)
    (h : ∀ k, n = k + 1 → ∀ G₁ m' r, m'.current = t → G₁ t = g →
      ((r = none ∧ ∃ rL, P.inv (upd G₁ t (L.set g .holds rL)) m') ∨
       (r = some S.one ∧ P.inv (upd G₁ t (L.set g .spin rnil)) m') ∨
       (r = some S.two ∧ P.inv (upd G₁ t (L.set g p rnil)) m')) →
      Q (r, s) G₁ m' k) :
    P.WP t ((cmpxchgAsC .acquire .relaxed 4 L.ptr S.unl S.one : CM Tgt σ (Option α)).run s)
      Q G m n := by
  have := S.hasWord hS
  unfold cmpxchgAsC
  refine hP.pick_charged hi (hP.charged (by rw [hg]; decide) hch)
    (.inr fun c => cmpxchgAs_run_ne_none c _ _ _ _ _ _)
    (fun G₁ rX m₁ c hg₁ hiL hcr => hiL.w.cas_noErr S hS
      ((hiL.ht (t := t) (by rw [hg₁, hg]; decide)).1)
      (by show L.ph (G₁ t) ≠ _; rw [hg₁, hg]; decide) hcr)
    fun k hk G₁ rX m₁ c r m' hg₁ hiL hU hr => ?_
  have hph : L.pl G₁ t = .out := by simp only [pl]; rw [hg₁, hg]
  have hok₁ : ok (G₁ t) := by rw [hg₁]; exact hok
  have hng : L.ph (G₁ t) ≠ .gone := by rw [hg₁, hg]; decide
  have hnh : (L.ph (G₁ t)).held = false := by rw [hg₁, hg]; rfl
  have hnx : ∀ p, LPh.out.next p = true → (L.ph (G₁ t)).next p = true := fun _ =>
    LPh.next_of_eq (by rw [hg₁, hg])
  have hen₁ : L.ph (G₁ t) = .out → K.enter (K.pl.ph (G₁ t)) := fun _ => by rw [hg₁]; exact hen
  obtain ⟨hst, hcu, hcase⟩ := hiL.w.cas S hS hph hp rfl hr
  refine ⟨hst.threads, h k hk G₁ m' r hcu hg₁ ?_⟩
  have hrel : L.ph (G₁ t) = .holds → ∀ p : LPh, p ≠ .holds →
      L.Before m' (({ m₁ with current := t } : Mem).clocks[t]!) := fun h => by
    rw [h] at hnh; cases hnh
  rcases hcase with ⟨rfl, hF, hw, hacq⟩ | ⟨rfl, hw⟩ | ⟨rfl, hw⟩
  · obtain ⟨rL, hfr, hl⟩ := hiL.acq hst hnh hng hF hacq hw
      (hP.gather _ _ _ _ t hiL hU hst hF hacq)
    refine .inl ⟨rfl, rL, ?_⟩
    have := hP.step hiL hU hok₁ (hnx _ rfl) hen₁ hst (fun h' => hrel h' _) (.acquire hnh hF hfr) hl
    rwa [hg₁] at this
  · refine .inr (.inl ⟨rfl, ?_⟩)
    have := hP.step hiL hU hok₁ (hnx _ rfl) hen₁ hst (fun h' => hrel h' _) (.none hnh rfl)
      (hiL.lstepAt hst hnh hng (by decide) hw)
    rwa [hg₁] at this
  · refine .inr (.inr ⟨rfl, ?_⟩)
    rcases hp with rfl | rfl <;>
    · have := hP.step hiL hU hok₁ (hnx _ rfl) hen₁ hst (fun h' => hrel h' _) (.none hnh rfl)
        (hiL.lstepAt hst hnh hng (by decide) hw)
      rwa [hg₁] at this

/-- `wp_casOn_covered` without a turn cost. -/
theorem wp_casOn (hP : L.Fits K P U ok) (S : States α) (hS : S.c = L.c) {p : LPh}
    (hp : p = .spin ∨ p = .wait) {s : σ} {t : ThreadId}
    {G : ThreadId → γ} {m : Mem} {n : Nat} {g : γ} (hg : L.ph g = .out) (hok : ok g)
    (hen : K.enter (K.pl.ph g))
    (hi : P.inv (upd G t g) m) {Q : Option α × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∀ G₁ m' r, m'.current = t →
      ((r = none ∧ ∃ rL, P.inv (upd G₁ t (L.set g .holds rL)) m') ∨
       (r = some S.one ∧ P.inv (upd G₁ t (L.set g .spin rnil)) m') ∨
       (r = some S.two ∧ P.inv (upd G₁ t (L.set g p rnil)) m')) →
      Q (r, s) G₁ m' k)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((cmpxchgAsC .acquire .relaxed 4 L.ptr S.unl S.one : CM Tgt σ (Option α)).run s)
      Q G m n :=
  wp_casOn_covered hP S hS hp hg hok hen hi (.of_none hcost)
    fun k hk G₁ m' r hc _ => h k hk G₁ m' r hc

/-- A lock step of `t` (not the holder) to a place `p` that does not hold the lock, as the
protocol's invariant. -/
theorem Fits.stepAt (hP : L.Fits K P U ok) {G₁ : ThreadId → γ} {rX : Res} {m₁ m' : Mem}
    {t : ThreadId} {g : γ} {p : LPh} (hg₁ : G₁ t = g) (hok : ok g) (hn : (L.ph g).next p = true)
    (hen : L.ph g = .out → K.enter (K.pl.ph g)) (hnh : (L.ph g).held = false)
    (hp : p.held = false) (hiL : L.Inv G₁ rX m₁)
    (hU : U G₁ rX m₁) (hst : L.Step t m₁ m') (hw : L.WInv (upd (L.pl G₁) t p) m') :
    P.inv (upd G₁ t (L.set g p rnil)) m' := by
  subst hg₁
  exact hP.step hiL hU hok hn hen hst (fun h => by rw [h] at hnh; cases hnh) (.none hnh hp)
    (hiL.lstepAt hst hnh (LPh.ne_gone_of_next hn) hp hw)

/-- An acquire of `t` as the protocol's invariant. -/
theorem Fits.stepAcq (hP : L.Fits K P U ok) {G₁ : ThreadId → γ} {rX : Res} {m₁ m' : Mem}
    {t : ThreadId} {g : γ} (hg₁ : G₁ t = g) (hok : ok g) (hn : (L.ph g).next .holds = true)
    (hen : L.ph g = .out → K.enter (K.pl.ph g)) (hnh : (L.ph g).held = false)
    (hiL : L.Inv G₁ rX m₁) (hU : U G₁ rX m₁)
    (hst : L.Step t m₁ m') (hF : L.Free G₁) (hacq : L.Acq (L.pl G₁) t m₁ m')
    (hw : L.WInv (upd (L.pl G₁) t .holds) m') :
    ∃ rL, P.inv (upd G₁ t (L.set g .holds rL)) m' := by
  subst hg₁
  obtain ⟨rL, hfr, hl⟩ := hiL.acq hst hnh (LPh.ne_gone_of_next hn) hF hacq hw
    (hP.gather _ _ _ _ t hiL hU hst hF hacq)
  exact ⟨rL, hP.step hiL hU hok hn hen hst (fun h => by rw [h] at hnh; cases hnh)
    (.acquire hnh hF hfr) hl⟩

/-- A release of the holder `t` (to `out` or `wake`, `hn`) as the protocol's invariant. -/
theorem Fits.stepRel (hP : L.Fits K P U ok) {G₁ : ThreadId → γ} {rX : Res} {m₁ m' : Mem}
    {t : ThreadId} {g : γ} {p : LPh} (hg₁ : G₁ t = g) (hok : ok g) (hph : L.ph g = .holds)
    (hn : LPh.holds.next p = true)
    (hp : p.held = false) (hiL : L.Inv G₁ rX m₁) (hU : U G₁ rX m₁) (hst : L.Step t m₁ m')
    (hbf : L.Before m' (m₁.clocks[t]!)) (hrel : L.Rel t (upd (L.pl G₁) t p) m₁ m')
    (hw : L.WInv (upd (L.pl G₁) t p) m') :
    P.inv (upd G₁ t (L.set g p rnil)) m' := by
  subst hg₁
  obtain ⟨hfr, hl⟩ := hiL.rel hst hph hp hrel hw
  exact hP.step hiL hU hok (LPh.next_of_eq hph hn) (fun h => nomatch hph.symm.trans h) hst
    (fun _ hp' => hbf) (.release hph hp hfr) hl

/-- `lock`'s loop, `xchg(contended)`, by thread `t` at `spin` (`g`): it holds the lock, or it
goes to `p`: the futex wait (`wait`, a wait model's next step) or `spin` (a wait that has steps
of its own before it sleeps: the OS wait `wp_osWait` in std's translated `Thread.Futex.wait`, and
the `Io` futex contract's `waitLock_wp`). The stop is covered; the thread goes on with the ghost
value that it stopped with, and an exchange that finds the lock taken proves that it is not free. -/
theorem wp_xchgLockOn_covered (hP : L.Fits K P U ok) (S : States α) (hS : S.c = L.c) {p : LPh}
    (hp : p = .spin ∨ p = .wait) {s : σ}
    {t : ThreadId} {G : ThreadId → γ} {m : Mem} {n : Nat} {g : γ} (hg : L.ph g = .spin)
    (hok : ok g) (hi : P.inv (upd G t g) m) {Q : α × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (hch : P.Covered t m.threads.size G g)
    (h : ∀ k, n = k + 1 → ∀ G₁ m' r, m'.current = t → G₁ t = g →
      ((r = S.unl ∧ ∃ rL, P.inv (upd G₁ t (L.set g .holds rL)) m') ∨
       (r ≠ S.unl ∧ ¬ L.Free G₁ ∧ P.inv (upd G₁ t (L.set g p rnil)) m')) →
      Q (r, s) G₁ m' k) :
    P.WP t ((atomicRmwAsC .xchg .acquire 4 L.ptr S.two : CM Tgt σ α).run s) Q G m n := by
  have := S.hasWord hS
  unfold atomicRmwAsC
  refine hP.pick_charged hi (hP.charged (by rw [hg]; decide) hch)
    (.inr fun c => atomicRmwAs_run_ne_none c _ _ _ _ _)
    (fun G₁ rX m₁ c hg₁ hiL hcr => hiL.w.xchg_noErr S hS
      ((hiL.ht (t := t) (by rw [hg₁, hg]; decide)).1)
      (by show L.ph (G₁ t) ≠ _; rw [hg₁, hg]; decide) hcr)
    fun k hk G₁ rX m₁ c r m' hg₁ hiL hU hr => ?_
  have hph : L.pl G₁ t = .spin := by show L.ph (G₁ t) = _; rw [hg₁, hg]
  obtain ⟨hst, hcu, hcase⟩ := hiL.w.xchgLock S hS hph hp rfl hr
  refine ⟨hst.threads, h k hk G₁ m' r hcu hg₁ ?_⟩
  rcases hcase with ⟨hr', hF, hw, hacq⟩ | ⟨hr', hnF, hw⟩
  · exact .inl ⟨hr', hP.stepAcq hg₁ hok (LPh.next_of_eq hg rfl)
      (fun h => nomatch hg.symm.trans h) (by rw [hg]; decide) hiL hU hst hF hacq hw⟩
  · rcases hp with rfl | rfl <;>
    exact .inr ⟨hr', hnF, hP.stepAt hg₁ hok (LPh.next_of_eq hg rfl)
      (fun h => nomatch hg.symm.trans h) (by rw [hg]; decide) (by decide) hiL hU hst hw⟩

/-- `wp_xchgLockOn_covered` without a turn cost. -/
theorem wp_xchgLockOn (hP : L.Fits K P U ok) (S : States α) (hS : S.c = L.c) {p : LPh}
    (hp : p = .spin ∨ p = .wait) {s : σ}
    {t : ThreadId} {G : ThreadId → γ} {m : Mem} {n : Nat} {g : γ} (hg : L.ph g = .spin)
    (hok : ok g) (hi : P.inv (upd G t g) m) {Q : α × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∀ G₁ m' r, m'.current = t →
      ((r = S.unl ∧ ∃ rL, P.inv (upd G₁ t (L.set g .holds rL)) m') ∨
       (r ≠ S.unl ∧ P.inv (upd G₁ t (L.set g p rnil)) m')) →
      Q (r, s) G₁ m' k)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((atomicRmwAsC .xchg .acquire 4 L.ptr S.two : CM Tgt σ α).run s) Q G m n :=
  wp_xchgLockOn_covered hP S hS hp hg hok hi (.of_none hcost) fun k hk G₁ m' r hc _ hr =>
    h k hk G₁ m' r hc (hr.imp_right fun h => ⟨h.1, h.2.2⟩)

/-- `unlock`'s `xchg(unlocked)`, by the holder `t` (`g`). The stop is covered; the thread goes on with
the ghost value that it stopped with. -/
theorem wp_xchgUnlockOn_covered (hP : L.Fits K P U ok) (S : States α) (hS : S.c = L.c) {s : σ}
    {t : ThreadId} {G : ThreadId → γ} {m : Mem} {n : Nat} {g : γ} (hg : L.ph g = .holds)
    (hok : ok g) (hi : P.inv (upd G t g) m) {Q : α × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (hch : P.Covered t m.threads.size G g)
    (h : ∀ k, n = k + 1 → ∀ G₁ m' r, m'.current = t → G₁ t = g →
      ((r = S.one ∧ P.inv (upd G₁ t (L.set g .out rnil)) m') ∨
       (r = S.two ∧ P.inv (upd G₁ t (L.set g .wake rnil)) m')) →
      Q (r, s) G₁ m' k) :
    P.WP t ((atomicRmwAsC .xchg .release 4 L.ptr S.unl : CM Tgt σ α).run s) Q G m n := by
  have := S.hasWord hS
  unfold atomicRmwAsC
  refine hP.pick_charged hi (hP.charged (by rw [hg]; decide) hch)
    (.inr fun c => atomicRmwAs_run_ne_none c _ _ _ _ _)
    (fun G₁ rX m₁ c hg₁ hiL hcr => hiL.w.xchg_noErr S hS
      ((hiL.ht (t := t) (by rw [hg₁, hg]; decide)).1)
      (by show L.ph (G₁ t) ≠ _; rw [hg₁, hg]; decide) hcr)
    fun k hk G₁ rX m₁ c r m' hg₁ hiL hU hr => ?_
  have hph : L.pl G₁ t = .holds := by show L.ph (G₁ t) = _; rw [hg₁, hg]
  obtain ⟨hst, hcu, hbf, hcase⟩ := hiL.w.xchgUnlock S hS hph rfl hr
  refine ⟨hst.threads, h k hk G₁ m' r hcu hg₁ ?_⟩
  rcases hcase with ⟨hr', hw, hrel⟩ | ⟨hr', hw, hrel⟩
  · exact .inl ⟨hr', hP.stepRel hg₁ hok hg rfl (by decide) hiL hU hst hbf hrel hw⟩
  · exact .inr ⟨hr', hP.stepRel hg₁ hok hg rfl (by decide) hiL hU hst hbf hrel hw⟩

/-- `wp_xchgUnlockOn_covered` without a turn cost. -/
theorem wp_xchgUnlockOn (hP : L.Fits K P U ok) (S : States α) (hS : S.c = L.c) {s : σ}
    {t : ThreadId} {G : ThreadId → γ} {m : Mem} {n : Nat} {g : γ} (hg : L.ph g = .holds)
    (hok : ok g) (hi : P.inv (upd G t g) m) {Q : α × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∀ G₁ m' r, m'.current = t →
      ((r = S.one ∧ P.inv (upd G₁ t (L.set g .out rnil)) m') ∨
       (r = S.two ∧ P.inv (upd G₁ t (L.set g .wake rnil)) m')) →
      Q (r, s) G₁ m' k)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((atomicRmwAsC .xchg .release 4 L.ptr S.unl : CM Tgt σ α).run s) Q G m n :=
  wp_xchgUnlockOn_covered hP S hS hg hok hi (.of_none hcost)
    fun k hk G₁ m' r hc _ => h k hk G₁ m' r hc

/-- **The scheduler's wake** (`SyncOp.wake`) of `c ≥ 1` waiters at the lock's word, by thread `t`
at `wake` (`g`): it goes on at `out` (`WInv.wakePtr`). The wake of `os_unfair_lock_unlock`
(premise OSL-01, `wp_unfairWake`) and of the hand model of `std.Io`'s futex
(`IoFutexImpl.hand`). The stop is covered; the thread goes on with the ghost value that it stopped
with. -/
theorem wp_syncWakeOn_covered (hP : L.Fits K P U ok) {c : Nat} (hc : 1 ≤ c) {t : ThreadId}
    {G : ThreadId → γ} {m : Mem} {n : Nat} {g : γ} (hg : L.ph g = .wake) (hok : ok g)
    (hi : P.inv (upd G t g) m) {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (hch : P.Covered t m.threads.size G g)
    (h : ∀ d, d < n → ∀ G₁ m', m'.current = t → G₁ t = g →
      P.inv (upd G₁ t (L.set g .out rnil)) m' → Q () G₁ m' d) :
    P.WP t (discard (ConcM.sync (Tgt := Tgt) (.wake L.ptr c))) Q G m n := by
  have := hP.hasWord hi (by rw [hg]; rfl)
  show P.WP t ((fun _ => ()) <$> ConcM.sync (Tgt := Tgt) (.wake L.ptr c)) Q G m n
  refine WP.map (WP.syncC fun k hk => ⟨g, hi, hP.charged (by rw [hg]; decide) hch,
    fun G₁ m₁ hg₁ hi₁ _ cs m' hw => ?_⟩)
  obtain ⟨rX, hiL, hU⟩ := (hP.inv _ _).mp hi₁
  have hph : L.pl G₁ t = .wake := by show L.ph (G₁ t) = _; rw [hg₁, hg]
  obtain ⟨hst, hcu, hl⟩ := hiL.w.wakePtr hph hc hw
  exact h k (by omega) G₁ m' hcu hg₁
    (hP.stepAt hg₁ hok (LPh.next_of_eq hg rfl) (fun h => nomatch hg.symm.trans h)
      (by rw [hg]; decide) (by decide) hiL hU hst hl)

/-- `wp_syncWakeOn_covered` without a turn cost. -/
theorem wp_syncWakeOn (hP : L.Fits K P U ok) {c : Nat} (hc : 1 ≤ c) {t : ThreadId}
    {G : ThreadId → γ} {m : Mem} {n : Nat} {g : γ} (hg : L.ph g = .wake) (hok : ok g)
    (hi : P.inv (upd G t g) m) {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ d, d < n → ∀ G₁ m', m'.current = t → P.inv (upd G₁ t (L.set g .out rnil)) m' →
      Q () G₁ m' d)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t (discard (ConcM.sync (Tgt := Tgt) (.wake L.ptr c))) Q G m n :=
  wp_syncWakeOn_covered hP hc hg hok hi (.of_none hcost) fun d hd G₁ m' hc _ => h d hd G₁ m' hc

/-- `os_unfair_lock_unlock`'s wake of one waiter (`futexWakeAt`, premise OSL-01) by thread `t` at
`wake` (`g`): it goes on at `out` (`wp_syncWakeOn`). -/
theorem wp_unfairWake (hP : L.Fits K P U ok) {t : ThreadId} {G : ThreadId → γ}
    {m : Mem} {n : Nat} {g : γ} (hg : L.ph g = .wake) (hok : ok g) (hi : P.inv (upd G t g) m)
    {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ d, d < n → ∀ G₁ m', m'.current = t → P.inv (upd G₁ t (L.set g .out rnil)) m' →
      Q () G₁ m' d)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t (futexWakeAt L.ptr (1 : BitVec 32) : ConcM Tgt Unit) Q G m n :=
  wp_syncWakeOn hP (by decide) hg hok hi h

/-! ### `ok = True`: every thread runs the lock's code -/

theorem wp_cas (hP : L.Fits K P U fun _ => True) (S : States α) (hS : S.c = L.c) {s : σ}
    {t : ThreadId} {G : ThreadId → γ} {m : Mem} {n : Nat} {g : γ} (hg : L.ph g = .out)
    (hen : K.enter (K.pl.ph g)) (hi : P.inv (upd G t g) m)
    {Q : Option α × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∀ G₁ m' r, m'.current = t →
      ((r = none ∧ ∃ rL, P.inv (upd G₁ t (L.set g .holds rL)) m') ∨
       (r = some S.one ∧ P.inv (upd G₁ t (L.set g .spin rnil)) m') ∨
       (r = some S.two ∧ P.inv (upd G₁ t (L.set g .wait rnil)) m')) →
      Q (r, s) G₁ m' k)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((cmpxchgAsC .acquire .relaxed 4 L.ptr S.unl S.one : CM Tgt σ (Option α)).run s)
      Q G m n := wp_casOn hP S hS (.inr rfl) hg trivial hen hi h

theorem wp_xchgLock (hP : L.Fits K P U fun _ => True) (S : States α) (hS : S.c = L.c) {s : σ}
    {t : ThreadId} {G : ThreadId → γ} {m : Mem} {n : Nat} {g : γ} (hg : L.ph g = .spin)
    (hi : P.inv (upd G t g) m)
    {Q : α × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∀ G₁ m' r, m'.current = t →
      ((r = S.unl ∧ ∃ rL, P.inv (upd G₁ t (L.set g .holds rL)) m') ∨
       (r ≠ S.unl ∧ P.inv (upd G₁ t (L.set g .wait rnil)) m')) →
      Q (r, s) G₁ m' k)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((atomicRmwAsC .xchg .acquire 4 L.ptr S.two : CM Tgt σ α).run s) Q G m n :=
  wp_xchgLockOn hP S hS (.inr rfl) hg trivial hi h

theorem wp_xchgUnlock (hP : L.Fits K P U fun _ => True) (S : States α) (hS : S.c = L.c)
    {s : σ} {t : ThreadId} {G : ThreadId → γ} {m : Mem} {n : Nat} {g : γ}
    (hg : L.ph g = .holds)
    (hi : P.inv (upd G t g) m) {Q : α × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∀ G₁ m' r, m'.current = t →
      ((r = S.one ∧ P.inv (upd G₁ t (L.set g .out rnil)) m') ∨
       (r = S.two ∧ P.inv (upd G₁ t (L.set g .wake rnil)) m')) →
      Q (r, s) G₁ m' k)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((atomicRmwAsC .xchg .release 4 L.ptr S.unl : CM Tgt σ α).run s) Q G m n :=
  wp_xchgUnlockOn hP S hS hg trivial hi h

/-! ### `Thread.Mutex` (0.15.2): the ops on bits

Stated for any `ok` (a thread with `ok` runs the lock's code), as `MutexImpl` quantifies over it;
`ok = True` gives them with `trivial`. -/

/-- A thread at `spin` (`g`) goes to the futex wait: no memory step. -/
theorem Fits.toWait (hP : L.Fits K P U ok) {t : ThreadId} {G : ThreadId → γ} {m : Mem} {g : γ}
    (hok : ok g) (hg : L.ph g = .spin) (hi : P.inv (upd G t g) m) :
    P.inv (upd G t (L.set g .wait rnil)) m := by
  have := hP.hasWord hi (by rw [hg]; rfl)
  obtain ⟨rX, hiL, hU⟩ := (hP.inv _ _).mp hi
  have hph : L.pl (upd G t g) t = .spin := by show L.ph (upd G t g t) = _; rw [upd_self]; exact hg
  have hnh : (L.pl (upd G t g) t).held = false := by rw [hph]; rfl
  have hng : L.pl (upd G t g) t ≠ .gone := by rw [hph]; decide
  have hl := hiL.w.queue (c := m.current) (ws := m.waiters) (wk := m.woken) (p := .wait) hnh hng
    (by decide) (by decide) (absurd ‹_›)
    (fq_keep hiL.w (by rw [hph]; decide) (by rw [hph]; decide) (by rw [hph]; decide))
    (wit_keep hiL.w hnh (by decide)
      (fun _ => hiL.w.notQ (by rw [hph]; decide) (by rw [hph]; decide) (by rw [hph]; decide))
      fun _ => rfl)
  have hm : ({ m with current := m.current, waiters := m.waiters, woken := m.woken } : Mem) = m := by
    cases m; rfl
  rw [hm] at hl
  have := hP.stepAt (G₁ := upd G t g) (upd_self _ _ _) hok (LPh.next_of_eq hg rfl)
    (fun h => nomatch hg.symm.trans h) (by rw [hg]; decide) (by decide) hiL hU
    (Step.same rfl rfl rfl rfl rfl rfl rfl) hl
  rwa [upd_upd] at this

/-- `tryLock`, `or(1)` with an acquire, by thread `t` at `out` (`g`), at an entry place of the
primitive (`hen`). -/
theorem wp_orLock {p : LPh} (hp : p = .spin ∨ p = .out) (hP : L.Fits K P U ok) (hc3 : L.c = 3)
    {s : σ} {t : ThreadId} {G : ThreadId → γ}
    {m : Mem} {n : Nat} {g : γ} (hg : L.ph g = .out) (hok : ok g) (hen : K.enter (K.pl.ph g))
    (hi : P.inv (upd G t g) m)
    {Q : BitVec 32 × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∀ G₁ m' r, m'.current = t →
      ((r = 0 ∧ ∃ rL, P.inv (upd G₁ t (L.set g .holds rL)) m') ∨
       ((r = 1 ∨ r = 3) ∧ P.inv (upd G₁ t (L.set g p rnil)) m')) →
      Q (r, s) G₁ m' k)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((atomicRmwC .or false .acquire 4 L.ptr (1 : BitVec 32) : CM Tgt σ (BitVec 32)).run s)
      Q G m n := by
  have : L.HasWord := ⟨by omega⟩
  unfold atomicRmwC
  refine hP.pick hi
    (fun G₁ rX m₁ c hg₁ hiL hcr => hiL.w.rmw_noErr (by omega)
      ((hiL.ht (t := t) (by rw [hg₁, hg]; decide)).1)
      (by show L.ph (G₁ t) ≠ _; rw [hg₁, hg]; decide) hcr)
    fun k hk G₁ rX m₁ c r m' hg₁ hiL hU hr => ?_
  have hph : L.pl G₁ t = .out := by show L.ph (G₁ t) = _; rw [hg₁, hg]
  obtain ⟨hst, hcu, hcase⟩ := hiL.w.orLock hp hc3 hph rfl hr
  refine ⟨hst.threads, h k hk G₁ m' r hcu ?_⟩
  rcases hcase with ⟨hr', hF, hw, hacq⟩ | ⟨hr', hw⟩
  · exact .inl ⟨hr', hP.stepAcq hg₁ hok (LPh.next_of_eq hg rfl) (fun _ => hen)
      (by rw [hg]; decide) hiL hU hst hF hacq hw⟩
  · rcases hp with rfl | rfl <;>
    exact .inr ⟨hr', hP.stepAt hg₁ hok (LPh.next_of_eq hg rfl) (fun _ => hen)
      (by rw [hg]; decide) (by decide) hiL hU hst hw⟩

/-- `tryLock` off x86, a weak acquire `cmpxchg` `0 → 1` (`WInv.casWeakLock`), by thread `t` at
`out` (`g`), at an entry place of the primitive (`hen`): it holds the lock, or (any failure,
spurious ones too) it is at `spin`. -/
theorem wp_casWeakLock [L.HasWord] {p : LPh} (hp : p = .spin ∨ p = .out) (hP : L.Fits K P U ok) (hc1 : L.c ≠ 1)
    {s : σ} {t : ThreadId}
    {G : ThreadId → γ}
    {m : Mem} {n : Nat} {g : γ} (hg : L.ph g = .out) (hok : ok g) (hen : K.enter (K.pl.ph g))
    (hi : P.inv (upd G t g) m)
    {Q : Option (BitVec 32) × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∀ G₁ m' r, m'.current = t →
      ((r = none ∧ ∃ rL, P.inv (upd G₁ t (L.set g .holds rL)) m') ∨
       ((∃ v, r = some v) ∧ P.inv (upd G₁ t (L.set g p rnil)) m')) →
      Q (r, s) G₁ m' k)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((cmpxchgWeakC (n := 32) .acquire .relaxed 4 L.ptr (0 : BitVec 32) 1 :
      CM Tgt σ _).run s) Q G m n := by
  unfold cmpxchgWeakC
  refine hP.pick hi
    (fun G₁ rX m₁ c hg₁ hiL hcr => hiL.w.casWeakLock_noErr hc1
      ((hiL.ht (t := t) (by rw [hg₁, hg]; decide)).1)
      (by show L.ph (G₁ t) ≠ _; rw [hg₁, hg]; decide) hcr)
    fun k hk G₁ rX m₁ c r m' hg₁ hiL hU hr => ?_
  have hph : L.pl G₁ t = .out := by show L.ph (G₁ t) = _; rw [hg₁, hg]
  obtain ⟨hst, hcu, hcase⟩ := hiL.w.casWeakLock hp hc1 hph rfl hr
  refine ⟨hst.threads, h k hk G₁ m' r hcu ?_⟩
  rcases hcase with ⟨hr', hF, hw, hacq⟩ | ⟨hr', hw⟩
  · exact .inl ⟨hr', hP.stepAcq hg₁ hok (LPh.next_of_eq hg rfl) (fun _ => hen)
      (by rw [hg]; decide) hiL hU hst hF hacq hw⟩
  · rcases hp with rfl | rfl <;>
    exact .inr ⟨hr', hP.stepAt hg₁ hok (LPh.next_of_eq hg rfl) (fun _ => hen)
      (by rw [hg]; decide) (by decide) hiL hU hst hw⟩

/-- A relaxed load of an integer word (`L.c ≠ 1`) by thread `t` (`g`, not `gone`, `away` or
`holdsAway`; at `out` at an entry place of the primitive): no place changes. -/
theorem wp_loadLock [L.HasWord] (hP : L.Fits K P U ok) (hc1 : L.c ≠ 1) {s : σ} {t : ThreadId}
    {G : ThreadId → γ}
    {m : Mem} {n : Nat} {g : γ} (hg : L.ph g ≠ .gone) (hna : L.ph g ≠ .away)
    (hz : L.ph g ≠ .holdsAway) (hok : ok g) (hen : L.ph g = .out → K.enter (K.pl.ph g))
    (hi : P.inv (upd G t g) m)
    {Q : BitVec 32 × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∀ G₁ m' r, m'.current = t → P.inv (upd G₁ t g) m' → Q (r, s) G₁ m' k)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((atomicLoadC (n := 32) .relaxed 4 L.ptr : CM Tgt σ (BitVec 32)).run s) Q G m n := by
  unfold atomicLoadC
  refine hP.pick hi
    (fun G₁ rX m₁ c hg₁ hiL hcr => hiL.w.load_noErr hc1 ((hiL.ht (t := t) (by rw [hg₁]; exact hg)).1)
      (by show L.ph (G₁ t) ≠ _; rw [hg₁]; exact hg) hcr)
    fun k hk G₁ rX m₁ c r m' hg₁ hiL hU hr => ?_
  obtain ⟨hst, hcu, hl⟩ := hiL.w.load rfl ((hiL.ht (t := t) (by rw [hg₁]; exact hg)).1) rfl hr
  refine ⟨hst.threads, h k hk G₁ m' r hcu ?_⟩
  rw [← hg₁, upd_same]
  exact hP.stay hiL hU (by rw [hg₁]; exact hok) (by rw [hg₁]; exact hg) (by rw [hg₁]; exact hna)
    (by rw [hg₁]; exact hz) (by rw [hg₁]; exact hen) hst (hiL.lstay hst hl)

/-! ### `os_unfair_lock` (macOS; premise OSL-01)

The operations of the C lock's contract (`ZigLean/Conc/Call.lean`), at the word of
`os_unfair_lock` (`L.c = 1`: its in-use state is the lock's handle bytes, `LockWord.Bytes`). The OS
rows over them have `wp_osUnfairLock` and `wp_osUnfairUnlock` (`ZigLean/Sep/Std/ThreadMutex.lean`). -/

/-- One try of `os_unfair_lock_lock`/`trylock` (`osUnfairTryC`), by thread `t` at `out` (at an
entry place of the primitive) or `spin` (`g`): it holds the lock, or it goes to `wait`. -/
theorem wp_unfairTry (hP : L.Fits K P U ok) (hc1 : L.c = 1) {s : σ} {t : ThreadId}
    {G : ThreadId → γ} {m : Mem} {n : Nat} {g : γ} (hg : L.ph g = .out ∨ L.ph g = .spin)
    (hok : ok g) (hen : L.ph g = .out → K.enter (K.pl.ph g))
    (hi : P.inv (upd G t g) m) {Q : Bool × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∀ G₁ m' r, m'.current = t →
      ((r = true ∧ ∃ rL, P.inv (upd G₁ t (L.set g .holds rL)) m') ∨
       (r = false ∧ P.inv (upd G₁ t (L.set g .wait rnil)) m')) →
      Q (r, s) G₁ m' k)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((osUnfairTryC L.ptr : CM Tgt σ Bool).run s) Q G m n := by
  have : L.HasWord := ⟨by omega⟩
  have hnh : (L.ph g).held = false := by rcases hg with h | h <;> rw [h] <;> rfl
  have hng : L.ph g ≠ .gone := by rcases hg with h | h <;> rw [h] <;> decide
  have hnx : ∀ p, p = .holds ∨ p = .wait → (L.ph g).next p = true := by
    rintro p (rfl | rfl) <;> rcases hg with h | h <;> rw [h] <;> rfl
  unfold osUnfairTryC
  refine hP.pick hi
    (fun G₁ rX m₁ c hg₁ hiL hcr => hiL.w.unfairTry_noErr hc1
      ((hiL.ht (t := t) (by rw [hg₁]; exact hng)).1)
      (by show L.ph (G₁ t) ≠ _; rw [hg₁]; exact hng) hcr)
    fun k hk G₁ rX m₁ c r m' hg₁ hiL hU hr => ?_
  have hph : L.pl G₁ t = .out ∨ L.pl G₁ t = .spin := by
    show L.ph (G₁ t) = _ ∨ L.ph (G₁ t) = _; rw [hg₁]; exact hg
  obtain ⟨hst, hcu, hcase⟩ := hiL.w.unfairTry hc1 hph rfl hr
  refine ⟨hst.threads, h k hk G₁ m' r hcu ?_⟩
  rcases hcase with ⟨rfl, hF, hw, hacq⟩ | ⟨rfl, hw⟩
  · exact .inl ⟨rfl, hP.stepAcq hg₁ hok (hnx _ (.inl rfl)) hen hnh hiL hU hst hF hacq hw⟩
  · exact .inr ⟨rfl, hP.stepAt hg₁ hok (hnx _ (.inr rfl)) hen hnh (by decide) hiL hU hst hw⟩

/-- The recursion check of `os_unfair_lock_lock` (`Thread.unfairRecursionCheck`) by thread `t`
(`g`, which does not hold the lock), the current thread: it passes and changes nothing. -/
theorem wp_recursionCheck [L.HasWord] (hP : L.Fits K P U ok) {t : ThreadId} {G : ThreadId → γ}
    {m : Mem} {n : Nat} {g : γ} (hg : (L.ph g).held = false) (hc : m.current = t)
    (hi : P.inv (upd G t g) m) {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (h : Q () G m n) :
    P.WP t (ConcM.liftMem (Thread.unfairRecursionCheck L.ptr) : ConcM Tgt Unit) Q G m n := by
  obtain ⟨rX, hiL, -⟩ := (hP.inv _ _).mp hi
  have hrun := hiL.w.recursionCheck (t := t)
    (by show (L.ph (upd G t g t)).held = _; rw [upd_self]; exact hg) hc
  refine WP.liftMem (fun e he => ?_) (fun a m' hr => ?_) fun hn => ?_
  · rw [hrun] at he; cases he
  · rw [hrun] at hr; cases hr; exact ⟨rfl, h⟩
  · rw [hrun] at hn; cases hn

/-- The sleep of `os_unfair_lock_lock` (`osUnfairWaitC`), by thread `t` at `wait` (`g`): it goes
on at `spin`. -/
theorem wp_unfairWait (hP : L.Fits K P U ok) (hc1 : L.c = 1) {s : σ} {t : ThreadId}
    {G : ThreadId → γ} {m : Mem} {n : Nat} {g : γ} (hg : L.ph g = .wait) (hok : ok g)
    (hi : P.inv (upd G t g) m) {Q : Unit × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∀ G₁ m', m'.current = t →
      P.inv (upd G₁ t (L.set g .spin rnil)) m' → Q ((), s) G₁ m' k)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((osUnfairWaitC L.ptr : CM Tgt σ Unit).run s) Q G m n := by
  have : L.HasWord := ⟨by omega⟩
  refine WP.osUnfairWaitC fun k hk => ⟨g, hi, fun G₁ m₁ hg₁ hi₁ => ?_⟩
  obtain ⟨rX, hiL, hU⟩ := (hP.inv _ _).mp hi₁
  have hph : L.pl G₁ t = .wait := by show L.ph (G₁ t) = _; rw [hg₁, hg]
  have hok₁ : ok (G₁ t) := by rw [hg₁]; exact hok
  have hng : L.ph (G₁ t) ≠ .gone := by rw [hg₁, hg]; decide
  have hwo := hiL.w.unfairWait_ok (hiL.ht hng).1 hng
  refine ⟨fun _ => hP.live hiL hU (by rw [hg₁]; exact hg), fun hq => ⟨fun _ => hwo,
    fun _ he => Zig.Conc.Proto.noErr_of_ok hwo he, fun b m' hw => ?_⟩⟩
  obtain ⟨hst, hb⟩ := hiL.w.unfairSleep hc1 hph hq hw
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hb ⊢
    exact h k hk G₁ m' hb.1
      (hP.stepAt hg₁ hok (LPh.next_of_eq hg rfl) (fun h => nomatch hg.symm.trans h)
        (by rw [hg]; decide) (by decide) hiL hU hst hb.2)
  · simp only [↓reduceIte] at hb ⊢
    obtain ⟨hst', hcu', hl'⟩ := hiL.w.spurious hph hq
    exact ⟨hP.stay hiL hU hok₁ hng (by rw [hg₁, hg]; decide) (by rw [hg₁, hg]; decide)
        (by rw [hg₁, hg]; nofun) hst (hiL.lstay hst hb),
      h k hk G₁ _ hcu'
        (hP.stepAt hg₁ hok (LPh.next_of_eq hg rfl) (fun h => nomatch hg.symm.trans h)
          (by rw [hg]; decide) (by decide) hiL hU hst' hl')⟩

/-- The release of `os_unfair_lock_unlock` (`osUnfairReleaseC`), by the holder `t` (`g`): it goes
to the futex wake. -/
theorem wp_unfairRelease (hP : L.Fits K P U ok) (hc1 : L.c = 1) {s : σ} {t : ThreadId}
    {G : ThreadId → γ} {m : Mem} {n : Nat} {g : γ} (hg : L.ph g = .holds) (hok : ok g)
    (hi : P.inv (upd G t g) m) {Q : Unit × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∀ G₁ m', m'.current = t →
      P.inv (upd G₁ t (L.set g .wake rnil)) m' → Q ((), s) G₁ m' k)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((osUnfairReleaseC L.ptr : CM Tgt σ Unit).run s) Q G m n := by
  have : L.HasWord := ⟨by omega⟩
  unfold osUnfairReleaseC
  refine hP.pick hi
    (fun G₁ rX m₁ c hg₁ hiL hcr => hiL.w.unfairRelease_noErr hc1
      ((hiL.ht (t := t) (by rw [hg₁, hg]; decide)).1)
      (by show L.ph (G₁ t) ≠ _; rw [hg₁, hg]; decide)
      (by show (L.ph (G₁ t)).held = _; rw [hg₁, hg]; rfl) hcr)
    fun k hk G₁ rX m₁ c r m' hg₁ hiL hU hr => ?_
  have hph : L.pl G₁ t = .holds := by show L.ph (G₁ t) = _; rw [hg₁, hg]
  obtain ⟨hst, hcu, hbf, hw, hrel⟩ := hiL.w.unfairRelease hc1 hph rfl hr
  exact ⟨hst.threads, h k hk G₁ m' hcu
    (hP.stepRel hg₁ hok hg rfl (by decide) hiL hU hst hbf hrel hw)⟩

/-! ### The OS futex (`Os.futexWait`, `Os.futexWake`; premises OSF-01, OSF-02)

The word at std's translated `Thread.Futex` (`ZigLean/Sep/Os/OsFutex.lean`). At the OS wait
the thread is at `spin` over the oracle's pick and the kernel's compare, and goes to `wait` only
when it sleeps, in the same turn: at the pick the protocol knows nothing about the futex queue (a
timed waiter is runnable while it is queued, so no global fact says that a resumed thread is not
queued), and `spin` is not a queue place (`LockWord.Queue`), so the scheduler's wait gets its
premise (`WInv.wait`, `WInv.spurious`) from the `wait` stop. The contended `xchg`/`cmpxchg`
rules above post `spin` or `wait`; a client of a futex wait (the OS wait here, or
`IoFutexImpl.waitLock_wp`) reaches it at `spin`. -/

/-- Thread `t` (`g`) at a place that does not hold the lock (not `holds`, not `holdsAway`) holds
nothing of the lock. -/
theorem Fits.held (hP : L.Fits K P U ok) {G : ThreadId → γ} {m : Mem} {t : ThreadId} {g : γ}
    (hg : (L.ph g).held = false) (hi : P.inv (upd G t g) m) : L.held g = rnil := by
  obtain ⟨rX, hiL, -⟩ := (hP.inv _ _).mp hi
  have := hiL.idle t (by rw [upd_self]; exact hg); rwa [upd_self] at this

/-- A change of the OS state that preserves the clock cursor (such as interrupt delivery)
by a thread in the lock's code keeps the protocol's invariant. -/
theorem Fits.osState (hP : L.Fits K P U ok) {G : ThreadId → γ} {m : Mem} {t : ThreadId}
    (hi : P.inv G m) (hok : ok (G t)) (hng : L.ph (G t) ≠ .gone) (hna : L.ph (G t) ≠ .away)
    (hz : L.ph (G t) ≠ .holdsAway) (hen : L.ph (G t) = .out → K.enter (K.pl.ph (G t)))
    (b : Bool) (o : OsState) (hclock : o.clockReads = m.os.clockReads) :
    P.inv G { m.leaveSc b with os := o } := by
  obtain ⟨rX, hiL, hU⟩ := (hP.inv _ _).mp hi
  have hst : L.Step t m { m.leaveSc b with os := o } :=
    Step.same rfl rfl rfl rfl rfl rfl rfl (hx := Mem.Aux.osState (m := m.leaveSc b) hclock)
  exact hP.stay hiL hU hok hng hna hz hen hst (hiL.lstay hst (hiL.w.osState b o))

/-- `takeInterrupt` keeps the protocol's invariant. -/
theorem Fits.takeInterrupt (hP : L.Fits K P U ok) {G : ThreadId → γ} {m m' : Mem} {t : ThreadId}
    {b : Bool} (hi : P.inv G m) (hok : ok (G t)) (hng : L.ph (G t) ≠ .gone)
    (hna : L.ph (G t) ≠ .away) (hz : L.ph (G t) ≠ .holdsAway)
    (hen : L.ph (G t) = .out → K.enter (K.pl.ph (G t)))
    (h : (Os.takeInterrupt.run m).run = some (.ok (b, m'))) : P.inv G m' := by
  obtain ⟨b, o, rfl, hclock⟩ := Os.takeInterrupt_os h
  exact hP.osState hi hok hng hna hz hen b o hclock

/-- **The untimed OS futex wait for `c` at the lock's word** (`Os.futexWait`, OSF-01), by thread
`t` at `spin` (`g`): it goes on at `spin` with a result other than `timedOut`. The thread stays at
`spin` over the oracle's pick and the kernel's compare (an atomic relaxed read: `WInv.load`); it
goes to `wait` only when it sleeps, in the same turn, and the sleep is the scheduler's wait
(`WInv.wait`, `WInv.spurious`). -/
theorem wp_osWait (hP : L.Fits K P U ok) (hc1 : L.c ≠ 1) {e : BitVec 32}
    (he : e = BitVec.ofNat 32 L.c)
    {t : ThreadId} {G : ThreadId → γ} {m : Mem} {n : Nat}
    {g : γ} (hg : L.ph g = .spin) (hok : ok g) (hi : P.inv (upd G t g) m)
    {Q : Os.WaitResult → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ d, d < n → ∀ r G₁ m', m'.current = t → r ≠ .timedOut → P.inv (upd G₁ t g) m' →
      Q r G₁ m' d)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t (Os.futexWait L.ptr e false false : ConcM Tgt Os.WaitResult) Q G m n := by
  have := hP.hasWord hi (by rw [hg]; rfl)
  subst he
  have hng : L.ph g ≠ .gone := by rw [hg]; decide
  have hna : L.ph g ≠ .away := by rw [hg]; decide
  have hz : L.ph g ≠ .holdsAway := by rw [hg]; decide
  have hen : ∀ {G₀ : ThreadId → γ}, L.ph (upd G₀ t g t) = .out → K.enter (K.pl.ph (upd G₀ t g t)) :=
    fun h => by rw [upd_self, hg] at h; cases h
  have hgw : L.ph (L.set g .wait rnil) = .wait := L.ph_set _ _ _
  have hokw : ok (L.set g .wait rnil) := (hP.ok_set _ _ _).mpr hok
  -- `t` holds nothing at `spin`, so `g` is `g` with the place `spin`
  have hgs : L.set (L.set g .wait rnil) .spin rnil = g := by
    rw [L.set_set, ← hg, ← hP.held (by rw [hg]; decide) hi, L.set_self]
  refine WP.osFutexWait fun b₀ m₀ h₀ k hk => ⟨g, ?_, fun G₁ m₁ hg₁ hi₁ ht => ?_⟩
  · exact hP.takeInterrupt hi (by rw [upd_self]; exact hok) (by rw [upd_self]; exact hng)
      (by rw [upd_self]; exact hna) (by rw [upd_self]; exact hz) hen h₀
  -- at the pick: `t` at `spin`
  have hng₁ : L.ph (G₁ t) ≠ .gone := by rw [hg₁]; exact hng
  have hok₁ : ok (G₁ t) := by rw [hg₁]; exact hok
  obtain ⟨rX, hiL, hU, -⟩ := hP.curT t hi₁ ht
  have hU' := hP.curU t hU ht
  have hpl : L.pl G₁ t ≠ .gone := hng₁
  refine ⟨fun er he => absurd he (Os.futexWord_noErr
      (hiL.w.load_noErr (c := 0) (ord := .relaxed) hc1 ht hpl
        ((Nat.eq_zero_or_pos _).symm.imp_right (⟨·, rfl⟩)))
      (fun v M hr => by
        obtain ⟨-, -, hl⟩ := hiL.w.load rfl ht rfl hr
        obtain ⟨blk, -, -, -, ha, -⟩ := hl.blk.access
        exact ⟨_, ha⟩) er),
    fun _ => .inr hcost, fun v m₂ hr => ?_⟩
  obtain ⟨M, b, blk, o, hld, -, hm₂⟩ := Os.futexWord_ok hr
  obtain ⟨hst, hcu, hl⟩ := hiL.w.load rfl ht rfl hld
  have hst := hst.trans
    (Step.same (m' := M.kernelCompare b o) rfl rfl rfl rfl rfl rfl rfl) (.inr rfl)
  have hl := hl.sc (M.scOffIf true) (M.compared.push (M.current, b, o))
  change (M.kernelCompare b o).current = t at hcu
  change L.WInv _ (M.kernelCompare b o) at hl
  rw [← hm₂] at hst hcu hl
  have hi₂ : P.inv (upd G₁ t g) m₂ := by
    rw [← hg₁, upd_same]
    exact hP.stay hiL hU' hok₁ hng₁ (by rw [hg₁]; exact hna) (by rw [hg₁]; exact hz)
      (by rw [hg₁, hg]; nofun) hst (hiL.lstay hst hl)
  refine ⟨by rw [hst.threads], fun _ => h k (by omega) _ G₁ m₂ hcu (by decide) hi₂,
    fun _ => ⟨h k (by omega) _ G₁ m₂ hcu (by decide) hi₂, fun k' hk' => ?_⟩⟩
  -- the sleep: `t` goes to `wait`, then the scheduler's wait
  refine ⟨L.set g .wait rnil, hP.toWait hok hg hi₂, fun G₂ m₃ hg₂ hi₃ ht₃ => ?_⟩
  obtain ⟨rY, hiL₃, hU₃⟩ := (hP.inv _ _).mp hi₃
  have hph : L.pl G₂ t = .wait := by show L.ph (G₂ t) = _; rw [hg₂, hgw]
  have hok₃ : ok (G₂ t) := by rw [hg₂]; exact hokw
  have hng₃ : L.ph (G₂ t) ≠ .gone := by rw [hg₂, hgw]; decide
  have hwo := hiL₃.w.wait_ok (e := BitVec.ofNat 32 L.c) (sh := false) hc1 ht₃ hng₃
  -- after the wait, at `spin`: the interrupt's delivery keeps the invariant
  have hend : ∀ m₄, m₄.current = t → P.inv (upd G₂ t g) m₄ →
      Q (if m₄.os.interrupts.contains m₄.current then .interrupted else .woken) G₂
        (if m₄.os.interrupts.contains m₄.current then
          { m₄.leaveSc true with os := { m₄.os with interrupts := m₄.os.interrupts.erase m₄.current } }
          else m₄) k' := fun m₄ hc₄ hi₄ => by
    have hok' : ok (upd G₂ t g t) := by rw [upd_self]; exact hok
    have hng' : L.ph (upd G₂ t g t) ≠ .gone := by rw [upd_self]; exact hng
    split
    · exact h k' (by omega) _ G₂ _ hc₄ (by decide)
        (hP.osState hi₄ hok' hng' (by rw [upd_self]; exact hna) (by rw [upd_self]; exact hz) hen _ _ rfl)
    · exact h k' (by omega) _ G₂ _ hc₄ (by decide) hi₄
  refine ⟨fun _ => hP.live hiL₃ hU₃ (by rw [hg₂]; exact hgw), fun hq => ⟨fun _ => hwo,
    fun _ he => Zig.Conc.Proto.noErr_of_ok hwo he, fun b m' hw => ?_⟩⟩
  obtain ⟨hst, hb⟩ := hiL₃.w.wait hc1 hph hq hw
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hb ⊢
    have := hP.stepAt hg₂ hokw (LPh.next_of_eq hgw rfl) (fun h => nomatch hgw.symm.trans h)
      (by rw [hgw]; decide) (by decide) hiL₃ hU₃ hst hb.2
    rw [hgs] at this
    exact hend m' hb.1 this
  · simp only [↓reduceIte] at hb ⊢
    obtain ⟨hst', hcu', hl'⟩ := hiL₃.w.spurious hph hq
    have := hP.stepAt hg₂ hokw (LPh.next_of_eq hgw rfl) (fun h => nomatch hgw.symm.trans h)
      (by rw [hgw]; decide) (by decide) hiL₃ hU₃ hst' hl'
    rw [hgs] at this
    exact ⟨hP.stay hiL₃ hU₃ hok₃ hng₃ (by rw [hg₂, hgw]; decide) (by rw [hg₂, hgw]; decide)
        (by rw [hg₂, hgw]; nofun) hst (hiL₃.lstay hst hb),
      hend _ hcu' this⟩

/-- **A macOS wait's return code** (`Darwin.ulockResult`, OSF-01) by thread `t` with the ghost
value `g`: it keeps `g` over the oracle's stop and goes on with one of the wait's return codes
(`Darwin.WaitCode`). -/
theorem wp_ulockResult (hP : L.Fits K P U ok) {r : Os.WaitResult} {t : ThreadId}
    {G : ThreadId → γ} {m : Mem} {n : Nat} {g : γ} (hc : m.current = t)
    (hi : P.inv (upd G t g) m) {Q : BitVec 32 → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ d, d ≤ n → ∀ s G₁ m', Os.Darwin.WaitCode r s → m'.current = t →
      P.inv (upd G₁ t g) m' → Q s G₁ m' d)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t (Os.Darwin.ulockResult r : ConcM Tgt (BitVec 32)) Q G m n :=
  WP.ulockResult_stay (fun _ _ hi₁ ht => let ⟨_, _, _, h'⟩ := hP.curT t hi₁ ht; h') hc hi h hcost

/-- **An oracle stop** (`Os.pick`; the `live` choice of a macOS wake's code before the wake,
`Os.Darwin.wakeCode`) by thread `t` with the ghost value `g`, at any place: it keeps `g` over the
stop and goes on with any choice. -/
theorem wp_pick (hP : L.Fits K P U ok) {c : Mem → Nat} {t : ThreadId} {G : ThreadId → γ}
    {m : Mem} {n : Nat} {g : γ} (hi : P.inv (upd G t g) m)
    {Q : Nat → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∀ a G₁ m', m'.current = t → P.inv (upd G₁ t g) m' → Q a G₁ m' k)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t (Os.pick c : ConcM Tgt Nat) Q G m n :=
  WP.pick_stay (fun _ _ hi₁ ht => let ⟨_, _, _, h'⟩ := hP.curT t hi₁ ht; h') hi h hcost

/-- **`unlock`'s OS futex wake** (`Os.futexWake`, OSF-02) of up to `w ≥ 1` waiters (or all) at the
lock's word, by thread `t` at `wake` (`g`): after a wake of `j` waiters, within the request
(`j ≤ c` for `w = some c`), it goes on at `out`; after a spurious `EINTR` (macOS; nobody woken) it
is still at `wake` (std wakes again). -/
theorem wp_osWake (hP : L.Fits K P U ok) {w : Option Nat} (hw : ∀ k, w = some k → 1 ≤ k)
    {spurious : Bool} {t : ThreadId} {G : ThreadId → γ} {m : Mem} {n : Nat} {g : γ}
    (hg : L.ph g = .wake) (hok : ok g) (hi : P.inv (upd G t g) m)
    {Q : Option Nat → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∀ r G₁ m', m'.current = t →
      ((∃ j, r = some j ∧ ∀ c, w = some c → j ≤ c) ∧
        P.inv (upd G₁ t (L.set g .out rnil)) m' ∨
       spurious = true ∧ r = none ∧ P.inv (upd G₁ t g) m') → Q r G₁ m' k)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t (Os.futexWake L.ptr false w spurious : ConcM Tgt (Option Nat)) Q G m n := by
  have := hP.hasWord hi (by rw [hg]; rfl)
  refine WP.osFutexWake fun k hk => ⟨g, hi, fun G₁ m₁ hg₁ hi₁ ht => ?_⟩
  obtain ⟨rX, hiL, hU⟩ := (hP.inv _ _).mp hi₁
  refine ⟨L.key m₁, hiL.w.blk.keyAt, fun cs m' hr => ?_, fun hs => ?_⟩
  · have hph : L.pl G₁ t = .wake := by show L.ph (G₁ t) = _; rw [hg₁, hg]
    obtain ⟨c, hc, hr'⟩ := Os.futexWake_pos (m := { m₁ with current := t }) hw hr
    obtain ⟨hst, hcu, hl⟩ := hiL.w.wake hph hc hr'
    exact h k hk _ G₁ m' hcu (.inl ⟨⟨_, rfl, fun _ hc => Os.wakeSize_le_some hc _⟩,
      hP.stepAt hg₁ hok (LPh.next_of_eq hg rfl)
      (fun h => nomatch hg.symm.trans h) (by rw [hg]; decide) (by decide) hiL hU hst hl⟩)
  · obtain ⟨-, -, -, hic⟩ := hP.curT t hi₁ ht
    exact h k hk none G₁ _ rfl (.inr ⟨hs, rfl, by rw [← hg₁, upd_same]; exact hic⟩)

end FLock

end Zig
