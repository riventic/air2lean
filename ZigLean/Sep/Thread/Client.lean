import ZigLean.Conc.Share
import ZigLean.Sep.Core.Const

/-!
# A program's own facts beside a primitive's protocol

A protocol's invariant is a primitive's (a lock's, a semaphore's, a reader/writer lock's) and the
program's own facts: which threads exist and where they are in the program, the bytes every
thread reads and no thread owns (the `io` prefix of a shared object), and what the program's
`const` globals say (the environment of its sync objects). The primitive's code changes
none of them, and each kind of its steps keeps them for one reason. This file states the program's
facts once (`FClient`, `FClient.Holds`) and proves them kept by each kind of step, so a
primitive's base carries them (`FRw.Base`'s `cl`) and a program proves no step lemma of its own.

- `FClient X`: the threads' fact `T` (the client parts against the thread table), the read-shared
  region `Rg` and its bytes `Io`, which the protocol's rest holds; a narrowed access of the region
  is in the region (`up`), and an access of the region touches one of its bytes (`touch`). `env`
  is the environment of the sync objects the program calls (`MutexImpl.env`, …; several: their
  `⋆`), which the rest's facts have, so the program's protocol gives it (`Proto.Gives`).
- `FClient.Holds`: the facts at ghost values' client parts `xs`, a rest `rX` and a memory `m`.
- `Holds.keep`: a step that keeps the thread table, makes no clock smaller, whose new accesses
  touch the rest only at the primitive's own bytes `Lk`, and whose new rest keeps every cell out
  of `Lk` and the rest's knowledge, keeps the facts, when the region's bytes are out of `Lk` (`hoff`).
- `Holds.fstep`, `Holds.lstep`: the two step relations of the logic, an `FStepIn` whose frame has
  the rest's bytes out of `Lk`, and a step of a lock's code at its word.
- `Holds.read`: the record of a read keeps the facts (`FLock.Fits.wp_readRest`'s `hrec`).
- `FClient.none`: no facts (`none_holds`, `none_io`). `FClient.pre`: the read-shared prefix of a
  shared object, the first `n` bytes of a block (`pre_covers`).
-/

namespace Zig

open Conc Proto

/-- **A program's facts beside a primitive's protocol** (module doc). -/
structure FClient (X : Type) where
  /-- The threads: the client parts against the thread table. -/
  T : (ThreadId → X) → Array ThreadRec → Prop
  /-- The accesses of the read-shared region. -/
  Rg : FootprintEntry → Prop
  /-- The region's bytes, which the protocol's rest holds. -/
  Io : Res → Prop
  /-- An access that a region's access narrows to is in the region. -/
  up : ∀ e e₀ : FootprintEntry, e.Narrows e₀ → Rg e → Rg e₀
  /-- An access of the region touches one of its bytes. -/
  touch : ∀ r e, Io r → Rg e →
    ∃ x, e.off ≤ x ∧ x < e.off + e.len ∧ r.heap (e.block, x) ≠ none
  /-- The environment of the program's sync objects. -/
  env : FAssn := FAssn.emp

namespace FClient

variable {X : Type} {E : FClient X} {xs : ThreadId → X} {rX rX' : Res} {m m' : Mem}
  {Lk : Zig.Loc → Prop}

/-- No facts: every thread table, an empty region with no byte. -/
def none (X : Type) : FClient X where
  T _ _ := True
  Rg _ := False
  Io r := ∀ l, r.heap l = Option.none
  up _ _ _ h := h
  touch _ _ _ h := h.elim

/-- **The read-shared prefix of a shared object**: the accesses that start in the first `n` bytes
of block `b` (a zero-length access touches none), whose bytes every resource with `Io` has
(`hio`), in a program whose sync objects have the environment `env`. -/
def pre (T : (ThreadId → X) → Array ThreadRec → Prop) (b : BlockId) (n : Nat) (Io : Res → Prop)
    (hio : ∀ r, Io r → ∀ x, x < n → r.heap (b, x) ≠ Option.none) (env : FAssn) : FClient X where
  T := T
  Rg e := e.block = b ∧ 0 < e.len ∧ e.off < n
  Io := Io
  up e e₀ hn h := by
    obtain ⟨-, hb, -, ho, hl, -⟩ := hn
    exact ⟨hb ▸ h.1, by have := h.2.1; omega, by have := h.2.2; omega⟩
  touch r e hr h := ⟨e.off, Nat.le_refl _, by have := h.2.1; omega, by
    rw [h.1]; exact hio r hr e.off h.2.2⟩
  env := env

/-- The prefix's accesses cover a read within it (`FLock.Fits.wp_readRest`'s `hcov`). -/
theorem pre_covers {T : (ThreadId → X) → Array ThreadRec → Prop} {b : BlockId} {n : Nat}
    {Io : Res → Prop} {hio : ∀ r, Io r → ∀ x, x < n → r.heap (b, x) ≠ Option.none} {env : FAssn}
    {o len : Nat} (h : o + len ≤ n) : Conc.Covers (pre T b n Io hio env).Rg b o len :=
  fun _ hb hl _ h2 => ⟨hb, hl, by omega⟩

/-- **The program's facts hold** (module doc): the threads, the region read-shared, and its bytes
and the environment in the rest. -/
structure Holds (E : FClient X) (xs : ThreadId → X) (rX : Res) (m : Mem) : Prop where
  thr : E.T xs m.threads
  sh : ReadShared E.Rg m
  kn : rX.know.Has E.env
  io : ∃ r, E.Io r ∧ ∀ l fc, r.heap l = some fc → rX.heap l = some fc

/-- No facts hold at every rest and memory. -/
theorem none_holds (xs : ThreadId → X) (rX : Res) (m : Mem) : (none X).Holds xs rX m :=
  ⟨trivial, fun _ _ h => h.elim, .emp, ⟨FHeap.empty, Know.none, Ghost.unit⟩, fun _ => rfl,
    fun _ _ h => nomatch h⟩

/-- The empty region has no byte (a primitive's `hIo`). -/
theorem none_io {r : Res} (h : (none X).Io r) (l : Zig.Loc) : r.heap l = Option.none := h l

namespace Holds

/-- **A step that leaves the program alone keeps its facts** (module doc). -/
theorem keep (h : E.Holds xs rX m) (hoff : ∀ r l, E.Io r → Lk l → r.heap l = Option.none)
    (hth : m'.threads = m.threads)
    (hcl : ∀ u : Nat, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true)
    (hfp : ∀ e ∈ m'.footprint, (∃ e₀ ∈ m.footprint, e.Narrows e₀) ∨
      ∀ x, e.off ≤ x → x < e.off + e.len → rX.heap (e.block, x) ≠ Option.none → Lk (e.block, x))
    (hrest : ∀ l fc, ¬ Lk l → rX.heap l = some fc → rX'.heap l = some fc)
    (hkn : Know.Sub rX.know rX'.know) : E.Holds xs rX' m' := by
  obtain ⟨r, hr, hsub⟩ := h.io
  have hnl : ∀ l fc, r.heap l = some fc → ¬ Lk l := fun l fc hl hk => by
    rw [hoff r l hr hk] at hl; cases hl
  refine ⟨hth ▸ h.thr, h.sh.keepNarrow hth hcl ?_, h.kn.mono hkn, r, hr,
    fun l fc hl => hrest l fc (hnl l fc hl) (hsub l fc hl)⟩
  intro e he hR
  rcases hfp e he with ⟨e₀, he₀, hn⟩ | hnew
  · exact ⟨e₀, he₀, hn, E.up e e₀ hn hR⟩
  · obtain ⟨x, h1, h2, h3⟩ := E.touch r e hr hR
    obtain ⟨fc, hfc⟩ := Option.ne_none_iff_exists'.mp h3
    exact absurd (hnew x h1 h2 (by rw [hsub _ _ hfc]; nofun)) (hnl _ _ hfc)

/-- **A framed step keeps the program's facts**: its frame `hF` has the rest's bytes out of `Lk`,
and it reads none of them as a share (`hR`). -/
theorem fstep {hF hR : Heap} (h : E.Holds xs rX m)
    (hoff : ∀ r l, E.Io r → Lk l → r.heap l = Option.none) (hs : FStepIn hF m m' hR)
    (hcov : ∀ l, rX.heap l ≠ Option.none → ¬ Lk l → hF l ≠ Option.none ∧ hR l = Option.none)
    (hrest : ∀ l fc, ¬ Lk l → rX.heap l = some fc → rX'.heap l = some fc)
    (hkn : Know.Sub rX.know rX'.know) : E.Holds xs rX' m' :=
  h.keep hoff hs.threads hs.clock (fun e he => (hs.fp e he).imp_right fun ⟨_, hrd, _⟩ x h1 h2 h3 =>
    Classical.byContradiction fun hk =>
      absurd (hcov _ h3 hk).2 (hrd x h1 h2 (hcov _ h3 hk).1).2) hrest hkn

/-- **A step of a lock's code keeps the program's facts**: the rest has no byte of the lock's
word. -/
theorem lstep {L : LockWord} {t : ThreadId} (h : E.Holds xs rX m) (hs : L.Step t m m')
    (hnot : ∀ l, rX.heap l ≠ Option.none → ¬ L.In l) : E.Holds xs rX m' :=
  h.keep (Lk := fun _ => False) (fun _ _ _ hk => hk.elim) hs.threads hs.clocks
    (fun e he => (Classical.em (e ∈ m.footprint)).imp (fun h' => ⟨e, h', .refl e⟩) fun hn x h1 h2 h3 =>
      let ⟨hb, ho, hl, _⟩ := (hs.fp e he).resolve_left hn
      hnot _ h3 ⟨hb, by omega, by omega, hs.hasWord he hn⟩) (fun _ _ _ hh => hh) fun _ hk => hk

/-- A step that keeps the thread table and the record of accesses and makes no clock smaller (a
stop, a tick). -/
theorem same (h : E.Holds xs rX m) (hth : m'.threads = m.threads)
    (hcl : ∀ u : Nat, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true)
    (hfp : m'.footprint = m.footprint) : E.Holds xs rX m' :=
  h.keep (Lk := fun _ => False) (fun _ _ _ hk => hk.elim) hth hcl
    (fun e he => .inl ⟨e, hfp ▸ he, .refl e⟩) (fun _ _ _ hh => hh) fun _ hk => hk

/-- **The record of a read keeps the program's facts** (`FLock.Fits.wp_readRest`'s `hrec`). -/
theorem read (h : E.Holds xs rX m) (ht : m.current < m.threads.size)
    (hcs : m.clocks.size = m.threads.size) (b o len : Nat) :
    E.Holds xs rX (m.recordAt b o len .read) :=
  ⟨h.thr, h.sh.read ht hcs b o len, h.kn, h.io⟩

/-- **A change of the client parts keeps the program's facts**, given the threads' fact at the
new parts: the read-shared region and its bytes stay. -/
theorem relabel {xs' : ThreadId → X} (h : E.Holds xs rX m) (hT : E.T xs' m.threads) :
    E.Holds xs' rX m :=
  ⟨hT, h.sh, h.kn, h.io⟩

/-- **A change of the thread table and the client parts keeps the program's facts**, given the
threads' fact after it: there are as many threads, no clock is smaller and the record of accesses
stays, so the region stays read-shared (`ReadShared.keep`); its bytes stay in the rest. -/
theorem threads {xs' : ThreadId → X} (h : E.Holds xs rX m) (hT : E.T xs' m'.threads)
    (hsz : m'.threads.size = m.threads.size)
    (hcl : ∀ u : Nat, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true)
    (hfp : m'.footprint = m.footprint) : E.Holds xs' rX m' :=
  ⟨hT, h.sh.keep hsz (fun u _ => hcl u) fun _ he _ => hfp ▸ he, h.kn, h.io⟩

/-- **A join keeps the program's facts**, given the threads' fact after it (`Holds.threads`). -/
theorem join {xs' : ThreadId → X} {t u : ThreadId} (h : E.Holds xs rX m)
    (hj : ((Thread.join u).run { m with current := t }).run = some (.ok ((), m')))
    (hT : E.T xs' m'.threads) : E.Holds xs' rX m' := by
  obtain ⟨cs, ts, so, rfl, hsz, hcl, -⟩ := join_mem hj
  exact h.threads hT hsz hcl rfl

/-- **A spawn keeps the program's facts**: the new thread holds a share of every read of the
region (`ReadShared.fork`: its clock is above its parent's), the rest keeps the region's bytes,
and the program gives its threads' fact at the new client parts and thread table (`hT`). -/
theorem fork {xs' : ThreadId → X} {t c : ThreadId} {gt : Bool} (h : E.Holds xs rX m)
    (ht : t < m.threads.size) (hcs : m.clocks.size = m.threads.size)
    (hf : ((Thread.forkWith gt).run { m with current := t }).run = some (.ok (c, m')))
    (hT : E.T xs' m'.threads) : E.Holds xs' rX m' := by
  obtain ⟨hclk, hnew⟩ := fork_mem_clocks ht hcs hf
  rw [Proto.forkWith_run] at hf
  simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hf
  obtain ⟨-, rfl⟩ := hf
  exact ⟨hT, h.sh.fork (t := t) ht (by simp) (fun u _ => hclk u) hnew fun _ he _ => he, h.kn,
    h.io⟩

end Holds

end FClient

end Zig
