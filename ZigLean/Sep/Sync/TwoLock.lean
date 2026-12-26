import ZigLean.Sep.Thread.Client
import ZigLean.Sep.Sync.LockProdEnds
import ZigLean.Sep.Sync.LockProdThreads
import ZigLean.Sep.Sync.LockRest
import ZigLean.Sep.Sync.LockSteps
import ZigLean.Sep.Sync.Mutex
import ZigLean.Sep.Sync.WordRules

/-!
# A program with two locks and a lock order

(ledger #two-lock-product.) The two-lock product (`ZigLean/Sep/Sync/LockProd.lean`) at the ghost
value every program can take (`FLG2 × X`, `FLock.prodA`/`prodB`), with the program's own facts in
its rest (`FClient`, `ZigLean/Sep/Thread/Client.lean`): what a program needs to nest two mutexes,
proved once for every program and every mutex implementation (`MutexImpl`: only the contract's
rules, never an implementation's code).

- `TwoLock X`: two apart lock words, the resource each lock protects (over the threads' client
  parts `X`), the program's facts `E` and the block whose extent the rest pins. `T.A` is the outer
  lock (its holder sleeps only at `T.B`'s word), `T.B` the inner one.
- `T.Base`: the product's own rest, the program's facts and the pin; every step of either lock's
  code, of a thread's own part and of a holder keeps it, so a program proves no step lemma.
  `T.Of P`: the protocol `P` has this invariant; `Of.fits` gives both locks' `Fits`.
- `gv a rA b rB rp x`: a thread's ghost value: its place and held resource at each lock, its part,
  its client part.
- **The lock order as rules.** `lockA_wp` takes the outer lock from out of both; `lockB_wp` the
  inner one from out of both or while the outer one is held awake; `unlockB_wp`, `unlockA_wp` go
  back. The relabels between the locks' codes (`goAway`, `unaway`, `nap`, `unnap`) are inside the
  rules. There is no rule that takes `A` while `B` is held: that order can deadlock.
- **Each resource under its own lock.** `holdA_wp` and `holdB_wp` are a holder's step on `T.RA`,
  `T.RB`: they need the place `holds` at that lock, and the program shows that the other lock's
  resource stays at the thread's new client part.
- `readIo_wp`: a read of the program's read-shared bytes. `Of.blk`, `Of.thr`, `Of.gives`: the
  pinned block, the threads' fact and the environment of the program's sync objects from the
  invariant.
-/

namespace Zig

open FAssn Conc Conc.Proto

/-- **A program's two locks** (module doc). -/
structure TwoLock (X : Type) where
  bA : Nat
  oA : Nat
  bB : Nat
  oB : Nat
  /-- The words are apart. -/
  apart : bA ≠ bB ∨ oA + 4 ≤ oB ∨ oB + 4 ≤ oA
  /-- What the outer lock protects; it holds no read share. -/
  RA : (ThreadId → X) → FAssn
  RA_share : ∀ xs r l, RA xs r → r.gh.share l = SCell.zero
  /-- What the inner lock protects; it holds no read share. -/
  RB : (ThreadId → X) → FAssn
  RB_share : ∀ xs r l, RB xs r → r.gh.share l = SCell.zero
  /-- The locks' contended value (`LockWord.c`). -/
  c : Nat
  c_ok : c = 1 ∨ c = 2 ∨ c = 3
  /-- The program's facts. -/
  E : FClient X
  /-- The block whose extent the rest pins. -/
  b : BlockId
  Sz : Nat
  K : BlockKind

namespace TwoLock

variable {X : Type} (T : TwoLock X)

/-- The inner lock: its holder sleeps at no other lock's word. -/
abbrev B : FLock (FLG2 × X) := FLock.prodB T.bB T.oB T.RB (fun _ => False) T.c T.c_ok

/-- The outer lock: its holder sleeps only at the inner lock's word. -/
abbrev A : FLock (FLG2 × X) := FLock.prodA T.bA T.oA T.RA (· = T.B.ptr) T.c T.c_ok

theorem pair : T.A.Pair T.B := FLock.prodPair T.apart

theorem RA_un (xs : ThreadId → X) : (T.RA xs).Unshared := fun r hr l =>
  Classical.byContradiction fun h => absurd (Res.shared_ne.mp h).2.2 (by
    rw [T.RA_share xs r l hr]; exact SCell.not_pos_iff.mpr SCell.empty_zero)

theorem RB_un (xs : ThreadId → X) : (T.RB xs).Unshared := fun r hr l =>
  Classical.byContradiction fun h => absurd (Res.shared_ne.mp h).2.2 (by
    rw [T.RB_share xs r l hr]; exact SCell.not_pos_iff.mpr SCell.empty_zero)

/-- A thread's ghost value: `a` with `rA` at the outer lock, `b` with `rB` at the inner one, its
part `rp` and its client part `x`. -/
abbrev gv (a : LPh) (rA : Res) (b : LPh) (rB rp : Res) (x : X) : FLG2 × X :=
  ({ phA := a, heldA := rA, phB := b, heldB := rB, part := rp }, x)

/-- **The product's own rest**: the program's facts, the pinned block, and that the rest's bytes
are live (module doc). -/
structure Base (G : ThreadId → FLG2 × X) (rX : Res) (m : Mem) : Prop where
  cl : T.E.Holds (fun u => (G u).2) rX m
  pin : rX.Pins T.b T.Sz T.K
  live : ∀ l, rX.heap l ≠ none → m.heap l ≠ none

/-- **The invariant** of a program with the two locks. -/
def Inv (G : ThreadId → FLG2 × X) (m : Mem) : Prop :=
  ∃ rX, T.A.Inv G rX m ∧ FLock.Pair.U T.B T.Base G rX m

/-- **The protocol `P` is the two locks'** (module doc). -/
structure Of {Tgt : Type} (P : Proto Tgt (FLG2 × X)) : Prop where
  inv : ∀ G m, P.inv G m ↔ T.Inv G m
  finA : ∀ g, P.fin g → g.1.phA = .gone
  finB : ∀ g, P.fin g → g.1.phB = .gone
  joinsA : ∀ g, P.joins g → g.1.phA = .out
  joinsB : ∀ g, P.joins g → g.1.phB = .out
  cost : P.cost = none

variable {T} {G G' : ThreadId → FLG2 × X} {rX : Res} {m m' : Mem}

namespace Base

/-- The base reads only the client parts of the ghost values. -/
theorem congr (h : T.Base G rX m) (hx : ∀ u, (G' u).2 = (G u).2) : T.Base G' rX m := by
  have e : (fun u => (G' u).2) = fun u => (G u).2 := funext hx
  exact ⟨by rw [e]; exact h.cl, h.pin, h.live⟩

/-- A relabel of one thread that keeps its client part keeps the base. -/
theorem relabel {t : ThreadId} {g g' : FLG2 × X} (h : T.Base (upd G t g) rX m)
    (hx : g'.2 = g.2) : T.Base (upd G t g') rX m :=
  h.congr fun u => by
    by_cases e : u = t
    · subst e; rw [upd_self, upd_self, hx]
    · rw [upd_ne _ _ e, upd_ne _ _ e]

theorem atStop (h : T.Base G rX m) (t : ThreadId) : T.Base G rX { m with current := t } :=
  ⟨h.cl.same rfl (fun _ => VClock.le_refl _) rfl, h.pin, h.live⟩

/-- **A framed step keeps the base**, at the program's fact for the new client parts: the frame has
the rest next to a lock's word and resource (`w`); a lock's invariant after the step (`hi'`) gives
that the rest's bytes are live. -/
theorem step {L : FLock (FLG2 × X)} {G₁ : ThreadId → FLG2 × X} {r w : Res} (h : T.Base G rX m)
    (hs : FStepIn (rsum w rX).heap.erase m m') (hi' : L.Inv G₁ (rsum r rX) m')
    (hT : T.E.T (fun u => (G' u).2) m.threads) : T.Base G' rX m' :=
  have hs' : FStepIn rX.heap.erase m m' := hs.weaken fun l hl => by
    simp only [FHeap.erase, ne_eq, Option.map_eq_none_iff] at hl ⊢
    exact fun e => hl (rsum_heap_none.mp e).2
  ⟨(h.cl.fstep (Lk := fun _ => False) (fun _ _ _ hk => hk.elim) hs'
      (fun l hl _ => ⟨by simpa [FHeap.erase] using hl, rfl⟩) (fun _ _ _ hl => hl)
      fun _ hk => hk).relabel
    (by rw [hs.threads]; exact hT), h.pin,
    fun _ hl => hi'.rest_live ((Res.owned_sep rfl rfl).mpr (.inr (Res.owned_of_heap hl)))⟩

/-- **A step of a lock's code keeps the base**: the rest holds no byte of the lock's word. -/
theorem lock {L : FLock (FLG2 × X)} {r : Res} {t : ThreadId} (h : T.Base G rX m)
    (hi : L.Inv G (rsum r rX) m) (hs : L.Step t m m') (hx : ∀ u, (G' u).2 = (G u).2) :
    T.Base G' rX m' :=
  Base.congr ⟨h.cl.lstep hs fun l hl => hi.notIn_side l (Res.owned_of_heap hl), h.pin,
    fun l hl => by
      rw [hs.heap (hi.notIn_side l (Res.owned_of_heap hl))]; exact h.live l hl⟩ hx

/-- **A step on a thread's part keeps the base** in either lock's view (`StepKeeps`). -/
theorem stepKeeps (T : TwoLock X) (L L' : FLock (FLG2 × X))
    (hx : ∀ g r, (L.setPart g r).2 = g.2) : FLock.Pair.StepKeeps L L' T.Base := by
  intro t G sB rL rH rX m m' r _ _ _ _ _ ⟨_, hfr, hfs⟩ hi' hu
  have hG : ∀ u, (upd G t (L.setPart (G t) r) u).2 = (G u).2 := fun u => by
    by_cases e : u = t
    · subst e; rw [upd_self, hx]
    · rw [upd_ne _ _ e]
  exact ⟨rX, .refl _, (hu.step (G' := G) (hfr.rest hfs).restX hi' hu.cl.thr).congr hG⟩

end Base

/-! ## Both locks' `Fits` -/

variable {Tgt : Type} {P : Proto Tgt (FLG2 × X)}

/-- A thread runs the outer lock's code `away` from the inner one. -/
abbrev okA (g : FLG2 × X) : Prop := g.1.phB = .away

/-- A thread runs the inner lock's code `away` from the outer one, or holding it asleep. -/
abbrev okB (g : FLG2 × X) : Prop := g.1.phA = .away ∨ g.1.phA = .holdsAway

/-- The client parts do not change when one thread's do not. -/
theorem snd_upd {t : ThreadId} {g : FLG2 × X} (h : g.2 = (G t).2) (u : ThreadId) :
    (upd G t g u).2 = (G u).2 := by
  by_cases e : u = t
  · subst e; rw [upd_self, h]
  · rw [upd_ne _ _ e]

/-- **Both locks' `Fits`** (`FLock.Pair.fitsOrder`), with every obligation from the base. -/
theorem Of.fits (hP : T.Of P) :
    T.A.Fits (FPrim.empty _) P (FLock.Pair.U T.B T.Base) okA ∧
      T.B.Fits (FPrim.empty _) P (FLock.Pair.U T.A T.Base) okB :=
  T.pair.fitsOrder (fun _ => Iff.rfl) (fun _ h => h)
    (fun _ _ _ hf => FLock.NoGatherHeld.of_R (fun _ => T.RA_un _) hf)
    (fun _ _ _ hf => FLock.NoGatherHeld.of_R (fun _ => T.RB_un _) hf)
    hP.inv hP.finA hP.finB hP.joinsA hP.joinsB
    (fun _ _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
    (fun _ h => h) (fun _ h => h)
    (fun _ _ _ _ _ _ _ _ _ _ _ hi _ hu hs _ _ => hu.lock hi hs (snd_upd rfl))
    (fun _ _ _ _ _ _ _ _ _ _ _ hi _ hu hs _ _ => hu.lock hi hs (snd_upd rfl))
    (fun _ _ _ t _ hu => hu.atStop t)
    (Base.stepKeeps T _ _ fun _ _ => rfl) (Base.stepKeeps T _ _ fun _ _ => rfl)
    (FLock.Gathers.of_R fun _ => T.RA_un _)
    (FLock.Gathers.of_R fun _ => T.RB_un _)

/-! ## The invariant's facts -/

/-- The program's threads' fact. -/
theorem Of.thr (hP : T.Of P) (hi : P.inv G m) : T.E.T (fun u => (G u).2) m.threads := by
  obtain ⟨_, -, _, _, _, _, -, -, -, hb⟩ := (hP.inv _ _).mp hi
  exact hb.cl.thr

/-- The pinned block is live, with its size and kind. -/
theorem Of.blk (hP : T.Of P) (hi : P.inv G m) :
    ∃ blk, m.blocks[T.b]? = some blk ∧ blk.live = true ∧ blk.bytes.size = T.Sz ∧
      blk.kind = T.K := by
  obtain ⟨_, hA, _, _, _, _, rfl, -, -, hb⟩ := (hP.inv _ _).mp hi
  obtain ⟨blk, h1, h2, h3, h4, -⟩ := hA.pinned (Res.Pins.right hb.pin)
  exact ⟨blk, h1, h2, h3, h4⟩

/-- **The protocol gives the environment of the program's sync objects.** -/
theorem Of.gives (hP : T.Of P) : P.Gives T.E.env := fun _ _ hi => by
  obtain ⟨_, hA, _, _, _, _, rfl, -, -, hb⟩ := (hP.inv _ _).mp hi
  exact hb.cl.kn.mono hA.rest_know.right

/-- There is one clock per thread. -/
theorem Of.csize (hP : T.Of P) (hi : P.inv G m) : m.clocks.size = m.threads.size := by
  obtain ⟨_, hA, -⟩ := (hP.inv _ _).mp hi
  exact hA.w.csize

/-! ## The relabels between the locks' codes -/

section

variable {t : ThreadId} {rA rB rp : Res} {x : X}

/-- Holding or out of the outer lock, `t` is in no futex queue. -/
theorem Of.notQ_A (hP : T.Of P) {g : FLG2 × X} (hg : g.1.phA = .out ∨ g.1.phA = .holds)
    (hi : P.inv (upd G t g) m) : m.waiters.any (·.1 == t) = false := by
  obtain ⟨_, hA, -⟩ := (hP.fits.1.inv _ _).mp hi
  have h : T.A.pl (upd G t g) t = g.1.phA := by show T.A.ph _ = _; rw [upd_self]; rfl
  rcases hg with e | e <;>
    exact hA.w.notQ (by rw [h, e]; decide) (by rw [h, e]; decide) (by rw [h, e]; decide)

/-- Holding or out of the inner lock, `t` is in no futex queue. -/
theorem Of.notQ_B (hP : T.Of P) {g : FLG2 × X} (hg : g.1.phB = .out ∨ g.1.phB = .holds)
    (hi : P.inv (upd G t g) m) : m.waiters.any (·.1 == t) = false := by
  obtain ⟨_, hB, -⟩ := (hP.fits.2.inv _ _).mp hi
  have h : T.B.pl (upd G t g) t = g.1.phB := by show T.B.ph _ = _; rw [upd_self]; rfl
  rcases hg with e | e <;>
    exact hB.w.notQ (by rw [h, e]; decide) (by rw [h, e]; decide) (by rw [h, e]; decide)

/-- `t`, out of the inner lock, goes `away` from it. -/
theorem Of.awayB (hP : T.Of P) {a : LPh}
    (hi : P.inv (upd G t (gv a rA .out rnil rp x)) m) :
    P.inv (upd G t (gv a rA .away rnil rp x)) m :=
  hP.fits.2.goAway (g := gv a rA .out rnil rp x) rfl hi fun _ hU _ =>
    T.pair.symm.U_setA hU fun _ h => h.relabel rfl

/-- `t` is back out of the inner lock. -/
theorem Of.unawayB (hP : T.Of P) {a : LPh} (ha : a = .out ∨ a = .holds)
    (hi : P.inv (upd G t (gv a rA .away rnil rp x)) m) :
    P.inv (upd G t (gv a rA .out rnil rp x)) m :=
  hP.fits.2.unaway (g := gv a rA .away rnil rp x) rfl hi (hP.notQ_A ha hi) fun _ hU _ =>
    T.pair.symm.U_setA hU fun _ h => h.relabel rfl

/-- **Where the outer lock's holder, or a thread out of it, runs the inner lock's code**: `away`
from it when it is out (`rA = rnil`), asleep (`holdsAway`) when it holds it. -/
abbrev napOf (a : LPh) : LPh := if a = .holds then .holdsAway else .away

/-- `t`, out of the outer lock or holding it, leaves it for the inner lock's code. -/
theorem Of.napA (hP : T.Of P) {a b : LPh} (ha : a = .holds ∨ (a = .out ∧ rA = rnil))
    (hi : P.inv (upd G t (gv a rA b rB rp x)) m) :
    P.inv (upd G t (gv (napOf a) rA b rB rp x)) m := by
  rcases ha with rfl | ⟨rfl, rfl⟩
  · exact hP.fits.1.nap (g := gv .holds rA b rB rp x) rfl hi fun _ hU _ =>
      T.pair.U_setA hU fun _ h => h.relabel rfl
  · exact hP.fits.1.goAway (g := gv .out rnil b rB rp x) rfl hi fun _ hU _ =>
      T.pair.U_setA hU fun _ h => h.relabel rfl

/-- `t`, back from the inner lock's code, returns to its place at the outer one. -/
theorem Of.unnapA (hP : T.Of P) {a b : LPh} (ha : a = .holds ∨ (a = .out ∧ rA = rnil))
    (hb : b = .out ∨ b = .holds) (hi : P.inv (upd G t (gv (napOf a) rA b rB rp x)) m) :
    P.inv (upd G t (gv a rA b rB rp x)) m := by
  have hq := hP.notQ_B hb hi
  rcases ha with rfl | ⟨rfl, rfl⟩
  · exact hP.fits.1.unnap (g := gv .holdsAway rA b rB rp x) rfl hi hq fun _ hU _ =>
      T.pair.U_setA hU fun _ h => h.relabel rfl
  · exact hP.fits.1.unaway (g := gv .away rnil b rB rp x) rfl hi hq fun _ hU _ =>
      T.pair.U_setA hU fun _ h => h.relabel rfl

theorem okB_napOf {a : LPh} {b : LPh} (ha : a = .holds ∨ (a = .out ∧ rA = rnil)) :
    okB (gv (napOf a) rA b rB rp x) := by
  rcases ha with rfl | ⟨rfl, -⟩
  · exact .inr rfl
  · exact .inl rfl

/-! ## The lock order as rules (module doc) -/

variable {p : Ptr} {d : Nat}

/-- **The outer lock**, from out of both locks. -/
theorem Of.lockA_wp (hP : T.Of P) (mi : MutexImpl Tgt ι) (hc : T.c = mi.c) (hp : p = T.A.ptr)
    (hpl : rp.Plain) (io : ι) (hgv : P.Gives (mi.env io))
    (hi : P.inv (upd G t (gv .out rnil .out rnil rp x)) m) :
    P.WP t (mi.lock p io) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
      ∃ rA, P.inv (upd G' t (gv .holds rA .out rnil rp x)) m') G m d :=
  WP.mono (fun _ _ _ _ ⟨hd, hc', rA, h⟩ => ⟨hd, hc', rA, hP.unawayB (.inr rfl) h⟩)
    (mi.lock_wp hP.fits.1 hP.cost hp hc t (gv .out rnil .away rnil rp x) rfl rfl trivial hpl io
      hgv G m d (hP.awayB hi))

/-- **The inner lock**, from out of both locks or while the outer one is held. -/
theorem Of.lockB_wp (hP : T.Of P) (mi : MutexImpl Tgt ι) (hc : T.c = mi.c) (hp : p = T.B.ptr)
    (hpl : rp.Plain) (io : ι) (hgv : P.Gives (mi.env io)) {a : LPh}
    (ha : a = .holds ∨ (a = .out ∧ rA = rnil))
    (hi : P.inv (upd G t (gv a rA .out rnil rp x)) m) :
    P.WP t (mi.lock p io) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
      ∃ rB, P.inv (upd G' t (gv a rA .holds rB rp x)) m') G m d :=
  WP.mono (fun _ _ _ _ ⟨hd, hc', rB, h⟩ => ⟨hd, hc', rB, hP.unnapA ha (.inr rfl) h⟩)
    (mi.lock_wp hP.fits.2 hP.cost hp hc t (gv (napOf a) rA .out rnil rp x) rfl (okB_napOf ha)
      trivial hpl io hgv G m d (hP.napA ha hi))

/-- **The inner lock's release** by its holder. -/
theorem Of.unlockB_wp (hP : T.Of P) (mi : MutexImpl Tgt ι) (hc : T.c = mi.c) (hp : p = T.B.ptr)
    (hpl : rp.Plain) (io : ι) (hgv : P.Gives (mi.env io)) {a : LPh}
    (ha : a = .holds ∨ (a = .out ∧ rA = rnil)) (hi : P.inv (upd G t (gv a rA .holds rB rp x)) m)
    (hcur : m.current = t) :
    P.WP t (mi.unlock p io) (fun _ G' m' d' => d' ≤ d ∧ m'.current = t ∧
      P.inv (upd G' t (gv a rA .out rnil rp x)) m') G m d :=
  WP.mono (fun _ _ _ _ ⟨hd, hc', h⟩ => ⟨hd, hc', hP.unnapA ha (.inl rfl) h⟩)
    (mi.unlock_wp hP.fits.2 hP.cost hp hc t (gv (napOf a) rA .holds rB rp x) rfl (okB_napOf ha)
      (mi.unlock_unmetered_pre _ _ hpl.unmetered) io hgv G m d (hP.napA ha hi) hcur)

/-- **The outer lock's release** by its holder, which released the inner one. -/
theorem Of.unlockA_wp (hP : T.Of P) (mi : MutexImpl Tgt ι) (hc : T.c = mi.c) (hp : p = T.A.ptr)
    (hpl : rp.Plain) (io : ι) (hgv : P.Gives (mi.env io))
    (hi : P.inv (upd G t (gv .holds rA .out rnil rp x)) m) (hcur : m.current = t) :
    P.WP t (mi.unlock p io) (fun _ G' m' d' => d' ≤ d ∧ m'.current = t ∧
      P.inv (upd G' t (gv .out rnil .out rnil rp x)) m') G m d :=
  WP.mono (fun _ _ _ _ ⟨hd, hc', h⟩ => ⟨hd, hc', hP.unawayB (.inl rfl) h⟩)
    (mi.unlock_wp hP.fits.1 hP.cost hp hc t (gv .holds rA .away rnil rp x) rfl rfl
      (mi.unlock_unmetered_pre _ _ hpl.unmetered) io hgv G m d (hP.awayB hi) hcur)

/-! ## A holder's step on its lock's resource -/

variable {α : Type} {e : MemM α} {Pa : FAssn} {Qa : α → FAssn} {x' : X}
  {Q : α → (ThreadId → FLG2 × X) → Mem → Nat → Prop}

/-- **A step of the outer lock's holder on its resource** (module doc): the thread goes to the
client part `x'`, at which the resource holds again (`hR`), the inner lock's stays (`hRB`) and the
program's threads' fact holds (`hT`). -/
theorem Of.holdA_wp (hP : T.Of P) {b : LPh} (x' : X)
    (hi : P.inv (upd G t (gv .holds rA b rB rp x)) m) (hcur : m.current = t)
    (htt : FTTriple Pa e Qa) (hpa : ∀ r, T.RA (upd (fun u => (G u).2) t x) r → Pa r)
    (hR : ∀ v r, Qa v r → T.RA (upd (fun u => (G u).2) t x') r)
    (hRB : ∀ r, T.RB (upd (fun u => (G u).2) t x) r → T.RB (upd (fun u => (G u).2) t x') r)
    (hT : T.E.T (upd (fun u => (G u).2) t x) m.threads →
      T.E.T (upd (fun u => (G u).2) t x') m.threads)
    (h : ∀ v m' r, m'.current = t → m'.threads = m.threads → Qa v r →
      P.inv (upd G t (gv .holds r b rB rp x')) m' → Q v G m' d) :
    P.WP t (ConcM.liftMem e : ConcM Tgt α) Q G m d := by
  have ex : ∀ g : FLG2 × X, (fun u => (upd G t g u).2) = upd (fun u => (G u).2) t g.2 :=
    fun g => upd_snd _ _ _
  refine hP.fits.1.wp_hold (g' := fun r => gv .holds r b rB rp x') hi hcur
    (by rw [upd_self]; rfl) htt (fun r hr => hpa r (by have h : T.RA _ r := hr; rwa [ex] at h))
    (fun v r hq => by
      show T.RA (fun u => (upd (upd G t _) t _ u).2) r
      rw [upd_upd, ex]; exact hR v r hq)
    (fun r => by rw [upd_self]; exact ⟨rfl, rfl, rfl⟩) (fun rX m' r _ hU _ hs hth hi' => ?_)
    (fun v m' r hc' hth hq hi' => h v m' r hc' hth hq (by rwa [upd_upd] at hi'))
    (.inl (.inr hP.cost))
  refine T.pair.U_partStep hU hs hi' (by rw [upd_self]; rfl) (by rw [upd_self]; rfl)
    (fun r' hr => ?_) fun sB rL rH rY he _ _ hu => ?_
  · have h : T.RB (fun u => (upd G t (gv .holds rA b rB rp x) u).2) r' := hr
    show T.RB (fun u => (upd (upd G t _) t _ u).2) r'
    rw [ex] at h; rw [upd_upd, ex]; exact hRB r' h
  · subst he
    refine hu.step hs.restX hi' ?_
    have h := hu.cl.thr
    rw [ex] at h; rw [upd_upd, ex]; exact hT h

/-- **A step of the inner lock's holder on its resource** (`holdA_wp`, in the inner lock's
view). -/
theorem Of.holdB_wp (hP : T.Of P) {a : LPh} (x' : X)
    (hi : P.inv (upd G t (gv a rA .holds rB rp x)) m) (hcur : m.current = t)
    (htt : FTTriple Pa e Qa) (hpa : ∀ r, T.RB (upd (fun u => (G u).2) t x) r → Pa r)
    (hR : ∀ v r, Qa v r → T.RB (upd (fun u => (G u).2) t x') r)
    (hRA : ∀ r, T.RA (upd (fun u => (G u).2) t x) r → T.RA (upd (fun u => (G u).2) t x') r)
    (hT : T.E.T (upd (fun u => (G u).2) t x) m.threads →
      T.E.T (upd (fun u => (G u).2) t x') m.threads)
    (h : ∀ v m' r, m'.current = t → m'.threads = m.threads → Qa v r →
      P.inv (upd G t (gv a rA .holds r rp x')) m' → Q v G m' d) :
    P.WP t (ConcM.liftMem e : ConcM Tgt α) Q G m d := by
  have ex : ∀ g : FLG2 × X, (fun u => (upd G t g u).2) = upd (fun u => (G u).2) t g.2 :=
    fun g => upd_snd _ _ _
  refine hP.fits.2.wp_hold (g' := fun r => gv a rA .holds r rp x') hi hcur
    (by rw [upd_self]; rfl) htt (fun r hr => hpa r (by have h : T.RB _ r := hr; rwa [ex] at h))
    (fun v r hq => by
      show T.RB (fun u => (upd (upd G t _) t _ u).2) r
      rw [upd_upd, ex]; exact hR v r hq)
    (fun r => by rw [upd_self]; exact ⟨rfl, rfl, rfl⟩) (fun rX m' r _ hU _ hs hth hi' => ?_)
    (fun v m' r hc' hth hq hi' => h v m' r hc' hth hq (by rwa [upd_upd] at hi'))
    (.inl (.inr hP.cost))
  refine T.pair.symm.U_partStep hU hs hi' (by rw [upd_self]; rfl) (by rw [upd_self]; rfl)
    (fun r' hr => ?_) fun sB rL rH rY he _ _ hu => ?_
  · have h : T.RA (fun u => (upd G t (gv a rA .holds rB rp x) u).2) r' := hr
    show T.RA (fun u => (upd (upd G t _) t _ u).2) r'
    rw [ex] at h; rw [upd_upd, ex]; exact hRA r' h
  · subst he
    refine hu.step hs.restX hi' ?_
    have h := hu.cl.thr
    rw [ex] at h; rw [upd_upd, ex]; exact hT h

end

/-! ## The program's read-shared bytes -/

/-- **A read of the program's read-shared bytes** by a thread that has not ended (module doc;
`FLock.Fits.wp_readRest`): the loaded value `v` is what the region's bytes at `p` decode to
(`hbytes`), and the region covers the read (`hcov`). -/
theorem Of.readIo_wp (hP : T.Of P) {V : Type} [Enc V] {p : Ptr} {b : BlockId} {a : Nat} {v : V}
    (hpb : p.block = some b) (hn : 0 < Enc.size V)
    (hbytes : ∀ r₀, T.E.Io r₀ → ∃ r A S K' bs, up (bytesAt p A S K' bs) r ∧
      (∀ l fc, r.heap l = some fc → r₀.heap l = some fc) ∧ bs.size = Enc.size V ∧
      Enc.decode bs = pure v ∧ (A + p.off.toNat) % a = 0 ∧ K' ≠ .constGlobal)
    (hcov : Conc.Covers T.E.Rg b p.off.toNat (Enc.size V)) {t : ThreadId} {g : FLG2 × X} {d : Nat}
    {Q : V → (ThreadId → FLG2 × X) → Mem → Nat → Prop}
    (hi : P.inv (upd G t g) m) (hc : m.current = t) (hg : g.1.phA ≠ .gone)
    (h : ∀ m', m'.current = t → m'.threads = m.threads → P.inv (upd G t g) m' → Q v G m' d) :
    P.WP t (ConcM.liftMem (load V a p) : ConcM Tgt V) Q G m d := by
  refine hP.fits.1.wp_readRest hpb hn (fun G rXA m hU => ?_) (fun G rXA m hU => ?_) hcov
    (fun G rXA m hU ht hj hcs => ?_) hi hc (by rw [upd_self]; exact hg) h
  · obtain ⟨sB, rL, rH, rX, rfl, hsB, hk, hu⟩ := hU
    obtain ⟨r₀, hr₀, hsub₀⟩ := hu.cl.io
    obtain ⟨r, A, S, K', bs, hr, hsub, h3, h4, h5, h6⟩ := hbytes r₀ hr₀
    refine ⟨r, A, S, K', bs, hr, fun l fc hl => ?_, h3, h4, h5, h6⟩
    have hx := hsub₀ l fc (hsub l fc hl)
    show (sB.heap l).or (rX.heap l) = some fc
    rw [(hsB.disj hk.side_disj l).resolve_right (by rw [hx]; nofun), hx]; rfl
  · obtain ⟨_, _, _, _, _, _, _, hu⟩ := hU
    exact hu.cl.sh
  · obtain ⟨sB, rL, rH, rX, rfl, hsB, hk, hu⟩ := hU
    obtain ⟨r, hr, hsub⟩ := hu.cl.io
    have hin : ∀ x, p.off.toNat ≤ x → x < p.off.toNat + Enc.size V → rX.heap (b, x) ≠ none :=
      fun x h1 h2 => by
        obtain ⟨r', A, S, K', bs, hr', hsub', hbs, -⟩ := hbytes r hr
        obtain ⟨fc, hfc⟩ := Option.ne_none_iff_exists'.mp
          ((up_bytesAt_some hr' hpb (b, x)).mpr ⟨rfl, h1, by rw [hbs]; exact h2⟩)
        rw [hsub _ _ (hsub' _ _ hfc)]; nofun
    have hblk : b < m.blocks.size := Classical.byContradiction fun hge =>
      hu.live (b, p.off.toNat) (hin _ (Nat.le_refl _) (by omega)) (by
        simp [Mem.heap, Array.getElem?_eq_none (Nat.le_of_not_lt hge)])
    have hside : ∀ x, p.off.toNat ≤ x → x < p.off.toNat + Enc.size V →
        (FLock.side T.B m rL rH).owned (b, x) = none := fun x h1 h2 => by
      have h0 := (hk.side_disj (b, x)).resolve_right (hin x h1 h2)
      show (((FLock.side T.B m rL rH).heap (b, x)).map (·.cell)).or
        (((FLock.side T.B m rL rH).gh.share (b, x)).cell.map (·.cell)) = none
      rw [h0, hk.side_share fun _ _ hr => T.RB_share _ _ _ hr, SCell.cell_zero]; rfl
    obtain ⟨-, hk'⟩ := FLock.Pair.Keeps.stepIn hk (G' := G) (rX' := rX)
      (FStepIn.recordAt_of (kind := .read) (hcs ▸ ht) hside hblk (fun h => nomatch h))
      (fun _ h => h) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => ⟨rfl, rfl⟩) (fun _ h => h)
      hk.facts.pdisj hk.xdisj hk.xoff
    exact ⟨sB, rL, rH, rX, rfl, hsB, hk', hu.cl.read ht hcs _ _ _, hu.pin, hu.live⟩

end TwoLock
end Zig
