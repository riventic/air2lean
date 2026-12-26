import ZigLean.Sep.Sync.Word
import ZigLean.Sep.Thread.ThreadCall
import ZigLean.Sep.Thread.ThreadFacts
import ZigLean.Conc.Share

/-!
# A thread's plain steps in a protocol with a lock

Plain steps that every protocol with a lock (`FLock.Fits`, `ZigLean/Sep/Sync/Lock.lean`) has, stated
once for every protocol, lock and primitive; a protocol discharges only its own obligations.

- **A read of read-shared bytes of the protocol's rest** (`Fits.wp_readRest`: the `io` prefix of a
  program's shared object, which every thread reads and no thread owns): the bytes are in the
  rest (`hrest`), the region is read-shared (`hsh`, `hcov`: no race, `ReadShared.noRace_read`),
  and the protocol's `U` is kept by the read's record (`hrec`). The lock's invariant is kept by
  `Inv.recordX`.
- **A read by the only thread that has not left the lock** (`Fits.wp_loadWith` with
  `Inv.loadMem`, over `Inv.loadAll`: a whole struct with the lock's word and the counter it
  protects, read after every other thread finished with the lock): the bytes may lie in the
  protocol's rest, the word's cells and the free lock's resource, and the read returns the
  memory's own value. The lock's invariant is kept by `Inv.recordAll`.
- **A step that redistributes the holder's resource** (`Fits.wp_holdParts`): a thread triple on
  the caller's part together with the protected resource. Its separating post gives a new caller
  part and protected resource, whose complete sum is the triple's post-resource, including
  knowledge and ghost state. The protocol supplies its new ghost value and pure invariant facts;
  its rest's move (`hU`) gets the post's facts on the new split (a resource that moved into the
  caller's part, a value read).
- **A step of the lock's holder on the lock's resource** (`Fits.wp_hold`: a load or a store of the
  counter that the lock protects), a thread triple on the held resource: the holder's part is
  framed, its new ghost value `g'` (the rule's ghost argument: the transition of its place, ledger
  #52) keeps the lock's resource (`hR`) and the protocol's `U` (`hU`). The lock's invariant is
  kept by `Inv.wp_liftMem`.
- **A call of a concurrent function on the caller's own part** (`Fits.wp_callPart`): a contract
  (`CTriple`) on the part, at any place of the lock, e.g. a clock that a condition's waiter reads.

`fsym`'s `WP` backend applies them as caller rules: a read with the protocol's obligations as
arguments (`fsym [hF.wp_readRest …]`, as the lock's contract rules `MutexImpl.lock_wp`), the
holder's step with the holder's next place (`fsym [hF.wp_hold (g' := gH x'), …]`, one term per
place a walk reaches): the walk takes the segment's precondition from `hpa`, infers its post,
proves `hR` from the post and `hU` by the protocol's lemmas given as terms
(`docs/proof-automation.md` §WP).
-/

namespace Zig
namespace FLock

open FAssn Conc Proto

variable {γ : Type} {L : FLock γ} {K : FPrim γ} {Tgt : Type} {P : Proto Tgt γ}
  {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}

/-- **The protocol after a step of `t` on its own part** (`PartStep`, `Fits.pstep`): the lock's
invariant after the step at the same rest, and `U` at a rest alike to it (`Res.Sim`,
`Inv.congrX`). -/
theorem Fits.inv_partStep (hF : L.Fits K P U ok) {G : ThreadId → γ} {g : γ} {r : Res}
    {rX : Res} {t : ThreadId} {m m' : Mem} (hc : m.current = t)
    (hg : L.ph g ≠ .gone ∨ (t < m.threads.size ∧ joinedB m t = false))
    (hL : L.Inv (upd G t g) rX m) (hU : U (upd G t g) rX m)
    (hs : ∃ hF, L.StepFrame (upd G t g) rX m t hF ∧
      FStepIn hF.owned m m' (hF.shared.inter (rsum (L.part g) (L.held g)).shared))
    (hL' : L.Inv (upd G t (L.setPart g r)) rX m') :
    P.inv (upd G t (L.setPart g r)) m' := by
  have hG : upd G t (L.setPart g r) = upd (upd G t g) t (L.setPart (upd G t g t) r) := by
    rw [upd_self, upd_upd]
  obtain ⟨hF', hf, hs⟩ := hs
  obtain ⟨rX', hsim, hU'⟩ := hF.pstep t (upd G t g) rX m _ m'
    ⟨hc, by rw [upd_self]; exact hg, hL, r, hF', hf, by rw [upd_self]; exact hs, hG, hG ▸ hL'⟩ hU
  exact (hF.inv _ _).mpr ⟨rX', hL'.congrSim hsim, hG ▸ hU'⟩

/-- **A step of a thread that exists and was not joined on its own part keeps the protocol**
(`PartStep`, maintainer decision 2026-12-21, audit S6 finding 4, step D3), at every lock place:
also at `gone`, where a thread that left the lock still owns its part and runs other sync code.
The step's whole frame is kept (`FLock.StepFrame`: the other threads' parts, the lock's word and
resource, the protocol's rest; `Inv.wp_liftPartUnjoined`); the
caller part becomes the thread triple's actual post, and the protocol's `U` is kept by its
`Fits.pstep`. No `ok` is needed: an internal busy phase of another object's code steps on its part
too. A stack block of a sync object's code (`allocStack`, its stores and loads, `free`) and the
ticks (`Fits.wp_tick_exactUnjoined`) are instances; `Fits.wp_liftPartLive` is the instance at a
place that is not `gone`. -/
theorem Fits.wp_liftPartUnjoined (hF : L.Fits K P U ok) {α : Type} {x : MemM α} {Pa : FAssn}
    {Qa : α → FAssn} {Q : α → (ThreadId → γ) → Mem → Nat → Prop} {G G₀ : ThreadId → γ} {g : γ}
    {t : ThreadId} {m : Mem} {d : Nat}
    (hi : P.inv (upd G t g) m) (hc : m.current = t) (ht : t < m.threads.size)
    (hj : joinedB m t = false) (htt : FTTriple Pa x Qa) (hp : Pa (L.part g))
    (h : ∀ a m' r', (x.run m).run = some (.ok (a, m')) → Qa a r' → m'.current = t →
      P.inv (upd G t (L.setPart g r')) m' → Q a G₀ m' d)
    (hret : P.Partial ∨ FTTReturns Pa x := by
      first
        | exact .inl (.inl rfl)
        | exact .inl (.inr rfl)
        | assumption
        | exact .inl (by assumption)
        | exact .inl (.inr (by assumption))
        | exact .inl (.inl (by assumption))) :
    P.WP t (ConcM.liftMem x : ConcM Tgt α) Q G₀ m d := by
  obtain ⟨rX, hL, hU⟩ := (hF.inv _ _).mp hi
  exact hL.wp_liftPartUnjoined hc ht hj htt hp (fun a m' r' hr hq hs hc' hL' =>
    h a m' r' hr hq hc' (hF.inv_partStep hc (.inr ⟨ht, hj⟩) hL hU hs hL')) hret

/-- **A spawn in a protocol with a lock may change the spawner's `errno`**: the change is a step on a
thread's own part that keeps the part (`FTTotalTriple.changeErrnoOf`). The step is taken as thread
0's, which exists and is never joined, so nothing is asked of the spawner's place. -/
theorem Fits.errnoStable (hF : L.Fits K P U ok) : P.ErrnoStable where
  keeps t G m ht hi := by
    have h0 : 0 < m.threads.size := Nat.lt_of_le_of_lt (Nat.zero_le t) ht
    obtain ⟨-, -, -, hi₀⟩ := hF.curT 0 hi h0
    have hw := hF.wp_liftPartUnjoined (m := { m with current := 0 }) (t := 0) (G := G) (G₀ := G)
      (g := G 0) (d := 0) (Q := fun _ _ m' _ => P.inv G m') (by rw [upd_same]; exact hi₀) rfl h0
      (by simp [joinedB])
      (FTTotalTriple.changeErrnoOf (P := fun r => r = L.part (G 0)) t).1 rfl
      (fun _ m' r' _ hq _ hi' => by subst hq; rwa [L.setPart_self, upd_same] at hi')
      (.inr (FTTotalTriple.changeErrnoOf t).2)
    obtain ⟨hs, hi₁⟩ := WP.liftMem_ok hw rfl
    obtain ⟨-, -, -, hi₂⟩ := hF.curT t hi₁ (by rw [hs]; exact ht)
    rw [← Mem.changeErrnoOf_self]
    exact hi₂

/-- **A step of a live thread on its own part keeps the protocol** (`Fits.wp_liftPartUnjoined`
at a place that is not `gone`; the thread facts from the lock's invariant, `Inv.ht`). -/
theorem Fits.wp_liftPartLive (hF : L.Fits K P U ok) {α : Type} {x : MemM α} {Pa : FAssn}
    {Qa : α → FAssn} {Q : α → (ThreadId → γ) → Mem → Nat → Prop} {G G₀ : ThreadId → γ} {g : γ}
    {t : ThreadId} {m : Mem} {d : Nat}
    (hi : P.inv (upd G t g) m) (hc : m.current = t) (hg : L.ph g ≠ .gone)
    (htt : FTTriple Pa x Qa) (hp : Pa (L.part g))
    (h : ∀ a m' r', (x.run m).run = some (.ok (a, m')) → Qa a r' → m'.current = t →
      P.inv (upd G t (L.setPart g r')) m' → Q a G₀ m' d)
    (hret : P.Partial ∨ FTTReturns Pa x := by
      first
        | exact .inl (.inl rfl)
        | exact .inl (.inr rfl)
        | assumption
        | exact .inl (by assumption)
        | exact .inl (.inr (by assumption))
        | exact .inl (.inl (by assumption))) :
    P.WP t (ConcM.liftMem x : ConcM Tgt α) Q G₀ m d := by
  obtain ⟨rX, hL, -⟩ := (hF.inv _ _).mp hi
  obtain ⟨ht, hj⟩ := hL.ht (t := t) (by rw [upd_self]; exact hg)
  exact hF.wp_liftPartUnjoined hi hc ht hj htt hp h hret

/-- **A live thread changes its part at the same memory** (`FLock.Inv.eupdPart` with the protocol's
`Fits.pstep`): it drops, splits or duplicates resources that no memory step touches. -/
theorem Fits.eupdPart (hF : L.Fits K P U ok) {Qa : FAssn} {G : ThreadId → γ} {g : γ}
    {t : ThreadId} {m : Mem} (hi : P.inv (upd G t g) m) (hc : m.current = t)
    (hg : L.ph g ≠ .gone) (hu : EUpd (fun r => r = L.part g) Qa) :
    ∃ r, Qa r ∧ P.inv (upd G t (L.setPart g r)) m := by
  have htt : FTTotalTriple (fun r => r = L.part g) (pure () : MemM Unit) (fun _ => Qa) :=
    .ofSeq (FTotalTriple.eupd hu (FTotalTriple.ret (Q := fun _ : Unit => Qa) ())) (ThreadLocal.pure ())
  exact ((hF.wp_liftPartLive (G₀ := G) (d := 0)
    (Q := fun _ _ m' _ => ∃ r, Qa r ∧ P.inv (upd G t (L.setPart g r)) m') hi hc hg htt.1 rfl
    (fun _ _ r _ hq _ hi' => ⟨r, hq, hi'⟩) (.inr htt.2)).liftMem_ok (v := ()) (m' := m) rfl).2

/-- The cur-aware step of a live thread on its own part (`Inv.wp_liftPartLiveCur`): the token is
provided only for the step; the protocol's `U` is kept by its `Fits.pstep`. -/
theorem Fits.wp_liftPartLiveCur (hF : L.Fits K P U ok) {α : Type} {x : MemM α} {Pa : FAssn}
    {Qa : α → FAssn} {Q : α → (ThreadId → γ) → Mem → Nat → Prop} {G G₀ : ThreadId → γ} {g : γ}
    {t : ThreadId} {m : Mem} {d : Nat}
    (hi : P.inv (upd G t g) m) (hc : m.current = t) (hg : L.ph g ≠ .gone)
    (htt : FTTriple (Pa ⋆ Zig.cur t) x (fun a => Qa a ⋆ Zig.cur t)) (hp : Pa (L.part g))
    (h : ∀ a m' r', (x.run m).run = some (.ok (a, m')) → Qa a r' → m'.current = t →
      P.inv (upd G t (L.setPart g r')) m' → Q a G₀ m' d)
    (hret : P.Partial ∨ FTTReturns (Pa ⋆ Zig.cur t) x := by
      first
        | exact .inl (.inl rfl)
        | exact .inl (.inr rfl)
        | assumption
        | exact .inl (by assumption)
        | exact .inl (.inr (by assumption))
        | exact .inl (.inl (by assumption))) :
    P.WP t (ConcM.liftMem x : ConcM Tgt α) Q G₀ m d := by
  obtain ⟨rX, hL, hU⟩ := (hF.inv _ _).mp hi
  exact hL.wp_liftPartLiveCur hc hg htt hp (fun a m' r' hr hq hs hc' hL' =>
    h a m' r' hr hq hc' (hF.inv_partStep hc (.inl hg) hL hU hs hL')) hret

/-- **A call of a concurrent function by a live thread on its own part** (`WP.call_steps` with
`Fits.wp_liftPartLiveCur`): the call's `CTriple` on the part and the token `cur t`, at any lock place
that is not `gone`, inside another object's code too (a condition's waiter that reads a clock while it
holds the lock, or while it is registered). The call may stop, and other threads run then: the
caller's postcondition is for every ghost value and memory of the invariant in which `t` stands at `g`
with the part of the call's post. -/
theorem Fits.wp_callPartCur (hF : L.Fits K P U ok) (hcost : P.cost = none) {α : Type}
    {x : ConcM Tgt α} {Pa : FAssn} {Qa : α → FAssn}
    {Q : α → (ThreadId → γ) → Mem → Nat → Prop} {G : ThreadId → γ} {g : γ} {t : ThreadId}
    {m : Mem} {d : Nat} (hx : CTriple (Pa ⋆ Zig.cur t) x (fun a => Qa a ⋆ Zig.cur t))
    (hi : P.inv (upd G t g) m) (hc : m.current = t) (hg : L.ph g ≠ .gone) (hp : Pa (L.part g))
    (h : ∀ a G₁ m₁ r d₁, d₁ ≤ d → Qa a r → m₁.current = t →
      P.inv (upd G₁ t (L.setPart g r)) m₁ → Q a G₁ m₁ d₁) :
    P.WP t x Q G m d := by
  refine WP.of_upd (g := g) hcost (WP.mono (fun a G₁ m₁ d₁ ⟨hd, r, hq, hc₁, hi₁⟩ g' =>
      h a _ m₁ r d₁ hd hq hc₁ (by rwa [upd_upd]))
    (WP.depth (WP.call_steps (S := fun g' r => g' = L.setPart g r) (D := fun _ _ _ _ => True)
      (Q := fun a G₁ m₁ _ => ∃ r, Qa a r ∧ m₁.current = t ∧ P.inv (upd G₁ t (L.setPart g r)) m₁)
      hx hcost ?_ ?_ ?_ hi hc (r := L.part g) (by rw [upd_self, L.setPart_self]) hp)))
  · intro G m r hi hs
    have hg' : L.ph (G t) ≠ .gone := by rw [hs, L.ph_setPart]; exact hg
    obtain ⟨rX, hL, -, -⟩ := hF.cur t hi hg'
    obtain ⟨ht, hj⟩ := hL.ht hg'
    obtain ⟨rL, ho, -⟩ := hL.rest
    obtain ⟨rR, hR, -, hh⟩ := ho.part ht
    have hnc := ho.part_noCur hR
    have how := ho.owns t ht
    rw [own_live hj, hs, L.part_setPart, L.held_setPart] at hh how hnc
    have hd := hL.pdisj t
    rw [hs, L.part_setPart, L.held_setPart] at hd
    exact ⟨⟨_, (hh.split hd).addCur (by simpa only [Ghost.add_assoc] using hnc)⟩,
      ⟨ho.csize ▸ ht, ho.conc.1, ho.conc.2.1⟩, how.sepL rfl rfl, ho.conc.2.2⟩
  · intro β y Pb Qb htt G m m' r v hi hs hp hr
    have hg' : L.ph (G t) ≠ .gone := by rw [hs, L.ph_setPart]; exact hg
    have hi' := hF.inv_cur t hi hg'
    rw [← upd_same G t, hs] at hi'
    obtain ⟨hsz, r', hq, hc', hi''⟩ := (hF.wp_liftPartLiveCur (G := G) (G₀ := G) (d := 0)
      (Q := fun v _ m' _ => ∃ r', Qb v r' ∧ m'.current = t ∧
        P.inv (upd G t (L.setPart (L.setPart g r) r')) m') hi' rfl (by rwa [← hs]) htt
      (by rwa [L.part_setPart]) (fun a m' r' _ hq hc' hi'' => ⟨r', hq, hc', hi''⟩)
      (.inl (.inr hcost))).liftMem_ok hr
    rw [L.setPart_setPart] at hi''
    exact ⟨_, r', hq, rfl, hsz, hc', hi'', trivial⟩
  · rintro G m m' _ r' v d' - - hi' hc' rfl hq
    exact ⟨r', hq, hc', hi'⟩

/-- `Fits.wp_callPartCur` of a contract that does not name the running thread. -/
theorem Fits.wp_callPart (hF : L.Fits K P U ok) (hcost : P.cost = none) {α : Type}
    {x : ConcM Tgt α} {Pa : FAssn} {Qa : α → FAssn}
    {Q : α → (ThreadId → γ) → Mem → Nat → Prop} {G : ThreadId → γ} {g : γ} {t : ThreadId}
    {m : Mem} {d : Nat} (hx : CTriple Pa x Qa) (hi : P.inv (upd G t g) m) (hc : m.current = t)
    (hg : L.ph g ≠ .gone) (hp : Pa (L.part g))
    (h : ∀ a G₁ m₁ r d₁, d₁ ≤ d → Qa a r → m₁.current = t →
      P.inv (upd G₁ t (L.setPart g r)) m₁ → Q a G₁ m₁ d₁) :
    P.WP t x Q G m d :=
  hF.wp_callPartCur hcost hx.frame hi hc hg hp h

/-- An instrumentation tick with its EXACT computed memory post, paid by the caller's part
(`Fits.wp_liftPartUnjoined` at `Zig.tick`): the continuation retains all unchanged memory
observations through `m.ticked`. The thread exists and was not joined (`ht`, `hj`): the rule
holds at every lock place, also at `gone` (the translated macOS `Thread.Futex.DarwinImpl.wake`
under `ResetEvent.set`). `Fits.wp_tick_exact` is the instance at a place that is not `gone`. -/
theorem Fits.wp_tick_exactUnjoined (hF : L.Fits K P U ok) {G G₀ : ThreadId → γ} {g : γ}
    {r : Res} {t : ThreadId} {m : Mem} {d : Nat}
    {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (hi : P.inv (upd G t g) m) (hc : m.current = t) (ht : t < m.threads.size)
    (hj : joinedB m t = false)
    (htt : FTTotalTriple (fun rp => rp = L.part g) Zig.tick (fun _ rp => rp = r))
    (h : m.ticked.current = t → P.inv (upd G t (L.setPart g r)) m.ticked →
      Q () G₀ m.ticked d) :
    P.WP t (ConcM.liftMem Zig.tick : ConcM Tgt Unit) Q G₀ m d := by
  refine hF.wp_liftPartUnjoined hi hc ht hj htt.1 rfl (fun a m' r' hr hq hc' hi' => ?_)
    (.inr htt.2)
  cases a
  subst r'
  have hm : m' = m.ticked := by
    rw [tick_run' m] at hr
    exact (Prod.mk.inj (Except.ok.inj (Option.some.inj hr))).2.symm
  subst m'
  exact h hc' hi'

/-- The caller-part tick with its exact memory post at a lock place that is not `gone`
(`Fits.wp_tick_exactUnjoined`; the thread facts from the lock's invariant, `Inv.ht`). -/
theorem Fits.wp_tick_exact (hF : L.Fits K P U ok) {G G₀ : ThreadId → γ} {g : γ} {r : Res}
    {t : ThreadId} {m : Mem} {d : Nat} {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (hi : P.inv (upd G t g) m) (hc : m.current = t) (hg : L.ph g ≠ .gone)
    (htt : FTTotalTriple (fun rp => rp = L.part g) Zig.tick (fun _ rp => rp = r))
    (h : m.ticked.current = t → P.inv (upd G t (L.setPart g r)) m.ticked →
      Q () G₀ m.ticked d) :
    P.WP t (ConcM.liftMem Zig.tick : ConcM Tgt Unit) Q G₀ m d := by
  obtain ⟨rX, hL, -⟩ := (hF.inv _ _).mp hi
  obtain ⟨ht, hj⟩ := hL.ht (t := t) (by rw [upd_self]; exact hg)
  exact hF.wp_tick_exactUnjoined hi hc ht hj htt h

/-- An unmetered tick of a thread that exists and was not joined, at every lock place (also
`gone`), with the exact memory and the exact caller part (`Fits.wp_tick_exactUnjoined`). -/
theorem Fits.wp_tick_unmetered_exactUnjoined (hF : L.Fits K P U ok) {G G₀ : ThreadId → γ}
    {g : γ} {t : ThreadId} {m : Mem} {d : Nat}
    {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (hi : P.inv (upd G t g) m) (hc : m.current = t) (ht : t < m.threads.size)
    (hj : joinedB m t = false) (hu : 0 < (L.part g).gh.ac.frag .unmetered)
    (h : m.ticked.current = t → P.inv (upd G t g) m.ticked → Q () G₀ m.ticked d) :
    P.WP t (ConcM.liftMem Zig.tick : ConcM Tgt Unit) Q G₀ m d := by
  refine hF.wp_tick_exactUnjoined hi hc ht hj
    (FTTotalTriple.tick_part_unmetered (L.part g) hu) ?_
  intro hc' hi'
  rw [L.setPart_self] at hi'
  exact h hc' hi'

/-- The existing caller-part tick API, derived from the exact-memory rule. Its callback
header stays unchanged; callers needing unchanged memory observations use `wp_tick_exact`. -/
theorem Fits.wp_tick (hF : L.Fits K P U ok) {G G₀ : ThreadId → γ} {g : γ} {r : Res}
    {t : ThreadId} {m : Mem} {d : Nat} {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (hi : P.inv (upd G t g) m) (hc : m.current = t) (hg : L.ph g ≠ .gone)
    (htt : FTTotalTriple (fun rp => rp = L.part g) Zig.tick (fun _ rp => rp = r))
    (h : ∀ m', m'.current = t → P.inv (upd G t (L.setPart g r)) m' → Q () G₀ m' d) :
    P.WP t (ConcM.liftMem Zig.tick : ConcM Tgt Unit) Q G₀ m d :=
  hF.wp_tick_exact hi hc hg htt (h m.ticked)

/-- An unmetered tick exposes the exact memory and exact caller part. All actual stack
resources remain framed; no noStack fragment or `P.cost = none` inference is used. -/
theorem Fits.wp_tick_unmetered_exact (hF : L.Fits K P U ok) {G G₀ : ThreadId → γ} {g : γ}
    {t : ThreadId} {m : Mem} {d : Nat} {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (hi : P.inv (upd G t g) m) (hc : m.current = t) (hg : L.ph g ≠ .gone)
    (hu : 0 < (L.part g).gh.ac.frag .unmetered)
    (h : m.ticked.current = t → P.inv (upd G t g) m.ticked → Q () G₀ m.ticked d) :
    P.WP t (ConcM.liftMem Zig.tick : ConcM Tgt Unit) Q G₀ m d := by
  refine hF.wp_tick_exact hi hc hg (FTTotalTriple.tick_part_unmetered (L.part g) hu) ?_
  intro hc' hi'
  rw [L.setPart_self] at hi'
  exact h hc' hi'

/-- The existing unmetered API, derived without changing its callback or admission. -/
theorem Fits.wp_tick_unmetered (hF : L.Fits K P U ok) {G G₀ : ThreadId → γ} {g : γ}
    {t : ThreadId} {m : Mem} {d : Nat} {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (hi : P.inv (upd G t g) m) (hc : m.current = t) (hg : L.ph g ≠ .gone)
    (hu : 0 < (L.part g).gh.ac.frag .unmetered)
    (h : ∀ m', m'.current = t → P.inv (upd G t g) m' → Q () G₀ m' d) :
    P.WP t (ConcM.liftMem Zig.tick : ConcM Tgt Unit) Q G₀ m d :=
  hF.wp_tick_unmetered_exact hi hc hg hu (h m.ticked)

/-- Plain is a concrete specialization of the unmetered rule. -/
theorem Fits.wp_tick_plain (hF : L.Fits K P U ok) {G G₀ : ThreadId → γ} {g : γ}
    {t : ThreadId} {m : Mem} {d : Nat} {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (hi : P.inv (upd G t g) m) (hc : m.current = t) (hg : L.ph g ≠ .gone)
    (hp : (L.part g).Plain)
    (h : ∀ m', m'.current = t → P.inv (upd G t g) m' → Q () G₀ m' d) :
    P.WP t (ConcM.liftMem Zig.tick : ConcM Tgt Unit) Q G₀ m d :=
  hF.wp_tick_unmetered hi hc hg hp.2 h

/-- **A plain load from invariant rest by a race-free reader.** The bytes occur once in `rX`;
the caller's admission need only justify its own `NoRace` fact. In particular, no prior write
has to precede an unrelated live thread. The exact load run and its read record preserve the
same full-state lock invariant and resource, without a protocol/implementation contract. -/
theorem Inv.loadRest {T : Type} [Enc T] {p : Ptr} {b : BlockId} {a : Nat} {v : T}
    {G : ThreadId → γ} {rX : Res} {m : Mem} {t : ThreadId} (hi : L.Inv G rX m)
    (hpb : p.block = some b) (hn : 0 < Enc.size T)
    (hrest : ∃ r A S K' bs, up (bytesAt p A S K' bs) r ∧
      (∀ l fc, r.heap l = some fc → rX.heap l = some fc) ∧ bs.size = Enc.size T ∧
      Enc.decode bs = pure v ∧ (A + p.off.toNat) % a = 0 ∧ K' ≠ .constGlobal)
    (hc : m.current = t) (hg : L.ph (G t) ≠ .gone)
    (hread : NoRace m b p.off.toNat (Enc.size T) .read) :
    (load T a p).run m = pure (v, m.recordAt b p.off.toNat (Enc.size T) .read) ∧
      L.Inv G rX (m.recordAt b p.off.toNat (Enc.size T) .read) := by
  obtain ⟨ht, _⟩ := hi.ht hg
  obtain ⟨r, A, S, K', bs, hr, hsub, hbs, hdec, ha, hK⟩ := hrest
  obtain ⟨rL, ho, hin⟩ := hi.restIn
  obtain ⟨hrun, hb, hcov⟩ :=
    ho.loadRun hpb hn hr (fun l fc h => ⟨fc, hin l fc (hsub l fc h), rfl⟩) hbs hdec ha hK hread
  refine ⟨hrun, hi.recordX (k := .read) (by decide) hc ht hb hn fun x h1 h2 => ?_⟩
  obtain ⟨fc', hfc'⟩ := Option.ne_none_iff_exists'.mp (hcov x h1 h2)
  rw [hsub _ _ hfc']; simp

/-- **A plain load by the only thread that has not left the lock** (every other thread is
`gone`): the bytes are in the lock's complete rest (the protocol's rest `rX`, the word's cells and
the free lock's resource `rL`), so the read may span the word and what the lock protects. The
caller shows the bytes for every `rL` the invariant allows (with `R` when the lock is free,
`rnil` when it is held, apart from the word and from `rX`), up to `Cell.norm`, and that the read
does not race. The bytes may be given as the memory's: every cell of the complete rest is the
memory's, up to `Cell.norm`. -/
theorem Inv.loadAll {T : Type} [Enc T] {p : Ptr} {b : BlockId} {a : Nat} {v : T}
    {G : ThreadId → γ} {rX : Res} {m : Mem} {t : ThreadId} (hi : L.Inv G rX m)
    (hpb : p.block = some b) (hn : 0 < Enc.size T)
    (hrest : ∀ rL, (L.Free G → L.R G rL) → (¬ L.Free G → rL = rnil) → L.Off rL.heap.erase →
      FHeap.Disjoint rL.heap rX.heap →
      (∀ l fc, (rsum (L.wordR m) (rsum rL rX)).heap l = some fc →
        (m.heap l).map Cell.norm = some fc.cell.norm) →
      ∃ r A S K' bs, up (bytesAt p A S K' bs) r ∧
      (∀ l fc, r.heap l = some fc → ∃ fc', (rsum (L.wordR m) (rsum rL rX)).heap l = some fc' ∧
        fc'.cell.norm = fc.cell.norm) ∧
      bs.size = Enc.size T ∧ Enc.decode bs = pure v ∧ (A + p.off.toNat) % a = 0 ∧
      K' ≠ .constGlobal)
    (hc : m.current = t) (hg : L.ph (G t) ≠ .gone)
    (hsole : ∀ u < m.threads.size, u ≠ t → L.ph (G u) = .gone)
    (hread : NoRace m b p.off.toNat (Enc.size T) .read) :
    (load T a p).run m = pure (v, m.recordAt b p.off.toNat (Enc.size T) .read) ∧
      L.Inv G rX (m.recordAt b p.off.toNat (Enc.size T) .read) := by
  obtain ⟨ht, _⟩ := hi.ht hg
  obtain ⟨rL, ho, hLoff, hLX, hF, hnF⟩ := hi.rest
  obtain ⟨r, A, S, K', bs, hr, hsub, hbs, hdec, ha, hK⟩ :=
    hrest rL (fun h => (hF h).1) hnF hLoff hLX fun _ _ h => ho.rest_cell h
  obtain ⟨hrun, hb, hcov⟩ := ho.loadRun hpb hn hr hsub hbs hdec ha hK hread
  refine ⟨hrun, hi.recordAll hc ht hb hsole fun u hu x h1 h2 => ho.part_off_owned hu ?_⟩
  obtain ⟨fc', hfc'⟩ := Option.ne_none_iff_exists'.mp (hcov x h1 h2)
  obtain ⟨fc'', h'', -⟩ := hsub _ _ hfc'
  rw [h'']; simp

/-- **`Inv.loadAll` of the memory's bytes**: the load reads what `p`'s live block holds
(`hdec`), when the lock's complete rest has each byte read, for every lock resource the
invariant allows (`hcov`): the bytes are the rest's, up to `Cell.norm`
(`up_bytesAt_cellsAt`). -/
theorem Inv.loadMem {T : Type} [Enc T] {p : Ptr} {b : BlockId} {blk : Block} {a : Nat} {v : T}
    {G : ThreadId → γ} {rX : Res} {m : Mem} {t : ThreadId} (hi : L.Inv G rX m)
    (hpb : p.block = some b) (h0 : 0 ≤ p.off) (hn : 0 < Enc.size T)
    (hb : m.blocks[b]? = some blk) (hl : blk.live = true)
    (hsz : p.off.toNat + Enc.size T ≤ blk.bytes.size) (hlo : blk.kind.mappedLo ≤ p.off.toNat)
    (hdec : Enc.decode (blk.bytes.extract p.off.toNat (p.off.toNat + Enc.size T)) = pure v)
    (ha : (blk.addr + p.off.toNat) % a = 0) (hK : blk.kind ≠ .constGlobal)
    (hcov : ∀ rL, (L.Free G → L.R G rL) → (¬ L.Free G → rL = rnil) → L.Off rL.heap.erase →
      FHeap.Disjoint rL.heap rX.heap → ∀ x, p.off.toNat ≤ x → x < p.off.toNat + Enc.size T →
      (rsum (L.wordR m) (rsum rL rX)).heap (b, x) ≠ none)
    (hc : m.current = t) (hg : L.ph (G t) ≠ .gone)
    (hsole : ∀ u < m.threads.size, u ≠ t → L.ph (G u) = .gone)
    (hread : NoRace m b p.off.toNat (Enc.size T) .read) :
    (load T a p).run m = pure (v, m.recordAt b p.off.toNat (Enc.size T) .read) ∧
      L.Inv G rX (m.recordAt b p.off.toNat (Enc.size T) .read) := by
  refine hi.loadAll hpb hn (fun rL hF hnF hoff hd hm => ⟨_, _, _, _, _,
    up_bytesAt_cellsAt hpb h0 hb hl hsz hlo, fun l fc h => ?_,
    by simp only [Array.size_extract]; omega, hdec, ha, hK⟩) hc hg hsole hread
  obtain ⟨b', x⟩ := l
  simp only [cellsAt] at h
  split at h
  · rename_i hin
    obtain ⟨rfl, h1, h2⟩ := hin
    obtain ⟨fc', hfc'⟩ := Option.ne_none_iff_exists'.mp (hcov rL hF hnF hoff hd x h1 h2)
    refine ⟨fc', hfc', ?_⟩
    have := hm _ _ hfc'
    cases e : m.heap (b', x) with
    | none => rw [e] at h; cases h
    | some c =>
      rw [e] at h this
      cases h
      exact (Option.some.inj this).symm
  · cases h

/-- Reads by other admitted readers need no clock ordering. Every conflicting write
must precede this reader through the publication clock or through AllLe. -/
theorem _root_.Zig.noRace_read_of_publication {m : Mem} {b o n : Nat}
    {Rg : FootprintEntry → Prop} {c : VClock} (ht : m.current < m.threads.size)
    (hcov : Conc.Covers Rg b o n)
    (hpub : ∀ e ∈ m.footprint, Rg e → e.kind = .read ∨
      VClock.le e.clock c = true ∨ AllLe m e.clock)
    (ha : VClock.le c (m.clocks[m.current]!) = true) : NoRace m b o n .read := by
  refine noRace_of_pos fun e he hb hn h1 h2 => ?_
  rcases hpub e he (hcov e hb hn h1 h2) with hr | hp | hall
  · exact .inr (by rw [hr]; rfl)
  · exact .inl (VClock.le_trans hp ha)
  · exact .inl (hall _ ht)

/-- A plain load by a thread `t` that is not `gone`, whose run (`hload`) reads `v`, records the
read and keeps the lock's invariant, and whose record keeps `U` (`hrec`): the read rules' common
step. -/
theorem Fits.wp_loadWith (hF : L.Fits K P U ok) {T : Type} [Enc T] {p : Ptr} {b : BlockId}
    {o n a : Nat} {v : T} {G G' : ThreadId → γ} {t : ThreadId} {m : Mem} {d : Nat}
    {Q : T → (ThreadId → γ) → Mem → Nat → Prop}
    (hload : ∀ rX, L.Inv G' rX m → U G' rX m → t < m.threads.size →
      (load T a p).run m = pure (v, m.recordAt b o n .read) ∧
        L.Inv G' rX (m.recordAt b o n .read))
    (hrec : ∀ rX, U G' rX m → t < m.threads.size → joinedB m t = false →
      m.clocks.size = m.threads.size → U G' rX (m.recordAt b o n .read))
    (hi : P.inv G' m) (hc : m.current = t) (hg : L.ph (G' t) ≠ .gone)
    (h : ∀ m', m'.current = t → m'.threads = m.threads → P.inv G' m' → Q v G m' d) :
    P.WP t (ConcM.liftMem (load T a p) : ConcM Tgt T) Q G m d := by
  obtain ⟨rX, hiL, hU⟩ := (hF.inv G' m).mp hi
  obtain ⟨ht, hjt⟩ := hiL.ht hg
  obtain ⟨hrun, hiL'⟩ := hload rX hiL hU ht
  refine WP.liftMem (fun e he => (MemM.noErr_of_run hrun e he).elim) (fun v' m' hr' => ?_)
    fun hnone => by rw [hrun] at hnone; cases hnone
  rw [hrun] at hr'
  simp only [pure, ExceptT.pure, ExceptT.mk, ExceptT.run, Option.some.injEq, Except.ok.injEq,
    Prod.mk.injEq] at hr'
  obtain ⟨rfl, rfl⟩ := hr'
  exact ⟨rfl, h _ hc rfl ((hF.inv G' _).mpr ⟨rX, hiL', hrec rX hU ht hjt hiL.w.csize⟩)⟩

/-- The reader's admission justifies its projection, actual NoRace and preservation
of U by this read record. It does not require an unrelated live reader's clock. -/
theorem Fits.wp_readRestOf (hF : L.Fits K P U ok) {T : Type} [Enc T] {p : Ptr} {b : BlockId}
    {a : Nat} {v : T} {A : ThreadId → γ → Prop} (hpb : p.block = some b)
    (hn : 0 < Enc.size T)
    (hrest : ∀ G rX m u, U G rX m → A u (G u) → ∃ r B S K' bs, up (bytesAt p B S K' bs) r ∧
      (∀ l fc, r.heap l = some fc → rX.heap l = some fc) ∧ bs.size = Enc.size T ∧
      Enc.decode bs = pure v ∧ (B + p.off.toNat) % a = 0 ∧ K' ≠ .constGlobal)
    (hread : ∀ G rX m u, U G rX m → A u (G u) → m.current = u →
      u < m.threads.size → NoRace m b p.off.toNat (Enc.size T) .read)
    (hrec : ∀ G rX m u, U G rX m → A u (G u) → m.current = u →
      u < m.threads.size → joinedB m u = false → m.clocks.size = m.threads.size →
      U G rX (m.recordAt b p.off.toNat (Enc.size T) .read))
    {G G' : ThreadId → γ} {t : ThreadId} {m : Mem} {d : Nat}
    {Q : T → (ThreadId → γ) → Mem → Nat → Prop}
    (hi : P.inv G' m) (hc : m.current = t) (hg : L.ph (G' t) ≠ .gone)
    (ha : A t (G' t))
    (h : ∀ m', m'.current = t → m'.threads = m.threads → P.inv G' m' → Q v G m' d) :
    P.WP t (ConcM.liftMem (load T a p) : ConcM Tgt T) Q G m d := by
  exact hF.wp_loadWith (fun rX hiL hU ht => hiL.loadRest hpb hn (hrest G' rX m t hU ha) hc hg
    (hread G' rX m t hU ha hc ht)) (fun rX hU => hrec G' rX m t hU ha hc) hi hc hg h

/-- **A read of read-shared bytes of the protocol's rest** (module doc) by a live thread `t`:
`T`'s `Enc.size T` bytes at `p` (block `b`) are bytes `bs` of the rest that decode to `v`, at an
address aligned for the load; the region `Rg` that covers them is read-shared, and a read's
record keeps `U`. The invariant's ghost values `G'` stay. -/
theorem Fits.wp_readRest (hF : L.Fits K P U ok) {T : Type} [Enc T] {p : Ptr} {b : BlockId}
    {a : Nat} {v : T} {Rg : FootprintEntry → Prop} (hpb : p.block = some b)
    (hn : 0 < Enc.size T)
    (hrest : ∀ G rX m, U G rX m → ∃ r A S K' bs, up (bytesAt p A S K' bs) r ∧
      (∀ l fc, r.heap l = some fc → rX.heap l = some fc) ∧ bs.size = Enc.size T ∧
      Enc.decode bs = pure v ∧ (A + p.off.toNat) % a = 0 ∧ K' ≠ .constGlobal)
    (hsh : ∀ G rX m, U G rX m → ReadShared Rg m)
    (hcov : Conc.Covers Rg b p.off.toNat (Enc.size T))
    (hrec : ∀ G rX m, U G rX m → m.current < m.threads.size → joinedB m m.current = false →
      m.clocks.size = m.threads.size → U G rX (m.recordAt b p.off.toNat (Enc.size T) .read))
    {G G' : ThreadId → γ} {t : ThreadId} {m : Mem} {d : Nat}
    {Q : T → (ThreadId → γ) → Mem → Nat → Prop}
    (hi : P.inv G' m) (hc : m.current = t) (hg : L.ph (G' t) ≠ .gone)
    (h : ∀ m', m'.current = t → m'.threads = m.threads → P.inv G' m' → Q v G m' d) :
    P.WP t (ConcM.liftMem (load T a p) : ConcM Tgt T) Q G m d := by
  exact hF.wp_readRestOf (A := fun _ _ => True) hpb hn
    (fun G rX m _ hU _ => hrest G rX m hU)
    (fun G rX m u hU _ hc ht => (hsh G rX m hU).noRace_read (hc ▸ ht) hcov)
    (fun G rX m u hU _ hc ht hj hcs => hrec G rX m hU (hc ▸ ht) (hc ▸ hj) hcs)
    hi hc hg trivial h

/-- A step that keeps the protocol's rest with the lock's word keeps the rest alone (for a
protocol's `U` step under `Fits.wp_hold`'s `hU`, which gets the step with the word and the
rest's read shares). -/
theorem _root_.Zig.FStepIn.restX {rX : Res} {hO : Heap} {m m' : Mem}
    (hs : FStepIn (rsum (L.wordR m) rX).owned m m' ((rsum (L.wordR m) rX).shared.inter hO)) :
    FStepIn rX.heap.erase m m' :=
  hs.cells.weaken fun l hl => by
    simp only [FHeap.erase, rsum, FHeap.union_apply, ne_eq, Option.map_eq_none_iff,
      Option.or_eq_none_iff, not_and] at hl ⊢
    exact fun _ => hl

/-- **A holder step with a new split of the complete resource.** The thread triple operates on
the caller's part and held resource together; its separating post supplies their new split.
The two parts reconstruct the complete post-resource of the existing thread rule, without
assuming that the caller part stays fixed. The new ghost value realizes that split and re-establishes the
protected assertion. The rest's move (`hU`) gets the post's facts `Qp a rp` and `Qh a rh` on the
new split. The ordinary `wp_hold` rule is the fixed-caller instance below. -/
theorem Fits.wp_holdPartsR (hF : L.Fits K P U ok) {α : Type} {x : MemM α}
    {G G' : ThreadId → γ} {Pa : FAssn} {Qp Qh : α → FAssn}
    {t : ThreadId} {m : Mem} {d : Nat} {g' : Res → Res → γ}
    {Q : α → (ThreadId → γ) → Mem → Nat → Prop}
    (hi : P.inv G' m) (hc : m.current = t) (hh : L.ph (G' t) = .holds)
    (htt : FTTriple Pa x (fun a => Qp a ⋆ Qh a))
    (hpa : ∀ r, L.R G' r → FHeap.Disjoint (L.part (G' t)).heap r.heap →
      Pa (rsum (L.part (G' t)) r))
    (hR : ∀ a rp rh, Qp a rp → Qh a rh → L.R (upd G' t (g' rp rh)) rh)
    (hg' : ∀ a rp rh, Qp a rp → Qh a rh →
      L.ph (g' rp rh) = .holds ∧ L.part (g' rp rh) = rp ∧ L.held (g' rp rh) = rh)
    (hU : ∀ a rX m' rp rh, Qp a rp → Qh a rh → L.Inv G' rX m → U G' rX m →
      joinedB m t = false →
      FStepIn (rsum (L.wordR m) rX).owned m m'
        ((rsum (L.wordR m) rX).shared.inter (rsum (L.part (G' t)) (L.held (G' t))).shared) →
      m'.threads = m.threads → L.Inv (upd G' t (g' rp rh)) rX m' →
      U (upd G' t (g' rp rh)) rX m')
    (h : ∀ a m' rp rh, m'.current = t → m'.threads = m.threads → Qp a rp → Qh a rh →
      P.inv (upd G' t (g' rp rh)) m' → Q a G m' d)
    (hret : P.Partial ∨ FTTReturns Pa x) :
    P.WP t (ConcM.liftMem x : ConcM Tgt α) Q G m d := by
  obtain ⟨rX, hiL, hU₀⟩ := (hF.inv G' m).mp hi
  obtain ⟨ht, hjt⟩ := hiL.ht (by rw [hh]; decide)
  refine hiL.wp_liftMem hc ht hjt htt (hpa _ (hiL.res t (LPh.held_of_holds hh)) (hiL.pdisj t))
    (fun a m' r' _ hq ⟨_, hfr, hs⟩ hc' hk => ?_) hret
  replace hs := hfr.rest hs
  obtain ⟨rp, rh, hd, rfl, hqp, hqh⟩ := hq
  obtain ⟨hph, hpt, hhd⟩ := hg' a rp rh hqp hqh
  have hl := hk (g' rp rh) (by rw [hph, hh]) (by rw [hpt, hhd])
    (by rw [hpt, hhd]; exact hd) (fun h => by rw [hph] at h; cases h)
    (fun h => by rw [hh] at h; cases h)
    (fun _ => by rw [hhd]; exact hR a rp rh hqp hqh)
  exact h a m' rp rh hc' hs.threads hqp hqh
    ((hF.inv _ _).mpr ⟨rX, hl, hU a rX m' rp rh hqp hqh hiL hU₀ hjt hs hs.threads hl⟩)

/-- `Fits.wp_holdPartsR` for a protocol without a turn cost, or in partial correctness. -/
theorem Fits.wp_holdParts (hF : L.Fits K P U ok) {α : Type} {x : MemM α}
    {G G' : ThreadId → γ} {Pa : FAssn} {Qp Qh : α → FAssn}
    {t : ThreadId} {m : Mem} {d : Nat} {g' : Res → Res → γ}
    {Q : α → (ThreadId → γ) → Mem → Nat → Prop}
    (hi : P.inv G' m) (hc : m.current = t) (hh : L.ph (G' t) = .holds)
    (htt : FTTriple Pa x (fun a => Qp a ⋆ Qh a))
    (hpa : ∀ r, L.R G' r → FHeap.Disjoint (L.part (G' t)).heap r.heap →
      Pa (rsum (L.part (G' t)) r))
    (hR : ∀ a rp rh, Qp a rp → Qh a rh → L.R (upd G' t (g' rp rh)) rh)
    (hg' : ∀ a rp rh, Qp a rp → Qh a rh →
      L.ph (g' rp rh) = .holds ∧ L.part (g' rp rh) = rp ∧ L.held (g' rp rh) = rh)
    (hU : ∀ a rX m' rp rh, Qp a rp → Qh a rh → L.Inv G' rX m → U G' rX m →
      joinedB m t = false →
      FStepIn (rsum (L.wordR m) rX).owned m m'
        ((rsum (L.wordR m) rX).shared.inter (rsum (L.part (G' t)) (L.held (G' t))).shared) →
      m'.threads = m.threads → L.Inv (upd G' t (g' rp rh)) rX m' →
      U (upd G' t (g' rp rh)) rX m')
    (h : ∀ a m' rp rh, m'.current = t → m'.threads = m.threads → Qp a rp → Qh a rh →
      P.inv (upd G' t (g' rp rh)) m' → Q a G m' d)
    (hpart : P.Partial := by
      first
        | exact .inl rfl
        | exact .inr rfl
        | assumption) :
    P.WP t (ConcM.liftMem x : ConcM Tgt α) Q G m d :=
  hF.wp_holdPartsR hi hc hh htt hpa hR hg' hU h (.inl hpart)

/-- **A step of the lock's holder `t` on the lock's resource** (module doc): a thread triple from
what the resource `L.R G'` gives (`hpa`; the holder's part framed); after it, the holder's new
ghost value `g' r` (holding, the same part, the new resource `r`) gives the resource (`hR`) and
keeps `U` (`hU`). (The premises in the order `fsym` proves them: `hR`, which the post of the
step decides, before `hg'` and `hU`; ledger #70.) -/
theorem Fits.wp_holdR (hF : L.Fits K P U ok) {α : Type} {x : MemM α} {G G' : ThreadId → γ}
    {Pa : FAssn} {Qa : α → FAssn} {t : ThreadId} {m : Mem} {d : Nat} {g' : Res → γ}
    {Q : α → (ThreadId → γ) → Mem → Nat → Prop}
    (hi : P.inv G' m) (hc : m.current = t) (hh : L.ph (G' t) = .holds)
    (htt : FTTriple Pa x Qa) (hpa : ∀ r, L.R G' r → Pa r)
    (hR : ∀ a r, Qa a r → L.R (upd G' t (g' r)) r)
    (hg' : ∀ r, L.ph (g' r) = .holds ∧ L.part (g' r) = L.part (G' t) ∧
      L.held (g' r) = r)
    (hU : ∀ rX m' r, L.Inv G' rX m → U G' rX m → joinedB m t = false →
      FStepIn (rsum (L.wordR m) rX).owned m m'
        ((rsum (L.wordR m) rX).shared.inter (rsum (L.part (G' t)) (L.held (G' t))).shared) →
      m'.threads = m.threads →
      L.Inv (upd G' t (g' r)) rX m' → U (upd G' t (g' r)) rX m')
    (h : ∀ a m' r, m'.current = t → m'.threads = m.threads → Qa a r →
      P.inv (upd G' t (g' r)) m' → Q a G m' d)
    (hret : P.Partial ∨ FTTReturns Pa x) :
    P.WP t (ConcM.liftMem x : ConcM Tgt α) Q G m d := by
  refine hF.wp_holdPartsR (Qp := fun _ r => r = L.part (G' t)) (Qh := Qa)
    (g' := fun _ rh => g' rh) hi hc hh (htt.frameL (R := fun r => r = L.part (G' t)))
    (fun r hr hd => ⟨_, _, hd, rfl, rfl, hpa r hr⟩)
    (fun a _ rh _ hq => hR a rh hq) (fun a rp rh hp _ => ?_)
    (fun _ rX m' _ rh _ _ => hU rX m' rh) (fun a m' _ rh hc' ht' _ hq => h a m' rh hc' ht' hq)
    (hret.imp_right fun h => (((FTTotalTriple.frame (R := fun r => r = L.part (G' t)) ⟨htt, h⟩).conseq
      (fun _ => sep_comm) fun _ _ => id).2))
  subst rp
  exact hg' rh

/-- `Fits.wp_holdR` for a protocol without a turn cost, or in partial correctness. -/
theorem Fits.wp_hold (hF : L.Fits K P U ok) {α : Type} {x : MemM α} {G G' : ThreadId → γ}
    {Pa : FAssn} {Qa : α → FAssn} {t : ThreadId} {m : Mem} {d : Nat} {g' : Res → γ}
    {Q : α → (ThreadId → γ) → Mem → Nat → Prop}
    (hi : P.inv G' m) (hc : m.current = t) (hh : L.ph (G' t) = .holds)
    (htt : FTTriple Pa x Qa) (hpa : ∀ r, L.R G' r → Pa r)
    (hR : ∀ a r, Qa a r → L.R (upd G' t (g' r)) r)
    (hg' : ∀ r, L.ph (g' r) = .holds ∧ L.part (g' r) = L.part (G' t) ∧
      L.held (g' r) = r)
    (hU : ∀ rX m' r, L.Inv G' rX m → U G' rX m → joinedB m t = false →
      FStepIn (rsum (L.wordR m) rX).owned m m'
        ((rsum (L.wordR m) rX).shared.inter (rsum (L.part (G' t)) (L.held (G' t))).shared) →
      m'.threads = m.threads →
      L.Inv (upd G' t (g' r)) rX m' → U (upd G' t (g' r)) rX m')
    (h : ∀ a m' r, m'.current = t → m'.threads = m.threads → Qa a r →
      P.inv (upd G' t (g' r)) m' → Q a G m' d)
    (hpart : P.Partial := by
      first
        | exact .inl rfl
        | exact .inr rfl
        | assumption) :
    P.WP t (ConcM.liftMem x : ConcM Tgt α) Q G m d :=
  hF.wp_holdR hi hc hh htt hpa hR hg' hU h (.inl hpart)

/-- `Fits.wp_holdR` with a total thread triple: for every protocol, also one that counts turns
(`WP.liftMem_fownedT`). -/
theorem Fits.wp_holdT (hF : L.Fits K P U ok) {α : Type} {x : MemM α} {G G' : ThreadId → γ}
    {Pa : FAssn} {Qa : α → FAssn} {t : ThreadId} {m : Mem} {d : Nat} {g' : Res → γ}
    {Q : α → (ThreadId → γ) → Mem → Nat → Prop}
    (hi : P.inv G' m) (hc : m.current = t) (hh : L.ph (G' t) = .holds)
    (htt : FTTotalTriple Pa x Qa) (hpa : ∀ r, L.R G' r → Pa r)
    (hR : ∀ a r, Qa a r → L.R (upd G' t (g' r)) r)
    (hg' : ∀ r, L.ph (g' r) = .holds ∧ L.part (g' r) = L.part (G' t) ∧
      L.held (g' r) = r)
    (hU : ∀ rX m' r, L.Inv G' rX m → U G' rX m → joinedB m t = false →
      FStepIn (rsum (L.wordR m) rX).owned m m'
        ((rsum (L.wordR m) rX).shared.inter (rsum (L.part (G' t)) (L.held (G' t))).shared) →
      m'.threads = m.threads →
      L.Inv (upd G' t (g' r)) rX m' → U (upd G' t (g' r)) rX m')
    (h : ∀ a m' r, m'.current = t → m'.threads = m.threads → Qa a r →
      P.inv (upd G' t (g' r)) m' → Q a G m' d) :
    P.WP t (ConcM.liftMem x : ConcM Tgt α) Q G m d :=
  hF.wp_holdR hi hc hh htt.1 hpa hR hg' hU h (.inr htt.2)

end FLock
end Zig
