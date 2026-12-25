import ZigLean.Sep.Sync.RwLockProd
import ZigLean.Sep.Sync.CondWindow
import ZigLean.Sep.Sync.LockRest
import ZigLean.Sep.Thread.Client

/-!
# The reader/writer lock's base in the two-lock product

(ledger #two-lock-product, item (5).) `FRw.fitsM`, `FRw.fitsS` and `FRw.Fits.ofProduct`
(`ZigLean/Sep/Sync/RwLockProd.lean`) build the reader/writer protocol from a client's base `U₀` at
the common rest of the two-lock product. `FRw.Base` is that base for every client and every
reader/writer lock `W`: the lock's part, and the program's own facts `E`.

- `cl`: the program's facts (`FClient.Holds`, `ZigLean/Sep/Thread/Client.lean`): its threads against
  the thread table, and the bytes every thread reads, in the rest. No step of the lock's code
  changes them: it keeps the client parts and the thread table, and its new accesses touch the rest
  only at the bytes it changes (`Lk`: the state word's, the condition's words' and the protected
  resource's), which the read-shared bytes are apart from (`hIo`).
- `winv`: the rwlock's invariant (`fitsM`'s `hsub`).
- `sub`: the semaphore's primitive's rest, the condition's and the semaphore's invariants and the
  condition's words (`fitsS`'s `hsub`).
- `win`: the condition's window with one registered waiter (`FCond.Win1`; `fitsS`'s `win`).
- `shares`: the readers' shares (`FRw.Shares`), which give `Inv.stepIn`'s `hrd`.
- `pin`: the extent of the lock's block (`Res.Pins`), which gives `Inv.stepIn`'s `hcells`
  (`FLock.Inv.cells_pinned`).
- `wt`, `nap`: the places at the semaphore and at the outer mutex go together: only the writer at
  `ww` waits at the semaphore (`Fits.ofProduct`'s `wtw`), and a thread in the semaphore's mutex's
  code or in the semaphore's is `away` from the outer mutex or holds it at `holdsAway` (`fitsS`'s
  `hsleep`: `Base.hsleep`).
- `live`: the rest's owned bytes are live (`Inv.stepIn`'s `hbl`).
- `rdm`, `mal`: where a reader is at the two mutexes, for liveness: not on the outer mutex's lock
  path, and `away` from the outer mutex not `away` from the semaphore's. Another thread may be
  `away` from both: it waits at a futex that is not the lock's.

The obligations of the builders, one theorem each: a stop (`Base.atStop`), a step of either
lock's code (`Base.stableM`, `Base.stableS`), a step on a thread's own part in the outer mutex's
view and in the semaphore's (`Base.stepM`, `Base.stepL`, `FLock.Pair.StepKeeps`; they and the
change of a part at the same memory, `Base.setPart`, are `Base.partStep`), a step of the rwlock's own
code (`Base.wstep`), a step of the semaphore's code (`Base.sstep`: `fitsS`'s `kstep`, from the
assembler `Base.ofStepRest` over the rest the step leaves, `FCond.StepRest`, and `Base.natStep` for
a step in the semaphore's mutex's frame), the relabels around the other lock's code
(`Base.mnap`, `Base.munnap`, `Base.maway`, `Base.munaway`, `Base.lmove`, from `Base.relabel`), and
the writer's take and the last reader's give at the semaphore (`Base.utake`, `Base.upost`, from
`Base.handover`), and liveness (`Base.wlive`, `Base.holdLiveM`; at the semaphore's mutex, which
has no nest, `FLock.holdLive_none`).

`Base.wstep` gets the readers' shares after the step and the stepping thread's place at the outer
mutex from `FRw.Step` (`Shares.step`; ledger #two-lock-product, ninth and tenth obstruction,
decided 2026-11-24).

`Base.fits` puts them together: the reader/writer protocol `FRw.Fits` for every client whose
invariant is the two-lock product at the base.

The writer changes its client part while it holds the resource (`Base.setX`, `Base.inv_setX`), and
the invariant gives the lock's block, the program's threads' fact and the environment of its sync
objects (`Base.inv_blk`, `Base.inv_thr`, `Base.inv_env`).

A read of the program's read-shared bytes is proved once: the base over the read's record
(`Base.read`), the two-lock product at the base over it (`Base.readU`), and the read under the
protocol (`Base.wp_readIo`, from `FLock.Fits.wp_readRest`).
-/

namespace Zig

open FAssn Conc Proto

namespace FRw

variable {γ X Y : Type} {M L : FLock γ} {C : FCond γ} {S : FSem γ Y L C} {W : FRw γ X Y M L C S}

variable (W) in
/-- **The base of a client of the reader/writer lock** at the common rest `rX` of the two-lock
product (module doc); the lock's block has `Sz` bytes of kind `K`. -/
structure Base (E : FClient X) (Sz : Nat) (K : BlockKind) (G : ThreadId → γ) (rX : Res)
    (m : Mem) : Prop where
  /-- The program's own facts (`FClient.Holds`): its threads, and the bytes every thread reads. -/
  cl : E.Holds (W.xs G) rX m
  winv : W.Inv G rX m
  sub : S.prim.Sub G rX m
  win : C.Win1 L G m
  shares : W.Shares G m
  pin : rX.Pins W.st.b Sz K
  /-- Only the writer at `ww` waits at the semaphore (`Fits.ofProduct`'s `wtw`). -/
  wt : ∀ u, S.ph (G u) = .wt → W.ph (G u) = .ww
  /-- A thread in the semaphore's mutex's code (not `out`, `away` or ended) or in the semaphore's
  is `away` from the outer mutex or holds it at `holdsAway` (`fitsS`'s `hsleep`). -/
  nap : ∀ u, (L.ph (G u) ≠ .out ∧ L.ph (G u) ≠ .away ∧ L.ph (G u) ≠ .gone) ∨
      S.place.ph (G u) ≠ (.out, .out) →
    M.ph (G u) = .away ∨ M.ph (G u) = .holdsAway
  /-- The rest's bytes are live (`Inv.stepIn`'s `hbl`; a step of the condition's code carries
  no lock invariant to read it from, `FPrim.ofWords`). -/
  live : ∀ l, rX.owned l ≠ none → m.heap l ≠ none
  /-- A reader (at `rd` or `rp`) is not on the outer mutex's lock path: it would sleep there
  behind the writer that waits for it (`wlive`). The rwlock's code enters the outer mutex only at
  `out` and `wi` (`FRw.prim`'s `enter`). -/
  rdm : ∀ u, (W.ph (G u)).isRd = true ∨ (W.ph (G u)).isRp = true →
    M.ph (G u) ≠ .spin ∧ M.ph (G u) ≠ .wait
  /-- A reader (at `rd` or `rp`) `away` from the outer mutex (the last reader around its post) is
  not `away` from the semaphore's mutex: asleep, it waits at the semaphore's mutex (`wlive`). A
  thread that is no reader may be `away` from both: it waits at a futex that is not the lock's
  (each mutex's queue asks it of such a waiter, `LockWord.Queue`). -/
  mal : ∀ u, (W.ph (G u)).isRd = true ∨ (W.ph (G u)).isRp = true →
    M.ph (G u) = .away → L.ph (G u) ≠ .away ∧ L.ph (G u) ≠ .holdsAway

variable (W) in
/-- **The bytes of the rest that the rwlock's code changes**: the state word's, the condition's
words' and the protected resource's. A client's read-shared bytes are none of them
(`Base.wstep`'s and `Base.sstep`'s `hIo`). -/
def Lk (l : Zig.Loc) : Prop :=
  W.st.In l ∨ C.S.In l ∨ C.Ep.In l ∨ ∃ xs r, W.R xs r ∧ r.heap l ≠ none

theorem Lk.ofC {l : Zig.Loc} (h : C.S.In l ∨ C.Ep.In l) : W.Lk l :=
  h.elim (fun h => .inr (.inl h)) fun h => .inr (.inr (.inl h))

namespace Base

variable {E : FClient X} {Sz : Nat} {K : BlockKind} {G : ThreadId → γ} {rX : Res} {m : Mem}

/-- The program's facts at ghost values with the same client parts. -/
theorem cl_of {G' : ThreadId → γ} {rX' : Res} {m' : Mem} (hx : ∀ u, W.x (G' u) = W.x (G u))
    (h : E.Holds (W.xs G) rX' m') : E.Holds (W.xs G') rX' m' := by
  rw [show W.xs G' = W.xs G from funext hx]; exact h

/-- **A thread out of the semaphore's mutex's code that is no writer at `ww` is out of the
semaphore's and the condition's code**: only the writer at `ww` is at `wt` (`wt`), a thread at
`pst` holds the mutex (`FSem.Inv.pst`), and out of the semaphore's code it is out of the
condition's (`FSem.Inv.c_out`). -/
theorem sout {u : ThreadId} (hu : W.Base E Sz K G rX m) (hl : L.ph (G u) = .out)
    (hw : W.ph (G u) ≠ .ww) : S.place.ph (G u) = (.out, .out) := by
  obtain ⟨⟨hC, -⟩, hS⟩ := hu.sub
  have hs : S.ph (G u) = .out := by
    cases e : S.ph (G u) with
    | out => rfl
    | wt => exact absurd (hu.wt u e) hw
    | pst h c =>
      have := hS.pst u (by rw [e]; rfl)
      rw [hl] at this; cases this
  exact Prod.ext (hS.c_out hC hs) hs

/-- A thread out of the outer mutex's code, or holding it awake, is out of the semaphore's and the
condition's code (`nap`). -/
theorem sout_of_m {u : ThreadId} (hu : W.Base E Sz K G rX m)
    (hm : M.ph (G u) = .out ∨ M.ph (G u) = .holds) : S.place.ph (G u) = (.out, .out) :=
  Classical.byContradiction fun h => by
    rcases hu.nap u (.inr h) with e | e <;> rcases hm with e' | e' <;> rw [e] at e' <;> cases e'

/-- **A stop keeps the base** (`fitsM`'s and `fitsS`'s `atStop`): no part of it reads the current
thread. -/
theorem atStop (hu : W.Base E Sz K G rX m) (t : ThreadId) :
    W.Base E Sz K G rX { m with current := t } := by
  obtain ⟨⟨hC, hW⟩, hS⟩ := hu.sub
  have hcl : ∀ u : Nat, VClock.le (m.clocks[u]!) (m.clocks[u]!) = true :=
    fun _ => VClock.le_refl _
  exact {
    cl := hu.cl.same rfl hcl rfl
    winv := hu.winv.queue t m.waiters m.woken
    sub := ⟨⟨hC.stay (m' := { m with current := t }) rfl rfl rfl rfl rfl (fun _ hw _ => hw)
        (fun _ _ h => h) (Nat.le_refl _) hcl,
      fun Wd hWd => by
        obtain ⟨hok, rY, e, hY⟩ := hW Wd hWd
        exact ⟨(hok.fields_native (m' := { m with current := t }) rfl rfl rfl rfl hcl).1, rY, e,
          hY⟩⟩,
      hS.mono (m' := { m with current := t }) (fun _ => rfl) (fun _ => rfl) rfl hS.pst
        (fun _ h => .inl h) hcl (fun _ h => h) rfl (fun _ h => h) (fun _ h => .inl h) rfl rfl⟩
    win := hu.win.keep (fun _ => rfl) rfl rfl hu.win.ehb
    shares := hu.shares
    pin := hu.pin
    wt := hu.wt
    nap := hu.nap
    live := hu.live
    rdm := hu.rdm
    mal := hu.mal }

/-- **A step of the outer mutex's code keeps the base** (`fitsM`'s `stable`): `t` runs it at a
calm place of the rwlock, out of the semaphore's code. The rwlock's invariant stays
(`Inv.otherStep`: `t` holds no writing bit at a calm place), the semaphore's primitive's rest
stays (`FSem.Sub.otherLock`), the window stays (the condition's writes stay, and every epoch write
still happened before the semaphore's mutex's holder), and the parts stay (`FLock.part_set`). The
outer mutex's place is none of the rwlock's or the semaphore's (`hpm`). -/
theorem stableM {t : ThreadId} {p : LPh} {h rL rH : Res} {m' : Mem} (hu : W.Base E Sz K G rX m)
    (hM : M.Inv G (rsum (FLock.side L m rL rH) rX) m) (hk : L.Keeps G m rL rH rX)
    (hs : M.Step t m m') (hn : (M.ph (G t)).next p = true)
    (hen : M.ph (G t) = .out → W.prim.enter (W.place.ph (G t))) (hla : L.ph (G t) = .away)
    (hcalm : W.prim.calm (W.place.ph (G t)))
    (hpm : ∀ g q h, W.place.ph (M.set g q h) = W.place.ph g) :
    W.Base E Sz K (upd G t (M.set (G t) p h)) rX m' := by
  obtain ⟨⟨hC, hW⟩, hS⟩ := hu.sub
  have hup : ∀ {α : Type} (f : γ → α), (∀ g, f (M.set g p h) = f g) →
      ∀ u, f (upd G t (M.set (G t) p h) u) = f (G u) := fun f hf u => by
    have := congrFun (upd_map f G t (hf (G t))) u
    rwa [upd_same] at this
  have hwph := hup W.ph fun g => congrArg Prod.fst (hpm g p h)
  have hcph := hup C.ph fun g => congrArg (fun q => q.2.1) (hpm g p h)
  have hlph := hup L.ph fun g => W.pair.ph_ab g p h
  have hapL : L.ApartL M.toLockWord := W.pair.apart.symm
  have hS' := ((hW C.S (.inl rfl)).1.lockStep hs (c_apart W _ (.inl rfl)).2).2
  have hE' := ((hW C.Ep (.inr rfl)).1.lockStep hs (c_apart W _ (.inr rfl)).2).2
  have hnw : (W.ph (G t)).isW = false := by
    have hc : W.ph (G t) = .out ∨ W.ph (G t) = .wi ∨ (W.ph (G t)).isRd = true := hcalm.1
    cases e' : W.ph (G t) <;> rw [e'] at hc <;> first | rfl | simp [RwPh.isRd] at hc
  have hpv : S.cnt (upd G t (M.set (G t) p h)) = S.cnt G := cnt_congr hwph
  have := S.hasWord
  exact {
    cl := cl_of (hup W.x fun g => W.x_m g p h)
      (hu.cl.lstep hs fun l hl => hM.notIn_side l (Res.owned_of_heap hl))
    winv := Inv.otherStep hM hu.winv hs (st_apart W).2 hwph (hup W.x fun g => W.x_m g p h)
      (fun u hg => by
        by_cases e : u = t
        · rw [e]; exact LPh.ne_gone_of_next hn
        · rwa [upd_ne _ _ e] at hg)
      (fun u hw => by
        by_cases e : u = t
        · rw [e, hnw] at hw; cases hw
        · rw [upd_ne _ _ e]; exact hu.winv.wm u hw)
    sub := FSem.Sub.otherLock hu.sub (fun Wd hWd => (c_apart W Wd hWd).2) hapL hk.facts.w.blk
      (ep_key_ne W m) hcalm.2 ((congrArg Prod.snd (hpm (G t) p h)).trans hcalm.2)
      (W.pair.ph_ab _ _ _) hpv hs
    win := hu.win.keep hcph hS' hE' (hu.win.ehb.step
      (fun _ hc => hc.mono (fun u hh => .inl (by rw [hlph u]; exact hh)) hs.clocks
        (fun _ hb => LockWord.Before.otherStep hs hapL hb) hs.threads
        fun u hg => by rwa [hlph u] at hg)
      (.inl hE'))
    shares := hu.shares.congr hwph
      (fun v hv => by rwa [LockWord.joinedB_congr hs.threads] at hv)
      fun v l => by rw [hup M.part fun g => M.part_set g p h]
    pin := hu.pin
    wt := fun u hq => by
      rw [hwph u]
      exact hu.wt u (by rwa [hup S.ph (fun g => congrArg (fun q => q.2.2) (hpm g p h)) u] at hq)
    nap := fun u hq => by
      rw [hlph u, hup S.place.ph (fun g => congrArg Prod.snd (hpm g p h)) u] at hq
      by_cases e : u = t
      · rw [e] at hq
        rcases hq with ⟨-, hq, -⟩ | hq
        · exact absurd hla hq
        · exact absurd hcalm.2 hq
      · rw [upd_ne _ _ e]; exact hu.nap u hq
    live := fun l hl => by
      rw [hs.heap (hM.notIn_side l hl)]; exact hu.live l hl
    rdm := fun u hr => by
      rw [hwph u] at hr
      by_cases e : u = t
      · rw [e, upd_self, M.ph_set]
        rw [e] at hr
        have h0 := hu.rdm t hr
        have hne : M.ph (G t) ≠ .out := fun ho => by
          rcases hen ho with h | h <;> rw [show (W.place.ph (G t)).1 = W.ph (G t) from rfl] at h <;>
            rw [h] at hr <;> rcases hr with hr | hr <;> cases hr
        revert hn h0 hne
        cases M.ph (G t) <;> cases p <;> simp [LPh.next]
      · rw [upd_ne _ _ e]; exact hu.rdm u hr
    mal := fun u hr ha => by
      rw [hlph u]
      by_cases e : u = t
      · rw [e, upd_self, M.ph_set] at ha
        rw [ha] at hn
        cases hm : M.ph (G t) <;> rw [hm] at hn <;> cases hn
      · rw [upd_ne _ _ e] at ha; exact hu.mal u (by rwa [hwph u] at hr) ha }

/-- **A step of the semaphore's mutex's code keeps the base** (`fitsS`'s `stable`): `t` runs it
out of the condition's busy code and out of the semaphore's `pst` (the client's `okS`: `hb`,
`hst`). The rwlock's invariant stays (`Inv.otherStep`), the condition's and the semaphore's by
their own lock steps (`FCond.Inv.lstep`, `FSem.Inv.lstep`; the condition's words are apart from
the mutex's, `c_apart`, `FSem.ep_key_ne`), the window by `FLock.WordHB.lstep`, and the parts
stay. The mutex's place is none of the semaphore's (`hpl`). -/
theorem stableS {t : ThreadId} {p : LPh} {h s : Res} {m' : Mem} (hu : W.Base E Sz K G rX m)
    (hL : L.Inv G (rsum s rX) m) (hs : L.Step t m m') (hn : (L.ph (G t)).next p = true)
    (hrel : L.ph (G t) = .holds → p ≠ .holds → L.Before m' (m.clocks[t]!))
    (hb : (C.ph (G t)).busy = false) (hst : S.ph (G t) = .out ∨ S.ph (G t) = .wt)
    (hma : M.ph (G t) = .away ∨ M.ph (G t) = .holdsAway)
    (hpl : ∀ g q h, S.place.ph (L.set g q h) = S.place.ph g) :
    W.Base E Sz K (upd G t (L.set (G t) p h)) rX m' := by
  obtain ⟨⟨hC, hW⟩, hS⟩ := hu.sub
  have hg := LPh.ne_gone_of_next hn
  have hz := LPh.ne_holdsAway_of_next hn
  have cph : ∀ g q h, C.ph (L.set g q h) = C.ph g := fun g q h => congrArg Prod.fst (hpl g q h)
  have sph : ∀ g q h, S.ph (L.set g q h) = S.ph g := fun g q h => congrArg Prod.snd (hpl g q h)
  have hup : ∀ {α : Type} (f : γ → α), (∀ g, f (L.set g p h) = f g) →
      ∀ u, f (upd G t (L.set (G t) p h) u) = f (G u) := fun f hf u => by
    have := congrFun (upd_map f G t (hf (G t))) u
    rwa [upd_same] at this
  have hwph := hup W.ph fun g => W.ph_l g p h
  have hmph := hup M.ph fun g => W.pair.ph_ba g p h
  have hap := c_apart W
  have hwS := (hW C.S (.inl rfl)).1
  have hwE := (hW C.Ep (.inr rfl)).1
  have hstp : (S.ph (G t)).isPst = false := by rcases hst with e | e <;> rw [e] <;> rfl
  exact {
    cl := cl_of (hup W.x fun g => W.x_l g p h)
      (hu.cl.lstep hs fun l hl => hL.notIn_side l (Res.owned_of_heap hl))
    winv := Inv.otherStep hL hu.winv hs (st_apart W).1 hwph (hup W.x fun g => W.x_l g p h)
      (fun u hg => by rwa [hmph u] at hg) (fun u hw => by rw [hmph u]; exact hu.winv.wm u hw)
    sub := ⟨⟨hC.lstep hwS hwE (hap _ (.inl rfl)).1 (hap _ (.inr rfl)).1 (S.ep_key_ne m) hb
        (LPh.ne_away_of_next hn) cph hs,
      fun Wd hWd => by
        obtain ⟨hok, rY, e, hY⟩ := hW Wd hWd
        have hcl : Wd.cellsR m' = Wd.cellsR m :=
          cellsAt_congr fun l hl => hs.heap ((hap Wd hWd).1.not_in hl)
        exact ⟨(hok.lockStep hs (hap Wd hWd).1).1.anti (FCond.Live.of_upd fun _ _ => hg), rY,
          by rw [hcl]; exact e, hY⟩⟩,
      hS.lstep hwS (hap _ (.inl rfl)).1 cph sph hstp hg hz hs hrel⟩
    win := hu.win.keep (hup C.ph fun g => cph g p h) (hwS.lockStep hs (hap _ (.inl rfl)).1).2
      (hwE.lockStep hs (hap _ (.inr rfl)).1).2
      (hu.win.ehb.lstep hwE (hap _ (.inr rfl)).1 hg hz hs hrel)
    shares := hu.shares.congr hwph
      (fun v hv => by rwa [LockWord.joinedB_congr hs.threads] at hv)
      fun v l => by
        rw [hup M.part fun g => by rw [W.pair.part, L.part_set, ← W.pair.part]]
    pin := hu.pin
    wt := fun u hq => by
      rw [hwph u]; exact hu.wt u (by rwa [hup S.ph (fun g => sph g p h) u] at hq)
    nap := fun u hq => by
      rw [hmph u]
      by_cases e : u = t
      · rw [e]; exact hma
      · rw [upd_ne _ _ e] at hq; exact hu.nap u hq
    live := fun l hl => by
      rw [hs.heap (hL.notIn_side l hl)]; exact hu.live l hl
    rdm := fun u hr => by rw [hmph u]; exact hu.rdm u (by rwa [hwph u] at hr)
    mal := fun u hr ha => by
      rw [hmph u] at ha
      by_cases e : u = t
      · rw [e, upd_self, L.ph_set]
        revert hn
        cases L.ph (G t) <;> cases p <;> simp [LPh.next]
      · rw [upd_ne _ _ e]; exact hu.mal u (by rwa [hwph u] at hr) ha }

/-- A byte of the condition's words has its cell in the common rest (`sub`). -/
theorem cellX (hu : W.Base E Sz K G rX m) {V : Word 32 4} (hV : V = C.S ∨ V = C.Ep) {l : Zig.Loc}
    (hl : V.In l) {c : Cell} (hc : m.heap l = some c) : rX.heap l = some ⟨c, none⟩ := by
  obtain ⟨⟨-, hW⟩, -⟩ := hu.sub
  obtain ⟨-, rY, e, -⟩ := hW V hV
  rw [e]
  show ((cellsAt V.In m).heap l).or (rY.heap l) = _
  rw [cellsAt_of hl, hc]; rfl

/-- A byte of the state word has its cell in the common rest (`winv`). -/
theorem stCell (hu : W.Base E Sz K G rX m) {l : Zig.Loc} (hl : W.st.In l) {c : Cell}
    (hc : m.heap l = some c) : rX.heap l = some ⟨c, none⟩ := by
  obtain ⟨rF, rO, e, -⟩ := hu.winv.rest
  rw [e]
  show ((cellsAt W.st.In m).heap l).or _ = _
  rw [cellsAt_of hl, hc]; rfl

/-- **A byte of the lock's block that the rest holds with its cell before and after a step keeps
it** (`FLock.Inv.cell_pinned` by the pin, in either mutex's view `A`): the view's rest is a side
`sB` apart from the common rest, which keeps its ghost state over the step (`hgh`). -/
theorem pinCell {A : FLock γ} {G' : ThreadId → γ} {sB rX' : Res} {m' : Mem}
    (hu : W.Base E Sz K G rX m) (hd : ∀ l, rX.heap l ≠ none → sB.heap l = none)
    (hA : A.Inv G (rsum sB rX) m) (hA' : A.Inv G' (rsum sB rX') m') (hgh : rX'.gh = rX.gh)
    {l : Zig.Loc} {c : Cell} (hb : l.1 = W.st.b) (hc : m.heap l = some c)
    (hr : rX.heap l = some ⟨c, none⟩) (hr' : rX'.heap l = rX.heap l) : m'.heap l = m.heap l := by
  obtain ⟨b, x⟩ := l
  obtain rfl : b = W.st.b := hb
  refine hA.cell_pinned hA' (Res.Pins.right hu.pin) (Res.Pins.right (hu.pin.of_gh hgh)) hc ?_
  have e1 := hd (W.st.b, x) (by rw [hr]; nofun)
  show (sB.heap (W.st.b, x)).or (rX'.heap (W.st.b, x)) = some ⟨c, none⟩
  rw [e1, hr', hr]; rfl

/-- **A step on `t`'s own part keeps the base** (`stepM`, `stepL`, and `Base.setPart` at the same
memory; the two locks have one part, `FLock.Pair.setPart`): the memory steps in a frame `hF` that
has the common rest's bytes and reads none of its cells (`hXo`, `hRn`), a step that may read a
byte of a reader's heap is a reader's (`hrd`, from `Shares.hrd`), the bytes of the lock's block
that the rest holds keep their cells (`hpin`, from `pinCell`), the semaphore's mutex keeps its
word's releases and its key (`hbef`, `hkL`), the rest's bytes stay live (`hlv`), and the readers'
shares hold after the step (`hshr`: `Shares.keep` in the outer mutex's view, so a reader's part
keeps its share of the readers' heap, and a thread that is no reader gets none). The places and
the client parts stay (the part is no place, `hpl`), so the rwlock's invariant stays
(`Inv.stepIn`), the condition's words keep their cells and so their writes (`Word.hist_fstep`),
the condition's and the semaphore's invariants stay (`FCond.Inv.other`, `FSem.Inv.fstepOut`), and
so does the window (`Win1.keep`). -/
theorem partStep {t : ThreadId} {r : Res} {hF hR : Heap} {m' : Mem} (hu : W.Base E Sz K G rX m)
    (hs : FStepIn hF m m' hR) (hXo : ∀ l, rX.owned l ≠ none → hF l ≠ none)
    (hRn : ∀ l, rX.heap l ≠ none → hR l = none)
    (hrd : ∀ u q H l, W.ph (G u) = .rd q H → H l ≠ none → hR l ≠ none →
      (W.ph (G m.current)).isRd = true)
    (hpin : ∀ l c, l.1 = W.st.b → m.heap l = some c → rX.heap l = some ⟨c, none⟩ →
      m'.heap l = m.heap l)
    (hbef : ∀ c, L.Before m c → L.Before m' c) (hkL : L.key m' = L.key m)
    (hlv : ∀ l, rX.owned l ≠ none → m'.heap l ≠ none)
    (hshr : W.Shares (upd G t (M.setPart (G t) r)) m')
    (hpl : ∀ g r, W.place.ph (M.setPart g r) = W.place.ph g) :
    W.Base E Sz K (upd G t (M.setPart (G t) r)) rX m' := by
  obtain ⟨⟨hC, hW⟩, hS⟩ := hu.sub
  have wph : ∀ g, W.ph (M.setPart g r) = W.ph g := fun g => congrArg Prod.fst (hpl g r)
  have cph : ∀ g, C.ph (M.setPart g r) = C.ph g := fun g =>
    congrArg (fun q => q.2.1) (hpl g r)
  have sph : ∀ g, S.ph (M.setPart g r) = S.ph g := fun g =>
    congrArg (fun q => q.2.2) (hpl g r)
  have lph : ∀ g, L.ph (M.setPart g r) = L.ph g := fun g => by
    rw [W.pair.setPart, L.ph_setPart]
  have hup : ∀ {α : Type} (f : γ → α), (∀ g, f (M.setPart g r) = f g) →
      ∀ u, f (upd G t (M.setPart (G t) r) u) = f (G u) := fun f h u => by
    have := congrFun (upd_map f G t (h (G t))) u
    rwa [upd_same] at this
  have hwph := hup W.ph wph
  have hmph := hup M.ph fun g => M.ph_setPart g r
  have hlph := hup L.ph lph
  -- the bytes of the lock's block in the rest keep their cells
  have hwc : ∀ V : Word 32 4, (V = C.S ∨ V = C.Ep) → ∀ l, V.In l → m'.heap l = m.heap l :=
    fun V hV l hl => by
      obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp ((hW V hV).1.cellIn hl)
      exact hpin l c (hl.1.trans (c_blk W V hV)) hc (hu.cellX hV hl hc)
  have hstc : ∀ l, W.st.In l → m'.heap l = m.heap l := fun l hl => by
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp (hu.winv.ok.cellIn hl)
    exact hpin l c hl.1 hc (hu.stCell hl hc)
  -- the condition's words: the step in the frame of their cells, which it keeps
  have hVs : ∀ V : Word 32 4, (V = C.S ∨ V = C.Ep) → FStepIn (V.cellsR m).owned m m' :=
    fun V hV =>
      have hVx : ∀ l, (V.cellsR m).owned l ≠ none → rX.heap l ≠ none := fun l h => by
        have hl : V.In l := Classical.byContradiction fun hn => h (cellsAt_owned_none hn)
        obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp ((hW V hV).1.cellIn hl)
        rw [hu.cellX hV hl hc]; nofun
      hs.weakenR (fun l h => hXo l (Res.owned_of_heap (hVx l h)))
        fun l h hr => absurd (hRn l (hVx l h)) hr
  have hVF : ∀ V : Word 32 4, (V = C.S ∨ V = C.Ep) → ∀ l, V.In l → (V.cellsR m).owned l ≠ none :=
    fun V hV l hl => Res.owned_of_heap (cellsAt_some hl ((hW V hV).1.cellIn hl))
  have hVn : ∀ V : Word 32 4, (V = C.S ∨ V = C.Ep) → ∀ l, V.In l →
      (m'.heap l).map Cell.norm = (m.heap l).map Cell.norm := fun V hV l hl => by
    rw [hwc V hV l hl]
  have hhist : ∀ V : Word 32 4, (V = C.S ∨ V = C.Ep) → V.hist m' = V.hist m := fun V hV =>
    Word.hist_fstep (hW V hV).1 (hVs V hV) (hVF V hV) (hVn V hV)
  have hS' := hhist C.S (.inl rfl)
  have hE' := hhist C.Ep (.inr rfl)
  have hpv : S.cnt (upd G t (M.setPart (G t) r)) = S.cnt G := cnt_congr hwph
  exact {
    cl := cl_of (hup W.x fun g => W.x_part g r)
      (hu.cl.fstep (Lk := fun _ => False) (fun _ _ _ h => h.elim) hs
        (fun l hl _ => ⟨hXo l (Res.owned_of_heap hl), hRn l hl⟩) (fun _ _ _ h => h)
        fun _ h => h)
    winv := hu.winv.stepIn hs hXo hu.live hstc hRn hrd hwph (hup W.x fun g => W.x_part g r)
      (fun u h => by rwa [hmph u] at h) (fun u h => by rw [hmph u]; exact hu.winv.wm u h)
    sub := ⟨⟨hC.other (t := t) (g' := M.setPart (G t) r) (cph _) (fun _ => lph _)
        (fun _ h => by rw [lph]; exact h)
        (by rw [S.sx_iff, S.sx_iff, sph]; exact id) hS' hE'
        ((hW C.Ep (.inr rfl)).1.key_of_addrs hs.addrs) hkL (by rw [hs.waiters])
        (fun w hw _ => .inl (hs.waiters ▸ hw)) (fun _ _ _ hw => by rw [hs.woken]; exact hw)
        (Nat.le_of_eq (by rw [hs.threads])) hs.clock,
      fun V hV => by
        obtain ⟨hok, rY, e, hY⟩ := hW V hV
        have hcl : V.cellsR m' = V.cellsR m := cellsAt_congr (hwc V hV)
        exact ⟨(hok.fstep (hVs V hV) (hVF V hV) (hVn V hV)).anti
          (FCond.Live.of_upd (.congr (cph _) (lph _))), rY, by rw [hcl]; exact e, hY⟩⟩,
      hS.fstepOut hs (sph _) (cph _) (lph _) hpv hbef hkL hS'⟩
    win := hu.win.keep (hup C.ph cph) hS' hE' (hu.win.ehb.step
      (fun _ hc => hc.mono (fun u h => .inl (by rw [hlph u]; exact h)) hs.clock hbef hs.threads
        fun u h => by rwa [hlph u] at h)
      (.inl hE'))
    shares := hshr
    pin := hu.pin
    wt := fun u hq => by rw [hwph u]; exact hu.wt u (by rwa [hup S.ph sph u] at hq)
    nap := fun u hq => by
      rw [hmph u]
      rw [hlph u, hup S.place.ph (fun g => congrArg Prod.snd (hpl g r)) u] at hq
      exact hu.nap u hq
    live := hlv
    rdm := fun u hr => by rw [hmph u]; exact hu.rdm u (by rwa [hwph u] at hr)
    mal := fun u hr ha => by
      rw [hlph u]; exact hu.mal u (by rwa [hwph u] at hr) (by rwa [hmph u] at ha) }

/-- **A change of `t`'s part at the same memory keeps the base** (`Base.partStep` without a
step): the readers' shares are kept by counting, given the outer mutex's invariant before and
after the change at rests with the common rest beside the semaphore's mutex's side (`s`, `s'`: the
same shares). The part is no place (`hpl`). -/
theorem setPart {t : ThreadId} {r s s' : Res} (hu : W.Base E Sz K G rX m)
    (hM : M.Inv G (rsum s rX) m)
    (hM' : M.Inv (upd G t (M.setPart (G t) r)) (rsum s' rX) m)
    (hs : ∀ l, s'.gh.share l = s.gh.share l) (ht : t < m.threads.size)
    (hpl : ∀ g r, W.place.ph (M.setPart g r) = W.place.ph g) :
    W.Base E Sz K (upd G t (M.setPart (G t) r)) rX m :=
  hu.partStep (FStepIn.refl m rX.owned (hR := Heap.empty)) (fun _ h => h) (fun _ _ => rfl)
    (fun _ _ _ _ _ _ h => absurd rfl h) (fun _ _ _ _ _ => rfl) (fun _ h => h) rfl hu.live
    (hu.shares.keep hM hM'
      (fun l => by
        show (s'.gh.share l).add (rX.gh.share l) = (s.gh.share l).add (rX.gh.share l)
        rw [hs l])
      (fun u q H l c hq hl => SCell.pos_add' _ (hu.winv.rest_share hq hl)) rfl
      ht (fun u e => upd_ne _ _ e) (by rw [upd_self]; exact congrArg Prod.fst (hpl _ _))) hpl

/-- **A thread out of every code stays so at another part**: the part is no place (`hpl`) and
neither mutex reads it (`FLock.ph_setPart`, `held_setPart`; one part, `FLock.Pair.setPart`). -/
theorem out_setPart (hpl : ∀ g r, W.place.ph (M.setPart g r) = W.place.ph g) {g : γ}
    (h : W.Out g) (r : Res) : W.Out (M.setPart g r) := by
  obtain ⟨hw, hm, hmh, hl, hlh, hc, hs⟩ := h
  have wph : W.ph (M.setPart g r) = W.ph g := congrArg Prod.fst (hpl g r)
  have cph : C.ph (M.setPart g r) = C.ph g := congrArg (fun q => q.2.1) (hpl g r)
  have sph : S.ph (M.setPart g r) = S.ph g := congrArg (fun q => q.2.2) (hpl g r)
  exact ⟨wph.trans hw, by rw [M.ph_setPart]; exact hm, by rw [M.held_setPart]; exact hmh,
    by rw [W.pair.setPart, L.ph_setPart]; exact hl,
    by rw [W.pair.setPart, L.held_setPart]; exact hlh, cph.trans hc, sph.trans hs⟩

/-- **A waiter of the condition is `away` from the outer mutex or holds it at `holdsAway`**
(`fitsS`'s `hsleep`; `nap`), with the epoch in the outer mutex's nest (`hnE`, the lock's). -/
theorem hsleep (hnE : M.nest C.Ep.ptr) {t : ThreadId} (hu : W.Base E Sz K G rX m)
    (hw : (C.ph (G t)).waits = true) :
    M.ph (G t) = .away ∨ (M.ph (G t) = .holdsAway ∧ M.nest C.Ep.ptr) :=
  (hu.nap t (.inr fun e => by
    have hc : C.ph (G t) = .out := congrArg Prod.fst e
    rw [hc] at hw; cases hw)).imp id fun h => ⟨h, hnE⟩

/-- **A step of the rwlock's own code keeps the base** (`fitsM`'s `kstep`). The readers' shares
stay by `Shares.step`. The rwlock's invariant after the step is `fitsM`'s; the semaphore's
primitive's rest stays (`semSub_step`); the condition's writes stay in the step's frame
(`Step.frame`), so the window stays; the free resource claims no extent (`FreeRes.extent`), so
the pin stays in the rest of the rest; and the stepping thread is out of the semaphore's code,
with its places at both mutexes kept. -/
theorem wstep {t : ThreadId} {G' : ThreadId → γ} {rS rS' sB rX' rY rY' : Res} {m' : Mem}
    {P : ThreadId → LPh} (hu : W.Base E Sz K G rX m) (hs : W.Step t G rS m G' rS' m')
    (hS' : rS' = rsum sB rX') (hLw : L.WInv P m) (hI' : W.Inv G' rX' m')
    (he : rX = rsum (W.st.cellsR m) rY) (he' : rX' = rsum (W.st.cellsR m') rY')
    (hmv : W.Moves G m rY G' m' rY')
    (hRoff : ∀ xs r l, W.R xs r → (C.S.In l ∨ C.Ep.In l) → r.heap l = none)
    (hIo : ∀ r l, E.Io r → W.Lk l → r.heap l = none) :
    W.Base E Sz K G' rX' m' := by
  have hsh : W.Shares G' m' := hu.shares.step hs
  obtain ⟨⟨-, hW⟩, -⟩ := hu.sub
  have hsub' := semSub_step hs hu.sub hLw hRoff he he' hmv
  have hM' : M.Inv G' (rsum sB rX') m' := hS' ▸ hs.2.2.1
  obtain ⟨hF, hfs, hFm⟩ := hs.frame
  obtain ⟨-, -, -, -, -, -, hoth, hxs, hmph, -, hlph, -, hspe, hsp, hmt, -, -, -⟩ := hs
  obtain ⟨-, rF, rF', rO, rfl, rfl, ⟨-, -, hFR⟩, ⟨-, -, hFR'⟩⟩ := hmv
  subst he he'
  have hap := st_c_apart W
  have hhist : ∀ Wd : Word 32 4, (Wd = C.S ∨ Wd = C.Ep) → Wd.hist m' = Wd.hist m :=
    fun Wd hWd => Word.hist_fstep (hW Wd hWd).1 hfs
      (fun l hl => by rw [(hFm l (hap Wd hWd l hl)).1]; exact (hW Wd hWd).1.cellIn hl)
      (fun l hl => by rw [(hFm l (hap Wd hWd l hl)).2])
  have hup : ∀ {α : Type} (f : γ → α), f (G' t) = f (G t) → ∀ u, f (G' u) = f (G u) :=
    fun f hf u => by
      by_cases e : u = t
      · rw [e, hf]
      · rw [hoth u e]
  have hlph' := hup L.ph hlph
  have hmph' := hup M.ph hmph
  have hspl := hup S.place.ph hspe
  have hbef := hLw.before_fstep hfs fun x h1 h2 => by
    rw [(hFm _ fun h => (st_apart W).1.not_in h ⟨rfl, h1, h2, ‹_›⟩).1]; exact hLw.blk.cell h1 h2
  have hx : ∀ {m : Mem} {rF : Res} {G : ThreadId → γ}, W.FreeRes G m rF →
      (rsum (W.st.cellsR m) (rsum rF rO)).gh.extent W.st.b = rO.gh.extent W.st.b :=
    fun {_ rF _} hf => by
      show ECell.unit.add ((rF.gh.extent _).add (rO.gh.extent _)) = _
      rw [hf.extent, ECell.unit_add, ECell.unit_add]
  -- a byte out of `Lk`: the rest of the rest's, before and after the step
  have hrO : ∀ l, ¬ W.Lk l → ∀ {m : Mem} {rF : Res} {G : ThreadId → γ}, W.FreeRes G m rF →
      (rsum (W.st.cellsR m) (rsum rF rO)).heap l = rO.heap l :=
    fun l hk {_ rF _} hf => by
      show ((cellsAt W.st.In _).heap l).or ((rF.heap l).or (rO.heap l)) = _
      rw [cellsAt_none fun h => hk (.inl h), hf.heap_none fun xs r hR =>
        Classical.byContradiction fun hn => hk (.inr (.inr (.inr ⟨xs, r, hR, hn⟩)))]
      rfl
  exact {
    cl := cl_of hxs (hu.cl.fstep hIo hfs
      (fun l hl hk => ⟨by
        rw [(hFm l fun h => hk (.inl h)).1]; exact hu.live l (Res.owned_of_heap hl), rfl⟩)
      (fun l fc hk hh => by rw [hrO l hk hFR']; rwa [hrO l hk hFR] at hh)
      (by
        show Know.Sub (Know.none.union (rF.know.union rO.know))
          (Know.none.union (rF'.know.union rO.know))
        rw [hFR.know, hFR'.know]; exact fun _ h => h))
    winv := hI'
    sub := hsub'
    win := hu.win.keep (fun u => congrArg Prod.fst (hspl u)) (hhist _ (.inl rfl))
      (hhist _ (.inr rfl))
      (hu.win.ehb.step
        (fun _ hc => hc.mono (fun u hh => .inl (by rw [hlph' u]; exact hh)) hfs.clock hbef
          hfs.threads fun u hg => by rwa [hlph' u] at hg)
        (.inl (hhist _ (.inr rfl))))
    shares := hsh
    pin := by
      have h := hu.pin
      unfold Res.Pins at h ⊢
      rw [hx hFR']; rwa [hx hFR] at h
    wt := fun u hq => by
      by_cases e : u = t
      · have hso : S.ph (G' t) = .out :=
          (congrArg Prod.snd hspe).trans (congrArg Prod.snd hsp)
        rw [e, hso] at hq; cases hq
      · rw [hoth u e] at hq ⊢; exact hu.wt u hq
    nap := fun u hq => by
      rw [hmph' u]
      rw [hlph' u, hspl u] at hq
      exact hu.nap u hq
    live := fun l hl => hM'.rest_live ((Res.owned_sep rfl rfl).mpr (.inr hl))
    rdm := fun u hr => by
      rw [hmph' u]
      by_cases e : u = t
      · rw [e]; rcases hmt with h | h <;> rw [h] <;> exact ⟨nofun, nofun⟩
      · rw [hoth u e] at hr; exact hu.rdm u hr
    mal := fun u hr ha => by
      by_cases e : u = t
      · rw [e] at ha; rcases hmt with h | h <;> rw [hmph, h] at ha <;> cases ha
      · rw [hoth u e] at hr ha ⊢; exact hu.mal u hr ha }

/-! ## The relabels around the other lock's code -/

/-- **A relabel of one thread in the same memory keeps the base**: its places in the rwlock's,
the condition's and the semaphore's code, its client part and its part stay; at the outer mutex
it does not end, and a writer keeps its hold; at the semaphore's mutex its place stays, or moves
between `out` and `away` out of the semaphore's code (`hl`); and its new places keep `nap`. -/
theorem relabel {t : ThreadId} {g' : γ} (hu : W.Base E Sz K G rX m)
    (hwp : W.place.ph g' = W.place.ph (G t)) (hx : W.x g' = W.x (G t))
    (hpart : M.part g' = M.part (G t)) (hgone : M.ph g' ≠ .gone → M.ph (G t) ≠ .gone)
    (hwm : (W.ph (G t)).isW = true → (M.ph g').held = true)
    (hl : L.ph g' = L.ph (G t) ∨ ((L.ph (G t) = .out ∨ L.ph (G t) = .away) ∧
      (L.ph g' = .out ∨ L.ph g' = .away) ∧ S.place.ph (G t) = (.out, .out)))
    (hnap : (L.ph g' ≠ .out ∧ L.ph g' ≠ .away ∧ L.ph g' ≠ .gone) ∨
        S.place.ph (G t) ≠ (.out, .out) →
      M.ph g' = .away ∨ M.ph g' = .holdsAway)
    (hrdm : (W.ph (G t)).isRd = true ∨ (W.ph (G t)).isRp = true →
      M.ph g' ≠ .spin ∧ M.ph g' ≠ .wait)
    (hmal : (W.ph (G t)).isRd = true ∨ (W.ph (G t)).isRp = true →
      M.ph g' = .away → L.ph g' ≠ .away ∧ L.ph g' ≠ .holdsAway) :
    W.Base E Sz K (upd G t g') rX m := by
  obtain ⟨⟨hC, hW⟩, hS⟩ := hu.sub
  have wph : W.ph g' = W.ph (G t) := congrArg Prod.fst hwp
  have spl : S.place.ph g' = S.place.ph (G t) := congrArg Prod.snd hwp
  have cph : C.ph g' = C.ph (G t) := congrArg Prod.fst spl
  have sph : S.ph g' = S.ph (G t) := congrArg Prod.snd spl
  have hup : ∀ {α : Type} (f : γ → α), f g' = f (G t) → ∀ u, f (upd G t g' u) = f (G u) :=
    fun f hf u => by
      by_cases e : u = t
      · rw [e, upd_self, hf]
      · rw [upd_ne _ _ e]
  have hwph := hup W.ph wph
  have hcl : ∀ u : Nat, VClock.le (m.clocks[u]!) (m.clocks[u]!) = true := fun _ => VClock.le_refl _
  have hpv : S.cnt (upd G t g') = S.cnt G := cnt_congr hwph
  have hmgone : ∀ u, M.ph (upd G t g' u) ≠ .gone → M.ph (G u) ≠ .gone := fun u hg => by
    by_cases e : u = t
    · rw [e, upd_self] at hg; rw [e]; exact hgone hg
    · rwa [upd_ne _ _ e] at hg
  -- the semaphore's mutex: `t` keeps its place, or moves between `out` and `away`
  have hheld : ∀ u, (L.ph (G u)).held = true → (L.ph (upd G t g' u)).held = true := fun u hh => by
    by_cases e : u = t
    · rw [e] at hh; rw [e, upd_self]
      rcases hl with e' | ⟨h1, -, -⟩
      · rw [e']; exact hh
      · rcases h1 with h1 | h1 <;> rw [h1] at hh <;> cases hh
    · rwa [upd_ne _ _ e]
  have hlgone : ∀ u, L.ph (upd G t g' u) ≠ .gone → L.ph (G u) ≠ .gone := fun u hg => by
    by_cases e : u = t
    · rw [e, upd_self] at hg; rw [e]
      rcases hl with e' | ⟨h1, -, -⟩
      · rwa [e'] at hg
      · rcases h1 with h1 | h1 <;> rw [h1] <;> exact nofun
    · rwa [upd_ne _ _ e] at hg
  have hbusy : L.ph g' = L.ph (G t) ∨ C.ph (G t) = .out ∧ S.ph (G t) = .out :=
    hl.imp id fun h => ⟨congrArg Prod.fst h.2.2, congrArg Prod.snd h.2.2⟩
  exact {
    cl := cl_of (hup W.x hx) hu.cl
    winv := hu.winv.keep (hu.winv.ok.anti hmgone) rfl rfl rfl hwph (hup W.x hx)
      (fun u hw => by
        by_cases e : u = t
        · rw [e] at hw; rw [e, upd_self]; exact hwm hw
        · rw [upd_ne _ _ e]; exact hu.winv.wm u hw)
      fun _ _ _ _ ho e he hT => by
        rcases ho e he hT with h | h | ⟨hw, hs, u, hu', hcu⟩
        · exact .inl (LockWord.LiveLe.weaken hmgone h)
        · exact .inr (.inl h)
        · exact .inr (.inr ⟨hw, hs, u, by rw [hwph u]; exact hu', hcu⟩)
    sub := ⟨⟨hC.other (t := t) (g' := g') cph
        (fun hb => by
          rcases hbusy with e | ⟨e, -⟩
          · exact e
          · rw [e] at hb; cases hb)
        (fun hr ha => by
          rcases hbusy with e | ⟨e, -⟩
          · rw [e]; exact ha
          · rw [e] at hr; cases hr)
        (by rw [S.sx_iff, S.sx_iff, sph]; exact id) rfl rfl rfl rfl rfl
        (fun w hw _ => .inl hw) (fun _ _ _ h => h) (Nat.le_refl _) hcl,
      fun V hV => (hW V hV).imp_left (·.anti (FCond.Live.of_upd fun h hc =>
        hlgone t (by rw [upd_self]; exact h (cph.trans hc))))⟩,
      hS.mono (G' := upd G t g') (hup S.ph sph) (hup C.ph cph) hpv
        (fun u hp => by
          by_cases e : u = t
          · rw [e] at hp; rw [e, upd_self]
            rcases hbusy with e' | ⟨-, e'⟩
            · rw [e']; exact hS.pst t hp
            · rw [e'] at hp; cases hp
          · rw [upd_ne _ _ e]; exact hS.pst u hp)
        (fun u hh => .inl (hheld u hh)) hcl (fun _ h => h) rfl hlgone (fun w hw => .inl hw) rfl
        rfl⟩
    win := hu.win.keep (hup C.ph cph) rfl rfl (hu.win.ehb.step
      (fun _ hc => hc.mono (fun u hh => .inl (hheld u hh)) hcl (fun _ h => h) rfl hlgone)
      (.inl rfl))
    shares := hu.shares.congr hwph (fun _ hv => hv) fun v l => by rw [hup M.part hpart]
    pin := hu.pin
    wt := fun u hq => by rw [hwph u]; exact hu.wt u (by rwa [hup S.ph sph u] at hq)
    nap := fun u hq => by
      by_cases e : u = t
      · rw [e, upd_self] at hq ⊢; rw [spl] at hq; exact hnap hq
      · rw [upd_ne _ _ e] at hq ⊢; exact hu.nap u hq
    live := hu.live
    rdm := fun u hr => by
      rw [hwph u] at hr
      by_cases e : u = t
      · rw [e, upd_self]; exact hrdm (by rwa [e] at hr)
      · rw [upd_ne _ _ e]; exact hu.rdm u hr
    mal := fun u hr ha => by
      rw [hwph u] at hr
      by_cases e : u = t
      · rw [e, upd_self] at ha ⊢; exact hmal (by rwa [e] at hr) ha
      · rw [upd_ne _ _ e] at ha ⊢; exact hu.mal u hr ha }

/-- **A relabel of one thread's place at the outer mutex keeps the base** (`relabel` at
`M.set g q h`): the thread has not ended, a writer keeps its hold (`hwm`), the new place
keeps `nap` (`hnap`) and is not on the lock path (`hq`), and a reader that goes `away` is not
`away` from the semaphore's mutex (`hal`). -/
theorem relabelM (hpm : ∀ g q h, W.place.ph (M.set g q h) = W.place.ph g) {t : ThreadId} {g : γ}
    {q : LPh} {h : Res} (hu : W.Base E Sz K (upd G t g) rX m) (hgone : M.ph g ≠ .gone)
    (hwm : (W.ph g).isW = true → q.held = true)
    (hnap : (L.ph g ≠ .out ∧ L.ph g ≠ .away ∧ L.ph g ≠ .gone) ∨ S.place.ph g ≠ (.out, .out) →
      q = .away ∨ q = .holdsAway)
    (hq : q ≠ .spin ∧ q ≠ .wait) (hal : (W.ph g).isRd = true ∨ (W.ph g).isRp = true →
      q = .away → L.ph g ≠ .away ∧ L.ph g ≠ .holdsAway) :
    W.Base E Sz K (upd G t (M.set g q h)) rX m := by
  have h' := hu.relabel (t := t) (g' := M.set g q h)
    (by rw [upd_self]; exact hpm _ _ _) (by rw [upd_self]; exact W.x_m _ _ _)
    (by rw [upd_self]; exact M.part_set _ _ _) (fun _ => by rw [upd_self]; exact hgone)
    (fun hw => by rw [upd_self] at hw; rw [M.ph_set]; exact hwm hw)
    (.inl (by rw [upd_self]; exact W.pair.ph_ab _ _ _))
    (fun hq => by rw [upd_self, W.pair.ph_ab] at hq; rw [M.ph_set]; exact hnap hq)
    (fun _ => by rw [M.ph_set]; exact hq)
    (fun hr ha => by
      rw [upd_self] at hr; rw [M.ph_set] at ha; rw [W.pair.ph_ab]; exact hal hr ha)
  rwa [upd_upd] at h'

/-- **The writer naps at the outer mutex** before the semaphore's wait (`Fits.ofProduct`'s
`mnap`). -/
theorem mnap (hpm : ∀ g q h, W.place.ph (M.set g q h) = W.place.ph g) {t : ThreadId} {g : γ}
    (hm : M.ph g = .holds) (hu : W.Base E Sz K (upd G t g) rX m) :
    W.Base E Sz K (upd G t (M.set g .holdsAway (M.held g))) rX m :=
  hu.relabelM hpm (by rw [hm]; exact nofun) (fun _ => rfl) (fun _ => .inr rfl) ⟨nofun, nofun⟩
    nofun

/-- **The writer wakes at the outer mutex** after the semaphore's wait (`Fits.ofProduct`'s
`munnap`): at `wr` out of the semaphore's mutex's code it is out of the semaphore's (`sout`). -/
theorem munnap (hpm : ∀ g q h, W.place.ph (M.set g q h) = W.place.ph g) {t : ThreadId} {g : γ}
    (hw : W.ph g = .wr) (hl : L.ph g = .out) (hm : M.ph g = .holdsAway)
    (hu : W.Base E Sz K (upd G t g) rX m) :
    W.Base E Sz K (upd G t (M.set g .holds (M.held g))) rX m := by
  have hso := hu.sout (u := t) (by rw [upd_self]; exact hl) (by rw [upd_self, hw]; exact nofun)
  rw [upd_self] at hso
  exact hu.relabelM hpm (by rw [hm]; exact nofun) (fun _ => rfl) (fun hq => by
    rcases hq with ⟨hq, -⟩ | hq
    · exact absurd hl hq
    · exact absurd hso hq) ⟨nofun, nofun⟩ nofun

/-- **The last reader goes `away` from the outer mutex** around its post at the semaphore
(`Fits.ofProduct`'s `maway`). -/
theorem maway (hpm : ∀ g q h, W.place.ph (M.set g q h) = W.place.ph g) {t : ThreadId} {g : γ}
    (hm : M.ph g = .out) (hl : L.ph g = .out) (hu : W.Base E Sz K (upd G t g) rX m) :
    W.Base E Sz K (upd G t (M.set g .away rnil)) rX m := by
  have hnw := hu.winv.not_isW (u := t) (by rw [upd_self]; exact .inl hm)
  rw [upd_self] at hnw
  exact hu.relabelM hpm (by rw [hm]; exact nofun) (fun hw => by rw [hnw] at hw; cases hw)
    (fun _ => .inl rfl) ⟨nofun, nofun⟩ fun _ _ => by rw [hl]; exact ⟨nofun, nofun⟩

/-- **The last reader comes back from `away`** at the outer mutex (`Fits.ofProduct`'s
`munaway`): out of the semaphore's mutex's code it is out of the semaphore's (`sout`; it is no
writer at `ww`, which holds the outer mutex). -/
theorem munaway (hpm : ∀ g q h, W.place.ph (M.set g q h) = W.place.ph g) {t : ThreadId} {g : γ}
    (hm : M.ph g = .away) (hl : L.ph g = .out) (hu : W.Base E Sz K (upd G t g) rX m) :
    W.Base E Sz K (upd G t (M.set g .out rnil)) rX m := by
  have hnw := hu.winv.not_isW (u := t) (by rw [upd_self]; exact .inr hm)
  have hso := hu.sout (u := t) (by rw [upd_self]; exact hl)
    (fun e => by rw [e] at hnw; cases hnw)
  rw [upd_self] at hnw hso
  exact hu.relabelM hpm (by rw [hm]; exact nofun) (fun hw => by rw [hnw] at hw; cases hw)
    (fun hq => by
      rcases hq with ⟨hq, -⟩ | hq
      · exact absurd hl hq
      · exact absurd hso hq) ⟨nofun, nofun⟩ nofun

/-- **A relabel between `out` and `away` at the semaphore's mutex** around the outer mutex's
code (`Fits.ofProduct`'s `laway`, `lunaway`): the thread is out of the outer mutex's code or
holds it awake, so it is out of the semaphore's code (`sout_of_m`). -/
theorem lmove (hpl : ∀ g q h, S.place.ph (L.set g q h) = S.place.ph g) {t : ThreadId} {g : γ}
    {q : LPh} (hl : L.ph g = .out ∨ L.ph g = .away) (hq : q = .out ∨ q = .away)
    (hm : M.ph g = .out ∨ M.ph g = .holds) (hu : W.Base E Sz K (upd G t g) rX m) :
    W.Base E Sz K (upd G t (L.set g q rnil)) rX m := by
  have hso := hu.sout_of_m (u := t) (by rw [upd_self]; exact hm)
  have h := hu.relabel (t := t) (g' := L.set g q rnil)
    (by rw [upd_self]; exact Prod.ext (W.ph_l _ _ _) (hpl _ _ _))
    (by rw [upd_self]; exact W.x_l _ _ _)
    (by rw [upd_self, W.pair.part, L.part_set, ← W.pair.part])
    (fun hg => by rw [upd_self]; rwa [W.pair.ph_ba] at hg)
    (fun hw => by
      rw [W.pair.ph_ba]
      have := hu.winv.wm t hw
      rwa [upd_self] at this)
    (.inr ⟨by rw [upd_self]; exact hl, by rw [L.ph_set]; exact hq, hso⟩)
    (fun hn => by
      rcases hn with ⟨h1, h2, -⟩ | hn
      · rw [L.ph_set] at h1 h2
        rcases hq with e | e
        · exact absurd e h1
        · exact absurd e h2
      · exact absurd hso hn)
    (fun hr => by
      rw [W.pair.ph_ba]
      have := hu.rdm t hr
      rwa [upd_self] at this)
    (fun _ ha => by
      rw [W.pair.ph_ba] at ha
      rcases hm with e | e <;> rw [e] at ha <;> cases ha)
  rwa [upd_upd] at h

/-- **The step obligation of the outer mutex's view** (`fitsM`'s `step`; `Base.partStep` at the
same common rest): the step's frame is the outer mutex's word and rest, so it has the common
rest's bytes and the semaphore's mutex's word (in its side `sB`: its releases and its key stay),
and reads only shares of `t`'s part, for the outer mutex holds no share (`mR_share`,
`Shares.hrd`). The pin keeps the cells of the lock's block (`pinCell`), and the readers' shares
are kept by counting (`Shares.keep`) at the same rest. -/
theorem stepM (hpl : ∀ g r, W.place.ph (M.setPart g r) = W.place.ph g) :
    FLock.Pair.StepKeeps M L (W.Base E Sz K) := by
  intro t G sB rL rH rX m m' r hcur hg hsB hk hM ⟨_, hfr, hfs⟩ hM' hu
  replace hfs := hfr.rest hfs
  obtain ⟨ht, hj⟩ := hM.ht_or hg
  have hsBn : ∀ l, rX.heap l ≠ none → sB.heap l = none := fun l h =>
    (hsB.disj hk.side_disj l).resolve_right h
  have hXh : ∀ l, rX.heap l ≠ none → (rsum (M.wordR m) (rsum sB rX)).heap l ≠ none :=
    fun l h e => h (rsum_heap_none.mp (rsum_heap_none.mp e).2).2
  -- the semaphore's mutex's word is in its side, in the step's frame
  have hwL : ∀ x, L.o ≤ x → x < L.o + 4 → (rsum (M.wordR m) (rsum sB rX)).owned (L.b, x) ≠ none :=
    fun x h1 h2 => Res.owned_of_heap fun e => LockWord.wordR_some hk.facts.w.blk
      (L := L.toLockWord) (l := (L.b, x)) ⟨rfl, h1, h2, S.hasWord⟩
      (rsum_heap_none.mp (hsB.heap_none.mp (rsum_heap_none.mp (rsum_heap_none.mp e).2).1)).1
  refine ⟨rX, Res.Sim.refl rX, hu.partStep hfs
    (fun l h => (Res.owned_sep rfl rfl).mpr (.inr ((Res.owned_sep rfl rfl).mpr (.inr h))))
    (fun l h => Heap.inter_none (Res.excl_shared_disj (Res.excl_of_heap (hXh l h))))
    (hu.shares.hrd (rh := M.held (G m.current)) (by rw [hcur]; exact hj)
      (fun l => hM.held_share (mR_share W l) m.current)
      fun l h => by rw [hcur]; exact (Heap.inter_ne.mp h).2)
    (fun _ _ hb hc hr => hu.pinCell hsBn hM hM' rfl hb hc hr rfl)
    (hk.facts.w.before_fstep hfs hwL) (hk.facts.w.key_of_addrs hfs.addrs)
    (fun l h => hM'.rest_live ((Res.owned_sep rfl rfl).mpr (.inr h)))
    (hu.shares.keep hM hM' (fun _ => rfl)
      (fun u q H l c hq hl => SCell.pos_add' _ (hu.winv.rest_share hq hl)) hfs.threads ht
      (fun u e => upd_ne _ _ e) (by rw [upd_self]; exact congrArg Prod.fst (hpl _ _)))
    hpl⟩

/-- **The step obligation of the semaphore's view** (`fitsS`'s `step`; `Base.partStep` at the
same common rest): the step's frame is the semaphore's mutex's word and rest, and it reads only
shares of `t`'s part and what `t` holds of the mutex, which holds no share (`lR_share`,
`Shares.hrd`). The pin keeps the cells of the lock's block (`pinCell`). The outer mutex's
invariant before and after the step is the product's (`FLock.Pair.swap`; the outer mutex stays
kept over the step, `FLock.Pair.Keeps.partStep`), at the common rest beside the semaphore's mutex's
side, which holds no share (`FLock.Keeps.side_share`), so the readers' shares are kept by counting
(`Shares.keep`). -/
theorem stepL (hpl : ∀ g r, W.place.ph (M.setPart g r) = W.place.ph g) :
    FLock.Pair.StepKeeps L M (W.Base E Sz K) := by
  intro t G sB rL rH rX m m' r hcur hg hsB hk hL ⟨_, hfr, hfs⟩ hL' hu
  replace hfs := hfr.rest hfs
  have hRM : ∀ G, (M.R G).Unshared := fun G => by rw [W.mR]; exact FAssn.Unshared.emp
  have hpart : L.setPart (G t) r = M.setPart (G t) r := (W.pair.setPart _ _).symm
  rw [hpart] at hL' ⊢
  obtain ⟨ht, hj⟩ := hL.ht_or hg
  have hsBn : ∀ l, rX.heap l ≠ none → sB.heap l = none := fun l h =>
    (hsB.disj hk.side_disj l).resolve_right h
  have hXh : ∀ l, rX.heap l ≠ none → (rsum (L.wordR m) (rsum sB rX)).heap l ≠ none :=
    fun l h e => h (rsum_heap_none.mp (rsum_heap_none.mp e).2).2
  obtain ⟨rLL, rHL, hMi, hkL⟩ := W.pair.symm.swap (FLock.Pair.inv_side hL hsB) hk
    (FLock.NoGatherHeld.of_R hRM hk.facts)
  obtain ⟨hsB', hk'⟩ := FLock.Pair.Keeps.partStep W.pair.symm hk hsB hfs hL'
    (M.ph_setPart _ _) (M.held_setPart _ _) (fun r' h => (M.R_setPart G t r r').mpr h)
    hk.xdisj hk.xoff
  obtain ⟨rLL', rHL', hMi', hkL'⟩ := W.pair.symm.swap (FLock.Pair.inv_side hL' hsB') hk'
    (FLock.NoGatherHeld.of_R hRM hk'.facts)
  refine ⟨rX, Res.Sim.refl rX, hu.partStep hfs
    (fun l h => (Res.owned_sep rfl rfl).mpr (.inr ((Res.owned_sep rfl rfl).mpr (.inr h))))
    (fun l h => Heap.inter_none (Res.excl_shared_disj (Res.excl_of_heap (hXh l h))))
    (hu.shares.hrd (rh := L.held (G m.current)) (by rw [hcur]; exact hj)
      (fun l => hL.held_share (lR_share W l) m.current)
      fun l h => by rw [hcur, W.pair.part]; exact (Heap.inter_ne.mp h).2)
    (fun _ _ hb hc hr => hu.pinCell hsBn hL hL' rfl hb hc hr rfl)
    (hL.before_fstep hfs.cells) (hL.w.key_of_addrs hfs.addrs)
    (fun l h => hL'.rest_live ((Res.owned_sep rfl rfl).mpr (.inr h)))
    (hu.shares.keep hMi hMi'
      (fun l => by
        show ((FLock.side L m' rLL' rHL').gh.share l).add (rX.gh.share l) =
          ((FLock.side L m rLL rHL).gh.share l).add (rX.gh.share l)
        rw [hkL'.side_share (lR_share W l), hkL.side_share (lR_share W l)])
      (fun u q H l c hq hl => SCell.pos_add' _ (hu.winv.rest_share hq hl)) hfs.threads ht
      (fun u e => upd_ne _ _ e) (by rw [upd_self]; exact congrArg Prod.fst (hpl _ _)))
    hpl⟩

/-! ## The places of a holder of the semaphore's mutex -/

/-- A coordinate that the semaphore's places leave, over the semaphore's own place. -/
theorem of_sset {α : Type} {f : γ → α} (hf : ∀ g q, f (S.place.set g q) = f g) (g : γ) (s : SPh) :
    f (S.set g s) = f g := by
  rw [← S.place_s]; exact hf g _

/-- A coordinate that the semaphore's places leave, over the condition's place. -/
theorem of_cset {α : Type} {f : γ → α} (hf : ∀ g q, f (S.place.set g q) = f g) (g : γ) (p : CPh) :
    f (C.set g p) = f g := by
  rw [← S.place_c]; exact hf g _

/-- The rwlock's place of a holder of the semaphore's mutex at a place of the semaphore. -/
theorem wph_hold (g : γ) (h : Res) (s : SPh) : W.ph (S.set (L.set g .holds h) s) = W.ph g := by
  rw [of_sset W.ph_sp, W.ph_l]

/-- The outer mutex's place of a holder of the semaphore's mutex at a place of the semaphore. -/
theorem mph_hold (W : FRw γ X Y M L C S) (mph_s : ∀ g q, M.ph (S.place.set g q) = M.ph g) (g : γ)
    (h : Res) (s : SPh) : M.ph (S.set (L.set g .holds h) s) = M.ph g := by
  rw [of_sset mph_s, W.pair.ph_ba]

/-- The places of the rwlock, the condition and the semaphore over a thread's part. -/
theorem place_lpart (hpl : ∀ g r, W.place.ph (M.setPart g r) = W.place.ph g) (g : γ) (r : Res) :
    W.place.ph (L.setPart g r) = W.place.ph g := by
  rw [← W.pair.setPart]; exact hpl g r

/-! ## A step of the semaphore's code -/

/-- **The base at the rest after a step of the semaphore's code** (`FCond.StepRest`; what the
cases of `sstep` share). The step changes only `t`'s ghost value and keeps its place at the outer
mutex; the case gives the condition's and the semaphore's invariants and the window after it, the
rwlock's invariant after it at every rest within the rest before it (`hinv`, for
`Inv.stepRest`), the words valid after it (`hok`), the memory at a byte of the words whose cell
the rest keeps (`hE`, for `FCond.StepRest.words`), the rest's other bytes live (`hlv`), the
shares, and `t`'s new places for `wt` and `nap`. -/
theorem ofStepRest {t : ThreadId} {G' : ThreadId → γ} {rX' : Res} {m' : Mem}
    (hu : W.Base E Sz K G rX m) (hsh : C.StepRest m m' rX rX')
    (hRoff : ∀ xs r l, W.R xs r → (C.S.In l ∨ C.Ep.In l) → r.heap l = none)
    (hCI' : C.Inv L G' m') (hSI' : S.Inv G' m') (hwin : C.Win1 L G' m')
    (hcl : E.Holds (W.xs G') rX' m')
    (hoth : ∀ u, u ≠ t → G' u = G u) (hmph : M.ph (G' t) = M.ph (G t))
    (hinv : ∀ rZ, W.Inv G rZ m → (∀ l, rZ.owned l ≠ none → rX.owned l ≠ none) →
      (∀ l, rZ.heap l ≠ none → rX.heap l ≠ none) → W.Inv G' rZ m')
    (hok : ∀ V : Word 32 4, (V = C.S ∨ V = C.Ep) → V.Ok m' fun u => C.Live L (G' u))
    (hE : ∀ l, (C.S.In l ∨ C.Ep.In l) → rX'.heap l = rX.heap l → m'.heap l = m.heap l)
    (hlv : ∀ l, ¬ (C.S.In l ∨ C.Ep.In l) → rX.owned l ≠ none → rX'.owned l ≠ none →
      m'.heap l ≠ none)
    (hshr : W.Shares G' m') (hwt : S.ph (G' t) = .wt → W.ph (G' t) = .ww)
    (hnap : (L.ph (G' t) ≠ .out ∧ L.ph (G' t) ≠ .away ∧ L.ph (G' t) ≠ .gone) ∨
        S.place.ph (G' t) ≠ (.out, .out) →
      M.ph (G t) = .away ∨ M.ph (G t) = .holdsAway)
    (hwph : W.ph (G' t) = W.ph (G t))
    (hmal : (W.ph (G t)).isRd = true ∨ (W.ph (G t)).isRp = true →
      M.ph (G t) = .away → L.ph (G' t) ≠ .away ∧ L.ph (G' t) ≠ .holdsAway) :
    W.Base E Sz K G' rX' m' := by
  obtain ⟨⟨-, hW⟩, -⟩ := hu.sub
  exact {
    cl := hcl
    winv := hu.winv.stepRest hsh hRoff hinv
    sub := ⟨⟨hCI', fun V hV => ⟨hok V hV, hsh.words hV (hW V hV).2 hE⟩⟩, hSI'⟩
    win := hwin
    shares := hshr
    pin := hu.pin.of_gh hsh.gh
    wt := fun u hq => by
      by_cases e : u = t
      · rw [e] at hq ⊢; exact hwt hq
      · rw [hoth u e] at hq ⊢; exact hu.wt u hq
    nap := fun u hq => by
      by_cases e : u = t
      · rw [e] at hq ⊢; rw [hmph]; exact hnap hq
      · rw [hoth u e] at hq ⊢; exact hu.nap u hq
    live := fun l hl => by
      by_cases hw : C.S.In l ∨ C.Ep.In l
      · obtain ⟨V, hV, h⟩ := FCond.word_of hw
        exact (hok V hV).cellIn h
      · exact hlv l hw (hsh.owned hw hl) hl
    rdm := fun u hr => by
      by_cases e : u = t
      · rw [e] at hr ⊢; rw [hmph]; exact hu.rdm t (by rwa [hwph] at hr)
      · rw [hoth u e] at hr ⊢; exact hu.rdm u hr
    mal := fun u hr ha => by
      by_cases e : u = t
      · rw [e] at hr ha ⊢; exact hmal (by rwa [hwph] at hr) (by rwa [hmph] at ha)
      · rw [hoth u e] at hr ha ⊢; exact hu.mal u hr ha }

/-- **A step in the frame of the semaphore's mutex's view** (its word and its rest, the outer
mutex's side `sB` next to the common rest, read at the partial shares of `t`'s part and held
resource: a step on `t`'s own part, the holder's step `FSem.Move.hold`), with the mutex's
invariant before and after it and the words' cells kept up to `Cell.norm` (`hnorm`). The rwlock's
invariant stays at every rest within the common rest (`Inv.stepIn`: the state word's cells stay
exactly, by the pin; the step reads a byte of the readers' heap only as a reader, `Shares.hrd`);
the words stay valid; and a byte of the words whose cell the rest keeps is the memory's
(`FLock.Inv.cell_pinned`). -/
theorem natStep {t : ThreadId} {G' G'' : ThreadId → γ} {sB rL rH rX' : Res} {m' : Mem}
    (hu : W.Base E Sz K G rX m) (hsh : C.StepRest m m' rX rX')
    (hsB : Res.Sim sB (FLock.side M m rL rH)) (hk : M.Keeps G m rL rH rX)
    (hL : L.Inv G (rsum sB rX) m) (hL' : L.Inv G'' (rsum sB rX') m') (hcur : m.current = t)
    (hlg : L.ph (G t) ≠ .gone)
    (hfs : FStepIn (rsum (L.wordR m) (rsum sB rX)).owned m m'
      ((rsum (L.wordR m) (rsum sB rX)).shared.inter (rsum (L.part (G t)) (L.held (G t))).shared))
    (hnorm : ∀ V : Word 32 4, (V = C.S ∨ V = C.Ep) → ∀ l, V.In l →
      (m'.heap l).map Cell.norm = (m.heap l).map Cell.norm)
    (hph : ∀ u, W.ph (G' u) = W.ph (G u)) (hx : ∀ u, W.x (G' u) = W.x (G u))
    (hmph : ∀ u, M.ph (G' u) = M.ph (G u)) (hlv : ∀ u, C.Live L (G' u) → C.Live L (G u))
    (hIo : ∀ r l, E.Io r → W.Lk l → r.heap l = none) :
    (∀ rZ, W.Inv G rZ m → (∀ l, rZ.owned l ≠ none → rX.owned l ≠ none) →
      (∀ l, rZ.heap l ≠ none → rX.heap l ≠ none) → W.Inv G' rZ m') ∧
    (∀ V : Word 32 4, (V = C.S ∨ V = C.Ep) → V.Ok m' fun u => C.Live L (G' u)) ∧
    (∀ l, (C.S.In l ∨ C.Ep.In l) → rX'.heap l = rX.heap l → m'.heap l = m.heap l) ∧
    E.Holds (W.xs G') rX' m' := by
  obtain ⟨⟨-, hW⟩, -⟩ := hu.sub
  have hsBn : ∀ l, rX.heap l ≠ none → sB.heap l = none := fun l h =>
    (hsB.disj hk.side_disj l).resolve_right h
  have hE : ∀ l, (C.S.In l ∨ C.Ep.In l) → rX'.heap l = rX.heap l → m'.heap l = m.heap l :=
    fun l hl hr => by
      obtain ⟨V, hV, hlV⟩ := FCond.word_of hl
      obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp ((hW V hV).1.cellIn hlV)
      exact hu.pinCell hsBn hL hL' hsh.gh (hlV.1.trans (c_blk W V hV)) hc (hu.cellX hV hlV hc) hr
  have hstc : ∀ l, W.st.In l → m'.heap l = m.heap l := fun l hl => by
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp (hu.winv.ok.cellIn hl)
    refine hu.pinCell hsBn hL hL' hsh.gh hl.1 hc (hu.stCell hl hc) (hsh.heap fun h => ?_)
    obtain ⟨V, hV, h⟩ := FCond.word_of h
    exact st_c_apart W V hV l h hl
  have hXh : ∀ l, rX.heap l ≠ none → (rsum (L.wordR m) (rsum sB rX)).heap l ≠ none :=
    fun l h e => h (rsum_heap_none.mp (rsum_heap_none.mp e).2).2
  have hRn : ∀ l, rX.heap l ≠ none → ((rsum (L.wordR m) (rsum sB rX)).shared.inter
      (rsum (L.part (G t)) (L.held (G t))).shared) l = none := fun l h =>
    Heap.inter_none (Res.excl_shared_disj (Res.excl_of_heap (hXh l h)))
  have hXo : ∀ l, rX.owned l ≠ none → (rsum (L.wordR m) (rsum sB rX)).owned l ≠ none :=
    fun l h => (Res.owned_sep rfl rfl).mpr (.inr ((Res.owned_sep rfl rfl).mpr (.inr h)))
  refine ⟨fun rZ hIZ ho hh => hIZ.stepIn hfs (fun l h => hXo l (ho l h))
      (fun l h => hu.live l (ho l h)) hstc (fun l h => hRn l (hh l h))
      (hu.shares.hrd (rh := L.held (G m.current)) (by rw [hcur]; exact (hL.w.live t hlg).2)
        (fun l => hL.held_share (lR_share W l) m.current)
        fun l h => by rw [hcur, W.pair.part]; exact (Heap.inter_ne.mp h).2)
      hph hx (fun u h => by rwa [hmph u] at h) (fun u h => by rw [hmph u]; exact hu.winv.wm u h),
    fun V hV => ?_, hE,
    cl_of hx (hu.cl.fstep hIo hfs (fun l hl _ => ⟨hXo l (Res.owned_of_heap hl), hRn l hl⟩)
      (fun l fc hk hh => by rw [hsh.heap fun h => hk (Lk.ofC h)]; exact hh)
      (by rw [hsh.know]; exact fun _ h => h))⟩
  -- the word stays valid: the step in the frame of its cells
  have hVx : ∀ l, (V.cellsR m).owned l ≠ none → rX.heap l ≠ none := fun l h => by
    have hl : V.In l := Classical.byContradiction fun hn => h (cellsAt_owned_none hn)
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp ((hW V hV).1.cellIn hl)
    rw [hu.cellX hV hl hc]; nofun
  exact ((hW V hV).1.fstep
    (hfs.weakenR (fun l h => hXo l (Res.owned_of_heap (hVx l h)))
      fun l h hr => absurd (hRn l (hVx l h)) hr)
    (fun l hl => Res.owned_of_heap (cellsAt_some hl ((hW V hV).1.cellIn hl))) (hnorm V hV)).anti hlv

/-- **A step of the semaphore's code keeps the base** (`fitsS`'s `kstep`; `FSem.prim`'s `Step`
in the semaphore's mutex's view, whose rest is the outer mutex's side `sB` next to the common
rest, which after the step is `FCond.StepRest`'s):
- a step of the condition's code at one of its words (`FCond.MStep`): the rwlock's invariant by
  `Inv.mstep`, the words by `FCond.MStep.word_rmw`, and the memory at the word's bytes by the
  rest's two equations when the rest keeps their cells;
- a step on `t`'s own part and the holder's step (`natStep`); the own part's new shares by
  counting in the outer mutex's view (`Shares.keep`, as `stepL`);
- the waiter's entry into the condition's wait, a relabel: only the writer at `ww` waits at the
  semaphore (`wt`, `Inv.one`), so no thread is registered (`FSem.Win1.semStep`'s `hent`).

The client gives that no resource with `R` has a cell at the condition's words (`hRoff`) and the
laws of the semaphore's places next to both mutexes. -/
theorem sstep {t : ThreadId} {G' : ThreadId → γ} {rS rS' sB rL rH rX' : Res} {m' : Mem}
    (hu : W.Base E Sz K G rX m) (hs : S.prim.Step t G rS m G' rS' m') (he : rS = rsum sB rX)
    (he' : rS' = rsum sB rX') (hsh : C.StepRest m m' rX rX')
    (hsB : Res.Sim sB (FLock.side M m rL rH)) (hk : M.Keeps G m rL rH rX)
    (hk' : M.Keeps G' m' rL rH rX')
    (hRoff : ∀ xs r l, W.R xs r → (C.S.In l ∨ C.Ep.In l) → r.heap l = none)
    (hIo : ∀ r l, E.Io r → W.Lk l → r.heap l = none)
    (mph_s : ∀ g q, M.ph (S.place.set g q) = M.ph g)
    (lph : ∀ g q, L.ph (S.place.set g q) = L.ph g)
    (lpart : ∀ g q, L.part (S.place.set g q) = L.part g)
    (ph_l : ∀ g q h, S.place.ph (L.set g q h) = S.place.ph g)
    (hpl : ∀ g r, W.place.ph (M.setPart g r) = W.place.ph g) :
    W.Base E Sz K G' rX' m' := by
  subst he
  obtain ⟨⟨-, hW⟩, hS⟩ := hu.sub
  have hsubL : S.prim.Sub G (rsum sB rX) m :=
    ⟨FPrim.ofWords_sub_rsum hu.sub.1 (hsB.disj hk.side_disj), hS⟩
  have sph_l : ∀ g q h, S.ph (L.set g q h) = S.ph g := fun g q h => congrArg Prod.snd (ph_l g q h)
  have ph_part : ∀ g r, S.place.ph (L.setPart g r) = S.place.ph g := fun g r =>
    congrArg Prod.snd (place_lpart hpl g r)
  have sph_c : ∀ g p, S.ph (C.set g p) = S.ph g := fun g p => by
    rw [← S.place_c]; exact congrArg Prod.snd (S.place.ph_set g (p, S.ph g))
  have mpart : ∀ g g' : γ, L.part g' = L.part g → M.part g' = M.part g := fun g g' h => by
    rw [W.pair.part, W.pair.part]; exact h
  have hall : ∀ {α : Type} (f : γ → α) {g' : γ}, f g' = f (G t) →
      ∀ u, f (upd G t g' u) = f (G u) := fun f _ hf u => by
    by_cases e : u = t
    · rw [e, upd_self, hf]
    · rw [upd_ne _ _ e]
  -- the window: no thread is registered when the writer at `ww` enters the wait
  have hwin : C.Win1 L G' m' := FSem.Win1.semStep hu.win hsubL ph_l ph_part lph
    (fun Wd hWd => (c_apart W Wd hWd).1)
    (fun _ hst hwx hct u => by
      cases e : (C.ph (G u)).isReg with
      | false => rfl
      | true =>
        have hwu : W.ph (G u) = .ww := hu.wt u (hS.wt u (CPh.isReg_waits e))
        have hwt : W.ph (G t) = .ww := (W.wx_iff _).mp hwx
        have hut : u = t := hu.winv.one u t (by rw [hwu]; rfl) (by rw [hwt]; rfl)
        rw [hut, hct] at e; cases e)
    hs
  have hRM : ∀ G, (M.R G).Unshared := fun G => by rw [W.mR]; exact FAssn.Unshared.emp
  have hsBn : ∀ l, rX.heap l ≠ none → sB.heap l = none := fun l h =>
    (hsB.disj hk.side_disj l).resolve_right h
  rcases hs with ⟨hSI', hcs | ⟨hCI', hmv⟩⟩
  · subst he'
    obtain ⟨Wd, rY, hWs, heq, heq', hY, hCI', hcase⟩ := hcs
    rcases hcase with ⟨p, q, h, ⟨-, hq, hms, -, -, hgo⟩, -, rfl⟩ |
      ⟨r, hown, hL, hcur, hfs, hcW, -, -, hL', hG'⟩
    · -- a step of the condition's code at the word `Wd`
      have hgw : W.ph (L.set (C.set (G t) p) q h) = W.ph (G t) :=
        (W.ph_l _ _ _).trans (of_cset W.ph_sp _ _)
      have hgm : M.ph (L.set (C.set (G t) p) q h) = M.ph (G t) :=
        (W.pair.ph_ba _ _ _).trans (of_cset mph_s _ _)
      have hgp : M.part (L.set (C.set (G t) p) q h) = M.part (G t) :=
        mpart _ _ ((L.part_set _ _ _).trans (of_cset lpart _ _))
      have hgx : W.x (L.set (C.set (G t) p) q h) = W.x (G t) := (W.x_l _ _ _).trans (W.x_c _ _)
      have hsph : S.ph (L.set (C.set (G t) p) q h) = S.ph (G t) :=
        (sph_l _ _ _).trans (sph_c _ _)
      have hlq : L.ph (L.set (C.set (G t) p) q h) = q := L.ph_set _ _ _
      have hwph := hall W.ph hgw
      have hmph := hall M.ph hgm
      have hpart := hall M.part hgp
      have hin : ∀ l, Wd.In l → C.S.In l ∨ C.Ep.In l := fun l hl => FCond.in_words hWs hl
      refine hu.ofStepRest hsh hRoff hCI' hSI' hwin
        (cl_of (hall W.x hgx) (hu.cl.keep hIo hms.threads hms.clocks
          (fun e he => (hms.fp he).imp (fun h' => ⟨e, h', .refl e⟩) fun hw x h1 h2 _ =>
            Lk.ofC (hw.elim (fun ⟨hb, ho, hl⟩ => hin _ ⟨hb, by omega, by omega⟩)
              fun ⟨hb, ho, hl⟩ => .inr ⟨hb, by omega, by omega⟩))
          (fun l fc hk hh => by rw [hsh.heap fun h => hk (Lk.ofC h)]; exact hh)
          (by rw [hsh.know]; exact fun _ h => h)))
        (fun u e => upd_ne _ _ e)
        (by rw [upd_self]; exact hgm)
        (fun rZ hIZ ho _ =>
          (hIZ.mstep hms hWs hRoff fun l h => hu.live l (ho l h)).congr hwph hmph (hall W.x hgx))
        (fun V hV => (hms.word_rmw (hW V hV).1 (FCond.words_apart hV hWs)
          (FCond.words_apart hV (.inr rfl))).1.anti (FCond.Live.of_upd fun _ => hgo))
        (fun l _ hr => ?_) (fun l hl ho _ => ?_)
        (hu.shares.congr hwph
          (fun v hv => by rwa [LockWord.joinedB_congr hms.threads] at hv)
          fun v l => by rw [hpart v])
        (fun hq' => ?_) (fun hq' => ?_) (by rw [upd_self]; exact hgw) (fun hr hma => ?_)
      · -- the word's bytes: the rest has their cells before and after the step
        by_cases hlW : Wd.In l
        · have hXne : rX.heap l ≠ none := by
            obtain ⟨hok, rA, e, -⟩ := hW Wd hWs
            rw [e]; exact fun en => cellsAt_some hlW (hok.cellIn hlW) (rsum_heap_none.mp en).1
          have e1 : (sB.heap l).or (rX.heap l) = ((cellsAt Wd.In m).heap l).or (rY.heap l) :=
            congrFun (congrArg Res.heap heq) l
          have e2 : (sB.heap l).or (rX'.heap l) = ((cellsAt Wd.In m').heap l).or (rY.heap l) :=
            congrFun (congrArg Res.heap heq') l
          rw [hsBn l hXne, hY l hlW, Option.none_or, Option.or_none] at e1 e2
          exact cellsAt_inj hlW (e2.symm.trans (hr.trans e1))
        · exact hms.cells hlW
      · rw [hms.cells fun h => hl (hin l h)]; exact hu.live l ho
      · rw [upd_self] at hq' ⊢
        rw [hgw]; exact hu.wt t (hsph.symm.trans hq')
      · rw [upd_self] at hq'
        rcases hq' with ⟨h1, h2, h3⟩ | hsp
        · rw [hlq] at h1 h2 h3
          rcases hq with ⟨rfl, -⟩ | ⟨-, hq2, -⟩
          · exact hu.nap t (.inl ⟨h1, h2, h3⟩)
          · rcases hq2 with rfl | ⟨rfl, -⟩
            · exact absurd rfl h1
            · exact absurd rfl h2
        · refine hu.nap t (.inr fun e => hsp ?_)
          have hs0 : S.ph (L.set (C.set (G t) p) q h) = .out := hsph.trans (congrArg Prod.snd e)
          have hc0 := hSI'.c_out hCI' (u := t) (by rw [upd_self]; exact hs0)
          rw [upd_self] at hc0
          exact Prod.ext hc0 hs0
      · -- away from the semaphore's mutex only as a waiter: the writer at `ww`, which holds `M`
        rw [upd_self, hlq]
        rcases hq with ⟨rfl, -⟩ | ⟨-, hq2, -⟩
        · exact hu.mal t hr hma
        · rcases hq2 with rfl | ⟨rfl, hpw⟩
          · exact ⟨nofun, nofun⟩
          · have hcp : C.ph (L.set (C.set (G t) p) .away h) = p :=
              (congrArg Prod.fst (ph_l _ _ _)).trans (C.ph_set _ _)
            have hwt := hSI'.wt t (by rw [upd_self, hcp]; exact hpw)
            rw [upd_self, hsph] at hwt
            have hh := hu.winv.wm t (by rw [hu.wt t hwt]; rfl)
            rw [hma] at hh; cases hh
    · -- a step on `t`'s own part
      rw [← W.pair.setPart] at hG'
      subst hG'
      have hlg : L.ph (G t) ≠ .gone := by rcases hown with e | e <;> rw [e] <;> nofun
      have hgw : W.ph (M.setPart (G t) r) = W.ph (G t) := congrArg Prod.fst (hpl _ _)
      have hgs : S.place.ph (M.setPart (G t) r) = S.place.ph (G t) := congrArg Prod.snd (hpl _ _)
      have hgl : L.ph (M.setPart (G t) r) = L.ph (G t) := by rw [W.pair.setPart, L.ph_setPart]
      have hsubW : (C.prim L).Sub G (rsum (Wd.cellsR m) rY) m := by rw [← heq]; exact hsubL.1
      have hLW : L.Inv G (rsum (Wd.cellsR m) rY) m := by rw [← heq]; exact hL
      have hLW' : L.Inv (upd G t (M.setPart (G t) r)) (rsum (Wd.cellsR m') rY) m' := by
        rw [← heq']; exact hL'
      obtain ⟨hinv, hok, hE, hcl⟩ := hu.natStep hsh hsB hk hL hL' hcur hlg hfs
        (FCond.cells_own hsubW hLW hLW' hcW) (hall W.ph hgw) (hall W.x (W.x_part _ _))
        (hall M.ph (M.ph_setPart _ _)) (FCond.Live.of_upd fun _ _ => hlg) hIo
      -- the outer mutex's invariant before and after the step, for the new part's shares
      obtain ⟨hsB', -⟩ := FLock.Pair.Keeps.partStep W.pair.symm hk hsB hfs hL'
        (M.ph_setPart _ _) (M.held_setPart _ _) (fun r' h' => (M.R_setPart G t r r').mpr h')
        hk'.xdisj hk'.xoff
      obtain ⟨rLL, rHL, hMi, hkL⟩ := W.pair.symm.swap (FLock.Pair.inv_side hL hsB) hk
        (FLock.NoGatherHeld.of_R hRM hk.facts)
      obtain ⟨rLL', rHL', hMi', hkL'⟩ := W.pair.symm.swap (FLock.Pair.inv_side hL' hsB') hk'
        (FLock.NoGatherHeld.of_R hRM hk'.facts)
      refine hu.ofStepRest hsh hRoff hCI' hSI' hwin hcl (fun u e => upd_ne _ _ e)
        (by rw [upd_self]; exact M.ph_setPart _ _) hinv hok hE
        (fun l _ _ ho' => hL'.rest_live ((Res.owned_sep rfl rfl).mpr (.inr ho')))
        (hu.shares.keep hMi hMi'
          (fun l => by
            show ((FLock.side L m' rLL' rHL').gh.share l).add (rX'.gh.share l) =
              ((FLock.side L m rLL rHL).gh.share l).add (rX.gh.share l)
            rw [hkL'.side_share (lR_share W l), hkL.side_share (lR_share W l), hsh.gh])
          (fun u q H l c hq hl => SCell.pos_add' _ (hu.winv.rest_share hq hl)) hfs.threads
          (hL.w.live t hlg).1 (fun u e => upd_ne _ _ e) (by rw [upd_self]; exact hgw))
        (fun hq' => ?_) (fun hq' => ?_) (by rw [upd_self]; exact hgw)
        (fun hr hma => by rw [upd_self, hgl]; exact hu.mal t hr hma)
      · rw [upd_self] at hq' ⊢
        rw [hgw]; exact hu.wt t ((congrArg Prod.snd hgs).symm.trans hq')
      · rw [upd_self, hgl, hgs] at hq'
        exact hu.nap t hq'
  · cases hmv with
    | enter hlh _ hst _ _ =>
      -- the waiter's entry into the condition's wait: a relabel
      have hgw : W.ph (C.set (G t) .en) = W.ph (G t) := of_cset W.ph_sp _ _
      have hgm : M.ph (C.set (G t) .en) = M.ph (G t) := of_cset mph_s _ _
      have hgp : M.part (C.set (G t) .en) = M.part (G t) := mpart _ _ (of_cset lpart _ _)
      have hwph := hall W.ph hgw
      have hpart := hall M.part hgp
      refine hu.ofStepRest hsh hRoff hCI' hSI' hwin
        (cl_of (hall W.x (W.x_c _ _)) (hu.cl.keep hIo rfl (fun _ => VClock.le_refl _)
          (fun e he => .inl ⟨e, he, .refl e⟩)
          (fun l fc hk hh => by rw [hsh.heap fun h => hk (Lk.ofC h)]; exact hh)
          (by rw [hsh.know]; exact fun _ h => h)))
        (fun u e => upd_ne _ _ e)
        (by rw [upd_self]; exact hgm)
        (fun rZ hIZ _ _ => hIZ.congr hwph (hall M.ph hgm) (hall W.x (W.x_c _ _)))
        (fun V hV => (hW V hV).1.anti (FCond.Live.of_upd fun _ _ => by rw [hlh]; nofun))
        (fun _ _ _ => rfl) (fun l _ ho _ => hu.live l ho)
        (hu.shares.congr hwph (fun _ h => h) fun v l => by rw [hpart v])
        (fun _ => ?_) (fun _ => ?_) (by rw [upd_self]; exact hgw)
        (fun hr hma => by rw [upd_self, of_cset lph]; exact hu.mal t hr hma)
      · rw [upd_self, hgw]; exact hu.wt t hst
      · exact hu.nap t (.inr fun e => by
          have h2 : S.ph (G t) = .out := congrArg Prod.snd e
          rw [hst] at h2; cases h2)
    | hold s h hlh _ hL hcur hfs hL'' hcells hgo =>
      -- the holder's step on the mutex's resource
      obtain ⟨G'', hL''⟩ := hL''
      rw [he'] at hL''
      have hlg : L.ph (G t) ≠ .gone := by rw [hlh]; nofun
      have hgw : W.ph (S.set (L.set (G t) .holds h) s) = W.ph (G t) := wph_hold _ _ _
      have hgm : M.ph (S.set (L.set (G t) .holds h) s) = M.ph (G t) := mph_hold W mph_s _ _ _
      have hgp : M.part (S.set (L.set (G t) .holds h) s) = M.part (G t) :=
        mpart _ _ ((of_sset lpart _ _).trans (L.part_set _ _ _))
      have hgx : W.x (S.set (L.set (G t) .holds h) s) = W.x (G t) :=
        (W.x_s _ _).trans (W.x_l _ _ _)
      have hwph := hall W.ph hgw
      have hpart := hall M.part hgp
      obtain ⟨hinv, hok, hE, hcl⟩ := hu.natStep hsh hsB hk hL hL'' hcur hlg hfs hcells hwph
        (hall W.x hgx) (hall M.ph hgm) (FCond.Live.of_upd fun _ _ => hlg) hIo
      refine hu.ofStepRest hsh hRoff hCI' hSI' hwin hcl (fun u e => upd_ne _ _ e)
        (by rw [upd_self]; exact hgm) hinv hok hE
        (fun l _ _ ho' => hL''.rest_live ((Res.owned_sep rfl rfl).mpr (.inr ho')))
        (hu.shares.congr hwph
          (fun v hv => by rwa [LockWord.joinedB_congr hfs.threads] at hv)
          fun v l => by rw [hpart v])
        (fun hq' => ?_) (fun _ => ?_) (by rw [upd_self]; exact hgw)
        (fun _ _ => by rw [upd_self, of_sset lph, L.ph_set]; exact ⟨nofun, nofun⟩)
      · rw [upd_self] at hq' ⊢
        rw [hgw]
        have h's : s = .wt := (S.ph_set _ _).symm.trans hq'
        rcases hgo with e | ⟨-, -, hwx'⟩ | ⟨e, -⟩ | ⟨e, -⟩
        · exact hu.wt t (e.symm.trans h's)
        · exact (W.wx_iff _).mp hwx'
        · rw [h's] at e; cases e
        · rw [h's] at e; cases e
      · exact hu.nap t (.inl ⟨by rw [hlh]; nofun, by rw [hlh]; nofun, by rw [hlh]; nofun⟩)

/-! ## The take and the give at the semaphore -/

/-- **A handover at the semaphore keeps the base** (what `utake` and `upost` share): `t` holds
the semaphore's mutex and changes its place at the rwlock and its part, in the same memory. Its
places at both mutexes and in the condition's code stay, it is not at the semaphore's `wt` after
it, and no thread is a reader after it (the resource is posted, before or after), so the shares'
clause is empty. The three invariants after it are given (`Inv.take`/`Inv.post`, the
semaphore's own). -/
theorem handover {t : ThreadId} {g' : γ} (hu : W.Base E Sz K G rX m)
    (hI : W.Inv (upd G t g') rX m) (hS : S.Inv (upd G t g') m) (hC : C.Inv L (upd G t g') m)
    (hnr : ∀ u, (W.ph (upd G t g' u)).isRd = false) (hlh : L.ph (G t) = .holds)
    (hl : L.ph g' = L.ph (G t)) (hc : C.ph g' = C.ph (G t)) (hs : S.ph g' ≠ .wt)
    (hm : M.ph g' = M.ph (G t)) (hnp : (W.ph g').isRp = false) (hx : W.x g' = W.x (G t)) :
    W.Base E Sz K (upd G t g') rX m := by
  have hup : ∀ {α : Type} (f : γ → α), f g' = f (G t) → ∀ u, f (upd G t g' u) = f (G u) :=
    fun f hf u => by
      by_cases e : u = t
      · rw [e, upd_self, hf]
      · rw [upd_ne _ _ e]
  exact {
    cl := cl_of (hup W.x hx) hu.cl
    winv := hI
    sub := ⟨⟨hC, fun V hV => (hu.sub.1.2 V hV).imp_left
      (·.anti (FCond.Live.of_upd (.congr hc hl)))⟩, hS⟩
    win := hu.win.keep (hup C.ph hc) rfl rfl (hu.win.ehb.relabel (hup L.ph hl))
    shares := fun u q H hq => by
      have h := hnr u
      rw [hq] at h; cases h
    pin := hu.pin
    wt := fun u hq => by
      by_cases e : u = t
      · rw [e, upd_self] at hq; exact absurd hq hs
      · rw [upd_ne _ _ e] at hq ⊢; exact hu.wt u hq
    nap := fun u hq => by
      by_cases e : u = t
      · rw [e, upd_self, hm]
        exact hu.nap t (.inl ⟨by rw [hlh]; nofun, by rw [hlh]; nofun, by rw [hlh]; nofun⟩)
      · rw [upd_ne _ _ e] at hq ⊢; exact hu.nap u hq
    live := hu.live
    rdm := fun u hr => by
      by_cases e : u = t
      · have h1 := hnr t
        rw [e, upd_self] at hr; rw [upd_self] at h1
        rcases hr with hr | hr
        · rw [h1] at hr; cases hr
        · rw [hnp] at hr; cases hr
      · rw [upd_ne _ _ e] at hr ⊢; exact hu.rdm u hr
    mal := fun u hr ha => by
      by_cases e : u = t
      · rw [e, upd_self, hl, hlh]; exact ⟨nofun, nofun⟩
      · rw [upd_ne _ _ e] at hr ha ⊢; exact hu.mal u hr ha }

section
variable (mph_s : ∀ g q, M.ph (S.place.set g q) = M.ph g)
  (lph : ∀ g q, L.ph (S.place.set g q) = L.ph g)
  (ph_l : ∀ g q h, S.place.ph (L.set g q h) = S.place.ph g)
include mph_s lph ph_l

/-- **A handover of a holder at the semaphore's `pst`** (`handover` at the places of `utake` and
`upost`): `t` goes from `g` to `g₀` under its hold of the semaphore's mutex, where `g₀` keeps
the places at the outer mutex and in the condition's code. -/
theorem handoverS {t : ThreadId} {g g₀ : γ} {h₁ h₂ : Res} {sh sc}
    (hu : W.Base E Sz K (upd G t (S.set (L.set g .holds h₁) (.pst sh sc))) rX m)
    (hI : W.Inv (upd G t (S.set (L.set g₀ .holds h₂) (.pst sh sc))) rX m)
    (hS : S.Inv (upd G t (S.set (L.set g₀ .holds h₂) (.pst sh sc))) m)
    (hC : C.Inv L (upd G t (S.set (L.set g₀ .holds h₂) (.pst sh sc))) m)
    (hnr : ∀ u, (W.ph (upd G t (S.set (L.set g₀ .holds h₂) (.pst sh sc)) u)).isRd = false)
    (hm : M.ph g₀ = M.ph g) (hc : C.ph g₀ = C.ph g) (hnp : (W.ph g₀).isRp = false)
    (hx : W.x g₀ = W.x g) :
    W.Base E Sz K (upd G t (S.set (L.set g₀ .holds h₂) (.pst sh sc))) rX m := by
  have x_hold : ∀ g h s, W.x (S.set (L.set g .holds h) s) = W.x g := fun g h s =>
    (W.x_s _ _).trans (W.x_l _ _ _)
  have lph_hold : ∀ g h s, L.ph (S.set (L.set g .holds h) s) = .holds := fun g h s => by
    rw [of_sset lph, L.ph_set]
  have cph_hold : ∀ g h s, C.ph (S.set (L.set g .holds h) s) = C.ph g := fun g h s => by
    rw [← S.place_s]
    exact (congrArg Prod.fst (S.place.ph_set _ _)).trans (congrArg Prod.fst (ph_l g .holds h))
  have h := hu.handover (t := t) (g' := S.set (L.set g₀ .holds h₂) (.pst sh sc))
    (by rw [upd_upd]; exact hI) (by rw [upd_upd]; exact hS) (by rw [upd_upd]; exact hC)
    (fun u => by rw [upd_upd]; exact hnr u) (by rw [upd_self, lph_hold])
    (by rw [upd_self, lph_hold, lph_hold]) (by rw [upd_self, cph_hold, cph_hold, hc])
    (by rw [S.ph_set]; nofun) (by rw [upd_self, mph_hold W mph_s, mph_hold W mph_s, hm])
    (by rw [wph_hold]; exact hnp) (by rw [upd_self, x_hold, x_hold, hx])
  rwa [upd_upd] at h

variable (mph_w : ∀ g a, M.ph (W.set g a) = M.ph g)
  (hpl : ∀ g r, W.place.ph (M.setPart g r) = W.place.ph g)
include mph_w hpl

/-- **The writer's take at the semaphore keeps the base** (`Fits.ofProduct`'s `utake`): the
count is not `0`, so the resource is posted and no thread is a reader (`cnt_idle`); the rwlock's
invariant by `Inv.take`. The client gives the laws of the places next to each other. -/
theorem utake {t : ThreadId} {g : γ} {h₁ h₂ r : Res} {sh sc} (hw : W.ph g = .ww)
    (hcnt : S.cnt (upd G t g) ≠ 0)
    (hu : W.Base E Sz K (upd G t (S.set (L.set g .holds h₁) (.pst sh sc))) rX m)
    (hS : S.Inv (upd G t (S.set (L.set (L.setPart (W.set g .wr) (rsum (L.part g) r)) .holds h₂)
      (.pst sh sc))) m)
    (hC : C.Inv L (upd G t (S.set (L.set (L.setPart (W.set g .wr) (rsum (L.part g) r)) .holds h₂)
      (.pst sh sc))) m) :
    W.Base E Sz K (upd G t (S.set (L.set (L.setPart (W.set g .wr) (rsum (L.part g) r)) .holds h₂)
      (.pst sh sc))) rX m := by
  have hpp := place_lpart hpl (W.set g .wr) (rsum (L.part g) r)
  have hw₁ : W.ph (S.set (L.set g .holds h₁) (.pst sh sc)) = .ww := by rw [wph_hold, hw]
  have hpost : RwPosted W.ph (upd G t (S.set (L.set g .holds h₁) (.pst sh sc))) :=
    Classical.byContradiction fun hn => hcnt (by
      rw [cnt_congr (G := upd G t (S.set (L.set g .holds h₁) (.pst sh sc))) (G' := upd G t g)
        (congrFun (upd_map W.ph G t (wph_hold _ _ _).symm)), W.cnt_idle _ hn])
  have hwr : W.ph (S.set (L.set (L.setPart (W.set g .wr) (rsum (L.part g) r)) .holds h₂)
      (.pst sh sc)) = .wr := by
    rw [wph_hold]; exact (congrArg Prod.fst hpp).trans (W.ph_set _ _)
  have hm : M.ph (L.setPart (W.set g .wr) (rsum (L.part g) r)) = M.ph g := by
    rw [← W.pair.setPart, M.ph_setPart, mph_w]
  refine hu.handoverS mph_s lph ph_l
    (hu.winv.take hpost hw₁ hwr (by rw [mph_hold W mph_s, mph_hold W mph_s, hm])) hS hC
    (fun u => ?_) hm
    ((congrArg (fun p => p.2.1) hpp).trans (congrArg Prod.fst (W.sp_ph g .wr)))
    (by
      have e : W.ph (L.setPart (W.set g .wr) (rsum (L.part g) r)) = .wr :=
        (congrArg Prod.fst hpp).trans (W.ph_set _ _)
      rw [e]; rfl)
    (by rw [← W.pair.setPart, W.x_part, W.x_set])
  by_cases e : u = t
  · rw [e, upd_self, hwr]; rfl
  · have := hpost.2.1 u
    rwa [upd_ne _ _ e] at this ⊢

/-- **The last reader's give at the semaphore keeps the base** (`Fits.ofProduct`'s `upost`):
the rwlock's invariant by `Inv.post`, after which the resource is posted, so no thread is a
reader. -/
theorem upost {t : ThreadId} {g : γ} {h₁ h₂ r₀ : Res} {rc sh sc} (hw : W.ph g = .rp rc)
    (hu : W.Base E Sz K (upd G t (S.set (L.set g .holds h₁) (.pst sh sc))) rX m)
    (hS : S.Inv (upd G t (S.set (L.set (W.set (L.setPart g r₀) .out) .holds h₂) (.pst sh sc))) m)
    (hC : C.Inv L (upd G t (S.set (L.set (W.set (L.setPart g r₀) .out) .holds h₂) (.pst sh sc)))
      m) :
    W.Base E Sz K (upd G t (S.set (L.set (W.set (L.setPart g r₀) .out) .holds h₂) (.pst sh sc)))
      rX m := by
  have hw₁ : (W.ph (S.set (L.set g .holds h₁) (.pst sh sc))).isRp = true := by
    rw [wph_hold, hw]; rfl
  have hout : W.ph (S.set (L.set (W.set (L.setPart g r₀) .out) .holds h₂) (.pst sh sc)) = .out := by
    rw [wph_hold, W.ph_set]
  have hm : M.ph (W.set (L.setPart g r₀) .out) = M.ph g := by
    rw [mph_w, ← W.pair.setPart, M.ph_setPart]
  obtain ⟨hI, hpost⟩ := hu.winv.post hw₁ hout (by rw [mph_hold W mph_s, mph_hold W mph_s, hm])
  exact hu.handoverS mph_s lph ph_l hI hS hC hpost.2.1 hm
    ((congrArg Prod.fst (W.sp_ph _ .out)).trans (congrArg (fun p => p.2.1) (place_lpart hpl g r₀)))
    (by rw [W.ph_set]; rfl) (by rw [W.x_set, ← W.pair.setPart, W.x_part])

end

/-! ## A read of the program's read-shared bytes

A thread reads bytes of the program's read-shared region (`E.Io`; the `io` prefix of a shared
object) at any place: the bytes are cells of the rest and none of the lock's (`hIo`), so the
record is a step in every frame without them. -/

/-- The block of the program's read-shared bytes exists: the rest has their cells, and its bytes
are live (`live`). -/
theorem io_blk {b : BlockId} {o n : Nat} (hu : W.Base E Sz K G rX m)
    (hin : ∀ r, E.Io r → ∀ x, o ≤ x → x < o + n → r.heap (b, x) ≠ none) (hn : 0 < n) :
    b < m.blocks.size := by
  obtain ⟨r, hr, hsub⟩ := hu.cl.io
  obtain ⟨fc, hfc⟩ := Option.ne_none_iff_exists'.mp (hin r hr o (Nat.le_refl _) (by omega))
  have hl := hu.live (b, o) (Res.owned_of_heap (by rw [hsub _ _ hfc]; nofun))
  exact Classical.byContradiction fun hge => hl (by
    simp [Mem.heap, Array.getElem?_eq_none (Nat.le_of_not_lt hge)])

/-- **The record of a read of the program's read-shared bytes keeps the base**: every resource
with `E.Io` has the read's bytes (`hin`). The program's facts by `FClient.Holds.read`; the three
words stay valid with their histories (`Word.Ok.fstep` in the frame of their cells), the rwlock's
invariant by `Inv.keep` (the free resource has none of the bytes, `FreeRes.owned_none`), and the
condition's and the semaphore's by `FCond.Inv.stay` and `FSem.Inv.mono`. -/
theorem read {b : BlockId} {o n : Nat} (hu : W.Base E Sz K G rX m)
    (hIo : ∀ r l, E.Io r → W.Lk l → r.heap l = none)
    (hin : ∀ r, E.Io r → ∀ x, o ≤ x → x < o + n → r.heap (b, x) ≠ none)
    (ht : m.current < m.threads.size) (hcs : m.clocks.size = m.threads.size)
    (hn : 0 < n) : W.Base E Sz K G rX (m.recordAt b o n .read) := by
  have hb := hu.io_blk hin hn
  obtain ⟨⟨hC, hW⟩, hS⟩ := hu.sub
  obtain ⟨r, hr, hsub⟩ := hu.cl.io
  have hnl : ∀ x, o ≤ x → x < o + n → ¬ W.Lk (b, x) := fun x h1 h2 hk => by
    obtain ⟨fc, hfc⟩ := Option.ne_none_iff_exists'.mp (hin r hr x h1 h2)
    rw [hIo r _ hr hk] at hfc; cases hfc
  have hclk := Conc.recordAt_le m b o n .read
  -- the record is a step in every frame without the read's bytes
  have hfs : ∀ hF : Heap, (∀ x, o ≤ x → x < o + n → hF (b, x) = none) →
      FStepIn hF m (m.recordAt b o n .read) := fun hF h =>
    FStepIn.recordAt_of (hcs ▸ ht) h hb (fun h => nomatch h)
  -- a word of the lock stays valid, with its history
  have hword : ∀ {k nb : Nat} (V : Word k nb) {A : ThreadId → Prop}, V.Ok m A →
      (∀ l, V.In l → W.Lk l) →
      V.Ok (m.recordAt b o n .read) A ∧ V.hist (m.recordAt b o n .read) = V.hist m :=
    fun V _ hok hV => by
      have hs := hfs (V.cellsR m).owned fun x h1 h2 =>
        cellsAt_owned_none fun hl => hnl x h1 h2 (hV _ hl)
      have hcov : ∀ l, V.In l → (V.cellsR m).owned l ≠ none := fun l hl =>
        Res.owned_of_heap (cellsAt_some hl (hok.cellIn hl))
      exact ⟨hok.fstep hs hcov fun _ _ => rfl, Word.hist_fstep hok hs hcov fun _ _ => rfl⟩
  obtain ⟨hstO, hstH⟩ := hword W.st hu.winv.ok fun _ h => .inl h
  obtain ⟨hSO, hSH⟩ := hword C.S (hW C.S (.inl rfl)).1 fun _ h => .inr (.inl h)
  obtain ⟨hEO, hEH⟩ := hword C.Ep (hW C.Ep (.inr rfl)).1 fun _ h => .inr (.inr (.inl h))
  exact {
    cl := hu.cl.read ht hcs b o n
    winv := hu.winv.keep hstO hstH rfl rfl (fun _ => rfl) (fun _ => rfl) hu.winv.wm
      fun rF rO he hfr how => by
        have hF₁ : ∀ l, rF.owned l ≠ none → rX.owned l ≠ none := fun l h => by
          rw [he]
          exact (Res.owned_sep rfl rfl).mpr (.inr ((Res.owned_sep rfl rfl).mpr (.inl h)))
        obtain ⟨hxc, -⟩ := hfr.bytes hu.winv.ex
        exact how.stepIn
          (hfs rF.owned fun x h1 h2 => hfr.owned_none fun xs r' hR =>
            Classical.byContradiction fun hn => hnl x h1 h2 (.inr (.inr (.inr ⟨xs, r', hR, hn⟩))))
          (fun _ h => h) (fun l h => hu.live l (hF₁ l h)) hstH (fun _ => rfl) (fun _ h => h)
          (fun _ _ => rfl)
          (fun ⟨u, hu'⟩ l => Classical.byContradiction fun h => by
            have := (hxc l h).2 u; rw [hu'] at this; cases this)
          fun _ _ hr => absurd rfl hr
    sub := ⟨⟨hC.stay hSH hEH rfl rfl rfl (fun _ hw _ => hw) (fun _ _ h => h) (Nat.le_refl _) hclk,
      fun V hV => by
        obtain ⟨hok, rY, e, hY⟩ := hW V hV
        rcases hV with rfl | rfl
        · exact ⟨hSO, rY, e, hY⟩
        · exact ⟨hEO, rY, e, hY⟩⟩,
      hS.mono (fun _ => rfl) (fun _ => rfl) rfl hS.pst (fun _ h => .inl h) hclk (fun _ h => h) rfl
        (fun _ h => h) (fun _ h => .inl h) rfl hSH⟩
    win := hu.win.keep (fun _ => rfl) hSH hEH (hu.win.ehb.step
      (fun _ hc => hc.mono (fun _ h => .inl h) hclk (fun _ h => h) rfl fun _ h => h)
      (.inl hEH))
    shares := hu.shares.congr (fun _ => rfl) (fun _ h => h) fun _ _ => rfl
    pin := hu.pin
    wt := hu.wt
    nap := hu.nap
    live := hu.live
    rdm := hu.rdm
    mal := hu.mal }

/-- **The record of a read of the program's read-shared bytes keeps the outer mutex's rest**
(`FLock.Fits.wp_readRest`'s `hrec` at the outer mutex's view): the semaphore's mutex's side has
none of the bytes (it is apart from the common rest, and has no share), so the record is a step
in its frame (`FLock.Pair.Keeps.stepIn`). -/
theorem readU {b : BlockId} {o n : Nat} {rXA : Res}
    (hU : FLock.Pair.U L (W.Base E Sz K) G rXA m)
    (hIo : ∀ r l, E.Io r → W.Lk l → r.heap l = none)
    (hin : ∀ r, E.Io r → ∀ x, o ≤ x → x < o + n → r.heap (b, x) ≠ none)
    (ht : m.current < m.threads.size) (hcs : m.clocks.size = m.threads.size)
    (hn : 0 < n) :
    FLock.Pair.U L (W.Base E Sz K) G rXA (m.recordAt b o n .read) := by
  obtain ⟨sB, rL, rH, rX, rfl, hsB, hk, hu⟩ := hU
  have hb := hu.io_blk hin hn
  obtain ⟨r, hr, hsub⟩ := hu.cl.io
  have hside : ∀ x, o ≤ x → x < o + n → (FLock.side L m rL rH).owned (b, x) = none :=
    fun x h1 h2 => by
      obtain ⟨fc, hfc⟩ := Option.ne_none_iff_exists'.mp (hin r hr x h1 h2)
      have h0 := (hk.side_disj (b, x)).resolve_right (by rw [hsub _ _ hfc]; nofun)
      show (((FLock.side L m rL rH).heap (b, x)).map (·.cell)).or
        (((FLock.side L m rL rH).gh.share (b, x)).cell.map (·.cell)) = none
      rw [h0, hk.side_share (lR_share W _), SCell.cell_zero]; rfl
  obtain ⟨-, hk'⟩ := FLock.Pair.Keeps.stepIn hk (G' := G) (rX' := rX)
    (FStepIn.recordAt_of (kind := .read) (hcs ▸ ht) hside hb (fun h => nomatch h)) (fun _ h => h)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => ⟨rfl, rfl⟩) (fun _ h => h) hk.facts.pdisj
    hk.xdisj hk.xoff
  exact ⟨sB, rL, rH, rX, rfl, hsB, hk', hu.read hIo hin ht hcs hn⟩

/-! ## Liveness

A writer asleep in the semaphore's wait holds the outer mutex at `holdsAway`. With the count `0`
and no signal on its way, it waits for a reader (the resource is not posted, so one is at `rd` or
`rp`), and that reader is not asleep: it is not on the outer mutex's lock path (`rdm`), `away`
from the outer mutex it sleeps at most at the semaphore's mutex (`mal`), whose waiter is live, and
a holder at `holdsAway` sleeps at the semaphore's mutex or at the epoch, where only the writer
sleeps (`wt`). -/

section
variable {Tgt : Type} {P : Proto Tgt γ} {okS : γ → Prop}
  (inv : ∀ G m, P.inv G m ↔ ∃ rX, M.Inv G rX m ∧ FLock.Pair.U L (W.Base E Sz K) G rX m)
  (hs : S.Fits P (FLock.Pair.U M (W.Base E Sz K)) okS)
  (kfin : ∀ g, P.fin g → W.ph g = .out) (kjoins : ∀ g, P.joins g → W.ph g = .out)
  (hnest : ∀ p, M.nest p → p = L.ptr ∨ p = C.Ep.ptr)
include inv hs kfin kjoins hnest

/-- **The writer asleep at the semaphore with the count `0` is not in a deadlock**
(`Fits.ofProduct`'s `wlive`; section doc). -/
theorem wlive {t : ThreadId} {m : Mem} (hw : W.ph (G t) = .ww) (hi : P.inv G m)
    (hc0 : S.cnt G = 0) : P.Live t G m := by
  intro _ hall
  obtain ⟨rX, hM, sB, rL, rH, rX₀, rfl, hsB, hk, hu⟩ := (inv G m).mp hi
  obtain ⟨rXL, hL, hUL⟩ := (hs.inv G m).mp hi
  have hnp : ¬ RwPosted W.ph G := fun h => by rw [W.cnt_posted G h] at hc0; cases hc0
  obtain ⟨u, hur⟩ : ∃ u, (W.ph (G u)).isRd = true ∨ (W.ph (G u)).isRp = true :=
    Classical.byContradiction fun hne => hnp ⟨⟨t, hw⟩,
      fun u => Bool.eq_false_iff.mpr fun h => hne ⟨u, .inl h⟩,
      fun u => Bool.eq_false_iff.mpr fun h => hne ⟨u, .inr h⟩⟩
  have hne : W.ph (G u) ≠ .out := fun e => by rw [e] at hur; rcases hur with h | h <;> cases h
  rcases hall u (hu.winv.ex u hne) with hf | hq | hj
  · exact hne (kfin _ hf)
  · by_cases hlw : L.ph (G u) = .wait
    · exact FLock.Fits.live hs.toFits hL hUL hlw hq hall
    have hm := hu.rdm u hur
    by_cases hma : M.ph (G u) = .away
    · have hl := hu.mal u hur hma
      have h0 := hL.w.notQ (t := u) hlw hl.1 hl.2
      rw [h0] at hq; cases hq
    by_cases hmh : M.ph (G u) = .holdsAway
    · obtain ⟨k, hkm, -, p, hpn, hpk⟩ := hM.w.nestQ hmh hq
      rcases hnest p hpn with rfl | rfl
      · have := S.hasWord
        obtain rfl : k = L.key m := Option.some.inj (hpk.symm.trans hL.w.blk.keyAt)
        rcases hL.w.fq _ hkm with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
        · exact hlw h
        · exact absurd rfl h
        · exact absurd rfl h
      · obtain rfl : k = C.Ep.key m :=
          Option.some.inj (hpk.symm.trans (hu.sub.1.2 C.Ep (.inr rfl)).1.keyAt)
        obtain ⟨i, jr, e, hreg, -⟩ := hu.sub.1.1.q _ hkm rfl
        have hww := hu.wt u (hu.sub.2.wt u (by rw [hreg]; rfl))
        rw [hww] at hur; rcases hur with h | h <;> cases h
    · have h0 := hM.w.notQ (t := u) hm.2 hma hmh
      rw [h0] at hq; cases hq
  · exact hne (kjoins _ hj)

/-- **A holder of the outer mutex asleep at another futex is not in a deadlock** (`fitsM`'s
`holdLive`): it sleeps at the semaphore's mutex, whose waiter is live, or at the epoch as the
registered writer: then a signal is on its way (`FLock.Fits.liveC`), the count is not `0`
(`FSem.Fits.live`), or a reader runs (`wlive`). -/
theorem holdLiveM : ∀ G rX m v, M.Inv G rX m → FLock.Pair.U L (W.Base E Sz K) G rX m →
    M.ph (G v) = .holdsAway → P.Live v G m := by
  intro G rX m v hM hU hv hq hall
  have hi : P.inv G m := (inv G m).mpr ⟨rX, hM, hU⟩
  obtain ⟨sB, rL, rH, rX₀, rfl, hsB, hk, hu⟩ := hU
  obtain ⟨rXL, hL, hUL⟩ := (hs.inv G m).mp hi
  obtain ⟨k, hkm, -, p, hpn, hpk⟩ := hM.w.nestQ hv hq
  rcases hnest p hpn with rfl | rfl
  · have := S.hasWord
    obtain rfl : k = L.key m := Option.some.inj (hpk.symm.trans hL.w.blk.keyAt)
    have hlw : L.ph (G v) = .wait := by
      rcases hL.w.fq _ hkm with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact h
      · exact absurd rfl h
      · exact absurd rfl h
    exact FLock.Fits.live hs.toFits hL hUL hlw hq hall
  · obtain rfl : k = C.Ep.key m :=
      Option.some.inj (hpk.symm.trans (hu.sub.1.2 C.Ep (.inr rfl)).1.keyAt)
    obtain ⟨i, jr, e, hreg, -⟩ := hu.sub.1.1.q _ hkm rfl
    by_cases hp : 0 < FCond.sOf (C.lastS m) ∨ ∃ x, (C.ph (G x)).sig
    · exact hs.toC.toFits.liveC hi hp hq hall
    by_cases hz : S.cnt G = 0
    · exact wlive inv hs kfin kjoins hnest
        (hu.wt v (hu.sub.2.wt v (by rw [hreg]; rfl))) hi hz hq hall
    · exact FSem.Fits.live hs.toFits hi (by rw [hreg]; rfl)
        (Nat.eq_zero_of_not_pos fun h => hp (.inl h)) hz hq hall

end

/-! ## The protocol from the base

Every obligation of `fitsM`, `fitsS` and `Fits.ofProduct` at `U₀ := Base` is one theorem above.
The client gives the protocol's invariant as the product at the base (`inv`), where an ended or
joining thread is (`finM` … `kjoins`), the laws of its `ok` predicates and of the places next to
each other (as `fitsM` and `fitsS` take them), the nests of the two mutexes (the outer mutex's
is the semaphore's mutex and the epoch; the semaphore's mutex has none), that the protected
resource has no byte of the condition's words (`hRoff`), and that its read-shared bytes are none
of the bytes the lock's code changes (`hIo`). -/

section
variable {Tgt : Type} {P : Proto Tgt γ} {okM okS : γ → Prop}

/-- **The reader/writer protocol at the base** (section doc; ledger #two-lock-product, item (5)):
`Fits.ofProduct` over `fitsM` and `fitsS` at `U₀ := Base`. -/
theorem fits
    (inv : ∀ G m, P.inv G m ↔ ∃ rX, M.Inv G rX m ∧ FLock.Pair.U L (W.Base E Sz K) G rX m)
    (finM : ∀ g, P.fin g → M.ph g = .gone) (joinsM : ∀ g, P.joins g → M.ph g = .out)
    (finL : ∀ g, P.fin g → L.ph g = .gone) (joinsL : ∀ g, P.joins g → L.ph g = .out)
    (kfin : ∀ g, P.fin g → W.ph g = .out ∧ S.place.ph g = (.out, .out))
    (kjoins : ∀ g, P.joins g → W.ph g = .out ∧ S.place.ph g = (.out, .out))
    (okM_set : ∀ g a, okM (W.set g a) ↔ okM g) (okM_m : ∀ g p h, okM (M.set g p h) ↔ okM g)
    (okM_part : ∀ g r, okM (M.setPart g r) ↔ okM g) (okM_l : ∀ g q h, okM (L.set g q h) ↔ okM g)
    (okS_set : ∀ g a, okS (W.set g a) ↔ okS g) (okS_m : ∀ g q h, okS (M.set g q h) ↔ okS g)
    (okS_part : ∀ g r, okS (M.setPart g r) ↔ okS g)
    (okS_l : ∀ g p h, okS (L.set g p h) ↔ okS g) (okS_lpart : ∀ g r, okS (L.setPart g r) ↔ okS g)
    (okS_b : ∀ g, okS g → (C.ph g).busy = false)
    (okS_s : ∀ g, okS g → S.ph g = .out ∨ S.ph g = .wt)
    (okS_calm : ∀ g p q, S.prim.calm p → S.prim.calm q →
      (okS (S.place.set g p) ↔ okS (S.place.set g q)))
    (hnM : M.nest L.ptr) (hnE : M.nest C.Ep.ptr)
    (hnest : ∀ p, M.nest p → p = L.ptr ∨ p = C.Ep.ptr) (hnL : ∀ p, ¬ L.nest p)
    (hRoff : ∀ xs r l, W.R xs r → (C.S.In l ∨ C.Ep.In l) → r.heap l = none)
    (hIo : ∀ r l, E.Io r → W.Lk l → r.heap l = none)
    (mph_w : ∀ g p, M.ph (W.place.set g p) = M.ph g)
    (mpart_w : ∀ g p, M.part (W.place.set g p) = M.part g)
    (mheld_w : ∀ g p, M.held (W.place.set g p) = M.held g)
    (ph_m : ∀ g q h, W.place.ph (M.set g q h) = W.place.ph g)
    (set_m : ∀ g p q h, W.place.set (M.set g q h) p = M.set (W.place.set g p) q h)
    (ph_mpart : ∀ g r, W.place.ph (M.setPart g r) = W.place.ph g)
    (set_mpart : ∀ g p r, W.place.set (M.setPart g r) p = M.setPart (W.place.set g p) r)
    (lph : ∀ g q, L.ph (S.place.set g q) = L.ph g)
    (lpart : ∀ g q, L.part (S.place.set g q) = L.part g)
    (lheld : ∀ g q, L.held (S.place.set g q) = L.held g)
    (lR : ∀ G t q r, L.R G r → L.R (upd G t (S.place.set (G t) q)) r)
    (ph_l : ∀ g q h, S.place.ph (L.set g q h) = S.place.ph g)
    (set_l : ∀ g p q h, S.place.set (L.set g q h) p = L.set (S.place.set g p) q h)
    (ph_lpart : ∀ g r, S.place.ph (L.setPart g r) = S.place.ph g)
    (set_lpart : ∀ g p r, S.place.set (L.setPart g r) p = L.setPart (S.place.set g p) r)
    (mph_s : ∀ g q, M.ph (S.place.set g q) = M.ph g)
    (mheld_s : ∀ g q, M.held (S.place.set g q) = M.held g) :
    W.Fits P (FLock.Pair.U L (W.Base E Sz K)) (FLock.Pair.U M (W.Base E Sz K)) okM okS := by
  have hs : S.Fits P (FLock.Pair.U M (W.Base E Sz K))
      (fun g => okS g ∧ (M.ph g = .away ∨ M.ph g = .holdsAway)) :=
    fitsS W inv finL joinsL (fun g h => (kfin g h).2) (fun g h => (kjoins g h).2) okS_l okS_lpart
      okS_s okS_calm hnM
      (fun G rL rH rX m m' t p h hok hma hn hL _ hu hst hrel _ =>
        hu.stableS hL hst hn hrel (okS_b _ hok) (okS_s _ hok) hma ph_l)
      (fun G rX m t _ hu => hu.atStop t) (stepL ph_mpart) (fun _ _ _ hu => hu.sub)
      lph lpart lheld lR ph_l set_l ph_lpart set_lpart mph_s mheld_s
      (fun _ _ _ _ hu hw => hu.hsleep hnE hw)
      (fun t G G' rX rX' m m' sB rL rH rX₀ rX₀' hst he he' hsh hsB hk hk' hu =>
        hu.sstep hst he he' hsh hsB hk hk' hRoff hIo mph_s lph lpart ph_l ph_mpart)
      (fun _ _ _ _ hi _ hv => FLock.holdLive_none hnL hi hv)
      (FCond.Win1.win fun _ _ _ hu => hu.win)
  have kfin' : ∀ g, P.fin g → W.ph g = .out := fun g h => (kfin g h).1
  have kjoins' : ∀ g, P.joins g → W.ph g = .out := fun g h => (kjoins g h).1
  have hm : M.Fits W.prim P (FLock.Pair.U L (W.Base E Sz K))
      (fun g => okM g ∧ L.ph g = .away ∧ W.prim.calm (W.place.ph g)) :=
    fitsM inv finM joinsM kfin kjoins okM_set okM_m okM_part
      (fun G rL rH rX m m' t p h _ hla hcalm hn hen hM hk hu hst _ _ =>
        hu.stableM hM hk hst hn hen hla hcalm ph_m)
      (fun G rX m t _ hu => hu.atStop t) (stepM ph_mpart) (fun _ _ _ hu => hu.winv)
      mph_w mpart_w mheld_w ph_m set_m ph_mpart set_mpart
      (fun t G G' rX rX' m m' sB rL rH rX₀ rX₀' rY rY' hst _ he' _ hk _ hu hI' e e' hmv =>
        hu.wstep hst he' hk.facts.w hI' e e' hmv hRoff hIo)
      (holdLiveM inv hs kfin' kjoins' hnest)
  have mph_set : ∀ g a, M.ph (W.set g a) = M.ph g := fun g a =>
    (congrArg M.ph (prim_set (W := W) g a)).symm.trans (mph_w g _)
  exact Fits.ofProduct hm hs okM_set okS_set okS_m okS_part okM_l
    (fun G rX m t g _ _ hg hu => mnap ph_m hg hu)
    (fun G rX m t g hw hl hg hu => munnap ph_m hw hl hg hu)
    (fun G rX m t g hl hg hu => lmove ph_l (.inl hl) (.inr rfl) hg hu)
    (fun G rX m t g hl hg hu => lmove ph_l (.inr hl) (.inl rfl) hg hu)
    (fun G rX m t g hg hl hu => maway ph_m hg hl hu)
    (fun G rX m t g hg hl hu => munaway ph_m hg hl hu)
    (fun G rL rH rX m t g h₁ h₂ r sh sc hw hcnt _ _ hu _ _ hS hC =>
      utake mph_s lph ph_l mph_set ph_mpart hw hcnt hu hS hC)
    (fun G rL rH rX m t g r₀ rc h₁ h₂ sh sc hw hu _ _ hS hC =>
      upost mph_s lph ph_l mph_set ph_mpart hw hu hS hC)
    (fun _ _ _ u hu h => hu.wt u h)
    (fun t G₁ m₁ hw _ _ hi _ _ hc0 => wlive inv hs kfin' kjoins' hnest hw hi hc0)

/-- **A read of the program's read-shared bytes, for every client at the base**
(`FLock.Fits.wp_readRest` at the outer mutex's view, with its obligations from the base): a thread
that has not ended loads the value `v` that the region's bytes at `p` decode to (`hbytes`, for
every resource with `E.Io`), where `E.Rg` covers the read (`hcov`). The bytes are in the rest
(`cl`), the region is read-shared (`cl`), and the record keeps the rest (`readU`). -/
theorem wp_readIo {US : (ThreadId → γ) → Res → Mem → Prop}
    (hF : W.Fits P (FLock.Pair.U L (W.Base E Sz K)) US okM okS)
    (hIo : ∀ r l, E.Io r → W.Lk l → r.heap l = none)
    {T : Type} [Enc T] {p : Ptr} {b : BlockId} {a : Nat} {v : T} (hpb : p.block = some b)
    (hn : 0 < Enc.size T)
    (hbytes : ∀ r₀, E.Io r₀ → ∃ r A S K' bs, up (bytesAt p A S K' bs) r ∧
      (∀ l fc, r.heap l = some fc → r₀.heap l = some fc) ∧ bs.size = Enc.size T ∧
      Enc.decode bs = pure v ∧ (A + p.off.toNat) % a = 0 ∧ K' ≠ .constGlobal)
    (hcov : Conc.Covers E.Rg b p.off.toNat (Enc.size T))
    {G G' : ThreadId → γ} {t : ThreadId} {m : Mem} {d : Nat}
    {Q : T → (ThreadId → γ) → Mem → Nat → Prop}
    (hi : P.inv G' m) (hc : m.current = t) (hg : M.ph (G' t) ≠ .gone)
    (h : ∀ m', m'.current = t → m'.threads = m.threads → P.inv G' m' → Q v G m' d) :
    P.WP t (ConcM.liftMem (load T a p) : ConcM Tgt T) Q G m d := by
  have hin : ∀ r₀, E.Io r₀ → ∀ x, p.off.toNat ≤ x → x < p.off.toNat + Enc.size T →
      r₀.heap (b, x) ≠ none := fun r₀ h₀ x h1 h2 => by
    obtain ⟨r, A, S, K', bs, hr, hsub, hbs, -⟩ := hbytes r₀ h₀
    obtain ⟨fc, hfc⟩ := Option.ne_none_iff_exists'.mp
      ((up_bytesAt_some hr hpb (b, x)).mpr ⟨rfl, h1, by rw [hbs]; exact h2⟩)
    rw [hsub _ _ hfc]; nofun
  exact hF.m.wp_readRest hpb hn
    (fun G rXA m hU => by
      obtain ⟨sB, rL, rH, rX, rfl, hsB, hk, hu⟩ := hU
      obtain ⟨r₀, hr₀, hsub₀⟩ := hu.cl.io
      obtain ⟨r, A, S, K', bs, hr, hsub, h3, h4, h5, h6⟩ := hbytes r₀ hr₀
      refine ⟨r, A, S, K', bs, hr, fun l fc hl => ?_, h3, h4, h5, h6⟩
      have hx := hsub₀ l fc (hsub l fc hl)
      show (sB.heap l).or (rX.heap l) = some fc
      rw [(hsB.disj hk.side_disj l).resolve_right (by rw [hx]; nofun), hx]; rfl)
    (fun G rXA m hU => by
      obtain ⟨_, _, _, _, _, _, _, hu⟩ := hU
      exact hu.cl.sh)
    hcov (fun G rXA m hU ht _ hcs => readU hU hIo hin ht hcs hn) hi hc hg h

end

/-! ## The writer's client part -/

/-- **The writer changes its client part** while it holds the resource (at `wr`): thread `t` gets
the ghost value `g'` with the same places and part; the program gives its threads' fact at the new
client parts. The resource is in its part, so the rest holds none of it (`FreeRes` at `Busy`), no
thread is a reader or carries the resource, and the semaphore's pool is empty: the rwlock's
invariant by `Inv.relabelBusy` (the resource is away from the rest before and after). -/
theorem setX {t : ThreadId} {g' : γ} (hu : W.Base E Sz K G rX m) (hw : W.ph (G t) = .wr)
    (hwp : W.place.ph g' = W.place.ph (G t)) (hpart : M.part g' = M.part (G t))
    (hm : M.ph g' = M.ph (G t)) (hl : L.ph g' = L.ph (G t))
    (hT : E.T (W.xs (upd G t g')) m.threads) : W.Base E Sz K (upd G t g') rX m := by
  obtain ⟨⟨hC, hW⟩, hS⟩ := hu.sub
  have wph : W.ph g' = W.ph (G t) := congrArg Prod.fst hwp
  have spl : S.place.ph g' = S.place.ph (G t) := congrArg Prod.snd hwp
  have cph : C.ph g' = C.ph (G t) := congrArg Prod.fst spl
  have sph : S.ph g' = S.ph (G t) := congrArg Prod.snd spl
  have hup : ∀ {α : Type} (f : γ → α), f g' = f (G t) → ∀ u, f (upd G t g' u) = f (G u) :=
    fun f hf u => by
      by_cases e : u = t
      · rw [e, upd_self, hf]
      · rw [upd_ne _ _ e]
  have hwph := hup W.ph wph
  have hcl : ∀ u : Nat, VClock.le (m.clocks[u]!) (m.clocks[u]!) = true := fun _ => VClock.le_refl _
  have hpv : S.cnt (upd G t g') = S.cnt G := cnt_congr hwph
  have hheld : ∀ u, (L.ph (G u)).held = true → (L.ph (upd G t g' u)).held = true := fun u hh => by
    rw [hup L.ph hl u]; exact hh
  have hlgone : ∀ u, L.ph (upd G t g' u) ≠ .gone → L.ph (G u) ≠ .gone := fun u hg => by
    rwa [hup L.ph hl u] at hg
  -- no thread carries the resource: it would wait for a writer at `ww`, and `t` is the writer
  have hnrp : ∀ u, (W.ph (upd G t g' u)).isRp = false := fun u => by
    rw [hwph u]
    cases h : (W.ph (G u)).isRp
    · rfl
    · obtain ⟨-, ⟨w, hww⟩, -⟩ := hu.winv.rp u h
      have e := hu.winv.one w t (by rw [hww]; rfl) (by rw [hw]; rfl)
      rw [e, hw] at hww; cases hww
  exact {
    cl := hu.cl.relabel hT
    winv := hu.winv.relabelBusy (fun u => by rw [hwph u]) (fun u => by rw [hwph u])
      (fun u => by rw [hwph u]) (fun u h => by rwa [hwph u] at h) (hup M.ph hm)
      (fun u h => hu.winv.wr u (by rwa [hwph u] at h)) hnrp (.inl ⟨t, hw⟩)
      (.inl ⟨t, by rw [hwph t]; exact hw⟩)
    sub := ⟨⟨hC.other (t := t) (g' := g') cph (fun _ => hl) (fun _ ha => by rw [hl]; exact ha)
        (by rw [S.sx_iff, S.sx_iff, sph]; exact id) rfl rfl rfl rfl rfl
        (fun w hw _ => .inl hw) (fun _ _ _ h => h) (Nat.le_refl _) hcl,
      fun V hV => (hW V hV).imp_left (·.anti (FCond.Live.of_upd (.congr cph hl)))⟩,
      hS.mono (G' := upd G t g') (hup S.ph sph) (hup C.ph cph) hpv
        (fun u hp => by rw [hup L.ph hl u]; exact hS.pst u hp)
        (fun u hh => .inl (hheld u hh)) hcl (fun _ h => h) rfl hlgone (fun w hw => .inl hw) rfl
        rfl⟩
    win := hu.win.keep (hup C.ph cph) rfl rfl (hu.win.ehb.step
      (fun _ hc => hc.mono (fun u hh => .inl (hheld u hh)) hcl (fun _ h => h) rfl hlgone)
      (.inl rfl))
    shares := hu.shares.congr hwph (fun _ hv => hv) fun v l => by rw [hup M.part hpart]
    pin := hu.pin
    wt := fun u hq => by rw [hwph u]; exact hu.wt u (by rwa [hup S.ph sph u] at hq)
    nap := fun u hq => by
      rw [hup M.ph hm u]
      exact hu.nap u (by rwa [hup L.ph hl u, hup S.place.ph spl u] at hq)
    live := hu.live
    rdm := fun u hr => by
      rw [hup M.ph hm u]
      exact hu.rdm u (by rwa [hwph u] at hr)
    mal := fun u hr ha => by
      rw [hup M.ph hm u] at ha
      rw [hup L.ph hl u]
      exact hu.mal u (by rwa [hwph u] at hr) ha }

/-- **The invariant of a protocol with the reader/writer lock, after the writer changed its
client part** (`setX` under the two-lock product: `FLock.Inv.congrG`, `FLock.Pair.U_relabel`):
thread `t` at `wr` goes from `g` to `g'` with the same places, part and held resources at both
mutexes. No thread is at `ww` (`Inv.one`), so the resource is not posted and the semaphore's pool
is empty before and after. -/
theorem inv_setX {t : ThreadId} {g g' : γ}
    (hi : ∃ rX, M.Inv (upd G t g) rX m ∧ FLock.Pair.U L (W.Base E Sz K) (upd G t g) rX m)
    (hw : W.ph g = .wr) (hwp : W.place.ph g' = W.place.ph g)
    (hmp : M.ph g' = M.ph g) (hmh : M.held g' = M.held g) (hpart : M.part g' = M.part g)
    (hlp : L.ph g' = L.ph g) (hlh : L.held g' = L.held g)
    (hT : E.T (W.xs (upd G t g')) m.threads) :
    ∃ rX, M.Inv (upd G t g') rX m ∧ FLock.Pair.U L (W.Base E Sz K) (upd G t g') rX m := by
  obtain ⟨rX, hM, hU⟩ := hi
  have hwph : ∀ u, W.ph (upd G t g' u) = W.ph (upd G t g u) :=
    congrFun (upd_map W.ph G t (congrArg Prod.fst hwp))
  have hone : ∀ u, W.ph (upd G t g u) ≠ .ww := by
    obtain ⟨_, _, _, _, _, _, _, hb⟩ := hU
    intro u hu
    have e := hb.winv.one u t (by rw [hu]; rfl) (by rw [upd_self, hw]; rfl)
    rw [e, upd_self, hw] at hu; cases hu
  have hnp : ∀ G₁ : ThreadId → γ, (∀ u, W.ph (G₁ u) ≠ .ww) → ¬ RwPosted W.ph G₁ :=
    fun _ h hp => by
      obtain ⟨⟨u, hu⟩, -⟩ := hp
      exact h u hu
  have hR : ∀ r, L.R (upd G t g) r → L.R (upd G t g') r := fun r h => by
    rw [S.R_cnt (upd G t g)] at h
    rw [S.R_cnt (upd G t g'), cnt_congr hwph]
    refine sep_mono_right (fun r' h' => ?_) h
    rw [W.pool_idle _ (hnp _ hone)] at h'
    rw [W.pool_idle _ (hnp _ fun u => by rw [hwph u]; exact hone u)]
    exact h'
  have hM' : M.Inv (upd G t g') rX m := hM.congrG
    (fun u => ⟨congrFun (upd_map M.ph G t hmp) u, congrFun (upd_map M.part G t hpart) u,
      congrFun (upd_map M.held G t hmh) u⟩)
    (fun r h => by rw [W.mR] at h ⊢; exact h)
  refine ⟨rX, hM', FLock.Pair.U_relabel hU hlp hlh hR (fun rL hf => ?_)
    (fun sB rL rH rX₀ _ _ _ hb => ?_)⟩
  · have h := hf.pdisj t
    rw [upd_self] at h
    rw [← W.pair.part, hpart, W.pair.part]; exact h
  · have h := hb.setX (t := t) (g' := g') (by rw [upd_self]; exact hw)
      (by rw [upd_self]; exact hwp) (by rw [upd_self]; exact hpart)
      (by rw [upd_self]; exact hmp) (by rw [upd_self]; exact hlp) (by rw [upd_upd]; exact hT)
    rwa [upd_upd] at h

/-! ## The lock's block and the program's threads -/

/-- **The lock's block is live, with the base's size and kind** (`FLock.Inv.pinned` at the base's
pin). -/
theorem inv_blk (hi : ∃ rX, M.Inv G rX m ∧ FLock.Pair.U L (W.Base E Sz K) G rX m) :
    ∃ blk, m.blocks[W.st.b]? = some blk ∧ blk.live = true ∧ blk.bytes.size = Sz ∧
      blk.kind = K := by
  obtain ⟨rX, hM, sB, rL, rH, rX₀, rfl, -, -, hb⟩ := hi
  obtain ⟨blk, h1, h2, h3, h4, -⟩ := hM.pinned (Res.Pins.right hb.pin)
  exact ⟨blk, h1, h2, h3, h4⟩

/-- The program's threads' fact, from the invariant. -/
theorem inv_thr (hi : ∃ rX, M.Inv G rX m ∧ FLock.Pair.U L (W.Base E Sz K) G rX m) :
    E.T (W.xs G) m.threads := by
  obtain ⟨rX, hM, sB, rL, rH, rX₀, rfl, -, -, hb⟩ := hi
  exact hb.cl.thr

/-- **The invariant gives the environment of the program's sync objects** (`Proto.Gives`). -/
theorem inv_env (hi : ∃ rX, M.Inv G rX m ∧ FLock.Pair.U L (W.Base E Sz K) G rX m) :
    m.Knows E.env := by
  obtain ⟨rX, hM, sB, rL, rH, rX₀, rfl, -, -, hb⟩ := hi
  exact hb.cl.kn.mono hM.rest_know.right

end Base

end FRw

end Zig
