import Proofs.Threadsync.WaitGroup.Protocol
import Proofs.Shared.GroupRounds.Facts
import ZigLean.Sep.Sync.LockBack

/-!
# The protocol of a wait group that is used twice

`main` stores a `Tally` (the group's state at 0, its event at 8, a mutex at 16, a counter at 20), uses
the group for one task, **resets it** and uses it for a second task (`Facts.lean`). This file ties the
rounds to the memory, as a client of the contracts of the mutex (`MutexImpl`), the event (`EventImpl`)
and the group (`WaitGroupImpl`); the `Tally`'s layout is `threadsync.waitGroup`'s
(`Proofs/Threadsync/WaitGroup/Protocol.lean`: `st`, `WG`, `EV`, `Layout`).

- **The group** (`Gp`): `main` and each task before its finish may access the state (`Ph.lv`); `main`
  is in `reset` (`FGroup.rs`) at `rs`.
- **The event** (`E`): `main` may wait from an `add(1)` that read a pending finish until the reset
  (`X.wk`), a task at `st` may set, and `main` may reset at `rs` (and look at the event at `zr`).
- **The lock during the reset** (`U.lg`, `U.bk`): a waiter whose wait slept keeps the waiter's role
  until the event's reset, but the store of 0 clears the waiting bit before that; so `main` is `gone`
  for the lock at `rs` (`FGroup.Fits.waiter_out`). There no thread runs the lock's code, and the
  invariant keeps what `main` needs to come back (`LockWord.Returns`).
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn
open Threadsync.WG (Layout WG EV BoxW st wg_box ev_box wg_ev)

namespace Zig.GroupRounds

/-- A thread's ghost value: its place in the lock, and `X`. -/
abbrev Gh := FLG × X

/-- The threads that run the lock's code: out of the event's code, and not a task while it holds
the mutex for its own steps. -/
def ok (g : Gh) : Prop := g.2.e = .out ∧ g.2.ph ≠ .hl

/-- **A place that is `gone` for the lock**: no thread yet, a task after its finish, `main` in the
group's reset. -/
def Ph.off : Ph → Bool
  | .none | .rs | .st | .fin => true
  | _ => false

theorem Ph.off_of {p : Ph} (h : p.lv = false) : p.off = true := by
  cases p <;> first | rfl | exact absurd h (by decide)

theorem Ph.wr_rs {p : Ph} (h : p.wr = true) (hw : p.wa = false) : p = .rs := by
  cases p <;> first | rfl | exact absurd h (by decide) | exact absurd hw (by decide)

theorem Ph.wa_run {p : Ph} (h : p.wa = true) : p.run = true := by
  cases p <;> first | rfl | exact absurd h (by decide)

variable [StructSite]

/-- The counter holds what the tasks added. -/
def R (Y : ThreadId → X) : FAssn :=
  up (pts (sPtr.add 20) 4 (BitVec.ofNat 32 ((Y 1).cnt + (Y 2).cnt)))

/-- The mutex: bytes 16..20 of the `Tally`, with the contended value of `Lo`. -/
abbrev L (Lo : Layout) : FLock Gh := FLock.prod StructSite.b 16 R Lo.c Lo.c_ok

theorem evKey_ne {Lo : Layout} (m : Mem) : EV.key m ≠ (L Lo).key m :=
  Mem.wordKey_ne_off (o := 8) (o' := 16) (by decide) (by decide) (by decide) false false

/-- The group's event (module doc). -/
def E : FEvent Gh where
  W := EV
  ph g := g.2.e
  set g p := (g.1, { g.2 with e := p })
  ph_set _ _ := rfl
  set_set _ _ _ := rfl
  set_self _ := rfl
  wx g := g.2.wk = true
  wx_set _ _ := Iff.rfl
  sx g := g.2.ph = .st
  sx_set _ _ := Iff.rfl
  rx g := g.2.ph = .rs ∨ g.2.ph = .zr
  rx_set _ _ := Iff.rfl

/-- The live set of the group's state. -/
def WLive (g : Gh) : Prop := g.2.ph.lv = true

/-- The live set of the event's word: the group's, and the event's own (`FEvent.Live`). -/
def ELive (g : Gh) : Prop := WLive g ∨ E.Live g

/-- The live sets read only the places outside the lock. -/
theorem Live_snd {g g' : Gh} (h : g'.2 = g.2) : E.Live g' ↔ E.Live g := by
  show ((g'.2.wk = true ∨ g'.2.ph = .st ∨ g'.2.ph = .rs ∨ g'.2.ph = .zr) ∧ ¬ g'.2.e.Setting) ↔
    ((g.2.wk = true ∨ g.2.ph = .st ∨ g.2.ph = .rs ∨ g.2.ph = .zr) ∧ ¬ g.2.e.Setting)
  rw [h]

theorem WLive_snd {g g' : Gh} (h : g'.2 = g.2) : WLive g' ↔ WLive g := by unfold WLive; rw [h]

theorem ELive_snd {g g' : Gh} (h : g'.2 = g.2) : ELive g' ↔ ELive g := by
  unfold ELive; rw [WLive_snd h, Live_snd h]

/-- The counter's bytes. -/
def cntV : Heap := fun l =>
  if l.1 = StructSite.b ∧ 20 ≤ l.2 ∧ l.2 < 24 then some ⟨.int 0, 0, 0, .stack⟩ else none

theorem cntV_ne {l : Zig.Loc} (h : cntV l ≠ none) : l.1 = StructSite.b ∧ 20 ≤ l.2 ∧ l.2 < 24 :=
  Classical.byContradiction fun hn => h (ite_eq_right hn)

/-- The rest of the invariant (module doc). -/
structure U (Lo : Layout) (G : ThreadId → Gh) (rX : Res) (m : Mem) : Prop where
  rest : st.Rest rX m
  blk : st.BlkOk m
  wg : WG.Ok m (fun u => WLive (G u))
  ev : EV.Ok m (fun u => ELive (G u))
  einv : E.Inv (L Lo) G m
  /-- A thread waits only at the mutex or the event. -/
  q : ∀ w ∈ m.waiters, w.2 = (L Lo).key m ∨ w.2 = EV.key m
  shape : Shape (fun u => (G u).2) m
  facts : Facts (fun u => (G u).2) (WG.hist m) (EV.hist m) m.clocks
  /-- A thread at such a place is `gone` for the lock. -/
  lg : ∀ u, (G u).2.ph.off = true → (G u).1.ph = .gone
  /-- `main` may come back to the lock after the reset. -/
  bk : (G 0).2.ph = .rs → (L Lo).Returns 0 m cntV

/-- The protocol, in strict mode; `taskOf` reads a task's argument from a spawn target. -/
def proto {Tgt : Type} (Lo : Layout) (taskOf : Tgt → Option Ptr) : Proto Tgt Gh where
  inv G m := ∃ rX, (L Lo).Inv G rX m ∧ U Lo G rX m
  init tgt g := taskOf tgt = some sPtr ∧ ∃ rp, plain rp ∧ g = (⟨.out, rp, rnil⟩, { ph := .lk })
  fin g := g.1.ph = .gone ∧ g.2.ph = .fin ∧ g.2.e = .out ∧ ∀ l, g.1.part.shared l = none
  strict := true
  joins g := g.1.ph = .out ∧ (g.2.ph = .e2 ∨ g.2.ph = .j1) ∧ g.2.e = .out

variable {Lo : Layout} {Tgt : Type} {taskOf : Tgt → Option Ptr}

/-- **The protocol gives the environments of the sync objects**, from the globals in its rest. -/
theorem gives : (proto Lo taskOf).Gives StructSite.env :=
  fun _ _ ⟨_, hi, hu⟩ => hu.rest.knows hi

/-- The words are apart from the mutex's word. -/
theorem apG : WG.ApartL (L Lo).toLockWord := .inr (.inr (by simp [WG, L, FLock.prod]))
theorem apE : EV.ApartL (L Lo).toLockWord := .inr (.inr (by simp [EV, L, FLock.prod]))

theorem box_notL {l : Zig.Loc} (h : BoxW l) : ¬ (L Lo).In l := fun ⟨_, h2, _⟩ => by
  have h2' : 16 ≤ l.2 := h2
  have := h.2
  omega

namespace U

variable {G G' : ThreadId → Gh} {rX rX' : Res} {m m' : Mem} {t : ThreadId}

/-! ## The places of the lock and of the event -/

/-- During the reset every thread is `gone` for the lock. -/
theorem gone_rs (hu : U Lo G rX m) (h : (G 0).2.ph = .rs) (u : ThreadId) : (G u).1.ph = .gone := by
  refine hu.lg u ?_
  by_cases e : u = 0
  · subst e; rw [h]; rfl
  · refine Ph.off_of (Bool.eq_false_iff.mpr fun hl => e ?_)
    exact hu.facts.sole hu.shape (.inr (.inl h)) u hl

/-- A thread that is `gone` for the lock is in the event's code only as a setter. -/
theorem gone_out (hu : U Lo G rX m) {u : ThreadId} (hg : (G u).1.ph = .gone)
    (h : (G u).2.ph ≠ .st) : (G u).2.e = .out := Classical.byContradiction fun he => by
  rcases hu.einv.lp u he with h' | ⟨h', -⟩ | ⟨-, h'⟩
  · exact absurd (h'.symm.trans hg) (by decide)
  · exact h (hu.einv.sx u h')
  · exact absurd (h'.symm.trans hg) (by decide)

/-- `main` is a thread of the program that no thread joined. -/
theorem main_live (hu : U Lo G rX m) : WLive (G 0) := Ph.main_lv hu.shape.2.1

/-! ## Steps that keep the threads' places -/

/-- **`U` after a step that keeps the threads' places and the words' writes**, given the fields that
read the memory. -/
theorem congrX (hu : U Lo G rX m) (hX : ∀ u, (G' u).2 = (G u).2) (hhW : WG.hist m' = WG.hist m)
    (hhE : EV.hist m' = EV.hist m)
    (hclk : ∀ u : ThreadId, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true)
    (hth : m'.threads = m.threads) (rest : st.Rest rX' m') (blk : st.BlkOk m')
    (wg : WG.Ok m' (fun u => WLive (G u))) (ev : EV.Ok m' (fun u => ELive (G u)))
    (einv : E.Inv (L Lo) G' m') (hlg : ∀ u, (G u).2.ph.off = true → (G' u).1.ph = .gone)
    (hbk : (G 0).2.ph = .rs → (L Lo).Returns 0 m' cntV)
    (q : ∀ w ∈ m'.waiters, w.2 = (L Lo).key m' ∨ w.2 = EV.key m') : U Lo G' rX' m' := by
  have hY : (fun u => (G' u).2) = fun u => (G u).2 := funext hX
  refine ⟨rest, blk, wg.anti fun u h => (WLive_snd (hX u)).mp h,
    ev.anti fun u h => (ELive_snd (hX u)).mp h, einv, q, ?_, ?_, fun u h => ?_, fun h => ?_⟩
  · rw [hY]; exact hu.shape.congr hth (fun _ => rfl) fun _ h => h
  · rw [hY, hhW, hhE]; exact hu.facts.mono hclk
  · rw [hX u] at h; exact hlg u h
  · rw [hX 0] at h; exact hbk h

/-- A stop keeps `U`: it reads no current thread. -/
theorem atStop (t : ThreadId) (hu : U Lo G rX m) : U Lo G rX { m with current := t } :=
  hu.congrX (m' := { m with current := t }) (fun _ => rfl) rfl rfl (fun _ => VClock.le_refl _) rfl
    hu.rest hu.blk
    (hu.wg.fields_native (m' := { m with current := t }) rfl rfl rfl rfl fun _ => VClock.le_refl _).1
    (hu.ev.fields_native (m' := { m with current := t }) rfl rfl rfl rfl fun _ => VClock.le_refl _).1
    (hu.einv.frame (t := t) (fun _ _ => rfl) rfl rfl rfl rfl (fun _ => VClock.le_refl _)
      (Nat.le_refl _) id id hu.einv.fresh rfl rfl) hu.lg
    (fun h => (hu.bk h).step (m' := { m with current := t }) rfl (Nat.le_refl _)
      (fun _ => VClock.le_refl _) (fun _ _ h => h) fun _ h => .inl h) hu.q

end U

/-! ## The lock's steps -/

/-- **A step of the lock's code keeps `U`** (`FLock.Fits.stable`). -/
theorem stable (G : ThreadId → Gh) (rX : Res) (m m' : Mem) (t : ThreadId) (p : LPh) (h : Res)
    (hok : ok (G t)) (hn : ((L Lo).ph (G t)).next p = true) (_ : (L Lo).Inv G rX m)
    (hu : U Lo G rX m) (hs : (L Lo).Step t m m')
    (_ : (L Lo).ph (G t) = .holds → p ≠ .holds → (L Lo).Before m' (m.clocks[t]!))
    (_ : (L Lo).Transfer G rX m m' t p h) : U Lo (upd G t ((L Lo).set (G t) p h)) rX m' := by
  have hng : (G t).1.ph ≠ .gone := LPh.ne_gone_of_next hn
  obtain ⟨hwG, hhG⟩ := hu.wg.lockStep hs apG
  obtain ⟨hwE, hhE⟩ := hu.ev.lockStep hs apE
  refine hu.congrX (fun u => congrFun (FLock.snd_set G t p h) u) hhG hhE hs.clocks hs.threads
    (hu.rest.congr fun l hl => hs.heap (box_notL hl)) (hu.blk.lstep rfl hs) hwG hwE
    (hu.einv.lstep hu.ev apE (evKey_ne m) hok.1 (fun _ _ _ => rfl) (fun _ _ _ => Iff.rfl)
      (fun _ _ _ => Iff.rfl) hs) (fun u ho => ?_) (fun h => absurd (hu.gone_rs h t) hng)
    fun w hw => ?_
  · by_cases e : u = t
    · subst e; exact absurd (hu.lg u ho) hng
    · rw [upd_ne _ _ e]; exact hu.lg u ho
  · rw [hs.key, hu.ev.key_of_addrs hs.addrs]
    by_cases hl : w.2 = (L Lo).key m
    · exact .inl hl
    · exact hu.q w ((hs.waiters_mem w hl).mp hw)

/-! ## A native step on a thread's own part -/

/-- The bytes of the `Tally` below the mutex are live. -/
theorem box_live {G : ThreadId → Gh} {rX : Res} {m : Mem} (hu : U Lo G rX m) {l : Zig.Loc}
    (hl : BoxW l) : m.heap l ≠ none := by
  obtain ⟨b, x⟩ := l
  obtain ⟨h1, h2⟩ := hl
  simp only at h1 h2; subst h1
  obtain ⟨blk, hb, hlv, hs, hk⟩ := hu.blk
  rw [StructLo.heap_blk (b := StructSite.b) hb hlv hk (by rw [hs]; show x < 24; omega)]; nofun

/-- The frame of a step on a part with the mutex's word and the rest has the words' bytes. -/
theorem frame_box {G : ThreadId → Gh} {rX : Res} {m : Mem} (hu : U Lo G rX m) {l : Zig.Loc}
    (hl : BoxW l) : (rsum ((L Lo).wordR m) rX).heap.erase l ≠ none :=
  StructLo.frame_rest (StructLo.rest_W hu.rest (fun _ => box_live hu) hl)

/-- **A native step of `t` on its own part** (the second step of `FPrim.ofWords`) keeps `U`. -/
theorem U_own_native {G : ThreadId → Gh} {rY : Res} {m m' : Mem} {t : ThreadId} {r : Res}
    (hu : U Lo G (rsum (EV.cellsR m) rY) m) (hY : ∀ l, EV.In l → rY.heap l = none)
    (hs : FStepIn (rsum ((L Lo).wordR m) (rsum (EV.cellsR m) rY)).heap.erase m m')
    (hcW : ∀ l, EV.In l → (m'.heap l).map Cell.norm = (m.heap l).map Cell.norm)
    (hh : EV.hist m' = EV.hist m)
    (hL : (L Lo).Inv (upd G t ((L Lo).setPart (G t) r)) (rsum (EV.cellsR m') rY) m')
    (hbk : (G 0).2.ph = .rs → (L Lo).Returns 0 m' cntV) :
    U Lo (upd G t ((L Lo).setPart (G t) r)) (rsum (EV.cellsR m') rY) m' := by
  have hX : ∀ u, (upd G t ((L Lo).setPart (G t) r) u).2 = (G u).2 ∧
      (upd G t ((L Lo).setPart (G t) r) u).1.ph = (G u).1.ph := fun u => by
    by_cases e : u = t
    · subst e; rw [upd_self]; exact ⟨rfl, rfl⟩
    · rw [upd_ne _ _ e]; exact ⟨rfl, rfl⟩
  obtain ⟨hbk', hcs⟩ := hu.rest.word_cells hu.blk hL
  have hcov : ∀ l, BoxW l →
      (rsum ((L Lo).wordR m) (rsum (EV.cellsR m) rY)).heap.erase l ≠ none :=
    fun l hl => frame_box hu hl
  have hnG : ∀ l, WG.In l → (m'.heap l).map Cell.norm = (m.heap l).map Cell.norm :=
    fun l hl => by rw [hcs l (wg_box hl) (wg_ev hl)]
  have hkE : EV.key m' = EV.key m := hu.ev.key_of_addrs hs.addrs
  obtain ⟨blk₀, hb₀, -⟩ := hu.blk
  have hkL : (L Lo).key m' = (L Lo).key m := (L Lo).key_of_addrs hs.addrs hb₀
  exact hu.congrX (fun u => (hX u).1)
    (Word.hist_fstep hu.wg hs (fun l hl => hcov l (wg_box hl)) hnG) hh hs.clock hs.threads
    (StructLo.Rest.step (fun _ => ev_box) hu.rest rfl hY hcs) hbk'
    (hu.wg.fstep hs (fun l hl => hcov l (wg_box hl)) hnG)
    (hu.ev.fstep hs (fun l hl => hcov l (ev_box hl)) hcW)
    (hu.einv.frame (t := t) (fun u hu => upd_ne _ _ hu) (congrArg X.e (hX t).1) (hX t).2 hh hs.waiters
      hs.clock (Nat.le_of_eq (by rw [hs.threads]))
      (fun h => by show (upd G t _ t).2.wk = true; rw [(hX t).1]; exact h)
      (fun h => by show (upd G t _ t).2.ph = .st; rw [(hX t).1]; exact h)
      (hu.einv.fresh.fstep hs (fun x h1 h2 => hcov _ (ev_box ⟨rfl, h1, h2⟩))
        (fun i l hl => (hu.ev.loc i l hl).1)) hkE hkL
      (.inr fun h => .inl ((Live_snd (hX t).1).mp h)))
    (fun u h => by rw [(hX u).2]; exact hu.lg u h) hbk
    (fun w hw => by rw [hs.waiters] at hw; rw [hkL, hkE]; exact hu.q w hw)

/-- The bytes that a thread out of the lock's resource does not own, which are in the frame of its
own steps (`FLock.StepFrame`): the mutex's word and, while no thread holds it, the counter. -/
theorem frame_lock {G : ThreadId → Gh} {rX hF : Res} {m : Mem} {t : ThreadId}
    (hi : (L Lo).Inv G rX m) (hf : (L Lo).StepFrame G rX m t hF) (hfr : (L Lo).Free G)
    {l : Zig.Loc} (hl : (L Lo).In l ∨ cntV l ≠ none) : hF.heap l ≠ none := by
  obtain ⟨rR, rL, hR, ⟨-, -, -, hF, -⟩, rfl⟩ := hf
  rcases hl with hl | hl
  · exact rsum_heap_ne_r (rsum_heap_ne_l ((L Lo).wordR_some hi.w.blk hl))
  · obtain ⟨h1, h2, h3⟩ := cntV_ne hl
    have hr := (hF hfr).1
    change up (pts (sPtr.add 20) 4 _) rL at hr
    obtain ⟨_, _, _, bs, ⟨-, hbs, -, -⟩, hbytes⟩ := FTotalTriple.up_pts_iff_bytesAt.mp hr
    refine rsum_heap_ne_r (rsum_heap_ne_r (rsum_heap_ne_l
      ((up_bytesAt_some hbytes rfl l).mpr ⟨h1, ?_, ?_⟩)))
    · show 20 ≤ l.2; exact h2
    · rw [hbs]; show l.2 < 20 + 4; exact h3

/-- **During the reset a step on a thread's own part keeps `main`'s way back to the lock.** -/
theorem returns_part {G G' : ThreadId → Gh} {rX : Res} {m m' : Mem} {t : ThreadId}
    (hu : U Lo G rX m) (hs : (L Lo).PartStep t G rX m G' m') (h : (G 0).2.ph = .rs) :
    (L Lo).Returns 0 m' cntV := by
  obtain ⟨-, -, hi, _, hF, hf, hst, -⟩ := hs
  have hfr : (L Lo).Free G := fun u hh => by
    have : ((L Lo).ph (G u)) = .gone := hu.gone_rs h u
    rw [this] at hh; cases hh
  have hc : ∀ l, (L Lo).In l ∨ cntV l ≠ none → hF.owned l ≠ none ∧
      (hF.shared.inter (rsum ((L Lo).part (G t)) ((L Lo).held (G t))).shared) l = none := fun l hl =>
    have hh := frame_lock hi hf hfr hl
    ⟨Res.owned_of_heap hh, Heap.inter_none (Res.excl_shared_disj (Res.excl_of_heap hh))⟩
  exact (hu.bk h).stepIn hst (fun l hl => hc l (.inr hl)) (fun l hl => hc l (.inl hl))
    fun i l hl => (hi.w.loc.ok i l hl).1

/-- **A step on the caller's part keeps `U`** (`FLock.PartStep`, `Fits.pstep`). -/
theorem partStable (t : ThreadId) (G : ThreadId → Gh) (rX : Res) (m : Mem)
    (G' : ThreadId → Gh) (m' : Mem) (hs : (L Lo).PartStep t G rX m G' m')
    (hu : U Lo G rX m) : ∃ rX', Res.Sim rX' rX ∧ U Lo G' rX' m' := by
  have hbk := returns_part hu hs
  obtain ⟨rY, hrX, hY⟩ := StructLo.Rest.split (fun _ => ev_box) hu.rest
  subst hrX
  obtain ⟨r, -, -, -, hfs, hG, hcW, -, hh, hi', hsim⟩ := hs.word hu.ev
  subst hG
  exact ⟨_, hsim, U_own_native hu hY hfs.cells hcW hh hi' hbk⟩

/-! ## A step of the event's code -/

/-- A setter stays a setter. -/
theorem next_set {g : Gh} {t : ThreadId} {p : EPh} {m m' : Mem} (hN : E.Next t g p m m')
    (h : g.2.e.Setting) : p.Setting := by
  rcases hN with ⟨-, hn⟩ | ⟨_, _, -, ⟨-, -, h0, -⟩ | ⟨-, -, -, h0, -⟩⟩ | ⟨-, h0, -⟩
  · have hn' : EPh.Next g.2.e p (E.IsSet m) := hn
    rcases h with h | h <;> rw [h] at hn' <;> simp only [EPh.Next] at hn'
    · exact hn'
    · exact .inr hn'
  all_goals
    have h0' : g.2.e = _ := h0
    rcases h with h | h <;> rw [h] at h0' <;> cases h0'

/-- `main`'s places are thread 0's. -/
theorem main0 {G : ThreadId → Gh} {rX : Res} {m : Mem} (hu : U Lo G rX m) {t : ThreadId}
    (h : (G t).2.ph.isMain = true) : t = 0 := Classical.byContradiction fun e => by
  rcases hu.shape.lt (u := t) (fun e' => by dsimp only at e'; rw [e'] at h; cases h) with h' | h' | h'
  · exact e h'
  all_goals
    subst h'
    rcases hu.shape.2.2.2 with ⟨-, -, a, b⟩ | ⟨-, -, -, a, b⟩ | ⟨-, -, a, b, -⟩ <;>
      first
      | exact Ph.main_task h a
      | exact Ph.main_task h b
      | (dsimp only at a; rw [a] at h; cases h)
      | (dsimp only at b; rw [b] at h; cases h)

/-- **The rounds after a step of the event's code**: a waiter's `waiting` and a reset are `main`'s, an
`is_set` write is by the round's task. -/
theorem facts_estep {G G' : ThreadId → Gh} {rX : Res} {m m' : Mem} {t : ThreadId} {p : EPh}
    (hu : U Lo G rX m) (hGt : (G' t).2 = { (G t).2 with e := p }) (hG : ∀ u, u ≠ t → G' u = G u)
    (hI : E.Inv (L Lo) G' m') (hN : E.Next t (G t) p m m')
    (hclk : ∀ u : ThreadId, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true) :
    Facts (fun u => (G' u).2) (WG.hist m) (EV.hist m') m'.clocks := by
  have hm : Facts.Moves (fun u => (G u).2) (fun u => (G' u).2) t p := by
    refine ⟨fun u => ?_, fun u => ?_, fun u => ?_, fun u hu => by dsimp only; rw [hG u hu],
      by dsimp only; rw [hGt]⟩ <;>
    · dsimp only
      by_cases e : u = t
      · subst e; rw [hGt]
      · rw [hG u e]
  have hpos := FEvent.hist_pos hu.ev
  rcases hN with ⟨hh, hn⟩ | ⟨ord, v, hh, ⟨rfl, hw, -, -⟩ | ⟨rfl, hsx, -, h0, hS⟩⟩ |
      ⟨hrx, -, -, -, ord, hh⟩
  · -- no write
    replace hh : EV.hist m' = EV.hist m := hh
    rw [hh]
    exact hu.facts.quiet hm hclk hn (hu.einv.wx t) fun hp => by
      have : (G' t).2.wk = true := hI.wx t (by show (G' t).2.e.Waiting; rw [hGt]; exact hp)
      rwa [hGt] at this
  · -- `main`'s `waiting`
    replace hh : EV.hist m' = (EV.hist m).push
      (Word.rmwEnt m' t ord (EV.hist m)[(EV.hist m).size - 1]! (1 : BitVec 32)) := hh
    rw [hh]
    refine hu.facts.waiting hm hclk hw FEvent.rmwEnt_val rfl fun h2 => ?_
    have := hI.mono ((EV.hist m).size - 1) (EV.hist m).size 2 1 ?_ (by omega)
      (by show _ < (EV.hist m').size; rw [hh]; simp)
      (by show ((EV.hist m')[(EV.hist m).size - 1]!).Val _
          rw [hh, Word.get_push_lt (by omega)]; exact h2)
      (by show ((EV.hist m')[(EV.hist m).size]!).Val _
          rw [hh, Word.get_push_eq]; exact FEvent.rmwEnt_val)
    · exact absurd this (by decide)
    · show FEvent.Cur (EV.hist m') _
      rw [hh]
      exact FEvent.Cur.last.push fun h => absurd (FEvent.val_eq h FEvent.rmwEnt_val) (by decide)
  · -- the round's task sets the event
    replace hh : EV.hist m' = (EV.hist m).push
      (Word.rmwEnt m' t ord (EV.hist m)[(EV.hist m).size - 1]! (2 : BitVec 32)) := hh
    rw [hh]
    exact hu.facts.set hm hclk hsx h0 hS FEvent.rmwEnt_val rfl
  · -- `main`'s reset
    replace hh : EV.hist m' = (EV.hist m).push (Word.storeEnt m' t ord (0 : BitVec 32)) := hh
    have hrs : (G t).2.ph = .rs ∨ (G t).2.ph = .zr := hrx
    have ht : t = 0 := main0 hu (by rcases hrs with h | h <;> rw [h] <;> rfl)
    subst ht
    rw [hh]
    exact hu.facts.reset hm hclk hrs (hu.facts.sole hu.shape (.inr hrs)) (Word.storeEnt_val EV) rfl

/-- **A step of the event's code keeps `main`'s way back to the lock**: its access is at the event's
word. -/
theorem returns_event {G : ThreadId → Gh} {rX : Res} {m m' : Mem} {S : Prop} {t : ThreadId}
    (hu : U Lo G rX m) (hs : E.MStep S t m m') (h : (G 0).2.ph = .rs) :
    (L Lo).Returns 0 m' cntV := by
  obtain ⟨blk, hb, -⟩ := hu.blk
  refine (hu.bk h).step hs.threads hs.addrs.size hs.clocks (fun _ _ => hs.lockLoc apE) fun e he => ?_
  rcases hs.fp he with h' | ⟨h1, h2, h3⟩
  · exact .inl h'
  have h2' : e.off = 8 := h2
  refine .inr ⟨?_, ?_, ?_⟩
  · rintro ⟨-, x, a, b, c, -⟩
    have : 16 ≤ x := c
    omega
  · rintro ⟨x, a, b, c⟩
    have := (cntV_ne c).2.1
    simp only at this
    omega
  · rw [h1]; exact (Array.getElem?_eq_some_iff.mp hb).1

/-- **A step of the event's code keeps `U`** (`FLock.Fits.kstep` of `FEvent.prim`). -/
theorem estep (G : ThreadId → Gh) (rY : Res) (m m' : Mem) (t : ThreadId) (p : EPh) (q : LPh)
    (hlq : (((L Lo).ph (G t) = .out ∨ ((L Lo).ph (G t) = .away ∧ E.ph (G t) = .w1)) ∧
      (q = .out ∨ (q = .away ∧ p = .w1))) ∨ ((L Lo).ph (G t) = .gone ∧ q = .gone))
    (hu : U Lo G (rsum (EV.cellsR m) rY) m) (hY : ∀ l, EV.In l → rY.heap l = none)
    (hs : E.MStep (E.Resets t G) t m m') (hN : E.Next t (G t) p m m')
    (hwL : (L Lo).WInv ((L Lo).pl G) m)
    (hI : E.Inv (L Lo) (upd G t ((L Lo).set (E.set (G t) p) q rnil)) m') :
    U Lo (upd G t ((L Lo).set (E.set (G t) p) q rnil)) (rsum (EV.cellsR m') rY) m' := by
  have hG : ∀ u, u ≠ t → upd G t ((L Lo).set (E.set (G t) p) q rnil) u = G u :=
    fun u h => upd_ne _ _ h
  have hXt : (upd G t ((L Lo).set (E.set (G t) p) q rnil) t).2 = { (G t).2 with e := p } := by
    rw [upd_self]; rfl
  have hph : ∀ u, (upd G t ((L Lo).set (E.set (G t) p) q rnil) u).2.ph = (G u).2.ph := fun u => by
    by_cases e : u = t
    · subst e; rw [hXt]
    · rw [hG u e]
  obtain ⟨hwG, hhG⟩ := hs.wordApart hu.wg (.inr (.inr (by show 0 + 8 ≤ 8; decide)))
  obtain ⟨hwE, -⟩ := hs.word hu.ev (fun h u hl => by
    have hrs : (G t).2.ph = .rs ∨ (G t).2.ph = .zr := h.1
    rcases hl with hl | hl
    · obtain rfl := main0 hu (t := t) (by rcases hrs with h | h <;> rw [h] <;> rfl)
      exact hu.facts.sole hu.shape (.inr hrs) u hl
    · exact h.2 u hl) (.inl rfl)
  refine ⟨StructLo.Rest.step (fun _ => ev_box) hu.rest rfl hY (fun l _ hw => hs.cells hw),
    hu.blk.of_block fun _ _ hb => hs.block hb, hwG.anti fun u h => ?_, hwE.anti fun u h => ?_, hI,
    fun w hw => ?_, hu.shape.congr hs.threads hph fun u hu0 => ?_, ?_, fun u h => ?_, fun h => ?_⟩
  · unfold WLive at h ⊢; rwa [hph u] at h
  · by_cases e : u = t
    · subst e
      rw [upd_self] at h
      rcases h with h | ⟨hr, hn⟩
      · exact .inl h
      · exact .inr ⟨hr, fun hS => hn (next_set hN hS)⟩
    · rwa [hG u e] at h
  · have hkE : EV.key m' = EV.key m := hs.key
    have hkL : (L Lo).key m' = (L Lo).key m := hwL.blk.key_of_addrs hs.addrs
    rw [hkE, hkL]
    rcases hs.waiters hw with h' | rfl
    · exact hu.q w h'
    · exact .inr rfl
  · -- a thread without a place stays out of the event's code
    dsimp only at hu0 ⊢
    by_cases e : u = t
    · subst e
      have hp : p = .out := by
        have hwx : p.Waiting → (G u).2.wk = true := fun hp => by
          have : (upd G u ((L Lo).set (E.set (G u) p) q rnil) u).2.wk = true :=
            hI.wx u (by show (upd G u _ u).2.e.Waiting; rw [hXt]; exact hp)
          rwa [hXt] at this
        have hsx : p.Setting → (G u).2.ph = .st := fun hp => by
          have : (upd G u ((L Lo).set (E.set (G u) p) q rnil) u).2.ph = .st :=
            hI.sx u (by show (upd G u _ u).2.e.Setting; rw [hXt]; exact hp)
          rwa [hXt] at this
        rw [hu0] at hwx hsx
        cases p with
        | out => rfl
        | w0 => cases hwx (.inl rfl)
        | w1 => cases hwx (.inr rfl)
        | sw => cases hsx (.inl rfl)
        | sd => cases hsx (.inr rfl)
      rw [hXt, hu0, hp]
    · rw [hG u e]; exact hu0
  · rw [hhG]; exact facts_estep hu hXt hG hI hN hs.clocks
  · rw [hph u] at h
    have hg := hu.lg u h
    by_cases e : u = t
    · subst e
      rw [upd_self]; show q = .gone
      rcases hlq with ⟨h' | ⟨h', -⟩, -⟩ | ⟨-, hq⟩
      · exact absurd (h'.symm.trans hg) (by decide)
      · exact absurd (h'.symm.trans hg) (by decide)
      · exact hq
    · rw [hG u e]; exact hg
  · rw [hph 0] at h; exact returns_event hu hs h

/-! ## The laws of the lock, the event and the group -/

/-- **The protocol has the lock**, for the threads that run its code (`ok`). -/
theorem fitsL : (L Lo).Fits (FPrim.empty Gh) (proto Lo taskOf) (U Lo) ok :=
  .ofLock (fun _ _ => Iff.rfl) (fun _ h => h.1) (fun _ h => h.1) (fun _ _ _ => Iff.rfl)
    (fun _ _ => Iff.rfl) stable (fun _ _ _ t _ hu => hu.atStop t) partStable
    (.of_R fun _ => .up _)

/-- **The protocol has the event** (the lock's laws as for `fitsL`). -/
theorem fitsE : (L Lo).Fits (E.prim (L Lo)) (proto Lo taskOf) (U Lo) ok := { fitsL with
  kfin g h := by show g.2.e = _; rw [h.2.2.1]
  kjoins g h := by show g.2.e = _; rw [h.2.2]
  sub _ _ _ hu := ⟨hu.einv, fun _ hW => by
    subst hW
    exact ⟨hu.ev.anti fun _ h => .inr h, StructLo.Rest.split (S := st) (fun _ => ev_box) hu.rest⟩⟩
  apart _ hW := hW ▸ apE
  lph _ _ := rfl
  lpart _ _ := rfl
  lheld _ _ := rfl
  lR G t p r hr := by
    change R (fun u => (upd G t (E.set (G t) p) u).2) r
    have : (fun u => (upd G t (E.set (G t) p) u).2) =
        fun u => { (G u).2 with e := (if u = t then p else (G u).2.e) } := by
      funext u; unfold upd; split
      · rename_i e; subst e; rfl
      · rfl
    rw [this]; exact hr
  ph_l _ _ _ := rfl
  set_l _ _ _ _ := rfl
  ph_part _ _ := rfl
  set_part _ _ _ := rfl
  role_l _ _ _ _ := Iff.rfl
  role_part _ _ _ := Iff.rfl
  ok_calm _ _ _ h := h.elim
  kstep := by
    intro t G rX m G' rX' m' hs hu
    rcases hs with ⟨W, rY, rfl, rfl, rfl, hY, hI,
      ⟨p, q, h, ⟨hlq, rfl, hs, hN⟩, hwL, rfl⟩ | ⟨r, hout, -, -, hs, hcW, -, hh, hL, rfl⟩⟩
    · exact estep G rY m m' t p q hlq hu hY hs hN hwL hI
    · exact U_own_native hu hY hs.cells hcW hh hL fun h =>
        absurd ((show (L Lo).ph (G t) = .gone from hu.gone_rs h t).symm.trans hout) (by decide) }

/-- **The group** (module doc). -/
def Gp : FGroup E where
  S := WG
  ptr_e := rfl
  Lv := WLive
  pn G := pn fun u => (G u).2
  wa G := (G 0).2.ph.wa
  fc g c := g.2.ph.fd = true ∧ c = g.2.fc
  rs g := g.2.ph = .rs

theorem pn_le (Y : ThreadId → X) : pn Y ≤ 1 := by unfold pn; split <;> omega

/-- The rounds give the group's invariant. -/
theorem ginv {G : ThreadId → Gh} {rX : Res} {m : Mem} (hu : U Lo G rX m) :
    Gp.Inv (L Lo) G m := by
  have hf := hu.facts
  have hpos := FEvent.hist_pos hu.ev
  refine ⟨hf.gv, ?_, fun u c h => ?_, fun u h => ?_, fun u v h1 h2 => ?_, fun j hj hc h2 => ?_,
    fun i hi j hj h1 h2 h3 h4 => ?_, fun u h1 h2 h3 => ?_⟩
  · have : pn (fun u => (G u).2) ≤ 1 := pn_le _
    show 2 * pn (fun u => (G u).2) + 1 < 2 ^ 64
    omega
  · obtain ⟨h, rfl⟩ := h; exact hf.gw u h
  · obtain ⟨rfl, hr⟩ := hf.wk u h
    dsimp only at hr
    cases hw : (G 0).2.ph.wa
    · have hrs := Ph.wr_rs hr hw
      exact .inr ⟨⟨0, hrs⟩, hu.gone_out (hu.gone_rs hrs 0) (by rw [hrs]; decide)⟩
    · exact .inl hw
  · rw [(hf.wk u h1).1, (hf.wk v h2).1]
  · obtain ⟨hr, hfd, hle⟩ := hf.isw j hj hc h2
    dsimp only at hr hfd
    refine ⟨?_, ?_, fun u c h => ?_⟩
    · show pn (fun u => (G u).2) = 0
      unfold pn; rw [X.fdn_fd hfd]; split <;> rfl
    · cases hw : (G 0).2.ph.wa
      · have hrs := Ph.wr_rs hr hw
        exact .inr ⟨0, hrs, hf.sole hu.shape (.inr (.inl hrs))⟩
      · exact .inl hw
    · obtain ⟨h, rfl⟩ := h; exact hle u h
  · rw [hf.one i hi h1 h3, hf.one j hj h2 h4]
  · obtain ⟨rfl, -⟩ := hf.wk u h1
    have hw : (G 0).2.ph.wa = true := h2
    have hfd : (G (G 0).2.ph.cur).2.ph.fd = true := by
      cases hfd : (G (G 0).2.ph.cur).2.ph.fd
      · have h3' : pn (fun u => (G u).2) = 0 := h3
        unfold pn at h3'
        rw [X.fdn_not hfd, ite_eq_left (Ph.wa_run hw)] at h3'
        cases h3'
      · rfl
    rcases hf.last h1 hw hfd with h | ⟨h, -⟩
    · exact .inl h
    · exact .inr ⟨_, (hu.shape.cur_lt hw).1, h, .inr (hu.lg _ (by dsimp only at h; rw [h]; rfl))⟩

/-- **The protocol has the group** next to the event and the mutex. -/
theorem fitsG : Gp.Fits (L Lo) (proto Lo taskOf) (U Lo) ok := { fitsE with
  rest _ _ _ hu := ⟨hu.wg, StructLo.Rest.split (S := st) (fun _ => wg_box) hu.rest⟩
  apL := apG
  ginv _ _ _ hu := ginv hu
  fin_sx g h hs := by
    have : g.2.ph = .st := hs
    rw [h.2.1] at this; cases this
  joins_sx g h hs := by
    have : g.2.ph = .st := hs
    rcases h.2.1 with e | e <;> rw [e] at this <;> cases this }

end Zig.GroupRounds
