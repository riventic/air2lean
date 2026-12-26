import Proofs.Shared.GroupRounds.Protocol
import Proofs.Threadsync.WaitGroup.Read
import ZigLean.Sep.Mem.Local
import ZigLean.Sep.Fsym.Auto
import ZigLean.Sep.Thread.WPSteps
import ZigLean.Sep.Sync.LockSteps

/-!
# The steps of the protocol of a wait group that is used twice

`main`'s start (`inv_of_box`), the steps at the group's state (`inv_op`: `startMany`'s add, the
wait's add, a finish, the reset's store), the client's own ghost steps (`U.place`: `main` after its
wait, `main`'s way back to the lock after the reset, a task's end), the spawns and the joins. Each
shows the threads' shape and the rounds (`Facts`) after it. The calls are in `Ops.lean`.
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn
open Threadsync.WG (Layout WG EV BoxW st wg_box ev_box wg_ev start_tally)

namespace Zig.GroupRounds

/-- A thread out of the lock's code with the part `r` at the places `x`. -/
def gO (r : Res) (x : X) : Gh := (⟨.out, r, rnil⟩, x)

/-- A thread that is `gone` for the lock. -/
def gX (r : Res) (x : X) : Gh := (⟨.gone, r, rnil⟩, x)

/-- A thread with the part `r` at the places `x` that holds the mutex and its resource `rL`. -/
def gH (r rL : Res) (x : X) : Gh := (⟨.holds, r, rL⟩, x)

/-- `main`'s post: `twice` returns 2, and every thread is joined. -/
def QM : Except ErrName (BitVec 32) → (ThreadId → Gh) → Mem → Nat → Prop :=
  fun v _ m _ => v = .ok 2 ∧ allConsumed m

/-- No thread at the start. -/
def G0 : ThreadId → Gh := fun _ => gX rnil {}

variable [StructSite] {Lo : Layout} {Tgt : Type} {taskOf : Tgt → Option Ptr}

/-! ## `main`'s start -/

/-- **Before `main`'s first `startMany`** (`start_tally`). -/
theorem inv_of_box {m : Mem} {r rG : Res} {A : Nat} {bs : Array Byte}
    (hEv : Backdrop StructSite.env rG) (ho : FOwned (upd (fun _ => rnil) 0 r) rG m)
    (hF : ((up (bytesAt sPtr A 24 .stack bs) ⋆ bext StructSite.b 24 .stack) ⋆ plain) r)
    (hs : bs.size = 24)
    (hG : bs.extract 0 8 = Enc.encode (0 : BitVec 64))
    (hE : bs.extract 8 12 = Enc.encode (0 : BitVec 32))
    (hM : bs.extract 16 20 = Enc.encode (0 : BitVec 32))
    (hN : bs.extract 20 24 = Enc.encode (0 : BitVec 32))
    (hA : A % 8 = 0) (hth : m.threads = #[{ spawner := 0, joined := true }])
    (hat : m.atomics = #[]) (hq : m.waiters = #[]) :
    ∃ rM, rM.Plain ∧ (proto Lo taskOf).inv (upd G0 0 (gO rM { ph := .pre })) m := by
  have h1 : m.threads.size = 1 := by rw [hth]; rfl
  obtain ⟨rM, rX, hpM, hrX, hbk, hL, ⟨hwgOk, hwgz, hwgv, hwgc⟩, ⟨hevOk, hevz, hevv, hevc⟩, hFresh, -⟩ :=
    start_tally (Rc := R) Lo hEv ho hF hs hG hE hM hN hA hth hat hq
  refine ⟨rM, hpM, ?_⟩
  have hY : (fun u => (upd G0 0 (gO rM { ph := .pre }) u).2) = upd (fun _ => {}) 0 { ph := .pre } :=
    upd_snd _ _ _
  have hYu : ∀ u, u ≠ 0 → upd (fun _ => ({} : X)) 0 { ph := .pre } u = {} := fun u h => upd_ne _ _ h
  have hY0 : upd (fun _ => ({} : X)) 0 { ph := .pre } 0 = { ph := .pre } := upd_self _ _ _
  have hYp : ∀ u, (upd (fun _ => ({} : X)) 0 { ph := .pre } u).ph.fd = false ∧
      (upd (fun _ => ({} : X)) 0 { ph := .pre } u).wk = false ∧
      (upd (fun _ => ({} : X)) 0 { ph := .pre } u).e = .out ∧
      (upd (fun _ => ({} : X)) 0 { ph := .pre } u).ph ≠ .st := fun u => by
    by_cases h : u = 0
    · subst h; rw [hY0]; exact ⟨rfl, rfl, rfl, by decide⟩
    · rw [hYu u h]; exact ⟨rfl, rfl, rfl, by decide⟩
  refine ⟨rX, hL _ (by rw [upd_self]; rfl) (fun u hu => by rw [upd_ne _ _ hu]; rfl) fun r hr => ?_,
    hrX, hbk, hwgOk.on _, hevOk.on _,
    FEvent.Inv.start (E := E) hevz hevv (fun u => ?_) hq hFresh, fun w hw => by simp [hq] at hw,
    ?_, ?_, fun u h => ?_, fun h => ?_⟩
  · rw [hY]; unfold R; rw [hYu 1 (by decide), hYu 2 (by decide)]; exact hr
  · have := (hYp u).2.2.1
    rw [← hY] at this; exact this
  · rw [hY]
    exact ⟨by rw [hth]; rfl, by rw [hY0]; rfl, fun u hu => hYu u (ne3 hu (by decide)),
      .inl ⟨h1, by rw [hY0]; rfl, hYu 1 (by decide), hYu 2 (by decide)⟩⟩
  · rw [hY]
    refine ⟨?_, fun u h => ?_, .inl ?_, fun h => ?_, fun u h => ?_, fun u h => absurd h (hYp u).2.2.2,
      fun h => ?_, fun j hj _ h2 => ?_, fun j hj _ _ => by omega, fun _ => ?_, fun h => ?_,
      fun u _ k _ hk => by omega⟩
    · unfold pn; rw [hY0]; unfold nw; rw [hwgz]; exact hwgv
    · rw [(hYp u).1] at h; cases h
    · unfold nw; rw [hwgz]; exact hwgc _
    · rw [hY0] at h; cases h
    · rw [(hYp u).2.1] at h; cases h
    · rw [(hYp 0).2.1] at h; cases h
    · obtain rfl : j = 0 := by omega
      exact absurd (FEvent.val_eq h2 hevv) (by decide)
    · unfold nw; rw [hevz]; exact hevc _
    · rw [hY0] at h; cases h
  · by_cases e : u = 0
    · subst e; rw [upd_self] at h; cases h
    · rw [upd_ne _ _ e]; rfl
  · rw [upd_self] at h; cases h

/-! ## Field pointers and the threads -/

/-- A field pointer of the `Tally` from the protocol's invariant (`StructLo.proj`). -/
theorem projI {G : ThreadId → Gh} {m : Mem} (hi : (proto Lo taskOf).inv G m) {k : Nat} (hk : k ≤ 24) :
    (ptrProject sPtr (·.add k)).run m = pure (sPtr.add k, m) := by
  obtain ⟨rX, -, hu⟩ := hi
  exact StructLo.proj (S := st) hu.blk hk

omit [StructSite] in
/-- A thread with a place exists, and only the first task is ever joined, after its end. -/
theorem unjoined {Y : ThreadId → X} {m : Mem} (h : Shape Y m) {u : ThreadId} (hp : (Y u).ph ≠ .none)
    (hf : (Y u).ph ≠ .fin) : u < m.threads.size ∧ joinedB m u = false := by
  have hu := h.lt hp
  obtain ⟨h0, -, -, ⟨hs, -, a, b⟩ | ⟨hs, -, h1, -, b⟩ | ⟨hs, -, -, -, h1, h2, hj⟩⟩ := h <;>
    rcases hu with rfl | rfl | rfl
  · exact ⟨by rw [hs]; decide, rfl⟩
  · rw [a] at hp; exact absurd rfl hp
  · rw [b] at hp; exact absurd rfl hp
  · exact ⟨by rw [hs]; decide, rfl⟩
  · exact ⟨by rw [hs]; decide, by simp [joinedB, h1]⟩
  · rw [b] at hp; exact absurd rfl hp
  · exact ⟨by rw [hs]; decide, rfl⟩
  · refine ⟨by rw [hs]; decide, ?_⟩
    have : (Y 0).ph.rec1.joined = false := Bool.eq_false_iff.mpr fun e => hf (hj e)
    simp [joinedB, h1, this]
  · exact ⟨by rw [hs]; decide, by cases h : (Y 0).ph <;> simp [joinedB, h2, h, Ph.rec2]⟩

/-- A spawned thread at a task's place is task 1 or 2. -/
theorem task12 {G : ThreadId → Gh} {m : Mem} {u : ThreadId}
    (hi : (proto Lo taskOf).inv G m) (ht : (G u).2.ph.isTask = true) : u = 1 ∨ u = 2 :=
  let ⟨_, _, hU⟩ := hi
  hU.shape.task ht

/-- **A task's end** (`QKid`), for any ghost value at the protocol's end. -/
theorem qkid_fin {G : ThreadId → Gh} {m : Mem} {d : Nat} {u : ThreadId} (hu : 0 < u) {g : Gh}
    (hg : (proto Lo taskOf).fin g) (hi : (proto Lo taskOf).inv (upd G u g) m) :
    (proto Lo taskOf).QKid u () G m d := ⟨g, hi, hg⟩

/-! ## The counter -/

/-- `R` reads only what the threads stored. -/
theorem R_congr {Y Y' : ThreadId → X} {r : Res} (h1 : (Y' 1).cnt = (Y 1).cnt)
    (h2 : (Y' 2).cnt = (Y 2).cnt) (h : R Y r) : R Y' r := by
  unfold R at h ⊢; rw [h1, h2]; exact h

/-- `R` after a change of one thread's place that keeps what it stored. -/
theorem R_upd {G : ThreadId → Gh} {t : ThreadId} {g : Gh} {r : Res} (hc : g.2.cnt = (G t).2.cnt)
    (h : (L Lo).R G r) : (L Lo).R (upd G t g) r := by
  have hcu : ∀ u, (upd G t g u).2.cnt = (G u).2.cnt := fun u => by
    by_cases e : u = t
    · subst e; rw [upd_self]; exact hc
    · rw [upd_ne _ _ e]
  exact R_congr (Y := fun u => (G u).2) (Y' := fun u => (upd G t g u).2) (hcu 1) (hcu 2) h

/-! ## A step at the group's state -/

/-- **`U` after an op at the group's state** by `t` (`FGroup.Quiet`), a thread that may access it, with
`t`'s next place `g`: the shape and the rounds are given. -/
theorem U.op {G : ThreadId → Gh} {rY : Res} {m m' : Mem} {t : ThreadId} {g : Gh}
    (hu : U Lo G (rsum (WG.cellsR m) rY) m) (hY : ∀ l, WG.In l → rY.heap l = none)
    (hq : Gp.Quiet (L Lo) G rY m m') (hlv : (G t).2.ph.lv = true) (he₀ : (G t).2.e = .out)
    (he : g.2.e = .out) (hwx : (G t).2.wk = true → g.2.wk = true)
    (hsh : Shape (upd (fun u => (G u).2) t g.2) m)
    (hfc : (∀ u : ThreadId, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true) →
      Facts (upd (fun u => (G u).2) t g.2) (WG.hist m') (EV.hist m) m'.clocks)
    (hlg : g.2.ph.off = true → g.1.ph = .gone)
    (hbk : (upd G t g 0).2.ph = .rs → (L Lo).WayBack 0 m' cntV) :
    U Lo (upd G t g) (rsum (WG.cellsR m') rY) m' := by
  obtain ⟨hw', hA, hhE, hL⟩ := hq
  replace hhE : EV.hist m' = EV.hist m := hhE
  obtain ⟨hbk', hcs⟩ := hu.rest.word_cells hu.blk hL
  have hs : FStepIn rY.heap.erase m m' := hA _ fun x h1 h2 => by
    show rY.heap.erase (WG.b, x) = none
    simp [FHeap.erase, hY (WG.b, x) ⟨rfl, h1, h2⟩]
  have hcovE : ∀ l, EV.In l → rY.heap.erase l ≠ none := fun l hl => by
    have h1 : rY.heap l ≠ none := by
      obtain ⟨rB, -, hB, hrX⟩ := hu.rest
      have h2 := congrFun (congrArg Res.heap hrX) l
      simp only [FHeap.union_apply, Word.cellsR] at h2
      rw [cellsAt_none (fun hw => wg_ev hw hl), Option.none_or] at h2
      rw [h2, cellsAt_of (W := st.W) (ev_box hl), hB l (ev_box hl), Option.or_none]
      simpa using box_live hu (ev_box hl)
    simpa [FHeap.erase] using h1
  have hnE : ∀ l, EV.In l → (m'.heap l).map Cell.norm = (m.heap l).map Cell.norm :=
    fun l hl => by rw [hcs l (ev_box hl) fun hw => wg_ev hw hl]
  have hkE : EV.key m' = EV.key m := hu.ev.key_of_addrs hs.addrs
  obtain ⟨blk₀, hb₀, -⟩ := hu.blk
  have hkL : (L Lo).key m' = (L Lo).key m := (L Lo).key_of_addrs hs.addrs hb₀
  have hI : E.Inv (L Lo) G m' :=
    hu.einv.frame (t := t) (fun _ _ => rfl) rfl rfl hhE hs.waiters hs.clock
      (Nat.le_of_eq (by rw [hs.threads])) id id
      (hu.einv.fresh.fstep hs (fun x h1 h2 => hcovE _ ⟨rfl, h1, h2⟩)
        (fun i l hl => (hu.ev.loc i l hl).1)) hkE hkL
  refine ⟨StructLo.Rest.step (fun _ => wg_box) hu.rest rfl hY hcs, hbk', hw'.anti fun u h => ?_,
    (hu.ev.fstep hs hcovE hnE).anti fun u h => ?_,
    hI.out_upd he₀ he hwx (.inr fun _ => .inr ?_),
    fun w hw => by rw [hkL, hkE]; exact hu.q w (by rw [← hs.waiters]; exact hw),
    by rw [upd_snd]; exact hsh.congr hs.threads (fun _ => rfl) fun _ h => h,
    by rw [upd_snd, hhE]; exact hfc hs.clock, fun u h => ?_, hbk⟩
  · by_cases e : u = t
    · subst e; exact hlv
    · rwa [upd_ne _ _ e] at h
  · by_cases e : u = t
    · subst e; exact .inl hlv
    · rwa [upd_ne _ _ e] at h
  · show FEvent.ResetsLe (EV.hist m') _
    rw [hhE]; exact (hu.facts.zl t hlv).trans (hs.clock t)
  · by_cases e : u = t
    · subst e; rw [upd_self] at h ⊢; exact hlg h
    · rw [upd_ne _ _ e] at h ⊢; exact hu.lg u h

/-- **The protocol's invariant after an op at the group's state** by `t` (`U.op`): `t` stays out of
the lock, or leaves it. -/
theorem inv_op {G : ThreadId → Gh} {rY : Res} {m m' : Mem} {t : ThreadId} {rp : Res} {x₀ x₁ : X}
    {p : LPh} (hg : G t = gO rp x₀) (hp : p = .out ∨ p = .gone)
    (hu : U Lo G (rsum (WG.cellsR m) rY) m) (hY : ∀ l, WG.In l → rY.heap l = none)
    (hq : Gp.Quiet (L Lo) G rY m m') (hlv : x₀.ph.lv = true) (he₀ : x₀.e = .out)
    (he : x₁.e = .out) (hwx : x₀.wk = true → x₁.wk = true) (hc : x₁.cnt = x₀.cnt)
    (hsh : Shape (upd (fun u => (G u).2) t x₁) m)
    (hfc : (∀ u : ThreadId, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true) →
      Facts (upd (fun u => (G u).2) t x₁) (WG.hist m') (EV.hist m) m'.clocks)
    (hlg : x₁.ph.off = true → p = .gone)
    (hbk : (upd G t (⟨p, rp, rnil⟩, x₁) 0).2.ph = .rs → (L Lo).WayBack 0 m' cntV) :
    (proto Lo taskOf).inv (upd G t (⟨p, rp, rnil⟩, x₁)) m' := by
  have hx : (G t).2 = x₀ := by rw [hg]; rfl
  have hs := hq.2.1 (fun _ => none) fun _ _ _ => rfl
  have hex := unjoined hu.shape (u := t) (by rw [hx]; intro h; rw [h] at hlv; cases hlv)
    (by rw [hx]; intro h; rw [h] at hlv; cases hlv)
  refine ⟨_, hq.2.2.2.ghost (t := t) (by rw [hg]; rfl) (hp.imp_right .inl) (by rw [hg]; rfl) rfl
    (fun _ => ⟨by rw [hs.threads]; exact hex.1, by rw [LockWord.joinedB_congr hs.threads]; exact hex.2⟩)
    fun r hR => R_upd (by rw [hx]; exact hc) hR, ?_⟩
  exact hu.op hY hq (by rw [hx]; exact hlv) (by rw [hx]; exact he₀) he (by rw [hx]; exact hwx) hsh hfc
    hlg hbk

/-- `main`'s next place after an op at the group's state. -/
theorem inv_mainOp {G : ThreadId → Gh} {rY : Res} {m m' : Mem} {rM : Res} {x₀ x₁ : X}
    (hg : G 0 = gO rM x₀) (hu : U Lo G (rsum (WG.cellsR m) rY) m)
    (hY : ∀ l, WG.In l → rY.heap l = none) (hq : Gp.Quiet (L Lo) G rY m m')
    (hm₀ : x₀.ph.isMain = true) (hm₁ : x₁.ph.isMain = true) (hoff : x₁.ph.off = false)
    (he₀ : x₀.e = .out) (he : x₁.e = .out) (hwx : x₀.wk = true → x₁.wk = true)
    (h1 : x₀.ph.start = true → x₁.ph.start = true) (h2 : x₀.ph.one = true → x₁.ph.one = true)
    (h3 : x₀.ph.late = true → x₁.ph.late = true) (hj : x₀.ph.rec1 = x₁.ph.rec1 ∧ x₀.ph.rec2 = x₁.ph.rec2)
    (hfc : (∀ u : ThreadId, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true) →
      Facts (upd (fun u => (G u).2) 0 x₁) (WG.hist m') (EV.hist m) m'.clocks) :
    (proto Lo taskOf).inv (upd G 0 (gO rM x₁)) m' := by
  have hx : (G 0).2 = x₀ := by rw [hg]; rfl
  have hc : ∀ x : X, x.ph.isMain = true → x.cnt = 0 := fun x h => by
    unfold X.cnt; revert h; cases x.ph <;> decide
  refine inv_op hg (.inl rfl) hu hY hq (Ph.main_lv hm₀) he₀ he hwx (by rw [hc _ hm₀, hc _ hm₁])
    (hu.shape.updMain hm₁ (by rw [hx]; exact h1) (by rw [hx]; exact h2) (by rw [hx]; exact h3)
      (by rw [hx]; exact hj)) hfc (fun h => by rw [hoff] at h; cases h) fun h => ?_
  rw [upd_self] at h
  have h' : x₁.ph = .rs := h
  rw [h'] at hoff; cases hoff

omit [StructSite] in
theorem val_of {n : Nat} {x : Word.Entry} {v w : BitVec n} (h : x.Val v) (e : v = w) : x.Val w := e ▸ h

/-- **After `startMany(1)`'s `add(2)`** in a round. -/
theorem inv_start {G : ThreadId → Gh} {rY : Res} {m m' : Mem} {rM : Res} {old : BitVec 64} {p₀ p₁ : Ph}
    (hp : p₀ = .pre ∧ p₁ = .sm1 ∨ p₀ = .zr ∧ p₁ = .sm2) (hg : G 0 = gO rM { ph := p₀ })
    (hu : U Lo G (rsum (WG.cellsR m) rY) m)
    (hr : Gp.Rmw (L Lo) 0 .add .relaxed (2 * 1) old G rY m m') :
    (proto Lo taskOf).inv (upd G 0 (gO rM { ph := p₁ })) m' := by
  have hx : (G 0).2 = { ph := p₀ } := by rw [hg]; rfl
  have ho : old = 0 := Word.Entry.val_inj hr.2.2.1 (by
    have := hu.facts.gv
    rw [pn_idle (by rw [hx]; rcases hp with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl)] at this
    rw [hx] at this
    rcases hp with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact this)
  have hv := hr.val
  obtain ⟨-, hY, -, -, hh, -, hq⟩ := hr
  subst ho
  replace hh : WG.hist m' = _ := hh
  refine inv_mainOp hg hu hY hq ?_ ?_ ?_ rfl rfl id ?_ ?_ ?_ ?_ fun hc => ?_
  iterate 7 rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | decide | exact ⟨rfl, rfl⟩
  rw [hh]
  refine hu.facts.startMany hu.shape (by dsimp only; rw [hx]; exact hp) rfl hc rfl rfl ?_
  have : Gp.newest m' = nw (WG.hist m') := rfl
  rw [this, hh, nw_push] at hv
  exact hv

/-- **After the `add(1)` of `main`'s wait**: `main` waits iff the round's finish is pending (`b`). -/
theorem inv_add {G : ThreadId → Gh} {rY : Res} {m m' : Mem} {rM : Res} {old : BitVec 64} {p₀ p₁ : Ph}
    {b : Bool} (hp : p₀ = .w1 ∧ p₁ = (if b then .e1 else .s1) ∨ p₀ = .w2 ∧ p₁ = .e2)
    (hg : G 0 = gO rM { ph := p₀ }) (hu : U Lo G (rsum (WG.cellsR m) rY) m)
    (hr : Gp.Rmw (L Lo) 0 .add .acquire 1 old G rY m m') (hb : b = true ↔ 0 < Gp.pn G) :
    (proto Lo taskOf).inv (upd G 0 (gO rM { ph := p₁, wk := b })) m' := by
  have hx : (G 0).2 = { ph := p₀ } := by rw [hg]; rfl
  have hrun : p₀.run = true ∧ p₀.wa = false := by
    rcases hp with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact ⟨rfl, rfl⟩
  have hpn : pn (fun u => (G u).2) = 1 - (G p₀.cur).2.fdn := by
    rw [pn_run (by rw [hx]; exact hrun.1)]; rw [hx]
  have hbf : b = !(G p₀.cur).2.ph.fd := by
    have hb' : b = true ↔ 0 < pn (fun u => (G u).2) := hb
    rw [hpn] at hb'
    cases hf : (G p₀.cur).2.ph.fd
    · rw [X.fdn_not hf] at hb'; exact hb'.mpr (by decide)
    · rw [X.fdn_fd hf] at hb'
      exact Bool.eq_false_iff.mpr fun h => absurd (hb'.mp h) (by decide)
  have ho : old = BitVec.ofNat 64 (2 * pn (fun u => (G u).2)) := Word.Entry.val_inj hr.2.2.1 (by
    have := hu.facts.gv
    rw [hx] at this
    dsimp only at this
    rw [hrun.2] at this
    exact this)
  subst ho
  have hv := hr.val
  obtain ⟨-, hY, -, -, hh, hacq, hq⟩ := hr
  replace hh : WG.hist m' = _ := hh
  refine inv_mainOp hg hu hY hq ?_ ?_ ?_ rfl rfl (fun h => by cases h) ?_ ?_ ?_ ?_ fun hc => ?_
  iterate 7 rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases b <;> first | decide | exact ⟨rfl, rfl⟩
  rw [hh]
  refine hu.facts.waitAdd hu.shape.2.1 (FEvent.hist_pos hu.ev) ?_ (by dsimp only; rw [hx]; exact hbf) hc
    (hacq rfl) rfl rfl ?_
  · dsimp only
    rw [hx]
    refine hp.imp_left fun ⟨h, h'⟩ => ⟨h, ?_⟩
    subst h
    rw [h', hbf]
    show (if (!(G 1).2.ph.fd) = true then _ else _) = _
    cases (G 1).2.ph.fd <;> rfl
  · have : Gp.newest m' = nw (WG.hist m') := rfl
    rw [this, hh, nw_push] at hv
    have hle := pn_le fun u => (G u).2
    rcases (by omega : pn (fun u => (G u).2) = 0 ∨ pn (fun u => (G u).2) = 1) with h | h <;>
      rw [h] at hv ⊢ <;> exact val_of hv (by decide)

/-- **After the reset's store of 0**: `main` is `gone` for the lock, and may come back. -/
theorem inv_clear {G : ThreadId → Gh} {rY : Res} {m m' : Mem} {rM : Res} {w : Bool}
    {ord : AtomicOrder} (hg : G 0 = gO rM { ph := .s1, wk := w })
    (hu : U Lo G (rsum (WG.cellsR m) rY) m) (hr : Gp.Clear (L Lo) 0 ord G rY m m') :
    (proto Lo taskOf).inv (upd G 0 (gX rM { ph := .rs, wk := w })) m' := by
  have hx : (G 0).2 = { ph := .s1, wk := w } := by rw [hg]; rfl
  obtain ⟨-, hY, -, hh, hq⟩ := hr
  replace hh : WG.hist m' = _ := hh
  refine inv_op hg (.inr rfl) hu hY hq rfl rfl rfl id rfl
    (hu.shape.updMain rfl (by dsimp only; rw [hx]; nofun) (fun _ => rfl) (by dsimp only; rw [hx]; nofun)
      (by dsimp only; rw [hx]; exact ⟨rfl, rfl⟩)) (fun hc => ?_) (fun _ => rfl) fun _ => ?_
  · rw [hh]
    exact hu.facts.clear hu.shape (by rw [hx]) rfl hc rfl (Word.storeEnt_val WG)
  · -- the lock is free, and `main` has not left it: it may access the word and the counter
    have hL := hq.2.2.2
    have hsole := hu.facts.sole hu.shape (.inl (by rw [hx]))
    have h0 : (G 0).1.ph = .out := by rw [hg]; rfl
    have hfr : (L Lo).Free G := fun u hh => by
      have hh' : (G u).1.ph.held = true := hh
      by_cases e : u = 0
      · subst e; rw [h0] at hh'; cases hh'
      · rw [hu.lg u (Ph.off_of (Bool.eq_false_iff.mpr fun h => e (hsole u h)))] at hh'; cases hh'
    obtain ⟨rL, -, -, -, hF, -⟩ := hL.rest
    obtain ⟨hR, hown, -⟩ := hF hfr
    refine LockWord.WayBack.of_inv hL.w (by show (G 0).1.ph ≠ _; rw [h0]; decide)
      (hown.sub (fun l hl => ?_))
    obtain ⟨h1, h2, h3⟩ := cntV_ne hl
    change up (pts (sPtr.add 20) 4 _) rL at hR
    obtain ⟨_, _, _, bs, ⟨-, hbs, -, -⟩, hbytes⟩ := FTotalTriple.up_pts_iff_bytesAt.mp hR
    refine Res.excl_of_heap ((up_bytesAt_some hbytes rfl l).mpr ⟨h1, ?_, ?_⟩)
    · show 20 ≤ l.2; exact h2
    · rw [hbs]; show l.2 < 20 + 4; exact h3

/-- A finish is pending while the round's task did not finish. -/
theorem pn_task {G : ThreadId → Gh} {rX : Res} {m : Mem} {t : ThreadId} (hu : U Lo G rX m)
    (he : (G t).2.ph.early = true) :
    pn (fun u => (G u).2) = 1 ∧ (G 0).2.ph.cur = t ∧ (G 0).2.ph.run = true ∧
      ((G 0).2.ph.d1 = true → t ≠ 1) ∧ (G 0).2.ph ≠ .s1 := by
  have hf := hu.facts
  have hnf : (G t).2.ph.fd = false := by revert he; cases (G t).2.ph <;> decide
  have hd : (G 0).2.ph.d1 = true → t ≠ 1 := fun h e => by
    subst e; have := (hf.d1 h).1; rw [hnf] at this; cases this
  have ht := hu.shape.task (u := t) (Ph.early_task he)
  -- `main`'s place
  have hm : t = 1 ∧ ((G 0).2.ph = .w1 ∨ (G 0).2.ph = .e1) ∨ t = 2 ∧ (G 0).2.ph.late = true := by
    rcases hu.shape.2.2.2 with ⟨-, -, a, b⟩ | ⟨-, a, -, -, b⟩ | ⟨-, a, -⟩ <;> dsimp only at a
    · rcases ht with rfl | rfl
      · rw [a] at he; cases he
      · dsimp only at b; rw [b] at he; cases he
    · rcases ht with rfl | rfl
      · refine .inl ⟨rfl, ?_⟩
        have := mt hd (fun h => h rfl)
        revert a this; cases (G 0).2.ph <;> decide
      · dsimp only at b; rw [b] at he; cases he
    · refine .inr ⟨ht.resolve_left (hd ?_), a⟩
      revert a; cases (G 0).2.ph <;> decide
  have hcr : (G 0).2.ph.cur = t ∧ (G 0).2.ph.run = true ∧ (G 0).2.ph ≠ .s1 := by
    rcases hm with ⟨rfl, h | h⟩ | ⟨rfl, h⟩
    · rw [h]; decide
    · rw [h]; decide
    · revert h; cases (G 0).2.ph <;> decide
  refine ⟨?_, hcr.1, hcr.2.1, hd, hcr.2.2⟩
  rw [pn_run hcr.2.1]; 
  rw [hcr.1, X.fdn_not hnf]

/-- **After a task's finish** (`sub(2)`): it left the lock for good, and has to set the event iff it
read 3 (`b`). -/
theorem inv_finish {G : ThreadId → Gh} {rY : Res} {m m' : Mem} {t : ThreadId} {rp : Res}
    {old : BitVec 64} {b : Bool} (hg : G t = gO rp { ph := .un })
    (hu : U Lo G (rsum (WG.cellsR m) rY) m)
    (hr : Gp.Rmw (L Lo) t .sub .acqRel 2 old G rY m m') (hb : b = true ↔ old = 3) :
    (proto Lo taskOf).inv
      (upd G t (gX rp { ph := if b then .st else .fin, fc := m'.clocks[t]! })) m' := by
  have hx : (G t).2 = { ph := .un } := by rw [hg]; rfl
  have he : (G t).2.ph.early = true := by rw [hx]; rfl
  obtain ⟨hpn, hcur, hrun, hd1, hs1⟩ := pn_task hu he
  have ht0 : t ≠ 0 := hu.shape.ne0 (Ph.early_task he)
  have ho : old = BitVec.ofNat 64 (2 * 1 + (G 0).2.ph.wa.toNat) := Word.Entry.val_inj hr.2.2.1 (by
    have := hu.facts.gv
    rw [hpn] at this
    exact this)
  have hbw : b = (G 0).2.ph.wa := by
    rw [ho] at hb
    cases hw : (G 0).2.ph.wa <;> rw [hw] at hb
    · exact Bool.eq_false_iff.mpr fun h => absurd (hb.mp h) (by decide)
    · exact hb.mpr rfl
  subst ho
  have hv := hr.val
  obtain ⟨-, hY, -, -, hh, hacq, hq⟩ := hr
  replace hh : WG.hist m' = _ := hh
  refine inv_op hg (.inr rfl) hu hY hq rfl rfl rfl id (by cases b <;> rfl)
    (hu.shape.updTask (Ph.early_task he) (by cases b <;> rfl)
      (by dsimp only; rw [hx]; nofun)) (fun hc => ?_) (fun _ => rfl) fun h => ?_
  · rw [hh]
    refine hu.facts.finish (FEvent.hist_pos hu.ev) ht0 he hcur hrun (fun h => ?_) hd1 hc (hacq rfl) rfl
      ?_ ?_ ?_ rfl rfl rfl (by dsimp only; rw [hbw])
    · revert h hs1; cases (G 0).2.ph <;> decide
    · simp only [Word.rmwEnt, show AtomicOrder.acqRel.isRel = true from rfl, ↓reduceIte]
      first
      | exact VClock.le_merge_right _ _
      | exact VClock.le_merge_left _ _
    · simp only [Word.rmwEnt, show AtomicOrder.acqRel.isRel = true from rfl, ↓reduceIte]
      first
      | exact VClock.le_merge_left _ _
      | exact VClock.le_merge_right _ _
    · have : Gp.newest m' = nw (WG.hist m') := rfl
      rw [this, hh, nw_push] at hv
      cases hw : (G 0).2.ph.wa <;> rw [hw] at hv <;> exact val_of hv (by decide)
  · -- no task finishes during the reset
    rw [upd_ne _ _ (Ne.symm ht0)] at h
    rw [h] at hrun; cases hrun

/-- **After `isDone`'s load**: nothing changed. -/
theorem inv_poll {G : ThreadId → Gh} {rY : Res} {m m' : Mem} {rM : Res} {v : BitVec 64}
    {ord : AtomicOrder} (hg : G 0 = gO rM { ph := .zr }) (hu : U Lo G (rsum (WG.cellsR m) rY) m)
    (hr : Gp.Load (L Lo) 0 ord v G rY m m') :
    (proto Lo taskOf).inv (upd G 0 (gO rM { ph := .zr })) m' := by
  obtain ⟨-, hY, -, hh, hq⟩ := hr
  replace hh : WG.hist m' = WG.hist m := hh
  refine inv_mainOp hg hu hY hq rfl rfl rfl rfl rfl id id id id ⟨rfl, rfl⟩ fun hc => ?_
  have hx : ({ ph := .zr } : X) = (fun u => (G u).2) 0 := by dsimp only; rw [hg]; rfl
  rw [hx, upd_same, hh]
  exact hu.facts.mono hc

/-! ## A thread's own ghost steps -/

/-- **`U` after a thread's own ghost step** to `g`, across a step that keeps the memory model's data
(none, or a join): the event's invariant, the shape and the rounds are given. -/
theorem U.place {G : ThreadId → Gh} {rX : Res} {m m' : Mem} {t : ThreadId} {g : Gh}
    (hu : U Lo G rX m) (hb : m'.blocks = m.blocks) (ha : m'.atomics = m.atomics)
    (hf : m'.footprint = m.footprint) (hh : ∀ l, m'.heap l = m.heap l)
    (hts : m'.threads.size = m.threads.size) (hw : m'.waiters = m.waiters)
    (hn : m.nextMsg ≤ m'.nextMsg)
    (hclk : ∀ u : ThreadId, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true)
    (hI : E.Inv (L Lo) (upd G t g) m) (hlW : WLive g → WLive (G t)) (hlE : ELive g → ELive (G t))
    (hsh : Shape (upd (fun u => (G u).2) t g.2) m')
    (hfc : Facts (upd (fun u => (G u).2) t g.2) (WG.hist m) (EV.hist m) m'.clocks)
    (hlg : g.2.ph.off = true → g.1.ph = .gone)
    (hbk : (upd G t g 0).2.ph = .rs → (L Lo).WayBack 0 m' cntV) : U Lo (upd G t g) rX m' := by
  obtain ⟨hwG, hhG⟩ := hu.wg.fields_size hb ha hf hts hclk
  obtain ⟨hwE, hhE⟩ := hu.ev.fields_size hb ha hf hts hclk
  have hkE : EV.key m' = EV.key m := Mem.wordKey_of_blocks hb _ _ _
  have hkL : (L Lo).key m' = (L Lo).key m := Mem.wordKey_of_blocks hb _ _ _
  refine ⟨hu.rest.congr fun l _ => hh l, hu.blk.of_blocks hb, hwG.anti fun u h => ?_,
    hwE.anti fun u h => ?_,
    hI.frame (t := t) (fun _ _ => rfl) rfl rfl hhE hw hclk (Nat.le_of_eq hts.symm) id id
      (hu.einv.fresh.of_eq ha hn) hkE hkL,
    fun w hw' => by rw [hw] at hw'; rw [hkE, hkL]; exact hu.q w hw', by rw [upd_snd]; exact hsh,
    by rw [upd_snd, hhG, hhE]; exact hfc, fun u h => ?_, hbk⟩
  · by_cases e : u = t
    · subst e; rw [upd_self] at h; exact hlW h
    · rwa [upd_ne _ _ e] at h
  · by_cases e : u = t
    · subst e; rw [upd_self] at h; exact hlE h
    · rwa [upd_ne _ _ e] at h
  · by_cases e : u = t
    · subst e; rw [upd_self] at h ⊢; exact hlg h
    · rw [upd_ne _ _ e] at h ⊢; exact hu.lg u h

/-- `U.place` at the same memory. -/
theorem U.ghost {G : ThreadId → Gh} {rX : Res} {m : Mem} {t : ThreadId} {g : Gh}
    (hu : U Lo G rX m) (hI : E.Inv (L Lo) (upd G t g) m) (hlW : WLive g → WLive (G t))
    (hlE : ELive g → ELive (G t)) (hsh : Shape (upd (fun u => (G u).2) t g.2) m)
    (hfc : Facts (upd (fun u => (G u).2) t g.2) (WG.hist m) (EV.hist m) m.clocks)
    (hlg : g.2.ph.off = true → g.1.ph = .gone)
    (hbk : (upd G t g 0).2.ph = .rs → (G 0).2.ph = .rs) : U Lo (upd G t g) rX m :=
  hu.place rfl rfl rfl (fun _ => rfl) rfl rfl (Nat.le_refl _) (fun _ => VClock.le_refl _) hI hlW hlE hsh
    hfc hlg fun h => hu.bk (hbk h)

/-- **`main` after its first wait**: the first task's set happened before it (`FGroup.Done`), or it did
not wait. -/
theorem inv_waited {G : ThreadId → Gh} {m : Mem} {rM : Res} {b : Bool}
    (hi : (proto Lo taskOf).inv (upd G 0 (gO rM { ph := if b then .e1 else .s1, wk := b })) m)
    (hd : Gp.Done 0 (upd G 0 (gO rM { ph := if b then .e1 else .s1, wk := b })) m) :
    (proto Lo taskOf).inv (upd G 0 (gO rM { ph := .s1, wk := b })) m := by
  cases b with
  | false => exact hi
  | true =>
    obtain ⟨-, -, hle, hset⟩ := hd
    obtain ⟨rX, hL, hu⟩ := hi
    have hG : upd (upd G 0 (gO rM { ph := if true then .e1 else .s1, wk := true })) 0
        (gO rM { ph := .s1, wk := true }) = upd G 0 (gO rM { ph := .s1, wk := true }) := upd_upd _ _ _ _
    have hs : (nw (EV.hist m)).Val (2 : BitVec 32) := hset (by rw [upd_self]; rfl)
    have hpos := FEvent.hist_pos hu.ev
    rw [← hG]
    refine ⟨rX, hL.relabel (t := 0) (by rw [upd_self]; rfl) (by rw [upd_self]; rfl)
      (by rw [upd_self]; rfl) (fun r hR => R_upd (by rw [upd_self]; rfl) hR), ?_⟩
    refine hu.ghost (hu.einv.out_upd (by rw [upd_self]; rfl) rfl (fun _ => rfl)
        (.inr fun _ => .inl ?_)) (fun _ => by rw [upd_self]; rfl) (fun _ => by rw [upd_self]; exact .inl rfl)
      (hu.shape.updMain rfl (by rw [upd_self]; nofun) (fun _ => rfl)
        (by rw [upd_self]; nofun) (by rw [upd_self]; exact ⟨rfl, rfl⟩))
      (hu.facts.waited hpos (by rw [upd_self]; rfl) rfl hs
        (hle _ (Nat.sub_lt hpos Nat.one_pos) FEvent.Cur.last hs)) nofun (by rw [upd_self]; nofun)
    rw [upd_self]
    exact ⟨.inl rfl, by rintro (h | h) <;> cases h⟩

/-- **`main` after the group's reset**: the event is unset, `main` gives the waiter's role up and comes
back to the lock (`FLock.Inv.back`). -/
theorem inv_back {G : ThreadId → Gh} {m : Mem} {rM : Res} {w : Bool} (hz : E.ResetBy 0 m)
    (hi : (proto Lo taskOf).inv (upd G 0 (gX rM { ph := .rs, wk := w })) m) :
    (proto Lo taskOf).inv (upd G 0 (gO rM { ph := .zr })) m := by
  obtain ⟨rX, hL, hu⟩ := hi
  have hG : upd (upd G 0 (gX rM { ph := .rs, wk := w })) 0 (gO rM { ph := .zr }) =
      upd G 0 (gO rM { ph := .zr }) := upd_upd _ _ _ _
  have h0 : (upd G 0 (gX rM { ph := .rs, wk := w }) 0).2 = { ph := .rs, wk := w } := by rw [upd_self]; rfl
  have hz' : (nw (EV.hist m)).Val (0 : BitVec 32) := hz.1
  have hex := unjoined hu.shape (u := 0) (by rw [h0]; nofun) (by rw [h0]; nofun)
  rw [← hG]
  refine ⟨rX, hL.back (by rw [upd_self]; rfl) rfl (by rw [upd_self]; rfl) rfl hex.1 hex.2
    (fun r hR => R_upd (by rw [upd_self]; rfl) hR) (hu.bk (by rw [h0])) (fun r hR l hl => ?_), ?_⟩
  · -- the lock's resource is the counter
    change up (pts (sPtr.add 20) 4 _) r at hR
    obtain ⟨_, _, _, bs, ⟨-, hbs, -, -⟩, hbytes⟩ := FTotalTriple.up_pts_iff_bytesAt.mp hR
    obtain ⟨h1, h2, h3⟩ := (up_bytesAt_some hbytes rfl l).mp fun h => hl (Res.owned_plain hR.2.2 h)
    have h2' : 20 ≤ l.2 := h2
    have h3' : l.2 < 20 + bs.size := h3
    rw [hbs] at h3'
    unfold cntV
    rw [ite_eq_left ⟨h1, h2', h3'⟩]; nofun
  · refine hu.ghost (hu.einv.leave (.inl (by rw [upd_self]; rfl)) (.inl rfl) nofun nofun
        (fun j hj hcur hv => ?_) (.inr fun _ => .inl ?_)) (fun _ => by rw [upd_self]; rfl)
      (fun _ => by rw [upd_self]; exact .inl rfl)
      (hu.shape.updMain rfl (by rw [h0]; nofun) (fun _ => rfl) (by rw [h0]; nofun)
        (by rw [h0]; exact ⟨rfl, rfl⟩))
      (hu.facts.back (by rw [h0]) rfl rfl hz') nofun (by rw [upd_self]; nofun)
    · -- the round has the reset's write only
      exfalso
      have hj' : j < (EV.hist m).size := hj
      have hlt : ¬ j < (EV.hist m).size - 1 := fun h => hcur _ h (Nat.sub_lt (by omega) Nat.one_pos) hz'
      obtain rfl : j = (EV.hist m).size - 1 := by omega
      exact absurd (FEvent.val_eq hv hz') (by decide)
    · rw [upd_self]
      exact ⟨.inr (.inr (.inl rfl)), by rintro (h | h) <;> cases h⟩

/-- **A task's end of its `set`** (`sd`): it leaves the event's code. -/
theorem inv_end {G : ThreadId → Gh} {m : Mem} {t : ThreadId} {rp : Res} {c : VClock}
    (hi : (proto Lo taskOf).inv (upd G t (E.set (gX rp { ph := .st, fc := c }) .sd)) m) :
    (proto Lo taskOf).inv (upd G t (gX rp { ph := .fin, fc := c })) m := by
  obtain ⟨rX, hL, hu⟩ := hi
  have hG : upd (upd G t (E.set (gX rp { ph := .st, fc := c }) .sd)) t (gX rp { ph := .fin, fc := c }) =
      upd G t (gX rp { ph := .fin, fc := c }) := upd_upd _ _ _ _
  have ht : (upd G t (E.set (gX rp { ph := .st, fc := c }) .sd) t).2 = { ph := .st, fc := c, e := .sd } := by
    rw [upd_self]; rfl
  have ht0 : t ≠ 0 := hu.shape.ne0 (by rw [ht]; rfl)
  have hns : ∀ g : Gh, g.2 = { ph := .fin, fc := c } → ¬ E.Live g := fun g h hl => by
    rcases hl.1 with h' | h' | h' | h'
    · have h'' : g.2.wk = true := h'
      rw [h] at h''; cases h''
    all_goals
      have h'' : g.2.ph = _ := h'
      rw [h] at h''; cases h''
  rw [← hG]
  refine ⟨rX, hL.relabel (t := t) (by rw [upd_self]; rfl) (by rw [upd_self]; rfl)
    (by rw [upd_self]; rfl) (fun r hR => R_upd (by rw [upd_self]; rfl) hR), ?_⟩
  refine hu.ghost (hu.einv.toOut (.inr (by rw [upd_self]; rfl)) (.inl rfl) nofun
      (fun h => by
        have h' : (upd G t (E.set (gX rp { ph := .st, fc := c }) .sd) t).2.wk = true := h
        rw [ht] at h'; cases h') nofun (.inr fun h => absurd h (hns _ rfl))) nofun
    (fun h => h.elim nofun fun h => absurd h (hns _ rfl))
    (hu.shape.updTask (by rw [ht]; rfl) rfl (by rw [ht]; nofun))
    (hu.facts.task ht0 (by rw [ht]; rfl) (fun _ => by rw [ht]; rfl)
      (by rw [ht]; rfl) nofun
      (iff_of_false (fun h => by cases h.1) (by rw [ht]; intro h; cases h.2)))
    (fun _ => rfl) fun h => by rwa [upd_ne _ _ (Ne.symm ht0)] at h

/-- **A task's next place before its finish**, at the same memory. -/
theorem U.task {G : ThreadId → Gh} {rX : Res} {m : Mem} {t : ThreadId} {f : FLG} {p₀ p₁ : Ph}
    (hu : U Lo (upd G t (f, { ph := p₀ })) rX m) (h₀ : p₀.early = true) (h₁ : p₁.early = true) :
    U Lo (upd G t (f, { ph := p₁ })) rX m := by
  have ht : (upd G t (f, ({ ph := p₀ } : X)) t).2 = { ph := p₀ } := by rw [upd_self]
  have hG : upd (upd G t (f, ({ ph := p₀ } : X))) t (f, { ph := p₁ }) = upd G t (f, { ph := p₁ }) :=
    upd_upd _ _ _ _
  have ht0 : t ≠ 0 := hu.shape.ne0 (by rw [ht]; exact Ph.early_task h₀)
  have hlv : ∀ {p : Ph}, p.early = true → p.off = false ∧ p.fd = false ∧ p ≠ .st := fun {p} h => by
    revert h; cases p <;> decide
  have hwl : WLive (upd G t (f, ({ ph := p₀ } : X)) t) := by unfold WLive; rw [ht]; exact Ph.early_lv h₀
  rw [← hG]
  refine hu.ghost (hu.einv.out_upd (by rw [upd_self]; rfl) rfl
      (fun h => by
        have h' : (upd G t (f, ({ ph := p₀ } : X)) t).2.wk = true := h
        rw [ht] at h'; cases h')
      (.inr fun _ => .inr (hu.facts.zl t hwl))) (fun _ => hwl) (fun _ => .inl hwl)
    (hu.shape.updTask (by rw [ht]; exact Ph.early_task h₀) (Ph.early_task h₁)
      (by dsimp only; rw [ht]; intro h; have h' : p₀ = .fin := h; rw [h'] at h₀; cases h₀))
    (hu.facts.task ht0 (by dsimp only; rw [ht]; exact (hlv h₁).2.1.trans (hlv h₀).2.1.symm)
      (fun h => by rw [ht] at h; exact absurd (h.symm.trans (hlv h₀).2.1) (by decide))
      (by dsimp only; rw [ht]) (fun _ => hwl)
      (iff_of_false (fun h => (hlv h₁).2.2 h.1) (by rw [ht]; exact fun h => (hlv h₀).2.2 h.1)))
    (fun h => absurd (h.symm.trans (hlv h₁).1) (by decide))
    fun h => by rwa [upd_ne _ _ (Ne.symm ht0)] at h

/-- `U.task` for the protocol, at the same store of the counter. -/
theorem inv_task {G : ThreadId → Gh} {m : Mem} {t : ThreadId} {f : FLG} {p₀ p₁ : Ph}
    (hi : (proto Lo taskOf).inv (upd G t (f, { ph := p₀ })) m) (h₀ : p₀.early = true)
    (h₁ : p₁.early = true) (hc : ({ ph := p₁ } : X).cnt = ({ ph := p₀ } : X).cnt) :
    (proto Lo taskOf).inv (upd G t (f, { ph := p₁ })) m := by
  obtain ⟨rX, hL, hu⟩ := hi
  have := hL.relabel (t := t) (g := (f, { ph := p₁ })) (by rw [upd_self]; rfl)
    (by rw [upd_self]; rfl) (by rw [upd_self]; rfl)
    (fun r hR => R_upd (by rw [upd_self]; exact hc) hR)
  rw [upd_upd] at this
  exact ⟨rX, this, hu.task h₀ h₁⟩

/-! ## The spawns -/

/-- **The threads after `main`'s spawn of task `k`**: one more, spawned by `main`, not joined. -/
theorem shape_spawn {Y : ThreadId → X} {m m' : Mem} {k : ThreadId} {x : X} (h : Shape Y m)
    (hk : (Y 0).ph = .sm1 ∧ x.ph = .w1 ∧ k = 1 ∨ (Y 0).ph = .sm2 ∧ x.ph = .w2 ∧ k = 2)
    (hm : m'.threads = m.threads.push { spawner := 0, joined := false }) :
    m.threads.size = k ∧ Y k = {} ∧ Shape (upd (upd Y k { ph := .lk }) 0 x) m' := by
  obtain ⟨h00, -, hn, hc⟩ := h
  have hk0 : k ≠ 0 := by rcases hk with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> decide
  have e0 : upd (upd Y k { ph := .lk }) 0 x 0 = x := upd_self _ _ _
  have ek : upd (upd Y k { ph := .lk }) 0 x k = { ph := .lk } := by rw [upd_ne _ _ hk0, upd_self]
  have eu : ∀ u, u ≠ 0 → u ≠ k → upd (upd Y k { ph := .lk }) 0 x u = Y u :=
    fun u h0 hk => by rw [upd_ne _ _ h0, upd_ne _ _ hk]
  have hpush : ∀ i, i < m.threads.size →
      (m.threads.push ({ spawner := 0, joined := false } : ThreadRec))[i]? = m.threads[i]? :=
    fun i hi => by simp only [Array.getElem?_push]; rw [ite_eq_right_iff.mpr (by omega)]
  have hnew : (m.threads.push ({ spawner := 0, joined := false } : ThreadRec))[m.threads.size]? =
      some { spawner := 0, joined := false } := by simp
  generalize upd (upd Y k { ph := .lk }) 0 x = Y' at e0 ek eu ⊢
  rcases hk with ⟨h0, hx, rfl⟩ | ⟨h0, hx, rfl⟩
  · rcases hc with ⟨a, -, c, d⟩ | ⟨-, b, -⟩ | ⟨-, b, -⟩
    · refine ⟨a, c, ?_, by rw [e0, hx]; rfl, fun u hu => ?_, .inr (.inl ⟨?_, ?_, ?_, ?_, ?_⟩)⟩
      · rw [hm, hpush 0 (by omega)]; exact h00
      · rw [eu u (ne3 hu (by decide)) (ne3 hu (by decide))]; exact hn u hu
      · rw [hm, Array.size_push, a]
      · rw [e0, hx]; rfl
      · rw [hm, show 1 = m.threads.size by omega]; exact hnew
      · rw [ek]; rfl
      · rw [eu 2 (by decide) (by decide)]; exact d
    · rw [h0] at b; cases b
    · rw [h0] at b; cases b
  · rcases hc with ⟨-, b, -⟩ | ⟨a, -, c, d, f⟩ | ⟨-, b, -⟩
    · rw [h0] at b; cases b
    · refine ⟨a, f, ?_, by rw [e0, hx]; rfl, fun u hu => ?_,
        .inr (.inr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)⟩
      · rw [hm, hpush 0 (by omega)]; exact h00
      · rw [eu u (ne3 hu (by decide)) (ne3 hu (by decide))]; exact hn u hu
      · rw [hm, Array.size_push, a]
      · rw [e0, hx]; rfl
      · rw [eu 1 (by decide) (by decide)]; exact d
      · rw [ek]; rfl
      · rw [hm, hpush 1 (by omega), c, e0, hx]; rfl
      · rw [hm, show 2 = m.threads.size by omega, e0, hx]; exact hnew
      · rw [e0, hx]; nofun
    · rw [h0] at b; cases b

/-- The places of a spawn: `main` started the round's finish, and spawns the round's task. -/
abbrev Spawns (p₀ p₁ : Ph) (k : ThreadId) : Prop :=
  p₀ = .sm1 ∧ p₁ = .w1 ∧ k = 1 ∨ p₀ = .sm2 ∧ p₁ = .w2 ∧ k = 2

/-- **`main`'s spawn of task `k`** keeps `U`: the task starts at `lk` with a clock above `main`'s. -/
theorem U_spawn {G : ThreadId → Gh} {rX : Res} {m m' : Mem} {k : ThreadId} {rM rP : Res}
    {p₀ p₁ : Ph} (hu : U Lo G rX m) (hg : (G 0).2 = { ph := p₀ }) (hk : Spawns p₀ p₁ k)
    (hcs : m.clocks.size = m.threads.size)
    (hf : (Thread.fork.run { m with current := 0 }).run = some (.ok (k, m'))) :
    U Lo (upd (upd G k (gO rP { ph := .lk })) 0 (gO rM { ph := p₁ })) rX m' := by
  have hfork := hf
  change ((Thread.forkWith false).run { m with current := 0 }).run = some (.ok (k, m')) at hfork
  have hrun := hfork
  rw [Proto.forkWith_run] at hrun
  simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hrun
  obtain ⟨-, hm'⟩ := hrun
  have hY : (fun u => (upd (upd G k (gO rP { ph := .lk })) 0 (gO rM { ph := p₁ }) u).2) =
      upd (upd (fun u => (G u).2) k { ph := .lk }) 0 { ph := p₁ } := by rw [upd_snd, upd_snd]; rfl
  have hk' : (G 0).2.ph = .sm1 ∧ ({ ph := p₁ } : X).ph = .w1 ∧ k = 1 ∨
      (G 0).2.ph = .sm2 ∧ ({ ph := p₁ } : X).ph = .w2 ∧ k = 2 := by rw [hg]; exact hk
  obtain ⟨hsz, hGk, hsh⟩ := shape_spawn (m' := m') hu.shape hk' (by rw [← hm'])
  have hk0 : k ≠ 0 := by rcases hk with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> decide
  have ht0 : 0 < m.threads.size := by rw [hsz]; exact Nat.pos_of_ne_zero hk0
  obtain ⟨hclk, hnew⟩ := fork_mem_clocks ht0 hcs hfork
  rw [hsz] at hnew
  have hl0 : WLive (G 0) := hu.main_live
  have hX : ∀ u, u ≠ 0 → u ≠ k →
      upd (upd G k (gO rP { ph := .lk })) 0 (gO rM { ph := p₁ }) u = G u :=
    fun u h0 hk => by rw [upd_ne _ _ h0, upd_ne _ _ hk]
  have hlv : ∀ u, u < m.threads.size →
      ELive (upd (upd G k (gO rP { ph := .lk })) 0 (gO rM { ph := p₁ }) u) → ELive (G u) :=
    fun u hu' h => by
      by_cases e0 : u = 0
      · subst e0; exact .inl hl0
      · rwa [hX u e0 (by rw [← hsz]; exact Nat.ne_of_lt hu')] at h
  obtain ⟨hwG, hhG⟩ := hu.wg.forkLive (A' := fun u =>
      WLive (upd (upd G k (gO rP { ph := .lk })) 0 (gO rM { ph := p₁ }) u)) ht0 hcs hfork
    (fun u hu' h => by
      by_cases e0 : u = 0
      · subst e0; exact hl0
      · rwa [hX u e0 (by rw [← hsz]; exact Nat.ne_of_lt hu')] at h) (fun _ => hl0)
  obtain ⟨hwE, hhE⟩ := hu.ev.forkLive (A' := fun u =>
      ELive (upd (upd G k (gO rP { ph := .lk })) 0 (gO rM { ph := p₁ }) u)) ht0 hcs hfork
    hlv (fun _ => .inl hl0)
  have hns : ∀ (g : Gh), g.2.wk = false → g.2.ph = .lk ∨ g.2.ph = p₁ → ¬ E.Live g := by
    intro g h1 h2 hl
    have hp : g.2.ph ≠ .st ∧ g.2.ph ≠ .rs ∧ g.2.ph ≠ .zr := by
      rcases h2 with h | h <;> rw [h]
      · decide
      · rcases hk with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> decide
    rcases hl.1 with h | h | h | h
    · exact absurd (h1.symm.trans h) (by decide)
    · exact hp.1 h
    · exact hp.2.1 h
    · exact hp.2.2 h
  have hJ : E.Inv (L Lo) (upd (upd G k (gO rP { ph := .lk })) 0 (gO rM { ph := p₁ })) m :=
    FEvent.Inv.out_upd (FEvent.Inv.out_upd hu.einv (t := k) (g := gO rP { ph := .lk })
      (show (G k).2.e = .out by rw [hGk]) rfl
      (fun h => by
        have h' : (G k).2.wk = true := h
        rw [hGk] at h'; cases h')
      (.inr fun h => absurd h (hns _ rfl (.inl rfl))))
    (t := 0) (g := gO rM { ph := p₁ })
    (by rw [upd_ne _ _ (Ne.symm hk0)]; show (G 0).2.e = .out; rw [hg]) rfl
    (fun h => by
      rw [upd_ne _ _ (Ne.symm hk0)] at h
      have h' : (G 0).2.wk = true := h
      rw [hg] at h'; cases h')
    (.inr fun h => absurd h (hns _ rfl (.inr rfl)))
  have hF := hu.facts.spawn (x := { ph := p₁ }) hk0 hGk hk' rfl hclk hnew
  have hoff : p₁.off = false ∧ p₁ ≠ .rs := by
    rcases hk with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> decide
  subst hm'
  refine ⟨hu.rest.congr fun _ _ => rfl, hu.blk, hwG, hwE,
    hJ.frame (t := 0) (fun _ _ => rfl) rfl rfl hhE rfl hclk (by simp) id id
      (hu.einv.fresh.of_eq rfl (Nat.le_refl _)) rfl rfl, hu.q, by rw [hY]; exact hsh,
    by rw [hY, hhG, hhE]; exact hF, fun u h => ?_, fun h => ?_⟩
  · by_cases e0 : u = 0
    · subst e0; rw [upd_self] at h; exact absurd (h.symm.trans hoff.1) (by decide)
    by_cases ek : u = k
    · subst ek; rw [upd_ne _ _ hk0, upd_self] at h; cases h
    rw [hX u e0 ek] at h ⊢; exact hu.lg u h
  · rw [upd_self] at h; exact absurd h hoff.2

/-- The counter after a spawn: the new task has not stored it. -/
theorem R_spawn {G : ThreadId → Gh} {k : ThreadId} {rM rP : Res} {p₁ : Ph} {r : Res}
    (hGk : (G k).2 = {}) (h : (L Lo).R G r) :
    (L Lo).R (upd (upd G k (gO rP { ph := .lk })) 0 (gO rM { ph := p₁ })) r := by
  have hc : ∀ u, u ≠ 0 →
      (upd (upd G k (gO rP { ph := .lk })) 0 (gO rM { ph := p₁ }) u).2.cnt = (G u).2.cnt :=
    fun u hu => by
      rw [upd_ne _ _ hu]
      by_cases e : u = k
      · subst e; rw [upd_self, hGk]; rfl
      · rw [upd_ne _ _ e]
  exact R_congr (Y := fun u => (G u).2) (Y' := fun u => (upd (upd G k _) 0 _ u).2)
    (hc 1 (by decide)) (hc 2 (by decide)) h

/-- **`main`'s spawn of task `k`**: `main` copies its duplicable plain mode `rM` for the task
(`EUpd.plain_split`), then forks. -/
theorem inv_spawnK {G : ThreadId → Gh} {m m' : Mem} {c k : ThreadId} {rM : Res} {p₀ p₁ : Ph}
    (hp : rM.Plain) (hi : (proto Lo taskOf).inv G m) (hg : G 0 = gO rM { ph := p₀ })
    (hk : Spawns p₀ p₁ k)
    (hf : (Thread.fork.run { m with current := 0 }).run = some (.ok (c, m'))) :
    c = k ∧ ∃ rP, plain rP ∧
      (proto Lo taskOf).inv (upd (upd G k (gO rP { ph := .lk })) 0 (gO rM { ph := p₁ })) m' := by
  obtain ⟨rX, hL, hU⟩ := hi
  have hnrs : (G 0).2.ph ≠ .rs := by
    rw [hg]; rcases hk with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact Ph.noConfusion
  have hL₀ : (L Lo).Inv (upd G 0 (G 0)) rX { m with current := 0 } := by
    rw [upd_same]; exact hL.cur 0
  obtain ⟨r, ⟨r₁, rP, hd, rfl, hr₁, hpP⟩, hL'⟩ := hL₀.eupdPart (proto Lo taskOf) rfl
    (by rw [hg]; exact fun h => nomatch h) (EUpd.plain_split (P := fun r => r = (L Lo).part (G 0))
      fun r hr => by rw [hr, hg]; exact hp)
  have hrM : rM = r₁ := by rw [hr₁, hg]; rfl
  subst hrM
  -- `U` at the new split of `main`'s part
  have hU' : U Lo (upd G 0 ((L Lo).setPart (G 0) (rsum rM rP))) rX { m with current := 0 } := by
    obtain ⟨rY, rfl, hY⟩ := StructLo.Rest.split (fun _ => ev_box) hU.rest
    exact U_own_native (m := { m with current := 0 }) (m' := { m with current := 0 }) (rY := rY)
      (r := rsum rM rP) (hU.atStop 0) hY (FStepIn.refl _ _) (fun _ _ => rfl) rfl hL'
      fun h => absurd h hnrs
  have hG' : upd G 0 ((L Lo).setPart (G 0) (rsum rM rP)) 0 = gO (rsum rM rP) { ph := p₀ } := by
    rw [upd_self, hg]; rfl
  have hk0 : k ≠ 0 := by rcases hk with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> decide
  have he : upd (upd (upd G 0 ((L Lo).setPart (G 0) (rsum rM rP))) k (gO rP { ph := .lk }))
      0 (gO rM { ph := p₁ }) = upd (upd G k (gO rP { ph := .lk })) 0 (gO rM { ph := p₁ }) := by
    rw [upd_comm G _ _ (Ne.symm hk0), upd_upd]
  suffices hs : c = k ∧ (proto Lo taskOf).inv (upd (upd (upd G 0 ((L Lo).setPart (G 0) (rsum rM rP))) k
      (gO rP { ph := .lk })) 0 (gO rM { ph := p₁ })) m' from ⟨hs.1, rP, hpP, he ▸ hs.2⟩
  clear he
  generalize upd G 0 ((L Lo).setPart (G 0) (rsum rM rP)) = G₀ at hL' hU' hG' ⊢
  obtain ⟨hsz, hGk, -⟩ := shape_spawn (x := { ph := p₁ })
    (m' := { m with threads := m.threads.push { spawner := 0, joined := false } }) hU'.shape
    (by dsimp only; rw [hG']; exact hk) rfl
  have hsz' : m.threads.size = k := hsz
  have hcs : m.clocks.size = m.threads.size := hL.w.csize
  have hfork := hf
  change ((Thread.forkWith false).run { m with current := 0 }).run = some (.ok (c, m')) at hfork
  rw [Proto.forkWith_run] at hfork
  simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hfork
  obtain rfl : c = k := by rw [← hfork.1]; exact hsz
  refine ⟨rfl, rX, ?_, U_spawn hU' (by rw [hG']; rfl) hk hcs hf⟩
  exact hL'.fork (t := 0) (g₁ := gO rM { ph := p₁ }) (g₀ := gO rP { ph := .lk })
    (by rw [hG']; rfl) hf (by rw [hG']; rfl)
    (by show FHeap.Disjoint rM.heap rP.heap; rw [(plain_ghost hpP).1]; exact FHeap.disjoint_empty _)
    rfl rfl rfl rfl fun r hR => R_spawn hGk hR

/-- `main`'s first spawn. -/
theorem inv_spawn1 {G : ThreadId → Gh} {m m' : Mem} {c : ThreadId} {rM : Res} (hp : rM.Plain)
    (hi : (proto Lo taskOf).inv G m) (hg : G 0 = gO rM { ph := .sm1 })
    (hf : (Thread.fork.run { m with current := 0 }).run = some (.ok (c, m'))) :
    c = 1 ∧ ∃ rP, plain rP ∧
      (proto Lo taskOf).inv (upd (upd G 1 (gO rP { ph := .lk })) 0 (gO rM { ph := .w1 })) m' :=
  inv_spawnK hp hi hg (.inl ⟨rfl, rfl, rfl⟩) hf

/-- `main`'s second spawn, in the second round. -/
theorem inv_spawn2 {G : ThreadId → Gh} {m m' : Mem} {c : ThreadId} {rM : Res} (hp : rM.Plain)
    (hi : (proto Lo taskOf).inv G m) (hg : G 0 = gO rM { ph := .sm2 })
    (hf : (Thread.fork.run { m with current := 0 }).run = some (.ok (c, m'))) :
    c = 2 ∧ ∃ rP, plain rP ∧
      (proto Lo taskOf).inv (upd (upd G 2 (gO rP { ph := .lk })) 0 (gO rM { ph := .w2 })) m' :=
  inv_spawnK hp hi hg (.inr ⟨rfl, rfl, rfl⟩) hf

/-! ## The joins -/

/-- **`main`'s join call** of task `k`: it consumes the task's handle and waits. -/
theorem inv_call {G : ThreadId → Gh} {m : Mem} {rM : Res} {w : Bool} {k : ThreadId} {rec : ThreadRec}
    {p₀ p₁ : Ph} (hi : (proto Lo taskOf).inv (upd G 0 (gO rM { ph := p₀, wk := w })) m)
    (hc : m.current = 0) (hr : m.threads[k]? = some rec)
    (hk : k = 1 ∧ p₀ = .e2 ∧ p₁ = .jw1 ∨ k = 2 ∧ p₀ = .j1 ∧ p₁ = .jw2) :
    (proto Lo taskOf).inv (upd G 0 (gO rM { ph := p₁, wk := w })) (m.claimed k rec) := by
  obtain ⟨rX, hL, hu⟩ := hi
  have hX0 : (upd G 0 (gO rM { ph := p₀, wk := w }) 0).2 = { ph := p₀, wk := w } := by
    rw [upd_self]; rfl
  have hl₀ : p₀.late = true := by rcases hk with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> rfl
  have hl₁ : p₁.late = true := by rcases hk with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> rfl
  have hd₀ : p₀.dn = true := by rcases hk with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> rfl
  have hd₁ : p₁.dn = true := by rcases hk with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> rfl
  have hoff : p₁.off = false ∧ p₁ ≠ .rs := by
    rcases hk with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> decide
  have hcn : ({ ph := p₁, wk := w } : X).cnt = ({ ph := p₀, wk := w } : X).cnt := by
    rcases hk with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> rfl
  obtain ⟨-, -, -, hr1, hr2⟩ := hu.shape.size3 (by rw [hX0]; exact hl₀)
  rw [hX0] at hr1 hr2
  have hj1 : p₁.rec1.joined = true → p₀.rec1.joined = true := by
    rcases hk with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> decide
  have h1f : p₀.rec1.joined = true → (upd G 0 (gO rM { ph := p₀, wk := w }) 1).2.ph = .fin := by
    rcases hu.shape.2.2.2 with ⟨-, a, -⟩ | ⟨-, a, -⟩ | ⟨-, -, -, -, -, -, hj⟩
    · exfalso; dsimp only at a; rw [hX0] at a; revert a hl₀; cases p₀ <;> intro h h' <;> first | (cases h; done) | (cases h'; done)
    · exfalso; dsimp only at a; rw [hX0] at a; revert a hl₀; cases p₀ <;> intro h h' <;> first | (cases h; done) | (cases h'; done)
    · dsimp only at hj; rw [hX0] at hj; exact hj
  have hG := upd_upd G 0 (gO rM { ph := p₀, wk := w }) (gO rM { ph := p₁, wk := w })
  have hsh : Shape (upd (fun u => (upd G 0 (gO rM { ph := p₀, wk := w }) u).2) 0
      { ph := p₁, wk := w }) (m.claimed k rec) := by
    refine hu.shape.join (by rw [hX0]; exact hl₀) hl₁ ?_ claimed_size ?_ ?_ fun h => h1f (hj1 h)
    · exact claimed_ne (by rcases hk with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide)
    · rcases hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · rw [claimed_rec hr, hc]; obtain rfl := Option.some.inj (hr.symm.trans hr1); rfl
      · rw [claimed_ne (by decide)]; exact hr1
    · rcases hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · rw [claimed_ne (by decide)]; exact hr2
      · rw [claimed_rec hr, hc]; obtain rfl := Option.some.inj (hr.symm.trans hr2); rfl
  refine ⟨rX, ?_, ?_⟩
  · have := (hL.relabel (t := 0) (g := gO rM { ph := p₁, wk := w }) (by rw [upd_self]; rfl)
      (by rw [upd_self]; rfl) (by rw [upd_self]; rfl)
      (fun r hR => R_upd (by rw [upd_self]; exact hcn) hR)).claim hr
    rwa [hG] at this
  · have hlm := hu.main_live
    have := hu.place (t := 0) (g := gO rM { ph := p₁, wk := w }) (m' := m.claimed k rec) rfl rfl rfl
      (fun _ => rfl) claimed_size rfl (Nat.le_refl _) (fun _ => VClock.le_refl _)
      (hu.einv.out_upd (by show (upd G 0 _ 0).2.e = _; rw [hX0]) rfl
        (fun h => by have h' : (upd G 0 _ 0).2.wk = true := h; rw [hX0] at h'; exact h')
        (.inr fun _ => .inr (hu.facts.zl 0 hlm))) (fun _ => hlm) (fun _ => .inl hlm) hsh
      (hu.facts.join (by rw [hX0]; exact hd₀) hd₁ (by rw [hX0]; rfl) fun _ => VClock.le_refl _)
      (fun h => absurd (h.symm.trans hoff.1) (by decide)) (by rw [upd_self]; exact fun h => absurd h hoff.2)
    rwa [hG] at this

/-- **`main`'s join of task 1** after its second wait: it takes the task's part, and task 1 is joined at
`j1`. -/
theorem wp_join1 {σ : Type} {s : σ} {G : ThreadId → Gh} {m : Mem} {n : Nat} {rM : Res} {w : Bool}
    (hi : (proto Lo taskOf).inv (upd G 0 (gO rM { ph := .e2, wk := w })) m) (hcur : m.current = 0)
    {Q : Unit × σ → (ThreadId → Gh) → Mem → Nat → Prop}
    (h : ∀ k G₁ m' rM', n = k + 1 → m'.current = 0 →
      (proto Lo taskOf).inv (upd G₁ 0 (gO rM' { ph := .j1, wk := w })) m' → Q ((), s) G₁ m' k) :
    (proto Lo taskOf).WP 0 ((joinC 1 : CM Tgt σ Unit).run s) Q G m n := by
  have hr : m.threads[1]? = some { spawner := 0, joined := false } := by
    obtain ⟨_, -, hu⟩ := hi
    have := (hu.shape.size3 (by rw [upd_self]; rfl)).2.2.2.1
    rw [upd_self] at this; exact this
  refine WP.joinC hr (handleOpen_own hr hcur.symm rfl) (by rw [hcur]; decide) fun k hk =>
    ⟨_, inv_call hi hcur hr (.inl ⟨rfl, rfl, rfl⟩), fun G₁ m₁ hg hi₁ => ?_⟩
  obtain ⟨rX, hL, hu⟩ := hi₁
  have hX0 : (G₁ 0).2 = { ph := .jw1, wk := w } := by rw [hg]; rfl
  obtain ⟨hs3, ht1, ht2, hr1, hr2⟩ := hu.shape.size3 (by rw [hX0]; rfl)
  rw [hX0] at hr1 hr2
  refine ⟨fun _ => ⟨by show (0 : Nat) < 1; decide, by rw [hs3]; decide, ⟨rfl, .inl rfl, rfl⟩,
    joinValid_main hu.shape.1 rfl hr1⟩, fun hfin m' hj => ?_⟩
  have h10 : (1 : ThreadId) ≠ 0 := by decide
  have hl := hL.join (t := 0) (u := 1) (g := gO (rsum rM ((L Lo).own G₁ m₁ 1)) { ph := .j1, wk := w })
    h10 h10 (by rw [hg]; rfl) hfin.1 hj (by show _ = rsum (G₁ 0).1.part _; rw [hg]; rfl) rfl rfl
    (fun r hR => R_upd (by rw [hX0]; rfl) hR)
    (.none fun l => .inr (hL.own_unshared
      (by rw [show (L Lo).ph (G₁ 1) = .gone from hfin.1]; rfl) hfin.2.2.2 l))
  obtain ⟨rec, hrec, -, hm'⟩ := join_eq hj
  obtain rfl : rec = _ := Option.some.inj (hrec.symm.trans hr1)
  have hth : m'.threads = m₁.threads.set! 1 { spawner := 0, joined := true, joiner := some 0 } := by
    rw [hm']; rfl
  have hclk : ∀ u : ThreadId, VClock.le (m₁.clocks[u]!) (m'.clocks[u]!) = true := fun u => by
    rw [hm']; show VClock.le _ ((m₁.clocks.set! 0 _)[u]!) = true
    rw [Proto.getElem!_set!_ite]
    split
    · rename_i hu0; obtain ⟨rfl, -⟩ := hu0
      exact VClock.le_trans (VClock.le_bump _ _) (VClock.le_merge_left _ _)
    · exact VClock.le_refl _
  have hsh : Shape (upd (fun u => (G₁ u).2) 0 { ph := .j1, wk := w }) m' := by
    refine hu.shape.join (by rw [hX0]; rfl) rfl ?_ (by rw [hth, Array.size_set!]) ?_ ?_
      (fun _ => hfin.2.1) <;>
      rw [hth, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
    · rw [ite_eq_right (by decide)]
    · rw [ite_eq_left rfl, ite_eq_left (by rw [hs3]; decide)]; rfl
    · rw [ite_eq_right (by decide)]; exact hr2
  have hlm := hu.main_live
  have hU := hu.place (t := 0) (g := gO (rsum rM ((L Lo).own G₁ m₁ 1)) { ph := .j1, wk := w }) (m' := m')
    (by rw [hm']) (by rw [hm']) (by rw [hm']) (fun l => by rw [hm']; rfl)
    (by rw [hth, Array.size_set!]) (by rw [hm']) (Nat.le_of_eq (by rw [hm'])) hclk
    (hu.einv.out_upd (by show (G₁ 0).2.e = _; rw [hX0]) rfl
      (fun h => by have h' : (G₁ 0).2.wk = true := h; rw [hX0] at h'; exact h')
      (.inr fun _ => .inr (hu.facts.zl 0 hlm))) (fun _ => hlm) (fun _ => .inl hlm) hsh
    (hu.facts.join (by rw [hX0]; rfl) rfl (by rw [hX0]; rfl) hclk) nofun
    (by rw [upd_self]; nofun)
  exact h k G₁ m' (rsum rM ((L Lo).own G₁ m₁ 1)) hk (by rw [hm']) ⟨rX, hl, hU⟩

/-- **The memory after `main`'s joins**: the block of the `Tally` is live, `main` runs and joined every
other thread, and the block's bytes decode as a `Tally` whose counter is 2. -/
structure End {μT : Type} [Enc μT] (nOf : μT → BitVec 32) (m : Mem) : Prop where
  blk : st.BlkOk m
  cur : m.current = 0
  csize : m.clocks.size = m.threads.size
  all : ∀ i < m.threads.size, ∃ r, m.threads[i]? = some r ∧ r.joined = true ∧ r.released = false ∧
    (i = 0 ∨ r.joiner = some 0)
  val : ∀ blk, m.blocks[StructSite.b]? = some blk → blk.addr % 8 = 0 ∧
    ∃ v : μT, Enc.decode (blk.bytes.extract 0 (0 + Enc.size μT)) = pure v ∧ nOf v = 2

namespace End

variable {μT : Type} [Enc μT] {nOf : μT → BitVec 32} {m : Mem}

theorem races (h : End nOf m) (b : BlockId) (k : Nat) : m.freeRaces b k = false :=
  freeRaces_of_joined h.csize fun u hu => by
    obtain ⟨r, hr, h1, h2, h3⟩ := h.all u hu
    rw [h.cur]; exact h3.imp_right fun h3 => ⟨r, hr, h3, h1, h2⟩

theorem joined (h : End nOf m) : allConsumed m :=
  allConsumed_of_recs fun i hi => let ⟨r, hr, hj, hl, _⟩ := h.all i hi; ⟨r, hr, by simp [hj, hl]⟩

/-- **`main`'s load of the whole `Tally`** after its joins: no other thread runs, so no access races
with it (`Mem.solo`). -/
theorem wp_load (hT : Enc.size μT = 24) (h : End nOf m) {G : ThreadId → Gh} {d : Nat}
    {Q : μT → (ThreadId → Gh) → Mem → Nat → Prop}
    (hq : ∀ v m', nOf v = 2 → End nOf m' → Q v G m' d) :
    (proto Lo taskOf).WP 0 (ConcM.liftMem (load μT 8 sPtr) : ConcM Tgt μT) Q G m d := by
  obtain ⟨blk, hb, hl, hs, hk⟩ := id h.blk
  obtain ⟨ha, v, hdec, hv⟩ := h.val blk hb
  have hsolo : m.solo = true := by
    unfold Mem.solo
    rw [h.cur, Bool.and_eq_true]
    refine ⟨rfl, Array.all_eq_true.mpr fun i hi => ?_⟩
    obtain ⟨r, hr, h1, h2, -⟩ := h.all i hi
    rw [Option.some.inj ((Array.getElem?_eq_getElem hi).symm.trans hr), h1, h2]; rfl
  have hrun := load_run (α := μT) (m := m) (p := sPtr) (a := 8) (b := StructSite.b) (blk := blk) (o := 0)
    (v := v) (access_of (p := sPtr) rfl hb hl (Int.le_refl _)
      (by rw [hs, hT]; exact (by decide : (0 : Int) + (24 : Nat) ≤ (24 : Nat)))
      (by show (blk.addr + 0) % 8 = 0; exact ha)
      (by rw [hk]; exact Nat.zero_le _)) hdec (by rw [hk]; nofun)
    (by unfold NoRace raceCheck; rw [hsolo, Bool.true_or, ite_eq_left rfl])
  exact WP.liftMem_pure hrun rfl (hq v _ hv
    ⟨h.blk, h.cur, by show (m.clocks.set! _ _).size = _; rw [Array.size_set!]; exact h.csize, h.all, h.val⟩)

end End

/-- **`main`'s join of task 2** at `j1` (`End`). -/
theorem wp_join2 {μT : Type} [Enc μT] {nOf : μT → BitVec 32} (hT : Enc.size μT = 24)
    (dec : Threadsync.WG.Decodes μT nOf) {σ : Type} {s : σ} {G : ThreadId → Gh} {m : Mem} {n : Nat}
    {rM : Res} {w : Bool} (hi : (proto Lo taskOf).inv (upd G 0 (gO rM { ph := .j1, wk := w })) m)
    (hcur : m.current = 0) {Q : Unit × σ → (ThreadId → Gh) → Mem → Nat → Prop}
    (h : ∀ k G₁ m', n = k + 1 → End nOf m' → Q ((), s) G₁ m' k) :
    (proto Lo taskOf).WP 0 ((joinC 2 : CM Tgt σ Unit).run s) Q G m n := by
  have hr : m.threads[2]? = some { spawner := 0, joined := false } := by
    obtain ⟨_, -, hu⟩ := hi
    have := (hu.shape.size3 (by rw [upd_self]; rfl)).2.2.2.2
    rw [upd_self] at this; exact this
  refine WP.joinC hr (handleOpen_own hr hcur.symm rfl) (by rw [hcur]; decide) fun k hk =>
    ⟨_, inv_call hi hcur hr (.inr ⟨rfl, rfl, rfl⟩), fun G₁ m₁ hg hi₁ => ?_⟩
  obtain ⟨rX, hL, hu⟩ := hi₁
  have hX0 : (G₁ 0).2 = { ph := .jw2, wk := w } := by rw [hg]; rfl
  obtain ⟨hs3, -, -, hr1, hr2⟩ := hu.shape.size3 (by rw [hX0]; rfl)
  rw [hX0] at hr1 hr2
  have h1f : (G₁ 1).2.ph = .fin := by
    rcases hu.shape.2.2.2 with ⟨a, -⟩ | ⟨a, -⟩ | ⟨-, -, -, -, -, -, hj⟩
    · rw [hs3] at a; cases a
    · rw [hs3] at a; cases a
    · exact hj (by dsimp only; rw [hX0]; rfl)
  refine ⟨fun _ => ⟨by show (0 : Nat) < 2; decide, by rw [hs3]; decide, ⟨rfl, .inr rfl, rfl⟩,
    joinValid_main hu.shape.1 rfl hr2⟩, fun hfin m' hj => ?_⟩
  obtain ⟨rec, hrec, -, hm'⟩ := join_eq hj
  obtain rfl : rec = _ := Option.some.inj (hrec.symm.trans hr2)
  have hth : m'.threads = m₁.threads.set! 2 { spawner := 0, joined := true, joiner := some 0 } := by
    rw [hm']; rfl
  have hsz : m'.threads.size = 3 := by rw [hth, Array.size_set!, hs3]
  have h00 := hu.shape.1
  refine h k G₁ m' hk ⟨by rw [hm']; exact hu.blk, by rw [hm'], ?_, fun i hi => ?_, fun blk hb => ?_⟩
  · rw [hm']; show (m₁.clocks.set! 0 _).size = (m₁.threads.set! 2 _).size
    rw [Array.size_set!, Array.size_set!, hL.w.csize]
  · rw [hsz] at hi
    rw [hth, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
    rcases lt3 hi with rfl | rfl | rfl
    · rw [ite_eq_right (by decide)]; exact ⟨_, h00, rfl, rfl, .inl rfl⟩
    · rw [ite_eq_right (by decide)]; exact ⟨_, hr1, rfl, rfl, .inr rfl⟩
    · rw [ite_eq_left rfl, ite_eq_left (by rw [hs3]; decide)]; exact ⟨_, rfl, rfl, rfl, .inr rfl⟩
  · -- no thread holds the mutex, and both tasks stored the counter
    rw [show m'.blocks = m₁.blocks by rw [hm']] at hb
    refine ⟨by
      obtain ⟨blk', hb', -, -, ha, -⟩ := hu.wg.blk
      cases hb.symm.trans hb'
      exact ha, ?_⟩
    refine Threadsync.WG.tally_dec (Rc := R) hT dec hL (LockWord.Free.of_held fun u => ?_) (fun r hr => ?_)
      hu.wg.val hu.ev.val hb
    · show (G₁ u).1.ph.held = false
      by_cases e0 : u = 0
      · subst e0; rw [hg]; rfl
      · rw [hu.lg u ?_]; · rfl
        by_cases e : u = 1 ∨ u = 2
        · rcases e with rfl | rfl
          · rw [h1f]; rfl
          · rw [show (G₁ 2).2.ph = .fin from hfin.2.1]; rfl
        · rw [show (G₁ u).2 = {} from hu.shape.2.2.1 u
            (Nat.le_of_not_lt fun h => by rcases lt3 h with h | h | h
                                          · exact e0 h
                                          · exact e (.inl h)
                                          · exact e (.inr h))]
          rfl
    · unfold R X.cnt at hr
      dsimp only at hr
      rw [h1f, show (G₁ 2).2.ph = .fin from hfin.2.1] at hr
      exact hr

end Zig.GroupRounds
