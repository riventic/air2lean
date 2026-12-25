import Proofs.Shared.GroupRounds.Steps

/-!
# The operations of a wait group that is used twice, from the contracts

Each lemma is one call of the program as the contract's rule at the protocol's places: the mutex
(`MutexImpl.lock_wp`, `unlock_wp`), the holder's steps on the counter (`U_hold`), the group
(`WaitGroupImpl`) and its event (`EventImpl.isSet_wp`). No file of this client unfolds an
implementation.

- **A round** starts with `startMany(1)` (`wp_startMany`), ends with the task's `finish` (`wp_finish`)
  and `main`'s `wait` (`wp_wait1`, `wp_wait2`), whose sleep is no deadlock because the round's task is
  there and finishes (`ewait_live`).
- **The reset** (`wp_reset`, `WaitGroupImpl.reset_wp`): the first task finished before `main`, so no
  other thread may access the state (`mayClear`), and it has written the event, so no other thread may
  access that either (`mayReset`). `main` clears the state, resets the event, and comes back to the lock
  (`inv_back`).
- **After the reset** the group is done (`wp_isDone`, `WaitGroupImpl.isDone_wp`): the only write of the
  state that `main` can read is the reset's 0 (`zr_newest`), so no waiting bit is seen and the result is
  `true`; and the event is unset (`wp_isSet`).
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn
open Threadsync.WG (Layout WG EV st)

namespace Zig.GroupRounds

variable [StructSite] {Lo : Layout} {Tgt : Type} {taskOf : Tgt → Option Ptr}

/-! ## The counter -/

section Counts

omit [StructSite]

theorem cnt_le1 (x : X) : x.cnt ≤ 1 := by unfold X.cnt; split <;> omega
theorem cnt1_le {Y : ThreadId → X} {m : Mem} (_ : Shape Y m) : (Y 1).cnt ≤ 1 := cnt_le1 _
theorem cnt2_le {Y : ThreadId → X} {m : Mem} (_ : Shape Y m) : (Y 2).cnt ≤ 1 := cnt_le1 _
theorem cnt_hl : ({ ph := .hl } : X).cnt = 0 := rfl

/-- A task's store (`hl` to `un`), on either side of the sum in `R`. -/
theorem cnt_un_l (n : Nat) : ({ ph := .un } : X).cnt + n = ({ ph := .hl } : X).cnt + n + 1 := by
  show 1 + n = 0 + n + 1; omega
theorem cnt_un_r (n : Nat) : n + ({ ph := .un } : X).cnt = n + ({ ph := .hl } : X).cnt + 1 := rfl

end Counts

/-- **The holder's step on the counter** keeps `U` at the same places. -/
theorem U_own {G G'' : ThreadId → Gh} {rX : Res} {m m' : Mem} {t : ThreadId} {g : Gh}
    (hu : U Lo G rX m) (hng : (G t).1.ph ≠ .gone)
    (hs : FStepIn (rsum ((L Lo).wordR m) rX).heap.erase m m') (hL : (L Lo).Inv G'' rX m')
    (hX : g.2 = (G t).2) (hph : g.1.ph = (G t).1.ph) : U Lo (upd G t g) rX m' := by
  have hX' : ∀ u, (upd G t g u).2 = (G u).2 := fun u => by
    by_cases e : u = t
    · subst e; rw [upd_self, hX]
    · rw [upd_ne _ _ e]
  have hcs : ∀ l, Threadsync.WG.BoxW l → m'.heap l = m.heap l :=
    StructLo.cells_same hu.blk hL hu.rest
  have hcov : ∀ l, Threadsync.WG.BoxW l → (rsum ((L Lo).wordR m) rX).heap.erase l ≠ none :=
    fun l hl => frame_box hu hl
  have hnG : ∀ l, WG.In l → (m'.heap l).map Cell.norm = (m.heap l).map Cell.norm :=
    fun l hl => by rw [hcs l (Threadsync.WG.wg_box hl)]
  have hnE : ∀ l, EV.In l → (m'.heap l).map Cell.norm = (m.heap l).map Cell.norm :=
    fun l hl => by rw [hcs l (Threadsync.WG.ev_box hl)]
  have hhE := Word.hist_fstep hu.ev hs (fun l hl => hcov l (Threadsync.WG.ev_box hl)) hnE
  have hkE : EV.key m' = EV.key m := hu.ev.key_of_addrs hs.addrs
  obtain ⟨blk₀, hb₀, -⟩ := hu.blk
  have hkL : (L Lo).key m' = (L Lo).key m := (L Lo).key_of_addrs hs.addrs hb₀
  exact hu.congrX hX' (Word.hist_fstep hu.wg hs (fun l hl => hcov l (Threadsync.WG.wg_box hl)) hnG) hhE
    hs.clock hs.threads (hu.rest.congr hcs) (StructLo.blk_of hL hu.rest)
    (hu.wg.fstep hs (fun l hl => hcov l (Threadsync.WG.wg_box hl)) hnG)
    (hu.ev.fstep hs (fun l hl => hcov l (Threadsync.WG.ev_box hl)) hnE)
    (hu.einv.frame (fun u hu => upd_ne _ _ hu) (by rw [upd_self]; exact congrArg (·.e) hX)
      (by rw [upd_self]; exact hph) hhE hs.waiters hs.clock (Nat.le_of_eq (by rw [hs.threads]))
      (fun h => by rw [upd_self]; show g.2.wk = true; rw [hX]; exact h)
      (fun h => by rw [upd_self]; show g.2.ph = .st; rw [hX]; exact h)
      (hu.einv.fresh.fstep hs (fun x h1 h2 => hcov _ (Threadsync.WG.ev_box ⟨rfl, h1, h2⟩))
        (fun i l hl => (hu.ev.loc i l hl).1)) hkE hkL
      (.inr fun h => .inl ((Live_snd hX).mp (by rwa [upd_self] at h))))
    (fun u h => by
      by_cases e : u = t
      · subst e; exact absurd (hu.lg u h) hng
      · rw [upd_ne _ _ e]; exact hu.lg u h)
    (fun h => absurd (hu.gone_rs h t) hng)
    (fun w hw => by rw [hs.waiters] at hw; rw [hkL, hkE]; exact hu.q w hw)

/-- **The holder's load and store of the counter** keep `U` (the obligation of
`FLock.Fits.wp_hold`): its step (`U_own`), then its next place: `hl` (a load) or `un` (its store). -/
theorem U_hold {G G' : ThreadId → Gh} {rX : Res} {hO : Heap} {m m' : Mem} {t : ThreadId}
    {rp rL r : Res} {x₀ x₁ : X} (hx : x₀ = { ph := .hl } ∧ (x₁ = { ph := .hl } ∨ x₁ = { ph := .un }))
    (hu : U Lo (upd G t (gH rp rL x₀)) rX m)
    (hs : FStepIn (rsum ((L Lo).wordR m) rX).owned m m' ((rsum ((L Lo).wordR m) rX).shared.inter hO))
    (hL : (L Lo).Inv G' rX m') : U Lo (upd G t (gH rp r x₁)) rX m' := by
  obtain ⟨rfl, hx₁⟩ := hx
  have h1 := U_own (g := gH rp r { ph := .hl }) hu (by rw [upd_self]; nofun) hs.cells hL
    (by rw [upd_self]; rfl) (by rw [upd_self]; rfl)
  rw [upd_upd] at h1
  rcases hx₁ with rfl | rfl
  · exact h1
  · exact U.task h1 rfl rfl

/-! ## The mutex -/

section Lock

variable {ι : Type} (mi : MutexImpl Tgt ι) (hLc : (L Lo).c = mi.c) {p : Ptr} (hp : p = (L Lo).ptr)
  (io : ι) (hgv : (proto Lo taskOf).Gives (mi.env io))

include hLc hp hgv

/-- **A task's `lock`**: it holds the mutex at `hl`. -/
theorem wp_lockT {t : ThreadId} {G : ThreadId → Gh} {m : Mem} {d : Nat} {rp : Res} (hpP : rp.Plain)
    (hi : (proto Lo taskOf).inv (upd G t (gO rp { ph := .lk })) m) :
    (proto Lo taskOf).WP t (mi.lock p io) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
      ∃ rL, (proto Lo taskOf).inv (upd G' t (gH rp rL { ph := .hl })) m') G m d :=
  WP.mono (fun _ _ _ _ ⟨hd, hc, rL, hi'⟩ => ⟨hd, hc, rL, inv_task hi' rfl rfl rfl⟩)
    (mi.lock_wp fitsL rfl hp hLc t (gO rp { ph := .lk }) rfl ⟨rfl, nofun⟩ trivial hpP io
      hgv G m d hi)

/-- **A task's `unlock`** after its store. -/
theorem wp_unlockT {t : ThreadId} {G : ThreadId → Gh} {m : Mem} {d : Nat} {rp rL : Res}
    (hpP : rp.Plain) (hi : (proto Lo taskOf).inv (upd G t (gH rp rL { ph := .un })) m)
    (hc : m.current = t) :
    (proto Lo taskOf).WP t (mi.unlock p io) (fun _ G' m' d' => d' ≤ d ∧ m'.current = t ∧
      (proto Lo taskOf).inv (upd G' t (gO rp { ph := .un })) m') G m d :=
  mi.unlock_wp fitsL rfl hp hLc t (gH rp rL { ph := .un }) rfl ⟨rfl, nofun⟩
    (mi.unlock_unmetered_pre _ _ hpP.unmetered) io hgv G m d hi hc

end Lock

/-! ## What `main` knows after its first wait -/

/-- No other thread is in the event's live set while `main` is in the reset, or after it. -/
theorem live_main {G : ThreadId → Gh} {rX : Res} {m : Mem} (hu : U Lo G rX m)
    (h : (G 0).2.ph = .rs ∨ (G 0).2.ph = .zr) {u : ThreadId} (hl : E.Live (G u)) : u = 0 := by
  obtain ⟨hr, hS⟩ := hl
  rcases hr with h' | h' | h'
  · exact (hu.facts.wk u h').1
  · exfalso
    have hst : (G u).2.ph = .st := h'
    have he : (G u).2.e = .out := Classical.byContradiction fun he => by
      rcases hu.einv.lp u he with h1 | ⟨h1, -⟩ | ⟨-, h1⟩
      · exact absurd (h1.symm.trans (hu.lg u (by rw [hst]; rfl))) (by decide)
      · exact hS h1
      · exact absurd (h1.symm.trans (hu.lg u (by rw [hst]; rfl))) (by decide)
    have := (hu.facts.sto u hst he).1
    rcases h with h | h <;> rw [h] at this <;> cases this
  · exact main0 hu (by
      have h'' : (G u).2.ph = .rs ∨ (G u).2.ph = .zr := h'
      rcases h'' with h | h <;> rw [h] <;> rfl)

/-- **`main` may clear the group's state** after its first wait: the first task finished before it. -/
theorem mayClear {rM : Res} {w : Bool} :
    Gp.MayClear (proto Lo taskOf) 0 (gO rM { ph := .s1, wk := w }) := by
  rintro G m hg ⟨rX, -, hu⟩
  have h0 : (G 0).2.ph = .s1 := by rw [hg]; rfl
  exact ⟨fun u hl => hu.facts.sole hu.shape (.inl h0) u hl, hu.facts.nW0 hu.shape (.inl h0)⟩

/-- **`main` may reset the event** once it cleared the state: the first task has set it, if it had to. -/
theorem mayReset {rM : Res} {w : Bool} :
    E.MayReset (proto Lo taskOf) 0 (gX rM { ph := .rs, wk := w }) := by
  rintro G m hg ⟨rX, -, hu⟩
  have h0 : (G 0).2.ph = .rs := by rw [hg]; rfl
  exact ⟨⟨.inl h0, fun u hl => live_main hu (.inl h0) hl⟩,
    hu.facts.nE (by rw [h0]; rfl)⟩

/-- **After the reset `main` can read only the reset's 0** from the group's state. -/
theorem zr_newest {G : ThreadId → Gh} {rX : Res} {m : Mem} (hu : U Lo G rX m)
    (h0 : (G 0).2.ph = .zr) {j : Nat} (hj : j < (WG.hist m).size)
    (hf : Word.Floor (WG.hist m) (m.clocks[0]!) j) {b : BitVec 64} (hb : (WG.hist m)[j]!.Val b) :
    b = 0 := by
  have h1 := hf _ (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hj) Nat.one_pos)
    (hu.facts.nW0 hu.shape (.inr (.inr h0)))
  obtain rfl : j = (WG.hist m).size - 1 := by omega
  refine Word.Entry.val_inj hb ?_
  have := hu.facts.gv
  rw [pn_idle (by rw [h0]; rfl)] at this
  rw [h0] at this
  exact this

/-! ## The group -/

/-- A thread inside an operation keeps its place in the program. -/
theorem moved_ph {g x : Gh} (h : E.Moved (L Lo) g x) : x.2.ph = g.2.ph := by
  induction h with
  | refl => rfl
  | place _ _ ih => exact ih
  | lock _ _ _ ih => exact ih
  | part _ _ ih => exact ih

/-- **`main`'s sleep at the event is no deadlock** while the round's finish is pending: a task that
ended has finished, a task asleep at a futex waits at none (the mutex: `Fits.noWaits`; the event: only
`main` waits there), and a task joins no thread. -/
theorem ewait_live {g : Gh} (hg : g.2.ph.wa = true) : Gp.SleepLive (L Lo) (proto Lo taskOf) 0 g := by
  intro G₁ m₁ hmv _ _ hi _ hpn _ hall
  obtain ⟨rX, hL, hu⟩ := hi
  have hwa : (G₁ 0).2.ph.wa = true := by rw [moved_ph hmv]; exact hg
  obtain ⟨hsz, htk⟩ := hu.shape.cur_lt hwa
  have hnf : (G₁ (G₁ 0).2.ph.cur).2.ph.fd = false := Bool.eq_false_iff.mpr fun hf => by
    have hpn' : 0 < pn (fun u => (G₁ u).2) := hpn
    rw [pn_run (Ph.wa_run hwa), X.fdn_fd hf] at hpn'
    exact absurd hpn' (by decide)
  generalize (G₁ 0).2.ph.cur = c at hsz htk hnf
  rcases hall c hsz with h | h | h
  · rw [h.2.1] at hnf; cases hnf
  · obtain ⟨w, hw, he⟩ := Array.any_eq_true'.mp h
    have e : w.1 = c := by simpa using he
    rcases hu.q w hw with hk | hk
    · exact (fitsL (taskOf := taskOf)).noWaits hL hu hall
        (Array.any_eq_true'.mpr ⟨w, hw, by simp [hk]⟩)
    · have hm := (hu.facts.wk w.1 (hu.einv.wx w.1 (.inr (hu.einv.q w hw hk).1))).1
      rw [e] at hm; exact hu.shape.ne0 htk hm
  · rcases h.2.1 with h | h <;> rw [h] at htk <;> cases htk

section Group

variable (wi : WaitGroupImpl Tgt)

/-- **`main`'s `reset`** after its first wait: the group and its event are as at the start. -/
theorem wp_reset {G : ThreadId → Gh} {m : Mem} {d : Nat} {rM : Res} {w : Bool}
    (hi : (proto Lo taskOf).inv (upd G 0 (gO rM { ph := .s1, wk := w })) m) :
    (proto Lo taskOf).WP 0 (wi.reset sPtr) (fun _ G' m' d' => d' < d ∧ m'.current = 0 ∧
      (proto Lo taskOf).inv (upd G' 0 (gO rM { ph := .zr })) m') G m d :=
  WP.mono (fun _ _ _ _ ⟨hd, hc, hz, hi'⟩ => ⟨hd, hc, inv_back hz hi'⟩)
    (wi.reset_wp fitsG rfl rfl 0 (gO rM { ph := .s1, wk := w }) (gX rM { ph := .rs, wk := w }) rfl
      mayClear (fun _ _ _ _ hg hu hr => inv_clear hg hu hr) rfl (.inr rfl) mayReset G m d hi)

/-- **`isDone` after the reset** is `true`. -/
theorem wp_isDone {G : ThreadId → Gh} {m : Mem} {d : Nat} {rM : Res}
    (hi : (proto Lo taskOf).inv (upd G 0 (gO rM { ph := .zr })) m) :
    (proto Lo taskOf).WP 0 (wi.isDone sPtr) (fun b G' m' d' => d' < d ∧ m'.current = 0 ∧ b = true ∧
      (proto Lo taskOf).inv (upd G' 0 (gO rM { ph := .zr })) m') G m d := by
  -- `main` has no place for the result `false`
  refine WP.mono ?_ (wi.isDone_wp fitsG rfl rfl 0 (gO rM { ph := .zr })
    (fun b => gO rM { ph := if b then .zr else .none }) rfl (fun G₁ m₁ hg hi₁ j hj hf b hb => ?_)
    (fun G₁ rY m₁ m' v b hg hu hr hb => ?_) G m d hi)
  · rintro b G' m' d' ⟨hd, hc, hi'⟩
    cases b with
    | true => exact ⟨hd, hc, rfl, hi'⟩
    | false =>
      obtain ⟨_, -, hu⟩ := hi'
      have := hu.shape.2.1
      dsimp only at this
      rw [upd_self] at this; cases this
  · obtain ⟨_, -, hu⟩ := hi₁
    rw [zr_newest hu (by rw [hg]; rfl) hj hf hb]; rfl
  · obtain ⟨-, -, ⟨j, hj, hv, hf, -⟩, -⟩ := id hr
    obtain rfl := hb.mpr (zr_newest hu (by rw [hg]; rfl) hj hf hv)
    exact inv_poll hg hu hr

variable (hgv : (proto Lo taskOf).Gives wi.env)

include hgv

/-- **`main`'s `startMany(1)`** in a round. -/
theorem wp_startMany {p₀ p₁ : Ph} (hp : p₀ = .pre ∧ p₁ = .sm1 ∨ p₀ = .zr ∧ p₁ = .sm2)
    {G : ThreadId → Gh} {m : Mem} {d : Nat} {rM : Res}
    (hi : (proto Lo taskOf).inv (upd G 0 (gO rM { ph := p₀ })) m) :
    (proto Lo taskOf).WP 0 (wi.startMany sPtr 1) (fun _ G' m' d' => d' < d ∧ m'.current = 0 ∧
      (proto Lo taskOf).inv (upd G' 0 (gO rM { ph := p₁ })) m') G m d :=
  wi.startMany_wp fitsG rfl rfl 0 (gO rM { ph := p₀ }) (gO rM { ph := p₁ }) 1
    (by rcases hp with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl)
    (fun G m _ => Nat.lt_of_le_of_lt (m := 1 + 1)
      (Nat.add_le_add_right (pn_le fun u => (upd G 0 (gO rM { ph := p₀ }) u).2) 1) (by decide))
    (fun _ _ _ _ _ hg hu hr => inv_start hp hg hu hr) hgv G m d hi

/-- **A task's `finish`** at `un`: to `fin`, after its `set` if it had to set the event. -/
theorem wp_finish {t : ThreadId} {G : ThreadId → Gh} {m : Mem} {d : Nat} {rp : Res}
    (hpP : rp.Plain) (hi : (proto Lo taskOf).inv (upd G t (gO rp { ph := .un })) m) :
    (proto Lo taskOf).WP t (wi.finish sPtr) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
      ∃ c, (proto Lo taskOf).inv (upd G' t (gX rp { ph := .fin, fc := c })) m') G m d := by
  refine WP.mono ?_ (wi.finish_wp fitsG rfl rfl t (gO rp { ph := .un })
    (fun c b => gX rp { ph := if b then .st else .fin, fc := c }) rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ => .inr rfl) (fun _ => rfl) (fun c _ G₁ m₁ q hG ⟨_, _, hu⟩ => ?_)
    (fun G₁ m₁ ⟨_, _, hu⟩ => ?_) (fun _ _ _ _ _ _ hg hu hr hb => inv_finish hg hu hr hb)
    hgv G m d hpP.unmetered hi)
  · rintro _ G' m' d' ⟨hd, hc, c, h | ⟨-, h⟩⟩
    · exact ⟨hd, hc, c, h⟩
    · exact ⟨hd, hc, c, inv_end h⟩
  · have hst : (G₁ t).2.ph = .st := by rw [hG]; rfl
    exact (unjoined hu.shape (by rw [hst]; nofun) (by rw [hst]; nofun)).2
  · have := (pn_task hu (t := t) (by rw [upd_self]; rfl)).1
    show 0 < pn fun u => (upd G₁ t (gO rp { ph := .un }) u).2
    rw [this]; decide

/-- **`main`'s first wait**: the first task finished before `main`'s next step. -/
theorem wp_wait1 {G : ThreadId → Gh} {m : Mem} {d : Nat} {rM : Res} (hpl : rM.Plain)
    (hi : (proto Lo taskOf).inv (upd G 0 (gO rM { ph := .w1 })) m) :
    (proto Lo taskOf).WP 0 (wi.wait sPtr) (fun _ G' m' d' => d' < d ∧ m'.current = 0 ∧
      ∃ w, (proto Lo taskOf).inv (upd G' 0 (gO rM { ph := .s1, wk := w })) m') G m d :=
  WP.mono (fun _ _ _ _ ⟨hd, hc, b, hdn, h⟩ => ⟨hd, hc, b, inv_waited h hdn⟩)
    (wi.wait_wp fitsG rfl rfl 0 (gO rM { ph := .w1 })
      (fun b => gO rM { ph := if b then .e1 else .s1, wk := b }) rfl (fun _ => rfl) rfl rfl rfl nofun
      (fun _ h => by cases h.1) (fun G₁ _ _ => by
        show (upd G₁ 0 (gO rM { ph := .w1 }) 0).2.ph.wa = false; rw [upd_self]; rfl)
      (fun _ _ _ _ _ _ hg hu hr hb => inv_add (.inl ⟨rfl, rfl⟩) hg hu hr hb) (ewait_live rfl)
      hgv G m d hpl hi nofun)

/-- **`main`'s second wait**, on the group it has reset. -/
theorem wp_wait2 {G : ThreadId → Gh} {m : Mem} {d : Nat} {rM : Res} (hpl : rM.Plain)
    (hi : (proto Lo taskOf).inv (upd G 0 (gO rM { ph := .w2 })) m) :
    (proto Lo taskOf).WP 0 (wi.wait sPtr) (fun _ G' m' d' => d' < d ∧ m'.current = 0 ∧
      ∃ w, (proto Lo taskOf).inv (upd G' 0 (gO rM { ph := .e2, wk := w })) m') G m d :=
  WP.mono (fun _ _ _ _ ⟨hd, hc, b, _, h⟩ => ⟨hd, hc, b, h⟩)
    (wi.wait_wp fitsG rfl rfl 0 (gO rM { ph := .w2 }) (fun b => gO rM { ph := .e2, wk := b }) rfl
      (fun _ => rfl) rfl rfl rfl nofun
      (fun _ h => by cases h.1) (fun G₁ _ _ => by
        show (upd G₁ 0 (gO rM { ph := .w2 }) 0).2.ph.wa = false; rw [upd_self]; rfl)
      (fun _ _ _ _ _ _ hg hu hr hb => inv_add (.inr ⟨rfl, rfl⟩) hg hu hr hb) (ewait_live rfl)
      hgv G m d hpl hi nofun)

end Group

/-- **`isSet` of the group's event after the reset** is `false`. -/
theorem wp_isSet {ι : Type} (ei : EventImpl Tgt ι) {p : Ptr} (hp : p = EV.ptr) {G : ThreadId → Gh}
    {m : Mem} {d : Nat} {rM : Res} (hi : (proto Lo taskOf).inv (upd G 0 (gO rM { ph := .zr })) m) :
    (proto Lo taskOf).WP 0 (ei.isSet p) (fun b G' m' d' => d' < d ∧ m'.current = 0 ∧ b = false ∧
      (proto Lo taskOf).inv (upd G' 0 (gO rM { ph := .zr })) m') G m d := by
  refine WP.mono ?_ (ei.isSet_wp fitsE rfl hp 0 (gO rM { ph := .zr }) rfl (.inl rfl)
    (.inr (.inr (.inr rfl))) G m d hi)
  rintro b G' m' d' ⟨hd, hc, ht, -, hi'⟩
  refine ⟨hd, hc, ?_, hi'⟩
  cases b with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨rX, -, hu⟩ := hi'
    exact absurd (FEvent.val_eq (ht rfl).1 (hu.facts.zu (by rw [upd_self]; rfl))) (by decide)

end Zig.GroupRounds
