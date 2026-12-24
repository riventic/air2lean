import Proofs.Threadsync.WaitGroup.Task
import Proofs.Threadsync.WaitGroup.Wait

/-!
# `waitGroup`'s protocol keeps the wait group

The protocol is a client of the wait-group contract (`WaitGroupImpl`): it keeps the group `Gp`
(`fitsG`, `FGroup.Fits`), and `startMany`, `finish` and `wait` are the contract's rules at it. The
premises on the state's RMWs are the protocol's steps `inv_sm`, `inv_fin` and `inv_wa`; the
setter's end is `inv_end`, the waiter's `inv_rd`. No file of this client uses the event's contract
or walks the group's code.
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn

namespace Threadsync.WG

variable {Lo : Layout} {Tgt : Type} {taskOf : Tgt → Option Ptr} [StructSite]

omit [StructSite] in
theorem fdn_le (x : X) : x.fdn ≤ 1 := by unfold X.fdn; split <;> omega

omit [StructSite] in
theorem fdn_one {x : X} (h : x.fdn = 1) : x.ph.fd = true := by
  unfold X.fdn at h; split at h
  · assumption
  · cases h

omit [StructSite] in
/-- With both tasks finished there are three threads, and `main` is past `pre`. -/
theorem size_fd {G : ThreadId → Gh} {m : Mem} (h : Shape (fun u => (G u).2) m)
    (h2 : (G 2).2.ph.fd = true) : m.threads.size = 3 := by
  obtain ⟨-, -, -, ⟨-, -, -, h'⟩ | ⟨-, -, -, -, h'⟩ | ⟨h', -⟩⟩ := h
  · change (G 2).2 = {} at h'; rw [h'] at h2; cases h2
  · change (G 2).2 = {} at h'; rw [h'] at h2; cases h2
  · exact h'

/-- **The rest keeps the group's invariant.** -/
theorem ginv (G : ThreadId → Gh) (rX : Res) (m : Mem) (hu : U Lo G rX m) :
    Gp.Inv (L Lo) G m := by
  have h1 := fdn_le (G 1).2
  have h2 := fdn_le (G 2).2
  have hpn : Gp.pn G = if (G 0).2.ph = .pre then 0 else 2 - ((G 1).2.fdn + (G 2).2.fdn) := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun i hi j hj _ _ => hu.one i hi j hj, ?_⟩
  · have hv : wgv (G 0).2 (G 1).2 (G 2).2 = 2 * Gp.pn G + (Gp.wa G).toNat := by
      show _ = 2 * _ + ((G 0).2.ph.wa).toNat
      rw [hpn]; unfold wgv
      by_cases h : (G 0).2.ph = .pre
      · simp only [h, ↓reduceIte]; rfl
      · simp only [h, ↓reduceIte]; cases (G 0).2.ph.wa <;> simp <;> omega
    rw [← hv]; exact hu.gv
  · rw [hpn]; split <;> omega
  · rintro u c ⟨hf, rfl⟩; exact .inl (hu.gw u hf)
  · intro u h
    obtain ⟨rfl, h'⟩ := hu.wk0 u h
    exact .inl h'
  · intro u v h h'; rw [(hu.wk0 u h).1, (hu.wk0 v h').1]
  · intro j hj _ hs
    obtain ⟨⟨u, hx, -⟩, hc1, hc2⟩ := hu.isw j hj hs
    obtain ⟨-, hwa, hf1, hf2, -⟩ := hu.sto u hx
    refine ⟨?_, .inl hwa, ?_⟩
    · rw [hpn]; unfold X.fdn; rw [hf1, hf2]; split <;> rfl
    · rintro v c ⟨hf, rfl⟩
      rcases Nat.lt_or_ge v 3 with h3 | h3
      · rcases lt3 h3 with rfl | rfl | rfl
        · rw [fd0 hu] at hf; cases hf
        · exact hc1
        · exact hc2
      · have : (G v).2 = {} := hu.shape.2.2.1 v h3
        rw [this] at hf; cases hf
  · intro u h _ h0
    obtain ⟨rfl, hwa⟩ := hu.wk0 u h
    have hnp : (G 0).2.ph ≠ .pre := fun e => by rw [e] at hwa; cases hwa
    rw [hpn, ite_eq_right hnp] at h0
    have hf1 := fdn_one (x := (G 1).2) (by omega)
    have hf2 := fdn_one (x := (G 2).2) (by omega)
    obtain ⟨v, hx⟩ := hu.last3 h hf1 hf2
    have hv12 := (hu.sto v hx).1
    have hfv : (G v).2.ph.fd = true := by rcases hv12 with rfl | rfl <;> assumption
    by_cases hst : (G v).2.ph = .st
    · refine .inr ⟨v, ?_, ⟨hx, hst⟩, .inr (hu.lg v hfv)⟩
      rw [size_fd hu.shape hf2]; rcases hv12 with rfl | rfl <;> decide
    · refine .inl (hu.sfin v hx ?_)
      revert hfv hst; generalize (G v).2.ph = p; cases p <;> decide

/-- **The protocol keeps the group.** -/
theorem fitsG : Gp.Fits (L Lo) (proto Lo taskOf) (U Lo) ok := { fitsE with
  rest := wg_inRest
  apL := apG
  ginv := ginv
  fin_sx _ h hx := by have := h.2.1.symm.trans hx.2; cases this
  joins_sx _ h hx := by rcases h.2.1 with h | h <;> cases h.symm.trans hx.2 }

section Group

variable (wi : WaitGroupImpl Tgt) (hgv : (proto Lo taskOf).Gives wi.env)

include hgv

/-- **`main`'s `startMany(2)`** at `pre`: to `sm`. -/
theorem wp_startMany {G : ThreadId → Gh} {m : Mem} {d : Nat} {rM : Res}
    (hi : (proto Lo taskOf).inv (upd G 0 (gO rM { ph := .pre })) m) :
    (proto Lo taskOf).WP 0 (wi.startMany sPtr 2) (fun _ G' m' d' => d' < d ∧ m'.current = 0 ∧
      (proto Lo taskOf).inv (upd G' 0 (gO rM { ph := .sm })) m') G m d :=
  wi.startMany_wp fitsG rfl rfl 0 (gO rM { ph := .pre }) (gO rM { ph := .sm }) 2 rfl
    (fun _ _ _ => by simp only [Gp, upd_self, gO, ↓reduceIte]; decide)
    (fun _ _ _ _ _ hg hU hr => inv_sm hg hU hr)
    hgv G m d hi

/-- **A task's `finish`** at `un`: to `fin`, the setter after its `set`. -/
theorem wp_finish {t : ThreadId} {G : ThreadId → Gh} {m : Mem} {d : Nat} {rp : Res}
    (hpP : rp.Plain) (hi : (proto Lo taskOf).inv (upd G t (gO rp { ph := .un })) m) :
    (proto Lo taskOf).WP t (wi.finish sPtr) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
      ∃ c b, (proto Lo taskOf).inv (upd G' t (⟨.gone, rp, rnil⟩, { ph := .fin, fc := c, sx := b })) m')
      G m d := by
  refine WP.mono ?_ (wi.finish_wp fitsG rfl rfl t (gO rp { ph := .un }) (gF rp) rfl
    (fun _ _ => rfl) (fun _ => rfl) (fun _ => .inr rfl)
    (fun _ => ⟨rfl, rfl⟩)
    (fun _ _ _ _ _ hG ⟨_, _, hu₁⟩ => unjoined hu₁ (by rw [hG]; rfl)
      fun h => by rw [hG] at h; cases h)
    (fun G m ⟨_, _, hu⟩ => ?_)
    (fun G rY m m' old b hg hU ⟨hc, hY, hv, _, hh, hacq, hw', hA, _, hL⟩ hb => ?_)
    hgv G m d hpP.unmetered hi)
  · rintro _ G' m' d' ⟨hd, hc, c, h | ⟨hs, h⟩⟩
    · exact ⟨hd, hc, c, false, h⟩
    · exact ⟨hd, hc, c, true, inv_end h (hs fun _ h => h)⟩
  · -- `t` is a task that did not finish, so `main` is past `pre` and a finish is pending
    have hgt : (upd G t (gO rp { ph := .un }) t).2.ph = .un := by rw [upd_self]; rfl
    revert hu; generalize upd G t (gO rp { ph := .un }) = G at hgt ⊢; intro hu
    have h1 := fdn_le (G 1).2
    have h2 := fdn_le (G 2).2
    have ht0 : t ≠ 0 := fun e => by
      subst e; have := hu.shape.2.1; change (G 0).2.ph.isMain = true at this
      rw [hgt] at this; cases this
    have h0 : (G t).2.fdn = 0 := by unfold X.fdn; rw [hgt]; rfl
    obtain ⟨-, -, h3, hc⟩ := hu.shape
    have ht3 : t < 3 := Nat.lt_of_not_le fun h => by
      have : (G t).2 = {} := h3 t h
      rw [this] at hgt; cases hgt
    have hnp : (G 0).2.ph ≠ .pre := fun e => by
      rcases hc with ⟨-, -, c1, c2⟩ | ⟨-, c, -⟩ | ⟨-, c, -⟩
      · change (G 1).2 = {} at c1; change (G 2).2 = {} at c2
        rcases lt3 ht3 with rfl | rfl | rfl
        · exact ht0 rfl
        · rw [c1] at hgt; cases hgt
        · rw [c2] at hgt; cases hgt
      · have := e.symm.trans c; cases this
      · change 3 ≤ (G 0).2.ph.rank at c; rw [e] at c; exact absurd c (by decide)
    show 0 < if (G 0).2.ph = .pre then 0 else 2 - ((G 1).2.fdn + (G 2).2.fdn)
    rw [ite_eq_right hnp]
    rcases lt3 ht3 with rfl | rfl | rfl
    · exact absurd rfl ht0
    · omega
    · omega
  · rcases inv_fin hg hc hU hY hv hh (hacq rfl) hw' hA hL with ⟨e, h⟩ | ⟨e, h⟩
    · obtain rfl := hb.mpr e; exact h
    · obtain rfl : b = false := by
        rw [← Bool.not_eq_true, hb]; rcases e with rfl | rfl | rfl <;> decide
      exact h

/-- **`main`'s wait** at `run`: to `rd`, after both finishes and the set. -/
theorem wp_wait {G : ThreadId → Gh} {m : Mem} {d : Nat} {rM : Res} (hpl : rM.Plain)
    (hi : (proto Lo taskOf).inv (upd G 0 (gO rM { ph := .run })) m) :
    (proto Lo taskOf).WP 0 (wi.wait sPtr) (fun _ G' m' d' => d' < d ∧ m'.current = 0 ∧
      ∃ w, (proto Lo taskOf).inv (upd G' 0 (gO rM { ph := .rd, wk := w })) m') G m d := by
  refine WP.mono ?_ (wi.wait_wp fitsG rfl rfl 0 (gO rM { ph := .run }) (gW rM) rfl
    (by rintro (_ | _) <;> rfl) rfl rfl rfl
    (fun h => by cases h) (fun _ h => by cases h.1) (fun _ _ _ => by simp only [Gp, upd_self]; rfl)
    (fun _ _ _ _ _ _ hg hU hr hb => inv_wa hg hU hr hb)
    (fun G₁ m₁ _ h1 h2 h3 h4 _ => ewait_live G₁ m₁ h1 h2 h3 h4)
    hgv G m d hpl hi)
  rintro _ G' m' d' ⟨hd, hc, b, hdn, h⟩
  cases b
  · exact ⟨hd, hc, false, h⟩
  · have hcur := let ⟨_, _, hu⟩ := h; hu.einv.round fun _ h => h
    exact ⟨hd, hc, true, inv_rd h (hdn.2.2.2 (by rw [upd_self]; rfl)) fun j hj =>
      hdn.2.2.1 j hj (hcur.mono (Nat.zero_le _))⟩

end Group

end Threadsync.WG
