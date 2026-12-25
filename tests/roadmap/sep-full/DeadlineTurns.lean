import ZigLean.Sep.Core.Deadline
import ZigLean.Sep.Thread.ThreadCall

/-!
# A call with a deadline in a protocol that counts turns (engine-ledger row `conc-call-total`, C13)

`WP.call_steps` (`Thread/ThreadCall.lean`) runs a `CTriple` in a thread of a protocol, and needs
`P.cost = none`: a partial triple does not bound the turns, so the caller cannot pay for them.
A triple of `x.deadline d` does. `WP.call_deadline`: a thread that holds the turns for `d` stops
makes the call in a protocol with a turn cost (`Proto.cost`, `Proto.returnsWithin`), one turn per
stop. Nothing about the call is proved again.

The protocol owes, as in `WP.call_steps`, what a segment does to its invariant; `S d g r` says that
the ghost value `g` has the part `r` and pays for `d` more stops.
-/

namespace Zig.Conc.Proto

open Zig Sched

variable {Tgt γ α : Type} {P : Proto Tgt γ} {t : ThreadId} {Qa : α → FAssn}
  {Q : α → (ThreadId → γ) → Mem → Nat → Prop} {S : Nat → γ → Res → Prop}

open Classical in
/-- One outcome in one memory, as a step (`ThreadCall.lean`, `segment`). -/
noncomputable def seg {β : Type} (m : Mem) (o : β × Mem) : MemM β :=
  fun m' => if m' = m then pure o else ExceptT.mk none

theorem seg_run {β : Type} (m : Mem) (o : β × Mem) : ((seg m o).run m).run = some (.ok o) := by
  simp only [seg, StateT.run, if_pos rfl]; rfl

theorem seg_triple {β : Type} {m m' : Mem} {v : β} {Pa : FAssn} {Qa : β → FAssn}
    (h : ∀ r rF, Holds m r rF → Pa r → m.FConc → m.OwnsRes m.current r →
      ∃ r', Holds m' r' rF ∧ Qa v r' ∧ m'.FConc ∧ m'.OwnsRes m'.current r' ∧
        FStepIn rF.owned m m' (rF.shared.inter r.shared)) :
    FTTriple Pa (seg m (v, m')) Qa := by
  intro m₀ r rF hh hp hc ho
  by_cases e : m₀ = m
  · subst e; rw [seg_run]; exact h r rF hh hp hc ho
  · have : ((seg m (v, m')).run m₀).run = none := by
      simp only [seg, StateT.run, if_neg e]; rfl
    rw [this]; trivial

theorem Run.safe_deadline
    (hown : ∀ d G m r, P.inv G m → S d (G t) r →
      (∃ rF, Holds { m with current := t } r rF) ∧ ({ m with current := t } : Mem).FConc ∧
        ({ m with current := t } : Mem).OwnsRes t r ∧ ({ m with current := t } : Mem).MsgCov)
    (hstop : ∀ {x : MemM Unit} {Pa : FAssn} {R : Unit → FAssn}, FTTriple Pa x R →
      ∀ d G m m' r, P.inv G m → S (d + 1) (G t) r → Pa r →
        (x.run { m with current := t }).run = some (.ok ((), m')) →
        ∃ g' r', R () r' ∧ S d g' r' ∧ m'.threads.size = m.threads.size ∧ m'.current = t ∧
          P.inv (upd G t g') m' ∧ ∀ op, SyncOp.Solo op = true → P.Charged t op G g')
    (hend : ∀ {x : MemM α} {Pa : FAssn}, FTTriple Pa x Qa → ∀ d G m m' r v n, P.inv G m →
        S d (G t) r → Pa r → (x.run { m with current := t }).run = some (.ok (v, m')) →
        m'.threads.size = m.threads.size ∧ Q v G m' n) :
    ∀ {n} (tr : CoN Tgt (α × Mem) n) {d : Nat} {G : ThreadId → γ} {m : Mem} {r : Res},
      P.inv G m → S d (G t) r →
      (∀ rF, Holds { m with current := t } r rF → ({ m with current := t } : Mem).FConc →
        ({ m with current := t } : Mem).OwnsRes t r →
        CTriple.Run Qa { m with current := t } r rF (tr.deadline d)) →
      P.Safe t Q m.threads.size G tr
  | _, .leaf none, _, G, m, r, hi, hs, h => by
    obtain ⟨⟨rF, hh⟩, hc, ho, -⟩ := hown _ G m r hi hs
    simp only [Safe]; exact .inr (CTriple.Run.deadline_none.mp (h rF hh hc ho)).1
  | _, .leaf (some (.error _)), _, G, m, r, hi, hs, h => by
    obtain ⟨⟨rF, hh⟩, hc, ho, -⟩ := hown _ G m r hi hs
    exact absurd (h rF hh hc ho) CTriple.Run.deadline_error
  | n, .leaf (some (.ok (v, m'))), d, G, m, r, hi, hs, h => by
    simp only [Safe]
    exact hend (seg_triple (v := v) (Qa := Qa) (Pa := (· = r)) fun r₀ rF hh e hc ho => by
      rw [show r₀ = r from e] at hh ho ⊢
      exact CTriple.Run.ok_iff.mp (by simpa only [CoN.deadline] using h rF hh hc ho))
      d G m m' r v n hi hs rfl (seg_run _ _)
  | _, .sync op m₁ k, d, G, m, r, hi, hs, h => by
    obtain ⟨⟨rF, hh⟩, hc, ho, -⟩ := hown d G m r hi hs
    obtain ⟨d, rfl, h₀⟩ := CTriple.Run.deadline_sync (h rF hh hc ho)
    have hso := (CTriple.Run.sync_iff.mp h₀).1
    obtain ⟨g', r', hk, hs', hsz, hc', hi', hch⟩ := hstop (seg_triple (v := ()) (m' := m₁)
      (Qa := fun _ r' => ∀ m₂ rF₂, m₂.current = m₁.current → Holds m₂ r' rF₂ → m₂.FConc →
        m₂.OwnsRes m₂.current r' → ∀ ρ, soloAnswer op m₂ ρ →
          (soloResp op = some ρ ∨ m₂.MsgCov) →
            CTriple.Run Qa m₂ r' rF₂ ((k ρ m₂).deadline d))
      (Pa := (· = r)) fun r₀ rF hh e hc ho => by
        rw [show r₀ = r from e] at hh ho ⊢
        obtain ⟨d', e, h⟩ := CTriple.Run.deadline_sync (h rF hh hc ho)
        cases e
        obtain ⟨-, r', hh₁, hc₁, ho₁, hst, hk⟩ := CTriple.Run.sync_iff.mp h
        exact ⟨r', hh₁, hk, hc₁, ho₁, hst⟩) d G m m₁ r hi hs rfl (seg_run _ _)
    simp only [Safe]
    refine ⟨hsz, g', hi', hch op hso, fun G₁ m₂ hg hi₂ _ => Step.of_solo hso fun ρ hρ => ?_⟩
    have hs₂ : S d (G₁ t) r' := hg ▸ hs'
    obtain ⟨-, -, -, hcov⟩ := hown d G₁ m₂ r' hi₂ hs₂
    exact Run.safe_deadline hown hstop hend (k ρ { m₂ with current := t }) (m := m₂) hi₂ hs₂
      fun rF₂ hh₂ hc₂ ho₂ => hk _ rF₂ hc'.symm hh₂ hc₂ ho₂ ρ hρ (.inr hcov)

/-- **A call with a deadline by thread `t` of a protocol that counts turns** (module doc). -/
theorem WP.call_deadline {x : ConcM Tgt α} {Pa : FAssn} {d : Nat}
    (hx : CTriple Pa (x.deadline d) Qa)
    (hown : ∀ d G m r, P.inv G m → S d (G t) r →
      (∃ rF, Holds { m with current := t } r rF) ∧ ({ m with current := t } : Mem).FConc ∧
        ({ m with current := t } : Mem).OwnsRes t r ∧ ({ m with current := t } : Mem).MsgCov)
    (hstop : ∀ {x : MemM Unit} {Pa : FAssn} {R : Unit → FAssn}, FTTriple Pa x R →
      ∀ d G m m' r, P.inv G m → S (d + 1) (G t) r → Pa r →
        (x.run { m with current := t }).run = some (.ok ((), m')) →
        ∃ g' r', R () r' ∧ S d g' r' ∧ m'.threads.size = m.threads.size ∧ m'.current = t ∧
          P.inv (upd G t g') m' ∧ ∀ op, SyncOp.Solo op = true → P.Charged t op G g')
    (hend : ∀ {x : MemM α} {Pa : FAssn}, FTTriple Pa x Qa → ∀ d G m m' r v n, P.inv G m →
        S d (G t) r → Pa r → (x.run { m with current := t }).run = some (.ok (v, m')) →
        m'.threads.size = m.threads.size ∧ Q v G m' n)
    {G : ThreadId → γ} {m : Mem} {r : Res} {n : Nat} (hi : P.inv G m) (hc : m.current = t)
    (hs : S d (G t) r) (hp : Pa r) : P.WP t x Q G m n := by
  subst hc
  unfold WP
  exact Run.safe_deadline hown hstop hend (x n m) hi hs
    fun rF hh hc ho => hx n m r rF hh hp hc ho

end Zig.Conc.Proto

#print axioms Zig.Conc.Proto.WP.call_deadline
