import ZigLean.Sep.Core.Conc
import ZigLean.Sep.Core.Deadline
import ZigLean.Sep.Thread.ThreadRest

/-!
# A call of a concurrent function inside a protocol (`WP.call_fowned`)

`CTriple P x Q` (`Conc.lean`) is a thread triple of the call `x`, stop by stop. This module runs
it inside the protocol logic (`Proto.WP`, `ZigLean/Conc/Logic.lean`): thread `t` of a protocol
whose invariant keeps each thread's part (`FOwned` of the parts `res (G u)` of the ghost values)
calls `x` on its part. So a contract proved once as a `CTriple` (an allocator entry, `CAllocSpec`;
an interface function, `FnSpec`) is usable in every thread (audit `structure-2026-10-13.md` #2).

The protocol supplies (`WP.call_fowned`):
- `hinv`: every memory of the invariant has thread `t` and the parts (`FOwned`, with some rest
  `rO` that the protocol owns);
- `hloc`: the invariant is local to the parts: after a segment of thread `t` that keeps the other
  parts and the rest (`FStepIn` of their bytes) and gives `t` the part `r'`, it holds with `t`'s
  ghost value `set (G t) r'` (what each protocol's `wp_liftMem` discharges, e.g.
  `Lock.Inv.wp_liftMem`);
- `hpost`: the same for the call's results, into the `WP` postcondition;
- `hcost`: the protocol counts no turns (`Proto.cost = none`; a call's stops are not charged).

At each stop the thread's ghost value becomes `set (G t) r'` with its part `r'`; when the
scheduler resumes it (in any memory of the invariant, with any answer that memory allows,
`Proto.Step`), the part `res (G₁ t) = r'` holds there again (`hinv`, `FOwned.part`), which is
exactly what `CTriple.Run` resumes with.

A protocol that counts turns pays for a call from its deadline (`WP.call_deadline`).
-/

namespace Zig
namespace Conc
namespace Proto

open Zig Sched

variable {Tgt γ α : Type} {P : Proto Tgt γ} {t : ThreadId}

/-- A stop that the thread answers itself goes on with each of its answers in the memory the
scheduler resumes it in. -/
theorem Step.of_solo {op : SyncOp Tgt} {G : ThreadId → γ} {m : Mem}
    {K : op.Resp → (ThreadId → γ) → Mem → Prop} (hs : SyncOp.Solo op = true)
    (h : ∀ ρ, soloAnswer op { m with current := t } ρ → K ρ G { m with current := t }) :
    P.Step t op G m K := by
  cases op with
  | yield => exact h () (by simp only [soloAnswer])
  | choose n => exact fun c hc => h c hc
  | pick count => exact fun c hc => h c hc
  | _ => cases hs

section Steps

variable {Qa : α → FAssn} {Q : α → (ThreadId → γ) → Mem → Nat → Prop} {S : γ → Res → Prop}
  {D : (ThreadId → γ) → Mem → Mem → γ → Prop}

/-- `r` with the running thread's token `cur t`. -/
private abbrev withCur (r : Res) (t : ThreadId) : Res := ⟨r.heap, r.know, r.gh.add (Ghost.cur t)⟩

private theorem withCur_elim {R : FAssn} {r : Res} (h : (R ⋆ cur t) r) : ∃ r₁, R r₁ ∧ r = withCur r₁ t := by
  obtain ⟨r₁, r₂, -, rfl, h₁, h0, k0, g0⟩ := h
  exact ⟨r₁, h₁, by simp [withCur, h0, k0, g0, FHeap.union_empty, Know.union_none]⟩

/-- A frame with the token leaves none to the resource. -/
private theorem withCur_excl {m : Mem} {r rF : Res} (hh : Holds m (withCur r t) (withCur rF t)) : False := by
  have := hh.dropCurF.1 (t, 0)
  simp [Ghost.cur, Ghost.ofAC, curCell] at this

/-- The post `Q v ⋆ cur t` of a call that hands the token back, for a resource that some memory holds. -/
private def CurPost (t : ThreadId) (Q : α → FAssn) (v : α) : FAssn := fun r =>
  ∀ m rF, Holds m r rF → (Q v ⋆ cur t) r

/-- **The stop of a call that has the token `cur t`**: the part at the stop is `r'` and the token, which
the call may have dropped (then nobody has it, and the run goes on beside it). So the protocol can
keep `r'` alone while other threads run, and give the token back when `t` runs again. -/
private theorem Run.sync_cur {op : SyncOp Tgt} {m₀ m₁ : Mem} {r₀ rF : Res} {n : Nat}
    {k : op.Resp → Mem → CoN Tgt (α × Mem) n} (hh₀ : Holds m₀ (withCur r₀ t) rF) (hc₀ : m₀.current = t)
    (h : CTriple.Run (CurPost t Qa) m₀ (withCur r₀ t) rF (.sync op m₁ k)) :
    ∃ r', Holds m₁ (withCur r' t) rF ∧ m₁.FConc ∧ m₁.OwnsRes m₁.current (withCur r' t) ∧
      FStepIn rF.owned m₀ m₁ (rF.shared.inter (withCur r₀ t).shared) ∧
      ∀ m₂ rF₂, m₂.current = m₁.current → Holds m₂ (withCur r' t) rF₂ → m₂.FConc →
        m₂.OwnsRes m₂.current r' → ∀ ρ, soloAnswer op m₂ ρ → (soloResp op = some ρ ∨ m₂.MsgCov) →
          CTriple.Run (CurPost t Qa) m₂ (withCur r' t) rF₂ (k ρ m₂) := by
  obtain ⟨-, r', hh, hc, ho, hst, hk⟩ := CTriple.Run.sync_iff.mp h
  have hc₁ : m₁.current = t := hst.current.trans hc₀
  rcases hh.cur_cases with hn | ⟨g, hg⟩
  · refine ⟨r', ?_, hc, (Mem.OwnsRes.addGh_iff).mpr ho, hst, fun m₂ rF₂ e hh₂ hc₂ ho₂ ρ hρ hm => ?_⟩
    · have := hh.addCur (Res.noCur_rsum hn hh₀.swap.dropCurF.1)
      rwa [hc₁] at this
    · have e' : withCur r' t = ⟨r'.heap ∪ FHeap.empty, r'.know.union Know.none, r'.gh.add (Ghost.cur t)⟩ := by
        simp [FHeap.union_empty, Know.union_none]
      have hd : FHeap.Disjoint r'.heap FHeap.empty := FHeap.disjoint_empty _
      have ho₂' : m₂.OwnsRes m₂.current (withCur r' t) := (Mem.OwnsRes.addGh_iff).mpr ho₂
      rw [e'] at hh₂ ho₂' ⊢
      refine CTriple.Run.mono (fun v r hr m rF hh => ?_) _ (CTriple.Run.frame (R := cur t)
        (rR := ⟨FHeap.empty, Know.none, Ghost.cur t⟩) ⟨rfl, rfl, rfl⟩ (k ρ m₂)
        (FHeap.disjoint_empty _).symm hh₂ ho₂' (hk m₂ _ e (Holds.split hd hh₂) hc₂ ho₂ ρ hρ hm))
      obtain ⟨r₁, h₁, rfl⟩ := withCur_elim hr
      have hs : Holds m r₁ (withCur rF t) := by
        have h' := Holds.split (r₁ := r₁) (r₂ := ⟨FHeap.empty, Know.none, Ghost.cur t⟩)
          (FHeap.disjoint_empty _) (by simpa [FHeap.union_empty, Know.union_none] using hh)
        simpa [FHeap.empty_union, Know.none_union, Ghost.add_comm] using h'
      obtain ⟨r₂, -, rfl⟩ := withCur_elim (h₁ m _ hs)
      exact (withCur_excl hs).elim
  · obtain ⟨h', k', g'⟩ := r'
    obtain rfl : g' = g.add (Ghost.cur t) := hc₁ ▸ hg
    exact ⟨⟨h', k', g⟩, hh, hc, ho, hst, fun m₂ rF₂ e hh₂ hc₂ ho₂ =>
      hk m₂ rF₂ e hh₂ hc₂ ((Mem.OwnsRes.addGh_iff).mpr ho₂)⟩

open Classical in
/-- One outcome in one memory, as a step: a segment of a call is a thread triple of it
(`Run.safe`). -/
private noncomputable def segment {β : Type} (m : Mem) (o : β × Mem) : MemM β :=
  fun m' => if m' = m then pure o else ExceptT.mk none

private theorem segment_run {β : Type} (m : Mem) (o : β × Mem) :
    ((segment m o).run m).run = some (.ok o) := by
  simp only [segment, StateT.run, if_pos rfl]; rfl

private theorem segment_triple {β : Type} {m m' : Mem} {v : β} {Pa : FAssn} {Qa : β → FAssn}
    (h : ∀ r rF, Holds m r rF → Pa r → m.FConc → m.OwnsRes m.current r →
      ∃ r', Holds m' r' rF ∧ Qa v r' ∧ m'.FConc ∧ m'.OwnsRes m'.current r' ∧
        FStepIn rF.owned m m' (rF.shared.inter r.shared)) :
    FTTriple Pa (segment m (v, m')) Qa := by
  intro m₀ r rF hh hp hc ho
  by_cases e : m₀ = m
  · subst e; rw [segment_run]; exact h r rF hh hp hc ho
  · have : ((segment m (v, m')).run m₀).run = none := by
      simp only [segment, StateT.run, if_neg e]; rfl
    rw [this]; trivial

/-- **A call's run, stop by stop, keeps the protocol** (`WP.call_steps`): each segment is a step on
the thread's own part and the token `cur t`, whose post is the run's rest. -/
theorem Run.safe (hcost : P.cost = none)
    (hown : ∀ G m r, P.inv G m → S (G t) r →
      (∃ rF, Holds { m with current := t } ⟨r.heap, r.know, r.gh.add (Ghost.cur t)⟩ rF) ∧
        ({ m with current := t } : Mem).FConc ∧
        ({ m with current := t } : Mem).OwnsRes t r ∧ ({ m with current := t } : Mem).MsgCov)
    (hstep : ∀ {β : Type} {x : MemM β} {Pa : FAssn} {Qa : β → FAssn},
      FTTriple (Pa ⋆ cur t) x (fun v => Qa v ⋆ cur t) →
      ∀ G m m' r v, P.inv G m → S (G t) r → Pa r →
        (x.run { m with current := t }).run = some (.ok (v, m')) →
        ∃ g' r', Qa v r' ∧ S g' r' ∧ m'.threads.size = m.threads.size ∧ m'.current = t ∧
          P.inv (upd G t g') m' ∧ D G m m' g')
    (hpost : ∀ G m m' g' r' v d, P.inv G m → D G m m' g' → P.inv (upd G t g') m' →
      m'.current = t → S g' r' → Qa v r' → Q v G m' d) :
    ∀ {n} (tr : CoN Tgt (α × Mem) n) {G : ThreadId → γ} {m : Mem} {r : Res},
      P.inv G m → S (G t) r →
      (∀ rF, Holds { m with current := t } (withCur r t) rF → ({ m with current := t } : Mem).FConc →
        ({ m with current := t } : Mem).OwnsRes t r →
        CTriple.Run (CurPost t Qa) { m with current := t } (withCur r t) rF tr) →
      P.Safe t Q m.threads.size G tr
  | _, .leaf none, _, _, _, _, _, _ => by simp only [Safe]; exact .inl (.inr hcost)
  | _, .leaf (some (.error _)), G, m, r, hi, hs, h => by
    obtain ⟨⟨rF, hh⟩, hc, ho, -⟩ := hown G m r hi hs
    simp only [Safe]; exact .inr (CTriple.Run.error_iff.mp (h rF hh hc ho))
  | _, .leaf (some (.ok (v, m'))), G, m, r, hi, hs, h => by
    obtain ⟨g', r', hq, hs', hsz, hc', hi', hd⟩ := hstep (segment_triple (v := v)
      (Qa := fun v => Qa v ⋆ cur t) (Pa := (· = r) ⋆ cur t) fun r₀ rF hh e hc ho => by
        obtain ⟨_, rfl, rfl⟩ := withCur_elim e
        obtain ⟨r', hh', hq, h'⟩ := CTriple.Run.ok_iff.mp (h rF hh hc ((Mem.OwnsRes.addGh_iff).mp ho))
        exact ⟨r', hh', hq _ _ hh', h'⟩) G m m' r v hi hs rfl (segment_run _ _)
    simp only [Safe]
    exact ⟨hsz, hpost G m m' g' r' v _ hi hd hi' hc' hs' hq⟩
  | _, .sync op m₁ k, G, m, r, hi, hs, h => by
    obtain ⟨⟨rF, hh⟩, hc, ho, -⟩ := hown G m r hi hs
    have hso := (CTriple.Run.sync_iff.mp (h rF hh hc ho)).1
    obtain ⟨g', r', hk, hs', hsz, hc', hi', -⟩ := hstep (segment_triple (v := ()) (m' := m₁)
      (Qa := fun _ => (fun r' => ∀ m₂ rF₂, m₂.current = m₁.current → Holds m₂ (withCur r' t) rF₂ →
        m₂.FConc → m₂.OwnsRes m₂.current r' → ∀ ρ, soloAnswer op m₂ ρ →
          (soloResp op = some ρ ∨ m₂.MsgCov) →
            CTriple.Run (CurPost t Qa) m₂ (withCur r' t) rF₂ (k ρ m₂)) ⋆ cur t)
      (Pa := (· = r) ⋆ cur t) fun r₀ rF hh e hc ho => by
        obtain ⟨_, rfl, rfl⟩ := withCur_elim e
        obtain ⟨r', hh₁, hc₁, ho₁, hst, hk⟩ :=
          Run.sync_cur hh rfl (h rF hh hc ((Mem.OwnsRes.addGh_iff).mp ho))
        exact ⟨_, hh₁, sep_cur_intro hk, hc₁, ho₁, hst⟩) G m m₁ r () hi hs rfl (segment_run _ _)
    refine (Safe.sync_none hcost).mpr ⟨hsz, g', hi', fun G₁ m₂ hg hi₂ _ =>
      Step.of_solo hso fun ρ hρ => ?_⟩
    have hs₂ : S (G₁ t) r' := hg ▸ hs'
    obtain ⟨-, -, -, hcov⟩ := hown G₁ m₂ r' hi₂ hs₂
    exact Run.safe hcost hown hstep hpost (k ρ { m₂ with current := t }) (m := m₂) hi₂ hs₂
      fun rF₂ hh₂ hc₂ ho₂ => hk _ rF₂ hc'.symm hh₂ hc₂ ho₂ ρ hρ (.inr hcov)

/-- **A call of a concurrent function by thread `t` of a protocol, from the protocol's step on
`t`'s own part** (module doc). The call has the token `cur t` too, for as long as `t` runs: no part
holds it at a stop. A contract that does not name the token is one with it in the frame
(`CTriple.frame`). `S g r` says that the call reaches the ghost value `g` and that `r`
is `t`'s part there; `D` is what the protocol says of one segment. The protocol owes, at those
values only:
- `hown`: `t` owns its part, and the token beside it, in a memory whose messages are covered;
- `hstep`: a thread triple on the part and the token that returns gives a value with the part of its
  post, the invariant and `D`;
- `hpost`: the caller's postcondition from the call's, after the last segment. -/
theorem WP.call_steps {x : ConcM Tgt α} {Pa : FAssn}
    (hx : CTriple (Pa ⋆ cur t) x (fun v => Qa v ⋆ cur t)) (hcost : P.cost = none)
    (hown : ∀ G m r, P.inv G m → S (G t) r →
      (∃ rF, Holds { m with current := t } ⟨r.heap, r.know, r.gh.add (Ghost.cur t)⟩ rF) ∧
        ({ m with current := t } : Mem).FConc ∧
        ({ m with current := t } : Mem).OwnsRes t r ∧ ({ m with current := t } : Mem).MsgCov)
    (hstep : ∀ {β : Type} {x : MemM β} {Pa : FAssn} {Qa : β → FAssn},
      FTTriple (Pa ⋆ cur t) x (fun v => Qa v ⋆ cur t) →
      ∀ G m m' r v, P.inv G m → S (G t) r → Pa r →
        (x.run { m with current := t }).run = some (.ok (v, m')) →
        ∃ g' r', Qa v r' ∧ S g' r' ∧ m'.threads.size = m.threads.size ∧ m'.current = t ∧
          P.inv (upd G t g') m' ∧ D G m m' g')
    (hpost : ∀ G m m' g' r' v d, P.inv G m → D G m m' g' → P.inv (upd G t g') m' →
      m'.current = t → S g' r' → Qa v r' → Q v G m' d)
    {G : ThreadId → γ} {m : Mem} {r : Res} {n : Nat} (hi : P.inv G m) (hc : m.current = t)
    (hs : S (G t) r) (hp : Pa r) : P.WP t x Q G m n := by
  subst hc
  unfold WP
  exact Run.safe hcost hown hstep hpost (x n m) hi hs fun rF hh hc ho =>
    CTriple.Run.mono (fun _ _ h _ _ _ => h) _
      (hx n m _ rF hh (sep_cur_intro hp) hc ((Mem.OwnsRes.addGh_iff).mpr ho))

/-- What a memory step's `WP` says of a run of it that returns. -/
theorem WP.liftMem_ok {x : MemM α} {G : ThreadId → γ} {m m' : Mem} {v : α} {n : Nat}
    (h : P.WP t (ConcM.liftMem x : ConcM Tgt α) Q G m n)
    (hr : (x.run m).run = some (.ok (v, m'))) :
    m'.threads.size = m.threads.size ∧ Q v G m' n := by
  unfold WP at h
  have e : (ConcM.liftMem x : ConcM Tgt α) n m = .leaf (some (.ok (v, m'))) :=
    congrArg CoN.leaf hr
  rw [e] at h
  simpa only [Safe] using h

/-- A result's depth is at most the depth the run began with. -/
theorem WP.depth {x : ConcM Tgt α} {G : ThreadId → γ} {m : Mem} {n : Nat}
    (h : P.WP t x Q G m n) : P.WP t x (fun v G₁ m' d => d ≤ n ∧ Q v G₁ m' d) G m n := by
  have key : ∀ {n N G} (tr : CoN Tgt (α × Mem) n), P.Safe t Q N G tr →
      P.Safe t (fun v G₁ m' d => d ≤ n ∧ Q v G₁ m' d) N G tr := by
    intro n N G tr
    induction tr generalizing N G with
    | leaf r =>
      rcases r with _ | _ | ⟨b, m⟩ <;> simp only [Safe] <;> try exact id
      exact fun ⟨hN, hq⟩ => ⟨hN, Nat.le_refl _, hq⟩
    | sync op m k ih =>
      simp only [Safe]
      exact fun ⟨hN, g, hi, hch, hk⟩ => ⟨hN, g, hi, hch, fun G₁ m₁ hg hi₁ ht =>
        Step.mono P (fun r G₂ m₂ hs => Safe.mono
          (fun _ _ _ _ ⟨hd, hq⟩ => ⟨Nat.le_succ_of_le hd, hq⟩) _ (ih r m₂ hs)) (hk G₁ m₁ hg hi₁ ht)⟩
  unfold WP at h ⊢
  exact key _ h

/-- **The caller's own ghost value is read at a stop only**: a run from any other value `g` of `t`
is one from `G`, when the postcondition does not name `t`'s value. -/
theorem WP.of_upd {x : ConcM Tgt α} {G : ThreadId → γ} {g : γ} {m : Mem} {n : Nat}
    (hcost : P.cost = none)
    (h : P.WP t x (fun v G₁ m' d => ∀ g', Q v (upd G₁ t g') m' d) (upd G t g) m n) :
    P.WP t x Q G m n := by
  unfold WP at h ⊢
  revert h
  generalize x n m = tr
  intro h
  match tr with
  | .leaf none => simpa only [Safe] using h
  | .leaf (some (.error _)) => simpa only [Safe] using h
  | .leaf (some (.ok (v, m'))) =>
    simp only [Safe] at h ⊢
    exact ⟨h.1, by have := h.2 (G t); rwa [upd_upd, upd_same] at this⟩
  | .sync op m₁ k =>
    obtain ⟨hN, g', hi, hk⟩ := (Safe.sync_none hcost).mp h
    refine (Safe.sync_none hcost).mpr ⟨hN, g', by rwa [upd_upd] at hi, fun G₁ m₂ hg hi₂ ht =>
      Step.mono P (fun ρ G₂ m₃ hs => Safe.mono (fun v G₃ m' d hq => ?_) _ hs) (hk G₁ m₂ hg hi₂ ht)⟩
    have := hq (G₃ t); rwa [upd_same] at this

end Steps

section Deadline

variable {Qa : α → FAssn} {Q : α → (ThreadId → γ) → Mem → Nat → Prop} {S : Nat → γ → Res → Prop}

/-- **A run with a deadline, stop by stop, pays its turns** (`WP.call_deadline`). -/
theorem Run.safe_deadline
    (hown : ∀ d G m r, P.inv G m → S d (G t) r →
      (∃ rF, Holds { m with current := t } r rF) ∧ ({ m with current := t } : Mem).FConc ∧
        ({ m with current := t } : Mem).OwnsRes t r ∧ ({ m with current := t } : Mem).MsgCov)
    (hstop : ∀ {x : MemM Unit} {Pa : FAssn} {R : Unit → FAssn}, FTTriple Pa x R →
      ∀ d G m m' r, P.inv G m → S (d + 1) (G t) r → Pa r →
        (x.run { m with current := t }).run = some (.ok ((), m')) →
        ∃ g' r', R () r' ∧ S d g' r' ∧ m'.threads.size = m.threads.size ∧ m'.current = t ∧
          P.inv (upd G t g') m' ∧ ∀ op, SyncOp.Solo op = true → P.Charged t op m.threads.size G g')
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
    exact hend (segment_triple (v := v) (Qa := Qa) (Pa := (· = r)) fun r₀ rF hh e hc ho => by
      rw [show r₀ = r from e] at hh ho ⊢
      exact CTriple.Run.ok_iff.mp (by simpa only [CoN.deadline] using h rF hh hc ho))
      d G m m' r v n hi hs rfl (segment_run _ _)
  | _, .sync op m₁ k, d, G, m, r, hi, hs, h => by
    obtain ⟨⟨rF, hh⟩, hc, ho, -⟩ := hown d G m r hi hs
    obtain ⟨d, rfl, h₀⟩ := CTriple.Run.deadline_sync (h rF hh hc ho)
    have hso := (CTriple.Run.sync_iff.mp h₀).1
    obtain ⟨g', r', hk, hs', hsz, hc', hi', hch⟩ := hstop (segment_triple (v := ()) (m' := m₁)
      (Qa := fun _ r' => ∀ m₂ rF₂, m₂.current = m₁.current → Holds m₂ r' rF₂ → m₂.FConc →
        m₂.OwnsRes m₂.current r' → ∀ ρ, soloAnswer op m₂ ρ →
          (soloResp op = some ρ ∨ m₂.MsgCov) →
            CTriple.Run Qa m₂ r' rF₂ ((k ρ m₂).deadline d))
      (Pa := (· = r)) fun r₀ rF hh e hc ho => by
        rw [show r₀ = r from e] at hh ho ⊢
        obtain ⟨d', e, h⟩ := CTriple.Run.deadline_sync (h rF hh hc ho)
        cases e
        obtain ⟨-, r', hh₁, hc₁, ho₁, hst, hk⟩ := CTriple.Run.sync_iff.mp h
        exact ⟨r', hh₁, hk, hc₁, ho₁, hst⟩) d G m m₁ r hi hs rfl (segment_run _ _)
    simp only [Safe]
    refine ⟨hsz, g', hi', hch op hso, fun G₁ m₂ hg hi₂ _ => Step.of_solo hso fun ρ hρ => ?_⟩
    have hs₂ : S d (G₁ t) r' := hg ▸ hs'
    obtain ⟨-, -, -, hcov⟩ := hown d G₁ m₂ r' hi₂ hs₂
    exact Run.safe_deadline hown hstop hend (k ρ { m₂ with current := t }) (m := m₂) hi₂ hs₂
      fun rF₂ hh₂ hc₂ ho₂ => hk _ rF₂ hc'.symm hh₂ hc₂ ho₂ ρ hρ (.inr hcov)

/-- **A call with a deadline by thread `t` of a protocol that counts turns.** `WP.call_steps` needs
`P.cost = none`: a partial triple does not bound the turns, so the caller cannot pay for them. A triple
of `x.deadline d` (`Core/Deadline.lean`) does: a thread that holds the turns for `d` stops makes the call
in a protocol with a turn cost (`Proto.cost`, `Proto.returnsWithin`), one turn per stop. The protocol
owes, as in `WP.call_steps`, what a segment does to its invariant; `S d g r` says that the ghost value
`g` has the part `r` and pays for `d` more stops. -/
theorem WP.call_deadline {x : ConcM Tgt α} {Pa : FAssn} {d : Nat}
    (hx : CTriple Pa (x.deadline d) Qa)
    (hown : ∀ d G m r, P.inv G m → S d (G t) r →
      (∃ rF, Holds { m with current := t } r rF) ∧ ({ m with current := t } : Mem).FConc ∧
        ({ m with current := t } : Mem).OwnsRes t r ∧ ({ m with current := t } : Mem).MsgCov)
    (hstop : ∀ {x : MemM Unit} {Pa : FAssn} {R : Unit → FAssn}, FTTriple Pa x R →
      ∀ d G m m' r, P.inv G m → S (d + 1) (G t) r → Pa r →
        (x.run { m with current := t }).run = some (.ok ((), m')) →
        ∃ g' r', R () r' ∧ S d g' r' ∧ m'.threads.size = m.threads.size ∧ m'.current = t ∧
          P.inv (upd G t g') m' ∧ ∀ op, SyncOp.Solo op = true → P.Charged t op m.threads.size G g')
    (hend : ∀ {x : MemM α} {Pa : FAssn}, FTTriple Pa x Qa → ∀ d G m m' r v n, P.inv G m →
        S d (G t) r → Pa r → (x.run { m with current := t }).run = some (.ok (v, m')) →
        m'.threads.size = m.threads.size ∧ Q v G m' n)
    {G : ThreadId → γ} {m : Mem} {r : Res} {n : Nat} (hi : P.inv G m) (hc : m.current = t)
    (hs : S d (G t) r) (hp : Pa r) : P.WP t x Q G m n := by
  subst hc
  unfold WP
  exact Run.safe_deadline hown hstop hend (x n m) hi hs
    fun rF hh hc ho => hx n m r rF hh hp hc ho

end Deadline

section Call

variable {Qa : α → FAssn} {Q : α → (ThreadId → γ) → Mem → Nat → Prop}
  {res : γ → Res} {set : γ → Res → γ}

/-- **A call of a concurrent function by thread `t` of a protocol** (module doc): the call's
`CTriple` on the thread's part and the token `cur t`, with an invariant that keeps the parts (`hinv`)
and is local to them (`hloc`), gives its `WP`; each result holds `hpost`'s postcondition. -/
theorem WP.call_fownedCur {x : ConcM Tgt α} {Pa : FAssn}
    (hx : CTriple (Pa ⋆ cur t) x (fun v => Qa v ⋆ cur t))
    (hcost : P.cost = none) (hres : ∀ g r, res (set g r) = r)
    (hinv : ∀ G m, P.inv G m → t < m.threads.size ∧ ∃ rO, FOwned (fun u => res (G u)) rO m)
    (hloc : ∀ G m m' rO rR r', P.inv G m →
      sepN m.threads.size (partsBut (fun u => res (G u)) t) rR →
      FOwned (upd (fun u => res (G u)) t r') rO m' →
      FStepIn (rsum rR rO).owned { m with current := t } m'
        ((rsum rR rO).shared.inter (res (G t)).shared) →
      P.inv (upd G t (set (G t) r')) m')
    (hpost : ∀ G m m' rO rR r' v d, P.inv G m →
      sepN m.threads.size (partsBut (fun u => res (G u)) t) rR →
      FOwned (upd (fun u => res (G u)) t r') rO m' →
      FStepIn (rsum rR rO).owned { m with current := t } m'
        ((rsum rR rO).shared.inter (res (G t)).shared) → Qa v r' →
      Q v G m' d)
    {G : ThreadId → γ} {m : Mem} {n : Nat} (hi : P.inv G m) (hc : m.current = t)
    (hp : Pa (res (G t))) : P.WP t x Q G m n := by
  refine WP.call_steps (S := fun g r => res g = r)
    (D := fun G m m' g' => ∃ rO rR, sepN m.threads.size (partsBut (fun u => res (G u)) t) rR ∧
      FOwned (upd (fun u => res (G u)) t (res g')) rO m' ∧
      FStepIn (rsum rR rO).owned { m with current := t } m'
        ((rsum rR rO).shared.inter (res (G t)).shared))
    hx hcost ?_ ?_ ?_ hi hc rfl hp
  · rintro G m r hi rfl
    obtain ⟨htl, rO, ho⟩ := hinv G m hi
    obtain ⟨rR, hR, -, hh⟩ := (ho.current t).part htl
    exact ⟨⟨_, hh.addCur ((ho.current t).part_noCur hR)⟩, ⟨by show t < m.clocks.size; rw [ho.csize]; exact htl, ho.conc.1, ho.conc.2.1⟩,
      ho.owns t htl, ho.conc.2.2⟩
  · rintro β x Pa Qa htt G m m' r v hi rfl hp hr
    obtain ⟨htl, rO, ho⟩ := hinv G m hi
    obtain ⟨-, r', ho', hq, rR, hR, hst⟩ := (WP.liftMem_fownedCurR (P := P) (G := G) (n := 0)
      (Q := fun v _ m' _ => ∃ r', FOwned (upd (fun u => res (G u)) t r') rO m' ∧ Qa v r' ∧ ∃ rR,
        sepN m.threads.size (partsBut (fun u => res (G u)) t) rR ∧
        FStepIn (rsum rR rO).owned { m with current := t } m'
          ((rsum rR rO).shared.inter (res (G t)).shared))
      htt (ho.current t) rfl htl hp (fun _ _ r' _ ho' hq h => ⟨r', ho', hq, h⟩)
      (.inl (.inr hcost))).liftMem_ok hr
    exact ⟨_, r', hq, hres (G t) r', by rw [hst.threads], hst.current,
      hloc G m m' rO rR r' hi hR ho' hst, rO, rR, hR, by rw [hres]; exact ho', hst⟩
  · rintro G m m' g' r' v d hi ⟨rO, rR, hR, ho', hst⟩ - - rfl hq
    exact hpost G m m' rO rR _ v d hi hR ho' hst hq

/-- `WP.call_fownedCur` of a contract that does not name the running thread. -/
theorem WP.call_fowned {x : ConcM Tgt α} {Pa : FAssn} (hx : CTriple Pa x Qa)
    (hcost : P.cost = none) (hres : ∀ g r, res (set g r) = r)
    (hinv : ∀ G m, P.inv G m → t < m.threads.size ∧ ∃ rO, FOwned (fun u => res (G u)) rO m)
    (hloc : ∀ G m m' rO rR r', P.inv G m →
      sepN m.threads.size (partsBut (fun u => res (G u)) t) rR →
      FOwned (upd (fun u => res (G u)) t r') rO m' →
      FStepIn (rsum rR rO).owned { m with current := t } m'
        ((rsum rR rO).shared.inter (res (G t)).shared) →
      P.inv (upd G t (set (G t) r')) m')
    (hpost : ∀ G m m' rO rR r' v d, P.inv G m →
      sepN m.threads.size (partsBut (fun u => res (G u)) t) rR →
      FOwned (upd (fun u => res (G u)) t r') rO m' →
      FStepIn (rsum rR rO).owned { m with current := t } m'
        ((rsum rR rO).shared.inter (res (G t)).shared) → Qa v r' →
      Q v G m' d)
    {G : ThreadId → γ} {m : Mem} {n : Nat} (hi : P.inv G m) (hc : m.current = t)
    (hp : Pa (res (G t))) : P.WP t x Q G m n :=
  WP.call_fownedCur hx.frame hcost hres hinv hloc hpost hi hc hp

end Call

end Proto
end Conc
end Zig
