import ZigLean.Sep.Core.Conc
import ZigLean.Sep.Core.Loop

/-!
# Total correctness of a call of a concurrent function: a deadline

How the project states that a concurrent call returns (engine-ledger row `conc-call-total`, approved by
the maintainer, 2026-12-25).

`CTriple P x Q` is partial correctness: a run without a result (`CoN.leaf none`: the depth ran out,
or a segment diverges) meets every postcondition. `x.deadline d` is the program `x` made to fail
when it misses the deadline: a run that has not ended after `d` stops, a segment that diverges and
a stack overflow are `.illegal`. A run whose depth ran out before `d` stops stays without a result:
such a depth says nothing about `x`.

So the total statement about a call is the triple the framework has, of `x.deadline d`:

  `CTriple P (x.deadline d) Q`: from `P`, whatever the other threads do at the stops and whatever
  the oracle answers, `x` ends within `d` stops, and with `Q`.

What it says, and what not:

* `d` counts the stops of the call itself. The steps of the other threads are not counted or bounded:
  at a stop the call goes on in every memory in which its thread still owns the part it held there
  (`CTriple.Run`). So a resource in `P` is one that no other thread takes during the call: an
  allocator's `I.own` is the caller's from the call to the return.
* That a thread at a stop is resumed at all is the scheduler's business (`ZigLean/Conc/Fair.lean`).
* It is a triple, so it says nothing from a `P` that no memory holds: a claim has its witness
  (`docs/claim-strength.md`). Where a memory holds `P`, a call that never returns, diverges in a
  segment or overflows the stack is refuted (`CTriple.no_deadline`, `tests/roadmap/sep-full/DeadlineCX.lean`).

* `CTriple.of_deadline`: it gives the partial statement.
* `CTriple.deadline_solo`: a sequential caller's reading at every depth `n ≥ d` is an
  `FTotalTriple`.
* Rules: `deadline_step` (a memory step is a *total* thread triple), `deadline_stop` (a stop takes one
  of the `d`), `deadline_call` (a callee's deadline and the rest's add up), `deadline_loop`.

`x.alone` is `x` with the answer `0` of the oracle at each stop: what a caller that no thread
interrupts sees (`soloRun_alone`). A retry loop around a weak `cmpxchg` has a deadline only so.
-/

namespace Zig

open Sched FAssn

variable {Tgt α β γ : Type}

/-! ## The programs -/

/-- The run `t`, made to fail unless it ends within `d` more stops (module doc). -/
def CoN.deadline : {n : Nat} → Nat → CoN Tgt α n → CoN Tgt α n
  | n, d, .leaf none => if n = 0 ∧ 0 < d then .leaf none else .leaf (some (.error .illegal))
  | _, _, .leaf (some (.ok a)) => .leaf (some (.ok a))
  | _, _, .leaf (some (.error e)) =>
    .leaf (some (.error (if e = .stackOverflow then .illegal else e)))
  | _, 0, .sync _ _ _ => .leaf (some (.error .illegal))
  | _, d + 1, .sync op m k => .sync op m fun r m' => (k r m').deadline d

/-- **`x` with the deadline of `d` stops** (module doc). -/
def ConcM.deadline (d : Nat) (x : ConcM Tgt α) : ConcM Tgt α := fun n m => (x n m).deadline d

theorem ConcM.deadline_pure (d : Nat) (a : α) :
    (pure a : ConcM Tgt α).deadline d = pure a := by
  funext n m
  show CoN.deadline d (.leaf (some (.ok (a, m)))) = .leaf (some (.ok (a, m)))
  simp only [CoN.deadline]

/-- The run `t` with the in-thread answer at each stop that one thread answers itself. -/
def CoN.alone : {n : Nat} → CoN Tgt α n → CoN Tgt α n
  | _, .leaf r => .leaf r
  | _, .sync op m k => .sync op m fun r m' => (k ((soloResp op).getD r) m').alone

/-- **`x` with the oracle's answer `0`** at each stop (module doc). -/
def ConcM.alone (x : ConcM Tgt α) : ConcM Tgt α := fun n m => (x n m).alone

/-! ## Runs with a deadline -/

section Run

variable {Q Q' : α → FAssn}

theorem CTriple.Run.deadline_none {n d : Nat} {m₀ : Mem} {r₀ rF : Res} :
    Run Q m₀ r₀ rF ((.leaf none : CoN Tgt (α × Mem) n).deadline d) ↔ n = 0 ∧ 0 < d := by
  simp only [CoN.deadline]
  split
  · exact ⟨fun _ => ‹_›, fun _ => Run.out⟩
  · exact ⟨fun h => (nomatch Run.error_iff.mp h), fun h => absurd h ‹_›⟩

theorem CTriple.Run.deadline_error {n d : Nat} {m₀ : Mem} {r₀ rF : Res} {e : Error} :
    ¬ Run Q m₀ r₀ rF ((.leaf (some (.error e)) : CoN Tgt (α × Mem) n).deadline d) := by
  intro h
  simp only [CoN.deadline] at h
  have := Run.error_iff.mp h
  split at this
  · cases this
  · exact ‹¬ _› this

/-- A stop within a deadline takes one of its stops. -/
theorem CTriple.Run.deadline_sync {n d : Nat} {m₀ m₁ : Mem} {r₀ rF : Res} {op : SyncOp Tgt}
    {k : op.Resp → Mem → CoN Tgt (α × Mem) n}
    (h : Run Q m₀ r₀ rF ((CoN.sync op m₁ k).deadline d)) :
    ∃ d', d = d' + 1 ∧ Run Q m₀ r₀ rF (.sync op m₁ fun r m' => (k r m').deadline d') := by
  cases d with
  | zero =>
    simp only [CoN.deadline] at h
    exact nomatch Run.error_iff.mp h
  | succ d => exact ⟨d, rfl, by simpa only [CoN.deadline] using h⟩

/-- A run that keeps a deadline is one without it. -/
theorem CTriple.Run.of_deadline : ∀ {n} (t : CoN Tgt (α × Mem) n) {d : Nat} {m₀ : Mem}
    {r₀ rF : Res}, Run Q m₀ r₀ rF (t.deadline d) → Run Q m₀ r₀ rF t
  | _, .leaf none, _, _, _, _, _ => Run.out
  | _, .leaf (some (.error _)), _, _, _, _, h => absurd h Run.deadline_error
  | _, .leaf (some (.ok (_, _))), _, _, _, _, h => by simpa only [CoN.deadline] using h
  | _, .sync _ _ k, _, _, _, _, h => by
    obtain ⟨d, rfl, h⟩ := Run.deadline_sync h
    obtain ⟨hs, r', hh, hc, ho, hst, hk⟩ := Run.sync_iff.mp h
    exact Run.sync_iff.mpr ⟨hs, r', hh, hc, ho, hst, fun m₂ rF₂ e hh₂ hc₂ ho₂ ρ hρ hm =>
      Run.of_deadline (k ρ m₂) (hk m₂ rF₂ e hh₂ hc₂ ho₂ ρ hρ hm)⟩

/-- A later deadline is kept too. -/
theorem CTriple.Run.deadline_mono : ∀ {n} (t : CoN Tgt (α × Mem) n) {d d' : Nat} {m₀ : Mem}
    {r₀ rF : Res}, d ≤ d' → Run Q m₀ r₀ rF (t.deadline d) → Run Q m₀ r₀ rF (t.deadline d')
  | _, .leaf none, _, _, _, _, _, hd, h =>
    Run.deadline_none.mpr ((Run.deadline_none.mp h).imp_right (Nat.lt_of_lt_of_le · hd))
  | _, .leaf (some (.error _)), _, _, _, _, _, _, h => absurd h Run.deadline_error
  | _, .leaf (some (.ok (_, _))), _, _, _, _, _, _, h => by simpa only [CoN.deadline] using h
  | _, .sync _ _ k, _, d', _, _, _, hd, h => by
    obtain ⟨d, rfl, h⟩ := Run.deadline_sync h
    obtain ⟨d', rfl⟩ : ∃ e, d' = e + 1 := ⟨d' - 1, by omega⟩
    simp only [CoN.deadline]
    obtain ⟨hs, r', hh, hc, ho, hst, hk⟩ := Run.sync_iff.mp h
    exact Run.sync_iff.mpr ⟨hs, r', hh, hc, ho, hst, fun m₂ rF₂ e hh₂ hc₂ ho₂ ρ hρ hm =>
      Run.deadline_mono (k ρ m₂) (by omega) (hk m₂ rF₂ e hh₂ hc₂ ho₂ ρ hρ hm)⟩

/-- **Deadlines add up**: a run that keeps `d₁`, then a rest that keeps `d₂`. The stops are counted,
so the depth that is left for the rest is known: with "ends at every depth `≥ d₁`" in place of
"ends within `d₁` stops" this fails (`tests/roadmap/sep-full/DeadlineCX.lean`, `greedy_bind`). -/
theorem CTriple.Run.deadline_bind {S : β → FAssn} {F : α × Mem → (k : Nat) → CoN Tgt (β × Mem) k}
    {d₂ : Nat} : ∀ {n} (t : CoN Tgt (α × Mem) n) {d₁ : Nat} {m₀ : Mem} {r₀ rF : Res},
    Holds m₀ r₀ rF → Run Q m₀ r₀ rF (t.deadline d₁) →
    (∀ v m' k r' rF', Holds m' r' rF' → Q v r' → m'.FConc → m'.OwnsRes m'.current r' →
      Run S m' r' rF' ((F (v, m') k).deadline d₂)) →
    Run S m₀ r₀ rF ((t.bind F).deadline (d₁ + d₂))
  | _, .leaf none, _, _, _, _, _, h, _ =>
    Run.deadline_none.mpr ((Run.deadline_none.mp h).imp_right (Nat.lt_of_lt_of_le · (Nat.le_add_right _ _)))
  | _, .leaf (some (.error _)), _, _, _, _, _, h, _ => absurd h Run.deadline_error
  | n, .leaf (some (.ok (v, m'))), d₁, _, _, _, hh₀, h, hf => by
    obtain ⟨r', hh, hq, hc, ho, hst⟩ := Run.ok_iff.mp (by simpa only [CoN.deadline] using h)
    exact Run.deadline_mono (F (v, m') n) (Nat.le_add_left _ _)
      (Run.prefix hh₀ hh hst (hf v m' n r' _ hh hq hc ho))
  | _, .sync _ _ k, _, _, _, _, _, h, hf => by
    obtain ⟨d, rfl, h⟩ := Run.deadline_sync h
    rw [show d + 1 + d₂ = d + d₂ + 1 by omega]
    simp only [CoN.bind, CoN.deadline]
    obtain ⟨hs, r', hh, hc, ho, hst, hk⟩ := Run.sync_iff.mp h
    exact Run.sync_iff.mpr ⟨hs, r', hh, hc, ho, hst, fun m₂ rF₂ e hh₂ hc₂ ho₂ ρ hρ hm =>
      Run.deadline_bind (k ρ m₂) hh₂ (hk m₂ rF₂ e hh₂ hc₂ ho₂ ρ hρ hm) hf⟩

/-- **A run that keeps its deadline ends**, read in the caller's thread, at a depth that reaches it. -/
theorem CTriple.Run.deadline_ends : ∀ {n} (t : CoN Tgt (α × Mem) n) {d : Nat} {m₀ : Mem}
    {r₀ rF : Res}, d ≤ n → Run Q m₀ r₀ rF (t.deadline d) → ∃ v, soloTree t = some (.ok v)
  | _, .leaf none, _, _, _, _, hd, h => by have := Run.deadline_none.mp h; omega
  | _, .leaf (some (.error _)), _, _, _, _, _, h => absurd h Run.deadline_error
  | _, .leaf (some (.ok v)), _, _, _, _, _, _ => ⟨v, rfl⟩
  | _, .sync op m₁ k, _, _, _, rF, hd, h => by
    obtain ⟨d, rfl, h⟩ := Run.deadline_sync h
    obtain ⟨hs, r', hh, hc, ho, -, hk⟩ := Run.sync_iff.mp h
    obtain ⟨ρ, hρ, hans⟩ := soloResp_of_solo hs
    rw [soloTree_some hρ]
    exact Run.deadline_ends (k ρ m₁) (by omega) (hk m₁ rF rfl hh hc ho ρ (hans m₁) (.inl hρ))

end Run

/-! ## The triples -/

namespace CTriple

variable {P : FAssn} {Q : α → FAssn} {S : β → FAssn} {x : ConcM Tgt α} {f : α → ConcM Tgt β}
  {d d₁ d₂ : Nat}

/-- A call that keeps a deadline is partially correct. -/
theorem of_deadline (h : CTriple P (x.deadline d) Q) : CTriple P x Q :=
  fun n m r rF hh hp hc ho => Run.of_deadline (x n m) (h n m r rF hh hp hc ho)

theorem deadline_mono (h : CTriple P (x.deadline d₁) Q) (hd : d₁ ≤ d₂) :
    CTriple P (x.deadline d₂) Q :=
  fun n m r rF hh hp hc ho => Run.deadline_mono (x n m) hd (h n m r rF hh hp hc ho)

/-- **A sequential caller's reading is totally correct** at every depth that reaches the deadline. -/
theorem deadline_solo (h : CTriple P (x.deadline d) Q) {n : Nat} (hd : d ≤ n) :
    FTotalTriple P (soloRun n x) Q :=
  ⟨h.of_deadline.toSolo n, fun m r rF hh hp hs => by
    obtain ⟨⟨v, m'⟩, e⟩ := Run.deadline_ends (x n m) hd
      (h n m r rF hh hp hs.fconc (.of_owns (hs.1.single.owns _)))
    exact ⟨v, m', e⟩⟩

/-- **A call that never returns keeps no deadline**: from a memory that holds `P`, a call that is
partially correct for the postcondition `False` meets no total statement. -/
theorem no_deadline {m : Mem} {r rF : Res} {Q' : α → FAssn} (h : CTriple P x (fun _ => ⟪False⟫))
    (hh : Holds m r rF) (hp : P r) (hs : m.FSeq) : ¬ CTriple P (x.deadline d) Q' := fun ht => by
  obtain ⟨v, m', e⟩ := (ht.deadline_solo (Nat.le_refl d)).2 m r rF hh hp hs
  have h := h.toSolo d m r rF hh hp hs
  rw [e] at h
  obtain ⟨_, -, hf, -⟩ := h
  exact hf.1

/-- **The same call in the calling thread**, while other threads run. -/
theorem deadline_soloThread (h : CTriple P (x.deadline d) Q) {n : Nat} (hd : d ≤ n) :
    FTTotalTriple P (soloRun n x) Q :=
  ⟨h.of_deadline.toSoloThread n, fun m r rF hh hp hc ho => by
    obtain ⟨⟨v, m'⟩, e⟩ := Run.deadline_ends (x n m) hd (h n m r rF hh hp hc ho)
    exact ⟨v, m', e⟩⟩

/-- **A callee with its own deadline.** -/
theorem deadline_call (hx : CTriple P (x.deadline d₁) Q)
    (hf : ∀ a, CTriple (Q a) ((f a).deadline d₂) S) :
    CTriple P ((x >>= f).deadline (d₁ + d₂)) S :=
  fun n m r rF hh hp hc ho => Run.deadline_bind (x n m) hh (hx n m r rF hh hp hc ho)
    fun a m' k r' rF' hh' hq hc' ho' => hf a k m' r' rF' hh' hq hc' ho'

/-- **A memory step** is a total thread triple: it returns, so no stop is taken and none is hidden. -/
theorem deadline_liftMem {c : MemM α} (h : FTTotalTriple P c Q) :
    CTriple P ((ConcM.liftMem c : ConcM Tgt α).deadline 0) Q := by
  intro n m r rF hh hp hc ho
  obtain ⟨v, m', e⟩ := h.2 m r rF hh hp hc ho
  have h1 := Run.liftMem (Tgt := Tgt) (n := n) (h.1 m r rF hh hp hc ho)
  have e' : (ConcM.liftMem c : ConcM Tgt α) n m = .leaf (some (.ok (v, m'))) := congrArg CoN.leaf e
  rw [e'] at h1
  show Run Q m r rF (((ConcM.liftMem c : ConcM Tgt α) n m).deadline 0)
  rw [e']
  simpa only [CoN.deadline] using h1

theorem deadline_step {c : MemM α} (h : FTTotalTriple P c Q)
    (hf : ∀ a, CTriple (Q a) ((f a).deadline d) S) :
    CTriple P ((ConcM.liftMem c >>= f).deadline d) S := by
  simpa only [Nat.zero_add] using deadline_call (deadline_liftMem h) hf

/-- **A stop** that the thread answers itself: one stop, whatever a rule about it says. -/
theorem deadline_sync {op : SyncOp Tgt} {Q : op.Resp → FAssn}
    (h : CTriple P (ConcM.sync op : ConcM Tgt op.Resp) Q) :
    CTriple P ((ConcM.sync op : ConcM Tgt op.Resp).deadline 1) Q := by
  intro n m r rF hh hp hc ho
  cases n with
  | zero => exact Run.deadline_none.mpr ⟨rfl, Nat.one_pos⟩
  | succ n =>
    have h1 := h (n + 1) m r rF hh hp hc ho
    simpa only [ConcM.deadline, ConcM.sync, CoN.deadline] using h1

theorem deadline_stop {op : SyncOp Tgt} {Q : op.Resp → FAssn} {f : op.Resp → ConcM Tgt β}
    (h : CTriple P (ConcM.sync op : ConcM Tgt op.Resp) Q)
    (hf : ∀ a, CTriple (Q a) ((f a).deadline d) S) :
    CTriple P (((ConcM.sync op : ConcM Tgt op.Resp) >>= f).deadline (d + 1)) S := by
  rw [Nat.add_comm]; exact deadline_call (deadline_sync h) hf

/-- **A loop with a measure**: from `inv s n`, one run of the body keeps the deadline `b` and repeats
with `inv s' n'` for some `n' < n`, or exits with `post`. -/
theorem deadline_loop {σ ε : Type} {body : CM Tgt σ ε} {again : ε → Bool} {b : Nat}
    (inv : σ → Nat → FAssn) (post : ε × σ → FAssn)
    (step : ∀ s n, CTriple (inv s n) ((body.run s).deadline b) (floopNext again inv post n)) :
    ∀ s n, CTriple (inv s n) (((Zig.loop body again).run s).deadline (b * (n + 1))) post := by
  intro s n
  induction n using Nat.strongRecOn generalizing s with
  | _ n ih =>
  have e : (Zig.loop body again).run s = body.run s >>= fun r =>
      if again r.1 then (Zig.loop body again).run r.2 else pure r := by
    conv => lhs; rw [Zig.loop]
    rw [StateT.run_bind]
    congr 1; funext r; obtain ⟨e, s'⟩ := r
    cases again e <;> rfl
  rw [e, Nat.mul_succ, Nat.add_comm]
  refine deadline_call (step s n) fun ⟨e, s'⟩ => ?_
  cases h : again e
  · simp only [floopNext, h, Bool.false_eq_true, ↓reduceIte]
    rw [ConcM.deadline_pure]; exact ret (Q := post) (e, s')
  · simp only [floopNext, h, ↓reduceIte]
    exact ex fun n' => lift fun hlt => (ih n' hlt s').deadline_mono (Nat.mul_le_mul_left b hlt)

/-- **A loop with an invariant and a measure on the locals**: one run of the body from `I s` keeps
the deadline `b` and repeats with `I s'` and `μ s' < μ s`, or exits with `post`. -/
theorem deadline_loop_measure {σ ε : Type} {body : CM Tgt σ ε} {again : ε → Bool} {b : Nat}
    (inv : σ → FAssn) (μ : σ → Nat) (post : ε × σ → FAssn)
    (step : ∀ s, CTriple (inv s) ((body.run s).deadline b)
      (fun r => if again r.1 then ⟪μ r.2 < μ s⟫ ⋆ inv r.2 else post r)) (s : σ) :
    CTriple (inv s) (((Zig.loop body again).run s).deadline (b * (μ s + 1))) post := by
  refine (deadline_loop (again := again) (fun s n => ⟪n = μ s⟫ ⋆ inv s) post (fun s n => ?_) s
    (μ s)).pre fun _ hr => sep_lift.mpr ⟨rfl, hr⟩
  refine lift fun hn => (step s).post fun ⟨e, s'⟩ x hx => ?_
  cases ha : again e
  · simp only [ha, Bool.false_eq_true, ↓reduceIte] at hx; exact floopNext_exit ha hx
  · simp only [ha, ↓reduceIte] at hx
    obtain ⟨hlt, hi⟩ := sep_lift.mp hx
    exact floopNext_repeat ha (n' := μ s') (by omega) (sep_lift.mpr ⟨rfl, hi⟩)

end CTriple

/-! ## Alone -/

theorem CoN.soloTree_alone : ∀ {n : Nat} (t : CoN Tgt (α × Mem) n), soloTree t.alone = soloTree t
  | _, .leaf _ => rfl
  | _, .sync op m k => by
    cases h : soloResp op with
    | none => simp only [CoN.alone, soloTree, h]
    | some ρ =>
      simp only [CoN.alone]
      rw [soloTree_some h, soloTree_some h, h]
      exact CoN.soloTree_alone (k ρ m)

/-- A caller that no thread interrupts sees `x.alone`. -/
theorem soloRun_alone (n : Nat) (x : ConcM Tgt α) : soloRun n x.alone = soloRun n x := by
  funext m
  exact congrArg ExceptT.mk (CoN.soloTree_alone (x n m))

theorem CoN.alone_bind : ∀ {n : Nat} (t : CoN Tgt α n) (f : α → (k : Nat) → CoN Tgt β k),
    (t.bind f).alone = t.alone.bind fun a k => (f a k).alone
  | _, .leaf none, _ => rfl
  | _, .leaf (some (.error _)), _ => rfl
  | _, .leaf (some (.ok _)), _ => rfl
  | _, .sync op m k, f => by
    simp only [CoN.bind, CoN.alone]
    congr 1; funext r m'
    exact CoN.alone_bind (k _ m') f

theorem ConcM.alone_bind (x : ConcM Tgt α) (f : α → ConcM Tgt β) :
    (x >>= f).alone = x.alone >>= fun a => (f a).alone :=
  funext fun n => funext fun m => CoN.alone_bind (x n m) _

theorem ConcM.alone_liftMem (c : MemM α) : (ConcM.liftMem c : ConcM Tgt α).alone = ConcM.liftMem c :=
  rfl

theorem ConcM.alone_pure (a : α) : (pure a : ConcM Tgt α).alone = pure a := rfl

/-- An oracle's choice, alone, is `0`. -/
theorem ConcM.alone_pick (count : Mem → Nat) :
    (ConcM.sync (.pick count) : ConcM Tgt Nat).alone =
      (ConcM.sync (.pick count) : ConcM Tgt Nat) >>= fun _ => pure (0 : Nat) := by
  funext n m
  cases n <;> rfl

/-- **The total statement for a caller that no thread interrupts.** -/
theorem CTriple.alone_solo {P : FAssn} {Q : α → FAssn} {x : ConcM Tgt α} {d n : Nat}
    (h : CTriple P (x.alone.deadline d) Q) (hd : d ≤ n) : FTotalTriple P (soloRun n x) Q :=
  soloRun_alone n x ▸ h.deadline_solo hd

end Zig
