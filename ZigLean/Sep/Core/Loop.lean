import ZigLean.Sep.Core.Logic

/-!
# Loops in the full-state logic (`docs/proof-automation.md#loops`, library `Core/Loop`)

A generated loop is `Zig.loop body again` over the function's locals (`MM σ ε`). One obligation
proves it: from the invariant `inv s n`, one run of the body either repeats with the invariant at a
smaller ghost measure `n' < n`, or exits with `post` (`floopNext`). The measure lives in the
invariant, so it can count what the locals alone do not give (the rest of a list, the free slots
of a buffer); a measure on the locals is `FTotalTriple.loop_measure`.

* `FLogic.loop_ghost`, `loop_ghost_ex`, `loop_measure`: every logic of a sequential program (`L : FLogic`, a
  variable too), by strong induction on the measure. `FTotalTriple.loop_ghost` and its siblings are total
  correctness.
* `FTotalTriple.loop_dispatch`: a dispatch loop (labelled `switch`, `continue :sw`): the invariant
  indexed by the selector's state, the measure `B * data + rank` (lexicographic for ranks below `B`).
* `FTriple.loop`: partial correctness without a measure, by fixpoint induction
  (`FTriple.admissible`, `FTriple.admissible_run`).
* `FTriple.admissible_fun` is the same for the members of a recursive group (`partial_fixpoint`):
  the partial recursion rule.
* `FTotalTriple.rec_group_wf` proves a whole recursive group from its contracts at smaller
  measures; `rec_group` specializes it to the natural measures used by the loop rules.

The same rules for a thread's step (`FTTriple`, `FTTotalTriple`) are in `Thread/ThreadLoop.lean`.
Each is a rule, not a template or tactic (docs/proof-framework.md): it takes the body's step as a
triple, which a client proves with `fsym`, and never mentions the frame. They replace the legacy
`ZigLean/Sep/Loop.lean` and its loop templates (deleted).
-/

namespace Zig

open FAssn Lean.Order

variable {α σ ε : Type}

/-! ## Unfolding a loop -/

theorem loop_run (body : MM σ ε) (again : ε → Bool) (s : σ) :
    (Zig.loop body again).run s = body.run s >>= fun r =>
      if again r.1 then (Zig.loop body again).run r.2 else pure r := by
  conv => lhs; rw [Zig.loop]
  rw [StateT.run_bind]
  congr 1; funext r; obtain ⟨e, s'⟩ := r
  cases again e <;> rfl

/-! ## Partial correctness: fixpoint induction -/

/-- `FTriple P · Q` is admissible: a property of a program's run that holds when it has no
result is kept by least upper bounds (fixpoint induction, `partial_fixpoint`). -/
theorem FTriple.admissible {P : FAssn} {Q : α → FAssn} :
    Lean.Order.admissible (fun c : MemM α => FTriple P c Q) :=
  admissible_pi_apply (β := fun _ : Mem => Result (α × Mem))
    (fun m o => ∀ r rF, Holds m r rF → P r → m.FSeq →
      match o.run with
      | none => True
      | some (.error e) => e = .stackOverflow
      | some (.ok (v, m')) => ∃ r', Holds m' r' rF ∧ Q v r' ∧ m'.FSeq)
    fun _ => by
      change Lean.Order.admissible fun x : FlatOrder none => _
      exact admissible_flatOrder _ fun _ _ _ _ _ => trivial

/-- The same over functions of the locals (`MM`, the body monad of a generated function). -/
theorem FTriple.admissible_run {P : σ → FAssn} {Q : σ → ε × σ → FAssn} :
    Lean.Order.admissible (fun x : MM σ ε => ∀ s, FTriple (P s) (x.run s) (Q s)) :=
  admissible_pi_apply (β := fun _ => MemM (ε × σ)) (fun s x => FTriple (P s) x (Q s))
    fun _ => FTriple.admissible

/-- The same for a function of arguments (a member of a `partial_fixpoint` group): the
recursion rule of partial correctness. -/
theorem FTriple.admissible_fun {A : Type} {P : A → FAssn} {Q : A → α → FAssn} :
    Lean.Order.admissible (fun f : A → MemM α => ∀ a, FTriple (P a) (f a) (Q a)) :=
  admissible_pi_apply (β := fun _ => MemM α) (fun a x => FTriple (P a) x (Q a))
    fun _ => FTriple.admissible

/-! ## Total correctness of a recursive group -/

/-- **A recursive group, with a well-founded measure.** `A` is the type of invocations of the
whole group: a tagged union of the members' arguments, including any logical parameters of
their contracts. The result type may depend on the invocation, so members can have different
argument and result types. Each member's step proves its actual program from contracts for
every strictly smaller invocation; for a generated `partial_fixpoint` member, the step uses its
unfold equation and is walked by `fsym`.

The induction hypothesis is a total triple, with the callee's own precondition and
postcondition. It supplies neither an arbitrary recursive result nor stack room. In particular,
generated memory-backed recursion keeps `enterFrame` and `leaveFrame` in its step; its contract
must own the `cur` and `sp` tokens needed by the existing frame rules. Logical parameters in
`A` let a recursive call instantiate that same contract at the increased stack depth. -/
theorem FTotalTriple.rec_group_wf {A M : Type} {B : A → Type}
    (f : (a : A) → MemM (B a)) (P : A → FAssn) (Q : (a : A) → B a → FAssn)
    (μ : A → M) {r : M → M → Prop} (wf : WellFounded r)
    (step : ∀ a, (∀ b, r (μ b) (μ a) → FTotalTriple (P b) (f b) (Q b)) →
      FTotalTriple (P a) (f a) (Q a)) :
    ∀ a, FTotalTriple (P a) (f a) (Q a) :=
  fun a => (InvImage.wf μ wf).induction a step

/-- **A recursive group, with a natural measure.** This is `rec_group_wf` with the same measure
order as `loop_measure` and `loop_ghost`: each recursive call leaves the strict-decrease
obligation `μ callee < μ caller`, which `fsym_arith` can discharge or leave visible. -/
theorem FTotalTriple.rec_group {A : Type} {B : A → Type}
    (f : (a : A) → MemM (B a)) (P : A → FAssn) (Q : (a : A) → B a → FAssn)
    (μ : A → Nat)
    (step : ∀ a, (∀ b, μ b < μ a → FTotalTriple (P b) (f b) (Q b)) →
      FTotalTriple (P a) (f a) (Q a)) :
    ∀ a, FTotalTriple (P a) (f a) (Q a) :=
  FTotalTriple.rec_group_wf f P Q μ Nat.lt_wfRel.wf step

/-- **A loop with an invariant** (partial correctness): if one run of the body from the invariant
returns to it when it repeats and establishes `post` when it exits, the loop does. No measure: a
loop that never exits has no result, which partial correctness allows. -/
theorem FTriple.loop {body : MM σ ε} {again : ε → Bool} (inv : σ → FAssn) (post : ε × σ → FAssn)
    (step : ∀ s, FTriple (inv s) (body.run s) (fun r => if again r.1 then inv r.2 else post r)) :
    ∀ s, FTriple (inv s) ((Zig.loop body again).run s) post := by
  refine Zig.loop.fixpoint_induct body again (fun l => ∀ s, FTriple (inv s) (l.run s) post)
    FTriple.admissible_run ?_
  intro l hl s
  rw [StateT.run_bind]
  refine FTriple.bind (step s) fun ⟨e, s'⟩ => ?_
  cases h : again e
  · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
    exact FTriple.ret' _ fun _ x => x
  · simp only [↓reduceIte]
    exact hl s'

/-! ## Total correctness: a ghost measure -/

/-- The assertion after one body run: repeat with the invariant at a smaller measure, or exit. -/
def floopNext (again : ε → Bool) (inv : σ → Nat → FAssn) (post : ε × σ → FAssn) (n : Nat)
    (r : ε × σ) : FAssn :=
  if again r.1 then FAssn.ex fun n' => ⟪n' < n⟫ ⋆ inv r.2 n' else post r

theorem floopNext_repeat {again : ε → Bool} {inv : σ → Nat → FAssn} {post : ε × σ → FAssn}
    {n n' : Nat} {e : ε} {s : σ} {r : Res} (ha : again e = true) (hlt : n' < n) (hi : inv s n' r) :
    floopNext again inv post n (e, s) r := by
  simp only [floopNext, ha, ↓reduceIte]
  exact ⟨n', sep_lift.mpr ⟨hlt, hi⟩⟩

theorem floopNext_exit {again : ε → Bool} {inv : σ → Nat → FAssn} {post : ε × σ → FAssn}
    {n : Nat} {e : ε} {s : σ} {r : Res} (ha : again e = false) (hp : post (e, s) r) :
    floopNext again inv post n (e, s) r := by
  simpa only [floopNext, ha, Bool.false_eq_true, ↓reduceIte] using hp

/-- A measure on the locals is the ghost measure `n = μ s` (the step of every loop rule with a measure). -/
theorem floopNext_measure {again : ε → Bool} {I : σ → FAssn} {μ : σ → Nat} {post : ε × σ → FAssn}
    {s : σ} {n : Nat} (hn : n = μ s) (x : ε × σ) (r : Res)
    (h : (if again x.1 then ⟪μ x.2 < μ s⟫ ⋆ I x.2 else post x) r) :
    floopNext again (fun s n => ⟪n = μ s⟫ ⋆ I s) post n x r := by
  obtain ⟨e, s'⟩ := x
  cases ha : again e
  · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; exact floopNext_exit ha h
  · simp only [ha, ↓reduceIte] at h
    obtain ⟨hlt, hi⟩ := sep_lift.mp h
    exact floopNext_repeat ha (n' := μ s') (by omega) (sep_lift.mpr ⟨rfl, hi⟩)

/-- **A loop with an invariant and a ghost measure, in every logic**: one run of the body from
`inv s n` repeats with `inv s' n'` for some `n' < n`, or exits with `post`. The measure makes the number of
runs finite, so the rule needs nothing but the fields of the logic (`FLogic`: `bind`, `ex`, `lift` and
the rule of `pure`), no property of `L`: a proof over a variable `L : FLogic` has it too. -/
theorem FLogic.loop_ghost (L : FLogic) {body : MM σ ε} {again : ε → Bool} (inv : σ → Nat → FAssn)
    (post : ε × σ → FAssn)
    (step : ∀ s n, L.T (inv s n) (body.run s) (floopNext again inv post n)) (s : σ) (n : Nat) :
    L.T (inv s n) ((Zig.loop body again).run s) post := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    rw [loop_run]
    refine L.bind (step s n) fun ⟨e, s'⟩ => ?_
    cases h : again e
    · simp only [floopNext, h, Bool.false_eq_true, ↓reduceIte]
      exact L.ret _
    · simp only [floopNext, h, ↓reduceIte]
      exact L.ex fun n' => L.lift fun hlt => ih n' hlt s'

/-- The loop from the invariant at some measure. -/
theorem FLogic.loop_ghost_ex (L : FLogic) {body : MM σ ε} {again : ε → Bool} (inv : σ → Nat → FAssn)
    (post : ε × σ → FAssn)
    (step : ∀ s n, L.T (inv s n) (body.run s) (floopNext again inv post n)) (s : σ) :
    L.T (FAssn.ex (inv s)) ((Zig.loop body again).run s) post :=
  L.ex fun n => L.loop_ghost inv post step s n

/-- **A loop with an invariant and a measure on the locals, in every logic**: one run of the
body from `I s` repeats with `I s'` and `μ s' < μ s`, or exits with `post`. -/
theorem FLogic.loop_measure (L : FLogic) {body : MM σ ε} {again : ε → Bool} (I : σ → FAssn)
    (μ : σ → Nat) (post : ε × σ → FAssn)
    (step : ∀ s, L.T (I s) (body.run s)
      (fun r => if again r.1 then ⟪μ r.2 < μ s⟫ ⋆ I r.2 else post r)) (s : σ) :
    L.T (I s) ((Zig.loop body again).run s) post :=
  L.pre (L.loop_ghost (again := again) (fun s n => ⟪n = μ s⟫ ⋆ I s) post
    (fun s _ => L.lift fun hn => L.post (step s) (floopNext_measure hn)) s (μ s))
    fun _ hr => sep_lift.mpr ⟨rfl, hr⟩

/-- `FLogic.loop_ghost` for total correctness. -/
theorem FTotalTriple.loop_ghost {body : MM σ ε} {again : ε → Bool} (inv : σ → Nat → FAssn)
    (post : ε × σ → FAssn)
    (step : ∀ s n, FTotalTriple (inv s n) (body.run s) (floopNext again inv post n)) :
    ∀ s n, FTotalTriple (inv s n) ((Zig.loop body again).run s) post :=
  FLogic.total.loop_ghost inv post step

/-- `FLogic.loop_ghost_ex` for total correctness. -/
theorem FTotalTriple.loop_ghost_ex {body : MM σ ε} {again : ε → Bool} (inv : σ → Nat → FAssn)
    (post : ε × σ → FAssn)
    (step : ∀ s n, FTotalTriple (inv s n) (body.run s) (floopNext again inv post n)) (s : σ) :
    FTotalTriple (FAssn.ex (inv s)) ((Zig.loop body again).run s) post :=
  FLogic.total.loop_ghost_ex inv post step s

/-- `FLogic.loop_measure` for total correctness. -/
theorem FTotalTriple.loop_measure {body : MM σ ε} {again : ε → Bool} (I : σ → FAssn) (μ : σ → Nat)
    (post : ε × σ → FAssn)
    (step : ∀ s, FTotalTriple (I s) (body.run s)
      (fun r => if again r.1 then ⟪μ r.2 < μ s⟫ ⋆ I r.2 else post r)) :
    ∀ s, FTotalTriple (I s) ((Zig.loop body again).run s) post :=
  FLogic.total.loop_measure I μ post step

/-! ## Loops of pure functions

A pure generated function (`Zig.Result`) runs its loops over `Zig.M σ ε`, which has no memory. A
caller that inlines it runs such a loop lifted into memory, `StateT.lift ((Zig.loop body again).run
s)`. These rules are the loop rules of that command, with the same invariant, measure and exit post
as the memory loop's: the invariant is an assertion (the memory does not change, so whatever it
holds stays in place), and the step is one lifted run of the body. -/

/-- One iteration of a pure loop, lifted: the lifted run of the body, then `l` or the exit. -/
theorem lift_loop_step (body l : M σ ε) (again : ε → Bool) (s : σ) :
    (StateT.lift ((body >>= fun e => if again e then l else pure e).run s) : MemM (ε × σ)) =
      StateT.lift (body.run s) >>= fun r =>
        if again r.1 then StateT.lift (l.run r.2) else pure r := by
  rw [StateT.run_bind]
  funext m
  show ((body.run s >>= _) >>= fun a => pure (a, m)) =
    ((body.run s >>= fun a => pure (a, m)) >>= _)
  simp only [bind_assoc, pure_bind]
  congr 1; funext ⟨e, s'⟩
  cases again e <;> rfl

/-- The lifted loop: one lifted run of the body, then the lifted loop again or the exit. -/
theorem lift_loop_run (body : M σ ε) (again : ε → Bool) (s : σ) :
    (StateT.lift ((Zig.loop body again).run s) : MemM (ε × σ)) =
      StateT.lift (body.run s) >>= fun r =>
        if again r.1 then StateT.lift ((Zig.loop body again).run r.2) else pure r := by
  conv => lhs; rw [Zig.loop]
  exact lift_loop_step body _ again s

/-- `FTriple P · Q` of a lifted pure program is admissible: a program with no result is no run. -/
theorem FTriple.admissible_lift {P : FAssn} {Q : α → FAssn} :
    Lean.Order.admissible (fun x : Result α => FTriple P (StateT.lift x : MemM α) Q) := by
  change Lean.Order.admissible fun x : FlatOrder none => _
  refine admissible_flatOrder _ fun m r rF hh hp hs => ?_
  trivial

/-- The same over functions of the locals (a pure loop's body). -/
theorem FTriple.admissible_lift_run {P : σ → FAssn} {Q : σ → ε × σ → FAssn} :
    Lean.Order.admissible
      (fun x : M σ ε => ∀ s, FTriple (P s) (StateT.lift (x.run s) : MemM (ε × σ)) (Q s)) :=
  admissible_pi_apply (β := fun _ => Result (ε × σ))
    (fun s x => FTriple (P s) (StateT.lift x : MemM (ε × σ)) (Q s)) fun _ => FTriple.admissible_lift

/-- **A pure function's loop with an invariant** (partial correctness), lifted into memory:
`FTriple.loop` for `StateT.lift ((Zig.loop body again).run s)`. -/
theorem FTriple.liftLoop {body : M σ ε} {again : ε → Bool} (inv : σ → FAssn)
    (post : ε × σ → FAssn)
    (step : ∀ s, FTriple (inv s) (StateT.lift (body.run s) : MemM (ε × σ))
      (fun r => if again r.1 then inv r.2 else post r)) :
    ∀ s, FTriple (inv s) (StateT.lift ((Zig.loop body again).run s) : MemM (ε × σ)) post := by
  refine Zig.loop.fixpoint_induct body again
    (fun l => ∀ s, FTriple (inv s) (StateT.lift (l.run s) : MemM (ε × σ)) post)
    FTriple.admissible_lift_run ?_
  intro l hl s
  rw [lift_loop_step]
  refine FTriple.bind (step s) fun ⟨e, s'⟩ => ?_
  cases h : again e
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact FTriple.ret' _ fun _ x => x
  · simp only [↓reduceIte]
    exact hl s'

/-- **A pure function's loop with an invariant and a ghost measure, in every logic**, lifted
into memory: `FLogic.loop_ghost` for `StateT.lift ((Zig.loop body again).run s)`. -/
theorem FLogic.liftLoop_ghost (L : FLogic) {body : M σ ε} {again : ε → Bool} (inv : σ → Nat → FAssn)
    (post : ε × σ → FAssn)
    (step : ∀ s n, L.T (inv s n) (StateT.lift (body.run s) : MemM (ε × σ))
      (floopNext again inv post n)) (s : σ) (n : Nat) :
    L.T (inv s n) (StateT.lift ((Zig.loop body again).run s) : MemM (ε × σ)) post := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    rw [lift_loop_run]
    refine L.bind (step s n) fun ⟨e, s'⟩ => ?_
    cases h : again e
    · simp only [floopNext, h, Bool.false_eq_true, ↓reduceIte]
      exact L.ret _
    · simp only [floopNext, h, ↓reduceIte]
      exact L.ex fun n' => L.lift fun hlt => ih n' hlt s'

/-- The lifted pure loop from the invariant at some measure. -/
theorem FLogic.liftLoop_ghost_ex (L : FLogic) {body : M σ ε} {again : ε → Bool}
    (inv : σ → Nat → FAssn) (post : ε × σ → FAssn)
    (step : ∀ s n, L.T (inv s n) (StateT.lift (body.run s) : MemM (ε × σ))
      (floopNext again inv post n)) (s : σ) :
    L.T (FAssn.ex (inv s)) (StateT.lift ((Zig.loop body again).run s) : MemM (ε × σ)) post :=
  L.ex fun n => L.liftLoop_ghost inv post step s n

/-- **A pure function's loop with an invariant and a measure on the locals, in every logic**,
lifted into memory: `FLogic.loop_measure` for `StateT.lift ((Zig.loop body again).run s)`. -/
theorem FLogic.liftLoop_measure (L : FLogic) {body : M σ ε} {again : ε → Bool} (I : σ → FAssn)
    (μ : σ → Nat) (post : ε × σ → FAssn)
    (step : ∀ s, L.T (I s) (StateT.lift (body.run s) : MemM (ε × σ))
      (fun r => if again r.1 then ⟪μ r.2 < μ s⟫ ⋆ I r.2 else post r)) (s : σ) :
    L.T (I s) (StateT.lift ((Zig.loop body again).run s) : MemM (ε × σ)) post :=
  L.pre (L.liftLoop_ghost (again := again) (fun s n => ⟪n = μ s⟫ ⋆ I s) post
    (fun s _ => L.lift fun hn => L.post (step s) (floopNext_measure hn)) s (μ s))
    fun _ hr => sep_lift.mpr ⟨rfl, hr⟩

/-- **A dispatch loop** (a labelled `switch` whose prongs `continue :sw`; the selector is the
locals field `dispatchValueN`, read by `sel`), total correctness: the invariant is indexed by the
selector's state, and the measure combines the consumed data and the state's rank as
`B * data + rank`, which is the lexicographic order of (data, rank) when every rank is below `B`.
One run of the body from `inv (sel s) s` repeats with `inv (sel s') s'` at a smaller measure (less
data, or the same data and a lower-ranked state), or exits with `post`. The measure is one
number, so `fsym` decides the step's measure goal by arithmetic. -/
theorem FTotalTriple.loop_dispatch {κ : Type} {body : MM σ ε} {again : ε → Bool} (sel : σ → κ)
    (inv : κ → σ → FAssn) (data : σ → Nat) (rank : κ → Nat) (B : Nat) (post : ε × σ → FAssn)
    (step : ∀ s, FTotalTriple (inv (sel s) s) (body.run s)
      (fun r => if again r.1 then
          ⟪B * data r.2 + rank (sel r.2) < B * data s + rank (sel s)⟫ ⋆ inv (sel r.2) r.2
        else post r)) :
    ∀ s, FTotalTriple (inv (sel s) s) ((Zig.loop body again).run s) post :=
  FTotalTriple.loop_measure (fun s => inv (sel s) s) (fun s => B * data s + rank (sel s)) post step

end Zig
