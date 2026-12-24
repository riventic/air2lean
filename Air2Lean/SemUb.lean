import Air2Lean.SemParts

/-!
# Refinement that admits illegal behaviour before

Three Canon rewrites are neither an equality nor a refinement in `Zig.Result`'s order (`⊑`,
whose bottom is `Sem.stuck`), because the function before the rewrite reaches illegal behaviour
that the function after it does not reach, or reaches later
(docs/architecture-audit/canon-drop-rewrites.md):

* `dropDeadRuntimeLanePtrs` drops an unread item pointer whose index check is `.illegal`;
* `itemReads` folds an item pointer and its `load`, and with the pointer its formation
  (`Zig.ptrProject`: `.illegal` for a base outside its block);
* `sinkPastChecks` moves a pointer formation past safety checks, so a run that is `.illegal`
  at the formation before the rewrite panics at a check after it.

The relation that holds for them is stated here once: `x ≼ y` when, on every frame and memory,
`x` is stuck, `x` is `.illegal`, or `x` and `y` have the same outcome (value, error and memory).
A run before the rewrite that is free of illegal behaviour and is not stuck is the run after
it. It is the usual refinement of undefined behaviour; `⊑` and `=` both imply it.

The module has the relation at the three levels of `Sem` (`UbR` for `Zig.Result`, `UbM` for
`Zig.MemM`, `Ub` for `Sem.SM`) and the rules a body simulation needs: reflexivity,
transitivity, `bind`, `if`, the lifts, a step that is stuck or illegal (`UbM.absorb`), a silent
step that the rewrite drops (`Silent`, `Ub.silent`), and the loop rule (`Ub.loop`), which is not
an instance of the monotonicity of `Zig.loop` because `.illegal` is not the bottom of the order.

A rewrite's theorem is in one of three relations: `=`, `⊑` or `≼`. `Rel` names them, and `RlM`
and `Rl` are the relation at `Zig.MemM` and `Sem.SM` with the rules that all three share, so
that a simulation over the body structure is proved once for the three (`Drop`, `Walk`).

These are statements about `Sem`, not program judgments or premises. A rewrite bound only up to
`≼` is named on a certificate report's `ub-refined-Canon` line instead of its `trusted-Canon`
line (`CanonCertificate.reportLines`): a claim of no illegal behaviour still treats it as trusted.
-/

namespace Air2Lean.Sem

open Zig Lean.Order

/-- The outcome `r` is stuck, is illegal behaviour, or is the outcome `r'`. -/
def UbOut {α : Type} (r r' : Option (Except Zig.Error α)) : Prop :=
  r = none ∨ r = some (.error .illegal) ∨ r = r'

/-- `x ≼ y` for results. -/
def UbR {α : Type} (x y : Result α) : Prop := UbOut x.run y.run

/-- `x ≼ y` for computations over the memory: on every memory. -/
def UbM {α : Type} (x y : MemM α) : Prop := ∀ m, UbR (x.run m) (y.run m)

/-- `x ≼ y` for bodies: on every frame and memory. -/
def Ub {α : Type} (x y : SM α) : Prop := ∀ fr, UbM (x.run fr) (y.run fr)

/-! ## Results that never panic -/

/-- A result that never panics is stuck or a value. -/
theorem result_cases {α : Type} {x : Result α} (h : x.run = none ∨ ∃ a, x.run = some (.ok a)) :
    x = stuck ∨ ∃ a, x = pure a := by
  rcases h with h | ⟨a, h⟩
  · exact .inl (ExceptT.ext h)
  · exact .inr ⟨a, ExceptT.ext h⟩

theorem stuck_bind {α β : Type} (k : α → Result β) : (stuck : Result α) >>= k = stuck := rfl

theorem lift_pure_bind {α β : Type} (a : α) (K : α → MemM β) :
    (StateT.lift (pure a : Result α) : MemM α) >>= K = K a := rfl

theorem liftMem_bind {α β : Type} (x : MemM α) (k : α → MemM β) :
    (liftMem (x >>= k) : SM β) = liftMem x >>= fun a => liftMem (k a) := by
  apply StateT.ext; intro fr
  simp only [liftMem_memM, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]

theorem liftMem_pure {α : Type} (a : α) : (liftMem (pure a : MemM α) : SM α) = pure a := by
  apply StateT.ext; intro fr
  simp only [liftMem_memM, StateT.run_lift, StateT.run_pure, pure_bind]

theorem liftR_pure_bind {α β : Type} (a : α) (K : α → SM β) : liftR (pure a : Result α) >>= K = K a := rfl

/-- A result is stuck, a panic, or a value. -/
theorem result_trichotomy {α : Type} (x : Result α) :
    x = stuck ∨ (∃ e, x = throw e) ∨ ∃ a, x = pure a := by
  cases h : x.run with
  | none => exact .inl (ExceptT.ext h)
  | some r =>
    cases r with
    | error e => exact .inr (.inl ⟨e, ExceptT.ext h⟩)
    | ok a => exact .inr (.inr ⟨a, ExceptT.ext h⟩)

theorem constVal_run (f : Func) (v : Val) :
    (constVal f v).run = none ∨ ∃ w, (constVal f v).run = some (.ok w) := by
  cases v <;> simp only [constVal] <;> first
    | exact .inl rfl
    | exact .inr ⟨_, rfl⟩
    | (split <;> first | exact .inl rfl | exact .inr ⟨_, rfl⟩ | exact packedConst_run ..)

/-- An operand never panics: it has a value or is stuck. -/
theorem operand_run (f : Func) (env : Env) (v : Val) :
    (operand f env v).run = none ∨ ∃ w, (operand f env v).run = some (.ok w) := by
  have hmap : ∀ (g : Value → Value) (u : Val),
      (do pure (g (← constVal f u)) : Result Value).run = none ∨
        ∃ w, (do pure (g (← constVal f u)) : Result Value).run = some (.ok w) := by
    intro g u
    rcases constVal_run f u with h | ⟨w, h⟩
    · left; rw [ExceptT.run_bind, h]; rfl
    · right; exact ⟨g w, by rw [ExceptT.run_bind, h]; rfl⟩
  cases v <;> simp only [operand] <;> first
    | exact constVal_run f _
    | exact constAgg_run _ _
    | exact .inl rfl
    | (split <;> first | exact .inl rfl | exact .inr ⟨_, rfl⟩ | exact hmap _ _)

/-- An integer view never panics: it has a value or is stuck. -/
theorem asInt_cases (w : Nat) (v : Value) : v.asInt w = stuck ∨ ∃ k, v.asInt w = pure k := by
  cases v
  case int s w' x =>
    by_cases h : w' = w
    · exact .inr ⟨x.cast h, dite_eq_left h⟩
    · exact .inl (dite_eq_right h)
  all_goals exact .inl rfl

theorem indexOperand_run (f : Func) (env : Env) (v : Val) :
    (indexOperand f env v).run = none ∨ ∃ k, (indexOperand f env v).run = some (.ok k) := by
  unfold indexOperand
  rcases operand_run f env v with h | ⟨w, h⟩
  · left; rw [ExceptT.run_bind, h]; rfl
  · rw [ExceptT.run_bind, h]
    show (w.asInt 64).run = none ∨ ∃ k, (w.asInt 64).run = some (.ok k)
    cases w <;> simp only [Value.asInt] <;> first
      | exact .inl rfl
      | (split <;> first | exact .inl rfl | exact .inr ⟨_, rfl⟩)

/-! ## The relation's rules -/

namespace UbOut

theorem refl {α : Type} (r : Option (Except Zig.Error α)) : UbOut r r := .inr (.inr rfl)

theorem trans {α : Type} {r₁ r₂ r₃ : Option (Except Zig.Error α)} (h₁ : UbOut r₁ r₂)
    (h₂ : UbOut r₂ r₃) : UbOut r₁ r₃ := by
  rcases h₁ with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · rw [h]; exact h₂

end UbOut

namespace UbR

theorem refl {α : Type} (x : Result α) : UbR x x := UbOut.refl _

theorem trans {α : Type} {x y z : Result α} (h₁ : UbR x y) (h₂ : UbR y z) : UbR x z :=
  UbOut.trans h₁ h₂

/-- The order of `Zig.Result` implies the relation. -/
theorem of_le {α : Type} {x y : Result α} (h : x ⊑ y) : UbR x y := by
  have h : FlatOrder.rel (b := (none : Option (Except Zig.Error α))) x.run y.run := h
  cases h with
  | bot => exact .inl rfl
  | refl => exact UbOut.refl _

theorem bind {α β : Type} {x y : Result α} {k₁ k₂ : α → Result β} (hx : UbR x y)
    (hk : ∀ a, UbR (k₁ a) (k₂ a)) : UbR (x >>= k₁) (y >>= k₂) := by
  unfold UbR at hx hk ⊢
  rw [ExceptT.run_bind, ExceptT.run_bind]
  rcases hx with h | h | h
  · left; rw [h]; rfl
  · right; left; rw [h]; rfl
  · rw [h]
    cases y.run with
    | none => exact .inl rfl
    | some r =>
      cases r with
      | error e => exact UbOut.refl _
      | ok a => exact hk a

/-- A panic is below only itself, unless it is illegal behaviour. -/
theorem of_throw {α : Type} {e : Zig.Error} {p : Result α} (h : UbR (throw e : Result α) p) :
    e = .illegal ∨ p = throw e := by
  rcases h with h | h | h
  · have h' : (some (.error e) : Option (Except Zig.Error α)) = none := h
    cases h'
  · have h' : (some (.error e) : Option (Except Zig.Error α)) = some (.error .illegal) := h
    cases h'
    exact .inl rfl
  · have h' : (some (.error e) : Option (Except Zig.Error α)) = p.run := h
    exact .inr (ExceptT.ext h'.symm)

/-- Two steps before against one step after, with related continuations: the rule of a rewrite
that folds two instructions into one. The continuation before may use both values. -/
theorem bind_pair {α β γ : Type} {e : Result α} {l : α → Result β} {p : Result β}
    {kb : α → β → Result γ} {ka : β → Result γ} (h : UbR (e >>= l) p)
    (hk : ∀ v w, UbR (kb v w) (ka w)) : UbR (e >>= fun v => l v >>= kb v) (p >>= ka) := by
  rcases result_trichotomy e with he | ⟨err, he⟩ | ⟨v, he⟩
  · subst he
    exact .inl rfl
  · subst he
    have h : UbR (throw err : Result β) p := h
    rcases of_throw h with he | hp
    · subst he
      exact .inr (.inl rfl)
    · subst hp
      exact .inr (.inr rfl)
  · subst he
    have h : UbR (l v) p := h
    exact bind h (hk v)

end UbR

namespace UbM

theorem refl {α : Type} (x : MemM α) : UbM x x := fun _ => UbR.refl _

theorem trans {α : Type} {x y z : MemM α} (h₁ : UbM x y) (h₂ : UbM y z) : UbM x z :=
  fun m => UbR.trans (h₁ m) (h₂ m)

theorem of_le {α : Type} {x y : MemM α} (h : x ⊑ y) : UbM x y := fun m => UbR.of_le (h m)

theorem bind {α β : Type} {x y : MemM α} {k₁ k₂ : α → MemM β} (hx : UbM x y)
    (hk : ∀ a, UbM (k₁ a) (k₂ a)) : UbM (x >>= k₁) (y >>= k₂) := by
  intro m
  rw [StateT.run_bind, StateT.run_bind]
  exact UbR.bind (hx m) fun am => hk am.1 am.2

theorem bind_right {α β : Type} {x : MemM α} {k₁ k₂ : α → MemM β} (hk : ∀ a, UbM (k₁ a) (k₂ a)) :
    UbM (x >>= k₁) (x >>= k₂) :=
  bind (refl x) hk

theorem lift {α : Type} {x y : Result α} (h : UbR x y) :
    UbM (StateT.lift x : MemM α) (StateT.lift y) := by
  intro m
  rw [StateT.run_lift, StateT.run_lift]
  exact UbR.bind h fun _ => UbR.refl _

/-- A step that is stuck or illegal on every memory is below every computation, whatever
follows it: the instruction that a rewrite drops or moves. -/
theorem absorb {α β : Type} {x : MemM α}
    (hx : ∀ m, (x.run m).run = none ∨ (x.run m).run = some (.error .illegal)) (k : α → MemM β)
    (y : MemM β) : UbM (x >>= k) y := by
  intro m
  show UbOut ((x >>= k).run m).run (y.run m).run
  rw [StateT.run_bind, ExceptT.run_bind]
  rcases hx m with h | h
  · left; rw [h]; rfl
  · right; left; rw [h]; rfl

end UbM

/-- A step whose only behaviour is illegal behaviour: on every memory it is stuck, illegal, or a
value with the memory unchanged. Forming a pointer is one (`Zig.ptrProject`,
`Sem.evalMem_silent`). -/
def Silent {α : Type} (x : MemM α) : Prop :=
  ∀ m, (x.run m).run = none ∨ (x.run m).run = some (.error .illegal) ∨
    ∃ a, (x.run m).run = some (.ok (a, m))

namespace Silent

theorem lift {α : Type} {x : Result α} (h : x.run = none ∨ ∃ a, x.run = some (.ok a)) :
    Silent (StateT.lift x : MemM α) := by
  intro m
  rw [StateT.run_lift, ExceptT.run_bind]
  rcases h with h | ⟨a, h⟩
  · left; rw [h]; rfl
  · right; right; exact ⟨a, by rw [h]; rfl⟩

theorem pure {α : Type} (a : α) : Silent (Pure.pure a : MemM α) :=
  fun _ => .inr (.inr ⟨a, rfl⟩)

theorem illegal {α : Type} : Silent (throw .illegal : MemM α) :=
  fun _ => .inr (.inl rfl)

theorem bind {α β : Type} {x : MemM α} {k : α → MemM β} (hx : Silent x) (hk : ∀ a, Silent (k a)) :
    Silent (x >>= k) := by
  intro m
  rw [StateT.run_bind, ExceptT.run_bind]
  rcases hx m with h | h | ⟨a, h⟩
  · left; rw [h]; rfl
  · right; left; rw [h]; rfl
  · rw [h]; exact hk a m

end Silent

namespace UbM

/-- A silent step before, and none after: if every continuation of the step is below `y`, the
step and its continuation are. The rule of a rewrite that drops an instruction nobody reads. -/
theorem silent {α β : Type} {x : MemM α} (hx : Silent x) {k : α → MemM β} {y : MemM β}
    (hk : ∀ a, UbM (k a) y) : UbM (x >>= k) y := by
  intro m
  show UbOut ((x >>= k).run m).run (y.run m).run
  rw [StateT.run_bind, ExceptT.run_bind]
  rcases hx m with h | h | ⟨a, h⟩
  · left; rw [h]; rfl
  · right; left; rw [h]; rfl
  · rw [h]; exact hk a m

/-- Two memory steps before against one after (`UbR.bind_pair`). -/
theorem bind_pair {α β γ : Type} {E : MemM α} {L : α → MemM β} {P : MemM β}
    {Kb : α → β → MemM γ} {Ka : β → MemM γ} (h : UbM (E >>= L) P)
    (hK : ∀ v w, UbM (Kb v w) (Ka w)) : UbM (E >>= fun v => L v >>= Kb v) (P >>= Ka) := by
  intro m
  have hm := h m
  rw [StateT.run_bind] at hm
  simp only [StateT.run_bind]
  exact UbR.bind_pair (e := E.run m) (l := fun am => (L am.1).run am.2)
    (kb := fun am bm => (Kb am.1 bm.1).run bm.2) (ka := fun bm => (Ka bm.1).run bm.2) hm
    fun am bm => hK am.1 bm.1 bm.2

end UbM

namespace Ub

theorem refl {α : Type} (x : SM α) : Ub x x := fun _ => UbM.refl _

theorem trans {α : Type} {x y z : SM α} (h₁ : Ub x y) (h₂ : Ub y z) : Ub x z :=
  fun fr => UbM.trans (h₁ fr) (h₂ fr)

theorem of_eq {α : Type} {x y : SM α} (h : x = y) : Ub x y := h ▸ refl x

theorem of_le {α : Type} {x y : SM α} (h : x ⊑ y) : Ub x y := fun fr => UbM.of_le (h fr)

theorem bind {α β : Type} {x y : SM α} {k₁ k₂ : α → SM β} (hx : Ub x y)
    (hk : ∀ a, Ub (k₁ a) (k₂ a)) : Ub (x >>= k₁) (y >>= k₂) := by
  intro fr
  rw [StateT.run_bind, StateT.run_bind]
  exact UbM.bind (hx fr) fun afr => hk afr.1 afr.2

theorem bind_right {α β : Type} {x : SM α} {k₁ k₂ : α → SM β} (hk : ∀ a, Ub (k₁ a) (k₂ a)) :
    Ub (x >>= k₁) (x >>= k₂) :=
  bind (refl x) hk

theorem ite {α : Type} {c : Prop} [Decidable c] {x₁ x₂ y₁ y₂ : SM α} (h₁ : Ub x₁ y₁)
    (h₂ : Ub x₂ y₂) : Ub (if c then x₁ else x₂) (if c then y₁ else y₂) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact h₁
  · simp only [hc, ↓reduceIte]; exact h₂

theorem liftMem {α : Type} {x y : MemM α} (h : UbM x y) : Ub (liftMem x) (liftMem y) := by
  intro fr
  show UbM ((StateT.lift x : SM α).run fr) ((StateT.lift y : SM α).run fr)
  rw [StateT.run_lift, StateT.run_lift]
  exact UbM.bind h fun _ => UbM.refl _

/-- A memory step that is stuck or illegal on every memory, in a body (`UbM.absorb`). -/
theorem absorb {α β : Type} {x : MemM α}
    (hx : ∀ m, (x.run m).run = none ∨ (x.run m).run = some (.error .illegal)) (k : α → SM β)
    (y : SM β) : Ub (Sem.liftMem x >>= k) y := by
  intro fr
  show UbM (((StateT.lift x : SM α) >>= k).run fr) (y.run fr)
  rw [StateT.run_bind, StateT.run_lift, bind_assoc]
  exact UbM.absorb hx _ _

/-- A silent memory step before and none after, in a body (`UbM.silent`). -/
theorem silent {α β : Type} {x : MemM α} (hx : Silent x) {k : α → SM β} {y : SM β}
    (hk : ∀ a, Ub (k a) y) : Ub (Sem.liftMem x >>= k) y := by
  intro fr
  show UbM (((StateT.lift x : SM α) >>= k).run fr) (y.run fr)
  rw [StateT.run_bind, StateT.run_lift, bind_assoc]
  refine UbM.silent hx fun a => ?_
  rw [pure_bind]
  exact hk a fr

/-- Two memory steps before against one after, in a body (`UbM.bind_pair`). -/
theorem bind_pair {α β γ : Type} {E : MemM α} {L : α → MemM β} {P : MemM β}
    {Kb : α → β → SM γ} {Ka : β → SM γ} (h : UbM (E >>= L) P) (hK : ∀ v w, Ub (Kb v w) (Ka w)) :
    Ub (Sem.liftMem E >>= fun v => Sem.liftMem (L v) >>= Kb v) (Sem.liftMem P >>= Ka) := by
  intro fr
  have e₁ : (Sem.liftMem E >>= fun v => Sem.liftMem (L v) >>= Kb v).run fr =
      (E >>= fun v => L v >>= fun w => (Kb v w).run fr) := by
    simp only [Sem.liftMem_memM, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
  have e₂ : (Sem.liftMem P >>= Ka).run fr = (P >>= fun w => (Ka w).run fr) := by
    simp only [Sem.liftMem_memM, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
  rw [e₁, e₂]
  exact UbM.bind_pair h fun v w => hK v w fr

/-- The relation is admissible in its left argument: the motive of `Ub.loop`. -/
theorem admissible_left {α : Type} (y : SM α) : admissible (fun x : SM α => Ub x y) := by
  apply admissible_pi; intro fr
  apply admissible_apply (fun fr (v : MemM (α × Frame)) => UbM v (y.run fr)) fr
  apply admissible_pi; intro m
  apply admissible_apply (fun m (r : Result ((α × Frame) × Mem)) => UbR r ((y.run fr).run m)) m
  apply admissible_flatOrder (b := (none : Option (Except Zig.Error ((α × Frame) × Mem))))
  exact .inl rfl

/-- Loops of related bodies are related. -/
theorem loop {ε : Type} {x y : SM ε} (again : ε → Bool) (h : Ub x y) :
    Ub (Zig.loop x again) (Zig.loop y again) := by
  apply Zig.loop.fixpoint_induct x again (motive := fun v => Ub v (Zig.loop y again))
  · exact admissible_left _
  · intro l hl
    rw [Zig.loop.eq_1 y again]
    exact bind h fun e => ite hl (refl _)

end Ub

/-! ## The three relations of a rewrite -/

/-- How the run after a rewrite relates to the run before: equal (`eq`); every behaviour before
is a behaviour after (`le`, the order `⊑` whose bottom is `Sem.stuck`); or that, with illegal
behaviour before also admitted (`ub`, the relation `≼`). -/
inductive Rel where
  | eq
  | le
  | ub
  deriving DecidableEq, Repr

/-- The relation `r` on computations over the memory. -/
def RlM (r : Rel) {α : Type} (x y : MemM α) : Prop :=
  match r with
  | .eq => x = y
  | .le => x ⊑ y
  | .ub => UbM x y

/-- The relation `r` on bodies. -/
def Rl (r : Rel) {α : Type} (x y : SM α) : Prop :=
  match r with
  | .eq => x = y
  | .le => x ⊑ y
  | .ub => Ub x y

namespace RlM
variable {r : Rel}

theorem refl {α : Type} (x : MemM α) : RlM r x x := by
  cases r
  · exact rfl
  · exact PartialOrder.rel_refl
  · exact UbM.refl x

theorem bind {α β : Type} {x y : MemM α} {k₁ k₂ : α → MemM β} (hx : RlM r x y)
    (hk : ∀ a, RlM r (k₁ a) (k₂ a)) : RlM r (x >>= k₁) (y >>= k₂) := by
  cases r
  · have hx : x = y := hx
    have hk : k₁ = k₂ := funext hk
    rw [hx, hk]
    exact rfl
  · exact PartialOrder.rel_trans (MonoBind.bind_mono_left hx) (MonoBind.bind_mono_right hk)
  · exact UbM.bind hx hk

theorem bind_right {α β : Type} {x : MemM α} {k₁ k₂ : α → MemM β} (hk : ∀ a, RlM r (k₁ a) (k₂ a)) :
    RlM r (x >>= k₁) (x >>= k₂) :=
  bind (refl x) hk

end RlM

namespace Rl
variable {r : Rel}

theorem refl {α : Type} (x : SM α) : Rl r x x := by
  cases r
  · exact rfl
  · exact PartialOrder.rel_refl
  · exact Ub.refl x

theorem trans {α : Type} {x y z : SM α} (h₁ : Rl r x y) (h₂ : Rl r y z) : Rl r x z := by
  cases r
  · exact Eq.trans h₁ h₂
  · exact PartialOrder.rel_trans h₁ h₂
  · exact Ub.trans h₁ h₂

/-- A refinement in `⊑` is in every relation but the equality. -/
theorem of_le (hr : r ≠ .eq) {α : Type} {x y : SM α} (h : x ⊑ y) : Rl r x y := by
  cases r
  · exact absurd rfl hr
  · exact h
  · exact Ub.of_le h

theorem bind {α β : Type} {x y : SM α} {k₁ k₂ : α → SM β} (hx : Rl r x y)
    (hk : ∀ a, Rl r (k₁ a) (k₂ a)) : Rl r (x >>= k₁) (y >>= k₂) := by
  cases r
  · have hx : x = y := hx
    have hk : k₁ = k₂ := funext hk
    rw [hx, hk]
    exact rfl
  · exact PartialOrder.rel_trans (MonoBind.bind_mono_left hx) (MonoBind.bind_mono_right hk)
  · exact Ub.bind hx hk

theorem bind_right {α β : Type} {x : SM α} {k₁ k₂ : α → SM β} (hk : ∀ a, Rl r (k₁ a) (k₂ a)) :
    Rl r (x >>= k₁) (x >>= k₂) :=
  bind (refl x) hk

theorem ite {α : Type} {c : Prop} [Decidable c] {x₁ x₂ y₁ y₂ : SM α} (h₁ : Rl r x₁ y₁)
    (h₂ : Rl r x₂ y₂) : Rl r (if c then x₁ else x₂) (if c then y₁ else y₂) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact h₁
  · simp only [hc, ↓reduceIte]; exact h₂

theorem loop {ε : Type} {x y : SM ε} (again : ε → Bool) (h : Rl r x y) :
    Rl r (Zig.loop x again) (Zig.loop y again) := by
  cases r
  · have h : x = y := h
    rw [h]
    exact rfl
  · exact Zig.monotone_loopMM (fun x => x) again (fun _ _ h => h) x y h
  · exact Ub.loop again h

/-- One loop iteration of related bodies, in two contexts with one program and one function
name: the tick policy reads nothing else of a context. -/
theorem iteration (c c' : Ctx) (hp : c'.prog = c.prog) (hn : c'.func.name = c.func.name)
    {α : Type} {x y : SM α} (h : Rl r x y) : Rl r (Sem.iteration c x) (Sem.iteration c' y) := by
  by_cases ht : c.prog.ticked c.func.name = true
  · simp only [Sem.iteration, hp, hn, ht, ↓reduceIte]
    exact bind_right fun _ => h
  · simp only [Sem.iteration, hp, hn, ht, Bool.false_eq_true, ↓reduceIte]
    exact h

/-- A frame's run of related bodies. -/
theorem run {α : Type} {x y : SM α} (h : Rl r x y) (fr : Frame) : RlM r (x.run fr) (y.run fr) := by
  cases r
  · have h : x = y := h
    rw [h]
    exact rfl
  · exact h fr
  · exact h fr

end Rl

/-- A stuck step is below every computation. -/
theorem stuck_le {α β : Type} (k : α → SM β) (y : SM β) :
    liftMem (StateT.lift (stuck : Result α)) >>= k ⊑ y :=
  fun _ _ => FlatOrder.rel.bot

/-- A stuck step is related to every computation by a refinement. -/
theorem Rl.stuck {r : Rel} (hr : r ≠ .eq) {α β : Type} (k : α → SM β) (y : SM β) :
    Rl r (liftMem (StateT.lift (stuck : Result α)) >>= k) y :=
  Rl.of_le hr (stuck_le k y)

end Air2Lean.Sem
