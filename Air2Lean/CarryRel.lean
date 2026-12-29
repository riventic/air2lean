import Air2Lean.SemUb

/-!
# Runs whose loaded values have no undefined part (V02)

`Sem.carryProgram` gives an instruction the bytes of a value in place of the value. A load of a value with an
undefined part is then a value, where `Sem` gives `.unspecified` for the program before the pass. So the two
runs are in none of the relations `=`, `⊑` and `≼` of `Air2Lean/SemUb.lean`: `≼` admits a stuck or illegal run
on its left, and here an `.unspecified` one has to be admitted too.

`x ≾[R] y` is the relation that holds. The run `x` before has no outcome (it is stuck or does not terminate: both are
`none` in `Zig.Result`), is illegal or is `.unspecified`, and the relation says nothing of `y`; or the two end alike:
with the same error, or with values in the relation `R` and the same memory. It is weaker than `≼`: a theorem that
states it says nothing of a run that loads a value with an undefined part. As with `⊑`, it says nothing of a run
before that diverges either: the run after may end.

The relation compares two runs of one function, before and after a pass. It is no program logic, and no client proof
uses it.
-/

namespace Air2Lean.Sem

open Zig Lean.Order

/-- There is no outcome `r` (`none`: stuck, or no termination), it is `.illegal` or `.unspecified`, or `r'` is the same
error or a value in `R` to its. -/
inductive DefOut {α β : Type} (R : α → β → Prop) : Option (Except Zig.Error α) → Option (Except Zig.Error β) → Prop
  | stuck {r'} : DefOut R none r'
  | illegal {r'} : DefOut R (some (.error .illegal)) r'
  | unspecified {r'} : DefOut R (some (.error .unspecified)) r'
  | error (e : Zig.Error) : DefOut R (some (.error e)) (some (.error e))
  | value {a : α} {b : β} (h : R a b) : DefOut R (some (.ok a)) (some (.ok b))

/-- Results in `DefOut`. -/
def DefR {α β : Type} (R : α → β → Prop) (x : Result α) (y : Result β) : Prop := DefOut R x.run y.run

/-- `x ≾[R] y`: on every memory the run `x` is stuck, does not terminate, is illegal or `.unspecified`, or the run `y`
ends alike, with the same memory. -/
def DefM {α β : Type} (R : α → β → Prop) (x : MemM α) (y : MemM β) : Prop :=
  ∀ m, DefR (fun p q => R p.1 q.1 ∧ p.2 = q.2) (x.run m) (y.run m)

@[inherit_doc] scoped notation:50 x " ≾[" R "] " y => DefM R x y

/-- `DefM` for bodies, on every frame, with the same frame after them. -/
def DefS {α β : Type} (R : α → β → Prop) (x : SM α) (y : SM β) : Prop :=
  ∀ fr, DefM (fun p q => R p.1 q.1 ∧ p.2 = q.2) (x.run fr) (y.run fr)

namespace DefR
variable {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop}

theorem mono {R' : α → β → Prop} (h : ∀ a b, R a b → R' a b) {x : Result α} {y : Result β} (hx : DefR R x y) :
    DefR R' x y := by
  unfold DefR at hx ⊢
  cases hx with
  | stuck => exact .stuck
  | illegal => exact .illegal
  | unspecified => exact .unspecified
  | error e => exact .error e
  | value hv => exact .value (h _ _ hv)

theorem pure {a : α} {b : β} (h : R a b) : DefR R (Pure.pure a) (Pure.pure b) := .value h

theorem refl (x : Result α) : DefR (· = ·) x x := by
  unfold DefR
  rcases x.run with _ | e | a
  · exact .stuck
  · exact .error e
  · exact .value rfl

theorem bind {x : Result α} {y : Result β} {k : α → Result γ} {l : β → Result δ} (hx : DefR R x y)
    (hk : ∀ a b, R a b → DefR S (k a) (l b)) : DefR S (x >>= k) (y >>= l) := by
  unfold DefR at hx hk ⊢
  rw [ExceptT.run_bind, ExceptT.run_bind]
  generalize x.run = r at hx
  generalize y.run = r' at hx
  cases hx with
  | stuck => exact .stuck
  | illegal => exact .illegal
  | unspecified => exact .unspecified
  | error e => exact .error e
  | value hv => exact hk _ _ hv

/-- A run without an outcome, an illegal and an `.unspecified` one say nothing. -/
theorem of_undefined {x : Result α} (y : Result β)
    (h : x.run = none ∨ x.run = some (.error .illegal) ∨ x.run = some (.error .unspecified)) : DefR R x y := by
  unfold DefR
  rcases h with h | h | h <;> rw [h]
  · exact .stuck
  · exact .illegal
  · exact .unspecified

end DefR

namespace DefM
variable {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop}

theorem mono {R' : α → β → Prop} (h : ∀ a b, R a b → R' a b) {x : MemM α} {y : MemM β} (hx : DefM R x y) :
    DefM R' x y := fun m => (hx m).mono fun _ _ hv => ⟨h _ _ hv.1, hv.2⟩

theorem pure {a : α} {b : β} (h : R a b) : DefM R (Pure.pure a) (Pure.pure b) := fun _ => .pure ⟨h, rfl⟩

theorem refl (x : MemM α) : DefM (· = ·) x x := fun m =>
  (DefR.refl (x.run m)).mono fun _ _ h => ⟨congrArg _ h, congrArg _ h⟩

theorem bind {x : MemM α} {y : MemM β} {k : α → MemM γ} {l : β → MemM δ} (hx : DefM R x y)
    (hk : ∀ a b, R a b → DefM S (k a) (l b)) : DefM S (x >>= k) (y >>= l) := fun m => by
  rw [StateT.run_bind, StateT.run_bind]
  refine DefR.bind (hx m) fun p q h => ?_
  obtain ⟨a, m₁⟩ := p
  obtain ⟨b, m₂⟩ := q
  obtain ⟨h, rfl⟩ := h
  exact hk a b h m₁

/-- The same step before both. -/
theorem bind_same {x : MemM α} {k : α → MemM γ} {l : α → MemM δ} (hk : ∀ a, DefM S (k a) (l a)) :
    DefM S (x >>= k) (x >>= l) := bind (refl x) fun a _ h => h ▸ hk a

theorem lift {x : Result α} {y : Result β} (h : DefR R x y) :
    DefM R (StateT.lift x : MemM α) (StateT.lift y) := fun m =>
  DefR.bind h fun _ _ hv => .pure ⟨hv, rfl⟩

theorem stuck (y : MemM β) : DefM R (StateT.lift Sem.stuck : MemM α) y := fun _ => .stuck

/-- What refines the run before (`⊑`, `≼`) comes first, and what the run after refines comes last. -/
theorem trans_ub {x x' : MemM α} {y : MemM β} (hx : UbM x x') (h : DefM R x' y) : DefM R x y := fun m => by
  have hx : UbOut (x.run m).run (x'.run m).run := ubM_memM.1 hx m
  rcases hx with hx | hx | hx
  · exact .of_undefined _ (.inl hx)
  · exact .of_undefined _ (.inr (.inl hx))
  · unfold DefR
    rw [hx]
    exact h m

theorem trans_le {x : MemM α} {y y' : MemM β} (h : DefM R x y) (hy : y ⊑ y') : DefM R x y' := fun m => by
  have hy : FlatOrder.rel (b := none) (y.run m).run (y'.run m).run := hy m
  have h := h m
  unfold DefR at h ⊢
  generalize (x.run m).run = r at h
  generalize (y.run m).run = r' at h hy
  generalize (y'.run m).run = r'' at hy
  cases hy with
  | refl => exact h
  | bot =>
    cases h with
    | stuck => exact .stuck
    | illegal => exact .illegal
    | unspecified => exact .unspecified

theorem admissible_left (y : MemM β) : admissible fun x : MemM α => DefM R x y := by
  refine admissible_pi_apply (fun m (r : Result (α × Zig.Mem)) =>
    DefR (fun p q => R p.1 q.1 ∧ p.2 = q.2) r (y.run m)) fun m => ?_
  apply admissible_flatOrder (b := (none : Option (Except Zig.Error (α × Zig.Mem))))
  exact .stuck

end DefM

namespace DefS
variable {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop}

theorem mono {R' : α → β → Prop} (h : ∀ a b, R a b → R' a b) {x : SM α} {y : SM β} (hx : DefS R x y) :
    DefS R' x y := fun fr => (hx fr).mono fun _ _ hv => ⟨h _ _ hv.1, hv.2⟩

theorem pure {a : α} {b : β} (h : R a b) : DefS R (Pure.pure a) (Pure.pure b) := fun _ => .pure ⟨h, rfl⟩

theorem refl (x : SM α) : DefS (· = ·) x x := fun fr =>
  (DefM.refl (x.run fr)).mono fun _ _ h => ⟨congrArg _ h, congrArg _ h⟩

theorem bind {x : SM α} {y : SM β} {k : α → SM γ} {l : β → SM δ} (hx : DefS R x y)
    (hk : ∀ a b, R a b → DefS S (k a) (l b)) : DefS S (x >>= k) (y >>= l) := fun fr => by
  rw [StateT.run_bind, StateT.run_bind]
  refine DefM.bind (hx fr) fun p q h => ?_
  obtain ⟨a, f₁⟩ := p
  obtain ⟨b, f₂⟩ := q
  obtain ⟨h, rfl⟩ := h
  exact hk a b h f₁

theorem bind_same {x : SM α} {k : α → SM γ} {l : α → SM δ} (hk : ∀ a, DefS S (k a) (l a)) :
    DefS S (x >>= k) (x >>= l) := bind (refl x) fun a _ h => h ▸ hk a

/-- A step on the memory. -/
theorem lift {x : MemM α} {y : MemM β} (h : DefM R x y) :
    DefS R (StateT.lift x : SM α) (StateT.lift y) := fun _ =>
  DefM.bind h fun _ _ hv => .pure ⟨hv, rfl⟩

/-- A step that only decides. -/
theorem result {x : Result α} {y : Result β} (h : DefR R x y) : DefS R (liftR x : SM α) (liftR y) :=
  lift (.lift h)

/-- A stuck step says nothing of the run after. -/
theorem stuck (y : SM β) : DefS R (liftR Sem.stuck : SM α) y := fun _ _ => .stuck

theorem ite {c : Prop} [Decidable c] {x₁ x₂ : SM α} {y₁ y₂ : SM β} (h₁ : DefS R x₁ y₁) (h₂ : DefS R x₂ y₂) :
    DefS R (if c then x₁ else x₂) (if c then y₁ else y₂) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact h₁
  · simp only [hc, ↓reduceIte]; exact h₂

theorem admissible_left (y : SM β) : admissible fun x : SM α => DefS R x y :=
  admissible_pi_apply (fun fr (x : MemM (α × Frame)) =>
      DefM (fun (p : α × Frame) (q : β × Frame) => R p.1 q.1 ∧ p.2 = q.2) x (y.run fr))
    fun fr => DefM.admissible_left (y.run fr)

/-- Loops of related bodies whose related exits are both of the loop or both not. -/
theorem loop {x : SM α} {y : SM β} {again : α → Bool} {again' : β → Bool} (h : DefS R x y)
    (ha : ∀ a b, R a b → again a = again' b) : DefS R (Zig.loop x again) (Zig.loop y again') := by
  apply Zig.loop.fixpoint_induct x again (motive := fun v => DefS R v (Zig.loop y again'))
  · exact admissible_left _
  · intro l hl
    rw [Zig.loop.eq_1 y again']
    refine bind h fun a b hr => ?_
    rw [ha a b hr]
    exact ite hl (.pure hr)

end DefS

end Air2Lean.Sem
