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

The module has the relation at the three levels of `Sem` (`UbR` for `Zig.Result`, `UbM` for the
body monad, `Zig.MemM` or `Zig.ConcM`, and `Ub` for a body with its frame) and the rules a body
simulation needs: reflexivity, transitivity, `bind`, `if`, the lifts, a step that is stuck or illegal
(`UbM.absorb`), a silent step that the rewrite drops (`Silent`, `Ub.silent`), and the loop rule
(`Ub.loop`), which is not an instance of the monotonicity of `Zig.loop` because `.illegal` is not the
bottom of the order.

A rewrite's theorem is in one of three relations: `=`, `⊑` or `≼`. `Rel` names them, and `RlM`
and `Rl` are the relation at the body monad and at a body with the rules that all three share, so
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

section Relation
variable {M : Type → Type} {Tgt : Type} [Monad M] [∀ α, CCPO (M α)] [MonoBind M]
  [MonadExceptOf Zig.Error M] [BodyMonad M Tgt]

/-- `x` with illegal behaviour taken as `Sem.stuck`, the bottom of the order. In `Zig.ConcM` this
holds at every leaf of the tree; its sync ops stay. -/
def noIllegal {α : Type} (x : M α) : M α :=
  tryCatchThe Zig.Error x fun e => BodyMonad.mem (StateT.lift (if e = .illegal then stuck else throw e))

/-- `x ≼ y` for the runs of a body monad: wherever `x` is neither stuck nor illegal, `y` does the
same. In `Zig.MemM` this is `UbR` on every memory (`ubM_memM`); in `Zig.ConcM` the two trees also stop
at the same sync ops with the same memories, for every answer and every memory in between. -/
def UbM {α : Type} (x y : M α) : Prop := noIllegal x ⊑ y

/-- `x ≼ y` for bodies: on every frame. -/
def Ub {α : Type} (x y : StateT Frame M α) : Prop := ∀ fr, UbM (x.run fr) (y.run fr)

end Relation

/-- What the theorems about rewrites need of a body monad (`Sem.BodyMonad`): `mem` is a monad map
that keeps the order, `Sem.stuck` and a panic end a run, a sync step has results that can be mapped,
and `noIllegal` commutes with sequencing and suprema. `Zig.MemM` has it below, `Zig.ConcM` in
`Air2Lean/SemTree.lean`. -/
class LawfulBody (M : Type → Type) {Tgt : outParam Type} [Monad M] [∀ α, CCPO (M α)] [MonoBind M]
    [MonadExceptOf Zig.Error M] [BodyMonad M Tgt] : Prop where
  mem_pure {α : Type} (a : α) : BodyMonad.mem (pure a : MemM α) = (pure a : M α)
  mem_bind {α β : Type} (x : MemM α) (k : α → MemM β) :
    (BodyMonad.mem (x >>= k) : M β) = BodyMonad.mem x >>= fun a => BodyMonad.mem (k a)
  mem_mono {α : Type} {x y : MemM α} (h : x ⊑ y) : (BodyMonad.mem x : M α) ⊑ BodyMonad.mem y
  stuck_le {α : Type} (x : M α) : BodyMonad.mem (StateT.lift stuck) ⊑ x
  stuck_bind {α β : Type} (k : α → M β) :
    BodyMonad.mem (StateT.lift stuck) >>= k = BodyMonad.mem (StateT.lift stuck)
  throw_bind {α β : Type} (e : Zig.Error) (k : α → M β) :
    BodyMonad.mem (StateT.lift (throw e)) >>= k = BodyMonad.mem (StateT.lift (throw e))
  conc_map {α β : Type} (f : α → β) (x : ConcM Tgt α) :
    (BodyMonad.conc (f <$> x) : M β) = f <$> BodyMonad.conc x
  noIllegal_le {α : Type} (x : M α) : noIllegal x ⊑ x
  noIllegal_mono {α : Type} {x y : M α} (h : x ⊑ y) : noIllegal x ⊑ noIllegal y
  noIllegal_idem {α : Type} (x : M α) : noIllegal (noIllegal x) = noIllegal x
  noIllegal_bind {α β : Type} (x : M α) (k : α → M β) :
    noIllegal (x >>= k) = noIllegal x >>= fun a => noIllegal (k a)
  noIllegal_mem {α : Type} (x : MemM α) : noIllegal (BodyMonad.mem x : M α) = BodyMonad.mem (noIllegal x)
  noIllegal_adm {α : Type} (y : M α) : admissible fun x : M α => noIllegal x ⊑ y

theorem run_noIllegal {α : Type} (x : MemM α) (m : Zig.Mem) :
    ((noIllegal x).run m).run = match (x.run m).run with
      | some (.error .illegal) => none
      | r => r := by
  show (ExceptT.tryCatch (x.run m) _).run = _
  unfold ExceptT.tryCatch
  rcases hx : (x.run m).run with _ | e | a <;> simp_all only [ExceptT.run, ExceptT.mk]
  · rfl
  · by_cases he : e = .illegal
    · subst he; rfl
    · cases e <;> first | exact absurd rfl he | rfl
  · rfl

/-- In `Zig.MemM` the relation is `UbR` on every memory. -/
theorem ubM_memM {α : Type} {x y : MemM α} : UbM x y ↔ ∀ m, UbR (x.run m) (y.run m) := by
  have key : ∀ m, FlatOrder.rel (b := (none : Option (Except Zig.Error (α × Zig.Mem))))
      ((noIllegal x).run m).run (y.run m).run ↔ UbR (x.run m) (y.run m) := by
    intro m
    rw [run_noIllegal]
    unfold UbR UbOut
    constructor
    · intro h
      split at h
      · next hx => exact .inr (.inl hx)
      · generalize (x.run m).run = r at h
        cases h
        · exact .inl rfl
        · exact .inr (.inr rfl)
    · rintro (h | h | h)
      · rw [h]; exact .bot
      · rw [h]; exact .bot
      · rw [h]
        split
        · exact .bot
        · exact .refl
  exact ⟨fun h m => (key m).mp (h m), fun h m => (key m).mpr (h m)⟩

instance : LawfulBody MemM where
  mem_pure _ := rfl
  mem_bind _ _ := rfl
  mem_mono h := h
  stuck_le _ _ := FlatOrder.rel.bot
  stuck_bind _ := rfl
  throw_bind _ _ := rfl
  conc_map _ _ := rfl
  noIllegal_le x m := by
    show FlatOrder.rel (b := none) ((noIllegal x).run m).run (x.run m).run
    rw [run_noIllegal]
    split
    · exact .bot
    · exact .refl
  noIllegal_mono {α x y} h m := by
    show FlatOrder.rel (b := none) ((noIllegal x).run m).run ((noIllegal y).run m).run
    have h : FlatOrder.rel (b := none) (x.run m).run (y.run m).run := h m
    rw [run_noIllegal, run_noIllegal]
    generalize (x.run m).run = r at h
    cases h
    · exact .bot
    · exact .refl
  noIllegal_idem x := by
    apply StateT.ext; intro m; apply ExceptT.ext
    rw [run_noIllegal, run_noIllegal]
    rcases (x.run m).run with _ | e | a
    · rfl
    · cases e <;> rfl
    · rfl
  noIllegal_bind x k := by
    apply StateT.ext; intro m; apply ExceptT.ext
    rw [run_noIllegal, StateT.run_bind, StateT.run_bind, ExceptT.run_bind, ExceptT.run_bind, run_noIllegal]
    rcases (x.run m).run with _ | e | a
    · rfl
    · cases e <;> rfl
    · exact (run_noIllegal (k a.1) a.2).symm
  noIllegal_mem _ := rfl
  noIllegal_adm {α} y := by
    have e : (fun x : MemM α => noIllegal x ⊑ y) = fun x => ∀ m, UbR (x m) (y.run m) :=
      funext fun x => propext ubM_memM
    rw [e]
    refine admissible_pi_apply (fun m (r : Result (α × Zig.Mem)) => UbR r (y.run m)) fun m => ?_
    apply admissible_flatOrder (b := (none : Option (Except Zig.Error (α × Zig.Mem))))
    exact .inl rfl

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
      (do pure (g (← constAgg f.noBody u)) : Result Value).run = none ∨
        ∃ w, (do pure (g (← constAgg f.noBody u)) : Result Value).run = some (.ok w) := by
    intro g u
    rcases constAgg_run f.noBody u with h | ⟨w, h⟩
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
    show (if f.dialect.ptrBytes == 4 then (do pure ((← w.asInt 32).setWidth 64)) else w.asInt 64).run = none ∨
      ∃ k, (if f.dialect.ptrBytes == 4 then (do pure ((← w.asInt 32).setWidth 64)) else w.asInt 64).run =
        some (.ok k)
    split
    · rcases asInt_cases 32 w with h | ⟨k, h⟩
      · rw [h]; exact .inl rfl
      · rw [h]; exact .inr ⟨_, rfl⟩
    · rcases asInt_cases 64 w with h | ⟨k, h⟩
      · rw [h]; exact .inl rfl
      · rw [h]; exact .inr ⟨k, rfl⟩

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

-- Every rule below is stated under the whole interface of a body monad, whether it uses each part or
-- not, so that a client needs one list of instances.
set_option linter.unusedSectionVars false

section Rules
variable {M : Type → Type} {Tgt : Type} [Monad M] [LawfulMonad M] [∀ α, CCPO (M α)] [MonoBind M]
  [MonadExceptOf Zig.Error M] [BodyMonad M Tgt] [LawfulBody M]

/-! ### A run from one memory

`startAt m x` is `x` run from the memory `m`. A run is what it is from every memory (`ext_startAt`),
and a memory step at the head of one is its outcome there (`startAt_mem`), so an argument about one
memory holds in every body monad. -/

/-- `x` from the memory `m`. -/
def startAt (m : Zig.Mem) {α : Type} (x : M α) : M α := BodyMonad.mem (set m : MemM PUnit) >>= fun _ => x

/-- The rest `k` of a run after the outcome `r` of a memory step. -/
def after {α β : Type} (k : α → M β) : Option (Except Zig.Error (α × Zig.Mem)) → M β
  | none => BodyMonad.mem (StateT.lift stuck)
  | some (.error e) => BodyMonad.mem (StateT.lift (throw e))
  | some (.ok (a, m)) => startAt m (k a)

theorem startAt_mem {α β : Type} (m : Zig.Mem) (x : MemM α) (k : α → M β) :
    startAt m (BodyMonad.mem x >>= k) = after k (x.run m).run := by
  unfold startAt
  rw [← bind_assoc, ← LawfulBody.mem_bind]
  have h : ((set m : MemM PUnit) >>= fun _ => x) = (match (x.run m).run with
      | none => StateT.lift stuck
      | some (.error e) => StateT.lift (throw e)
      | some (.ok (a, m')) => (set m' : MemM PUnit) >>= fun _ => pure a : MemM α) := by
    apply StateT.ext; intro m₀; apply ExceptT.ext
    show (x.run m).run = _
    rcases (x.run m).run with _ | e | a <;> rfl
  rw [h]
  rcases (x.run m).run with _ | e | ⟨a, m'⟩
  · exact LawfulBody.stuck_bind _
  · exact LawfulBody.throw_bind _ _
  · show BodyMonad.mem ((set m' : MemM PUnit) >>= fun _ => pure a) >>= k = startAt m' (k a)
    rw [LawfulBody.mem_bind, bind_assoc]
    exact bind_congr fun _ => by rw [LawfulBody.mem_pure, pure_bind]

/-- A run starts from the memory that it finds. -/
theorem eq_startAt {α : Type} (x : M α) :
    x = BodyMonad.mem (get : MemM Zig.Mem) >>= fun m => startAt m x := by
  unfold startAt
  rw [← bind_assoc, ← LawfulBody.mem_bind]
  rw [show ((get : MemM Zig.Mem) >>= fun m => (set m : MemM PUnit)) = pure ⟨⟩ from rfl,
    LawfulBody.mem_pure, pure_bind]

/-- Two runs that agree from every memory are equal. -/
theorem ext_startAt {α : Type} {x y : M α} (h : ∀ m, startAt m x = startAt m y) : x = y := by
  rw [eq_startAt x, eq_startAt y]
  exact bind_congr h

theorem le_startAt {α : Type} {x y : M α} (h : ∀ m, startAt m x ⊑ startAt m y) : x ⊑ y := by
  rw [eq_startAt x, eq_startAt y]
  exact MonoBind.bind_mono_right h

namespace UbM

theorem refl {α : Type} (x : M α) : UbM x x := LawfulBody.noIllegal_le x

theorem trans {α : Type} {x y z : M α} (h₁ : UbM x y) (h₂ : UbM y z) : UbM x z := by
  have h := LawfulBody.noIllegal_mono h₁
  rw [LawfulBody.noIllegal_idem] at h
  exact PartialOrder.rel_trans h h₂

theorem of_le {α : Type} {x y : M α} (h : x ⊑ y) : UbM x y :=
  PartialOrder.rel_trans (LawfulBody.noIllegal_le x) h

theorem bind {α β : Type} {x y : M α} {k₁ k₂ : α → M β} (hx : UbM x y)
    (hk : ∀ a, UbM (k₁ a) (k₂ a)) : UbM (x >>= k₁) (y >>= k₂) := by
  unfold UbM
  rw [LawfulBody.noIllegal_bind]
  exact PartialOrder.rel_trans (MonoBind.bind_mono_left hx) (MonoBind.bind_mono_right hk)

theorem bind_right {α β : Type} {x : M α} {k₁ k₂ : α → M β} (hk : ∀ a, UbM (k₁ a) (k₂ a)) :
    UbM (x >>= k₁) (x >>= k₂) :=
  bind (refl x) hk

/-- Related memory steps are related in every body monad. -/
theorem mem {α : Type} {x y : MemM α} (h : UbM x y) : UbM (BodyMonad.mem x : M α) (BodyMonad.mem y) := by
  unfold UbM
  rw [LawfulBody.noIllegal_mem]
  exact LawfulBody.mem_mono h

theorem lift {α : Type} {x y : Result α} (h : UbR x y) :
    UbM (StateT.lift x : MemM α) (StateT.lift y) := by
  rw [ubM_memM]
  intro m
  rw [StateT.run_lift, StateT.run_lift]
  exact UbR.bind h fun _ => UbR.refl _

theorem stuck {α : Type} (y : M α) : UbM (BodyMonad.mem (StateT.lift Sem.stuck)) y :=
  of_le (LawfulBody.stuck_le y)

theorem illegal {α : Type} (y : M α) : UbM (BodyMonad.mem (StateT.lift (throw .illegal))) y := by
  unfold UbM
  rw [LawfulBody.noIllegal_mem, show noIllegal (StateT.lift (throw .illegal) : MemM α) =
    StateT.lift Sem.stuck from rfl]
  exact LawfulBody.stuck_le y

/-- Runs that are related from every memory are related. -/
theorem ext_startAt {α : Type} {x y : M α} (h : ∀ m, UbM (startAt m x) (startAt m y)) : UbM x y := by
  rw [eq_startAt x, eq_startAt y]
  exact bind_right h

theorem startAt {α : Type} {x y : M α} (h : UbM x y) (m : Zig.Mem) : UbM (Sem.startAt m x) (Sem.startAt m y) :=
  bind_right fun _ => h

/-- A step that is stuck or illegal on every memory is below every computation, whatever
follows it: the instruction that a rewrite drops or moves. -/
theorem absorb {α β : Type} {x : MemM α}
    (hx : ∀ m, (x.run m).run = none ∨ (x.run m).run = some (.error .illegal)) (k : α → M β)
    (y : M β) : UbM (BodyMonad.mem x >>= k) y := by
  refine ext_startAt fun m => ?_
  rw [startAt_mem]
  rcases hx m with h | h <;> rw [h]
  · exact stuck _
  · exact illegal _

end UbM

end Rules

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

section BodyRules
variable {M : Type → Type} {Tgt : Type} [Monad M] [LawfulMonad M] [∀ α, CCPO (M α)] [MonoBind M]
  [MonadExceptOf Zig.Error M] [BodyMonad M Tgt] [LawfulBody M]

/-- A memory step in a body, on one frame. -/
theorem liftMem_bind_run {α β : Type} (x : MemM α) (k : α → StateT Frame M β) (fr : Frame) :
    (liftMem x >>= k).run fr = BodyMonad.mem x >>= fun a => (k a).run fr := by
  simp only [liftMem, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]

theorem liftMem_bind {α β : Type} (x : MemM α) (k : α → MemM β) :
    (liftMem (x >>= k) : StateT Frame M β) = liftMem x >>= fun a => liftMem (k a) := by
  apply StateT.ext; intro fr
  rw [liftMem_bind_run]
  simp only [liftMem, StateT.run_lift, LawfulBody.mem_bind, bind_assoc]

theorem liftMem_pure {α : Type} (a : α) : (liftMem (pure a : MemM α) : StateT Frame M α) = pure a := by
  apply StateT.ext; intro fr
  simp only [liftMem, StateT.run_lift, LawfulBody.mem_pure, StateT.run_pure, pure_bind]

theorem liftR_pure_bind {α β : Type} (a : α) (K : α → StateT Frame M β) :
    liftR (pure a : Result α) >>= K = K a := by
  show liftMem (pure a) >>= K = K a
  rw [liftMem_pure, pure_bind]

/-- A result that is stuck, or that panics, ends the body. -/
theorem liftR_stuck_bind {α β : Type} (K : α → StateT Frame M β) :
    liftR (stuck : Result α) >>= K = liftR stuck := by
  apply StateT.ext; intro fr
  rw [liftR, liftMem_bind_run, LawfulBody.stuck_bind]
  simp only [liftR, liftMem, StateT.run_lift, LawfulBody.stuck_bind]

theorem liftR_throw_bind {α β : Type} (e : Zig.Error) (K : α → StateT Frame M β) :
    liftR (throw e : Result α) >>= K = liftR (throw e) := by
  apply StateT.ext; intro fr
  rw [liftR, liftMem_bind_run, LawfulBody.throw_bind]
  simp only [liftR, liftMem, StateT.run_lift, LawfulBody.throw_bind]

namespace UbM

/-- A silent step before, and none after: if every continuation of the step is below `y`, the
step and its continuation are. The rule of a rewrite that drops an instruction nobody reads. -/
theorem silent {α β : Type} {x : MemM α} (hx : Silent x) {k : α → M β} {y : M β}
    (hk : ∀ a, UbM (k a) y) : UbM (BodyMonad.mem x >>= k) y := by
  refine ext_startAt fun m => ?_
  rw [startAt_mem]
  rcases hx m with h | h | ⟨a, h⟩ <;> rw [h]
  · exact stuck _
  · exact illegal _
  · exact (hk a).startAt m

/-- Two memory steps before against one after (`UbR.bind_pair`). -/
theorem bind_pair {α β γ : Type} {E : MemM α} {L : α → MemM β} {P : MemM β}
    {Kb : α → β → M γ} {Ka : β → M γ} (h : UbM (E >>= L) P)
    (hK : ∀ v w, UbM (Kb v w) (Ka w)) :
    UbM (BodyMonad.mem E >>= fun v => BodyMonad.mem (L v) >>= Kb v) (BodyMonad.mem P >>= Ka) := by
  refine ext_startAt fun m => ?_
  have hm := ubM_memM.mp h m
  unfold UbR at hm
  rw [StateT.run_bind, ExceptT.run_bind] at hm
  rw [startAt_mem, startAt_mem]
  rcases hE : (E.run m).run with _ | e | ⟨v, m₁⟩ <;> rw [hE] at hm
  · exact stuck _
  · rcases hm with hm | hm | hm
    · cases hm
    · cases hm; exact illegal _
    · rw [← hm]; exact refl _
  · show UbM (Sem.startAt m₁ (BodyMonad.mem (L v) >>= Kb v)) _
    replace hm : UbOut ((L v).run m₁).run (P.run m).run := hm
    rw [startAt_mem]
    rcases hm with hm | hm | hm
    · rw [hm]; exact stuck _
    · rw [hm]; exact illegal _
    · rw [hm]
      rcases (P.run m).run with _ | e | ⟨w, m₂⟩
      · exact refl _
      · exact refl _
      · exact (hK v w).startAt m₂

end UbM

namespace Ub

theorem refl {α : Type} (x : StateT Frame M α) : Ub x x := fun _ => UbM.refl _

theorem trans {α : Type} {x y z : StateT Frame M α} (h₁ : Ub x y) (h₂ : Ub y z) : Ub x z :=
  fun fr => UbM.trans (h₁ fr) (h₂ fr)

theorem of_eq {α : Type} {x y : StateT Frame M α} (h : x = y) : Ub x y := h ▸ refl x

theorem of_le {α : Type} {x y : StateT Frame M α} (h : x ⊑ y) : Ub x y := fun fr => UbM.of_le (h fr)

theorem bind {α β : Type} {x y : StateT Frame M α} {k₁ k₂ : α → StateT Frame M β} (hx : Ub x y)
    (hk : ∀ a, Ub (k₁ a) (k₂ a)) : Ub (x >>= k₁) (y >>= k₂) := by
  intro fr
  rw [StateT.run_bind, StateT.run_bind]
  exact UbM.bind (hx fr) fun afr => hk afr.1 afr.2

theorem bind_right {α β : Type} {x : StateT Frame M α} {k₁ k₂ : α → StateT Frame M β}
    (hk : ∀ a, Ub (k₁ a) (k₂ a)) : Ub (x >>= k₁) (x >>= k₂) :=
  bind (refl x) hk

theorem ite {α : Type} {c : Prop} [Decidable c] {x₁ x₂ y₁ y₂ : StateT Frame M α} (h₁ : Ub x₁ y₁)
    (h₂ : Ub x₂ y₂) : Ub (if c then x₁ else x₂) (if c then y₁ else y₂) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact h₁
  · simp only [hc, ↓reduceIte]; exact h₂

theorem liftMem {α : Type} {x y : MemM α} (h : UbM x y) :
    Ub (liftMem x : StateT Frame M α) (liftMem y) := by
  intro fr
  simp only [Sem.liftMem, StateT.run_lift]
  exact UbM.bind h.mem fun _ => UbM.refl _

/-- A memory step that is stuck or illegal on every memory, in a body (`UbM.absorb`). -/
theorem absorb {α β : Type} {x : MemM α}
    (hx : ∀ m, (x.run m).run = none ∨ (x.run m).run = some (.error .illegal))
    (k : α → StateT Frame M β) (y : StateT Frame M β) : Ub (Sem.liftMem x >>= k) y := by
  intro fr
  rw [liftMem_bind_run]
  exact UbM.absorb hx _ _

/-- A silent memory step before and none after, in a body (`UbM.silent`). -/
theorem silent {α β : Type} {x : MemM α} (hx : Silent x) {k : α → StateT Frame M β}
    {y : StateT Frame M β} (hk : ∀ a, Ub (k a) y) : Ub (Sem.liftMem x >>= k) y := by
  intro fr
  rw [liftMem_bind_run]
  exact UbM.silent hx fun a => hk a fr

/-- Two memory steps before against one after, in a body (`UbM.bind_pair`). -/
theorem bind_pair {α β γ : Type} {E : MemM α} {L : α → MemM β} {P : MemM β}
    {Kb : α → β → StateT Frame M γ} {Ka : β → StateT Frame M γ} (h : UbM (E >>= L) P)
    (hK : ∀ v w, Ub (Kb v w) (Ka w)) :
    Ub (Sem.liftMem E >>= fun v => Sem.liftMem (L v) >>= Kb v) (Sem.liftMem P >>= Ka) := by
  intro fr
  simp only [liftMem_bind_run]
  exact UbM.bind_pair h fun v w => hK v w fr

/-- The relation is admissible in its left argument: the motive of `Ub.loop`. -/
theorem admissible_left {α : Type} (y : StateT Frame M α) :
    admissible (fun x : StateT Frame M α => Ub x y) :=
  admissible_pi_apply (fun fr (v : M (α × Frame)) => UbM v (y.run fr))
    fun fr => LawfulBody.noIllegal_adm (y.run fr)

/-- Loops of related bodies are related. -/
theorem loop {ε : Type} {x y : StateT Frame M ε} (again : ε → Bool) (h : Ub x y) :
    Ub (Zig.loop x again) (Zig.loop y again) := by
  apply Zig.loop.fixpoint_induct x again (motive := fun v => Ub v (Zig.loop y again))
  · exact admissible_left _
  · intro l hl
    rw [Zig.loop.eq_1 y again]
    exact bind h fun e => ite hl (refl _)

end Ub

end BodyRules

/-! ## The three relations of a rewrite -/

/-- How the run after a rewrite relates to the run before: equal (`eq`); every behaviour before
is a behaviour after (`le`, the order `⊑` whose bottom is `Sem.stuck`); or that, with illegal
behaviour before also admitted (`ub`, the relation `≼`). -/
inductive Rel where
  | eq
  | le
  | ub
  deriving DecidableEq, Repr

section RelRules
variable {M : Type → Type} {Tgt : Type} [Monad M] [∀ α, CCPO (M α)] [MonoBind M]
  [MonadExceptOf Zig.Error M] [BodyMonad M Tgt]

/-- The relation `r` on the runs of a body monad. -/
def RlM (r : Rel) {α : Type} (x y : M α) : Prop :=
  match r with
  | .eq => x = y
  | .le => x ⊑ y
  | .ub => UbM x y

/-- The relation `r` on bodies. -/
def Rl (r : Rel) {α : Type} (x y : StateT Frame M α) : Prop :=
  match r with
  | .eq => x = y
  | .le => x ⊑ y
  | .ub => Ub x y

variable [LawfulMonad M] [LawfulBody M]

namespace RlM
variable {r : Rel}

theorem refl {α : Type} (x : M α) : RlM r x x := by
  cases r
  · exact rfl
  · exact PartialOrder.rel_refl
  · exact UbM.refl x

theorem bind {α β : Type} {x y : M α} {k₁ k₂ : α → M β} (hx : RlM r x y)
    (hk : ∀ a, RlM r (k₁ a) (k₂ a)) : RlM r (x >>= k₁) (y >>= k₂) := by
  cases r
  · have hx : x = y := hx
    have hk : k₁ = k₂ := funext hk
    rw [hx, hk]
    exact rfl
  · exact PartialOrder.rel_trans (MonoBind.bind_mono_left hx) (MonoBind.bind_mono_right hk)
  · exact UbM.bind hx hk

theorem bind_right {α β : Type} {x : M α} {k₁ k₂ : α → M β} (hk : ∀ a, RlM r (k₁ a) (k₂ a)) :
    RlM r (x >>= k₁) (x >>= k₂) :=
  bind (refl x) hk

end RlM

namespace Rl
variable {r : Rel}

theorem refl {α : Type} (x : StateT Frame M α) : Rl r x x := by
  cases r
  · exact rfl
  · exact PartialOrder.rel_refl
  · exact Ub.refl x

theorem trans {α : Type} {x y z : StateT Frame M α} (h₁ : Rl r x y) (h₂ : Rl r y z) : Rl r x z := by
  cases r
  · exact Eq.trans h₁ h₂
  · exact PartialOrder.rel_trans h₁ h₂
  · exact Ub.trans h₁ h₂

/-- A refinement in `⊑` is in every relation but the equality. -/
theorem of_le (hr : r ≠ .eq) {α : Type} {x y : StateT Frame M α} (h : x ⊑ y) : Rl r x y := by
  cases r
  · exact absurd rfl hr
  · exact h
  · exact Ub.of_le h

theorem bind {α β : Type} {x y : StateT Frame M α} {k₁ k₂ : α → StateT Frame M β} (hx : Rl r x y)
    (hk : ∀ a, Rl r (k₁ a) (k₂ a)) : Rl r (x >>= k₁) (y >>= k₂) := by
  cases r
  · have hx : x = y := hx
    have hk : k₁ = k₂ := funext hk
    rw [hx, hk]
    exact rfl
  · exact PartialOrder.rel_trans (MonoBind.bind_mono_left hx) (MonoBind.bind_mono_right hk)
  · exact Ub.bind hx hk

theorem bind_right {α β : Type} {x : StateT Frame M α} {k₁ k₂ : α → StateT Frame M β} (hk : ∀ a, Rl r (k₁ a) (k₂ a)) :
    Rl r (x >>= k₁) (x >>= k₂) :=
  bind (refl x) hk

theorem ite {α : Type} {c : Prop} [Decidable c] {x₁ x₂ y₁ y₂ : StateT Frame M α} (h₁ : Rl r x₁ y₁)
    (h₂ : Rl r x₂ y₂) : Rl r (if c then x₁ else x₂) (if c then y₁ else y₂) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact h₁
  · simp only [hc, ↓reduceIte]; exact h₂

theorem loop {ε : Type} {x y : StateT Frame M ε} (again : ε → Bool) (h : Rl r x y) :
    Rl r (Zig.loop x again) (Zig.loop y again) := by
  cases r
  · have h : x = y := h
    rw [h]
    exact rfl
  · exact monotone_loopOf (M := StateT Frame M) (fun x => x) again (fun _ _ h => h) x y h
  · exact Ub.loop again h

/-- One loop iteration of related bodies, in two contexts with one program and one function
name: the tick policy reads nothing else of a context. -/
theorem iteration (c c' : Ctx M) (hp : c'.prog = c.prog) (hn : c'.func.name = c.func.name)
    {α : Type} {x y : StateT Frame M α} (h : Rl r x y) : Rl r (Sem.iteration c x) (Sem.iteration c' y) := by
  by_cases ht : c.prog.ticked c.func.name = true
  · simp only [Sem.iteration, hp, hn, ht, ↓reduceIte]
    exact bind_right fun _ => h
  · simp only [Sem.iteration, hp, hn, ht, Bool.false_eq_true, ↓reduceIte]
    exact h

/-- A frame's run of related bodies. -/
theorem run {α : Type} {x y : StateT Frame M α} (h : Rl r x y) (fr : Frame) : RlM r (x.run fr) (y.run fr) := by
  cases r
  · have h : x = y := h
    rw [h]
    exact rfl
  · exact h fr
  · exact h fr

end Rl

/-- A stuck step is below every computation. -/
theorem stuck_le {α β : Type} (k : α → StateT Frame M β) (y : StateT Frame M β) :
    liftMem (StateT.lift (stuck : Result α)) >>= k ⊑ y := by
  intro fr
  show (liftMem (StateT.lift (stuck : Result α)) >>= k).run fr ⊑ y.run fr
  rw [liftMem_bind_run, LawfulBody.stuck_bind]
  exact LawfulBody.stuck_le _

/-- A stuck body is related to every body by a refinement. -/
theorem Rl.bot {r : Rel} (hr : r ≠ .eq) {β : Type} (y : StateT Frame M β) : Rl r (liftR (stuck : Result β)) y :=
  Rl.of_le hr (liftR_stuck_bind (M := M) (fun _ : β => y) ▸ stuck_le (α := β) _ y)

/-- A stuck step is related to every computation by a refinement. -/
theorem Rl.stuck {r : Rel} (hr : r ≠ .eq) {α β : Type} (k : α → StateT Frame M β) (y : StateT Frame M β) :
    Rl r (liftMem (StateT.lift (stuck : Result α)) >>= k) y :=
  Rl.of_le hr (stuck_le k y)

end RelRules

end Air2Lean.Sem
