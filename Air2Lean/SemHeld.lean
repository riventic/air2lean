import Air2Lean.SemDefined
import Air2Lean.SemDispatch

/-!
# Loops over defined values, in certificates

A loop's certificate says what one round does from every generated state. A state that holds a tagged union has to be
one that the semantics has, with defined payloads (`Air2Lean/SemDefined.lean`): the round is then only described from
the states with a property `I`, and it has to end in one, with an exit that has the property `J`.

`Has Q x`: two maps that agree at the values with `Q` give the same of the results of `x`. It says that every result has
`Q` (`Has.ok`, `Has.mem`, `Has.tree`), in any monad. A loop has it from its round (`has_loop`), and then the rules of
`Air2Lean/SemDispatch.lean` hold from a state with `I` (`loop_comm_held`, `loop_comm_pure_held`): a loop that starts
there is the loop whose round first replaces a state without `I` (`clamp`, `loop_clamp`).
-/

namespace Air2Lean.Sem

open Lean.Order Zig

/-- Every result of `x` has `Q`. -/
structure Has {M : Type → Type} [Monad M] {α : Type} (Q : α → Prop) (x : M α) : Prop where
  congr {β : Type} (f g : α → β) (h : ∀ r, Q r → f r = g r) : f <$> x = g <$> x

theorem returns_mono {M : Type → Type} {Tgt : Type} [Monad M] [LawfulMonad M] [∀ α, CCPO (M α)] [MonoBind M]
    [BodyMonad M Tgt] [LoopMonad M] {α : Type} {P Q : α → Prop} {x : M α} (h : Returns P x) (e : ∀ r, P r → Q r) :
    Returns Q x := by
  rw [← bind_pure x]
  exact LoopMonad.returns_bind h fun r hr => LoopMonad.returns_pure (e r hr)

section Results
variable {α : Type} {Q : α → Prop} {N : α → α}

theorem Has.ok {x : Result α} (h : Has Q x) {r : α} (hr : x.run = some (.ok r)) : Q r :=
  of_eq_true (map_eq_ok (h.congr Q (fun _ => True) fun _ => eq_true) hr)

theorem Has.mem {x : MemM α} (h : Has Q x) {m : Zig.Mem} {r : α × Zig.Mem} (hr : (x.run m).run = some (.ok r)) :
    Q r.1 := by
  have e := congrArg (fun y : MemM Prop => y.run m) (h.congr Q (fun _ => True) fun _ => eq_true)
  simp only [StateT.run_map] at e
  exact of_eq_true (map_run_eq_ok (F := Q) (G := fun _ => True) (m' := r.2) e hr)

theorem Has.tree {Tgt : Type} [SpawnTargets Tgt] {x : ConcM Tgt α} (h : Has Q x) : Returns Q x :=
  returns_mono (returns_of_maps_eq (h.congr Q (fun _ => True) fun _ => eq_true)) fun _ => of_eq_true

theorem has_returns {M : Type → Type} {Tgt : Type} [Monad M] [LawfulMonad M] [∀ α, CCPO (M α)] [MonoBind M]
    [BodyMonad M Tgt] [LoopMonad M] {x : M α} (h : Returns Q x) : Has Q x where
  congr f g e := by
    rw [map_eq_pure_bind, map_eq_pure_bind]
    exact LoopMonad.returns_congr h fun r hr => congrArg pure (e r hr)

/-- From an equation of the run, as `<g>_defined`: a map `N` changes no result, and what it does not change has `Q`. -/
theorem has_result {x : Result α} (e : N <$> x = x) (hN : ∀ r, N r = r → Q r) : Has Q x where
  congr _ _ h := map_congr_result fun r hr => h r (hN r (map_ok e hr))

theorem has_mem {x : MemM α} (e : ∀ m, (fun r : α × Zig.Mem => (N r.1, r.2)) <$> x.run m = x.run m)
    (hN : ∀ r, N r = r → Q r) : Has Q x :=
  has_returns (LoopMonad.returns_mem (M := MemM) fun m _ hr => hN _ (map_run_ok (e m) hr))

theorem has_tree {Tgt : Type} [SpawnTargets Tgt] {x : ConcM Tgt α} (e : N <$> x = x) (hN : ∀ r, N r = r → Q r) :
    Has Q x := has_returns (returns_mono (returns_of_map_eq e) hN)

open Classical in
theorem Has.and {M : Type → Type} [Monad M] {P : α → Prop} {x : M α} (hp : Has P x) (hq : Has Q x) :
    Has (fun r => P r ∧ Q r) x where
  congr f g e := (hp.congr f (fun r => if P r then f r else g r) fun _ h => (ite_eq_left h).symm).trans <|
    hq.congr _ g fun r h => by
      split
      · exact e r ⟨‹_›, h⟩
      · rfl

theorem returns_and {Tgt : Type} [SpawnTargets Tgt] {P : α → Prop} {x : ConcM Tgt α} (hp : Returns P x)
    (hq : Returns Q x) : Returns (fun r => P r ∧ Q r) x := ((has_returns hp).and (has_returns hq)).tree

end Results

/-! The results of a recursive function have what those of its body have, if the ones of the calls do: the property holds
of the least upper bound of a chain of runs, and of definitions at their arguments (`adm_app`, one for each). -/

theorem has_adm_result {α : Type} (Q : α → Prop) : admissible (fun x : ExceptT Zig.Error Option α => Has Q x) := by
  apply admissible_flatOrder (b := (none : Option (Except Zig.Error α)))
  exact ⟨fun _ _ _ => rfl⟩

theorem has_adm_mem {α : Type} (Q : α → Prop) : admissible (fun x : MemM α => Has Q x) := by
  have e : (fun x : MemM α => Has Q x) = fun x => Returns Q x := funext fun x =>
    propext ⟨fun h => LoopMonad.returns_mem (M := MemM) fun _ _ hr => h.mem hr, has_returns⟩
  rw [e]
  exact LoopMonad.returns_adm Q

theorem has_adm_tree {Tgt : Type} [SpawnTargets Tgt] {α : Type} (Q : α → Prop) :
    admissible (fun x : ConcM Tgt α => Has Q x) := by
  have e : (fun x : ConcM Tgt α => Has Q x) = fun x => Returns Q x := funext fun _ => propext ⟨Has.tree, has_returns⟩
  rw [e]
  exact LoopMonad.returns_adm Q

theorem adm_app {α β : Type} [CCPO β] {P : β → Prop} (h : admissible P) (x : α) : admissible (fun g : α → β => P (g x)) :=
  admissible_apply (fun _ y => P y) x h

/-! Where a loop is rewritten, its state and what it captures are the decodings of values of the frame and the
environment that are encodings: they are defined. -/

theorem env_defined {α : Type} {g : α → Value} {d : Value → α} {env : Env} {k : InstId} {t : TyId}
    (h : env k = some (t, g (d (env.val k)))) : d (g (d (env.val k))) = d (env.val k) :=
  have e : ∀ v, env k = some (t, v) → v = env.val k := fun v h => by simp only [Env.val, h]
  congrArg d (e _ h)

theorem cell_defined {α : Type} {g : α → Value} {d : Value → α} {st : Frame} {k : InstId}
    (h : st.cells k = some (g (d (st.cell k)))) : d (g (d (st.cell k))) = d (st.cell k) :=
  have e : ∀ v, st.cells k = some v → v = st.cell k := fun v h => by simp only [Frame.cell, h, Option.getD_some]
  congrArg d (e _ h)

section Loops

variable {M : Type → Type} [Monad M] [LawfulMonad M] [∀ α, CCPO (M α)] [MonoBind M] {σ ε : Type} {I : σ → Prop}
  {J : ε → Prop}

open Classical in
/-- The state `s` if it has `I`, and otherwise `s₀`. -/
noncomputable def clamp (I : σ → Prop) (s₀ s : σ) : σ := if I s then s else s₀

theorem clamp_of {s₀ s : σ} (h : I s) : clamp I s₀ s = s := ite_eq_left h

theorem clamp_has {s₀ : σ} (h : I s₀) (s : σ) : I (clamp I s₀ s) := by
  unfold clamp
  split <;> assumption

/-- The loop of `b`, each round from a state with `I`. -/
noncomputable def clamped (I : σ → Prop) (s₀ : σ) (b : StateT σ M ε) : StateT σ M ε := fun s => b.run (clamp I s₀ s)

omit [Monad M] [LawfulMonad M] [∀ α, CCPO (M α)] [MonoBind M] in
theorem clamped_run {s₀ s : σ} {b : StateT σ M ε} (h : I s) : (clamped I s₀ b).run s = b.run s :=
  congrArg b.run (clamp_of h)

private theorem loop_le {b b' : StateT σ M ε} (a : ε → Bool) (e : ∀ s, I s → b.run s = b'.run s)
    (hk : ∀ s, I s → Has (fun r => J r.1 ∧ I r.2) (b.run s)) :
    ∀ s, I s → (Zig.loop b a).run s ⊑ (Zig.loop b' a).run s := by
  apply Zig.loop.fixpoint_induct b a (motive := fun l => ∀ s, I s → l.run s ⊑ (Zig.loop b' a).run s)
  · apply admissible_pi; intro s
    apply admissible_pi; intro _
    exact admissible_apply (fun _ (v : M (ε × σ)) => v ⊑ (Zig.loop b' a).run s) s (adm_le _)
  · intro l hl s hs
    rw [Zig.loop.eq_1 b' a]
    show (b >>= fun e => if a e then l else pure e).run s ⊑ (b' >>= fun e => if a e then Zig.loop b' a else pure e).run s
    have h := (hk s hs).congr (fun r => r) (fun r => (r.1, clamp I s r.2)) fun r hr => Prod.ext rfl (clamp_of hr.2).symm
    rw [id_map'] at h
    rw [StateT.run_bind, StateT.run_bind, ← e s hs, h, bind_map_left, bind_map_left]
    refine MonoBind.bind_mono_right fun r => ?_
    dsimp only
    split
    · exact hl _ (clamp_has hs _)
    · exact PartialOrder.rel_refl

/-- A loop whose rounds keep `I` is the loop that replaces the other states. -/
theorem loop_clamp {b : StateT σ M ε} (a : ε → Bool) (hk : ∀ s, I s → Has (fun r => J r.1 ∧ I r.2) (b.run s))
    {s : σ} (hs : I s) : (Zig.loop (clamped I s b) a).run s = (Zig.loop b a).run s :=
  have e : ∀ t, I t → (clamped I s b).run t = b.run t := fun _ => clamped_run
  PartialOrder.rel_antisymm (loop_le a e (fun t ht => e t ht ▸ hk t ht) s hs) (loop_le a (fun t ht => (e t ht).symm) hk s hs)

/-- The results of a loop have what those of its rounds have. `hadm`: as in `loop_settle`. -/
theorem has_loop (hadm : ∀ {α β : Type} (f : α → β) (k : M β), admissible (fun x : M α => f <$> x ⊑ k))
    {b : StateT σ M ε} (a : ε → Bool) (hk : ∀ s, I s → Has (fun r => J r.1 ∧ I r.2) (b.run s)) :
    ∀ s, I s → Has (fun r => J r.1 ∧ I r.2) ((Zig.loop b a).run s) := by
  have le {β : Type} (f g : ε × σ → β) (e : ∀ r, (J r.1 ∧ I r.2) → f r = g r) :
      ∀ s, I s → f <$> (Zig.loop b a).run s ⊑ g <$> (Zig.loop b a).run s := by
    apply Zig.loop.fixpoint_induct b a (motive := fun l => ∀ s, I s → f <$> l.run s ⊑ g <$> (Zig.loop b a).run s)
    · apply admissible_pi; intro s
      apply admissible_pi; intro _
      exact admissible_apply (fun _ (v : M (ε × σ)) => f <$> v ⊑ g <$> (Zig.loop b a).run s) s (hadm _ _)
    · intro l hl s hs
      rw [Zig.loop.eq_1 b a]
      show f <$> (b >>= fun e => if a e then l else pure e).run s ⊑
        g <$> (b >>= fun e => if a e then Zig.loop b a else pure e).run s
      rw [StateT.run_bind, StateT.run_bind, map_bind, map_bind]
      -- The value of a result after the round, if the result has the property.
      have h := (hk s hs).congr (fun r => r) (fun r => (r.1, clamp I s r.2)) fun r hr => Prod.ext rfl (clamp_of hr.2).symm
      rw [id_map'] at h
      have last := (hk s hs).congr (fun r => if a r.1 then f <$> l.run r.2 else pure (f r))
        (fun r => if a r.1 then f <$> l.run (clamp I s r.2) else pure (g r)) fun r hr => by
          rw [clamp_of hr.2, e r hr]
      have round (k : ε × σ → M β) : b.run s >>= k = (k <$> b.run s) >>= id := by rw [bind_map_left]; rfl
      have lhs : (b.run s >>= fun r => f <$> (if a r.1 then l else pure r.1).run r.2) =
          b.run s >>= fun r => if a r.1 then f <$> l.run (clamp I s r.2) else pure (g r) := by
        rw [round fun r => if a r.1 then f <$> l.run (clamp I s r.2) else pure (g r), ← last, ← round]
        refine bind_congr fun r => ?_
        split <;> simp only [StateT.run_pure, map_pure]
      have rhs : (b.run s >>= fun r => g <$> (if a r.1 then Zig.loop b a else pure r.1).run r.2) =
          b.run s >>= fun r => if a r.1 then g <$> (Zig.loop b a).run (clamp I s r.2) else pure (g r) := by
        rw [round fun r => if a r.1 then g <$> (Zig.loop b a).run (clamp I s r.2) else pure (g r),
          ← (hk s hs).congr (fun r => if a r.1 then g <$> (Zig.loop b a).run r.2 else pure (g r)) _ fun r hr => by
            rw [clamp_of hr.2], ← round]
        refine bind_congr fun r => ?_
        split <;> simp only [StateT.run_pure, map_pure]
      refine PartialOrder.rel_trans (rel_of_eq lhs) (PartialOrder.rel_trans (MonoBind.bind_mono_right fun r => ?_)
        (rel_of_eq rhs.symm))
      split
      · exact hl _ (clamp_has hs _)
      · exact PartialOrder.rel_refl
  exact fun s hs => ⟨fun f g e => PartialOrder.rel_antisymm (le f g e s hs) (le g f (fun r hr => (e r hr).symm) s hs)⟩

end Loops

section Comm

variable {σ₁ σ₂ ε₁ ε₂ : Type} {enc : ε₂ → ε₁} {F : σ₂ → σ₁} {P : ε₂ → σ₂ → σ₂} {a₁ : ε₁ → Bool} {a₂ : ε₂ → Bool}
  {I : σ₂ → Prop} {J : ε₂ → Prop}

/-- `MonoBind Zig.Result` over the order of its `CCPO`, as the loop rules ask for it. -/
private instance : @MonoBind (ExceptT Zig.Error Option) _
    (fun α => @CCPO.toPartialOrder _ (inferInstance : CCPO (ExceptT Zig.Error Option α))) :=
  (inferInstance : MonoBind (ExceptT Zig.Error Option))

/-- The writes of an exit, from a state with `I`, in the semantics' state. -/
private theorem exitRes_clamp (hPI : ∀ e s, J e → I s → I (P e s)) (s₀ : σ₂) (r : ε₂ × σ₂) (h : J r.1 ∧ I r.2) :
    exitRes enc (F ∘ clamp I s₀) P r = exitRes enc F P r :=
  congrArg (fun t => (enc r.1, F t)) (clamp_of (hPI _ _ h.1 h.2))

/-- `loop_comm_exit` from a state with `I`, which the rounds keep. -/
theorem loop_comm_held {M : Type → Type} {Tgt : Type} [Monad M] [LawfulMonad M] [∀ α, CCPO (M α)] [MonoBind M]
    [BodyMonad M Tgt] [LoopMonad M] {b₁ : StateT σ₁ M ε₁} {b₂ : StateT σ₂ M ε₂}
    (hk : ∀ s, I s → Has (fun r => J r.1 ∧ I r.2) (b₂.run s)) (hPI : ∀ e s, J e → I s → I (P e s))
    (ha : ∀ e, a₁ (enc e) = a₂ e) (hP : ∀ e s, a₂ e = true → P e s = s)
    (hb : ∀ s, I s → b₁.run (F s) = exitRes enc F P <$> b₂.run s) {s : σ₂} (hs : I s) :
    (Zig.loop b₁ a₁).run (F s) = exitRes enc F P <$> (Zig.loop b₂ a₂).run s := by
  have h := loop_comm_exit (b₂ := clamped I s b₂) (F := F ∘ clamp I s) ha hP (fun t => by
    have ht := clamp_has hs t
    exact (hb _ ht).trans ((hk _ ht).congr _ _ (exitRes_clamp hPI s)).symm) s
  rw [loop_clamp a₂ hk hs, (has_loop LoopMonad.map_adm a₂ hk s hs).congr _ _ (exitRes_clamp hPI s)] at h
  rwa [Function.comp, clamp_of hs] at h

/-- `loop_comm_pure_exit` from a state with `I`, which the rounds keep. -/
theorem loop_comm_pure_held {b₁ : Zig.MM σ₁ ε₁} {b₂ : Zig.M σ₂ ε₂}
    (hk : ∀ s, I s → Has (fun r => J r.1 ∧ I r.2) (b₂.run s)) (hPI : ∀ e s, J e → I s → I (P e s))
    (ha : ∀ e, a₁ (enc e) = a₂ e) (hP : ∀ e s, a₂ e = true → P e s = s)
    (hb : ∀ s, I s → ∀ m, (b₁.run (F s)).run m = (fun r => (exitRes enc F P r, m)) <$> b₂.run s) {s : σ₂} (hs : I s)
    (m : Zig.Mem) :
    ((Zig.loop b₁ a₁).run (F s)).run m = (fun r => (exitRes enc F P r, m)) <$> (Zig.loop b₂ a₂).run s := by
  have e (r : ε₂ × σ₂) (h : J r.1 ∧ I r.2) : (exitRes enc (F ∘ clamp I s) P r, m) = (exitRes enc F P r, m) :=
    congrArg (·, m) (exitRes_clamp hPI s r h)
  have h := loop_comm_pure_exit (b₂ := clamped I s b₂) (F := F ∘ clamp I s) ha hP (fun t m => by
    have ht := clamp_has hs t
    exact (hb _ ht m).trans ((hk _ ht).congr _ _ fun r h => congrArg (·, m) (exitRes_clamp hPI s r h)).symm) s m
  rw [loop_clamp (M := ExceptT Zig.Error Option) a₂ hk hs,
    (has_loop (M := ExceptT Zig.Error Option) adm_app0 a₂ hk s hs).congr _ _ e] at h
  rwa [Function.comp, clamp_of hs] at h

end Comm

end Air2Lean.Sem
