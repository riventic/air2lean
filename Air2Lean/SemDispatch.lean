import Air2Lean.Sem

/-!
# Labelled switches in certificates

The interpreter keeps the selector of the labelled switch `N` in the frame, in the cell `N`, and writes the
next one where the `switch_dispatch` is (`Sem.execInst`). The generated code returns the exit `.dispatch<N> v`,
and `f.loop<N>` writes `v` to its field when the exit gets there. So after an exit to an *outer* labelled switch
the interpreter's frame is ahead of the generated state by one write, which the exit names: a map `P` of the
exit and the state does that write (`settle P`). A loop's own dispatch is already written, so `P` is
the identity on every exit that repeats the loop, and then it commutes with the whole loop (`loop_settle`).

The rules below are those of `Sem.lean` (`loop_comm`, `ok_transfer`, …) for bodies that agree up to `P`, and the
exits of `execDispatch`. They hold for every loop, plain or labelled, of a function with labelled switches.
-/

namespace Air2Lean.Sem

/-- `y`, with the writes that its exit stands for done (`P`). -/
def settle {M : Type → Type} [Monad M] {σ ε : Type} (P : ε → σ → σ) (y : StateT σ M ε) : StateT σ M ε :=
  fun s => (fun r => (r.1, P r.1 r.2)) <$> y.run s

theorem settle_run {M : Type → Type} [Monad M] {σ ε : Type} (P : ε → σ → σ) (y : StateT σ M ε) (s : σ) :
    (settle P y).run s = (fun r => (r.1, P r.1 r.2)) <$> y.run s := rfl

section Settle
open Lean.Order

variable {M : Type → Type} [Monad M] [LawfulMonad M] [∀ α, CCPO (M α)] [MonoBind M] {σ ε : Type}

/-- The writes of the exits commute with a loop if an exit that repeats it stands for none. -/
theorem loop_settle (hadm : ∀ (f : ε × σ → ε × σ) (k : M (ε × σ)), admissible (fun x : M (ε × σ) => f <$> x ⊑ k))
    (P : ε → σ → σ) (y : StateT σ M ε) (a : ε → Bool) (hP : ∀ e s, a e = true → P e s = s) :
    Zig.loop (settle P y) a = settle P (Zig.loop y a) := by
  -- One round of either loop, from a state.
  have round (l : StateT σ M ε) (s : σ) :
      ((settle P y) >>= fun e => if a e then l else pure e).run s =
        y.run s >>= fun r => if a r.1 then l.run r.2 else pure (r.1, P r.1 r.2) := by
    rw [StateT.run_bind, settle_run, bind_map_left]
    refine bind_congr fun r => ?_
    by_cases h : a r.1 = true
    · simp only [h, ↓reduceIte, hP _ _ h]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
  have settled (l : StateT σ M ε) (s : σ) :
      (settle P (y >>= fun e => if a e then l else pure e)).run s =
        y.run s >>= fun r => if a r.1 then (settle P l).run r.2 else pure (r.1, P r.1 r.2) := by
    rw [settle_run, StateT.run_bind, map_bind]
    refine bind_congr fun r => ?_
    by_cases h : a r.1 = true
    · simp only [h, ↓reduceIte, settle_run]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, map_pure]
  apply PartialOrder.rel_antisymm
  · intro s
    show (Zig.loop (settle P y) a).run s ⊑ (settle P (Zig.loop y a)).run s
    revert s
    apply Zig.loop.fixpoint_induct (settle P y) a
      (motive := fun l => ∀ s, l.run s ⊑ (settle P (Zig.loop y a)).run s)
    · apply admissible_pi; intro s
      exact admissible_apply (fun _ (v : M (ε × σ)) => v ⊑ (settle P (Zig.loop y a)).run s) s (adm_le _)
    · intro l hl s
      rw [Zig.loop.eq_1 y a, settled]
      refine PartialOrder.rel_trans (rel_of_eq (round l s)) (MonoBind.bind_mono_right fun r => ?_)
      split
      · exact hl _
      · exact PartialOrder.rel_refl
  · intro s
    show (settle P (Zig.loop y a)).run s ⊑ (Zig.loop (settle P y) a).run s
    revert s
    apply Zig.loop.fixpoint_induct y a
      (motive := fun l => ∀ s, (settle P l).run s ⊑ (Zig.loop (settle P y) a).run s)
    · apply admissible_pi; intro s
      exact admissible_apply (fun x (v : M (ε × σ)) =>
        (fun r => (r.1, P r.1 r.2)) <$> v ⊑ (Zig.loop (settle P y) a).run x) s (hadm _ _)
    · intro l hl s
      rw [Zig.loop.eq_1 (settle P y) a]
      refine PartialOrder.rel_trans (rel_of_eq (settled l s))
        (PartialOrder.rel_trans (MonoBind.bind_mono_right fun r => ?_) (rel_of_eq (round _ s).symm))
      split
      · exact hl _
      · exact PartialOrder.rel_refl

end Settle

/-- A result with its exit encoded and its state mapped after the writes that the exit stands for. -/
abbrev exitRes {σ₁ σ₂ ε₁ ε₂ : Type} (enc : ε₂ → ε₁) (F : σ₂ → σ₁) (P : ε₂ → σ₂ → σ₂) (r : ε₂ × σ₂) : ε₁ × σ₁ :=
  (enc r.1, F (P r.1 r.2))

section Loops
open Lean.Order

variable {σ₁ σ₂ ε₁ ε₂ : Type} (enc : ε₂ → ε₁) (F : σ₂ → σ₁) (P : ε₂ → σ₂ → σ₂)

/-- `MonoBind Zig.Result` over the order of its `CCPO`, as the loop rules ask for it. -/
private instance : @MonoBind (ExceptT Zig.Error Option) _
    (fun α => @CCPO.toPartialOrder _ (inferInstance : CCPO (ExceptT Zig.Error Option α))) :=
  (inferInstance : MonoBind (ExceptT Zig.Error Option))

theorem settle_map {M : Type → Type} [Monad M] [LawfulMonad M] (y : StateT σ₂ M ε₂) (s : σ₂) :
    mapRes enc F <$> (settle P y).run s = exitRes enc F P <$> y.run s := by
  rw [settle_run, Functor.map_map]

theorem settle_map_mem (y : Zig.MM σ₂ ε₂) (s : σ₂) (m : Zig.Mem) :
    (fun r => (mapRes enc F r.1, r.2)) <$> ((settle P y).run s).run m =
      (fun r => (exitRes enc F P r.1, r.2)) <$> (y.run s).run m := by
  rw [settle_run, StateT.run_map, Functor.map_map]

theorem settle_map_pure (y : Zig.M σ₂ ε₂) (s : σ₂) (m : Zig.Mem) :
    (fun r => (mapRes enc F r, m)) <$> (settle P y).run s = (fun r => (exitRes enc F P r, m)) <$> y.run s := by
  rw [settle_run, Functor.map_map]

variable {enc F P} {a₁ : ε₁ → Bool} {a₂ : ε₂ → Bool} (ha : ∀ e, a₁ (enc e) = a₂ e) (hP : ∀ e s, a₂ e = true → P e s = s)
include ha hP

/-- `loop_comm` up to the writes of the exits. -/
theorem loop_comm_exit {M : Type → Type} {Tgt : Type} [Monad M] [LawfulMonad M] [∀ α, CCPO (M α)] [MonoBind M]
    [BodyMonad M Tgt] [LoopMonad M] {b₁ : StateT σ₁ M ε₁} {b₂ : StateT σ₂ M ε₂}
    (hb : ∀ s, b₁.run (F s) = exitRes enc F P <$> b₂.run s) (s : σ₂) :
    (Zig.loop b₁ a₁).run (F s) = exitRes enc F P <$> (Zig.loop b₂ a₂).run s := by
  rw [loop_comm b₁ (settle P b₂) a₁ a₂ enc F (fun s => (hb s).trans (settle_map enc F P b₂ s).symm) ha s,
    loop_settle LoopMonad.map_adm P b₂ a₂ hP, settle_map]

/-- `loop_comm_pure` up to the writes of the exits. -/
theorem loop_comm_pure_exit {b₁ : Zig.MM σ₁ ε₁} {b₂ : Zig.M σ₂ ε₂}
    (hb : ∀ s m, (b₁.run (F s)).run m = (fun r => (exitRes enc F P r, m)) <$> b₂.run s) (s : σ₂) (m : Zig.Mem) :
    ((Zig.loop b₁ a₁).run (F s)).run m = (fun r => (exitRes enc F P r, m)) <$> (Zig.loop b₂ a₂).run s := by
  rw [loop_comm_pure b₁ (settle P b₂) a₁ a₂ enc F
      (fun s m => (hb s m).trans (settle_map_pure enc F P b₂ s m).symm) ha s m,
    loop_settle (M := ExceptT Zig.Error Option) adm_app0 P b₂ a₂ hP, settle_map_pure]

/-- `loop_comm_run_le` up to the writes of the exits. -/
theorem loop_comm_run_le_exit {b₁ : Zig.MM σ₁ ε₁} {b₂ : Zig.MM σ₂ ε₂}
    (hb : ∀ s m, (fun r => (exitRes enc F P r.1, r.2)) <$> (b₂.run s).run m ⊑ (b₁.run (F s)).run m)
    (s : σ₂) (m : Zig.Mem) :
    (fun r => (exitRes enc F P r.1, r.2)) <$> ((Zig.loop b₂ a₂).run s).run m ⊑
      ((Zig.loop b₁ a₁).run (F s)).run m := by
  have h := loop_comm_run_le b₁ (settle P b₂) a₁ a₂ enc F (fun s m => settle_map_mem enc F P b₂ s m ▸ hb s m) ha s m
  rwa [loop_settle LoopMonad.map_adm P b₂ a₂ hP, settle_map_mem] at h

/-- `loop_comm_pure_le` up to the writes of the exits. -/
theorem loop_comm_pure_le_exit {b₁ : Zig.MM σ₁ ε₁} {b₂ : Zig.M σ₂ ε₂} (m : Zig.Mem)
    (hb : ∀ s, (fun r => (exitRes enc F P r, m)) <$> b₂.run s ⊑ (b₁.run (F s)).run m) (s : σ₂) :
    (fun r => (exitRes enc F P r, m)) <$> (Zig.loop b₂ a₂).run s ⊑ ((Zig.loop b₁ a₁).run (F s)).run m := by
  have h := loop_comm_pure_le b₁ (settle P b₂) a₁ a₂ enc F m (fun s => settle_map_pure enc F P b₂ s m ▸ hb s) ha s
  rwa [loop_settle (M := ExceptT Zig.Error Option) adm_app0 P b₂ a₂ hP, settle_map_pure] at h

end Loops

section Transfer

variable {σ₁ σ₂ ε₁ ε₂ : Type} {Q : ε₁ → Prop} {x₁ : Zig.MM σ₁ ε₁} {enc : ε₂ → ε₁} {F : σ₂ → σ₁} {P : ε₂ → σ₂ → σ₂}
  {s : σ₂} (hok : Ok Q x₁)
include hok

/-- `ok_transfer` up to the writes of the exits. -/
theorem ok_transfer_exit {x₂ : Zig.MM σ₂ ε₂} (heq : x₁.run (F s) = exitRes enc F P <$> x₂.run s) (m : Zig.Mem)
    (r : (ε₂ × σ₂) × Zig.Mem) (hr : ((x₂.run s).run m).run = some (.ok r)) : Q (enc r.1.1) :=
  ok_transfer (x₂ := settle P x₂) (heq.trans (settle_map enc F P x₂ s).symm) hok m ((r.1.1, P r.1.1 r.1.2), r.2)
    (by rw [settle_run, StateT.run_map]; exact Result.map_ok hr)

/-- `ok_transfer_pure` up to the writes of the exits. -/
theorem ok_transfer_pure_exit {x₂ : Zig.M σ₂ ε₂}
    (heq : ∀ m, (x₁.run (F s)).run m = (fun r => (exitRes enc F P r, m)) <$> x₂.run s) (r : ε₂ × σ₂)
    (hr : (x₂.run s).run = some (.ok r)) : Q (enc r.1) :=
  ok_transfer_pure (x₂ := settle P x₂) (fun m => (heq m).trans (settle_map_pure enc F P x₂ s m).symm) hok
    (r.1, P r.1 r.2) (by rw [settle_run]; exact Result.map_ok hr)

open Lean.Order in
/-- `ok_transfer_le` up to the writes of the exits. -/
theorem ok_transfer_le_exit {x₂ : Zig.MM σ₂ ε₂} {m : Zig.Mem}
    (hle : (fun r => (exitRes enc F P r.1, r.2)) <$> (x₂.run s).run m ⊑ (x₁.run (F s)).run m)
    (r : (ε₂ × σ₂) × Zig.Mem) (hr : ((x₂.run s).run m).run = some (.ok r)) : Q (enc r.1.1) :=
  ok_transfer_le (x₂ := settle P x₂) (settle_map_mem enc F P x₂ s m ▸ hle) hok ((r.1.1, P r.1.1 r.1.2), r.2)
    (by rw [settle_run, StateT.run_map]; exact Result.map_ok hr)

open Lean.Order in
/-- `ok_transfer_pure_le` up to the writes of the exits. -/
theorem ok_transfer_pure_le_exit {x₂ : Zig.M σ₂ ε₂} {m : Zig.Mem}
    (hle : (fun r => (exitRes enc F P r, m)) <$> x₂.run s ⊑ (x₁.run (F s)).run m) (r : ε₂ × σ₂)
    (hr : (x₂.run s).run = some (.ok r)) : Q (enc r.1) :=
  ok_transfer_pure_le (x₂ := settle P x₂) (settle_map_pure enc F P x₂ s m ▸ hle) hok (r.1, P r.1 r.2)
    (by rw [settle_run]; exact Result.map_ok hr)

end Transfer

section Dispatch
open Lean.Order

variable {M : Type → Type} {Tgt : Type} [Monad M] [∀ α, CCPO (M α)] [MonoBind M] [BodyMonad M Tgt]

/-- One round of the labelled switch `id`: what `execDispatch` repeats. A certificate states a round's
lemma for it. -/
def execRound (c : Ctx M) (id : InstId) (cases : Array SwitchCase) (el : Array Inst) (env : Env) :
    StateT Frame M Exit :=
  iteration c do
    match (← get).cells id with
    | some x => execSwitch c x cases.toList el env
    | none => liftR stuck

theorem execDispatch_eq (c : Ctx M) (id : InstId) (cases : Array SwitchCase) (el : Array Inst) (env : Env) :
    execDispatch c id cases el env = Zig.loop (execRound c id cases el env) (Exit.again id) := by
  rw [execDispatch]; rfl

/-- `execBody_ok` for a chain of cases. -/
theorem execSwitch_ok [LoopMonad M] [LawfulMonad M] (c : Ctx M) (x : Value) (el : Array Inst) (env : Env)
    (bs ls : List InstId) (he : wfBody bs ls el.toList = true) : ∀ cs, wfCases bs ls cs = true →
      Ok (fun e => exitOk bs ls e = true) (execSwitch c x cs el env)
  | [], _ => by rw [execSwitch]; exact execBody_ok c _ env bs ls he
  | sc :: more, h => by
    simp only [wfCases, Bool.and_eq_true] at h
    rw [execSwitch]
    exact ok_bind fun _ => ok_ite (execBody_ok c _ env bs ls h.1) (execSwitch_ok c x el env bs ls he more h.2)

/-- `execLoop_ok` for a labelled switch: it leaves only to an enclosing block or loop, never by its own
dispatch. -/
theorem execDispatch_ok [LoopMonad M] [LawfulMonad M] (c : Ctx M) (id : InstId) (cases : Array SwitchCase)
    (el : Array Inst) (env : Env) (bs ls : List InstId) (hc : wfCases bs (id :: ls) cases.toList = true)
    (he : wfBody bs (id :: ls) el.toList = true) :
    Ok (fun e => Exit.again id e = false ∧ exitOk bs ls e = true) (execDispatch c id cases el env) := by
  rw [execDispatch_eq]
  refine ok_loop (ok_iteration c (ok_again (ok_bind fun fr => ?_)))
  split
  · exact execSwitch_ok c _ el env bs (id :: ls) he _ hc
  · exact ok_stuck

end Dispatch

end Air2Lean.Sem
