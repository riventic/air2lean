import Air2Lean.SemRun

/-!
# Loops in certificates

A certificate relates the semantics' loop (`execLoop`, `execDispatch`: over the frame) to the generated `f.loop<n>`
(over `f`'s `Locals`) by a map `F` of the generated state to the frame (`loop_comm`). `F` has the registers. The
generated state has more: the address of each stack block and the value of each read-only copy, which the semantics has
in `Ctx.slots` and in the environment, and which a copy's field has from its store on only.

* **The loop's place in a step.** `loopTo x fr k` is the loop `x` from the frame `fr`, then `k`. `simp` leaves it as it
  is. The rules `loop_bind`, `loop_map` and `loop_self` compare it with the generated loop and what follows that. The
  generated state is the one that the generated code is in: nothing computes it from the frame and the environment, so it
  can have any value in a field that the semantics does not have.
* **The fields that a loop keeps.** `ρ` gives these fields the values that they have before the loop. If no round changes
  them (`mapRes id ρ <$> b.run (ρ s) = b.run (ρ s)`), then the loop does not (`loop_kept`), and its rounds
  need a lemma only from the states with these values. So the lemma of a round can say what a field holds, and what
  follows the loop reads it.
-/

namespace Air2Lean.Sem.Cert

open Zig hiding Env
open Lean.Order

section Kept

variable {M : Type → Type} [Monad M] {σ ε : Type}

/-- `b` from the state with the fields that `ρ` sets. -/
def atKept (ρ : σ → σ) (b : StateT σ M ε) : StateT σ M ε := fun s => b.run (ρ s)

/-- The equation of a round, for `atKept`. Without it, the unifier unfolds the whole body to compare it with `atKept`. -/
theorem round_kept {α : Type} {x : M α} {f : ε × σ → α} {b : StateT σ M ε} {ρ : σ → σ} {s : σ}
    (h : x = f <$> b.run (ρ s)) : x = f <$> (atKept ρ b).run s := h

variable [LawfulMonad M] [∀ α, CCPO (M α)] [MonoBind M]

/-- A loop whose rounds keep the fields that `ρ` sets, from a state with these values: it is the loop of the round that
starts with them, and it keeps them. -/
theorem loop_kept_of (hadm : ∀ (f : ε × σ → ε × σ) (k : M (ε × σ)), admissible (fun x : M (ε × σ) => f <$> x ⊑ k))
    {b : StateT σ M ε} {a : ε → Bool} {ρ : σ → σ} (hρ : ∀ s, ρ (ρ s) = ρ s)
    (hb : ∀ s, mapRes id ρ <$> b.run (ρ s) = b.run (ρ s)) (s : σ) :
    (Zig.loop (atKept ρ b) a).run (ρ s) = (Zig.loop b a).run (ρ s) ∧
      mapRes id ρ <$> (Zig.loop b a).run (ρ s) = (Zig.loop b a).run (ρ s) := by
  have round (l : StateT σ M ε) (s : σ) : (b >>= fun e => if a e then l else pure e).run (ρ s) =
      b.run (ρ s) >>= fun r => if a r.1 then l.run (ρ r.2) else pure (r.1, ρ r.2) := by
    rw [StateT.run_bind]
    conv => lhs; rw [← hb s]
    rw [bind_map_left]
    refine bind_congr fun r => ?_
    by_cases h : a r.1 = true <;> simp only [id, h, Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
  have start (f : ε → StateT σ M ε) (s : σ) :
      (atKept ρ b >>= f).run (ρ s) = (b >>= f).run (ρ s) := by
    show b.run (ρ (ρ s)) >>= (fun r => (f r.1).run r.2) = b.run (ρ s) >>= fun r => (f r.1).run r.2
    rw [hρ]
  have mapped (l : StateT σ M ε) (s : σ) : mapRes id ρ <$> (b >>= fun e => if a e then l else pure e).run (ρ s) =
      b.run (ρ s) >>= fun r => if a r.1 then mapRes id ρ <$> l.run (ρ r.2) else pure (r.1, ρ r.2) := by
    rw [round, map_bind]
    refine bind_congr fun r => ?_
    by_cases h : a r.1 = true <;> simp only [mapRes, id, h, Bool.false_eq_true, ↓reduceIte, map_pure, hρ]
  have point (k : M (ε × σ)) (s : σ) : admissible fun l : StateT σ M ε => l.run s ⊑ k :=
    admissible_apply (fun _ (v : M (ε × σ)) => v ⊑ k) s (adm_le _)
  constructor
  · apply PartialOrder.rel_antisymm
    · revert s
      apply Zig.loop.fixpoint_induct (atKept ρ b) a
        (motive := fun l => ∀ s, l.run (ρ s) ⊑ (Zig.loop b a).run (ρ s))
      · exact admissible_pi _ fun s => point _ _
      · intro l hl s
        rw [Zig.loop.eq_1 b a]
        refine PartialOrder.rel_trans (rel_of_eq ((start _ s).trans (round l s)))
          (PartialOrder.rel_trans (MonoBind.bind_mono_right fun r => ?_) (rel_of_eq (round _ s).symm))
        split
        · exact hl _
        · exact PartialOrder.rel_refl
    · revert s
      apply Zig.loop.fixpoint_induct b a
        (motive := fun l => ∀ s, l.run (ρ s) ⊑ (Zig.loop (atKept ρ b) a).run (ρ s))
      · exact admissible_pi _ fun s => point _ _
      · intro l hl s
        rw [Zig.loop.eq_1 (atKept ρ b) a]
        refine PartialOrder.rel_trans (rel_of_eq (round l s))
          (PartialOrder.rel_trans (MonoBind.bind_mono_right fun r => ?_) (rel_of_eq ((start _ s).trans (round _ s)).symm))
        split
        · exact hl _
        · exact PartialOrder.rel_refl
  · apply PartialOrder.rel_antisymm
    · revert s
      apply Zig.loop.fixpoint_induct b a
        (motive := fun l => ∀ s, mapRes id ρ <$> l.run (ρ s) ⊑ (Zig.loop b a).run (ρ s))
      · exact admissible_pi _ fun s =>
          admissible_apply (fun _ (v : M (ε × σ)) => mapRes id ρ <$> v ⊑ (Zig.loop b a).run (ρ s)) (ρ s) (hadm _ _)
      · intro l hl s
        rw [Zig.loop.eq_1 b a]
        refine PartialOrder.rel_trans (rel_of_eq (mapped l s))
          (PartialOrder.rel_trans (MonoBind.bind_mono_right fun r => ?_) (rel_of_eq (round _ s).symm))
        split
        · exact hl _
        · exact PartialOrder.rel_refl
    · revert s
      apply Zig.loop.fixpoint_induct b a
        (motive := fun l => ∀ s, l.run (ρ s) ⊑ mapRes id ρ <$> (Zig.loop b a).run (ρ s))
      · exact admissible_pi _ fun s => point _ _
      · intro l hl s
        rw [Zig.loop.eq_1 b a]
        refine PartialOrder.rel_trans (rel_of_eq (round l s))
          (PartialOrder.rel_trans (MonoBind.bind_mono_right fun r => ?_) (rel_of_eq (mapped _ s).symm))
        split
        · exact hl _
        · exact PartialOrder.rel_refl

end Kept

/-- `loop_kept_of` in the monad of a body. -/
theorem loop_kept {M : Type → Type} {Tgt : Type} [Monad M] [LawfulMonad M] [∀ α, CCPO (M α)] [MonoBind M]
    [BodyMonad M Tgt] [LoopMonad M] {σ ε : Type} {b : StateT σ M ε} {a : ε → Bool} {ρ : σ → σ}
    (hρ : ∀ s, ρ (ρ s) = ρ s) (hb : ∀ s, mapRes id ρ <$> b.run (ρ s) = b.run (ρ s)) (s : σ) :
    (Zig.loop (atKept ρ b) a).run (ρ s) = (Zig.loop b a).run (ρ s) ∧
      mapRes id ρ <$> (Zig.loop b a).run (ρ s) = (Zig.loop b a).run (ρ s) :=
  loop_kept_of LoopMonad.map_adm hρ hb s

/-- `MonoBind Zig.Result` over the order of its `CCPO`, as the loop rules ask for it. -/
private instance : @MonoBind (ExceptT Zig.Error Option) _
    (fun α => @CCPO.toPartialOrder _ (inferInstance : CCPO (ExceptT Zig.Error Option α))) :=
  (inferInstance : MonoBind (ExceptT Zig.Error Option))

/-- `loop_kept_of` for a function without memory. -/
theorem loop_kept_pure {σ ε : Type} {b : Zig.M σ ε} {a : ε → Bool} {ρ : σ → σ}
    (hρ : ∀ s, ρ (ρ s) = ρ s) (hb : ∀ s, mapRes id ρ <$> b.run (ρ s) = b.run (ρ s)) (s : σ) :
    (Zig.loop (atKept ρ b) a).run (ρ s) = (Zig.loop b a).run (ρ s) ∧
      mapRes id ρ <$> (Zig.loop b a).run (ρ s) = (Zig.loop b a).run (ρ s) :=
  loop_kept_of (M := ExceptT Zig.Error Option) adm_app0 hρ hb s

/-! ## Two sides that start with the same generated loop `y`, which keeps what `g` sets -/

section Same
variable {M : Type → Type} [Monad M] [LawfulMonad M] {α β : Type} {y : M α} {g : α → α}

theorem kept_bind (hg : g <$> y = y) {k₁ k₂ : α → M β} (h : ∀ r, k₁ (g r) = k₂ (g r)) : y >>= k₁ = y >>= k₂ := by
  rw [← hg, bind_map_left, bind_map_left]
  exact bind_congr h

theorem kept_map (hg : g <$> y = y) {f₁ f₂ : α → β} (h : ∀ r, f₁ (g r) = f₂ (g r)) : f₁ <$> y = f₂ <$> y := by
  rw [← hg, Functor.map_map, Functor.map_map]
  exact congrArg (· <$> y) (funext h)

theorem kept_self (hg : g <$> y = y) {f : α → α} (h : ∀ r, f (g r) = g r) : f <$> y = y := by
  have : f <$> (g <$> y) = g <$> y := by
    rw [Functor.map_map]
    exact congrArg (· <$> y) (funext h)
  rwa [hg] at this

end Same

/-- What `y` keeps, its run from a memory does. -/
theorem kept_run {α : Type} {y : MemM α} {g : α → α} (hg : g <$> y = y) (m : Zig.Mem) :
    (fun r => (g r.1, r.2)) <$> y.run m = y.run m := by rw [← StateT.run_map, hg]

/-! ## The semantics' loop and the generated one -/

section Step
variable {M : Type → Type} {Tgt α β γ : Type} [Monad M]

/-- The loop `x` of the semantics from the frame `fr`, then `k`. -/
def loopTo (x : StateT Frame M Exit) (fr : Frame) (k : Exit → Frame → M β) : M β := after (x.run fr) k

theorem after_loop [∀ α, CCPO (M α)] [MonoBind M] [BodyMonad M Tgt] (c : Ctx M) (id : InstId) (b : Array Inst)
    (env : Env) (fr : Frame) (k : Exit → Frame → M β) :
    after ((execLoop c id b env).run fr) k = loopTo (execLoop c id b env) fr k := rfl

theorem after_dispatch [∀ α, CCPO (M α)] [MonoBind M] [BodyMonad M Tgt] (c : Ctx M) (id : InstId)
    (cases : Array SwitchCase) (el : Array Inst) (env : Env) (fr : Frame) (k : Exit → Frame → M β) :
    after ((execDispatch c id cases el env).run fr) k = loopTo (execDispatch c id cases el env) fr k := rfl

variable [LawfulMonad M]

theorem after_loopTo {σ : Type} (x : StateT Frame M Exit) (fr : Frame) (f : Exit → Frame → M (α × σ)) (k : α → σ → M β) :
    after (lead (loopTo x fr f)) k = loopTo x fr fun e fr => after (lead (f e fr)) k := after_after (x.run fr) f k

theorem loopTo_then (x : StateT Frame M Exit) (fr : Frame) (k : Exit → Frame → M β) (f : β → M γ) :
    loopTo x fr k >>= f = loopTo x fr fun e fr => k e fr >>= f := bind_assoc ..

theorem map_loopTo (x : StateT Frame M Exit) (fr : Frame) (k : Exit → Frame → M β) (f : β → γ) :
    f <$> loopTo x fr k = loopTo x fr fun e fr => f <$> k e fr := map_bind ..

/-- A loop that nothing follows: the end of a round of an outer loop. -/
theorem loop_alone {x : StateT Frame M Exit} {fr : Frame} {y : M (Exit × Frame)}
    (h : loopTo x fr (fun e fr => pure (e, fr)) = y) : x.run fr = y := (bind_pure _).symm.trans h

theorem loop_alone_mem {x : StateT Frame MemM Exit} {fr : Frame} {m : Zig.Mem} {y : Result ((Exit × Frame) × Zig.Mem)}
    (h : (loopTo x fr (fun e fr => pure (e, fr))).run m = y) : (x.run fr).run m = y :=
  (congrArg (StateT.run · m) (bind_pure (x.run fr)).symm).trans h

end Step

section Tree
variable {M : Type → Type} {Tgt α β : Type} [Monad M] [LawfulMonad M] [∀ α, CCPO (M α)] [MonoBind M] [BodyMonad M Tgt]
  [LoopMonad M] {x : StateT Frame M Exit} {fr : Frame} {y : M α} {res : α → Exit × Frame} {Q : α → Prop} {g : α → α}
  (h : x.run fr = res <$> y) (hQ : Returns Q y) (hg : g <$> y = y)
include h hQ hg

/-- A loop on both sides: the continuations agree on the results `r` that the loop has (`Q`), with the fields that it
keeps (`g`). -/
theorem loop_bind {k : Exit → Frame → M β} {k₂ : α → M β}
    (hk : ∀ r, Q r → k (res (g r)).1 (res (g r)).2 = k₂ (g r)) : loopTo x fr k = y >>= k₂ :=
  calc after (x.run fr) k = y >>= fun r => k (res r).1 (res r).2 := by rw [after, h, bind_map_left]
    _ = (g <$> y) >>= fun r => k (res r).1 (res r).2 := by rw [hg]
    _ = y >>= fun r => k (res (g r)).1 (res (g r)).2 := bind_map_left ..
    _ = y >>= fun r => k₂ (g r) := LoopMonad.returns_congr hQ hk
    _ = (g <$> y) >>= k₂ := (bind_map_left ..).symm
    _ = y >>= k₂ := by rw [hg]

theorem loop_map {k : Exit → Frame → M β} {f : α → β}
    (hk : ∀ r, Q r → k (res (g r)).1 (res (g r)).2 = pure (f (g r))) : loopTo x fr k = f <$> y := by
  rw [map_eq_pure_bind]; exact loop_bind h hQ hg hk

theorem loop_self {k : Exit → Frame → M α}
    (hk : ∀ r, Q r → k (res (g r)).1 (res (g r)).2 = pure (g r)) : loopTo x fr k = y :=
  (loop_bind h hQ hg (k₂ := pure) hk).trans (bind_pure y)

end Tree

section Run
variable {α β : Type} {x : StateT Frame MemM Exit} {fr : Frame} {m : Zig.Mem} {res : α → Exit × Frame} {g : α → α}

section Memory
variable {y : MemM α} {Q : α × Zig.Mem → Prop} (h : x.run fr = res <$> y) (hQ : ∀ r, (y.run m).run = some (.ok r) → Q r)
  (hg : g <$> y = y)
include h hQ hg

/-- `loop_bind` for the runs from a memory. -/
theorem loop_bind_mem {k : Exit → Frame → MemM β} {k₂ : α × Zig.Mem → Result (β × Zig.Mem)}
    (hk : ∀ r, Q r → (k (res (g r.1)).1 (res (g r.1)).2).run r.2 = k₂ (g r.1, r.2)) :
    (loopTo x fr k).run m = y.run m >>= k₂ :=
  calc (loopTo x fr k).run m = y.run m >>= fun r => (k (res r.1).1 (res r.1).2).run r.2 := by
        rw [loopTo, after, h, bind_map_left]; rfl
    _ = ((fun r => (g r.1, r.2)) <$> y.run m) >>= fun r => (k (res r.1).1 (res r.1).2).run r.2 := by rw [kept_run hg]
    _ = y.run m >>= fun r => (k (res (g r.1)).1 (res (g r.1)).2).run r.2 := bind_map_left ..
    _ = y.run m >>= fun r => k₂ (g r.1, r.2) := bind_congr_ok _ Q hQ hk
    _ = ((fun r => (g r.1, r.2)) <$> y.run m) >>= k₂ := (bind_map_left ..).symm
    _ = y.run m >>= k₂ := by rw [kept_run hg]

theorem loop_map_mem {k : Exit → Frame → MemM β} {f : α × Zig.Mem → β × Zig.Mem}
    (hk : ∀ r, Q r → (k (res (g r.1)).1 (res (g r.1)).2).run r.2 = pure (f (g r.1, r.2))) :
    (loopTo x fr k).run m = f <$> y.run m := by
  rw [map_eq_pure_bind]; exact loop_bind_mem h hQ hg hk

theorem loop_self_mem {k : Exit → Frame → MemM α}
    (hk : ∀ r, Q r → (k (res (g r.1)).1 (res (g r.1)).2).run r.2 = pure (g r.1, r.2)) : (loopTo x fr k).run m = y.run m :=
  (loop_bind_mem h hQ hg (k₂ := pure) hk).trans (bind_pure _)

end Memory

section Pure
variable {y : Result α} {Q : α → Prop} (h : x.run fr = StateT.lift (res <$> y)) (hQ : ∀ r, y.run = some (.ok r) → Q r)
  (hg : g <$> y = y)
include h hQ hg

/-- `loop_bind` for a function without memory. -/
theorem loop_bind_pure {k : Exit → Frame → MemM β} {k₂ : α → Result (β × Zig.Mem)}
    (hk : ∀ r, Q r → (k (res (g r)).1 (res (g r)).2).run m = k₂ (g r)) : (loopTo x fr k).run m = y >>= k₂ :=
  calc (loopTo x fr k).run m = y >>= fun r => (k (res r).1 (res r).2).run m := by
        rw [loopTo, after, h, StateT.run_bind, StateT.run_lift, bind_assoc, bind_map_left]
        simp only [pure_bind]
    _ = (g <$> y) >>= fun r => (k (res r).1 (res r).2).run m := by rw [hg]
    _ = y >>= fun r => (k (res (g r)).1 (res (g r)).2).run m := bind_map_left ..
    _ = y >>= fun r => k₂ (g r) := bind_congr_ok _ Q hQ hk
    _ = (g <$> y) >>= k₂ := (bind_map_left ..).symm
    _ = y >>= k₂ := by rw [hg]

theorem loop_map_pure {k : Exit → Frame → MemM β} {f : α → β × Zig.Mem}
    (hk : ∀ r, Q r → (k (res (g r)).1 (res (g r)).2).run m = pure (f (g r))) : (loopTo x fr k).run m = f <$> y := by
  rw [map_eq_pure_bind]; exact loop_bind_pure h hQ hg hk

end Pure

end Run

open Lean Meta Simp in
/-- `simp` leaves a loop and what follows it as they are: the rule of the loop gives the state after it. -/
dsimproc ↓ [air_sem] keepLoop (loopTo _ _ _) := fun e => return .done e

attribute [air_sem ↓] after_loopTo
attribute [air_sem] loopTo_then map_loopTo

end Air2Lean.Sem.Cert
