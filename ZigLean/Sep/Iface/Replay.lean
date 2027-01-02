import ZigLean.External.Callback
import ZigLean.Sep.Fsym.AutoRules
import ZigLean.Sep.Core.Init
import ZigLean.Sep.Core.Loop

/-!
# Returning runs from any memory, over a callback contract

An `FTriple` of a program speaks of the memories that hold its precondition: one thread, live blocks
apart, and no error but a stack overflow. A statement over the block-level contract of a callback
(`External.CallbackContract`) speaks of **every returning run from every memory**: the context may be
dead or alias the items, and the callback may fail. This module states such a run in the same logic.

* `(replay c).run m` runs `c` from the memory `m`, **a value**, and returns its result and its final memory.
  The memory that the triple speaks of does not change, and a run that fails is a run without a result.
  So `FTriple P ((replay c).run m) Q` says `Q` of every returning run of `c` from `m`, whatever `m` is
  (`FTriple.replay_run`). `replayMM` is the same for a body over locals, whose locals then hold
  the memory.
* `replay` is a morphism (`fsym_norm`): binds, branches, `match`es, locals and loops of the program are
  those of the replayed one, which `fsym` walks as any other.
* `calls cc ctx m₀ m`, **the invariant**: `m` is reached from `m₀` by steps that change no block and by calls
  that `cc` allows with the context `ctx`, none of which asked to stop. `stopped cc ctx m₀ m`: the same, and
  then one call that did. It is the strongest relation that the contract gives, it names no program, and it is
  registered once (`@[fsym_inv]`) for every replayed loop. A loop that goes on after an answer that asks to
  stop does not keep it.
* `Calls.rel`: every reflexive and transitive relation that the steps keep holds of `calls`, for example
  `CallsFrame`, the contract's frame.

Proof-only: not reachable from `ZigLean.lean`.
-/

namespace Zig

open FAssn Lean.Order

variable {α β σ ε : Type}

/-! ## The run from a memory that is a value -/

/-- **The runs of `c`** (module doc): the locals are the memory that `c` runs from and ends in. -/
def replay (c : MemM α) : MM Mem α := fun m => fun m₀ =>
  match c m with
  | some (.ok (a, m')) => some (.ok ((a, m'), m₀))
  | _ => none

/-- `replay` of a body over locals: the locals are the body's and its memory. -/
def replayMM (x : MM σ α) : MM (σ × Mem) α := fun s => fun m₀ =>
  match x s.1 s.2 with
  | some (.ok ((a, s'), m')) => some (.ok ((a, (s', m')), m₀))
  | _ => none

/-- The value of `x`; no result where it has none. -/
def replayValue (x : Result α) : MemM α := fun m₀ =>
  match x with
  | some (.ok a) => some (.ok (a, m₀))
  | _ => none

/-- A check; no result where it fails. -/
def replayCheck (φ : Prop) [Decidable φ] : MemM Unit := fun m₀ => if φ then some (.ok ((), m₀)) else none

/-! ### The morphism

Each equation is of a run (`StateT.run`), so a body that is only named, a loop's, stays as it is. -/

section Norm

variable {m : Mem} {s : σ × Mem}

theorem replay_bind (c : MemM α) (f : α → MemM β) :
    (replay (c >>= f)).run m = (replay c).run m >>= fun r => (replay (f r.1)).run r.2 := by
  funext m₀
  simp only [replay, StateT.run, bind, StateT.bind, ExceptT.bind, ExceptT.mk]
  rcases c m with _ | _ | ⟨a, m'⟩ <;> rfl

theorem replay_pure (a : α) : (replay (pure a)).run m = pure (a, m) := rfl

theorem replay_map (f : α → β) (c : MemM α) :
    (replay (f <$> c)).run m = (replay c).run m >>= fun r => pure (f r.1, r.2) := by
  funext m₀
  simp only [replay, StateT.run, Functor.map, StateT.map, bind, StateT.bind, ExceptT.bind, ExceptT.mk]
  rcases c m with _ | _ | ⟨a, m'⟩ <;> rfl

theorem replay_ite {c : Prop} [Decidable c] (x y : MemM α) :
    (replay (if c then x else y)).run m = if c then (replay x).run m else (replay y).run m := by
  split <;> rfl

theorem replay_run (x : MM σ α) (s : σ) :
    (replay (x.run s)).run m = (replayMM x).run (s, m) >>= fun r => pure ((r.1, r.2.1), r.2.2) := by
  funext m₀
  simp only [replay, replayMM, StateT.run, bind, StateT.bind, ExceptT.bind, ExceptT.mk]
  rcases x s m with _ | _ | ⟨⟨a, s'⟩, m'⟩ <;> rfl

theorem replay_run' (x : MM σ α) (s : σ) :
    (replay (x.run' s)).run m = (replayMM x).run (s, m) >>= fun r => pure (r.1, r.2.2) := by
  funext m₀
  simp only [replay, replayMM, StateT.run', StateT.run, Functor.map, StateT.map, bind, StateT.bind,
    ExceptT.bind, ExceptT.mk]
  rcases x s m with _ | _ | ⟨⟨a, s'⟩, m'⟩ <;> rfl

theorem replayMM_bind (x : MM σ α) (f : α → MM σ β) :
    (replayMM (x >>= f)).run s = (replayMM x).run s >>= fun r => (replayMM (f r.1)).run r.2 := by
  funext m₀
  simp only [replayMM, StateT.run, bind, StateT.bind, ExceptT.bind, ExceptT.mk]
  rcases x s.1 s.2 with _ | _ | ⟨⟨a, s'⟩, m'⟩ <;> rfl

theorem replayMM_pure (a : α) : (replayMM (pure a : MM σ α)).run s = pure (a, s) := rfl

theorem replayMM_ite {c : Prop} [Decidable c] (x y : MM σ α) :
    (replayMM (if c then x else y)).run s = if c then (replayMM x).run s else (replayMM y).run s := by
  split <;> rfl

theorem replayMM_get : (replayMM (get : MM σ σ)).run s = pure (s.1, s) := rfl

theorem replayMM_modify (f : σ → σ) :
    (replayMM (modify f : MM σ PUnit)).run s = pure (⟨⟩, (f s.1, s.2)) := rfl

theorem replayMM_callM (c : MemM α) :
    (replayMM (callM c : MM σ α)).run s = (replay c).run s.2 >>= fun r => pure (r.1, (s.1, r.2)) := by
  funext m₀
  simp only [replay, replayMM, callM, StateT.lift, StateT.run, bind, StateT.bind, ExceptT.bind, ExceptT.mk]
  rcases c s.2 with _ | _ | ⟨a, m'⟩ <;> rfl

theorem replayMM_throw (e : Error) : (replayMM (throw e : MM σ α)).run s =
    (replay (throw e : MemM α)).run s.2 >>= fun r => pure (r.1, (s.1, r.2)) := rfl

theorem replayMM_lift (c : MemM α) : (replayMM (StateT.lift c : MM σ α)).run s =
    (replay c).run s.2 >>= fun r => pure (r.1, (s.1, r.2)) := replayMM_callM c

theorem replayMM_liftM (c : MemM α) : (replayMM (liftM c : MM σ α)).run s =
    (replay c).run s.2 >>= fun r => pure (r.1, (s.1, r.2)) := replayMM_callM c

theorem replayMM_callR (x : Result α) : (replayMM (callR x : MM σ α)).run s =
    (replay (StateT.lift x)).run s.2 >>= fun r => pure (r.1, (s.1, r.2)) := replayMM_callM _

theorem replayMM_liftR (x : Result α) : (replayMM (liftM x : MM σ α)).run s =
    (replay (StateT.lift x)).run s.2 >>= fun r => pure (r.1, (s.1, r.2)) := replayMM_callM _

/-- A pure computation leaves the memory. -/
theorem replay_lift (x : Result α) :
    (replay (StateT.lift x)).run m = replayValue x >>= fun a => pure (a, m) := by
  rcases x with _ | _ | a <;> rfl

theorem replay_checkIndex {w : Nat} (len i : BitVec w) :
    (replay (checkIndex len i)).run m = replayCheck (i.toNat < len.toNat) >>= fun a => pure (a, m) := by
  funext m₀
  by_cases h : i.toNat < len.toNat
  · rw [show checkIndex len i = pure () from ite_eq_left h]
    simp only [replayCheck, bind, StateT.bind, ExceptT.bind, ExceptT.mk, h, ite_true] <;> rfl
  · rw [show checkIndex len i = throw .illegal from ite_eq_right h]
    simp only [replayCheck, bind, StateT.bind, ExceptT.bind, ExceptT.mk, h, ite_false] <;> rfl

/-- **A replayed loop is the loop of the replayed body.** -/
theorem replayMM_loop (body : MM σ ε) (again : ε → Bool) :
    (replayMM (Zig.loop body again)).run s = (Zig.loop (replayMM body) again).run s := by
  have turn : ∀ l : MM σ ε, replayMM (body >>= fun e => if again e then l else pure e) =
      replayMM body >>= fun e => if again e then replayMM l else pure e := fun l => by
    funext s
    refine (replayMM_bind body _ (s := s)).trans ?_
    show _ = (replayMM body).run s >>= fun r => (if again r.1 then replayMM l else pure r.1).run r.2
    congr 1; funext r; cases again r.1 <;> rfl
  have unfold₁ : ∀ x : MM (σ × Mem) ε, Zig.loop x again =
      x >>= fun e => if again e then Zig.loop x again else pure e := fun x => by
    conv => lhs; rw [Zig.loop]
  -- Each side's results are the other's, by fixpoint induction on that side.
  have step : ∀ l l' : MM (σ × Mem) ε, (∀ s m₀ y, l s m₀ = some y → l' s m₀ = some y) →
      ∀ s m₀ y, (replayMM body >>= fun e => if again e then l else pure e) s m₀ = some y →
        (replayMM body >>= fun e => if again e then l' else pure e) s m₀ = some y := by
    intro l l' h s m₀ y
    simp only [bind, StateT.bind, ExceptT.bind, ExceptT.mk]
    rcases replayMM body s m₀ with _ | _ | ⟨⟨e, s'⟩, m'⟩
    · exact id
    · exact id
    · simp only [Option.bind_some, ExceptT.bindCont]
      cases again e
      · exact id
      · exact h s' m' y
  have h₁ : ∀ s m₀ y, replayMM (Zig.loop body again) s m₀ = some y →
      Zig.loop (replayMM body) again s m₀ = some y := by
    refine loop.fixpoint_induct body again (motive := fun l => ∀ s m₀ y, replayMM l s m₀ = some y →
      Zig.loop (replayMM body) again s m₀ = some y) ?_ fun l hl => ?_
    · refine admissible_pi _ fun s => admissible_pi _ fun m₀ => admissible_pi _ fun y => ?_
      refine admissible_apply (β := fun _ : σ => MemM (ε × σ)) (fun _ x =>
        replayMM (fun _ => x) s m₀ = some y → Zig.loop (replayMM body) again s m₀ = some y) s.1 ?_
      refine admissible_apply (β := fun _ : Mem => Result ((ε × σ) × Mem)) (fun _ x =>
        replayMM (fun _ _ => x) s m₀ = some y → Zig.loop (replayMM body) again s m₀ = some y) s.2 ?_
      change Lean.Order.admissible fun x : FlatOrder none => _
      exact admissible_flatOrder _ fun h => by cases h
    · rw [unfold₁, turn]
      exact step _ _ hl
  have h₂ : ∀ s m₀ y, Zig.loop (replayMM body) again s m₀ = some y →
      replayMM (Zig.loop body again) s m₀ = some y := by
    refine loop.fixpoint_induct (replayMM body) again (motive := fun l => ∀ s m₀ y, l s m₀ = some y →
      replayMM (Zig.loop body again) s m₀ = some y) ?_ fun l hl => ?_
    · refine admissible_pi _ fun s => admissible_pi _ fun m₀ => admissible_pi _ fun y => ?_
      refine admissible_apply (β := fun _ : σ × Mem => MemM (ε × (σ × Mem))) (fun _ x =>
        x m₀ = some y → replayMM (Zig.loop body again) s m₀ = some y) s ?_
      exact admissible_apply (β := fun _ : Mem => Result ((ε × (σ × Mem)) × Mem)) (fun _ x =>
        x = some y → replayMM (Zig.loop body again) s m₀ = some y) m₀ (Option.admissible_eq_some _ _)
    · have e : Zig.loop body again = body >>= fun e => if again e then Zig.loop body again else pure e := by
        conv => lhs; rw [Zig.loop]
      rw [e, turn]
      exact step _ _ hl
  funext m₀
  show replayMM (Zig.loop body again) s m₀ = Zig.loop (replayMM body) again s m₀
  cases h : replayMM (Zig.loop body again) s m₀ with
  | some y => exact (h₁ s m₀ y h).symm
  | none =>
    cases h' : Zig.loop (replayMM body) again s m₀ with
    | none => rfl
    | some y => rw [h₂ s m₀ y h'] at h; cases h

end Norm

-- (`↓`: at the run, before simp normalizes the program in it)
attribute [fsym_norm ↓] replay_bind replay_pure replay_map replay_ite replay_run replay_run' replayMM_bind
  replayMM_pure replayMM_ite replayMM_get replayMM_modify replayMM_callM replayMM_throw replayMM_lift
  replayMM_liftM replayMM_callR replayMM_liftR replayMM_loop replay_lift replay_checkIndex

open Lean Meta Simp in
/-- A `match` of a replayed program, replayed in every arm: `(F (match d with | pᵢ => xᵢ)).run s` is
`(match d with | pᵢ => F xᵢ).run s` for `F` `replay` or `replayMM`. The proof splits the `match`. -/
simproc ↓ [fsym_norm] replayMatch (StateT.run _ _) := fun e => do
  unless e.isAppOfArity ``StateT.run 5 do return .continue
  let p := (e.getArg! 3).consumeMData
  unless p.isAppOfArity ``replay 2 || p.isAppOfArity ``replayMM 3 do return .continue
  let some m ← matchMatcherApp? p.appArg!.consumeMData | return .continue
  let some pos := m.uElimPos? | return .continue
  unless m.remaining.isEmpty do return .continue
  let ty ← inferType p
  let motive ← lambdaTelescope m.motive fun ys _ => mkLambdaFVars ys ty
  let alts ← (m.alts.zip m.altNumParams).mapM fun (alt, n) =>
    lambdaBoundedTelescope alt n fun ys b => mkLambdaFVars ys (mkApp p.appFn! b)
  let levels := m.matcherLevels.set! pos (← getLevel ty)
  let q := mkAppN (mkConst m.matcherName levels.toList) (m.params ++ #[motive] ++ m.discrs ++ alts)
  unless ← isTypeCorrect q do return .continue
  let rhs := mkAppN e.getAppFn (e.getAppArgs.set! 3 q)
  let g ← mkFreshExprMVar (← mkEq e rhs)
  for k in ← Split.splitMatch g.mvarId! p.appArg!.consumeMData do k.refl
  return .visit { expr := rhs, proof? := some (← instantiateMVars g) }

/-! ## The invariant -/

open External (CallbackContract)

variable {Args Result : Type}

/-- `m` is reached from `m₀` by steps that change no block and by calls with the context `ctx` that `cc`
allows, none of which asked to stop. -/
inductive Calls (cc : CallbackContract Args Result) (ctx : Ptr) (m₀ : Mem) : Mem → Prop
  | start : Calls cc ctx m₀ m₀
  | keep {m m' : Mem} : Calls cc ctx m₀ m → m'.blocks = m.blocks → Calls cc ctx m₀ m'
  | call {m m' : Mem} {a : Args} {r : Result} : Calls cc ctx m₀ m → cc.contract.pre (ctx, a) m →
      cc.contract.post (ctx, a) m r m' → cc.contract.frame (ctx, a) m m' → cc.stop r = false →
      Calls cc ctx m₀ m'

/-- `Calls`, and then one call that asked to stop. -/
def Stopped (cc : CallbackContract Args Result) (ctx : Ptr) (m₀ m : Mem) : Prop :=
  ∃ m₁ m₂ a r, Calls cc ctx m₀ m₁ ∧ cc.contract.pre (ctx, a) m₁ ∧ cc.contract.post (ctx, a) m₁ r m₂ ∧
    cc.contract.frame (ctx, a) m₁ m₂ ∧ cc.stop r = true ∧ m.blocks = m₂.blocks

/-- **Every reflexive and transitive relation that the steps keep holds of the run.** -/
theorem Calls.rel {cc : CallbackContract Args Result} {ctx : Ptr} {m₀ m : Mem} (h : Calls cc ctx m₀ m)
    {R : Mem → Mem → Prop} (keep : ∀ a b, b.blocks = a.blocks → R a b)
    (trans : ∀ a b c, R a b → R b c → R a c)
    (call : ∀ a b x r, cc.contract.pre (ctx, x) a → cc.contract.post (ctx, x) a r b →
      cc.contract.frame (ctx, x) a b → cc.stop r = false → R a b) : R m₀ m := by
  induction h with
  | start => exact keep _ _ rfl
  | keep _ e ih => exact trans _ _ _ ih (keep _ _ e)
  | call _ hp hq hf hs ih => exact trans _ _ _ ih (call _ _ _ _ hp hq hf hs)

/-- `Calls` as an assertion: one atom for `fsym`. -/
@[fsym_atom] def calls (cc : CallbackContract Args Result) (ctx : Ptr) (m₀ m : Mem) : FAssn :=
  ⟪Calls cc ctx m₀ m⟫

/-- `Stopped` as an assertion: one atom for `fsym`. -/
@[fsym_atom] def stopped (cc : CallbackContract Args Result) (ctx : Ptr) (m₀ m : Mem) : FAssn :=
  ⟪Stopped cc ctx m₀ m⟫

/-- **The invariant of every replayed loop** (module doc), the same for every body `_x`. -/
@[fsym_inv] def replayMM.inv (ε σ : Type) (_x : MM σ ε) (Args Result : Type)
    (cc : CallbackContract Args Result) (ctx : Ptr) (m₀ : Mem) (s : σ × Mem) : FAssn :=
  calls cc ctx m₀ s.2

/-! ## Rules -/

namespace FTriple

variable {P : FAssn} {m m₀ : Mem} {cc : CallbackContract Args Result} {ctx : Ptr}

/-- A replayed program by its returning runs. -/
theorem replay_intro {c : MemM α} {Q : α × Mem → FAssn}
    (h : ∀ v m', c m = some (.ok (v, m')) → ∀ r, P r → Q (v, m') r) : FTriple P ((replay c).run m) Q := by
  intro mr r rF hh hp hs
  have e : (((replay c).run m).run mr).run = replay c m mr := rfl
  rw [e]
  rcases hc : c m with _ | _ | ⟨v, m'⟩ <;> simp only [replay, hc]
  exact ⟨r, hh, h v m' hc r hp, hs⟩

/-- **The triple speaks of every returning run**, from every memory `m`. -/
theorem replay_run {c : MemM α} {post : α × Mem → Prop} {r : α × Mem}
    (ht : FTriple emp ((replay c).run m) (fun r => ⟪post r⟫)) (run : c m = some (.ok r)) : post r := by
  obtain ⟨v, m'⟩ := r
  have h := FTriple.run_init default [] (by decide) (by simp) ht
  have e : (((replay c).run m).run (Mem.ofGlobals default [])).run =
      some (.ok ((v, m'), Mem.ofGlobals default [])) := by
    show replay c m _ = _
    simp only [replay, run]
  rw [e] at h
  obtain ⟨_, _, hq, _⟩ := h
  exact hq.1

/-- **A function that calls through a pointer with a contract**: what its walk from `calls` proves, of every
returning run from every memory. -/
theorem replay_calls {c : MemM α} {post : α × Mem → Prop} {r : α × Mem}
    (ht : FTriple (calls cc ctx m m) ((replay c).run m) (fun r => ⟪post r⟫)) (run : c m = some (.ok r)) :
    post r :=
  replay_run (ht.pre fun _ h => ⟨.start, h⟩) run

/-- `replay_calls` for a walk that ends in the invariant: the result's fact, and the calls of the run. -/
theorem replay_calls_kept {c : MemM α} {φ : α × Mem → Prop} {r : α × Mem}
    (ht : FTriple (calls cc ctx m m) ((replay c).run m) (fun r => ⟪φ r⟫ ⋆ calls cc ctx m r.2))
    (run : c m = some (.ok r)) : φ r ∧ Calls cc ctx m r.2 :=
  replay_calls (post := fun r => φ r ∧ Calls cc ctx m r.2)
    (ht.post fun _ _ h => have ⟨h₁, h₂, h₃⟩ := sep_lift.mp h; ⟨⟨h₁, h₂⟩, h₃⟩) run

/-- A program whose returning runs change no block keeps the invariant. -/
theorem replay_keep {c : MemM α} {φ : α → Prop}
    (h : ∀ v m', c m = some (.ok (v, m')) → φ v ∧ m'.blocks = m.blocks) :
    FTriple (calls cc ctx m₀ m) ((replay c).run m) (fun r => ⟪φ r.1⟫ ⋆ calls cc ctx m₀ r.2) :=
  replay_intro fun v m' hr _ ⟨hc, hp⟩ => sep_lift.mpr ⟨(h v m' hr).1, hc.keep (h v m' hr).2, hp⟩

@[fsym] theorem replay_load {T : Type} [Enc T] {a : Nat} {p : Ptr} :
    FTriple (calls cc ctx m₀ m) ((replay (load T a p)).run m) (fun r => calls cc ctx m₀ r.2) :=
  (replay_keep (φ := fun _ => True) fun v m' hr => by
    obtain ⟨b, blk, o, -, -, rfl⟩ := load_inv hr
    exact ⟨trivial, Mem.readAt_blocks ..⟩).post fun _ _ h => (sep_lift.mp h).2

@[fsym] theorem replay_tick :
    FTriple (calls cc ctx m₀ m) ((replay tick).run m) (fun r => calls cc ctx m₀ r.2) :=
  (replay_keep (φ := fun _ => True) fun v m' hr => by
    cases hr; exact ⟨trivial, rfl⟩).post fun _ _ h => (sep_lift.mp h).2

/-- A pure computation: its value, when it has one. -/
@[fsym] theorem replay_value {x : Zig.Result α} : FTriple P (replayValue x) (fun a => ⟪x = pure a⟫ ⋆ P) := by
  intro mr r rF hh hp hs
  match x with
  | none => exact True.intro
  | some (.error _) => exact True.intro
  | some (.ok a) =>
    exact show ∃ r', Holds mr r' rF ∧ (⟪some (.ok a) = (pure a : Zig.Result α)⟫ ⋆ P) r' ∧ mr.FSeq from
      ⟨r, hh, sep_lift.mpr ⟨rfl, hp⟩, hs⟩

/-- A check that passed. -/
@[fsym] theorem replay_check {φ : Prop} [d : Decidable φ] :
    FTriple P (replayCheck φ) (fun _ => ⟪φ⟫ ⋆ P) := by
  intro mr r rF hh hp hs
  match d with
  | .isFalse _ => exact True.intro
  | .isTrue h =>
    exact show ∃ r', Holds mr r' rF ∧ (⟪φ⟫ ⋆ P) r' ∧ mr.FSeq from ⟨r, hh, sep_lift.mpr ⟨h, hp⟩, hs⟩

/-- A failure is no returning run: an unknown function pointer's `.illegal`. -/
@[fsym] theorem replay_throw {e : Error} :
    FTriple P ((replay (throw e : MemM α)).run m) (fun _ => ⟪False⟫) :=
  replay_intro fun _ _ hr => nomatch hr

/-- **A call of a function with the contract**: the postcondition, and the invariant unless the answer asks to
stop. -/
theorem replay_call {impl : Ptr × Args → MemM Result} (h : cc.Holds impl) {a : Args}
    (pre : cc.contract.pre (ctx, a) m) :
    FTriple (calls cc ctx m₀ m) ((replay (impl (ctx, a))).run m) (fun r =>
      ⟪cc.contract.post (ctx, a) m r.1 r.2⟫ ⋆
        if cc.stop r.1 = true then stopped cc ctx m₀ r.2 else calls cc ctx m₀ r.2) := by
  refine replay_intro fun v m' hr _ ⟨hc, hp⟩ => ?_
  have hh := h.2 _ m pre
  rw [hr] at hh
  refine sep_lift.mpr ⟨hh.1, ?_⟩
  split
  · exact ⟨⟨_, _, _, _, hc, pre, hh.1, hh.2.1, ‹_›, rfl⟩, hp⟩
  · exact ⟨hc.call pre hh.1 hh.2.1 (Bool.eq_false_iff.mpr ‹_›), hp⟩

/-- A call of a callback that never asks to stop keeps the invariant. -/
theorem replay_call_never {impl : Ptr × Args → MemM Result} (h : cc.Holds impl)
    (never : cc.cancellation = .never) {a : Args} (pre : cc.contract.pre (ctx, a) m) :
    FTriple (calls cc ctx m₀ m) ((replay (impl (ctx, a))).run m) (fun r =>
      ⟪cc.contract.post (ctx, a) m r.1 r.2⟫ ⋆ calls cc ctx m₀ r.2) :=
  (replay_call h pre).post fun v r hq => by
    obtain ⟨hpost, hq⟩ := sep_lift.mp hq
    rw [ite_eq_right (by simp [h.1.cancellation never _ _ _ _ pre hpost])] at hq
    exact sep_lift.mpr ⟨hpost, hq⟩

end FTriple

/-! ## The frame of a run -/

/-- **The frame of contracted calls**, from `m₀` to `m`: a live context stays live and no block but the
context's and the re-entry blocks changes. -/
def CallsFrame (cc : CallbackContract Args Result) (ctx : Ptr) (m₀ m : Mem) : Prop :=
  (External.Live m₀ ctx → External.Live m ctx) ∧
    ∀ b, some b ≠ ctx.block → (∀ a, some b ∉ cc.reentry (ctx, a)) → m.blocks[b]? = m₀.blocks[b]?

namespace CallsFrame

variable {cc : CallbackContract Args Result} {ctx : Ptr} {m₀ m m' : Mem}

theorem of_blocks (e : m.blocks = m₀.blocks) : CallsFrame cc ctx m₀ m :=
  ⟨fun ⟨b, blk, hb, hblk, hl⟩ => ⟨b, blk, hb, by rw [e]; exact hblk, hl⟩, fun _ _ _ => by rw [e]⟩

theorem trans (h₁ : CallsFrame cc ctx m₀ m) (h₂ : CallsFrame cc ctx m m') : CallsFrame cc ctx m₀ m' :=
  ⟨h₂.1 ∘ h₁.1, fun b hb hr => (h₂.2 b hb hr).trans (h₁.2 b hb hr)⟩

theorem call (wf : cc.WellFormed) {a : Args} (pre : cc.contract.pre (ctx, a) m₀)
    (frame : cc.contract.frame (ctx, a) m₀ m) : CallsFrame cc ctx m₀ m :=
  ⟨wf.borrowed _ _ _ pre frame, fun b hb hr => wf.respects.2 _ _ _ pre frame b (by
    simp only [CallbackContract.footprint, List.mem_cons, not_or]; exact ⟨hb, hr a⟩)⟩

end CallsFrame

theorem Calls.frame {cc : CallbackContract Args Result} {ctx : Ptr} {m₀ m : Mem} (wf : cc.WellFormed)
    (h : Calls cc ctx m₀ m) : CallsFrame cc ctx m₀ m :=
  h.rel (fun _ _ => .of_blocks) (fun _ _ _ => .trans) fun _ _ _ _ pre _ frame _ => .call wf pre frame

theorem Stopped.frame {cc : CallbackContract Args Result} {ctx : Ptr} {m₀ m : Mem} (wf : cc.WellFormed)
    (h : Stopped cc ctx m₀ m) : CallsFrame cc ctx m₀ m :=
  have ⟨_, _, _, _, hc, pre, _, fr, _, e⟩ := h
  ((hc.frame wf).trans (.call wf pre fr)).trans (.of_blocks e)

end Zig
