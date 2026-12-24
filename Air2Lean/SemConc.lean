import Air2Lean.Sem
import ZigLean.Sep.Fsym.AutoConc

/-!
# The semantics of concurrent AIR functions

`Sem.execFunc` runs a function in the monad `M` of its body (`Sem.BodyMonad`). This file is the
program semantics of the functions in `Zig.ConcM`, the monad of the generated concurrent
functions: a run is a tree that stops at each sync op (`ZigLean/Conc/Basic.lean`), and what other
threads do between two stops is the scheduler's part (`Sched.run`), outside both sides of a
certificate. So a certificate of a concurrent function is an equation of trees
(`docs/air-semantics.md` §Concurrent functions): for every scheduler, every memory at each stop and
every choice of the oracle, the AIR's run and the generated function's are the same.
`Sched.soloRun` and `CTriple` are functions of the tree, so each statement about one side is a
statement about the other.

A spawn holds its child as data (`SpawnTargets`). What the child runs is `Sem.dispatch`, the
interpreter's dispatcher: a certificate proves it equal to the generated one on the certified workers,
and `Air2Lean/SemSched.lean` carries the two equations to the whole program under `Sched.run`.
-/

namespace Air2Lean.Sem

open Zig (ConcM MemM Result)
open Lean.Order

variable {Tgt : Type}

section Program

variable [SpawnTargets Tgt]

/-- The semantics of a program's functions, with those named in `conc` in `ConcM`: their
concurrent callees run by this oracle; every other name is `runOn`'s, a run with no stop (as
`Zig.callMC` calls it). An atomic op of a function that is not in `conc` is stuck there
(`Sem.evalStep_memM`), and so is a bound call (`Sem.callValue_memM`). `Tgt`: the program's spawn
targets (`Emit.lean`). -/
def runConc (Tgt : Type) [SpawnTargets Tgt] (p : Prog) (names conc : List String) (name : String) (args : List Value) :
    ConcM Tgt Value :=
  if conc.contains name then
    match p.lookup name with
    | some f => execFunc p (runConc Tgt p names conc) f args
    | none => ConcM.liftMem (StateT.lift stuck)
  else ConcM.liftMem (runOn p names name args)
partial_fixpoint

/-- `SpawnTargets.ofTask` makes a target that decodes to a target of just this function and these
arguments. -/
theorem target_ofTask {Tgt : Type} {policy : Zig.SpawnPolicy} {task : Tgt → Option (String × List Value)}
    {dec : String → List Value → Option Tgt} {name : String} {args : List Value} {t : Tgt}
    (hd : dec name args = some t) (ht : task t = some (name, args)) :
    (SpawnTargets.ofTask policy task dec).target? name args = some t := by
  show (dec name args).filter (fun t => task t == some (name, args)) = some t
  rw [hd]
  exact Option.filter_eq_some_iff.mpr ⟨rfl, beq_iff_eq.mpr ht⟩

/-- What a thread spawned for `t` runs if `G` answers calls: the function that `t` stands for, on the
captured arguments. The result is dropped, as `Thread.spawn` and `Io.Group` do. -/
def runTask (G : Oracle (ConcM Tgt)) (t : Tgt) : ConcM Tgt Unit :=
  match SpawnTargets.task t with
  | some (name, args) => discard (G name args)
  | none => ConcM.liftMem (StateT.lift stuck)

/-- The interpreter's dispatcher: a child runs the semantics of its function. -/
def dispatch (p : Prog) (names conc : List String) : Tgt → ConcM Tgt Unit :=
  runTask (runConc Tgt p names conc)

theorem runTask_mono {G H : Oracle (ConcM Tgt)} (h : G ⊑ H) (t : Tgt) : runTask G t ⊑ runTask H t := by
  unfold runTask
  split
  · exact MonoBind.bind_mono_left (h _ _)
  · exact PartialOrder.rel_refl

omit [SpawnTargets Tgt] in
theorem liftMem_stuck_le {α : Type} (y : ConcM Tgt α) :
    (ConcM.liftMem (StateT.lift (stuck : Result α)) : ConcM Tgt α) ⊑ y :=
  fun _ _ => Zig.CoN.le.bot _

/-- Soundness of any fixpoint, as `runOn_le_of_fixpoint`: `G` answers the names in `conc` with a
solution of their equations and the others with `H`, which is above their semantics. -/
theorem runConc_le_of_fixpoint (p : Prog) (names conc : List String) (G : Oracle (ConcM Tgt))
    (H : Oracle) (hH : runOn p names ⊑ H)
    (hG : ∀ name f args, name ∈ conc → p.lookup name = some f →
      argsOk f f.params.toList args = true → execFunc p G f args = G name args)
    (hm : ∀ name args, name ∉ conc → G name args = ConcM.liftMem (H name args)) :
    runConc Tgt p names conc ⊑ G := by
  apply runConc.fixpoint_induct Tgt p names conc (motive := fun r => r ⊑ G)
  · exact fun c hc h => csup_le hc h
  · intro r hr name args
    show (if conc.contains name then
      match p.lookup name with | some f => execFunc p r f args | none => ConcM.liftMem (StateT.lift stuck)
      else ConcM.liftMem (runOn p names name args)) ⊑ G name args
    split
    · rename_i hn
      split
      · rename_i f hf
        by_cases ht : argsOk f f.params.toList args = true
        · rw [← hG name f args (List.contains_iff_mem.mp hn) hf ht]
          exact execFunc_mono p (fun o : Oracle (ConcM Tgt) => o) monotone_id f args _ _ hr
        · simp only [execFunc, ht]
          exact liftMem_stuck_le _
      · exact liftMem_stuck_le _
    · rename_i hn
      rw [hm name args fun h => hn (List.contains_iff_mem.mpr h)]
      exact ConcM.monotone_liftMem (fun x : MemM Value => x) monotone_id _ _ (hH name args)

theorem runConc_of_lookup {p : Prog} {names conc : List String} {name : String} {f : Func}
    (hn : name ∈ conc) (hf : p.lookup name = some f) (args : List Value) :
    runConc Tgt p names conc name args = execFunc p (runConc Tgt p names conc) f args := by
  rw [runConc]
  simp only [List.contains_iff_mem.mpr hn, ite_true, hf]

/-- Every selected concurrent function satisfies its equation under `G` on well-typed arguments. -/
def FixpointC (p : Prog) (G : Oracle (ConcM Tgt)) : Table → Prop
  | [] => True
  | n :: t =>
    (∀ f args, p.lookup n = some f → argsOk f f.params.toList args = true →
      execFunc p G f args = G n args) ∧ FixpointC p G t

theorem runConc_le_of_table {p : Prog} {names conc : Table} {G : Oracle (ConcM Tgt)} {H : Oracle}
    (hH : runOn p names ⊑ H) (h : FixpointC p G conc)
    (hm : ∀ name args, name ∉ conc → G name args = ConcM.liftMem (H name args)) :
    runConc Tgt p names conc ⊑ G := by
  refine runConc_le_of_fixpoint p names conc G H hH (fun name f args hmem hp => ?_) hm
  clear hm hH
  induction conc with
  | nil => cases hmem
  | cons n t ih =>
    obtain ⟨hn, ht⟩ := h
    rcases List.mem_cons.mp hmem with he | he
    · subst name; exact hn f args hp
    · exact ih ht he

/-- The two halves of `Io.Group.async` (`callValue`) are the operation of the generated code, with the
task that the caller runs as its fallback. -/
theorem groupAsyncStep_eq {σ : Type} (g : Zig.Ptr) (io : Zig.Io) (t : Tgt) (eager : ConcM Tgt Unit)
    (policy : Zig.SpawnPolicy) :
    (groupAsyncStep g io t >>= fun left => if left.isSome then Zig.callC eager else pure () :
      Zig.CM Tgt σ Unit) = Zig.groupAsyncWithPolicyC policy g io t eager := by
  unfold groupAsyncStep Zig.groupAsyncWithPolicyC
  rw [bind_assoc]
  refine bind_congr fun choice => ?_
  by_cases h0 : choice = 0
  · simp only [h0, Zig.groupAsyncOutcomeC, Zig.groupAsyncC, ite_true, bind_assoc]
    refine bind_congr fun r => ?_
    cases r with
    | ok tid => simp only [bind_assoc, pure_bind, Option.isSome_none, Bool.false_eq_true, ite_false,
        bind_pure_unit]
    | error e => simp only [pure_bind, Option.isSome_some, ite_true]
  by_cases h1 : choice = 1
  · simp only [h1, Zig.groupAsyncOutcomeC, Nat.one_ne_zero, ite_true, ite_false, pure_bind,
      Option.isSome_some]
  · simp only [h0, h1, Zig.groupAsyncOutcomeC, ite_false, bind_assoc, pure_bind, Option.isSome_none,
      Bool.false_eq_true, bind_pure_unit]

end Program

/-! ## Loops

The loop lemmas of the certificates (`Sem.loop_comm`, `Sem.execLoop_ok`) hold for `ConcM`: mapping
the results of a tree is continuous, and a tree's results are those of its leaves. -/

section Trees
open Zig (CoN Mem)

variable {α β γ : Type}

/-- The tree `x` with its results mapped. -/
def mapTree {n : Nat} (g : α → β) (x : CoN Tgt α n) : CoN Tgt β n :=
  x.bind fun a _ => .leaf (some (.ok (g a)))

/-- What is below `leaf (some r)`, in a chain with this supremum: that leaf is in the chain. -/
theorem mem_of_sup_leaf {n : Nat} {c : CoN Tgt α n → Prop} {r : Except Zig.Error α}
    (hs : is_sup c (.leaf (some r))) : c (.leaf (some r)) := by
  apply Classical.byContradiction
  intro h
  have hb : (CoN.leaf (some r) : CoN Tgt α n) ⊑ .leaf none := (hs _).mpr fun y hy => by
    have hle : CoN.le y (.leaf (some r)) := (hs _).mp PartialOrder.rel_refl y hy
    cases hle with
    | bot => exact .bot _
    | leaf => exact absurd hy h
  exact nomatch hb

/-- A mapped supremum is below every bound of the mapped chain. -/
theorem mapTree_sup_le (g : α → β) : ∀ {n : Nat} {c : CoN Tgt α n → Prop} {s : CoN Tgt α n},
    chain c → is_sup c s → ∀ z, (∀ y, c y → mapTree g y ⊑ z) → mapTree g s ⊑ z := by
  intro n
  induction n with
  | zero =>
    intro c s _ hs z h
    cases s with
    | leaf r => cases r with
      | none => exact CoN.le.bot _
      | some r => exact h _ (mem_of_sup_leaf hs)
  | succ n ih =>
    intro c s hc hs z h
    cases s with
    | leaf r => cases r with
      | none => exact CoN.le.bot _
      | some r => exact h _ (mem_of_sup_leaf hs)
    | sync op m₀ k =>
      -- Every element is `leaf none` or stops at `op`; one stops.
      have shape : ∀ y, c y → y = .leaf none ∨ ∃ k', y = .sync op m₀ k' := fun y hy =>
        (CoN.le_of_le_sync ((hs _).mp PartialOrder.rel_refl y hy)).imp id fun ⟨k', e, _⟩ => ⟨k', e⟩
      have hex : ∃ k', c (.sync op m₀ k') := by
        apply Classical.byContradiction
        intro hn
        have hb : (CoN.sync op m₀ k : CoN Tgt α (n + 1)) ⊑ .leaf none := (hs _).mpr fun y hy => by
          rcases shape y hy with e | ⟨k', e⟩
          · subst e; exact .bot _
          · subst e; exact absurd ⟨k', hy⟩ hn
        exact nomatch hb
      obtain ⟨k₀, hk₀⟩ := hex
      obtain ⟨kz, ez, -⟩ := CoN.le_sync (h _ hk₀)
      subst ez
      let c' (r : op.Resp) (m : Mem) : CoN Tgt α n → Prop := fun z => ∃ k', c (.sync op m₀ k') ∧ z = k' r m
      have hc' : ∀ r m, chain (c' r m) := by
        rintro r m _ _ ⟨k₁, h₁, rfl⟩ ⟨k₂, h₂, rfl⟩
        rcases hc _ _ h₁ h₂ with h | h
        · obtain ⟨k', e, h⟩ := CoN.le_sync h
          cases e; exact .inl (h r m)
        · obtain ⟨k', e, h⟩ := CoN.le_sync h
          cases e; exact .inr (h r m)
      refine CoN.le.sync op m₀ _ _ fun r m => ?_
      obtain ⟨s', hs'⟩ := CoN.has_csup (hc' r m)
      -- The rest of `s` is below the supremum of the rests.
      have hk : k r m ⊑ s' := by
        have hub : (CoN.sync op m₀ k : CoN Tgt α (n + 1)) ⊑
            .sync op m₀ (fun r m => Classical.choose (CoN.has_csup (hc' r m))) := (hs _).mpr fun y hy => by
          rcases shape y hy with e | ⟨k', e⟩
          · subst e; exact .bot _
          · subst e
            exact .sync op m₀ _ _ fun r m =>
              (Classical.choose_spec (CoN.has_csup (hc' r m)) _).mp PartialOrder.rel_refl _ ⟨k', hy, rfl⟩
        obtain ⟨k', e, hle⟩ := CoN.le_sync hub
        cases e
        refine PartialOrder.rel_trans (hle r m) ?_
        exact (Classical.choose_spec (CoN.has_csup (hc' r m)) _).mpr
          fun y hy => (hs' _).mp PartialOrder.rel_refl y hy
      refine PartialOrder.rel_trans (CoN.bind_mono_left hk) (ih (hc' r m) hs' (kz r m) ?_)
      rintro _ ⟨k', hk', rfl⟩
      obtain ⟨kz', e, hle⟩ := CoN.le_sync (h _ hk')
      cases e; exact hle r m

/-- Every leaf of the tree with a result satisfies `P`. -/
def AllLeaves (P : α → Prop) : {n : Nat} → CoN Tgt α n → Prop
  | _, .leaf (some (.ok a)) => P a
  | _, .leaf _ => True
  | _, .sync _ _ k => ∀ r m, AllLeaves P (k r m)

theorem AllLeaves.intro {P : α → Prop} (h : ∀ a, P a) : ∀ {n : Nat} (x : CoN Tgt α n), AllLeaves P x
  | _, .leaf none => trivial
  | _, .leaf (some (.error _)) => trivial
  | _, .leaf (some (.ok a)) => h a
  | _, .sync _ _ k => fun r m => AllLeaves.intro h (k r m)

theorem AllLeaves.bind {P : β → Prop} {Q : α → Prop} {f : α → (k : Nat) → CoN Tgt β k}
    (h : ∀ a k, Q a → AllLeaves P (f a k)) :
    ∀ {n : Nat} (x : CoN Tgt α n), AllLeaves Q x → AllLeaves P (x.bind f)
  | _, .leaf none, _ => trivial
  | _, .leaf (some (.error _)), _ => trivial
  | _, .leaf (some (.ok a)), hx => h a _ hx
  | _, .sync _ _ k, hx => fun r m => AllLeaves.bind h (k r m) (hx r m)

/-- Two continuations of a tree that agree on its results give the same tree. -/
theorem AllLeaves.bind_congr {Q : α → Prop} {f g : α → (k : Nat) → CoN Tgt β k}
    (h : ∀ a k, Q a → f a k = g a k) :
    ∀ {n : Nat} (x : CoN Tgt α n), AllLeaves Q x → x.bind f = x.bind g
  | _, .leaf none, _ => rfl
  | _, .leaf (some (.error _)), _ => rfl
  | _, .leaf (some (.ok a)), hx => h a _ hx
  | _, .sync op m₀ k, hx => congrArg (CoN.sync op m₀) (funext fun r => funext fun m =>
      AllLeaves.bind_congr h (k r m) (hx r m))

/-- A supremum has only the chain's results. -/
theorem AllLeaves.sup (P : α → Prop) : ∀ {n : Nat} {c : CoN Tgt α n → Prop} {s : CoN Tgt α n},
    chain c → is_sup c s → (∀ y, c y → AllLeaves P y) → AllLeaves P s := by
  -- Cut a tree at the results outside `P`: the cut chain is the chain.
  classical
  let cut {n : Nat} (x : CoN Tgt α n) : CoN Tgt α n :=
    x.bind fun a _ => if P a then .leaf (some (.ok a)) else .leaf none
  have hcut : ∀ {n : Nat} (x : CoN Tgt α n), AllLeaves P (cut x) := fun x =>
    AllLeaves.bind (Q := fun _ => True) (fun a k _ => by
      show AllLeaves P (if P a then _ else _)
      split
      · assumption
      · trivial) x (AllLeaves.intro (fun _ => trivial) x)
  have hid : ∀ {n : Nat} (x : CoN Tgt α n), AllLeaves P x → cut x = x := fun x hx =>
    (AllLeaves.bind_congr (fun a k (h : P a) => by simp only [h, ite_true]) x hx).trans (CoN.bind_leaf_ok x)
  have hle : ∀ {n : Nat} (x : CoN Tgt α n), cut x ⊑ x := fun x => by
    have h : cut x ⊑ x.bind fun a _ => .leaf (some (.ok a)) := CoN.bind_mono_right x fun a k => by
      split
      · exact CoN.le_refl _
      · exact .bot _
    rwa [CoN.bind_leaf_ok] at h
  intro n c s _ hs h
  have hub : s ⊑ cut s := (hs _).mpr fun y hy => by
    rw [← hid y (h y hy)]
    exact CoN.bind_mono_left ((hs _).mp PartialOrder.rel_refl y hy)
  rw [PartialOrder.rel_antisymm hub (hle s)]
  exact hcut s

end Trees

instance [SpawnTargets Tgt] : LoopMonad (ConcM Tgt) where
  map_adm {α β} f k := by
    have e : (fun v : ConcM Tgt α => f <$> v ⊑ k) =
        (fun v => ∀ n m, mapTree (fun p : α × Zig.Mem => (f p.1, p.2)) (v n m) ⊑ k n m) := rfl
    rw [e]
    apply admissible_pi_apply (β := fun n => Zig.Mem → Zig.CoN Tgt (α × Zig.Mem) n)
      (fun n v => ∀ m, mapTree (fun p : α × Zig.Mem => (f p.1, p.2)) (v m) ⊑ k n m)
    intro n
    apply admissible_pi_apply (β := fun _ : Zig.Mem => Zig.CoN Tgt (α × Zig.Mem) n)
      (fun m v => mapTree (fun p : α × Zig.Mem => (f p.1, p.2)) v ⊑ k n m)
    intro m c hc h
    exact mapTree_sup_le _ hc (CCPO.csup_spec hc) _ h
  Returns {α} P x := ∀ n m, AllLeaves (fun r : α × Zig.Mem => P r.1) (x n m)
  returns_true x n m := AllLeaves.intro (fun _ => trivial) (x n m)
  returns_pure h _ _ := h
  returns_bind {_ _ _ _ x _} hx h n m := AllLeaves.bind (fun a k ha => h a.1 ha k a.2) (x n m) (hx n m)
  returns_lift {α P x} h n m := by
    show AllLeaves (fun r : α × Zig.Mem => P r.1) (.leaf ((StateT.lift x : MemM α).run m))
    rw [StateT.run_lift]
    match hx : x.run with
    | none => rw [show x = ExceptT.mk none from hx]; trivial
    | some (.error e) => rw [show x = ExceptT.mk (some (.error e)) from hx]; trivial
    | some (.ok a) => rw [show x = ExceptT.mk (some (.ok a)) from hx]; exact h a hx
  returns_adm {α} P := by
    apply admissible_pi_apply (β := fun n => Zig.Mem → Zig.CoN Tgt (α × Zig.Mem) n)
      (fun n v => ∀ m, AllLeaves (fun r : α × Zig.Mem => P r.1) (v m))
    intro n
    apply admissible_pi_apply (β := fun _ : Zig.Mem => Zig.CoN Tgt (α × Zig.Mem) n)
      (fun m v => AllLeaves (fun r : α × Zig.Mem => P r.1) v)
    intro m c hc h
    exact AllLeaves.sup _ hc (CCPO.csup_spec hc) h

/-- After a loop, two continuations need to agree only on the results that the loop has. -/
theorem bind_congr_returns [SpawnTargets Tgt] {α β : Type} {x : ConcM Tgt α} {Q : α → Prop} (hx : Returns Q x)
    {k₁ k₂ : α → ConcM Tgt β} (h : ∀ a, Q a → k₁ a = k₂ a) : x >>= k₁ = x >>= k₂ := by
  funext n m
  exact AllLeaves.bind_congr (fun a k ha => congrFun (congrFun (h a.1 ha) k) a.2) (x n m) (hx n m)

/-- What every result of a loop of the semantics satisfies, the generated loop it commutes with
satisfies for its encoded results. -/
theorem returns_transfer [SpawnTargets Tgt] {σ₁ σ₂ ε₁ ε₂ : Type} {P : ε₁ → Prop} {x₁ : Zig.CM Tgt σ₁ ε₁}
    {x₂ : Zig.CM Tgt σ₂ ε₂} {enc : ε₂ → ε₁} {F : σ₂ → σ₁} {s : σ₂}
    (heq : x₁.run (F s) = mapRes enc F <$> x₂.run s) (hok : Ok P x₁) :
    Returns (fun r => P (enc r.1)) (x₂.run s) := by
  have h : Returns (fun r => P r.1) (mapRes enc F <$> x₂.run s) := heq ▸ hok (F s)
  intro n m
  have := h n m
  revert this
  show AllLeaves _ (Zig.CoN.bind _ _) → _
  generalize x₂.run s n m = y
  intro hy
  induction y with
  | leaf r => rcases r with _ | _ | a <;> exact hy
  | sync op m₀ k ih => exact fun r m => ih r m (hy r m)

/-! ## Normal form

A certificate brings both trees to one form: `sync` and `ConcM.liftMem` of single memory steps,
their binds associated to the right (`fsym_norm`'s lemmas, as `fsym` walks a concurrent body), with
the interpreter's values as encodings of the generated ones. -/

namespace Cert

variable {α β σ : Type}

theorem liftMem_map (f : α → β) (x : MemM α) :
    (ConcM.liftMem (f <$> x) : ConcM Tgt β) = f <$> ConcM.liftMem x := by
  rw [map_eq_pure_bind, map_eq_pure_bind, Zig.Auto.liftMem_bind]; rfl

/-- A pure call's encoded result, in a concurrent body. -/
theorem liftMem_lift_map (f : α → β) (x : Result α) :
    (ConcM.liftMem (StateT.lift (f <$> x)) : ConcM Tgt β) = f <$> ConcM.liftMem (StateT.lift x) := by
  rw [← liftMem_map]
  congr 1
  apply StateT.ext; intro m
  simp only [map_eq_pure_bind, StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind]

theorem liftMem_lift_bind (x : Result α) (f : α → Result β) :
    (ConcM.liftMem (StateT.lift (x >>= f)) : ConcM Tgt β) =
      ConcM.liftMem (StateT.lift x) >>= fun a => ConcM.liftMem (StateT.lift (f a)) := by
  rw [← Zig.Auto.liftMem_bind]
  congr 1
  apply StateT.ext; intro m
  simp only [StateT.run_lift, StateT.run_bind, bind_assoc, pure_bind]

theorem liftMem_lift_ite {c : Prop} [Decidable c] (x y : Result α) :
    (ConcM.liftMem (StateT.lift (if c then x else y)) : ConcM Tgt α) =
      if c then ConcM.liftMem (StateT.lift x) else ConcM.liftMem (StateT.lift y) := by
  split <;> rfl

/-- The frees of a frame's blocks, as `free_nil` and `free_cons`. -/
theorem freeC_nil (f : Zig.Ptr → ConcM Tgt PUnit) : List.forM [] f = pure () := rfl

theorem freeC_cons (f : Zig.Ptr → ConcM Tgt PUnit) (p : Zig.Ptr) (ps : List Zig.Ptr) :
    List.forM (p :: ps) f = f p >>= fun _ => List.forM ps f := rfl

private theorem map_callMC (f : α → β) (x : MemM α) :
    (f <$> Zig.callMC x : Zig.CM Tgt σ β) = Zig.callMC (f <$> x) := by
  apply StateT.ext; intro st
  rw [StateT.run_map, Zig.CNorm.run_callMC, Zig.CNorm.run_callMC, liftMem_map]
  simp only [map_eq_pure_bind, bind_assoc, pure_bind]

private theorem map_callRC (f : α → β) (x : Result α) :
    (f <$> Zig.callRC x : Zig.CM Tgt σ β) = Zig.callRC (f <$> x) := by
  apply StateT.ext; intro st
  rw [StateT.run_map, Zig.CNorm.run_callRC, Zig.CNorm.run_callRC, liftMem_lift_map]
  simp only [map_eq_pure_bind, bind_assoc, pure_bind]

/-- The exchange on a dictionary's bits with one step after the op, not one in each branch. -/
theorem cmpxchgAsCOf_eq {n : Nat} [Zig.Packed α n] (o : Zig.ByteOrder) (s l : Zig.AtomicOrder) (a : Nat)
    (p : Zig.Ptr) (x y : α) : (Zig.cmpxchgAsCOf o s l a p x y : Zig.CM Tgt σ (Option α)) =
      Zig.cmpxchgCOf o s l a p (Zig.Packed.toBits x) (Zig.Packed.toBits y) >>= fun r =>
        Zig.callRC (r.elim (pure none) fun b => some <$> Zig.Packed.ofBits? b) := by
  unfold Zig.cmpxchgAsCOf
  exact bind_congr fun
    | none => rfl
    | some _ => map_callRC ..

theorem cmpxchgWeakAsCOf_eq {n : Nat} [Zig.Packed α n] (o : Zig.ByteOrder) (s l : Zig.AtomicOrder) (a : Nat)
    (p : Zig.Ptr) (x y : α) : (Zig.cmpxchgWeakAsCOf o s l a p x y : Zig.CM Tgt σ (Option α)) =
      Zig.cmpxchgWeakCOf o s l a p (Zig.Packed.toBits x) (Zig.Packed.toBits y) >>= fun r =>
        Zig.callRC (r.elim (pure none) fun b => some <$> Zig.Packed.ofBits? b) := by
  unfold Zig.cmpxchgWeakAsCOf
  exact bind_congr fun
    | none => rfl
    | some _ => map_callRC ..

/-- A spawned thread drops its function's result, so the encoding of the result too. -/
theorem discard_map (f : α → β) (x : ConcM Tgt α) : (discard (f <$> x) : ConcM Tgt Unit) = discard x := by
  simp only [discard, Functor.discard, LawfulFunctor.map_const, Function.comp_apply, Functor.map_map,
    Function.const_apply, Function.const]

/-- A spawn's stop, with the result type written out: `simp` does not unfold `SyncOp.Resp`. -/
def spawnStop (t : Tgt) : ConcM Tgt (Except Zig.ErrName Zig.ThreadId) := ConcM.sync (.spawn t)

/-- `Zig.spawnWithPolicyC` without the locals, which it does not read. -/
def spawnTree (policy : Zig.SpawnPolicy) (t : Tgt) : ConcM Tgt (Except Zig.ErrName Zig.ThreadId) :=
  match policy with
  | .available => spawnStop t
  | .fallible => do
    let c : Nat ← ConcM.sync (.pick (Zig.assignmentCount (Zig.spawnErrors.size + 1)))
    let admits ← ConcM.liftMem (do pure (← get).spawnAdmits)
    let choice := Zig.assignmentOutcome admits c
    if choice = 0 then spawnStop t else pure (.error (Zig.spawnErrorAt (choice - 1)))

theorem spawnWithPolicyC_lift (policy : Zig.SpawnPolicy) (t : Tgt) :
    (Zig.spawnWithPolicyC policy t : Zig.CM Tgt σ _) = StateT.lift (spawnTree policy t) := by
  cases policy with
  | available => rfl
  | fallible =>
    have lift_bind {α β : Type} (x : ConcM Tgt α) (f : α → ConcM Tgt β) :
        (StateT.lift (x >>= f) : Zig.CM Tgt σ β) = StateT.lift x >>= fun a => StateT.lift (f a) := by
      apply StateT.ext; intro s
      simp only [StateT.run_lift, StateT.run_bind, bind_assoc, pure_bind]
    unfold Zig.spawnWithPolicyC Zig.assignmentChoiceC Zig.spawnOutcomeC spawnTree
    simp only [bind_assoc, pure_bind]
    refine .trans ?_ (lift_bind _ _).symm
    refine bind_congr fun c => ?_
    refine .trans ?_ (lift_bind _ _).symm
    refine bind_congr fun a => ?_
    by_cases h : Zig.assignmentOutcome a c = 0
    · simp only [h, ite_true]; rfl
    · simp only [h, ite_false]; rfl

theorem spawnC_lift (t : Tgt) : (Zig.spawnC t : Zig.CM Tgt σ _) = StateT.lift (spawnTree .available t) := rfl

/-! ### Atomic ops on a `bool`

The interpreter's op on the `Value`s of the dictionary `boolPacked` is the generated one on `Bool`. -/

section BoolAtomic
variable (o : Zig.ByteOrder) (r s l : Zig.AtomicOrder) (a : Nat) (p : Zig.Ptr) (x y : Bool)

theorem boolPacked_ok : boolPacked.ok (.bool x) = true := rfl

/-- The two dictionaries read the same bits to the same value, after any op on the bits. -/
private theorem callMC_bool (m : MemM (BitVec 1)) :
    (Zig.callMC (m >>= fun b => StateT.lift (@Zig.Packed.ofBits? Value 1 boolPacked.inst b)) : Zig.CM Tgt σ Value) =
      Value.bool <$> Zig.callMC (m >>= fun b => StateT.lift (Zig.Packed.ofBits? b)) := by
  rw [map_callMC, map_bind]; rfl

/-- As `callMC_bool`, for the ops at a big-endian target. -/
private theorem callRC_bool (m : Zig.CM Tgt σ (BitVec 1)) :
    (m >>= fun b => Zig.callRC (@Zig.Packed.ofBits? Value 1 boolPacked.inst b)) =
      Value.bool <$> (m >>= fun b => Zig.callRC (Zig.Packed.ofBits? b)) := by
  rw [map_bind]; rfl

theorem atomicLoadBits_bool : (atomicLoadBits o (some r) a p boolPacked : Zig.CM Tgt Frame Value) =
    Value.bool <$> (match o with
      | .little => Zig.atomicLoadAsC Bool r a p
      | .big => Zig.atomicLoadAsCOf .big Bool r a p) := by
  cases o
  · exact (bind_congr fun _ => callMC_bool _).trans (map_bind ..).symm
  · exact callRC_bool _

theorem atomicLoadBits_bool_unordered : (atomicLoadBits o none a p boolPacked : Zig.CM Tgt Frame Value) =
    Value.bool <$> (match o with
      | .little => Zig.atomicLoadUnorderedAsC Bool a p
      | .big => Zig.atomicLoadUnorderedAsCOf .big Bool a p) := by
  cases o
  · exact (bind_congr fun _ => callMC_bool _).trans (map_bind ..).symm
  · exact callRC_bool _

theorem atomicStoreBits_bool :
    (atomicStoreBits o (some r) a p boolPacked (.bool x) : Zig.CM Tgt Frame Unit) = match o with
      | .little => Zig.atomicStoreAsC r a p x
      | .big => Zig.atomicStoreAsCOf .big r a p x := by
  cases o <;> rfl

theorem atomicStoreBits_bool_unordered :
    (atomicStoreBits o none a p boolPacked (.bool x) : Zig.CM Tgt Frame Unit) = match o with
      | .little => Zig.atomicStoreUnorderedAsC a p x
      | .big => Zig.atomicStoreUnorderedAsCOf .big a p x := by
  cases o <;> rfl

theorem atomicRmwBits_bool (op : RmwOp) :
    (atomicRmwBits o op r a p boolPacked (.bool x) : Zig.CM Tgt Frame Value) =
      Value.bool <$> (match o with
        | .little => Zig.atomicRmwAsC (rmwOf op) r a p x
        | .big => Zig.atomicRmwAsCOf .big (rmwOf op) r a p x) := by
  cases o
  · exact (bind_congr fun _ => callMC_bool _).trans (map_bind ..).symm
  · exact callRC_bool _

/-- Two encodings of a step's result agree if they agree after every message. -/
private theorem callMC_map_congr {β γ δ ε : Type} {φ : γ → ε} {ψ : δ → ε} {f : β → MemM γ} {g : β → MemM δ}
    (m : MemM β) (h : ∀ b, φ <$> f b = ψ <$> g b) :
    (φ <$> Zig.callMC (m >>= f) : Zig.CM Tgt σ ε) = ψ <$> Zig.callMC (m >>= g) := by
  rw [map_callMC, map_callMC, map_bind, map_bind]
  exact congrArg _ (bind_congr h)

theorem cmpxchgBits_bool (weak : Bool) :
    (cmpxchgBits o weak s l a p boolPacked (.bool x) (.bool y) : Zig.CM Tgt Frame Value) =
      Value.ofOpt Value.bool <$> (match o, weak with
        | .little, true => Zig.cmpxchgWeakAsC s l a p x y
        | .little, false => Zig.cmpxchgAsC s l a p x y
        | .big, true => Zig.cmpxchgWeakAsCOf .big s l a p x y
        | .big, false => Zig.cmpxchgAsCOf .big s l a p x y) := by
  cases o <;> cases weak <;> simp only [cmpxchgBits]
  · unfold Zig.cmpxchgAsC
    rw [map_bind, map_bind]
    exact bind_congr fun _ => callMC_map_congr _ fun b => by cases b <;> rfl
  · unfold Zig.cmpxchgWeakAsC
    rw [map_bind, map_bind]
    exact bind_congr fun _ => callMC_map_congr _ fun b => by cases b <;> rfl
  · unfold Zig.cmpxchgAsCOf
    rw [map_bind, map_bind]
    exact bind_congr fun b => by cases b <;> rfl
  · unfold Zig.cmpxchgWeakAsCOf
    rw [map_bind, map_bind]
    exact bind_congr fun b => by cases b <;> rfl

end BoolAtomic

attribute [air_sem] boolPacked_ok atomicLoadBits_bool atomicLoadBits_bool_unordered atomicStoreBits_bool
  atomicStoreBits_bool_unordered atomicRmwBits_bool cmpxchgBits_bool

attribute [air_sem] spawnWithPolicyC_lift spawnC_lift Zig.joinC Zig.detachC

attribute [air_sem] freeC_nil freeC_cons liftMem_map liftMem_lift_map liftMem_lift_bind liftMem_lift_ite
  Zig.Auto.liftMem_bind Zig.Auto.liftMem_ite Zig.Auto.liftMem_throw Zig.CNorm.liftMem_pure Zig.CNorm.liftMem_lift_pure
  Zig.CNorm.liftMem_lift_throw Zig.CNorm.run_callC Zig.CNorm.run_callMC Zig.CNorm.run_callRC
  Zig.CNorm.run_pickC Zig.CNorm.run_throw Zig.CNorm.throw_bind Zig.CNorm.pick_assoc
  -- The atomic arms, down to the picks and memory steps that the generated ops unfold to too.
  evalAtomic orderOf? writeOrder readOrder rmwOf atomicAt? Value.asPtr Value.asOptPtr packedOperand Zig.trunc atomicLoadInt atomicStoreInt
  cmpxchgInt atomicLoadPtr atomicStorePtr cmpxchgPtr BitVec.setWidth_eq BitVec.signExtend_eq
  Zig.atomicLoadCOf Zig.atomicStoreCOf Zig.atomicRmwCOf Zig.cmpxchgCOf Zig.cmpxchgWeakCOf
  Zig.atomicLoadUnorderedCOf Zig.atomicStoreUnorderedCOf Zig.ByteOrder.swapBits
  Zig.atomicLoadC Zig.atomicStoreC Zig.atomicRmwC Zig.cmpxchgC Zig.cmpxchgWeakC
  Zig.atomicLoadUnorderedC Zig.atomicStoreUnorderedC Zig.atomicLoadPtrC Zig.atomicStorePtrC
  Zig.atomicXchgPtrC Zig.cmpxchgPtrC Zig.cmpxchgWeakPtrC Zig.atomicLoadUnorderedEncC
  Zig.atomicStoreUnorderedEncC Zig.atomicLoadAsC Zig.atomicStoreAsC Zig.atomicRmwAsC Zig.cmpxchgAsC
  Zig.cmpxchgWeakAsC Zig.atomicLoadUnorderedAsC Zig.atomicStoreUnorderedAsC Zig.atomicLoadAsCOf
  Zig.atomicStoreAsCOf Zig.atomicRmwAsCOf cmpxchgAsCOf_eq cmpxchgWeakAsCOf_eq
  Zig.atomicLoadUnorderedAsCOf Zig.atomicStoreUnorderedAsCOf

end Cert

end Air2Lean.Sem
