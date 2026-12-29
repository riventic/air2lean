import Air2Lean.SemConc

/-!
# Whole programs under the scheduler

A certificate relates a function's tree of sync ops to the generated one (`Air2Lean/SemConc.lean`). A
tree holds a spawned child as data, so it says nothing about what the child does. The scheduler
(`Zig.Sched.run`) runs the child by a dispatcher: `Sem.dispatch` for the semantics, the generated
`dispatch` for the generated program. This file carries the relation of the trees and of the
dispatchers to whole runs, once for every program:

* `wholeRun_le`: if the main trees are related and so are the two dispatchers on the targets that are
  spawned, each whole run of the first program that has a result (a value, a panic, a deadlock) has the
  same result in the second one, for every environment, schedule, fuel and start memory.
* `wholeRun_eq`: with equal trees, the whole runs are equal.

The relation is `LeOn P`: the order of trees `⊑`, where every target that the first tree spawns is in
`P`. So a program needs the dispatch equation only for the workers that its trees spawn, not for every
target of the program.
-/

namespace Air2Lean.Sem

open Zig (ConcM CoN Mem SyncOp Result)
open Lean.Order

/-- The target of a new thread that the op starts. -/
def startsOf {Tgt : Type} : SyncOp Tgt → Option Tgt
  | .spawn t | .spawnGated t => some t
  | _ => none

/-- `x ⊑ y`, and every target that `x` spawns is in `P`. -/
inductive LeOn {Tgt α : Type} (P : Tgt → Prop) : {n : Nat} → CoN Tgt α n → CoN Tgt α n → Prop where
  | bot {n : Nat} (y : CoN Tgt α n) : LeOn P (.leaf none) y
  | leaf {n : Nat} (r : Except Zig.Error α) : LeOn P (n := n) (.leaf (some r)) (.leaf (some r))
  | sync {n : Nat} (op : SyncOp Tgt) (m₀ : Mem) (k₁ k₂ : op.Resp → Mem → CoN Tgt α n)
      (hop : ∀ t, startsOf op = some t → P t) (h : ∀ r m, LeOn P (k₁ r m) (k₂ r m)) :
      LeOn P (.sync op m₀ k₁) (.sync op m₀ k₂)

section Rules

variable {Tgt α β : Type} {P : Tgt → Prop}

/-- With every target allowed, the relation is the order of trees. -/
theorem LeOn.of_le (hP : ∀ t, P t) {n : Nat} {x y : CoN Tgt α n} (h : CoN.le x y) : LeOn P x y := by
  induction h with
  | bot y => exact .bot y
  | leaf r => exact .leaf r
  | sync op m₀ k₁ k₂ _ ih => exact .sync op m₀ k₁ k₂ (fun t _ => hP t) ih

theorem LeOn.bind {n : Nat} {x y : CoN Tgt α n} {f g : α → (k : Nat) → CoN Tgt β k}
    (h : LeOn P x y) (hf : ∀ a k, LeOn P (f a k) (g a k)) : LeOn P (x.bind f) (y.bind g) := by
  induction h with
  | bot y => exact .bot _
  | leaf r => cases r with
    | error e => exact .leaf _
    | ok a => exact hf a _
  | sync op m₀ k₁ k₂ hop _ ih => exact .sync op m₀ _ _ hop ih

/-- The relation of two runs, at every depth and start memory. -/
def LeOnM (P : Tgt → Prop) (x y : ConcM Tgt α) : Prop := ∀ n m, LeOn P (x n m) (y n m)

theorem LeOnM.bind {x y : ConcM Tgt α} {f g : α → ConcM Tgt β} (h : LeOnM P x y)
    (hf : ∀ a, LeOnM P (f a) (g a)) : LeOnM P (x >>= f) (y >>= g) :=
  fun n m => LeOn.bind (h n m) fun a k => hf a.1 k a.2

theorem LeOnM.liftMem (x : Zig.MemM α) : LeOnM P (ConcM.liftMem x : ConcM Tgt α) (ConcM.liftMem x) := by
  intro n m
  show LeOn P (.leaf (x.run m)) (.leaf (x.run m))
  match h : x.run m with
  | none => exact .bot _
  | some r => exact .leaf r

theorem LeOnM.pure (a : α) : LeOnM P (Pure.pure a : ConcM Tgt α) (Pure.pure a) := fun _ _ => .leaf _

theorem LeOnM.throw (e : Zig.Error) :
    LeOnM P (MonadExcept.throw e : ConcM Tgt α) (MonadExcept.throw e) := fun _ _ => .leaf _

theorem LeOnM.ite {c : Prop} [Decidable c] {x₁ x₂ y₁ y₂ : ConcM Tgt α} (h₁ : c → LeOnM P x₁ y₁)
    (h₂ : ¬ c → LeOnM P x₂ y₂) : LeOnM P (if c then x₁ else x₂) (if c then y₁ else y₂) := by
  split
  · exact h₁ ‹_›
  · exact h₂ ‹_›

/-- A stop: a spawn's target is in `P`. -/
theorem LeOnM.sync (op : SyncOp Tgt) (hop : ∀ t, startsOf op = some t → P t) :
    LeOnM P (ConcM.sync op) (ConcM.sync op) := by
  intro n m
  cases n with
  | zero => exact .bot _
  | succ n => exact .sync _ _ _ _ hop fun _ _ => .leaf _

/-- A stop whose native code may change the caller's `errno`. -/
theorem LeOnM.syncErrno (op : SyncOp Tgt) (hop : ∀ t, startsOf op = some t → P t) :
    LeOnM P (ConcM.syncErrno op) (ConcM.syncErrno op) :=
  .bind (.sync op hop) fun _ => .liftMem _

theorem LeOnM.map {x y : ConcM Tgt α} (f : α → β) (h : LeOnM P x y) : LeOnM P (f <$> x) (f <$> y) :=
  h.bind fun _ => .pure _

theorem LeOnM.discard {x : ConcM Tgt α} (h : LeOnM P x x) : LeOnM P (discard x) (discard x) := h.map _

/-- `LeOnM` of a body with locals, from every state. The rules are for one tree on both sides: which targets
it spawns (`LeOnS P x x`), with a rule per step of the generated code. -/
def LeOnS {σ : Type} (P : Tgt → Prop) (x : Zig.CM Tgt σ α) : Prop := ∀ s, LeOnM P (x.run s) (x.run s)

variable {σ : Type}

theorem LeOnS.run' {x : Zig.CM Tgt σ α} (h : LeOnS P x) (s : σ) : LeOnM P (x.run' s) (x.run' s) :=
  (h s).bind fun _ => .pure _

theorem LeOnS.bind {x : Zig.CM Tgt σ α} {f : α → Zig.CM Tgt σ β} (h : LeOnS P x) (hf : ∀ a, LeOnS P (f a)) :
    LeOnS P (x >>= f) := fun s => (h s).bind fun r => hf r.1 r.2

theorem LeOnS.pure (a : α) : LeOnS P (Pure.pure a : Zig.CM Tgt σ α) := fun _ => .pure _

theorem LeOnS.get : LeOnS P (MonadState.get : Zig.CM Tgt σ σ) := fun _ => .pure _

theorem LeOnS.lift {x : ConcM Tgt α} (h : LeOnM P x x) : LeOnS P (StateT.lift x : Zig.CM Tgt σ α) :=
  fun _ => h.bind fun _ => .pure _

theorem LeOnS.callMC (x : Zig.MemM α) : LeOnS P (Zig.callMC x : Zig.CM Tgt σ α) := .lift (.liftMem x)

theorem LeOnS.callRC (x : Zig.Result α) : LeOnS P (Zig.callRC x : Zig.CM Tgt σ α) := .lift (.liftMem _)

theorem LeOnS.liftM (x : Zig.MemM α) : LeOnS P (_root_.liftM x : Zig.CM Tgt σ α) := .callMC x

theorem LeOnS.liftR (x : Zig.Result α) : LeOnS P (_root_.liftM x : Zig.CM Tgt σ α) := .callRC x

/-- An atomic op: the oracle's pick, then a step in memory. -/
theorem LeOnS.pickMC (count : Mem → Nat) (k : Nat → Zig.MemM α) :
    LeOnS P (do let c ← Zig.pickC count; Zig.callMC (k c) : Zig.CM Tgt σ α) :=
  .bind (.lift (.sync _ nofun)) fun _ => .callMC _

/-- A spawn is of a target in `P`. -/
theorem LeOnS.spawnC {t : Tgt} (h : P t) : LeOnS P (Zig.spawnC t : Zig.CM Tgt σ _) :=
  .lift (.syncErrno _ fun _ ht => Option.some.inj ht ▸ h)

theorem LeOnS.joinC (tid : Zig.ThreadId) : LeOnS P (Zig.joinC tid : Zig.CM Tgt σ Unit) :=
  .lift (.bind (.liftMem _) fun _ => .sync _ nofun)

end Rules

/-! ## The simulation -/

namespace Whole

open Zig.Sched (TS Paused State Out outOf settle turnTrace tail mainEnds go nextWith startWith canGo)

variable {Tgt α β : Type} {P : Tgt → Prop}

/-- Two threads at the same stop, their rests related. -/
inductive TSRel (P : Tgt → Prop) : TS Tgt β → TS Tgt β → Prop where
  | done : TSRel P .done .done
  | paused (d : Nat) (op : SyncOp Tgt) (k₁ k₂ : op.Resp → Mem → CoN Tgt (β × Mem) d)
      (hop : ∀ t, startsOf op = some t → P t) (h : ∀ r m, LeOn P (k₁ r m) (k₂ r m)) :
      TSRel P (.paused ⟨d, op, k₁⟩) (.paused ⟨d, op, k₂⟩)

/-- Two states of the scheduler with related threads and the same memory and choices. -/
inductive StateRel (P : Tgt → Prop) : State Tgt α → State Tgt α → Prop where
  | mk (m₁ m₂ : TS Tgt α) (kids₁ kids₂ : Array (TS Tgt Unit)) (mem : Mem) (step : Nat) (trace : Array Nat)
      (hm : TSRel P m₁ m₂) (hs : kids₁.size = kids₂.size)
      (hk : ∀ i (h₁ : i < kids₁.size) (h₂ : i < kids₂.size), TSRel P kids₁[i] kids₂[i]) :
      StateRel P ⟨m₁, kids₁, mem, step, trace⟩ ⟨m₂, kids₂, mem, step, trace⟩

/-- Two results of a turn: the first has none, or both end in the same error, or both go on. -/
inductive ResRel (P : Tgt → Prop) : Except (Option Zig.Error) (TS Tgt β × Option β × State Tgt α) →
    Except (Option Zig.Error) (TS Tgt β × Option β × State Tgt α) → Prop where
  | none (r) : ResRel P (.error none) r
  | error (e) : ResRel P (.error e) (.error e)
  | ok (ts₁ ts₂) (v : Option β) (s₁ s₂) (ht : TSRel P ts₁ ts₂) (hs : StateRel P s₁ s₂) :
      ResRel P (.ok (ts₁, v, s₁)) (.ok (ts₂, v, s₂))

/-- A turn that branches keeps its choices next to the result. -/
theorem ResRel.ite {γ : Type} {c : Prop} [Decidable c]
    {x₁ x₂ y₁ y₂ : Except (Option Zig.Error) (TS Tgt β × Option β × State Tgt α) × γ}
    (h₁ : c → ResRel P x₁.1 y₁.1) (h₂ : ¬ c → ResRel P x₂.1 y₂.1) :
    ResRel P (if c then x₁ else x₂).1 (if c then y₁ else y₂).1 := by
  by_cases h : c
  · simpa only [h, ite_true] using h₁ h
  · simpa only [h, ite_false] using h₂ h

theorem kids_getElem? {kids₁ kids₂ : Array (TS Tgt Unit)} (hs : kids₁.size = kids₂.size)
    (hk : ∀ i (h₁ : i < kids₁.size) (h₂ : i < kids₂.size), TSRel P kids₁[i] kids₂[i]) (i : Nat) :
    (kids₁[i]? = none ∧ kids₂[i]? = none) ∨
      ∃ t₁ t₂, kids₁[i]? = some t₁ ∧ kids₂[i]? = some t₂ ∧ TSRel P t₁ t₂ := by
  by_cases h : i < kids₁.size
  · exact .inr ⟨_, _, Array.getElem?_eq_getElem h, Array.getElem?_eq_getElem (hs ▸ h), hk i h (hs ▸ h)⟩
  · exact .inl ⟨Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)⟩

theorem isDone_eq {s₁ s₂ : State Tgt α} (h : StateRel P s₁ s₂) (t : Zig.ThreadId) :
    s₁.isDone t = s₂.isDone t := by
  obtain ⟨m₁, m₂, kids₁, kids₂, mem, step, trace, hm, hs, hk⟩ := h
  unfold State.isDone
  split
  · cases hm <;> rfl
  · rcases kids_getElem? hs hk (t - 1) with ⟨e₁, e₂⟩ | ⟨t₁, t₂, e₁, e₂, ht⟩
    · simp only [e₁, e₂]
    · simp only [e₁, e₂]; cases ht <;> rfl

theorem canGo_eq {s₁ s₂ : State Tgt α} (h : StateRel P s₁ s₂) (t : Zig.ThreadId) (op : SyncOp Tgt) :
    canGo s₁ t op = canGo s₂ t op := by
  have hd := isDone_eq h
  obtain ⟨m₁, m₂, kids₁, kids₂, mem, step, trace, hm, hs, hk⟩ := h
  cases op <;> simp only [canGo, hd]

/-- The threads that can go on are read from the stops alone. -/
theorem ready_eq {s₁ s₂ : State Tgt α} (h : StateRel P s₁ s₂) : s₁.ready = s₂.ready := by
  have hc := canGo_eq h
  obtain ⟨m₁, m₂, kids₁, kids₂, mem, step, trace, hm, hs, hk⟩ := h
  unfold State.ready
  simp only [hc]
  congr 1
  · cases hm <;> rfl
  · -- Both arrays are the image of the same array of stops.
    let go₂ (s : State Tgt α) (i : Nat) (ts : TS Tgt Unit) : Option Zig.ThreadId := match ts with
      | .paused p => if canGo s (i + 1) p.op then some (i + 1) else none
      | .done => none
    apply Array.ext'
    simp only [Array.toList_filterMap, Array.toList_zipIdx]
    have key : ∀ (l₁ l₂ : List (TS Tgt Unit)) (j : Nat), l₁.length = l₂.length →
        (∀ i (h₁ : i < l₁.length) (h₂ : i < l₂.length), TSRel P l₁[i] l₂[i]) → ∀ s : State Tgt α,
        (l₁.zipIdx j).filterMap (fun x => go₂ s x.2 x.1) = (l₂.zipIdx j).filterMap (fun x => go₂ s x.2 x.1) := by
      intro l₁
      induction l₁ with
      | nil => intro l₂ j hl _ s; cases l₂ with
        | nil => rfl
        | cons => cases hl
      | cons a l₁ ih => intro l₂ j hl hr s; cases l₂ with
        | nil => cases hl
        | cons b l₂ =>
          have h0 : go₂ s j a = go₂ s j b := by
            have := hr 0 (by simp) (by simp)
            simp only [List.getElem_cons_zero] at this
            cases this <;> rfl
          have ht := ih l₂ (j + 1) (by simpa using hl) (fun i h₁ h₂ => by
            have := hr (i + 1) (by simpa using h₁) (by simpa using h₂)
            simpa only [List.getElem_cons_succ] using this) s
          simp only [List.zipIdx_cons, List.filterMap_cons, h0, ht]
    exact key kids₁.toList kids₂.toList 0 (by simpa using hs)
      (fun i h₁ h₂ => by simpa using hk i (by simpa using h₁) (by simpa using h₂)) _

theorem anyRunning_eq {s₁ s₂ : State Tgt α} (h : StateRel P s₁ s₂) : s₁.anyRunning = s₂.anyRunning := by
  obtain ⟨m₁, m₂, kids₁, kids₂, mem, step, trace, hm, hs, hk⟩ := h
  unfold State.anyRunning
  congr 1
  · cases hm <;> rfl
  · rw [Bool.eq_iff_iff, Array.any_eq_true, Array.any_eq_true]
    constructor
    · rintro ⟨i, h₁, hi⟩
      have h₂ : i < kids₂.size := hs ▸ h₁
      refine ⟨i, h₂, ?_⟩
      have := hk i h₁ h₂
      revert this hi
      generalize kids₁[i] = a; generalize kids₂[i] = b
      intro hi this; cases this <;> exact hi
    · rintro ⟨i, h₂, hi⟩
      have h₁ : i < kids₁.size := hs ▸ h₂
      refine ⟨i, h₁, ?_⟩
      have := hk i h₁ h₂
      revert this hi
      generalize kids₁[i] = a; generalize kids₂[i] = b
      intro hi this; cases this <;> exact hi

/-- Whether a detached thread still runs is read from the stops and the memory alone. -/
theorem detachedRuns_eq {s₁ s₂ : State Tgt α} (h : StateRel P s₁ s₂) (m : Mem) :
    s₁.detachedRuns m = s₂.detachedRuns m := by
  obtain ⟨m₁, m₂, kids₁, kids₂, mem, step, trace, hm, hs, hk⟩ := h
  unfold State.detachedRuns
  rw [Bool.eq_iff_iff, Array.any_eq_true, Array.any_eq_true]
  simp only [Array.size_zipIdx, Array.getElem_zipIdx]
  constructor
  · rintro ⟨i, h₁, hi⟩
    refine ⟨i, hs ▸ h₁, ?_⟩
    have := hk i h₁ (hs ▸ h₁)
    revert this hi
    generalize kids₁[i] = a; generalize kids₂[i]'(hs ▸ h₁) = b
    intro hi this; cases this <;> exact hi
  · rintro ⟨i, h₂, hi⟩
    refine ⟨i, hs ▸ h₂, ?_⟩
    have := hk i (hs ▸ h₂) h₂
    revert this hi
    generalize kids₁[i]'(hs ▸ h₂) = a; generalize kids₂[i] = b
    intro hi this; cases this <;> exact hi

theorem settle_rel {s₁ s₂ : State Tgt α} (h : StateRel P s₁ s₂) (t : Zig.ThreadId) {n : Nat}
    {x y : CoN Tgt (β × Mem) n} (hxy : LeOn P x y) : ResRel P (settle t s₁ x) (settle t s₂ y) := by
  have hl (m : Mem) : s₁.leaks m = s₂.leaks m := by simp only [State.leaks, detachedRuns_eq h]
  obtain ⟨m₁, m₂, kids₁, kids₂, mem, step, trace, hm, hs, hk⟩ := h
  cases hxy with
  | bot y => exact .none _
  | leaf r =>
    rcases r with e | ⟨v, m⟩
    · exact .error _
    · simp only [settle, hl]
      split
      · exact .error _
      · exact .ok _ _ _ _ _ .done ⟨_, _, _, _, _, _, _, hm, hs, hk⟩
  | sync op m₀ k₁ k₂ hop hk' =>
    exact .ok _ _ _ _ _ (.paused _ op k₁ k₂ hop hk') ⟨_, _, _, _, _, _, _, hm, hs, hk⟩

/-- A step on the memory of the run, then a related rest. -/
theorem onMem_rel {γ : Type} {s₁ s₂ : State Tgt α} (h : StateRel P s₁ s₂) (x : Zig.MemM γ)
    {f g : γ × State Tgt α → Except (Option Zig.Error) (TS Tgt β × Option β × State Tgt α)}
    (hfg : ∀ c u₁ u₂, StateRel P u₁ u₂ → u₁.mem = u₂.mem → ResRel P (f (c, u₁)) (g (c, u₂))) :
    ResRel P (s₁.onMem x >>= f) (s₂.onMem x >>= g) := by
  obtain ⟨m₁, m₂, kids₁, kids₂, mem, step, trace, hm, hs, hk⟩ := h
  simp only [State.onMem]
  split
  · exact hfg _ _ _ ⟨_, _, _, _, _, _, _, hm, hs, hk⟩ rfl
  · exact .error _
  · exact .none _

theorem StateRel.push {s₁ s₂ : State Tgt α} (h : StateRel P s₁ s₂) {t₁ t₂ : TS Tgt Unit} (ht : TSRel P t₁ t₂) :
    StateRel P { s₁ with kids := s₁.kids.push t₁ } { s₂ with kids := s₂.kids.push t₂ } := by
  obtain ⟨m₁, m₂, kids₁, kids₂, mem, step, trace, hm, hs, hk⟩ := h
  refine ⟨_, _, _, _, _, _, _, hm, by simp only [Array.size_push, hs], fun i h₁ h₂ => ?_⟩
  simp only [Array.getElem_push, hs]
  split
  · exact hk _ _ _
  · exact ht

theorem chooseMany_rel (o : Nat → Nat) (cs : List Nat) : ∀ {s₁ s₂ : State Tgt α}, StateRel P s₁ s₂ →
    (s₁.chooseMany o cs).1 = (s₂.chooseMany o cs).1 ∧
      StateRel P (s₁.chooseMany o cs).2 (s₂.chooseMany o cs).2 := by
  induction cs with
  | nil => exact fun h => ⟨rfl, h⟩
  | cons c cs ih =>
    intro s₁ s₂ h
    obtain ⟨m₁, m₂, kids₁, kids₂, mem, step, trace, hm, hs, hk⟩ := h
    obtain ⟨hc, hr⟩ := ih (s₁ := ⟨m₁, kids₁, mem, step + 1, trace.push c⟩)
      (s₂ := ⟨m₂, kids₂, mem, step + 1, trace.push c⟩) ⟨_, _, _, _, _, _, _, hm, hs, hk⟩
    exact ⟨congrArg (_ :: ·) hc, hr⟩

variable {D₁ D₂ : Tgt → ConcM Tgt Unit}

theorem turn_rel (env : Zig.Env) (hD : ∀ t, P t → LeOnM P (D₁ t) (D₂ t)) (fuel : Nat) (o : Nat → Nat)
    (t : Zig.ThreadId) {s₁ s₂ : State Tgt α} (h : StateRel P s₁ s₂) (d : Nat) (op : SyncOp Tgt)
    (k₁ k₂ : op.Resp → Mem → CoN Tgt (β × Mem) d) (hop : ∀ t, startsOf op = some t → P t)
    (hk' : ∀ r m, LeOn P (k₁ r m) (k₂ r m)) :
    ResRel P (turnTrace env D₁ fuel o t s₁ ⟨d, op, k₁⟩).1 (turnTrace env D₂ fuel o t s₂ ⟨d, op, k₂⟩).1 := by
  obtain ⟨m₁, m₂, kids₁, kids₂, mem, step, trace, hm, hs, hk⟩ := h
  -- States with these threads and any memory and choices are related.
  have rel (mem : Mem) (step : Nat) (trace : Array Nat) :
      StateRel P ⟨m₁, kids₁, mem, step, trace⟩ ⟨m₂, kids₂, mem, step, trace⟩ :=
    ⟨_, _, _, _, _, _, _, hm, hs, hk⟩
  cases op with
  | yield | gate => exact settle_rel (rel _ _ _) t (hk' _ _)
  | choose n => exact settle_rel (rel _ _ _) t (hk' _ _)
  | pick count => exact settle_rel (rel _ _ _) t (hk' _ _)
  | asyncChoice => exact settle_rel (rel _ _ _) t (hk' _ _)
  | join tid =>
    refine onMem_rel (rel _ _ _) _ fun c u₁ u₂ hu hmem => ?_
    dsimp only
    rw [hmem]
    exact settle_rel hu t (hk' _ _)
  | spawnGated tgt =>
    refine onMem_rel (rel _ _ _) _ fun c u₁ u₂ hu hmem => ?_
    dsimp only
    rw [hmem]
    exact settle_rel (hu.push (.paused _ _ _ _ (by nofun) fun _ m => hD _ (hop _ rfl) _ m)) t (hk' _ _)
  | spawn tgt =>
    have child : ∀ (mem : Mem) (step : Nat) (trace : Array Nat),
        ResRel P
          (State.onMem ⟨m₁, kids₁, mem, step, trace⟩ Zig.Thread.fork >>= fun (child, s) =>
            settle t { s with kids := s.kids.push (.paused ⟨fuel, .yield, fun _ m => D₁ tgt fuel m⟩) }
              (k₁ (.ok child) s.mem))
          (State.onMem ⟨m₂, kids₂, mem, step, trace⟩ Zig.Thread.fork >>= fun (child, s) =>
            settle t { s with kids := s.kids.push (.paused ⟨fuel, .yield, fun _ m => D₂ tgt fuel m⟩) }
              (k₂ (.ok child) s.mem)) := by
      intro mem step trace
      refine onMem_rel (rel _ _ _) _ fun c u₁ u₂ hu hmem => ?_
      dsimp only
      rw [hmem]
      exact settle_rel (hu.push (.paused _ _ _ _ (by nofun) fun _ m => hD _ (hop _ rfl) _ m)) t (hk' _ _)
    cases he : env.spawn with
    | available =>
      simp only [turnTrace, State.spawnOutcome, he]
      exact child _ _ _
    | fallible =>
      simp only [turnTrace, State.spawnOutcome, he, State.choose]
      exact ResRel.ite (fun _ => child _ _ _) fun _ => settle_rel (rel _ _ _) t (hk' _ _)
  | wait ptr e sh =>
    simp only [turnTrace, State.onMem]
    generalize ((Zig.Thread.futexWait ptr e sh).run { mem with current := t }).run = r
    rcases r with _ | _ | ⟨_ | _, m⟩
    · exact .none _
    · exact .error _
    · exact settle_rel (rel _ _ _) t (hk' _ _)
    · dsimp only [State.choose]
      exact ResRel.ite (fun _ => settle_rel (rel _ _ _) t (hk' _ _))
        fun _ => .ok _ _ _ _ _ (.paused _ _ _ _ hop hk') (rel _ _ _)
  | unfairWait ptr =>
    simp only [turnTrace, State.onMem]
    generalize ((Zig.Thread.unfairWait ptr).run { mem with current := t }).run = r
    rcases r with _ | _ | ⟨_ | _, m⟩
    · exact .none _
    · exact .error _
    · exact settle_rel (rel _ _ _) t (hk' _ _)
    · dsimp only [State.choose]
      exact ResRel.ite (fun _ => settle_rel (rel _ _ _) t (hk' _ _))
        fun _ => .ok _ _ _ _ _ (.paused _ _ _ _ hop hk') (rel _ _ _)
  | wake ptr n =>
    simp only [turnTrace, State.chooseWake]
    obtain ⟨hc, hr⟩ := chooseMany_rel o _ (rel { mem with current := t } step trace)
    rw [hc]
    refine onMem_rel hr _ fun c u₁ u₂ hu hmem => ?_
    dsimp only
    rw [hmem]
    exact settle_rel hu t (hk' _ _)

/-- Related stops of the kid `i` keep the states related. -/
theorem StateRel.setKid {s₁ s₂ : State Tgt α} (h : StateRel P s₁ s₂) (i : Nat) {t₁ t₂ : TS Tgt Unit}
    (ht : TSRel P t₁ t₂) :
    StateRel P { s₁ with kids := s₁.kids.set! i t₁ } { s₂ with kids := s₂.kids.set! i t₂ } := by
  obtain ⟨m₁, m₂, kids₁, kids₂, mem, step, trace, hm, hs, hk⟩ := h
  refine ⟨_, _, _, _, _, _, _, hm, by simp only [Array.size_set!, hs], fun j h₁ h₂ => ?_⟩
  simp only [Array.set!_eq_setIfInBounds]
  rw [Array.getElem_setIfInBounds (by simpa using h₁), Array.getElem_setIfInBounds (by simpa using h₂)]
  split
  · exact ht
  · exact hk _ _ _

/-- The turns after `main`'s end. -/
theorem tail_le (env : Zig.Env) (hD : ∀ t, P t → LeOnM P (D₁ t) (D₂ t)) (o : Nat → Nat) (r : α × Mem)
    (fuel : Nat) : ∀ {s₁ s₂ : State Tgt α}, StateRel P s₁ s₂ →
      (tail env D₁ o r fuel s₁).1 = none ∨ (tail env D₁ o r fuel s₁).1 = (tail env D₂ o r fuel s₂).1 := by
  induction fuel with
  | zero => intros; exact .inr rfl
  | succ fuel ih =>
    intro s₁ s₂ h
    simp only [tail, ready_eq h]
    generalize s₂.ready = ready
    split
    · exact .inr rfl
    obtain ⟨m₁, m₂, kids₁, kids₂, mem, step, trace, hm, hs, hk⟩ := h
    have rel (step : Nat) (trace : Array Nat) :
        StateRel P ⟨m₁, kids₁, mem, step, trace⟩ ⟨m₂, kids₂, mem, step, trace⟩ :=
      ⟨_, _, _, _, _, _, _, hm, hs, hk⟩
    simp only [State.choose, Nat.add_one_ne_zero, ↓reduceIte]
    split
    · exact .inr rfl
    generalize ready[(_ : Nat)]! = t
    rcases kids_getElem? hs hk (t - 1) with ⟨e₁, e₂⟩ | ⟨t₁, t₂, e₁, e₂, hkid⟩
    · simp only [e₁, e₂]; exact .inr trivial
    simp only [e₁, e₂]
    cases hkid with
    | done => exact .inr rfl
    | paused d op k₁ k₂ hop hk' =>
      have ht := turn_rel env hD fuel o t (rel (step + 1) (trace.push (ready.size + 1)))
        d op k₁ k₂ hop hk'
      revert ht
      dsimp only
      generalize turnTrace env D₁ fuel o t _ _ = q₁
      generalize turnTrace env D₂ fuel o t _ _ = q₂
      obtain ⟨r₁, tr₁⟩ := q₁; obtain ⟨r₂, tr₂⟩ := q₂
      intro ht
      cases ht with
      | none r => exact .inl rfl
      | error e => exact .inr rfl
      | ok ts₁ ts₂ v u₁ u₂ hts hu => exact ih (hu.setKid _ hts)

/-- `main`'s end with the same value. -/
theorem mainEnds_le (env : Zig.Env) (hD : ∀ t, P t → LeOnM P (D₁ t) (D₂ t)) (o : Nat → Nat) (fuel : Nat)
    (v : α) {s₁ s₂ : State Tgt α} (h : StateRel P s₁ s₂) :
    (mainEnds env D₁ o fuel v s₁).1 = none ∨
      (mainEnds env D₁ o fuel v s₁).1 = (mainEnds env D₂ o fuel v s₂).1 := by
  have hd (m : Mem) := detachedRuns_eq h m
  obtain ⟨m₁, m₂, kids₁, kids₂, mem, step, trace, hm, hs, hk⟩ := h
  simp only [mainEnds, hd]
  split
  · exact tail_le env hD o _ fuel ⟨_, _, _, _, _, _, _, .done, hs, hk⟩
  · exact .inr rfl

theorem go_le (env : Zig.Env) (hD : ∀ t, P t → LeOnM P (D₁ t) (D₂ t)) (o : Nat → Nat) (fuel : Nat) :
    ∀ {s₁ s₂ : State Tgt α}, StateRel P s₁ s₂ →
      (go env D₁ o fuel s₁).1 = none ∨ (go env D₁ o fuel s₁).1 = (go env D₂ o fuel s₂).1 := by
  induction fuel with
  | zero => intros; exact .inl rfl
  | succ fuel ih =>
    intro s₁ s₂ h
    simp only [go, nextWith, ready_eq h, anyRunning_eq h]
    generalize s₂.ready = ready
    split
    · exact .inr rfl
    obtain ⟨m₁, m₂, kids₁, kids₂, mem, step, trace, hm, hs, hk⟩ := h
    have rel (step : Nat) (trace : Array Nat) :
        StateRel P ⟨m₁, kids₁, mem, step, trace⟩ ⟨m₂, kids₂, mem, step, trace⟩ :=
      ⟨_, _, _, _, _, _, _, hm, hs, hk⟩
    simp only [State.choose]
    generalize ready[(_ : Nat)]! = t
    split
    · cases hm with
      | done => exact .inl rfl
      | paused d op k₁ k₂ hop hk' =>
        have ht := turn_rel env hD fuel o 0 (rel (step + 1) (trace.push ready.size))
          d op k₁ k₂ hop hk'
        revert ht
        dsimp only
        generalize turnTrace env D₁ fuel o 0 _ _ = q₁
        generalize turnTrace env D₂ fuel o 0 _ _ = q₂
        obtain ⟨r₁, tr₁⟩ := q₁; obtain ⟨r₂, tr₂⟩ := q₂
        intro ht
        cases ht with
        | none r => exact .inl rfl
        | error e => exact .inr rfl
        | ok ts₁ ts₂ v u₁ u₂ hts hu =>
          cases v with
          | some v => exact mainEnds_le env hD o fuel v hu
          | none =>
            obtain ⟨_, _, _, _, _, _, _, _, hs', hk''⟩ := hu
            exact ih ⟨_, _, _, _, _, _, _, hts, hs', hk''⟩
    · rcases kids_getElem? hs hk (t - 1) with ⟨e₁, e₂⟩ | ⟨t₁, t₂, e₁, e₂, hkid⟩
      · simp only [e₁]; exact .inl trivial
      simp only [e₁, e₂]
      cases hkid with
      | done => exact .inl rfl
      | paused d op k₁ k₂ hop hk' =>
        have ht := turn_rel env hD fuel o t (rel (step + 1) (trace.push ready.size))
          d op k₁ k₂ hop hk'
        revert ht
        dsimp only
        generalize turnTrace env D₁ fuel o t _ _ = q₁
        generalize turnTrace env D₂ fuel o t _ _ = q₂
        obtain ⟨r₁, tr₁⟩ := q₁; obtain ⟨r₂, tr₂⟩ := q₂
        intro ht
        cases ht with
        | none r => exact .inl rfl
        | error e => exact .inr rfl
        | ok ts₁ ts₂ v u₁ u₂ hts hu => exact ih (hu.setKid _ hts)

end Whole

section Run

variable {Tgt α : Type} {P : Tgt → Prop} {D₁ D₂ : Tgt → ConcM Tgt Unit}

/-- Related main trees and related dispatchers give related whole runs: a result of the first program
is the second one's. A child whose first run is stuck ends the run without a result, so nothing is
said of it. -/
theorem wholeRun_le (env : Zig.Env) (hD : ∀ t, P t → LeOnM P (D₁ t) (D₂ t)) {x y : ConcM Tgt α}
    (hx : LeOnM P x y) (fuel : Nat) (o : Nat → Nat) (m₀ : Mem) {r : Except Zig.Error (α × Mem)}
    (h : (Zig.Sched.run env D₁ fuel o x m₀).run = some r) :
    (Zig.Sched.run env D₂ fuel o y m₀).run = some r := by
  have key : (Zig.Sched.runTrace env D₁ fuel o x m₀).1 = none ∨
      (Zig.Sched.runTrace env D₁ fuel o x m₀).1 = (Zig.Sched.runTrace env D₂ fuel o y m₀).1 := by
    unfold Zig.Sched.runTrace Zig.Sched.startWith
    dsimp only
    have hs := Whole.settle_rel (P := P) (α := α) (t := 0)
      (s₁ := ⟨.done, #[], { m₀ with current := 0 }, 0, #[]⟩)
      (s₂ := ⟨.done, #[], { m₀ with current := 0 }, 0, #[]⟩)
      ⟨_, _, _, _, _, _, _, .done, rfl, fun i h => absurd h (Nat.not_lt_zero i)⟩ (hx fuel { m₀ with current := 0 })
    revert hs
    generalize Zig.Sched.settle 0 _ (x _ _) = q₁
    generalize Zig.Sched.settle 0 _ (y _ _) = q₂
    intro hs
    cases hs with
    | none r => exact .inl rfl
    | error e => exact .inr rfl
    | ok ts₁ ts₂ v u₁ u₂ hts hu =>
      obtain ⟨_, _, _, _, _, _, _, _, hs', hk'⟩ := hu
      cases v with
      | some v => exact .inr rfl
      | none => exact Whole.go_le env hD o fuel ⟨_, _, _, _, _, _, _, hts, hs', hk'⟩
  change (Zig.Sched.runTrace env D₁ fuel o x m₀).1 = some r at h
  change (Zig.Sched.runTrace env D₂ fuel o y m₀).1 = some r
  rcases key with e | e
  · rw [h] at e; cases e
  · rw [← e, h]

/-- The same main tree and dispatchers that are equal on the targets it and its children spawn: the
whole runs are equal. -/
theorem wholeRun_eq (env : Zig.Env) (hD : ∀ t, P t → D₁ t = D₂ t) (hs : ∀ t, P t → LeOnM P (D₂ t) (D₂ t))
    {x : ConcM Tgt α} (hx : LeOnM P x x) (fuel : Nat) (o : Nat → Nat) (m₀ : Mem) :
    Zig.Sched.run env D₁ fuel o x m₀ = Zig.Sched.run env D₂ fuel o x m₀ := by
  have h₁ : ∀ t, P t → LeOnM P (D₁ t) (D₂ t) := fun t ht => hD t ht ▸ hs t ht
  have h₂ : ∀ t, P t → LeOnM P (D₂ t) (D₁ t) := fun t ht => (hD t ht).symm ▸ hs t ht
  show ExceptT.mk (Zig.Sched.run env D₁ fuel o x m₀).run = ExceptT.mk (Zig.Sched.run env D₂ fuel o x m₀).run
  congr 1
  cases ha : (Zig.Sched.run env D₁ fuel o x m₀).run with
  | some r => exact (wholeRun_le env h₁ hx fuel o m₀ ha).symm
  | none => cases hb : (Zig.Sched.run env D₂ fuel o x m₀).run with
    | none => rfl
    | some r => rw [wholeRun_le env h₂ hx fuel o m₀ hb] at ha; cases ha

variable [SpawnTargets Tgt]

/-- **Whole programs, children included.** `G` answers calls as the generated program does, and `D` is
its dispatcher. If the semantics is below `G` (from the equation of each certified function,
`runConc_le_of_table`) and `D` runs `G` on the function and arguments of each target (`hd`), then each
whole run of the AIR semantics that has a result, with every child run by the semantics too, has that
result in the generated program.

The dispatch equation is about the function that a target names. It does not run a child, so it is
not circular for a function that spawns itself. Where `G` has no answer for a target (a worker that is
not certified), `hd` holds of any `D`, and so does the theorem: a run that starts that child has no
result on the left. `program_eq` is the statement without that gap. -/
theorem program_le {p : Prog} [Models p] [Environment Tgt p] {names conc : List String} {G : Oracle (ConcM Tgt)}
    (hG : runConc Tgt p names conc ⊑ G) {D : Tgt → ConcM Tgt Unit}
    (hd : ∀ t : Tgt, threadStorage (tlsOf p) (runTask G t) ⊑ D t)
    (env : Zig.Env) (fuel : Nat) (o : Nat → Nat) (m₀ : Mem) (name : String) (args : List Value)
    {r : Except Zig.Error (Value × Mem)}
    (h : (Zig.Sched.run env (dispatch p names conc) fuel o (runConc Tgt p names conc name args) m₀).run = some r) :
    (Zig.Sched.run env D fuel o (G name args) m₀).run = some r := by
  have hdisp (t : Tgt) : dispatch p names conc t ⊑ D t :=
    PartialOrder.rel_trans
      (threadStorage_mono _ (PartialOrder.rel_trans (checkedTask_le p t _) (runTask_mono hG t))) (hd t)
  exact wholeRun_le (P := fun _ => True) env (fun t _ n m => .of_le (fun _ => trivial) (hdisp t n m))
    (fun n m => .of_le (fun _ => trivial) (hG name args n m)) fuel o m₀ h

/-- **Whole programs, exactly.** With equations for the main function (`hm`) and for each target in `P`
(`hd`: the semantics of its function, its result dropped, is the generated dispatcher), where main and
those children spawn only targets in `P`, the whole runs are equal: the same results, panics,
deadlocks and runs without a result. -/
theorem program_eq {p : Prog} [Models p] [Environment Tgt p] {names conc : List String} {D : Tgt → ConcM Tgt Unit} (P : Tgt → Prop)
    (hd : ∀ t, P t → dispatch p names conc t = D t) (hs : ∀ t, P t → LeOnM P (D t) (D t))
    {name : String} {args : List Value} {x : ConcM Tgt Value}
    (hm : runConc Tgt p names conc name args = x) (hx : LeOnM P x x)
    (env : Zig.Env) (fuel : Nat) (o : Nat → Nat) (m₀ : Mem) :
    Zig.Sched.run env (dispatch p names conc) fuel o (runConc Tgt p names conc name args) m₀ =
      Zig.Sched.run env D fuel o x m₀ :=
  hm ▸ wholeRun_eq env hd hs (hm ▸ hx) fuel o m₀

end Run

end Air2Lean.Sem
