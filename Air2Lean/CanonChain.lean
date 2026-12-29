import Air2Lean.CanonBoolOps
import Air2Lean.CanonDebug
import Air2Lean.CanonDupCheck
import Air2Lean.CanonLanes
import Air2Lean.PolicyEval
import Air2Lean.RenumberProgram
import Air2Lean.SemCheck
import Air2Lean.SemCopies
import Air2Lean.SemSink
import Air2Lean.SemCallers

/-!
# The chain from the exported function to the canonical one

A certificate proves its theorem about the canonical function, the output of Canon's rewrites. Each
rewrite has a generic theorem about `Sem.execFunc`. This module composes them, so that a certificate
states its theorem about the exported function, before every rewrite:

* a `Step` is one rewrite as data. `Step.ok` is the obligation of its theorem, and `Step.bound` is the
  theorem;
* `Bound r f g`: the functions `f` and `g` run in the relation `r` (`Sem.Rel`), in every program, under every
  oracle that keeps `Oracle.CellFree`. `Step.bound_of_chain` gives it for a list of steps;
* `run_linked` and `runConc_linked` lift it to programs: where every selected function of a program is
  bound to the function of that name in another one, with the same step policy, the two programs run in the
  relation, recursion and concurrent callees included.

The steps are a hint of the native rewrites (`CanonCertificate`). A certificate evaluates `Step.chain` in its
proof, so a wrong step fails there.

These are compiler-correctness statements about `Sem`, not program judgments or premises.
-/

namespace Air2Lean.Sem

open Zig hiding Env
open Lean.Order

/-! ## Relations of runs -/

namespace RlM
variable {M : Type → Type} {Tgt : Type} [Monad M] [LawfulMonad M] [∀ α, CCPO (M α)] [MonoBind M]
  [MonadExceptOf Zig.Error M] [BodyMonad M Tgt] [LawfulBody M]

theorem trans {r : Rel} {α : Type} {x y z : M α} (h₁ : RlM r x y) (h₂ : RlM r y z) : RlM r x z := by
  cases r
  · exact Eq.trans h₁ h₂
  · exact PartialOrder.rel_trans h₁ h₂
  · exact UbM.trans h₁ h₂

theorem of_eq {r : Rel} {α : Type} {x y : M α} (h : x = y) : RlM r x y := h ▸ refl x

theorem of_le {r : Rel} (hr : r ≠ .eq) {α : Type} {x y : M α} (h : x ⊑ y) : RlM r x y := by
  cases r
  · exact absurd rfl hr
  · exact h
  · exact UbM.of_le h

/-- The relations by strength: `=`, `⊑`, `≼`. -/
def _root_.Air2Lean.Sem.Rel.within : Rel → Rel → Bool
  | .eq, _ | _, .ub | .le, .le => true
  | _, _ => false

theorem mono {r s : Rel} (hr : r.within s = true) {α : Type} {x y : M α} (h : RlM r x y) : RlM s x y := by
  cases r
  · exact of_eq h
  · cases s
    · cases hr
    · exact h
    · exact UbM.of_le h
  · cases s
    · cases hr
    · cases hr
    · exact h

/-- Related memory steps are related in every body monad. -/
theorem mem {r : Rel} {α : Type} {x y : MemM α} (h : RlM r x y) : RlM r (BodyMonad.mem x : M α) (BodyMonad.mem y) := by
  cases r
  · exact congrArg BodyMonad.mem (h : x = y)
  · exact LawfulBody.mem_mono h
  · exact UbM.mem h

omit [LawfulMonad M] in
/-- A refinement is admissible in its left argument. -/
theorem admissible_left {r : Rel} (hr : r ≠ .eq) {α : Type} (y : M α) :
    admissible fun x : M α => RlM r x y := by
  cases r
  · exact absurd rfl hr
  · exact fun c hc h => csup_le hc h
  · exact LawfulBody.noIllegal_adm y

end RlM

/-! ## A body under two oracles -/

section Oracle
variable {M : Type → Type} {Tgt : Type} [Monad M] [LawfulMonad M] [∀ α, CCPO (M α)] [MonoBind M]
  [MonadExceptOf Zig.Error M] [BodyMonad M Tgt] [LawfulBody M] {r : Rel}

theorem Rl.lift {α : Type} {x y : M α} (h : RlM r x y) : Rl r (StateT.lift x : StateT Frame M α) (StateT.lift y) := by
  have hb := fun fr : Frame => RlM.bind h fun a => RlM.refl (r := r) (pure (a, fr) : M (α × Frame))
  cases r
  · exact congrArg StateT.lift (h : x = y)
  · exact hb
  · exact hb

/-- A call of a function, with its conversions, under related oracles. -/
theorem callFn_oracle (c : Ctx M) (o : Oracle M) (h : ∀ n args, RlM r (c.call n args) (o n args)) (via : Option String)
    (name : String) (vs : List Value) :
    Rl r (callFn c via name vs : StateT Frame M Value) (callFn { c with call := o } via name vs) := by
  cases hc : c.func.abiCall? name via with
  | none => simp only [callFn, hc]; exact Rl.lift (h name vs)
  | some a =>
    simp only [callFn, hc]
    exact Rl.bind_right fun vs => Rl.bind (Rl.lift (h name vs)) fun _ => Rl.refl _

/-- A direct call under related oracles. -/
theorem callValue_oracle (c : Ctx M) (o : Oracle M) (h : ∀ n args, RlM r (c.call n args) (o n args)) (env : Env)
    (name : String) (worker : Option String) (args : Array Val) :
    Rl r (callValue c env name worker args : StateT Frame M Value) (callValue { c with call := o } env name worker args) := by
  unfold callValue
  dsimp only
  split
  · exact Rl.bind_right fun vs => callFn_oracle c o h none name vs
  · refine Rl.bind_right fun eager => ?_
    split
    · split
      · exact Rl.bind (Rl.lift (h _ _)) fun _ => Rl.refl _
      · exact Rl.refl _
    · exact Rl.refl _
  · exact Rl.refl _
  · exact Rl.refl _

/-- A call through a pointer under related oracles. -/
theorem callPtr_oracle (c : Ctx M) (o : Oracle M) (h : ∀ n args, RlM r (c.call n args) (o n args)) (env : Env)
    (callee : Val) (args : Array Val) :
    Rl r (callPtr c env callee args : StateT Frame M Value) (callPtr { c with call := o } env callee args) := by
  unfold callPtr
  dsimp only
  repeat' first
    | exact callFn_oracle c o h _ _ _
    | exact Rl.lift (h _ _)
    | exact Rl.refl _
    | refine Rl.bind_right fun _ => ?_
    | split

/-- **A body runs in the relation of its call oracles**, for each of the three relations. -/
theorem execBody_oracle (c : Ctx M) (o : Oracle M) (h : ∀ n args, RlM r (c.call n args) (o n args)) :
    ∀ l env, Rl r (execBody c l env) (execBody { c with call := o } l env) := by
  apply execBody.induct c
    (motive2 := fun i rest env => Rl r (execInst c i rest env) (execInst { c with call := o } i rest env))
    (motive4 := fun x cs el env =>
      Rl r (execSwitch c x cs el env) (execSwitch { c with call := o } x cs el env))
    (motive5 := fun id body env => Rl r (execLoop c id body env) (execLoop { c with call := o } id body env))
    (motive3 := fun id cs el env =>
      Rl r (execDispatch c id cs el env) (execDispatch { c with call := o } id cs el env))
  case case1 => intros; simp only [execBody]; exact Rl.refl _
  case case2 =>
    intro i rest env ih
    simp only [execBody]
    exact ih
  case case33 =>
    intro x el env ih
    simpa only [execSwitch] using ih
  case case34 =>
    intro x sc more el env ihb ihm
    simp only [execSwitch]
    exact Rl.bind_right fun b => Rl.ite ihb ihm
  case case35 =>
    intro id body env ih
    simp only [execLoop]
    exact Rl.loop _ (Rl.iteration c _ rfl rfl ih)
  case case32 =>
    intro id cs el env ih
    simp only [execDispatch]
    refine Rl.loop _ (Rl.iteration c _ rfl rfl (Rl.bind_right fun fr => ?_))
    split
    · exact ih _
    · exact Rl.refl _
  case case30 =>
    intro i rest env callee args hnf hop ih
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    rw [execInst_call hnf, execInst_call hnf]
    exact Rl.bind (callPtr_oracle c o h env callee args) fun v => ih v
  case case5 =>
    intro i rest env bd hop ihb ihr
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [execInst]
    refine Rl.bind ihb fun e => ?_
    cases e with
    | br t v =>
      by_cases ht : t = id
      · subst ht
        simp only [↓reduceIte]
        exact ihr _ _ rfl
      · simp only [ht, ↓reduceIte]
        exact Rl.refl _
    | rep t => exact Rl.refl _
    | ret v => exact Rl.refl _
  case case12 =>
    intro i rest env cv th el hop iht ihe
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [execInst]
    exact Rl.bind_right fun w => Rl.bind_right fun bv => Rl.ite iht ihe
  case case20 =>
    intro i rest env name nr sp args hop hn ih
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [execInst, hn]
    exact Rl.bind (callValue_oracle c o h env name sp args) fun v => ih v
  case case23 =>
    intro i rest env v eb hop ihr ihe
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [execInst]
    refine Rl.bind_right fun w => ?_
    cases w
    case errOk x => exact ihr x
    case errErr n => exact ihe
    all_goals exact Rl.refl _
  case case24 =>
    intro i rest env k idx hop items hv ih
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [execInst, hv]
    refine Rl.bind_right fun sa => Rl.bind_right fun j => ?_
    cases hL : itemLayout c.func ty sa.2 with
    | none => exact Rl.refl _
    | some lay => exact Rl.bind_right fun v => ih v
  case case27 =>
    intro i rest env p eb hop ihr ihe
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [execInst]
    refine Rl.bind_right fun w => ?_
    cases w
    case errOk x => exact ihr x
    case errErr n => exact ihe
    all_goals exact Rl.refl _
  all_goals
    intro i
    obtain ⟨id, ty, op⟩ := i
    intro rest env
    intros
    simp only at *
    subst_vars
    simp only [execInst]
    first
      | exact Rl.refl _
      | (simp only [*, ↓reduceIte, Bool.false_eq_true]; exact Rl.refl _)
      | (simp only [*, ↓reduceIte, Bool.false_eq_true]; assumption)
      | (try simp only [*, ↓reduceIte, Bool.false_eq_true]
         refine Rl.bind_right fun _ => ?_
         first | (apply_assumption; done) | (refine Rl.bind_right fun _ => ?_; apply_assumption; done))
      | (try simp only [*, ↓reduceIte, Bool.false_eq_true]
         repeat' (first
          | assumption
          | (simp_all only [Option.some.injEq, reduceCtorEq]; done)
          | (apply_assumption; done)
          | exact Rl.refl _
          | refine Rl.ite ?_ ?_
          | refine Rl.bind_right fun _ => ?_
          | split))

/-- A function runs in the relation of its call oracles. -/
theorem execFunc_oracle (p : Prog) {o o' : Oracle M} (h : ∀ n args, RlM r (o n args) (o' n args)) (f : Func)
    (args : List Value) : RlM r (execFunc p o f args) (execFunc p o' f args) := by
  simp only [execFunc]
  by_cases ha : argsOk f f.params.toList args = true
  · simp only [ha, ↓reduceIte]
    have hk := RlM.bind_right (x := (allocSlots (slotsOf f) : M _)) fun slots =>
      RlM.bind ((execBody_oracle ⟨p, f, args, o, fun _ => none, slots⟩ o' h f.body.toList (fun _ => none)).run {})
        fun (e : Exit × Frame) => RlM.refl (do
      slots.reverse.forM fun s => BodyMonad.mem (Zig.free s.2)
      if p.framed f.name then BodyMonad.mem Zig.leaveFrame
      match e.1 with
      | .ret v => pure v
      | _ => BodyMonad.mem (StateT.lift stuck) : M Value)
    by_cases ht : p.entryTicked f.name = true <;> by_cases hf : p.framed f.name = true <;>
      simp only [ht, hf, Bool.false_eq_true, ↓reduceIte] at hk ⊢ <;>
      first
        | exact hk
        | exact RlM.bind_right fun _ => hk
        | exact RlM.bind_right fun _ => RlM.bind_right fun _ => hk
  · simp only [ha, Bool.false_eq_true, ↓reduceIte]
    exact RlM.refl _

end Oracle

/-! ## Bound functions and linked programs -/

/-- `f` runs in the relation `r` to `g`, in every body monad, program and full memory, under every oracle that
keeps the contract of a program's own (`Oracle.CellFree`). -/
def Bound (r : Rel) (f g : Func) : Prop :=
  ∀ {M : Type → Type} {Tgt : Type} [Monad M] [LawfulMonad M] [∀ α, CCPO (M α)] [MonoBind M]
    [MonadExceptOf Zig.Error M] [BodyMonad M Tgt] [LawfulBody M] [LoopMonad M] (p : Prog) (o : Oracle M),
    Renumber.Oracle.CellFree o → ∀ args, RlM r (execFunc p o f args) (execFunc p o g args)

theorem Bound.mono {r s : Rel} {f g : Func} (h : Bound r f g) (hr : r.within s = true) : Bound s f g :=
  fun p o ho args => RlM.mono hr (h p o ho args)

/-- Each function of `names` has a body in both programs, and the first program's is bound to the second's. -/
def Linked (r : Rel) (p q : Prog) : List String → Prop
  | [] => True
  | n :: t => (∃ f g, p.lookup n = some f ∧ q.lookup n = some g ∧ Bound r f g) ∧ Linked r p q t

/-- The two programs give each name of `names` one step policy. -/
def SamePolicy (p q : Prog) (names : List String) : Prop := ∀ n ∈ names, p.tickPolicy n = q.tickPolicy n

theorem lookup_name {p : Prog} {n : String} {f : Func} (h : p.lookup n = some f) : f.name = n :=
  by
  have := Array.find?_some (p := fun f : Func => f.name == n) h
  exact beq_iff_eq.mp this

/-- One policy for each name that both policy tables have with one entry. -/
theorem samePolicy_of_tables {r : Rel} {p q : Prog} {names : List String} {xs ys : Array (String × TickPolicy)}
    (hp : p.tickPolicies = xs) (hq : q.tickPolicies = ys) (h : Linked r p q names)
    (ht : (xs.toList.all fun e => !names.contains e.1 || ys.toList.contains e) = true) :
    SamePolicy p q names := by
  have entry : ∀ {p : Prog} {e : String × TickPolicy}, e ∈ p.tickPolicies → e.2 = p.tickPolicy e.1 := by
    intro p e he
    obtain ⟨f, -, rfl⟩ := Array.mem_map.mp he
    rfl
  intro n hn
  have hl : ∃ f, p.lookup n = some f := by
    induction names with
    | nil => cases hn
    | cons k t ih =>
      rcases List.mem_cons.mp hn with rfl | hn
      · obtain ⟨⟨f, -, hf, -⟩, -⟩ := h; exact ⟨f, hf⟩
      · refine ih h.2 (List.all_eq_true.mpr fun e he => ?_) hn
        have := List.all_eq_true.mp ht e he
        simp only [List.contains_cons, Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at this ⊢
        rcases this with h | h
        · exact .inl h.2
        · exact .inr h
  obtain ⟨f, hf⟩ := hl
  have hm : (n, p.tickPolicy n) ∈ p.tickPolicies :=
    Array.mem_map.mpr ⟨f, Array.mem_of_find?_eq_some hf, by rw [lookup_name hf]; rfl⟩
  have := List.all_eq_true.mp ht (n, p.tickPolicy n) (Array.mem_toList_iff.mpr (hp ▸ hm))
  simp only [List.contains_iff_mem.mpr hn, Bool.not_true, Bool.false_or] at this
  exact entry (hq ▸ Array.mem_toList_iff.mp (List.contains_iff_mem.mp this))

/-! ### What the whole program contributes

A body enters its program through its step policy, the functions behind its pointers (`Program.fnLookup`), the
registry's models and the environment. The last three read each function without its body, and the types of its
calls of models and of open types. -/

/-- `f` without its body: what a rewrite of the body keeps. -/
def shell (f : Func) : Func := f.withBody #[] {}

/-- The calls in `f` whose callee has a name by `key`, with their types, in the order of the body. -/
def callTys (key : Func → Val → Option String) (f : Func) : List (String × TyId) :=
  f.allInsts.toList.filterMap fun i => match i.op with
    | .call c _ => (key f c).map (·, i.ty)
    | _ => none

/-- The name of a direct callee that is one of the registry's models `ms`. A rewrite may drop a call of another
function, of a panic handler with its check. -/
def modelKey (ms : Array String) (_ : Func) : Val → Option String
  | .func n .. => if ms.contains n then some n else none
  | _ => none

/-- The function type of a callee that is one of the open types `ts`. -/
def openKey (ts : List String) (f : Func) (c : Val) : Option String := (f.calleeValFnTy? c).filter ts.contains

/-- The function types that a registry opens in the program. -/
def openTys (p : Prog) : List String := p.funcs.toList.flatMap (·.openFnTys.toList)

/-! A certificate compares the calls of two programs in the kernel: with the functions of `PolicyEval.lean`. -/

/-- `modelKey`, evaluated. -/
def modelKeyK (ms : List String) (_ : Func) : Val → Option String
  | .func n .. => if ms.any (Eval.sameName n) then some n else none
  | _ => none

theorem modelKeyK_eq (ms : Array String) : modelKey ms = modelKeyK ms.toList := by
  funext f c
  cases c <;> try rfl
  simp only [modelKey, modelKeyK, ← Array.contains_toList, Eval.names_contains]

/-- `openKey`, evaluated. -/
def openKeyK (ts : List String) (f : Func) (c : Val) : Option String :=
  match (Eval.calleeFnTy f c).1 with
  | some tn => if ts.any (Eval.sameText tn) then some tn else none
  | none => none

theorem openKeyK_eq (ts : List String) : openKey ts = openKeyK ts := by
  funext f c
  rw [openKey, openKeyK, ← Eval.calleeFnTy_eq]
  cases f.calleeValFnTy? c with
  | none => rfl
  | some tn =>
    have h : ts.contains tn = ts.any (Eval.sameText tn) := by
      rw [List.contains_eq_any_beq]
      simp only [Eval.text_eq]
    simp only [Option.filter_some, h]

/-- `callTys`, evaluated. -/
def callTysK (key : Func → Val → Option String) (f : Func) : List (String × TyId) :=
  (Eval.insts f.body.toList).toList.filterMap fun i => match i.op with
    | .call c _ => match key f c with
      | some n => some (n, i.ty)
      | none => none
    | _ => none

theorem callTysK_eq (key : Func → Val → Option String) : callTys key = callTysK key := by
  funext f
  rw [callTys, callTysK, Eval.allInsts_eq]
  congr 1
  funext i
  cases i.op with
  | call c _ =>
    dsimp only
    cases key f c <;> rfl
  | _ => rfl

/-- Two lists of calls are the same. -/
def sameTys : List (String × TyId) → List (String × TyId) → Bool
  | [], [] => true
  | a :: as, b :: bs => Nat.beq a.2 b.2 && Eval.sameText a.1 b.1 && sameTys as bs
  | _, _ => false

theorem sameTys_eq : ∀ {a b : List (String × TyId)}, sameTys a b = true → a = b
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [sameTys, ← Eval.text_eq, Bool.and_eq_true, beq_iff_eq] at h
    rw [show a = b from Prod.ext h.1.2 (Nat.eq_of_beq_eq_true h.1.1), sameTys_eq h.2]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

/-- The functions of two programs make the same calls with a name by `key`, one by one. -/
def sameCalls (key : Func → Val → Option String) : List Func → List Func → Bool
  | [], [] => true
  | f :: fs, g :: gs => sameTys (callTysK key f) (callTysK key g) && sameCalls key fs gs
  | _, _ => false

theorem sameCalls_eq {key : Func → Val → Option String} : ∀ {fs gs : List Func}, sameCalls key fs gs = true →
    fs.map (callTys key) = gs.map (callTys key)
  | [], [], _ => rfl
  | f :: fs, g :: gs, h => by
    have h := Bool.and_eq_true_iff.1 h
    rw [List.map_cons, List.map_cons, sameCalls_eq h.2, callTysK_eq, sameTys_eq h.1]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

/-- Two programs with one meaning of the functions outside their bodies: the registry's models and the functions
behind the pointers. -/
structure Alike (p q : Prog) [Models p] [Models q] : Prop where
  models : SameModels p q
  fnLookup : q.fnLookup = p.fnLookup

theorem fnLookup_shell (p : Prog) : Program.fnLookup { p with funcs := p.funcs.map shell } = p.fnLookup :=
  Program.fnLookup_map p _ shell rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ => rfl

theorem fnLookup_of_shells {p q : Prog} (h : q.funcs.toList.map shell = p.funcs.toList.map shell)
    (hm : q.models = p.models) : q.fnLookup = p.fnLookup := by
  have ha : q.funcs.map shell = p.funcs.map shell := Array.toList_inj.1 (by simpa only [Array.toList_map] using h)
  rw [← fnLookup_shell p, ← fnLookup_shell q, ha]
  exact congrArg (fun ms => Program.fnLookup ⟨p.funcs.map shell, ms⟩) hm

theorem isNone_shell (p : Prog) (name : String) :
    (p.lookup name).isNone = ((p.funcs.map shell).find? (·.name == name)).isNone := by
  simp only [Program.lookup, Array.find?_map, Option.isNone_map]
  rfl

/-- The function and the type of the first call of `name`. -/
def firstCall (fs : List (Func × List (String × TyId))) (name : String) : Option (Func × TyId) :=
  fs.findSome? fun (f, cs) => (cs.find? (·.1 == name)).map fun c => (f, c.2)

/-- The first call of `name` in the program, from the calls of each function. -/
theorem firstCall_eq (key : Func → Val → Option String) (p : Prog) (name : String) :
    (p.funcs.findSome? fun f => f.allInsts.findSome? fun i => match i.op with
      | .call c _ => if key f c == some name then some (f, i.ty) else none
      | _ => none) = firstCall (p.funcs.toList.map fun f => (f, callTys key f)) name := by
  rw [firstCall, ← Array.findSome?_toList, List.findSome?_map]
  congr 1
  funext f
  simp only [Function.comp_def, callTys, ← Array.findSome?_toList]
  generalize f.allInsts.toList = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨id, ty, op⟩ := i
    rw [List.findSome?_cons, ih]
    cases op with
    | call c _ =>
      simp only [List.filterMap_cons]
      cases key f c with
      | none => rfl
      | some n =>
        by_cases h : n = name
        · subst h
          simp only [beq_self_eq_true, ite_true, Option.map_some, List.find?_cons]
        · have h : (n == name) = false := beq_eq_false_iff_ne.2 h
          have h' : (some n == some name) = false := h
          simp only [h, h', Bool.false_eq_true, ite_false, Option.map_some, List.find?_cons]
    | _ => rfl

/-- The value `v`, if it has the type of the first call. -/
def valueOf (v : Value) : Option (Func × TyId) → MemM Value
  | some (f, t) => if valOkIn f (f.types.size + 1) t v then pure v else StateT.lift stuck
  | none => StateT.lift stuck

/-- The value of a call reads the functions without their bodies. -/
theorem valueOf_shell (key : Func → Val → Option String) (fs : List Func) (name : String) (v : Value) :
    valueOf v (firstCall (fs.map fun f => (f, callTys key f)) name) =
      valueOf v (firstCall (fs.map fun f => (shell f, callTys key f)) name) := by
  simp only [firstCall]
  induction fs with
  | nil => rfl
  | cons f l ih =>
    simp only [List.map_cons, List.findSome?_cons]
    cases (callTys key f).find? (·.1 == name) with
    | none => exact ih
    | some c =>
      simp only [Option.map_some, valueOf]
      rw [show shell f = f.withBody #[] {} from rfl, valOkIn_withBody]
      rfl

/-- The first call over the functions without their bodies: the same type. -/
theorem firstCall_shell (key : Func → Val → Option String) (fs : List Func) (name : String) :
    firstCall (fs.map fun f => (shell f, callTys key f)) name =
      (firstCall (fs.map fun f => (f, callTys key f)) name).map fun (f, t) => (shell f, t) := by
  simp only [firstCall, List.findSome?_map, List.map_findSome?]
  congr 1
  funext f
  simp only [Function.comp_def, Option.map_map]

/-- A value has a type of `f` if it has it of `f` without its body. -/
theorem valueOf_map_shell (v : Value) (r : Option (Func × TyId)) :
    valueOf v (r.map fun (f, t) => (shell f, t)) = valueOf v r := by
  rcases r with _ | ⟨f, t⟩
  · rfl
  · simp only [Option.map_some, valueOf]
    rw [show shell f = f.withBody #[] {} from rfl, valOkIn_withBody]
    rfl

/-- The value of a model's call by the functions without their bodies: of the type of its first direct call, or of
its signature. -/
theorem modelValue_shell (p : Prog) {ms : Array String} {name : String} (hm : ms.contains name = true) (v : Value) :
    modelValue p name v =
      valueOf v (firstCall (p.funcs.toList.map fun f => (shell f, callTys (modelKey ms) f)) name <|>
        Program.takenRet? { p with funcs := p.funcs.map shell } name) := by
  have hp : p.directRet? name = firstCall (p.funcs.toList.map fun f => (f, callTys (modelKey ms) f)) name := by
    rw [← firstCall_eq, Program.directRet?]
    congr 1
    funext f
    congr 1
    funext ⟨id, ty, op⟩
    cases op with
    | call c _ => cases c with
      | func n nr sp =>
        have h : (modelKey ms f (.func n nr sp) == some name) = (n == name) := by
          show ((if ms.contains n = true then some n else none) == some name) = _
          by_cases h : n = name
          · subst h; simp only [hm, ite_true, beq_self_eq_true]
          · rw [beq_eq_false_iff_ne.2 h]
            split
            · exact beq_eq_false_iff_ne.2 fun e => h (Option.some.inj e)
            · rfl
        simp only [h]
      | _ => rfl
    | _ => rfl
  have ht : Program.takenRet? { p with funcs := p.funcs.map shell } name =
      (p.takenRet? name).map fun (f, t) => (shell f, t) := by
    have hn : Program.takenTys { p with funcs := p.funcs.map shell } name = p.takenTys name := by
      simp only [Program.takenTys, Array.toList_map, List.flatMap_map]
      rfl
    simp only [Program.takenRet?, hn, Array.findSome?_map, Array.map_findSome?]
    congr 1
    funext f
    simp only [Function.comp_def, Option.map_map]
    rfl
  rw [firstCall_shell, ← hp, ht, show modelValue p name v = valueOf v (p.callRet? name) from rfl, Program.callRet?]
  cases p.directRet? name with
  | none => exact (valueOf_map_shell v _).symm
  | some r => exact (valueOf_map_shell v (some r)).symm

/-- The value of a call of the environment by the function without its body. -/
theorem openValue_shell (p : Prog) {ts : List String} {tn : String} (ht : ts.contains tn = true) (v : Value) :
    openValue p tn v = valueOf v (firstCall (p.funcs.toList.map fun f => (shell f, callTys (openKey ts) f)) tn) := by
  have hp : p.openRet? tn = firstCall (p.funcs.toList.map fun f => (f, callTys (openKey ts) f)) tn := by
    rw [← firstCall_eq, Program.openRet?]
    congr 1
    funext f
    congr 1
    funext ⟨id, ty, op⟩
    cases op with
    | call c _ =>
      have h : (openKey ts f c == some tn) = (f.calleeValFnTy? c == some tn) := by
        unfold openKey
        generalize f.calleeValFnTy? c = o
        cases o with
        | none => rfl
        | some n =>
          rw [Option.filter_some]
          split
          · rfl
          · next hn => exact (beq_eq_false_iff_ne.2 fun e => hn (by cases e; exact ht)).symm
      simp only [h]
    | _ => rfl
  rw [← valueOf_shell, ← hp]
  rfl

/-- The functions without their bodies, each with its calls. -/
theorem shells_calls {p q : Prog} {key : Func → Val → Option String}
    (h : q.funcs.toList.map shell = p.funcs.toList.map shell)
    (hc : q.funcs.toList.map (callTys key) = p.funcs.toList.map (callTys key)) :
    (q.funcs.toList.map fun f => (shell f, callTys key f)) = p.funcs.toList.map fun f => (shell f, callTys key f) := by
  rw [← List.zip_map', ← List.zip_map', hc, h]

/-- **Programs whose functions differ in their bodies only are alike.** With a registry, both have the same oracle
and the same direct calls of the models. -/
theorem Alike.of_shells {p q : Prog} [Models p] [Models q] (h : q.funcs.toList.map shell = p.funcs.toList.map shell)
    (hm : q.models = p.models)
    (hr : p.models = #[] ∨ sameCalls (modelKeyK p.modelNames.toList) q.funcs.toList p.funcs.toList = true ∧
      Models.ext q = Models.ext p) :
    Alike p q := by
  have ha : q.funcs.map shell = p.funcs.map shell := Array.toList_inj.1 (by simpa only [Array.toList_map] using h)
  have hi (name) : q.isModel name = p.isModel name := by
    simp only [Program.isModel, Program.modelNames, hm, isNone_shell, ha]
  refine { fnLookup := fnLookup_of_shells h hm, models := ⟨hi, fun name args => ?_⟩ }
  rcases hr with he | ⟨hc, hx⟩
  · rw [modelCall_stuck (isModel_of_empty (hm.trans he) name), modelCall_stuck (isModel_of_empty he name)]
  · cases hn : p.isModel name with
    | false => rw [modelCall_stuck ((hi name).trans hn), modelCall_stuck hn]
    | true =>
      have hc := sameCalls_eq hc
      rw [← modelKeyK_eq] at hc
      have hn' := (Bool.and_eq_true_iff.1 hn).1
      simp only [Sem.modelCall, hi, hx, modelValue_shell _ hn', shells_calls h hc, ha, hm]

/-- **Programs whose functions differ in their bodies only call one environment**: they have no open type, or both
have the same environment and the same calls of the open types. -/
theorem openCall_of_shells {Tgt : Type} {p q : Prog} [Environment Tgt p] [Environment Tgt q]
    (h : q.funcs.toList.map shell = p.funcs.toList.map shell) (hm : q.models = p.models)
    (ho : p.funcs.all (·.openFnTys.isEmpty) = true ∨
      sameCalls (openKeyK (openTys p)) q.funcs.toList p.funcs.toList = true ∧
      Environment.ext (Tgt := Tgt) q = Environment.ext p) :
    openCall Tgt q = openCall Tgt p := by
  funext tn args
  have hi : q.isOpen tn = p.isOpen tn := congrFun (congrArg Prod.snd (fnLookup_of_shells h hm)) tn
  cases hn : p.isOpen tn with
  | false => simp only [openCall, hi, hn, Bool.false_eq_true, ite_false]
  | true =>
    rcases ho with he | ⟨hc, hx⟩
    · exact absurd hn (Bool.eq_false_iff.mp (isOpen_of_empty he tn))
    · have hc := sameCalls_eq hc
      rw [← openKeyK_eq] at hc
      have ht : (openTys p).contains tn = true := by
        have hn := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 hn).1).1
        obtain ⟨i, hi, hf⟩ := Array.any_eq_true.1 hn
        exact List.contains_iff_mem.2 (List.mem_flatMap.2 ⟨p.funcs[i], Array.mem_toList_iff.2 (Array.getElem_mem hi),
          Array.mem_toList_iff.2 (Array.contains_iff_mem.1 hf)⟩)
      simp only [openCall, hi, hx, openValue_shell _ ht, shells_calls h hc]

section Programs
variable {r : Rel} {p q : Prog} [Models p] [Models q] {names conc : List String}

omit [Models p] [Models q] in
theorem Linked.get (h : Linked r p q names) {n : String} (hn : n ∈ names) :
    ∃ f g, p.lookup n = some f ∧ q.lookup n = some g ∧ Bound r f g := by
  induction names with
  | nil => cases hn
  | cons k t ih =>
    rcases List.mem_cons.mp hn with rfl | hn
    · exact h.1
    · exact ih h.2 hn

/-- The two bodies of a name run in the relation, each in its own program. -/
theorem Linked.exec {M : Type → Type} {Tgt : Type} [Monad M] [LawfulMonad M] [∀ α, CCPO (M α)] [MonoBind M]
    [MonadExceptOf Zig.Error M] [BodyMonad M Tgt] [LawfulBody M] [LoopMonad M] (h : Linked r p q names)
    (ha : Alike p q) (hp : SamePolicy p q names) {n : String} (hn : n ∈ names) (o : Oracle M) (ho : Renumber.Oracle.CellFree o) :
    ∃ f g, p.lookup n = some f ∧ q.lookup n = some g ∧
      ∀ args, RlM r (execFunc p o f args) (execFunc q o g args) := by
  obtain ⟨f, g, hf, hg, hb⟩ := h.get hn
  refine ⟨f, g, hf, hg, fun args => ?_⟩
  rw [execFunc_prog p q o g args (by rw [lookup_name hg]; exact (hp n hn).symm) ha.fnLookup]
  exact hb p o ho args

/-- **Linked programs run in the relation of their functions**, for the selected names: recursive functions,
their callees and the full memory included. -/
theorem runOn_linked (h : Linked r p q names) (ha : Alike p q) (hp : SamePolicy p q names) (n : String) (args : List Value) :
    RlM r (runOn p names n args) (runOn q names n args) := by
  by_cases hr : r = .eq
  · subst hr
    refine congrFun (congrFun (PartialOrder.rel_antisymm ?_ ?_ : runOn p names = runOn q names) n) args
    · refine runOn_le_of_fixpoint _ _ _ ?_ fun n args hn => rel_of_eq (by
        rw [runOn_of_model ((ha.models.isModel n).trans hn), ha.models.modelCall])
      intro n f args hn hf _
      obtain ⟨f', g, hf', hg, hb⟩ := h.exec ha hp hn _ (Renumber.runOn_cellFree q names)
      cases hf.symm.trans hf'
      rw [runOn_of_lookup hn hg]
      exact hb args
    · refine runOn_le_of_fixpoint _ _ _ ?_ fun n args hn => rel_of_eq (by
        rw [runOn_of_model ((ha.models.isModel n).symm.trans hn), ha.models.modelCall])
      intro n g args hn hg _
      obtain ⟨f, g', hf, hg', hb⟩ := h.exec ha hp hn _ (Renumber.runOn_cellFree p names)
      cases hg.symm.trans hg'
      rw [runOn_of_lookup hn hf]
      exact (hb args : _ = _).symm
  · revert n args
    apply runOn.fixpoint_induct p names (motive := fun o => ∀ n args, RlM r (o n args) (runOn q names n args))
    · exact admissible_pi _ fun n => admissible_pi _ fun args =>
        admissible_apply (β := fun _ => List Value → MemM Value) (fun n (o : List Value → MemM Value) => RlM r (o args) (runOn q names n args)) n
          (admissible_apply (β := fun _ => MemM Value) (fun args (x : MemM Value) => RlM r x (runOn q names n args)) args
            (RlM.admissible_left hr _))
    · intro o ho n args
      dsimp only
      have bot : ∀ y : MemM Value, RlM r (StateT.lift stuck) y := fun y => RlM.of_le hr (LawfulBody.stuck_le (M := MemM) y)
      split
      · rename_i f' hf'
        split
        · rename_i hn
          have hn := List.contains_iff_mem.mp hn
          obtain ⟨f, g, hf, hg, hb⟩ := h.exec ha hp hn _ (Renumber.runOn_cellFree q names)
          cases hf.symm.trans hf'
          rw [runOn_of_lookup hn hg]
          exact RlM.trans (execFunc_oracle p ho _ args) (hb args)
        · exact bot _
      · cases hm : p.isModel n with
        | true =>
          rw [runOn_of_model ((ha.models.isModel n).trans hm), ha.models.modelCall]
          exact RlM.refl _
        | false => rw [modelCall_stuck hm]; exact bot _

/-- `runOn_linked` with concurrent functions: after every schedule, for every memory at each sync op. -/
theorem runConc_linked (Tgt : Type) [SpawnTargets Tgt] [Environment Tgt p] [Environment Tgt q] (h : Linked r p q names) (ha : Alike p q)
    (hp : SamePolicy p q names) (hopen : openCall Tgt q = openCall Tgt p)
    (hc : Linked r p q conc) (hcp : SamePolicy p q conc) (n : String) (args : List Value) :
    RlM r (runConc Tgt p names conc n args) (runConc Tgt q names conc n args) := by
  have his : q.isOpen = p.isOpen := congrArg Prod.snd ha.fnLookup
  by_cases hr : r = .eq
  · subst hr
    have hon : runOn p names = runOn q names := funext fun n => funext fun args => runOn_linked h ha hp n args
    refine congrFun (congrFun (PartialOrder.rel_antisymm ?_ ?_ : runConc Tgt p names conc = runConc Tgt q names conc) n) args
    · refine runConc_le_of_fixpoint p names conc _ (runOn q names) (hon ▸ PartialOrder.rel_refl) ?_
        fun n args => by rw [← ha.models.isModel, ← his, ← hopen]; exact runConc_lifts q names conc n args
      intro n f args hn hf _
      obtain ⟨f', g, hf', hg, hb⟩ := hc.exec ha hcp hn _ (Renumber.runConc_cellFree Tgt q names conc)
      cases hf.symm.trans hf'
      rw [runConc_of_lookup hn hg]
      exact hb args
    · refine runConc_le_of_fixpoint q names conc _ (runOn p names) (hon ▸ PartialOrder.rel_refl) ?_
        fun n args => by rw [ha.models.isModel, his, hopen]; exact runConc_lifts p names conc n args
      intro n g args hn hg _
      obtain ⟨f, g', hf, hg', hb⟩ := hc.exec ha hcp hn _ (Renumber.runConc_cellFree Tgt p names conc)
      cases hg.symm.trans hg'
      rw [runConc_of_lookup hn hf]
      exact (hb args : _ = _).symm
  · revert n args
    apply runConc.fixpoint_induct Tgt p names conc
      (motive := fun o => ∀ n args, RlM r (o n args) (runConc Tgt q names conc n args))
    · exact admissible_pi _ fun n => admissible_pi _ fun args =>
        admissible_apply (β := fun _ => List Value → ConcM Tgt Value) (fun n (o : List Value → ConcM Tgt Value) => RlM r (o args) (runConc Tgt q names conc n args)) n
          (admissible_apply (β := fun _ => ConcM Tgt Value) (fun args (x : ConcM Tgt Value) => RlM r x (runConc Tgt q names conc n args)) args
            (RlM.admissible_left hr _))
    · intro o ho n args
      dsimp only
      split
      · rename_i hm
        rw [runConc_of_model ((ha.models.isModel n).trans hm), ha.models.modelCall]
        exact RlM.refl _
      rename_i hm
      split
      · rename_i hx
        rw [runConc_of_open ((congrFun his n).trans hx), hopen]
        exact RlM.refl _
      rename_i hx
      split
      · rename_i hn
        have hn := List.contains_iff_mem.mp hn
        obtain ⟨f, g, hf, hg, hb⟩ := hc.exec ha hcp hn _ (Renumber.runConc_cellFree Tgt q names conc)
        rw [runConc_of_lookup hn hg]
        simp only [hf]
        exact RlM.trans (execFunc_oracle p ho f args) (hb args)
      · rename_i hn
        rw [runConc_of_not_mem ((ha.models.isModel n).trans (Bool.eq_false_iff.mpr hm))
          ((congrFun his n).trans (Bool.eq_false_iff.mpr hx)) fun h => hn (List.contains_iff_mem.mpr h)]
        exact RlM.mem (M := ConcM Tgt) (runOn_linked h ha hp n args)

/-- The names are closed under calls: the bodies call only functions of `called`, directly or through a pointer
(`runOn_eq_run`). -/
def Closed (p : Prog) (names called : List String) : Bool :=
  names.all fun n => (p.lookup n).all fun f => Walk.everyBody (callsIn (p.fnTargets f) called) f.body.toList

/-- The instruction calls only functions of `cs`, and through a pointer only where `ptrs`. -/
def callsTo (ptrs : Bool) (cs : List String) (i : Inst) : Bool :=
  match i.op with
  | .call (.func n ..) _ => cs.contains n
  | .call .. => ptrs
  | _ => true

/-- The body of each function of a list calls only names that `Closed` allows. The names that a body calls are
data, so that the walk over it compares only these. -/
def Calls (p : Prog) (called : List String) : List String → Prop
  | [] => True
  | n :: t => (∃ f ptrs cs, p.lookup n = some f ∧ Walk.everyBody (callsTo ptrs cs) f.body.toList = true ∧
      (ptrs = false ∨ (p.fnTargets f).all called.contains = true) ∧
      (cs.all fun c => (panicOf? c).isSome || called.contains c) = true) ∧ Calls p called t

omit [Models p] in
theorem closed_of_calls {called : List String} (h : Calls p called names) : Closed p names called = true := by
  suffices ∀ l, Calls p called l → (l.all fun n => (p.lookup n).all fun f =>
      Walk.everyBody (callsIn (p.fnTargets f) called) f.body.toList) = true
    from this names h
  intro l h
  induction l with
  | nil => rfl
  | cons n t ih =>
    obtain ⟨⟨f, ptrs, cs, hf, hb, hi, hc⟩, ht⟩ := h
    simp only [List.all_cons, hf, Option.all_some, ih ht, Bool.and_true]
    refine Walk.everyBody_both (callsTo ptrs cs) (callsTo ptrs cs) _ (fun i hi' _ => ?_) _ hb hb
    obtain ⟨id, ty, op⟩ := i
    unfold callsIn
    split
    · next heq =>
      simp only at heq
      subst heq
      exact List.all_eq_true.mp hc _ (List.contains_iff_mem.mp hi')
    · next hnf heq =>
      simp only at heq
      subst heq
      refine hi.resolve_left fun hp => ?_
      subst hp
      unfold callsTo at hi'
      split at hi'
      · next heq => cases heq; exact hnf _ _ _ rfl
      · cases hi'
      · next hx => exact hx _ _ rfl
    · rfl

/-- `runOn_linked` for the whole programs, where the names are closed under calls in both. `called`: the names and
the registry models that their functions call. -/
theorem run_linked {called : List String} (h : Linked r p q names) (ha : Alike p q) (hp : SamePolicy p q names)
    (cp : Closed p names called = true) (cq : Closed q names called = true)
    (hcs : ∀ c ∈ called, c ∈ names ∨ q.isModel c = true) {n : String} (hn : n ∈ names) (args : List Value) :
    RlM r (run p n args) (run q n args) := by
  rw [← runOn_eq_run cp hn args fun c hc => (hcs c hc).imp_right (ha.models.isModel c ▸ ·), ← runOn_eq_run cq hn args hcs]
  exact runOn_linked h ha hp n args

/-- More names give a run more behaviour, not another one. -/
theorem runOn_names_le {names' : List String} (h : ∀ n ∈ names, n ∈ names') : runOn p names ⊑ runOn p names' := by
  refine runOn_le_of_fixpoint _ _ _ (fun n f args hn hf _ => ?_) fun n args hn => rel_of_eq (runOn_of_model hn args).symm
  rw [runOn_of_lookup (h n hn) hf]

/-- `runOn_names_le` with concurrent functions. -/
theorem runConc_names_le {Tgt : Type} [SpawnTargets Tgt] [Environment Tgt p] {names' conc' : List String} (h : ∀ n ∈ names, n ∈ names')
    (hc : ∀ n ∈ conc, n ∈ conc') (hd : ∀ n ∈ conc', n ∈ conc ∨ n ∉ names) :
    runConc Tgt p names conc ⊑ runConc Tgt p names' conc' := by
  have key : ∀ n args, RlM .le (runConc Tgt p names conc n args) (runConc Tgt p names' conc' n args) := by
    apply runConc.fixpoint_induct Tgt p names conc
      (motive := fun o => ∀ n args, RlM .le (o n args) (runConc Tgt p names' conc' n args))
    · exact admissible_pi _ fun n => admissible_pi _ fun args =>
        admissible_apply (β := fun _ => List Value → ConcM Tgt Value) (fun n (o : List Value → ConcM Tgt Value) => RlM .le (o args) (runConc Tgt p names' conc' n args)) n
          (admissible_apply (β := fun _ => ConcM Tgt Value) (fun args (x : ConcM Tgt Value) => RlM .le x (runConc Tgt p names' conc' n args)) args
            (RlM.admissible_left (by decide) _))
    · intro o ho n args
      dsimp only
      split
      · rename_i hm
        rw [runConc_of_model hm]
        exact RlM.refl _
      rename_i hm
      have hm := Bool.eq_false_iff.mpr hm
      split
      · rename_i hx
        rw [runConc_of_open hx]
        exact RlM.refl _
      rename_i hx
      split
      · rename_i hn
        have hn := List.contains_iff_mem.mp hn
        split
        · rename_i f hf
          rw [runConc_of_lookup (hc n hn) hf]
          exact execFunc_oracle p ho f args
        · exact RlM.of_le (by decide) (LawfulBody.stuck_le (M := ConcM Tgt) _)
      · by_cases hn' : n ∈ conc'
        · have hs : runOn p names n args = StateT.lift stuck := by
            rw [runOn]
            simp only [mt List.contains_iff_mem.mp ((hd n hn').resolve_left fun h => ‹¬ _› (List.contains_iff_mem.mpr h)),
              Bool.false_eq_true, ite_false, modelCall_stuck hm]
            split <;> rfl
          rw [hs]
          exact RlM.of_le (by decide) (LawfulBody.stuck_le (M := ConcM Tgt) _)
        · rw [runConc_of_not_mem hm (Bool.eq_false_iff.mpr hx) hn']
          exact RlM.mem (M := ConcM Tgt) (r := .le) (runOn_names_le h n args)
  exact fun n args => key n args

end Programs

/-! ## One run at a memory -/

/-- `⊑` for the runs from a memory. -/
theorem RlM.le_at {α : Type} {x y : MemM α} (h : RlM .le x y) (m : Zig.Mem) : x.run m ⊑ y.run m := h m

/-- `≼` for the runs from a memory: the first is illegal, or below the second. -/
theorem RlM.ub_at {α : Type} {x y : MemM α} (h : RlM .ub x y) (m : Zig.Mem) :
    (x.run m).run = some (.error .illegal) ∨ x.run m ⊑ y.run m := by
  rcases ubM_memM.mp h m with h | h | h
  · right
    show FlatOrder.rel (b := none) (x.run m).run (y.run m).run
    rw [h]; exact .bot
  · exact .inl h
  · right
    show FlatOrder.rel (b := none) (x.run m).run (y.run m).run
    rw [h]; exact .refl

/-- A run below another has its agreements, up to runs without a behaviour. -/
theorem RelLe.of_le {b : Bool} {α β : Type} {R : α → β → Prop} {a x : Result α} {y : Result β} (h : a ⊑ x)
    (hx : RelLe b R x y) : RelLe true R a y := by
  have h : FlatOrder.rel (b := none) a.run x.run := h
  generalize ha : a.run = r at h
  cases h with
  | bot => exact .inl ⟨rfl, ha⟩
  | refl => rw [show a = x from ExceptT.ext ha]; exact hx.weaken

/-- `RelLe.of_le` for a caller of a function with a slice parameter. -/
theorem RelN.of_le {l r : Bool} {α : Type} {E : Zig.Error → Prop} {a x y : Result (α × Zig.Mem)} (h : a ⊑ x)
    (hx : RelN E l r x y) : RelN E true r a y := by
  have h : FlatOrder.rel (b := none) a.run x.run := h
  generalize ha : a.run = o at h
  cases h with
  | bot => exact .inl ⟨rfl, ha⟩
  | refl => rw [show a = x from ExceptT.ext ha]; exact hx.imp (fun h => ⟨rfl, h.2⟩) id

/-! ## The steps -/

/-- A finite map of instruction IDs as a search tree: a certificate evaluates a lookup at every instruction. -/
inductive IdTable (α : Type) where
  | nil
  | node (left : IdTable α) (key : InstId) (value : α) (right : IdTable α)
  deriving Inhabited, Repr

namespace IdTable
variable {α : Type}

def get : IdTable α → InstId → Option α
  | .nil, _ => none
  | .node l k v r, x => if x < k then l.get x else if x = k then some v else r.get x

def all (p : InstId → α → Bool) : IdTable α → Bool
  | .nil => true
  | .node l k v r => l.all p && p k v && r.all p

/-- The tree of `n` entries of a list sorted by ID, and the rest of the list. -/
def build : Nat → List (InstId × α) → IdTable α × List (InstId × α)
  | 0, xs => (.nil, xs)
  | n + 1, xs =>
    match build (n / 2) xs with
    | (l, (k, v) :: xs) => let (r, xs) := build (n - n / 2) xs; (.node l k v r, xs)
    | (l, []) => (l, [])
  termination_by n => n
  decreasing_by all_goals omega

def ofList (xs : List (InstId × α)) : IdTable α :=
  (build xs.length (xs.mergeSort fun a b => a.1 ≤ b.1)).1

theorem all_get {p : InstId → α → Bool} : ∀ {t : IdTable α}, t.all p = true → ∀ {x v}, t.get x = some v → p x v = true
  | .nil, _, _, _, h => by cases h
  | .node l k v r, ht, x, w, h => by
    simp only [all, Bool.and_eq_true] at ht
    unfold get at h
    split at h
    · exact all_get ht.1.1 h
    · split at h
      · next hx => cases h; subst hx; exact ht.1.2
      · exact all_get ht.2 h

/-- The renaming by a table: an ID outside it goes above `bound`. -/
def ren (t : IdTable InstId) (bound : Nat) (x : InstId) : InstId :=
  match t.get x with
  | some y => y
  | none => bound + x

/-- `back` is a left inverse of `t`, whose values are below `bound`. -/
def inverse (t back : IdTable InstId) (bound : Nat) : Bool :=
  t.all fun k v => decide (v < bound) && match back.get v with | some k' => decide (k' = k) | none => false

theorem ren_inj {t back : IdTable InstId} {bound : Nat} (h : t.inverse back bound = true) : Renumber.Inj (t.ren bound) := by
  have key : ∀ {x v}, t.get x = some v → v < bound ∧ back.get v = some x := by
    intro x v hx
    have := all_get h hx
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    refine ⟨this.1, ?_⟩
    have := this.2
    split at this
    · next k' hk => rw [hk, of_decide_eq_true this]
    · cases this
  intro x y hxy
  dsimp only [InstId] at *
  unfold ren at hxy
  split at hxy <;> split at hxy
  · next a ha _ b hb => subst hxy; exact Option.some.inj ((key ha).2.symm.trans (key hb).2)
  · next a ha _ hb => have := (key ha).1; omega
  · next ha _ b hb => have := (key hb).1; omega
  · omega

end IdTable

/-! `cbv` evaluates both sides of an `&&`: by the definitions it would walk the body once for each instruction, at
every depth of `onlyUses`. These laws have an `if` there, which it decides first, as `simp` does in a certificate. -/
attribute [cbv_eval] Cert.notUse_inst Cert.castUsed_inst

/-- One rewrite of a function as data, for the theorem named at each. The instruction IDs and tables are the
rewrite's; `Step.ok` checks what the theorem asks of them. -/
inductive Step where
  /-- `Renumber.execFunc_rename`: every instruction ID renamed (`IdTable.ren`), with the inverse. -/
  | rename (to back : IdTable InstId) (bound : Nat)
  /-- `BoolOps.execFunc_boolOps`. -/
  | boolOps
  /-- `Lanes.execFunc_lanes`: the casts to lane pointers. -/
  | lanes (casts : List InstId)
  /-- `DupCheck.execFunc_dup`: repeated checks. -/
  | dup (gone : List InstId)
  /-- `DupCheck.execFunc_dupTyped`: repeated checks, with the static types of the instructions. -/
  | dupTyped (gone : List InstId) (types : IdTable TyId)
  /-- `Drop.execFunc_dropDebug`: debug information. -/
  | debug (gone : List InstId)
  /-- `TrueCheck.execFunc_zeroLe`: checks of `0 <= x`. -/
  | zeroLe (gone : List InstId)
  /-- `Copies.execFunc_forward_le`: read-only copies, by their `alloc`s. -/
  | copies (gone : List InstId)
  /-- `Drop.execFunc_drop_ub`: item pointers folded with their `load`, and pointers that nothing reads. -/
  | drop (gone : List InstId) (folds : List (InstId × Drop.Fold)) (types : IdTable TyId)
  /-- `Sink.execFunc_sink`: pointer formations moved past checks. -/
  | sink (moved : List InstId)
  deriving Inhabited, Repr

namespace Step

/-- The function after the rewrite. -/
def apply : Step → Func → Func
  | .rename to _ bound, f => Renumber.renFunc (to.ren bound) f
  | .boolOps, f => BoolOps.boolFunc f
  | .lanes casts, f => Lanes.laneFunc casts.contains f
  | .dup gone, f => DupCheck.dupFunc gone.contains f
  | .dupTyped gone types, f => DupCheck.dupTypedFunc gone.contains types.get f
  | .debug gone, f => Drop.noDebug gone.contains f
  | .zeroLe gone, f => TrueCheck.zeroLeFunc gone.contains f
  | .copies gone, f => Copies.fwdFunc gone.contains f
  | .drop gone folds _, f => Drop.dropFunc gone.contains (folds.lookup ·) f
  | .sink moved, f => Sink.sinkFunc moved.contains f

/-- The obligation of the rewrite's theorem. -/
def ok : Step → Func → Bool
  | .rename to back bound, _ => to.inverse back bound
  | .boolOps, _ | .sink _, _ => true
  | .lanes casts, f => Walk.keeps (Lanes.laneHead f casts.contains) f
  | .dup gone, f => Walk.keeps (DupCheck.dupHead gone.contains) f
  | .dupTyped gone types, f => Walk.everyBody (DupCheck.typedAt types.get) f.body.toList &&
      Walk.keeps (DupCheck.typedHead f types.get gone.contains) f
  | .debug gone, f => Drop.noDebugOk gone.contains f
  | .zeroLe gone, f => Walk.keeps (TrueCheck.trueHead (TrueCheck.zeroLe f) gone.contains) f
  | .copies gone, f => Copies.fwdOk gone.contains f
  | .drop gone folds types, f => Drop.dropOk .ub gone.contains (folds.lookup ·) types.get f

/-- The relation of the rewrite's theorem. -/
def rel : Step → Rel
  | .rename .. | .boolOps | .lanes _ | .dup _ | .dupTyped .. | .debug _ => .eq
  | .zeroLe _ | .copies _ => .le
  | .drop .. | .sink _ => .ub

/-- Each rewrite binds the function before it to the function after it. -/
theorem bound (s : Step) (f : Func) (h : s.ok f = true) : Bound s.rel f (s.apply f) := by
  intro M Tgt _ _ _ _ _ _ _ _ p o ho args
  cases s
  case rename to back bound =>
    exact (Renumber.execFunc_rename (IdTable.ren_inj h) p ho f args).symm
  case boolOps => exact BoolOps.execFunc_boolOps p o f args
  case lanes casts => exact Lanes.execFunc_lanes p o f casts.contains args h
  case dup gone => exact DupCheck.execFunc_dup gone.contains p o f h args
  case dupTyped gone types =>
    have h := (Bool.and_eq_true _ _).mp h
    exact DupCheck.execFunc_dupTyped gone.contains types.get p o f h.1 h.2 args
  case debug gone => exact (Drop.execFunc_dropDebug p o f args h).symm
  case zeroLe gone => exact TrueCheck.execFunc_zeroLe gone.contains p o f h args
  case copies gone => exact Copies.execFunc_forward_le gone.contains p o f h args
  case drop gone folds types => exact Drop.execFunc_drop_ub p o f args h
  case sink moved => exact Sink.execFunc_sink moved.contains p o f args

/-- The function after the steps, where each meets its obligation and holds within `r`. -/
def chain (r : Rel) : List Step → Func → Option Func
  | [], f => some f
  | s :: rest, f => if s.rel.within r && s.ok f then chain r rest (s.apply f) else none

theorem chain_bound {r : Rel} : ∀ (steps : List Step) (f g : Func), chain r steps f = some g → Bound r f g
  | [], f, g, h => by
    cases h
    intros
    exact RlM.refl _
  | s :: rest, f, g, h => by
    simp only [chain] at h
    split at h
    · rename_i hs
      have hs := (Bool.and_eq_true _ _).mp hs
      exact fun p o ho args =>
        RlM.trans (RlM.mono hs.1 (bound s f hs.2 p o ho args)) (chain_bound rest _ g h p o ho args)
    · cases h

/-- **The function before the steps is bound to a function after them.** `back` are steps of the function after
them that keep the execution: a rewrite is bound without the debug information of both functions. -/
theorem bound_of_chain {r : Rel} {f g : Func} (steps back : List Step) (h : chain r steps f = chain .eq back g)
    (hb : (chain .eq back g).isSome = true) : Bound r f g := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hb
  intro M Tgt _ _ _ _ _ _ _ _ p o ho args
  exact RlM.trans (chain_bound steps f k (h.trans hk) p o ho args)
    (RlM.of_eq (Eq.symm (chain_bound back g k hk p o ho args : _ = _)))

end Step

end Air2Lean.Sem
