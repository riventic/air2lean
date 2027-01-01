import Air2Lean.SemLocals

/-!
# A body run step by step

`simp` normalizes the argument `k` of `x >>= k` before it knows what `x` gives, and again with the value. In a
certificate `k` is the rest of the body: every `match` on the unknown value, and on each value made from it, keeps
all its arms, and the environment after it is a stuck term too. The laws here run a body from the left.

* `after`, `afterMem` and `afterRes` are `>>=` with a congruence rule that takes `simp` into the first argument only.
  Their laws pass its value on; where it stays a step of the memory, the last law turns them into `>>=`, and the
  rest is normalized once, with the value's variable.
* `execAt` is an instruction and the rest of its body on a frame, in these terms. `run_execBody` opens a body on a
  frame by it before `simp` visits the rest (`↓`).
-/

namespace Air2Lean.Sem.Cert

open Zig hiding Env

/-- An argument that `simp` takes first. A congruence rule whose hypothesis changes nothing does not apply, and `simp`
then visits every argument; `lead_eq` always changes it. -/
def lead {α : Type} (x : α) : α := x

theorem lead_eq {α : Type} (x : α) : lead x = x := (rfl)

section
variable {M : Type → Type} {Tgt α β γ σ : Type} [Monad M]

/-- `k` on the value and the state that `x` ends with. -/
def after (x : M (α × σ)) (k : α → σ → M β) : M β := x >>= fun p => k p.1 p.2

/-- `k` on the value of a step over the memory. -/
def afterMem [BodyMonad M Tgt] (x : MemM α) (k : α → M β) : M β := BodyMonad.mem x >>= k

/-- `k` on the value of a result. -/
def afterRes [BodyMonad M Tgt] (x : Result α) (k : α → M β) : M β := BodyMonad.mem (StateT.lift x) >>= k

@[congr] theorem after_congr {x y : M (α × σ)} (h : x = y) (k : α → σ → M β) : after x k = after y k := h ▸ rfl
@[congr] theorem afterMem_congr [BodyMonad M Tgt] {x y : MemM α} (h : x = y) (k : α → M β) :
    afterMem x k = afterMem y k := h ▸ rfl
@[congr] theorem afterRes_congr [BodyMonad M Tgt] {x y : Result α} (h : x = y) (k : α → M β) :
    afterRes x k = afterRes y k := h ▸ rfl

theorem run_bind_after (x : StateT σ M α) (k : α → StateT σ M β) (s : σ) :
    (x >>= k).run s = after (lead (x.run s)) fun a s => (k a).run s := rfl

theorem after_eq (x : M (α × σ)) (k : α → σ → M β) : after x k = x >>= fun p => k p.1 p.2 := rfl
theorem afterMem_eq [BodyMonad M Tgt] (x : MemM α) (k : α → M β) : afterMem x k = BodyMonad.mem x >>= k := rfl
theorem afterRes_eq [BodyMonad M Tgt] (x : Result α) (k : α → M β) :
    afterRes x k = BodyMonad.mem (StateT.lift x) >>= k := rfl

theorem run_liftR [BodyMonad M Tgt] (x : Result α) (fr : Frame) :
    (liftR x : StateT Frame M α).run fr = afterRes (lead x) fun a => pure (a, fr) := by
  simp only [liftR, liftMem, StateT.run_lift, afterRes, lead]

theorem after_ite (c : Prop) [Decidable c] (x y : M (α × σ)) (k : α → σ → M β) :
    after (if c then x else y) k = if c then after (lead x) k else after (lead y) k := by split <;> rfl
theorem afterMem_ite [BodyMonad M Tgt] (c : Prop) [Decidable c] (x y : MemM α) (k : α → M β) :
    afterMem (if c then x else y) k = if c then afterMem (lead x) k else afterMem (lead y) k := by split <;> rfl
theorem afterRes_ite [BodyMonad M Tgt] (c : Prop) [Decidable c] (x y : Result α) (k : α → M β) :
    afterRes (if c then x else y) k = if c then afterRes (lead x) k else afterRes (lead y) k := by split <;> rfl
theorem afterMem_lift [BodyMonad M Tgt] (x : Result α) (k : α → M β) :
    afterMem (StateT.lift x) k = afterRes (lead x) k := rfl

variable [LawfulMonad M]

theorem after_pure (a : α) (s : σ) (k : α → σ → M β) : after (pure (a, s)) k = k a s := by
  simp only [after, pure_bind]
theorem after_bind (x : M γ) (f : γ → M (α × σ)) (k : α → σ → M β) :
    after (x >>= f) k = x >>= fun c => after (lead (f c)) k := by simp only [after, lead, bind_assoc]
theorem after_map (x : M γ) (g : γ → α) (h : γ → σ) (k : α → σ → M β) :
    after ((fun c => (g c, h c)) <$> x) k = x >>= fun c => k (g c) (h c) := by simp only [after, bind_map_left]

end

section
variable {M : Type → Type} {Tgt α : Type} [Monad M] [∀ α, Lean.Order.CCPO (M α)] [Lean.Order.MonoBind M] [BodyMonad M Tgt]

/-- `execBody` on a frame, with a congruence rule for the instructions only. -/
def bodyAt (l : List Inst) (c : Ctx M) (env : Env) (fr : Frame) : M (Exit × Frame) := (execBody c l env).run fr

/-- `execSwitch` on a frame, with a congruence rule for the cases only. -/
def switchAt (l : List SwitchCase) (c : Ctx M) (x : Value) (el : Array Inst) (env : Env) (fr : Frame) : M (Exit × Frame) :=
  (execSwitch c x l el env).run fr

@[congr] theorem bodyAt_congr {l l' : List Inst} (h : l = l') (c : Ctx M) (env : Env) (fr : Frame) :
    bodyAt l c env fr = bodyAt l' c env fr := h ▸ rfl
@[congr] theorem switchAt_congr {l l' : List SwitchCase} (h : l = l') (c : Ctx M) (x : Value) (el : Array Inst) (env : Env)
    (fr : Frame) : switchAt l c x el env fr = switchAt l' c x el env fr := h ▸ rfl

/-- The instruction `i`, then `rest`, on the frame `fr` (`execInst`, by `run_execInst`). An instruction that no
`rest` follows is as `execInst` has it. -/
def execAt (c : Ctx M) (i : Inst) (rest : List Inst) (env : Env) (fr : Frame) : M (Exit × Frame) :=
  match i.op with
  | .arg index =>
    match c.args[index]? with
    | some v => bodyAt rest c (env.set i.id i.ty v) fr
    | none => afterRes (lead stuck) fun e => pure (e, fr)
  | .block body => after (lead (bodyAt (lead body.toList) c env fr)) fun e fr =>
    match e with
    | .br t v => if t = i.id then bodyAt rest c (env.set i.id i.ty v) fr else pure (e, fr)
    | _ => pure (e, fr)
  | .condBr cv th el => afterRes (lead (operand c.func env cv)) fun v => afterRes (lead v.asBool) fun b =>
    if b then bodyAt (lead th.toList) c env fr else bodyAt (lead el.toList) c env fr
  | .switchBr v cases el => afterRes (lead (selectorOf c.func env v)) fun x => switchAt (lead cases.toList) c x el env fr
  | .alloc =>
    if regAlloc c.func i.id i.ty then
      bodyAt rest c (env.set i.id i.ty (.cell i.id i.ty [])) (fr.setCell i.id none)
    else match allocVal? c.func c.slots i with
      | some v => bodyAt rest c (env.set i.id i.ty v) fr
      | none => afterRes (lead stuck) fun e => pure (e, fr)
  | .load p => afterRes (lead (operand c.func env p)) fun w =>
    match w with
    | .cell k _ path => afterRes (lead (cellRead c.func i.ty (fr.cells k) path)) fun v =>
      bodyAt rest c (env.set i.id i.ty v) fr
    | .ref t v => if t = i.ty then bodyAt rest c (env.set i.id i.ty v) fr else afterRes (lead stuck) fun e => pure (e, fr)
    | _ => after (lead ((onEnv c.prog.toProgramEnv c.func env ⟨i.id, i.ty, .load p⟩
          (liftMem (evalMem c.func env ⟨i.id, i.ty, .load p⟩))).run fr)) fun v fr =>
        bodyAt rest c (env.set i.id i.ty v) fr
  | .store p v => afterRes (lead (operand c.func env p)) fun w =>
    match w with
    | .cell k pt path => afterRes (lead (cellVal c.func env v)) fun x => afterRes (lead (cellWrite c.func pt (fr.cells k) x path)) fun w =>
      bodyAt rest c (env.set i.id i.ty .void) (fr.setCell k w)
    | .refNew => afterRes (lead (refStore c.func env p v)) fun w =>
      bodyAt rest c ((env.hold p (some w)).set i.id i.ty .void) fr
    | _ => after (lead ((onEnv c.prog.toProgramEnv c.func env ⟨i.id, i.ty, .store p v⟩
          (liftMem (evalMem c.func env ⟨i.id, i.ty, .store p v⟩))).run fr)) fun _ fr =>
        bodyAt rest c (env.set i.id i.ty .void) fr
  | .line _ | .dbg _ _ => bodyAt rest c env fr
  | .«try» v errBody => afterRes (lead (errUnionOperand c.func env v)) fun x =>
    match x with
    | .errOk x => bodyAt rest c (env.set i.id i.ty x) fr
    | .errErr _ => bodyAt (lead errBody.toList) c env fr
    | _ => afterRes (lead stuck) fun e => pure (e, fr)
  | .tryPtr p errBody => afterMem (lead (evalMem c.func env ⟨i.id, i.ty, .tryPtr p errBody⟩)) fun x =>
    match x with
    | .errOk x => bodyAt rest c (env.set i.id i.ty x) fr
    | .errErr _ => bodyAt (lead errBody.toList) c env fr
    | _ => afterRes (lead stuck) fun e => pure (e, fr)
  | .call (.func name _ worker) args =>
    match panicOf? name with
    | some e => afterRes (lead (throw e)) fun e => pure (e, fr)
    | none => after (lead ((callValue c env name worker args).run fr)) fun v fr => bodyAt rest c (env.set i.id i.ty v) fr
  | .call callee args => after (lead ((callPtr c env callee args).run fr)) fun v fr =>
    bodyAt rest c (env.set i.id i.ty v) fr
  | .loop _ | .br .. | .«repeat» _ | .ret _ | .unreach | .trap | .retLoad _ | .loopSwitchBr .. | .switchDispatch ..
  | .sliceElemVal .. => (execInst c i rest env).run fr
  | _ => after (lead ((evalStep c.prog.toProgramEnv c.func env i).run fr)) fun v fr => bodyAt rest c (env.set i.id i.ty v) fr

/-- `try_ofExcept` for the `match` of `execAt`, which is another constant than the one of `execInst`. -/
theorem execAt_ofExcept {α β : Type} (g : α → Value) (e : Except Zig.ErrName α) (ok : Value → β) (err : String → β) (other : β) :
    (match Value.ofExcept g e with | .errOk x => ok x | .errErr n => err n | _ => other) =
      match e with | .error n => err n | .ok x => ok (g x) := try_ofExcept g e ok err other

theorem run_execBody (c : Ctx M) (l : List Inst) (env : Env) (fr : Frame) :
    (execBody c l env).run fr = bodyAt (lead l) c env fr := rfl
theorem bodyAt_nil (c : Ctx M) (env : Env) (fr : Frame) : bodyAt [] c env fr = afterRes (lead stuck) fun e => pure (e, fr) := by
  rw [bodyAt, execBody, run_liftR]
theorem run_execSwitch (c : Ctx M) (x : Value) (l : List SwitchCase) (el : Array Inst) (env : Env) (fr : Frame) :
    (execSwitch c x l el env).run fr = switchAt (lead l) c x el env fr := rfl
theorem switchAt_nil (c : Ctx M) (x : Value) (el : Array Inst) (env : Env) (fr : Frame) :
    switchAt [] c x el env fr = bodyAt (lead el.toList) c env fr := by rw [switchAt, execSwitch]; rfl
end

section
variable {M : Type → Type} {Tgt α β : Type} [Monad M] [∀ α, Lean.Order.CCPO (M α)] [Lean.Order.MonoBind M]
  [MonadExceptOf Zig.Error M] [BodyMonad M Tgt] [LawfulBody M]

theorem mem_lift_bind (x : Result α) (f : α → Result β) :
    (BodyMonad.mem (StateT.lift (x >>= f)) : M β) =
      BodyMonad.mem (StateT.lift x) >>= fun a => BodyMonad.mem (StateT.lift (f a)) := by
  rw [← LawfulBody.mem_bind]
  congr 1
  apply StateT.ext; intro s
  simp only [StateT.run_lift, StateT.run_bind, bind_assoc, pure_bind]

theorem mem_lift_pure (a : α) : (BodyMonad.mem (StateT.lift (pure a)) : M α) = pure a := by
  rw [lift_pure, LawfulBody.mem_pure]

theorem afterRes_throw (e : Zig.Error) (k : α → M β) :
    afterRes (throw e) k = BodyMonad.mem (StateT.lift (throw e)) := LawfulBody.throw_bind e k
theorem afterRes_stuck (k : α → M β) : afterRes stuck k = BodyMonad.mem (StateT.lift stuck) := LawfulBody.stuck_bind k

end

section
variable {M : Type → Type} {Tgt α β γ : Type} [Monad M] [LawfulMonad M] [∀ α, Lean.Order.CCPO (M α)]
  [Lean.Order.MonoBind M] [MonadExceptOf Zig.Error M] [BodyMonad M Tgt] [LawfulBody M]

theorem afterMem_pure (a : α) (k : α → M β) : afterMem (pure a) k = k a := by
  simp only [afterMem, LawfulBody.mem_pure, pure_bind]
theorem afterMem_bind (x : MemM γ) (f : γ → MemM α) (k : α → M β) :
    afterMem (x >>= f) k = afterMem (lead x) fun c => afterMem (lead (f c)) k := by
  simp only [afterMem, lead, LawfulBody.mem_bind, bind_assoc]
theorem afterMem_map (x : MemM γ) (f : γ → α) (k : α → M β) :
    afterMem (f <$> x) k = afterMem (lead x) fun c => k (f c) := by
  simp only [lead, map_eq_pure_bind, afterMem_bind, afterMem_pure]

theorem afterRes_pure (a : α) (k : α → M β) : afterRes (pure a) k = k a := by
  simp only [afterRes, mem_lift_pure, pure_bind]
theorem afterRes_bind (x : Result γ) (f : γ → Result α) (k : α → M β) :
    afterRes (x >>= f) k = afterRes (lead x) fun c => afterRes (lead (f c)) k := by
  simp only [afterRes, lead, mem_lift_bind, bind_assoc]
theorem afterRes_map (x : Result γ) (f : γ → α) (k : α → M β) :
    afterRes (f <$> x) k = afterRes (lead x) fun c => k (f c) := by
  simp only [lead, map_eq_pure_bind, afterRes_bind, afterRes_pure]
theorem run_liftMem_bind (x : MemM α) (k : α → StateT Frame M β) (fr : Frame) :
    (liftMem x >>= k).run fr = afterMem (lead x) fun a => (k a).run fr := liftMem_bind_run x k fr
theorem run_liftR_bind (x : Result α) (k : α → StateT Frame M β) (fr : Frame) :
    (liftR x >>= k).run fr = afterRes (lead x) fun a => (k a).run fr := liftMem_bind_run _ k fr
theorem run_execInst (c : Ctx M) (i : Inst) (rest : List Inst) (env : Env) (fr : Frame) :
    (execInst c i rest env).run fr = execAt c i rest env fr := by
  obtain ⟨id, ty, op⟩ := i
  cases op
  case arg k => cases h : c.args[k]? <;> simp only [execInst, execAt, bodyAt, lead, h, run_liftR]
  case block b =>
    simp only [execInst, execAt, bodyAt, lead, run_bind_after]
    refine congrArg (after _) (funext fun e => funext fun fr => ?_)
    cases e <;> first | rfl | (simp only []; split <;> rfl)
  case condBr v t e =>
    simp only [execInst, execAt, bodyAt, lead, run_liftR_bind]
    refine congrArg (afterRes _) (funext fun v => congrArg (afterRes _) (funext fun b => ?_))
    cases b <;> rfl
  case switchBr v cs e => simp only [execInst, execAt, switchAt, lead, run_liftR_bind]
  case alloc =>
    simp only [execInst, execAt, bodyAt, lead]
    split
    · exact run_modify_bind ..
    · cases h : allocVal? c.func c.slots ⟨id, ty, .alloc⟩ <;> simp only [run_liftR, lead]
  case load p =>
    simp only [execInst, execAt, bodyAt, lead, run_liftR_bind, bind_assoc]
    refine congrArg (afterRes _) (funext fun w => ?_)
    cases w
    case cell k pt path => simp only [bind_assoc, run_liftR_bind, run_get_bind, lead]
    case ref t v => simp only []; split <;> simp only [run_liftR_bind, lead, afterRes_pure, afterRes_stuck]
    all_goals rfl
  case store p v =>
    simp only [execInst, execAt, bodyAt, lead, run_liftR_bind, bind_assoc]
    refine congrArg (afterRes _) (funext fun w => ?_)
    cases w
    case cell k pt path =>
      simp only [bind_assoc, run_liftR_bind, run_get_bind, run_modify_bind, pure_bind, Env.hold_none, lead]
    case refNew => simp only [bind_assoc, map_eq_pure_bind, pure_bind, run_liftR_bind, lead]
    all_goals simp only [bind_assoc, pure_bind, Env.hold_none]; rfl
  case call callee args =>
    cases callee
    case func name ty w =>
      cases h : panicOf? name <;> simp only [execInst, execAt, bodyAt, lead, h, run_liftR, run_bind_after]
    all_goals simp only [execInst, execAt, bodyAt, lead]; rfl
  case «try» v b =>
    simp only [execInst, execAt, bodyAt, lead, run_liftR_bind]
    refine congrArg (afterRes _) (funext fun x => ?_)
    cases x <;> first | rfl | exact run_liftR ..
  case tryPtr p b =>
    simp only [execInst, execAt, bodyAt, lead, run_liftMem_bind]
    refine congrArg (afterMem _) (funext fun x => ?_)
    cases x <;> first | rfl | exact run_liftR ..
  all_goals first | rfl | simp only [execInst, execAt, bodyAt, lead, run_bind_after]

theorem bodyAt_cons (c : Ctx M) (i : Inst) (rest : List Inst) (env : Env) (fr : Frame) :
    bodyAt (i :: rest) c env fr = execAt c i rest env fr := by
  rw [bodyAt, execBody, run_execInst]

theorem switchAt_cons (c : Ctx M) (x : Value) (sc : SwitchCase) (more : List SwitchCase) (el : Array Inst) (env : Env)
    (fr : Frame) : switchAt (sc :: more) c x el env fr = afterMem (lead (caseHit c.func env x sc)) fun hit =>
      if hit then bodyAt (lead sc.body.toList) c env fr else switchAt more c x el env fr := by
  rw [switchAt, execSwitch, run_liftMem_bind]
  congr 1; funext b; cases b <;> rfl

end

/-- `StateT.run x s` with the `match` at the head of `x` reduced: `simp` would visit the arm that it selects without `s`. -/
dsimproc ↓ [air_sem] reduceRun (StateT.run _ _) := fun e => do
  let .reduced x' ← Lean.Meta.withReducible (Lean.Meta.reduceMatcher? e.appFn!.appArg!) | return .continue
  return .visit (.app (.app e.appFn!.appFn! x') e.appArg!)

attribute [air_sem ↓] run_bind_after
attribute [air_sem ↓] run_execBody execAt run_execSwitch execAt_ofExcept
attribute [air_sem ↓] bodyAt_nil bodyAt_cons switchAt_nil switchAt_cons
attribute [air_sem] bodyAt_nil bodyAt_cons switchAt_nil switchAt_cons lead_eq
attribute [air_sem high] after_pure after_bind after_map afterMem_pure afterMem_bind afterMem_map afterRes_pure
  afterRes_bind afterRes_map afterRes_throw afterRes_stuck after_ite afterMem_ite afterRes_ite afterMem_lift
attribute [air_sem low] after_eq afterMem_eq afterRes_eq

end Air2Lean.Sem.Cert
