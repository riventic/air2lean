import Air2Lean.SemDispatch
import Air2Lean.SemLocals

/-!
# A body run step by step

`simp` normalizes the argument `k` of `x >>= k` before it knows what `x` gives, and again with the value. In a
certificate `k` is the rest of the body: every `match` on the unknown value, and on each value made from it, keeps
all its arms, and the environment after it is a stuck term too. The laws here run a body from the left.

* `after`, `afterMem` and `afterRes` are `>>=` with a congruence rule that takes `simp` into the first argument only.
  Their laws pass its value on; where it stays a step of the memory, the last law turns them into `>>=`, and the
  rest is normalized once, with the value's variable.
* A function's body starts with the addresses of its stack blocks (`slotsTo`), one step after the other.
* A round of a loop is its body on the frame (`run_iteration`).
* `execTo` is an instruction, the rest of its body and what follows that body, in these terms. So a body is no value
  that `simp` normalizes first and then again with what follows.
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

/-! A `throw` of the generated code (`run_throwMM`, `run_throw`) drops what follows. -/

theorem after_throwMem (e : Zig.Error) (k : α → σ → MemM β) : after (throw e : MemM (α × σ)) k = throw e := rfl
theorem after_throwConc (e : Zig.Error) (k : α → σ → ConcM Tgt β) : after (throw e : ConcM Tgt (α × σ)) k = throw e := rfl
theorem after_throwRes (e : Zig.Error) (k : α → σ → Result β) : after (throw e : Result (α × σ)) k = throw e := rfl

/-! A step over the memory gives its value as soon as its result does: with `StateT.lift (f <$> x)` as it is, `simp` would
visit what follows with a variable for the value, and again with `f` of the result's. -/

theorem lift_map (f : α → β) (x : Result α) : (StateT.lift (f <$> x) : MemM β) = f <$> StateT.lift x := by
  apply StateT.ext; intro m
  simp only [map_eq_pure_bind, StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind]
theorem lift_bind (x : Result α) (f : α → Result β) :
    (StateT.lift (x >>= f) : MemM β) = StateT.lift x >>= fun a => StateT.lift (f a) := by
  apply StateT.ext; intro m
  simp only [StateT.run_lift, StateT.run_bind, bind_assoc, pure_bind]
theorem lift_ite (c : Prop) [Decidable c] (x y : Result α) :
    (StateT.lift (if c then x else y) : MemM α) = if c then StateT.lift x else StateT.lift y := by split <;> rfl
theorem map_lift_throw (e : Zig.Error) (f : α → β) : (f <$> StateT.lift (throw e) : MemM β) = StateT.lift (throw e) := rfl
theorem map_lift_stuck (f : α → β) : (f <$> StateT.lift stuck : MemM β) = StateT.lift stuck := rfl
theorem after_lift_throw (e : Zig.Error) (k : α → σ → MemM β) :
    after (StateT.lift (throw e) : MemM (α × σ)) k = StateT.lift (throw e) := rfl
theorem after_lift_stuck (k : α → σ → MemM β) : after (StateT.lift stuck : MemM (α × σ)) k = StateT.lift stuck := rfl

/-! A run in the place of `x`: its steps before `simp` visits it, with `k` after the last one. -/

theorem after_run_ite (c : Prop) [Decidable c] (x y : StateT σ M α) (s : σ) (k : α → σ → M β) :
    after (lead ((if c then x else y).run s)) k = if c then after (lead (x.run s)) k else after (lead (y.run s)) k := by
  split <;> rfl
theorem after_lead_ite (c : Prop) [Decidable c] (x y : M (α × σ)) (k : α → σ → M β) :
    after (lead (if c then x else y)) k = if c then after (lead x) k else after (lead y) k := by split <;> rfl

/-- `allocSlots`, and `k` on the addresses. -/
def slotsTo [BodyMonad M Tgt] (ss : List (InstId × Nat × Nat)) (k : List (InstId × Zig.Ptr) → M β) : M β := allocSlots ss >>= k

@[congr] theorem slotsTo_congr [BodyMonad M Tgt] {ss ss' : List (InstId × Nat × Nat)} (h : ss = ss')
    (k : List (InstId × Zig.Ptr) → M β) : slotsTo ss k = slotsTo ss' k := h ▸ rfl

theorem allocSlots_bind [BodyMonad M Tgt] (ss : List (InstId × Nat × Nat)) (k : List (InstId × Zig.Ptr) → M β) :
    allocSlots ss >>= k = slotsTo (lead ss) k := rfl

variable [LawfulMonad M]

theorem after_pure (a : α) (s : σ) (k : α → σ → M β) : after (pure (a, s)) k = k a s := by
  simp only [after, pure_bind]
theorem after_run_pure (a : α) (s : σ) (k : α → σ → M β) : after ((pure a : StateT σ M α).run s) k = k a s := by
  simp only [after, StateT.run_pure, pure_bind]
theorem after_done (x : M (α × σ)) : (after x fun a s => pure (a, s)) = x := bind_pure x
theorem after_bind (x : M γ) (f : γ → M (α × σ)) (k : α → σ → M β) :
    after (x >>= f) k = x >>= fun c => after (lead (f c)) k := by simp only [after, lead, bind_assoc]
theorem after_run_bind (x : StateT σ M γ) (f : γ → StateT σ M α) (s : σ) (k : α → σ → M β) :
    after (lead ((x >>= f).run s)) k = after (lead (x.run s)) fun a s => after (lead ((f a).run s)) k := by
  simp only [after, lead, StateT.run_bind, bind_assoc]
theorem after_after {τ : Type} (x : M (γ × σ)) (f : γ → σ → M (α × τ)) (k : α → τ → M β) :
    after (lead (after x f)) k = after x fun a s => after (lead (f a s)) k := by simp only [after, lead, bind_assoc]
theorem after_afterMem [BodyMonad M Tgt] (x : MemM γ) (f : γ → M (α × σ)) (k : α → σ → M β) :
    after (lead (afterMem x f)) k = afterMem x fun a => after (lead (f a)) k := by simp only [after, afterMem, lead, bind_assoc]
theorem after_afterRes [BodyMonad M Tgt] (x : Result γ) (f : γ → M (α × σ)) (k : α → σ → M β) :
    after (lead (afterRes x f)) k = afterRes x fun a => after (lead (f a)) k := by simp only [after, afterRes, lead, bind_assoc]
theorem after_map (x : M γ) (g : γ → α) (h : γ → σ) (k : α → σ → M β) :
    after ((fun c => (g c, h c)) <$> x) k = x >>= fun c => k (g c) (h c) := by simp only [after, bind_map_left]

theorem slotsTo_nil [BodyMonad M Tgt] (k : List (InstId × Zig.Ptr) → M β) : slotsTo [] k = k [] := pure_bind ..
theorem slotsTo_cons [BodyMonad M Tgt] (a : InstId) (size align : Nat) (ss : List (InstId × Nat × Nat)) (k : List (InstId × Zig.Ptr) → M β) :
    slotsTo ((a, size, align) :: ss) k =
      afterMem (lead (Zig.allocStack size align)) fun p => slotsTo ss fun ps => k ((a, p) :: ps) := by
  simp only [slotsTo, allocSlots, afterMem, lead, bind_assoc, pure_bind]

end

section
variable {M : Type → Type} {Tgt α : Type} [Monad M] [∀ α, Lean.Order.CCPO (M α)] [Lean.Order.MonoBind M] [BodyMonad M Tgt]

/-- `execBody` from a frame, and `k` on the exit and the frame that it ends with. -/
def bodyTo {β : Type} (l : List Inst) (c : Ctx M) (env : Env) (fr : Frame) (k : Exit → Frame → M β) : M β :=
  after ((execBody c l env).run fr) k

/-- `execSwitch` from a frame, and `k` on the exit and the frame that it ends with. -/
def switchTo {β : Type} (l : List SwitchCase) (c : Ctx M) (x : Value) (el : Array Inst) (env : Env) (fr : Frame)
    (k : Exit → Frame → M β) : M β := after ((execSwitch c x l el env).run fr) k

@[congr] theorem bodyTo_congr {β : Type} {l l' : List Inst} (h : l = l') (c : Ctx M) (env : Env) (fr : Frame)
    (k : Exit → Frame → M β) : bodyTo l c env fr k = bodyTo l' c env fr k := h ▸ rfl
@[congr] theorem switchTo_congr {β : Type} {l l' : List SwitchCase} (h : l = l') (c : Ctx M) (x : Value) (el : Array Inst)
    (env : Env) (fr : Frame) (k : Exit → Frame → M β) : switchTo l c x el env fr k = switchTo l' c x el env fr k := h ▸ rfl

theorem execBody_bind {β : Type} (c : Ctx M) (l : List Inst) (env : Env) (fr : Frame) (k : Exit × Frame → M β) :
    (execBody c l env).run fr >>= k = bodyTo (lead l) c env fr fun e fr => k (e, fr) := rfl

/-- The instruction `i`, then `rest`, from the frame `fr`, then `k` (`execInst`, by `after_execInst`). Where a value that
may stay unknown selects what follows (`try`), `k` is after the selection, as in the generated code. An instruction that
no `rest` follows is as `execInst` has it. An instruction that ends the run has its `throw` in `afterRes` itself: with the
`match` on `panicOf?` there, `simp` proves the congruence rule's hypothesis by the `rfl` of the name's table, whose type
it does not accept, and visits `k`. -/
def execTo {β : Type} (c : Ctx M) (i : Inst) (rest : List Inst) (env : Env) (fr : Frame) (k : Exit → Frame → M β) : M β :=
  match i.op with
  | .arg index => afterRes (lead (match c.args[index]? with | some v => pure v | none => stuck)) fun v => bodyTo rest c (env.set i.id i.ty v) fr k
  | .block body => bodyTo (lead body.toList) c env fr fun e fr =>
    match e with
    | .br t v => if t = i.id then bodyTo rest c (env.set i.id i.ty v) fr k else k e fr
    | _ => k e fr
  | .condBr cv th el => afterRes (lead (operand c.func env cv)) fun v => afterRes (lead v.asBool) fun b =>
    if b then bodyTo (lead th.toList) c env fr k else bodyTo (lead el.toList) c env fr k
  | .switchBr v cases el => afterRes (lead (selectorOf c.func env v)) fun x =>
    switchTo (lead cases.toList) c x el env fr k
  | .alloc =>
    if regAlloc c.func i.id i.ty then bodyTo rest c (env.set i.id i.ty (.cell i.id i.ty [])) (fr.setCell i.id none) k
    else afterRes (lead (match allocVal? c.func c.slots i with | some v => pure v | none => stuck)) fun v => bodyTo rest c (env.set i.id i.ty v) fr k
  | .load p => afterRes (lead (operand c.func env p)) fun w =>
    match w with
    | .cell j _ path => afterRes (lead (cellRead c.func i.ty (fr.cells j) path)) fun v => bodyTo rest c (env.set i.id i.ty v) fr k
    | .ref t v => if t = i.ty then bodyTo rest c (env.set i.id i.ty v) fr k else afterRes (lead stuck) fun e => k e fr
    | _ => after (lead ((onEnv c.prog.toProgramEnv c.func env ⟨i.id, i.ty, .load p⟩
          (liftMem (evalMem c.func env ⟨i.id, i.ty, .load p⟩))).run fr)) fun v fr => bodyTo rest c (env.set i.id i.ty v) fr k
  | .store p v => afterRes (lead (operand c.func env p)) fun w =>
    match w with
    | .cell j pt path => afterRes (lead (cellVal c.func env v)) fun x =>
      afterRes (lead (cellWrite c.func pt (fr.cells j) x path)) fun w => bodyTo rest c (env.set i.id i.ty .void) (fr.setCell j w) k
    | .refNew => afterRes (lead (refStore c.func env p v)) fun w =>
      bodyTo rest c ((env.hold p (some w)).set i.id i.ty .void) fr k
    | _ => after (lead ((onEnv c.prog.toProgramEnv c.func env ⟨i.id, i.ty, .store p v⟩
          (liftMem (evalMem c.func env ⟨i.id, i.ty, .store p v⟩))).run fr)) fun _ fr => bodyTo rest c (env.set i.id i.ty .void) fr k
  | .line _ | .dbg _ _ => bodyTo rest c env fr k
  | .«try» v errBody => afterRes (lead (errUnionOperand c.func env v)) fun x => after (lead (
    match x with
    | .errOk x => bodyTo rest c (env.set i.id i.ty x) fr fun e fr => pure (e, fr)
    | .errErr _ => bodyTo (lead errBody.toList) c env fr fun e fr => pure (e, fr)
    | _ => afterRes (lead stuck) fun e => pure (e, fr))) k
  | .tryPtr p errBody => afterMem (lead (evalMem c.func env ⟨i.id, i.ty, .tryPtr p errBody⟩)) fun x => after (lead (
    match x with
    | .errOk x => bodyTo rest c (env.set i.id i.ty x) fr fun e fr => pure (e, fr)
    | .errErr _ => bodyTo (lead errBody.toList) c env fr fun e fr => pure (e, fr)
    | _ => afterRes (lead stuck) fun e => pure (e, fr))) k
  | .call (.func name _ worker) args =>
    match panicOf? name with
    | some x => afterRes (lead (throw x)) fun e => k e fr
    | none => after (lead ((callValue c env name worker args).run fr)) fun v fr => bodyTo rest c (env.set i.id i.ty v) fr k
  | .call callee args => after (lead ((callPtr c env callee args).run fr)) fun v fr => bodyTo rest c (env.set i.id i.ty v) fr k
  | .sliceElemVal (.inst j) idx =>
    match c.view j with
    | some items => afterRes (lead (sliceOperand c.func env (.inst j))) fun a =>
      afterRes (lead (indexOperand c.func env idx)) fun n =>
        match itemLayout c.func i.ty a.2 with
        | some _ => afterRes (lead (Zig.index items n)) fun v => bodyTo rest c (env.set i.id i.ty v) fr k
        | none => afterRes (lead stuck) fun e => k e fr
    | none => afterMem (lead (evalMem c.func env ⟨i.id, i.ty, .sliceElemVal (.inst j) idx⟩)) fun v =>
      bodyTo rest c (env.set i.id i.ty v) fr k
  | .br t v => afterRes (lead (operand c.func env v)) fun v => k (.br t v) fr
  | .«repeat» t => k (.rep t) fr
  | .ret v => afterRes (lead (operand c.func env v)) fun v => k (.ret v) fr
  | .unreach => afterRes (lead (throw .illegal)) fun e => k e fr
  | .trap => afterRes (lead (throw .panic)) fun e => k e fr
  | .loop _ | .retLoad _ | .loopSwitchBr .. | .switchDispatch .. =>
    after (lead ((execInst c i rest env).run fr)) k
  | _ => after (lead ((evalStep c.prog.toProgramEnv c.func env i).run fr)) fun v fr => bodyTo rest c (env.set i.id i.ty v) fr k

/-- `try_ofExcept` for the `match` of `execTo`, which is another constant than the one of `execInst`. -/
theorem execTo_ofExcept {α β : Type} (g : α → Value) (e : Except Zig.ErrName α) (ok : Value → β) (err : String → β) (other : β) :
    (match Value.ofExcept g e with | .errOk x => ok x | .errErr n => err n | _ => other) =
      match e with | .error n => err n | .ok x => ok (g x) := try_ofExcept g e ok err other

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

omit [MonadExceptOf Zig.Error M] [LawfulBody M] in
theorem run_execBody (c : Ctx M) (l : List Inst) (env : Env) (fr : Frame) :
    (execBody c l env).run fr = bodyTo (lead l) c env fr fun e fr => pure (e, fr) := (bind_pure _).symm
omit [MonadExceptOf Zig.Error M] [LawfulBody M] in
theorem after_bodyTo {α σ : Type} (l : List Inst) (c : Ctx M) (env : Env) (fr : Frame) (f : Exit → Frame → M (α × σ))
    (k : α → σ → M β) : after (lead (bodyTo l c env fr f)) k = bodyTo l c env fr fun e fr => after (lead (f e fr)) k :=
  after_after ((execBody c l env).run fr) f k

/-- A round of a loop: its body on the frame, and not first without one. -/
theorem run_iteration (c : Ctx M) (body : StateT Frame M α) (fr : Frame) : (iteration c body).run fr =
    if c.prog.ticked c.func.name then afterMem (lead Zig.tick) fun _ => body.run fr else body.run fr := by
  rw [iteration]; split
  · exact run_liftMem_bind ..
  · rfl
omit [LawfulMonad M] [MonadExceptOf Zig.Error M] [LawfulBody M] in
theorem run_execIteration (c : Ctx M) (l : List Inst) (env : Env) (fr : Frame) :
    (execIteration c l env).run fr = (iteration c (execBody c l env)).run fr := rfl
omit [LawfulMonad M] [MonadExceptOf Zig.Error M] [LawfulBody M] in
theorem run_execRound (c : Ctx M) (id : InstId) (cases : Array SwitchCase) (el : Array Inst) (env : Env) (fr : Frame) :
    (execRound c id cases el env).run fr = (iteration c (do
      match (← get).cells id with
      | some x => execSwitch c x cases.toList el env
      | none => liftR stuck)).run fr := rfl

/-- A lifted step at the head of a run, and the rest of the run. -/
theorem after_liftR (x : Result γ) (f : γ → StateT Frame M Exit) (fr : Frame) (k : Exit → Frame → M β) :
    after ((liftR x >>= f).run fr) k = afterRes x fun a => after ((f a).run fr) k := by
  rw [run_liftR_bind]; exact after_afterRes ..

omit [LawfulMonad M] in
theorem after_stuck (fr : Frame) (k : Exit → Frame → M β) :
    after ((liftR stuck : StateT Frame M Exit).run fr) k = afterRes stuck fun e => k e fr := by
  rw [run_liftR, lead, afterRes_stuck, afterRes_stuck, after, LawfulBody.stuck_bind]

omit [LawfulMonad M] in
theorem after_throw (x : Zig.Error) (fr : Frame) (k : Exit → Frame → M β) :
    after ((liftR (throw x) : StateT Frame M Exit).run fr) k = afterRes (throw x) fun e => k e fr := by
  rw [run_liftR, lead, afterRes_throw, afterRes_throw, after, LawfulBody.throw_bind]

theorem after_execInst (c : Ctx M) (i : Inst) (rest : List Inst) (env : Env) (fr : Frame) (k : Exit → Frame → M β) :
    after ((execInst c i rest env).run fr) k = execTo c i rest env fr k := by
  obtain ⟨id, ty, op⟩ := i
  cases op
  case arg j =>
    cases h : c.args[j]? <;> simp only [execInst, execTo, bodyTo, lead, h, after_stuck, afterRes_pure, afterRes_stuck]
  case block b =>
    simp only [execInst, execTo, bodyTo, lead]
    refine (after_run_bind ..).trans (congrArg (after _) (funext fun e => funext fun fr => ?_))
    cases e <;> first | exact after_pure .. | (simp only []; split <;> first | rfl | exact after_pure ..)
  case condBr v t e =>
    simp only [execInst, execTo, bodyTo, lead, after_liftR]
    refine congrArg (afterRes _) (funext fun v => congrArg (afterRes _) (funext fun b => ?_))
    cases b <;> rfl
  case switchBr v cs e => simp only [execInst, execTo, switchTo, lead, after_liftR]
  case alloc =>
    simp only [execInst, execTo, bodyTo, lead]
    split
    · exact congrArg (after · k) (run_modify_bind ..)
    · cases h : allocVal? c.func c.slots ⟨id, ty, .alloc⟩ <;> simp only [after_stuck, afterRes_pure, afterRes_stuck]
  case load p =>
    simp only [execInst, execTo, bodyTo, lead, after_liftR, bind_assoc]
    refine congrArg (afterRes _) (funext fun w => ?_)
    cases w
    case cell j pt path => simp only [bind_assoc, after_liftR, run_get_bind]
    case ref t v => simp only []; split <;> simp only [after_liftR, afterRes_pure, afterRes_stuck]
    all_goals exact after_run_bind ..
  case store p v =>
    simp only [execInst, execTo, bodyTo, lead, after_liftR, bind_assoc]
    refine congrArg (afterRes _) (funext fun w => ?_)
    cases w
    case cell j pt path =>
      simp only [bind_assoc, after_liftR, run_get_bind, run_modify_bind, pure_bind, Env.hold_none]
    case refNew => simp only [bind_assoc, map_eq_pure_bind, pure_bind, after_liftR]
    all_goals simp only [bind_assoc, pure_bind, Env.hold_none]; exact after_run_bind ..
  case call callee args =>
    cases callee
    case func name ty w =>
      cases h : panicOf? name <;> simp only [execInst, execTo, bodyTo, lead, h, after_throw]
      exact after_run_bind ..
    all_goals simp only [execInst, execTo, bodyTo, lead]; exact after_run_bind ..
  case «try» v b =>
    simp only [execInst, execTo, lead, after_liftR]
    refine congrArg (afterRes _) (funext fun x => ?_)
    cases x <;> first | exact congrArg (after · k) (run_execBody ..) | exact congrArg (after · k) (run_liftR ..)
  case tryPtr p b =>
    simp only [execInst, execTo, lead, run_liftMem_bind]
    refine (after_afterMem ..).trans (congrArg (afterMem _) (funext fun x => ?_))
    cases x <;> first | exact congrArg (after · k) (run_execBody ..) | exact congrArg (after · k) (run_liftR ..)
  case sliceElemVal v idx =>
    cases v
    case inst j =>
      cases h : c.view j <;> simp only [execInst, execTo, bodyTo, lead, h]
      · rw [run_liftMem_bind]; exact after_afterMem ..
      · simp only [after_liftR]
        refine congrArg (afterRes _) (funext fun a => congrArg (afterRes _) (funext fun n => ?_))
        cases itemLayout c.func ty a.2 <;> simp only [after_liftR, after_stuck, afterRes_stuck]
    all_goals simp only [execInst, execTo, bodyTo, lead]; exact after_run_bind ..
  case br t v => simp only [execInst, execTo, lead, after_liftR, after_run_pure]
  case ret v => simp only [execInst, execTo, lead, after_liftR, after_run_pure]
  case «repeat» t => simp only [execInst, execTo]; exact after_run_pure ..
  case unreach => simp only [execInst, execTo, lead, after_throw]
  case trap => simp only [execInst, execTo, lead, after_throw]
  all_goals first | rfl | (simp only [execInst, execTo, bodyTo, lead] <;> exact after_run_bind ..)

omit [LawfulMonad M] in
theorem bodyTo_nil (c : Ctx M) (env : Env) (fr : Frame) (k : Exit → Frame → M β) :
    bodyTo [] c env fr k = afterRes (lead stuck) fun e => k e fr := by
  rw [bodyTo, execBody, after_stuck]; rfl
theorem bodyTo_cons (c : Ctx M) (i : Inst) (rest : List Inst) (env : Env) (fr : Frame) (k : Exit → Frame → M β) :
    bodyTo (i :: rest) c env fr k = execTo c i rest env fr k := by
  rw [bodyTo, execBody, after_execInst]
omit [LawfulMonad M] [MonadExceptOf Zig.Error M] [LawfulBody M] in
theorem switchTo_nil (c : Ctx M) (x : Value) (el : Array Inst) (env : Env) (fr : Frame) (k : Exit → Frame → M β) :
    switchTo [] c x el env fr k = bodyTo (lead el.toList) c env fr k := by rw [switchTo, execSwitch]; rfl
theorem switchTo_cons (c : Ctx M) (x : Value) (sc : SwitchCase) (more : List SwitchCase) (el : Array Inst) (env : Env)
    (fr : Frame) (k : Exit → Frame → M β) : switchTo (sc :: more) c x el env fr k =
      afterMem (lead (caseHit c.func env x sc)) fun hit =>
        if hit then bodyTo (lead sc.body.toList) c env fr k else switchTo more c x el env fr k := by
  rw [switchTo, execSwitch, run_liftMem_bind]
  refine (after_afterMem ..).trans (congrArg (afterMem _) (funext fun b => ?_))
  cases b <;> rfl

end

section
variable {m : Type → Type} [Monad m] [∀ α, Lean.Order.CCPO (m α)] [Lean.Order.MonoBind m] {σ α β : Type}

/-! Two sides that start with the same loop. A certificate only asks whether its goal has this form: for another one,
`refine` with the lemma of a loop would unfold the loop, in vain. -/

theorem of_loop {b : StateT σ m α} {a : α → Bool} {s : σ} {k₁ k₂ : α × σ → m β}
    (h : (Zig.loop b a).run s >>= k₁ = (Zig.loop b a).run s >>= k₂) : (Zig.loop b a).run s >>= k₁ = (Zig.loop b a).run s >>= k₂ := h
theorem of_loop_mem {b : StateT σ MemM α} {a : α → Bool} {s : σ} {μ : Zig.Mem} {k₁ k₂ : (α × σ) × Zig.Mem → Result β}
    (h : ((Zig.loop b a).run s).run μ >>= k₁ = ((Zig.loop b a).run s).run μ >>= k₂) :
    ((Zig.loop b a).run s).run μ >>= k₁ = ((Zig.loop b a).run s).run μ >>= k₂ := h

end

open Lean Meta Simp in
/-- `e` with its `match`, if the value that it selects by is known. -/
def knownMatch? (e : Expr) : MetaM (Option Expr) := do
  let .reduced e' ← withReducible (reduceMatcher? e) | return none
  return some e'

/-- `StateT.run x s` with the `match` at the head of `x` reduced: `simp` would visit the arm that it selects without `s`. -/
dsimproc ↓ [air_sem] reduceRun (StateT.run _ _) := fun e => do
  let some x ← knownMatch? e.appFn!.appArg! | return .continue
  return .visit (.app (.app e.appFn!.appFn! x) e.appArg!)

/-- The same in the place of `x` in `after x k`, before `simp` visits `x` without `k`. -/
dsimproc ↓ [air_sem] reduceAfter (after (lead _) _) := fun e => do
  let lead := e.appFn!.appArg!
  let x := lead.appArg!
  let x' ← if x.isAppOfArity ``StateT.run 5 then
      pure ((← knownMatch? x.appFn!.appArg!).map fun y => .app (.app x.appFn!.appFn! y) x.appArg!)
    else knownMatch? x
  let some x' := x' | return .continue
  return .visit (.app (.app e.appFn!.appFn! (.app lead.appFn! x')) e.appArg!)

-- A run of anything that a run goes into, before `simp` visits it without the state.
attribute [air_sem ↓] StateT.run'_eq StateT.run_map run_ite' run_iteration run_execIteration run_execRound
attribute [air_sem ↓] run_bind_after after_run_bind after_run_ite after_lead_ite after_after after_afterMem after_afterRes
attribute [air_sem ↓] allocSlots_bind execBody_bind run_execBody after_bodyTo execTo execTo_ofExcept
attribute [air_sem ↓] slotsTo_nil slotsTo_cons bodyTo_nil bodyTo_cons switchTo_nil switchTo_cons
attribute [air_sem] slotsTo_nil slotsTo_cons bodyTo_nil bodyTo_cons switchTo_nil switchTo_cons lead_eq
attribute [air_sem high] lift_map lift_bind lift_ite map_lift_throw map_lift_stuck after_lift_throw after_lift_stuck
  after_throwMem after_throwConc after_throwRes after_done after_pure after_bind after_map afterMem_pure afterMem_bind afterMem_map afterRes_pure
  afterRes_bind afterRes_map afterRes_throw afterRes_stuck after_ite afterMem_ite afterRes_ite afterMem_lift
attribute [air_sem low] after_eq afterMem_eq afterRes_eq

end Air2Lean.Sem.Cert
