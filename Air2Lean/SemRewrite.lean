import Air2Lean.Sem
import Air2Lean.SemTree

/-!
# Function-body rewrites and the whole program

Canon's rewrites with a preservation theorem (`CanonSem`'s debug-ID erasure, `Renumber`'s
renaming) change only a function's body. This module states once what they share:

* everything `Sem` reads besides the body is the same for `f.withBody b` as for `f`
  (operands, types, layouts, argument checks);
* a body runs the same in two programs with the same step-tick policy for its function
  (`execBody_prog`, `execFunc_prog`): `Sem` reads its program only through the policy;
* the program analyses that fix the policy (`memoryFunctions`, `concFunctions`,
  `callGroups`) read each function only through its name, its globals and types, and its
  local memory, sync, shared-step, task and callee facts (`tickPolicy_map`);
* a whole-program lift (`run_map`, `runOn_map`, `runConc_map`): rewriting every function of a program by a
  rewrite that preserves each function's execution and the program's policies preserves the
  program's semantics.

These are compiler-correctness equalities about `Sem`, not program judgments or premises.
-/

namespace Air2Lean.Sem

open Zig

/-! ## A function with another body -/

/-- `copyAlloc` with its counted tests written out. -/
theorem copyAlloc_eq (f : Func) (a : InstId) (pt : TyId) :
    copyAlloc f a pt = (f.plainPtr pt && cntBody (fun i => copyStore a i.op) f.body.toList == 1 &&
      cntBody (fun i => !copyUse f a pt i) f.body.toList == 0 &&
      cntBody (fun i => copyCast a i.op && !onlyUses readUses f (f.types.size + 1) i.id i.ty)
        f.body.toList == 0) := rfl

/-- `f` with the body `b`, everything else unchanged but, if the body has other instruction IDs, the
values carried as bytes (`Func.raw`), which `Sem` does not read. -/
def _root_.Air2Lean.Func.withBody (f : Func) (b : Array Inst) (raw : RawValues := f.raw) : Func :=
  { f with body := b, raw }

variable {M : Type → Type} {Tgt : Type}

section WithBody
variable (f : Func) (b : Array Inst) {raw : RawValues}

theorem operand_withBody (env : Env) (v : Val) : operand (f.withBody b raw) env v = operand f env v := rfl

theorem cellVal_withBody (env : Env) (v : Val) : cellVal (f.withBody b raw) env v = cellVal f env v := rfl

theorem refStore_withBody (env : Env) (p v : Val) :
    refStore (f.withBody b raw) env p v = refStore f env p v := rfl

theorem errUnionOperand_withBody (env : Env) (v : Val) :
    errUnionOperand (f.withBody b raw) env v = errUnionOperand f env v := rfl

theorem sliceOperand_withBody (env : Env) (v : Val) :
    sliceOperand (f.withBody b raw) env v = sliceOperand f env v := rfl

theorem indexOperand_withBody (env : Env) (v : Val) :
    indexOperand (f.withBody b raw) env v = indexOperand f env v := rfl

theorem itemLayout_withBody (t : TyId) (a : Nat) : itemLayout (f.withBody b raw) t a = itemLayout f t a := rfl

theorem tyOf_withBody (t : TyId) : tyOf (f.withBody b raw) t = tyOf f t := rfl

theorem pointee_withBody (t : TyId) : pointee? (f.withBody b raw) t = pointee? f t := rfl

theorem cellWrite_withBody : cellWrite (f.withBody b raw) = cellWrite f := by
  have h : Value.setPart (f.withBody b raw) = Value.setPart f := by
    funext w p
    induction p with
    | nil => rfl
    | cons k p ih => funext t v; simp only [Value.setPart, ih]; rfl
  funext t c x p
  cases p <;> simp only [cellWrite, h, pointee_withBody]

theorem cellField_withBody : cellField? (f.withBody b raw) = cellField? f := rfl

theorem partStep_withBody (u : Uses) : partStep u (f.withBody b raw) = partStep u f := rfl

theorem readStep_withBody : readStep (f.withBody b raw) = readStep f := rfl

/-- An address has only the uses that `u` admits in `f` with the body `b` exactly when it has in `f`, if the
tests of its uses count alike, each under the hypothesis that the uses of the addresses made from it agree. `U`: the
uses that `u` leads to (`Uses.reads`). -/
theorem onlyUses_congr {U : Uses → Prop} (hU : ∀ u, U u → U u.reads)
    (h : ∀ u, U u → ∀ n, (∀ a t, onlyUses u (f.withBody b raw) n a t = onlyUses u f n a t) →
      (∀ a t, onlyUses u.reads (f.withBody b raw) n a t = onlyUses u.reads f n a t) → ∀ a t,
      cntBody (notUse u (f.withBody b raw) n a t) b.toList = cntBody (notUse u f n a t) f.body.toList)
    (u : Uses) (hu : U u) : ∀ n a t, onlyUses u (f.withBody b raw) n a t = onlyUses u f n a t
  | 0, _, _ => by simp only [onlyUses]
  | n + 1, a, t => by
    have := h u hu n (onlyUses_congr hU h u hu n) (onlyUses_congr hU h u.reads (hU u hu) n) a t
    simp only [onlyUses]
    exact congrArg (· == 0) this

theorem layoutOf_withBody : layoutOf (f.withBody b raw) = layoutOf f := rfl

theorem ptrAlignOf_withBody (t : TyId) : ptrAlignOf (f.withBody b raw) t = ptrAlignOf f t := rfl

/-- An `alloc` that has the same class with the body `b` binds the same address in the same frame. -/
theorem allocVal?_withBody (c : Ctx M) {i : Inst}
    (h : copyAlloc (c.func.withBody b raw) i.id i.ty = copyAlloc c.func i.id i.ty) :
    allocVal? (c.func.withBody b raw) c.slots i = allocVal? c.func c.slots i := by
  simp only [allocVal?, h]

/-- An `alloc` that has the same class with the body `b` has the same stack block. -/
theorem slotOf_withBody {i : Inst} (hr : regAlloc (f.withBody b raw) i.id i.ty = regAlloc f i.id i.ty)
    (h : copyAlloc (f.withBody b raw) i.id i.ty = copyAlloc f i.id i.ty) :
    slotOf (f.withBody b raw) i = slotOf f i := by
  simp only [slotOf, hr, h, pointee_withBody, layoutOf_withBody, ptrAlignOf_withBody]

theorem selectorOf_withBody (env : Env) (v : Val) :
    selectorOf (f.withBody b raw) env v = selectorOf f env v := rfl

theorem caseHit_withBody (env : Env) (x : Value) (sc : SwitchCase) :
    caseHit (f.withBody b raw) env x sc = caseHit f env x sc := rfl

theorem evalMem_withBody (env : Env) (i : Inst) : evalMem (f.withBody b raw) env i = evalMem f env i := by
  obtain ⟨id, ty, op⟩ := i
  cases op <;> rfl

theorem asmWrites_withBody [Monad M] [BodyMonad M Tgt] : ∀ l : List (Option AsmCell × Value),
    (asmWrites (f.withBody b raw) l : StateT Frame M Unit) = asmWrites f l
  | [] => rfl
  | (none, _) :: l => asmWrites_withBody l
  | (some _, _) :: l => by simp only [asmWrites, cellWrite_withBody, asmWrites_withBody l]

theorem evalAsm_withBody (run : AsmRun) (env : Env) (cells : InstId → Option Value) (i : Inst) :
    evalAsm run (f.withBody b raw) env cells i = evalAsm run f env cells i := by
  obtain ⟨id, ty, op⟩ := i
  cases op <;> rfl

theorem asmStep_withBody [Monad M] [BodyMonad M Tgt] (run : AsmRun) (env : Env) (i : Inst) :
    (asmStep run (f.withBody b raw) env i : StateT Frame M Value) = asmStep run f env i := by
  have hc : asmCells (f.withBody b raw) env i.op = asmCells f env i.op := by cases i.op <;> rfl
  have hs : spinHint (f.withBody b raw) i = spinHint f i := rfl
  simp only [asmStep, hs, hc, evalAsm_withBody, asmWrites_withBody]

theorem envStep?_withBody (w : ProgramEnv) (env : Env) (i : Inst) :
    envStep? w (f.withBody b raw) env i = envStep? w f env i := by
  obtain ⟨id, ty, op⟩ := i
  cases op <;> rfl

theorem evalOn_withBody (w : ProgramEnv) (env : Env) (i : Inst) :
    evalOn w (f.withBody b raw) env i = evalOn w f env i := by
  rw [evalOn, evalOn, envStep?_withBody, evalMem_withBody]

theorem onEnv_withBody [Monad M] [BodyMonad M Tgt] (w : ProgramEnv) (env : Env) (i : Inst)
    (other : StateT Frame M Value) : onEnv w (f.withBody b raw) env i other = onEnv w f env i other := by
  rw [onEnv, onEnv, envStep?_withBody]

theorem evalStep_withBody [Monad M] [BodyMonad M Tgt] (w : ProgramEnv) (env : Env) (i : Inst) :
    (evalStep w (f.withBody b raw) env i : StateT Frame M Value) = evalStep w f env i := by
  have ha : (evalAtomic (f.withBody b raw) env i : Zig.CM Tgt Frame Value) = evalAtomic f env i := by
    obtain ⟨id, ty, op⟩ := i
    cases op <;> rfl
  simp only [evalStep, ha, onEnv_withBody, asmStep_withBody, evalMem_withBody]

theorem retLoadVal_withBody [Monad M] [BodyMonad M Tgt] (env : Env) (id : InstId) (p : Val) :
    (retLoadVal (f.withBody b raw) env id p : StateT Frame M Value) = retLoadVal f env id p := rfl

theorem valOkIn_withBody (n : Nat) (t : TyId) (v : Value) :
    valOkIn (f.withBody b raw) n t v = valOkIn f n t v := by
  induction n generalizing t v with
  | zero => rfl
  | succ n ih =>
    simp only [Func.withBody] at ih
    simp only [valOkIn, Func.withBody]
    split <;> (try rw [ih]) <;> (try simp only [ih]) <;> rfl

theorem argsOk_withBody (ts : List TyId) (args : List Value) :
    argsOk (f.withBody b raw) ts args = argsOk f ts args := by
  induction ts generalizing args with
  | nil => cases args <;> rfl
  | cons t ts ih =>
    cases args with
    | nil => rfl
    | cons v vs => simp only [argsOk, valOkIn_withBody, ih]; rfl

theorem iteration_withBody [Monad M] [BodyMonad M Tgt] (c : Ctx M) {α : Type} (body : StateT Frame M α) :
    iteration { c with func := c.func.withBody b raw } body = iteration c body := rfl

theorem callPtr_withBody [Monad M] [BodyMonad M Tgt] (c : Ctx M) (env : Env) (callee : Val)
    (args : Array Val) :
    (callPtr { c with func := c.func.withBody b raw } env callee args : StateT Frame M Value) =
      callPtr c env callee args := rfl

/-- By cases, so that `rfl` compares one row and not the table. -/
theorem evalOs_withBody [Monad M] [BodyMonad M Tgt] (w : ProgramEnv) (env : Env) (fn : OsFn) (args : List Val) :
    (evalOs w (f.withBody b raw) env fn args : StateT Frame M Value) = evalOs w f env fn args := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨e, _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩⟩⟩⟩⟩ <;> cases fn <;> rfl

theorem callValue_withBody [Monad M] [BodyMonad M Tgt] (c : Ctx M) (env : Env) (name : String)
    (worker : Option String) (args : Array Val) :
    (callValue { c with func := c.func.withBody b raw } env name worker args : StateT Frame M Value) =
      callValue c env name worker args := by
  unfold callValue
  simp only [evalOs_withBody]
  rfl

end WithBody

/-! ## Switches and direct calls read the environment only through their operands -/

section Calls

/-- `u` under `E₁` is the operand `v` under `E₂`: the same value and type. -/
def SameVal (f : Func) (E₁ E₂ : Env) (u v : Val) : Prop :=
  operand f E₁ u = operand f E₂ v ∧ operandTy E₁ u = operandTy E₂ v

theorem mapM_map_congr {α β γ : Type} {m : Type → Type} [Monad m] [LawfulMonad m] (g : α → β)
    (F : β → m γ) (G : α → m γ) : ∀ l : List α, (∀ a ∈ l, F (g a) = G a) → (l.map g).mapM F = l.mapM G
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.map_cons, List.mapM_cons, h a (by simp),
      mapM_map_congr g F G l fun b hb => h b (by simp [hb])]

theorem selectorOf_congr {f : Func} {E₁ E₂ : Env} {u v : Val} (h : SameVal f E₁ E₂ u v) :
    selectorOf f E₁ u = selectorOf f E₂ v := by
  simp only [selectorOf, h.1]

theorem itemEq_congr {f : Func} {E₁ E₂ : Env} {u v : Val} (h : SameVal f E₁ E₂ u v) (x : Value) :
    itemEq f E₁ x u = itemEq f E₂ x v := by
  simp only [itemEq, h.1, h.2]

theorem isEmpty_map_array {α β : Type} (g : α → β) (xs : Array α) : (xs.map g).isEmpty = xs.isEmpty := by
  simp only [Array.isEmpty, Array.size_map]

/-- A case reads the environment only through its items and the ends of its ranges. -/
theorem caseHit_congr {f : Func} {E₁ E₂ : Env} (g : Val → Val) (x : Value) (sc : SwitchCase)
    (b : Array Inst) (hi : ∀ v ∈ sc.items.toList, SameVal f E₁ E₂ (g v) v)
    (hr : ∀ r ∈ sc.ranges.toList, SameVal f E₁ E₂ (g r.1) r.1 ∧ SameVal f E₁ E₂ (g r.2) r.2) :
    caseHit f E₁ x { items := sc.items.map g, ranges := sc.ranges.map fun (l, h) => (g l, g h), body := b } =
      caseHit f E₂ x sc := by
  cases x
  case int s w x =>
    simp only [caseHit, Array.toList_map]
    rw [mapM_map_congr _ _ (fun it => do pure (x == (← (← operand f E₂ it).asInt w))) _
        fun it hit => by simp only [(hi it hit).1],
      mapM_map_congr _ _ (fun (lo, hi) => do
        let l ← (← operand f E₂ lo).asInt w
        let h ← (← operand f E₂ hi).asInt w
        pure (Zig.le s l x && Zig.le s x h)) _
        fun ⟨lo, hi⟩ hm => by simp only [(hr _ hm).1.1, (hr _ hm).2.1]]
  case ptr p =>
    simp only [caseHit, Array.toList_map, isEmpty_map_array]
    rw [mapM_map_congr _ _ (fun it => do
      Zig.ptrEqAddr p (← StateT.lift (do (← operand f E₂ it).asPtr))) _
      fun it hit => by simp only [(hi it hit).1]]
  all_goals
    simp only [caseHit, Array.toList_map, isEmpty_map_array]
    rw [mapM_map_congr _ _ (itemEq f E₂ _) _ fun it hit => itemEq_congr (hi it hit) _]

theorem mapM_same {f : Func} {E₁ E₂ : Env} (g : Val → Val) (l : List Val)
    (h : ∀ v ∈ l, SameVal f E₁ E₂ (g v) v) : (l.map g).mapM (operand f E₁) = l.mapM (operand f E₂) :=
  mapM_map_congr g _ _ l fun v hv => (h v hv).1

/-- A bound concurrent call runs its row on the values of its operands. -/
theorem evalBound_congr (T : SpawnTargets Tgt) {f : Func} {E₁ E₂ : Env} (fn : ThreadFn)
    (worker : Option String) (g : Val → Val) (l : List Val) (h : ∀ v ∈ l, SameVal f E₁ E₂ (g v) v) :
    evalBound T f E₁ fn worker (l.map g) = evalBound T f E₂ fn worker l := by
  unfold SameVal at h
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨e, l⟩⟩⟩⟩ <;>
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at h <;>
    cases fn <;> simp only [List.map_cons, List.map_nil, evalBound, packedOperand, h]

/-- A call of an OS row runs it on the values of its operands. -/
theorem evalOs_congr [Monad M] [BodyMonad M Tgt] (w : ProgramEnv) {f : Func} {E₁ E₂ : Env} (fn : OsFn) (g : Val → Val) (l : List Val)
    (h : ∀ v ∈ l, SameVal f E₁ E₂ (g v) v) :
    (evalOs w f E₁ fn (l.map g) : StateT Frame M Value) = evalOs w f E₂ fn l := by
  unfold SameVal at h
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨e, _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at h <;>
    cases fn <;> simp only [List.map_cons, List.map_nil, evalOs, bits32, packedOperand, h]

/-- A direct call reads the environment only through its operands. -/
theorem callValue_congr [Monad M] [BodyMonad M Tgt] (c : Ctx M) {E₁ E₂ : Env} (name : String)
    (worker : Option String) (g : Val → Val) (args : Array Val)
    (h : ∀ v ∈ args.toList, SameVal c.func E₁ E₂ (g v) v) :
    (callValue c E₁ name worker (args.map g) : StateT Frame M Value) = callValue c E₂ name worker args := by
  obtain ⟨l⟩ := args
  simp only [List.map_toArray] at h ⊢
  unfold callValue
  cases hb : boundFn? c.func name with
  | none => simp only [mapM_same g l h]
  | some row =>
    cases row with
    | os fn => exact evalOs_congr _ fn g l h
    | thread fn =>
      by_cases hg : callsBack fn = true
      · cases fn <;> first
          | (cases hg; done)
          | (rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨e, l⟩⟩⟩⟩ <;>
              first
              | (simp only [SameVal, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
                  and_true] at h
                 simp only [List.map_cons, List.map_nil, h]
                 done)
              | exact congrArg liftC (evalBound_congr _ _ _ g _ h))
      · cases fn <;> first
          | exact absurd rfl hg
          | exact congrArg liftC (evalBound_congr _ _ _ g l h)

/-- A call through a pointer reads the environment only through its callee and operands. -/
theorem callPtr_congr [Monad M] [BodyMonad M Tgt] (c : Ctx M) {E₁ E₂ : Env} (g : Val → Val) (callee : Val)
    (args : Array Val) (hc : SameVal c.func E₁ E₂ (g callee) callee)
    (h : ∀ v ∈ args.toList, SameVal c.func E₁ E₂ (g v) v) :
    (callPtr c E₁ (g callee) (args.map g) : StateT Frame M Value) = callPtr c E₂ callee args := by
  simp only [callPtr, hc.1, hc.2, Array.toList_map, mapM_same g _ h]

/-- `execInst`'s arm of a call through a function pointer. -/
theorem execInst_call [Monad M] [∀ α, Lean.Order.CCPO (M α)] [Lean.Order.MonoBind M] [BodyMonad M Tgt]
    {c : Ctx M} {id : InstId} {ty : TyId} {callee : Val} {args : Array Val} {rest : List Inst} {env : Env}
    (h : ∀ n r s, callee ≠ .func n r s) :
    execInst c ⟨id, ty, .call callee args⟩ rest env =
      callPtr c env callee args >>= fun v => execBody c rest (env.set id ty v) := by
  cases callee <;> first | exact (h _ _ _ rfl).elim | rw [execInst] <;> simp

end Calls

/-! ## The program enters a body only through its tick policy and its function table -/

section Prog
variable [Monad M] [∀ α, Lean.Order.CCPO (M α)] [Lean.Order.MonoBind M] [BodyMonad M Tgt]

omit [∀ α, Lean.Order.CCPO (M α)] [Lean.Order.MonoBind M] in
theorem iteration_prog (c : Ctx M) (q : Prog) (h : q.ticked c.func.name = c.prog.ticked c.func.name)
    {α : Type} (body : StateT Frame M α) : iteration { c with prog := q } body = iteration c body := by
  simp only [iteration, h]

omit [∀ α, Lean.Order.CCPO (M α)] [Lean.Order.MonoBind M] in
theorem callPtr_prog (c : Ctx M) (q : Prog) (h : q.fnLookup = c.prog.fnLookup) (env : Env) (callee : Val)
    (args : Array Val) : (callPtr { c with prog := q } env callee args : StateT Frame M Value) =
      callPtr c env callee args := by
  have h₁ : q.fnTable = c.prog.fnTable := congrArg Prod.fst h
  have h₂ : q.isOpen = c.prog.isOpen := congrArg (·.2.1) h
  simp only [callPtr, Program.fnAt, h₁, h₂]
  rfl

omit [∀ α, Lean.Order.CCPO (M α)] [Lean.Order.MonoBind M] in
theorem callValue_prog (c : Ctx M) (q : Prog) (h : q.toProgramEnv = c.prog.toProgramEnv) (env : Env) (name : String)
    (worker : Option String) (args : Array Val) :
    (callValue { c with prog := q } env name worker args : StateT Frame M Value) = callValue c env name worker args := by
  unfold callValue
  simp only [h]
  rfl

/-- A body runs the same in every program with the same loop-tick policy for its function, the same
functions behind the function pointers and the same environment. -/
theorem execBody_prog (c : Ctx M) (q : Prog) (h : q.ticked c.func.name = c.prog.ticked c.func.name)
    (hfn : q.fnLookup = c.prog.fnLookup) :
    ∀ l env, execBody { c with prog := q } l env = execBody c l env := by
  apply execBody.induct c
    (motive2 := fun i rest env => execInst { c with prog := q } i rest env = execInst c i rest env)
    (motive4 := fun x cs el env =>
      execSwitch { c with prog := q } x cs el env = execSwitch c x cs el env)
    (motive5 := fun id body env => execLoop { c with prog := q } id body env = execLoop c id body env)
    (motive3 := fun id cs el env =>
      execDispatch { c with prog := q } id cs el env = execDispatch c id cs el env)
  case case1 => intros; simp only [execBody]
  case case2 =>
    intro i rest env ih
    simp only [execBody]
    exact ih
  case case33 =>
    intro x el env ih
    simpa only [execSwitch] using ih
  case case34 =>
    intro x sc more el env ihb ihm
    simp only [execSwitch, ihb, ihm]
  case case35 =>
    intro id body env ih
    simp only [execLoop, iteration_prog c q h, ih]
  case case32 =>
    intro id cs el env ih
    simp only [execDispatch, iteration_prog c q h, ih]
  all_goals
    intro i
    obtain ⟨id, ty, op⟩ := i
    intro rest env
    intros
    simp only at *
    subst_vars
    have henv : q.toProgramEnv = c.prog.toProgramEnv := congrArg (·.2.2) hfn
    simp_all only [execInst, callPtr_prog c q hfn, callValue_prog c q henv, ite_true, ite_false, Bool.false_eq_true]
    try rfl

/-- A function runs the same in every program with the same tick policy for it and the same functions
behind the function pointers. -/
theorem execFunc_prog (p q : Prog) (o : Oracle M) (f : Func) (args : List Value)
    (h : q.tickPolicy f.name = p.tickPolicy f.name) (hfn : q.fnLookup = p.fnLookup) : execFunc q o f args = execFunc p o f args := by
  have hl : q.ticked f.name = p.ticked f.name := congrArg TickPolicy.loop h
  have he : q.entryTicked f.name = p.entryTicked f.name := congrArg TickPolicy.entry h
  have hf : q.framed f.name = p.framed f.name := congrArg TickPolicy.frame h
  have hb := fun slots => execBody_prog ⟨p, f, args, o, fun _ => none, slots⟩ q hl hfn f.body.toList (fun _ => none)
  simp only at hb
  simp only [execFunc, he, hf, hb]

end Prog

/-! ## The program analyses read each function through its local facts -/

section Analyses
variable (g : Func → Func) (funcs : Array Func)

theorem fnRefs_map (hglobals : ∀ f, (g f).globals = f.globals) (htypes : ∀ f, (g f).types = f.types)
    (habi : ∀ f, (g f).abiCalls = f.abiCalls) :
    fnRefs (funcs.map g) = fnRefs funcs := by
  simp only [fnRefs, Array.foldl_map, hglobals, htypes, habi]

variable (hname : ∀ f, (g f).name = f.name)
  (hrefs : fnRefs (funcs.map g) = fnRefs funcs)
  (hcallees : ∀ f refs, (g f).callees refs = f.callees refs)
include hname hrefs hcallees

theorem memoryFunctions_map (hmem : ∀ f, (g f).usesMemoryLocally = f.usesMemoryLocally)
    (ext : Array String) : memoryFunctions (funcs.map g) ext = memoryFunctions funcs ext := by
  simp only [memoryFunctions, hrefs, Array.filterMap_map, Function.comp_def]
  simp only [hname, hmem, hcallees, Array.size_map]

theorem concFunctions_map (hsync : ∀ f, (g f).syncLocally = f.syncLocally)
    (hopen : ∀ f, (g f).hasOpenCall = f.hasOpenCall)
    (hshared : ∀ f, (g f).sharedLocally = f.sharedLocally) (htasks : ∀ f, (g f).tasks = f.tasks)
    (models : Array String) :
    concFunctions (funcs.map g) models = concFunctions funcs models := by
  have hclosure : ∀ refs n conc reached,
      concClosure (funcs.map g) models refs n conc reached =
        concClosure funcs models refs n conc reached := by
    intro refs n
    induction n with
    | zero => intros; rfl
    | succ n ih =>
      intro conc reached
      simp only [concClosure, Array.filterMap_map, Array.flatMap_map, Function.comp_def, Func.runs,
        ih]
      simp only [hname, hopen, hshared, hcallees]
      rfl
  simp only [concFunctions, hrefs, hclosure, Array.filterMap_map, Array.flatMap_map,
    Function.comp_def]
  simp only [hname, hsync, htasks, Array.size_map]

omit hcallees in
theorem callGroups_map (hcalleesOf : ∀ names refs f, calleesOf names refs (g f) = calleesOf names refs f) :
    callGroups (funcs.map g) =
      (callGroups funcs).map fun (members, recursive) => (members.map g, recursive) := by
  have hnames : (funcs.map g).map (·.name) = funcs.map (·.name) := by
    simp only [Array.map_map, Function.comp_def, hname]
  simp only [callGroups, hnames, hrefs, Graph.callGroupsBy_map, hname, hcalleesOf]

end Analyses

theorem recursiveIn_map (g : Func → Func) (hname : ∀ f, (g f).name = f.name)
    (groups : Array (Array Func × Bool)) (name : String) :
    recursiveIn (groups.map fun (members, recursive) => (members.map g, recursive)) name =
      recursiveIn groups name := by
  simp only [recursiveIn, Array.any_map, Function.comp_def, hname]

/-- **The tick policies of a rewritten program** are the original ones when the rewrite keeps
every function's name, globals, types, C-ABI conversions and local memory, sync, shared-step, task
and callee facts. -/
theorem tickPolicy_map (p q : Prog) (g : Func → Func) (hq : q.funcs = p.funcs.map g)
    (hm : q.models = p.models) (hname : ∀ f, (g f).name = f.name)
    (hglobals : ∀ f, (g f).globals = f.globals) (htypes : ∀ f, (g f).types = f.types)
    (habi : ∀ f, (g f).abiCalls = f.abiCalls)
    (hmem : ∀ f, (g f).usesMemoryLocally = f.usesMemoryLocally)
    (hsync : ∀ f, (g f).syncLocally = f.syncLocally)
    (hopen : ∀ f, (g f).hasOpenCall = f.hasOpenCall)
    (hshared : ∀ f, (g f).sharedLocally = f.sharedLocally) (htasks : ∀ f, (g f).tasks = f.tasks)
    (hcallees : ∀ f refs, (g f).callees refs = f.callees refs)
    (hcalleesOf : ∀ names refs f, calleesOf names refs (g f) = calleesOf names refs f)
    (name : String) : q.tickPolicy name = p.tickPolicy name := by
  have hrefs := fnRefs_map g p.funcs hglobals htypes habi
  simp only [Program.tickPolicy, Program.ticked, Program.entryTicked, Program.framed, Program.recursive,
    Program.usesMemory, Program.concurrent, Program.memFuncs, Program.concFuncs, Program.modelNames,
    Program.groups,
    hq, hm, memoryFunctions_map g p.funcs hname hrefs hcallees hmem,
    concFunctions_map g p.funcs hname hrefs hcallees hsync hopen hshared htasks,
    callGroups_map g p.funcs hname hrefs hcalleesOf, recursiveIn_map g hname]

/-! ## The whole-program lift -/

theorem lookup_map (p q : Prog) (g : Func → Func) (hq : q.funcs = p.funcs.map g)
    (hname : ∀ f, (g f).name = f.name) (name : String) :
    q.lookup name = (p.lookup name).map g := by
  simp only [Program.lookup, hq, Array.find?_map, Function.comp_def, hname]

/-- Two programs have the same registry models with the same answers. -/
structure SameModels (p q : Prog) [Models p] [Models q] : Prop where
  isModel : ∀ name, q.isModel name = p.isModel name
  modelCall : ∀ name args, modelCall q name args = modelCall p name args

/-- A rewrite of the functions that keeps the names and the types of the calls (`hret`: the type table is
the original one) keeps the registry's models, if both programs have the same oracle. -/
theorem SameModels.of_map (p q : Prog) [Models p] [Models q] (g : Func → Func) (hq : q.funcs = p.funcs.map g)
    (hname : ∀ f, (g f).name = f.name) (hm : q.models = p.models) (hext : Models.ext q = Models.ext p)
    (hret : ∀ name v, modelValue q name v = modelValue p name v) : SameModels p q := by
  have hi (name) : q.isModel name = p.isModel name := by
    simp only [Program.isModel, Program.modelNames, hm, lookup_map p q g hq hname, Option.isNone_map]
  exact ⟨hi, fun name args => by simp only [Sem.modelCall, hi, hext, hret]⟩

open Lean.Order in
/-- **A whole-program rewrite preserves the program's semantics** when it keeps the names, the registry
models, the tick policies and the function table, and preserves each function's execution under both
programs' own oracles. -/
theorem run_map (p q : Prog) [Models p] [Models q] (g : Func → Func) (hq : q.funcs = p.funcs.map g)
    (hname : ∀ f, (g f).name = f.name) (hmod : SameModels p q)
    (hpol : ∀ name, q.tickPolicy name = p.tickPolicy name) (hfn : q.fnLookup = p.fnLookup)
    (hexec : ∀ o, (o = run p ∨ o = run q) → ∀ f args, execFunc q o (g f) args = execFunc q o f args) :
    run q = run p := by
  apply PartialOrder.rel_antisymm
  · refine run_le_of_fixpoint q (run p) (fun name f' args hf' _ => ?_) fun name args h => rel_of_eq ?_
    · rw [lookup_map p q g hq hname] at hf'
      obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp hf'
      rw [hexec _ (.inl rfl), execFunc_prog p q _ f args (hpol _) hfn, run_of_lookup hf]
    · rw [run_of_model (hmod.isModel name ▸ h), hmod.modelCall]
  · refine run_le_of_fixpoint p (run q) (fun name f args hf _ => ?_) fun name args h => rel_of_eq ?_
    · have hgf : q.lookup name = some (g f) := by rw [lookup_map p q g hq hname, hf]; rfl
      rw [run_of_lookup hgf, hexec _ (.inr rfl), execFunc_prog p q _ f args (hpol _) hfn]
    · rw [run_of_model ((hmod.isModel name).trans h), hmod.modelCall]

open Lean.Order in
/-- `run_map` for a certified subprogram's semantics. -/
theorem runOn_map (p q : Prog) [Models p] [Models q] (names : List String) (g : Func → Func)
    (hq : q.funcs = p.funcs.map g) (hname : ∀ f, (g f).name = f.name) (hmod : SameModels p q)
    (hpol : ∀ name, q.tickPolicy name = p.tickPolicy name) (hfn : q.fnLookup = p.fnLookup)
    (hexec : ∀ o, (o = runOn p names ∨ o = runOn q names) → ∀ f args,
      execFunc q o (g f) args = execFunc q o f args) :
    runOn q names = runOn p names := by
  apply PartialOrder.rel_antisymm
  · refine runOn_le_of_fixpoint q names (runOn p names) (fun name f' args hn hf' _ => ?_) fun name args h => rel_of_eq ?_
    · rw [lookup_map p q g hq hname] at hf'
      obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp hf'
      rw [hexec _ (.inl rfl), execFunc_prog p q _ f args (hpol _) hfn, runOn_of_lookup hn hf]
    · rw [runOn_of_model (hmod.isModel name ▸ h), hmod.modelCall]
  · refine runOn_le_of_fixpoint p names (runOn q names) (fun name f args hn hf _ => ?_) fun name args h => rel_of_eq ?_
    · have hgf : q.lookup name = some (g f) := by rw [lookup_map p q g hq hname, hf]; rfl
      rw [runOn_of_lookup hn hgf, hexec _ (.inr rfl), execFunc_prog p q _ f args (hpol _) hfn]
    · rw [runOn_of_model ((hmod.isModel name).trans h), hmod.modelCall]

open Lean.Order in
/-- `runOn_map` with concurrent functions: the rewrite also preserves the semantics of the functions in
`conc`, for every scheduler and every memory at each sync op. -/
theorem runConc_map (Tgt : Type) [SpawnTargets Tgt] (p q : Prog) [Models p] [Models q] [Environment Tgt p]
    [Environment Tgt q]
    (names conc : List String) (g : Func → Func)
    (hq : q.funcs = p.funcs.map g) (hname : ∀ f, (g f).name = f.name) (hmod : SameModels p q)
    (hpol : ∀ name, q.tickPolicy name = p.tickPolicy name)
    (hfn : q.fnLookup = p.fnLookup) (hopen : openCall Tgt q = openCall Tgt p) (hon : runOn q names = runOn p names)
    (hexec : ∀ o, (o = runConc Tgt p names conc ∨ o = runConc Tgt q names conc) → ∀ f args,
      execFunc q o (g f) args = execFunc q o f args) :
    runConc Tgt q names conc = runConc Tgt p names conc := by
  have ho : q.isOpen = p.isOpen := congrArg (·.2.1) hfn
  apply PartialOrder.rel_antisymm
  · refine runConc_le_of_fixpoint q names conc _ (runOn p names) (hon ▸ PartialOrder.rel_refl) ?_
      fun name args => by rw [hmod.isModel, ho, hopen]; exact runConc_lifts p names conc name args
    intro name f' args hn hf' _
    rw [lookup_map p q g hq hname] at hf'
    obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp hf'
    rw [hexec _ (.inl rfl), execFunc_prog p q _ f args (hpol _) hfn, runConc_of_lookup hn hf]
  · refine runConc_le_of_fixpoint p names conc _ (runOn q names) (hon ▸ PartialOrder.rel_refl) ?_
      fun name args => by rw [← hmod.isModel, ← ho, ← hopen]; exact runConc_lifts q names conc name args
    intro name f args hn hf _
    have hgf : q.lookup name = some (g f) := by rw [lookup_map p q g hq hname, hf]; rfl
    rw [runConc_of_lookup hn hgf, hexec _ (.inr rfl), execFunc_prog p q _ f args (hpol _) hfn]

/-- **A relation of the bodies is a relation of the functions**: `f` and `f` with the body `b`, which
have the same stack blocks, and whose bodies run in the relation `r` from the empty frame and
environment at every placement of the blocks. The argument check, the entry
tick, the frame's charge and the frees at the return read nothing of the body. -/
theorem execFunc_of_body [Monad M] [LawfulMonad M] [∀ α, Lean.Order.CCPO (M α)] [Lean.Order.MonoBind M]
    [MonadExceptOf Zig.Error M] [BodyMonad M Tgt] [LawfulBody M] {r : Rel} (prog : Prog) (o : Oracle M)
    (f : Func) (b : Array Inst) (args : List Value)
    (hslots : slotsOf (f.withBody b) = slotsOf f)
    (hs : ∀ slots, RlM r
      ((execBody ⟨prog, f, args, o, fun _ => none, slots⟩ f.body.toList (fun _ => none)).run {})
      ((execBody ⟨prog, f.withBody b, args, o, fun _ => none, slots⟩ b.toList (fun _ => none)).run {})) :
    RlM r (execFunc prog o f args) (execFunc prog o (f.withBody b) args) := by
  simp only [execFunc, hslots, argsOk_withBody, show (f.withBody b).params = f.params from rfl,
    show (f.withBody b).name = f.name from rfl, show (f.withBody b).body = b from rfl]
  by_cases h : argsOk f f.params.toList args = true
  · simp only [h, ↓reduceIte]
    have hk := RlM.bind_right (x := (allocSlots (slotsOf f) : M _)) fun slots =>
      RlM.bind (hs slots) fun (p : Exit × Frame) => RlM.refl (do
      slots.reverse.forM fun s => BodyMonad.mem (Zig.free s.2)
      if prog.framed f.name then BodyMonad.mem Zig.leaveFrame
      match p.1 with
      | .ret v => pure v
      | _ => BodyMonad.mem (StateT.lift stuck) : M Value)
    by_cases ht : prog.entryTicked f.name = true <;> by_cases hf : prog.framed f.name = true <;>
      simp only [ht, hf, Bool.false_eq_true, ↓reduceIte] at hk ⊢ <;>
      first
        | exact hk
        | exact RlM.bind_right fun _ => hk
        | exact RlM.bind_right fun _ => RlM.bind_right fun _ => hk
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact RlM.refl _

end Air2Lean.Sem
