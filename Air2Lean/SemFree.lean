import Air2Lean.Renumber

/-!
# A body that does not name an instruction runs the same without its binding

A rewrite that drops an instruction whose value nothing reads leaves the environment of the run
after it without that instruction's binding. This module states once that the binding does not
matter: if no operand of a body names `x` (`freeBody`), the body runs the same in two
environments that agree off `x` (`execBody_off`), for every context, frame and memory. It is an
equality of `Sem.execBody`.

`freeBody` is decidable. Only an instruction reference names `x` (`freeVal`): `Sem.operand`
evaluates every constant, a composite one included, without the environment. `Sem.clearOf`, the test
of the classes of locals, also refuses a constant with a reference to `x` in it. The two agree on
every operand with a value: `clearOf_of_value`.
-/

namespace Air2Lean.Sem

open Zig

/-! ## Bodies that do not name `x` -/

/-- The operand `v` does not name the instruction `x`: it is no reference to `x`. Every constant
reads no binding (`Sem.operand`). -/
def freeVal (x : InstId) : Val → Bool
  | .inst b => b != x
  | _ => true

mutual

/-- A constant with a value names no instruction, at any depth. -/
theorem constAgg_clear (a : InstId) (f : Func) :
    ∀ v : Val, OkR (fun _ => clearOf a v = true) (constAgg f v)
  | .int .. | .float .. | .bool _ | .void | .optNull _ | .err .. | .errUnionErr .. | .enumTag ..
  | .undef _ | .func .. | .ptrConst .. | .ptrNull _ | .ptrOther .. | .ptrInt .. => fun _ _ => rfl
  | .inst _ => Renumber.rok_stuck
  | .sliceConst _ p n => by
    intro r hr
    simp only [constAgg] at hr
    obtain ⟨s, h, _⟩ := Option.map_eq_some_iff.1 (constOf_ok hr)
    unfold sliceInit at h
    split at h
    · split at h
      · obtain ⟨q, hq, _⟩ := Option.map_eq_some_iff.1 h
        cases p <;> first | rfl | cases hq
      · cases h
    · cases h
  | .optSome _ v | .errUnionOk _ v => by
    simp only [constAgg]
    split
    · exact Renumber.rok_bind fun w hw => Renumber.rok_pure (constAgg_clear a f v w hw)
    · exact Renumber.rok_stuck
  | .unionVal _ _ v => by
    simp only [constAgg]
    split
    · split
      · exact Renumber.rok_bind fun w hw => Renumber.rok_pure (constAgg_clear a f v w hw)
      · exact Renumber.rok_stuck
    · exact Renumber.rok_bind fun w hw _ _ => constAgg_clear a f v w hw
  | .agg _ ⟨elems⟩ => by
    simp only [constAgg]
    split
    · exact Renumber.rok_bind fun ws hws => Renumber.rok_pure (constAggs_clear a f elems ws hws)
    · unfold groupInit
      split
      · rename_i h
        cases elems with
        | nil => exact fun _ _ => rfl
        | cons => simp at h
      · exact Renumber.rok_stuck
termination_by structural v => v

theorem constAggs_clear (a : InstId) (f : Func) :
    ∀ l : List Val, OkR (fun _ => clearOfs a l = true) (constAggs f l)
  | [] => fun _ _ => rfl
  | v :: vs => by
    simp only [constAggs]
    refine Renumber.rok_bind fun w hw => Renumber.rok_bind fun ws hws => Renumber.rok_pure ?_
    simp only [clearOfs, constAgg_clear a f v w hw, constAggs_clear a f vs ws hws, Bool.and_self]
termination_by structural l => l

end

/-- `clearOf` refuses no constant that has a value: an operand with a value that is no reference to
`a` is clear of `a`. So the test loses no local of a function that `Sem` runs. -/
theorem clearOf_of_value {a : InstId} {f : Func} {env : Env} {v : Val} {w : Value}
    (hv : freeVal a v = true) (hw : (operand f env v).run = some (.ok w)) : clearOf a v = true := by
  cases v
  case inst b => exact hv
  case optSome t u | errUnionOk t u =>
    simp only [operand] at hw
    split at hw
    · obtain ⟨x, hx, _⟩ := Result.bind_ok hw; exact constAgg_clear a _ u x hx
    · cases hw
  case agg t elems => exact constAgg_clear a _ _ w hw
  case unionVal t k u => exact constAgg_clear a _ _ w hw
  case sliceConst t p n => exact constAgg_clear a _ _ w hw
  all_goals rfl

/-- What is clear of `a` is no reference to `a`: `Sem` reads it the same without the binding of `a`
(`operand_off`). -/
theorem freeVal_of_clearOf {a : InstId} {v : Val} (h : clearOf a v = true) : freeVal a v = true := by
  cases v <;> first | rfl | exact h

/-- No operand that `op` evaluates names `x` (nested bodies aside). -/
def freeOp (x : InstId) (op : Op) : Bool := (opVals op).all (freeVal x)

mutual

/-- No operand of the body names `x`, nested bodies included. -/
def freeBody (x : InstId) : List Inst → Bool
  | [] => true
  | i :: rest => freeInst x i && freeBody x rest
termination_by l => (sizeOf l, 0)

def freeInst (x : InstId) (i : Inst) : Bool :=
  freeOp x i.op && match _h : i.op with
    | .block b | .loop b | .«try» _ b | .tryPtr _ b => freeBody x b.toList
    | .condBr _ t e => freeBody x t.toList && freeBody x e.toList
    | .switchBr _ cs e | .loopSwitchBr _ cs e => freeCases x cs.toList && freeBody x e.toList
    | _ => true
termination_by (sizeOf i, 1)
decreasing_by
  all_goals
    obtain ⟨id, ty, op⟩ := i
    simp only at _h
    subst _h
    simp_wf
    try simp only [sizeOf_toList]
    omega

def freeCases (x : InstId) : List SwitchCase → Bool
  | [] => true
  | sc :: more =>
    sc.items.toList.all (freeVal x) && sc.ranges.toList.all (fun r => freeVal x r.1 && freeVal x r.2) &&
      freeBody x sc.body.toList && freeCases x more
termination_by l => (sizeOf l, 0)
decreasing_by
  all_goals simp_wf
  all_goals try simp only [sizeOf_toList]
  all_goals (try have := sizeOf_case_body sc); omega

end

theorem freeBody_cons {x : InstId} {i : Inst} {rest : List Inst} (h : freeBody x (i :: rest) = true) :
    freeInst x i = true ∧ freeBody x rest = true := by
  simpa only [freeBody, Bool.and_eq_true] using h

theorem freeInst_op {x : InstId} {i : Inst} (h : freeInst x i = true) : freeOp x i.op = true := by
  unfold freeInst at h
  simp only [Bool.and_eq_true] at h
  exact h.1

/-! ## Environments that agree off `x` -/

/-- The environments agree at every instruction but `x`. -/
def EnvOff (x : InstId) (env env' : Env) : Prop := ∀ d, d ≠ x → env d = env' d

theorem EnvOff.set {x : InstId} {env env' : Env} (h : EnvOff x env env') (id : InstId) (t : TyId)
    (v : Value) : EnvOff x (env.set id t v) (env'.set id t v) := by
  intro d hd
  simp only [Env.set]
  split
  · rfl
  · exact h d hd

theorem EnvOff.hold {x : InstId} {env env' : Env} (h : EnvOff x env env') (p : Val)
    (held : Option Value) : EnvOff x (env.hold p held) (env'.hold p held) := by
  intro d hd
  cases held <;> cases p <;> simp only [Env.hold] <;> first
    | exact h d hd
    | (split
       · subst_vars; rw [h _ hd]
       · exact h d hd)

/-- An environment and the same without the binding of `x`. -/
theorem EnvOff.unset (x : InstId) (env : Env) (t : TyId) (v : Value) :
    EnvOff x (env.set x t v) env := by
  intro d hd
  simp only [Env.set, hd, ↓reduceIte]

theorem mapM_agree {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type} (g g' : α → m β) :
    ∀ l : List α, (∀ a ∈ l, g a = g' a) → l.mapM g = l.mapM g'
  | [], _ => by simp only [List.mapM_nil]
  | a :: l, hl => by
    rw [List.mapM_cons, List.mapM_cons, hl a (by simp),
      mapM_agree g g' l fun b hb => hl b (by simp [hb])]

section Off
variable {x : InstId} {env env' : Env} (h : EnvOff x env env') (f : Func)
include h

theorem operand_off {v : Val} (hv : freeVal x v = true) : operand f env v = operand f env' v := by
  cases v <;> first
    | rfl
    | (simp only [freeVal, bne_iff_ne, ne_eq] at hv
       simp only [operand, h _ hv])

omit f in
theorem operandTy_off {v : Val} (hv : freeVal x v = true) : operandTy env v = operandTy env' v := by
  cases v <;> first
    | rfl
    | (simp only [freeVal, bne_iff_ne, ne_eq] at hv
       simp only [operandTy, h _ hv])

theorem cellVal_off {v : Val} (hv : freeVal x v = true) : cellVal f env v = cellVal f env' v := by
  cases v <;> first
    | rfl
    | simp only [cellVal, operand_off h f hv]

theorem refStore_off {p v : Val} (hp : freeVal x p = true) (hv : freeVal x v = true) :
    refStore f env p v = refStore f env' p v := by
  simp only [refStore, operand_off h f hv, operandTy_off h hp, operandTy_off h hv]

theorem storeAs_off {v : Val} (hv : freeVal x v = true) (p : Zig.Ptr) (a : Nat) (exact : Bool) :
    storeAs f env p a v exact = storeAs f env' p a v exact := by
  cases v <;> first
    | rfl
    | simp only [storeAs, operand_off h f hv, operandTy_off h hv]

theorem storePlace_off {v : Val} (hv : freeVal x v = true) (pl : Place) (a : Nat) (q : Zig.Ptr)
    (exact : Bool) : storePlace f env pl a q v exact = storePlace f env' pl a q v exact := by
  cases pl with
  | cell t off => exact storeAs_off h f hv _ _ _
  | bits r host off d =>
    cases v <;> first
      | rfl
      | simp only [storePlace, operand_off h f hv]

theorem errUnionOperand_off {v : Val} (hv : freeVal x v = true) :
    errUnionOperand f env v = errUnionOperand f env' v := by
  simp only [errUnionOperand, operand_off h f hv, operandTy_off h hv]

theorem sliceOperand_off {v : Val} (hv : freeVal x v = true) :
    sliceOperand f env v = sliceOperand f env' v := by
  simp only [sliceOperand, operand_off h f hv, operandTy_off h hv]

theorem indexOperand_off {v : Val} (hv : freeVal x v = true) :
    indexOperand f env v = indexOperand f env' v := by
  simp only [indexOperand, operand_off h f hv]

theorem lanePtrAt_off {p v : Val} (hp : freeVal x p = true) (hv : freeVal x v = true) (rt : TyId) :
    lanePtrAt f env p rt v = lanePtrAt f env' p rt v := by
  simp only [lanePtrAt, ptrOperand, operand_off h f hp, operandTy_off h hp, indexOperand_off h f hv]

theorem carriedOperand_off {v : Val} (hv : freeVal x v = true) (exact : Bool) :
    carriedOperand f env exact v = carriedOperand f env' exact v := by
  cases v <;> first
    | rfl
    | exact operand_off h f hv

/-- `evalMem` reads the environment only through its operands. -/
theorem evalMem_off (i : Inst) (hf : freeOp x i.op = true) : evalMem f env i = evalMem f env' i := by
  obtain ⟨id, ty, op⟩ := i
  simp only [freeOp] at hf
  cases op
  case store p v =>
    simp only [opVals, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hf
    simp only [evalMem, ptrOperand, fieldBaseOperand, operand_off h f hf.1, operandTy_off h hf.1,
      storeAs_off h f hf.2, storePlace_off h f hf.2]
  case vectorStoreElem p idx v =>
    simp only [opVals, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hf
    simp only [evalMem, ptrOperand, operand_off h f hf.1, operandTy_off h hf.1, indexOperand_off h f hf.2.1,
      storePlace_off h f hf.2.2]
  case setUnionTag p tag =>
    simp only [opVals, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hf
    simp only [evalMem, ptrOperand, operand_off h f hf.1, operandTy_off h hf.1, storeAs_off h f hf.2]
  case aggregateInit elems =>
    simp only [opVals] at hf
    simp only [evalMem, evalLanes, evalVec, laneOf?, evalPure, mapM_agree (operand f env) (operand f env') _ fun v hv =>
      operand_off h f (List.all_eq_true.mp hf v hv),
      mapM_agree (carriedOperand f env true) (carriedOperand f env' true) _ fun v hv =>
        carriedOperand_off h f (List.all_eq_true.mp hf v hv) true]
  case wrapOptional a | wrapErrPayload a | unionInit idx a =>
    simp only [opVals, List.all_cons, List.all_nil, Bool.and_true] at hf
    simp only [evalMem, evalLanes, evalVec, laneOf?, evalPure, List.mapM_cons, List.mapM_nil, operand_off h f hf,
      carriedOperand_off h f hf]
  case bitcast s a =>
    simp only [opVals, List.all_cons, List.all_nil, Bool.and_true] at hf
    simp only [evalMem, lanePtrAt_off h f hf (v := .void) rfl, evalPure, optPtrOperand, castPtr, castOperand, ptrOperand,
      operand_off h f hf, operandTy_off h hf]
  case fastBin op a b =>
    simp only [opVals, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hf
    simp only [evalMem, evalFastBin, operand_off h f hf.1, operandTy_off h hf.1, operand_off h f hf.2,
      operandTy_off h hf.2]
  case fastUn op a =>
    simp only [opVals, List.all_cons, List.all_nil, Bool.and_true] at hf
    simp only [evalMem, evalFastUn, operand_off h f hf, operandTy_off h hf]
  case elemPtr p idx =>
    simp only [opVals, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hf
    simp only [evalMem, lanePtrAt_off h f hf.1 hf.2, ptrOperand, sliceOperand, itemBase, indexOperand_off h f hf.2,
      operand_off h f hf.1, operandTy_off h hf.1]
  case memset d v =>
    simp only [opVals, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hf
    simp only [evalMem, itemsOperand, ptrOperand, sliceOperand, memsetOp, memsetAs, operand_off h f hf.1,
      operandTy_off h hf.1, cellVal_off h f hf.2]
  case shuffle a b mask =>
    have hv := List.all_eq_true.mp hf
    have ha := hv a (by simp [opVals])
    have hm : ∀ xs ys, mask.toList.mapM (shuffleLane f env xs ys) =
        mask.toList.mapM (shuffleLane f env' xs ys) := fun xs ys =>
      mapM_agree _ _ _ fun l hl => by
        cases l with
        | value v =>
          exact operand_off h f (hv v (laneVals_mem_opVals (List.mem_flatMap.2 ⟨_, hl, by simp [laneVals]⟩)))
        | _ => rfl
    cases b with
    | none => simp only [evalMem, evalLanes, evalVec, laneOf?, vecOperand, operand_off h f ha, operandTy_off h ha, hm]
    | some y =>
      have hy := hv y (by simp [opVals])
      simp only [evalMem, evalLanes, evalVec, laneOf?, vecOperand, operand_off h f ha, operandTy_off h ha,
        operand_off h f hy, operandTy_off h hy, hm]
  all_goals
    try simp only [opVals, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hf
    first
      | rfl
      | simp only [evalMem, evalPure, intBin, floatBin, floatUn, optPtrOperand, castPtr, castOperand, ptrOperand, ptrVal, optPtrVal,
        fieldBaseOperand,
          sliceOperand, indexOperand, itemBase, itemsOperand, evalLanes, evalVec, overflowOf, laneOf?,
          laneOperand, vecOperand, List.mapM_cons, List.mapM_nil, operand_off h f, operandTy_off h, hf]
      | simp only [evalMem, evalPure]

/-- An atomic op reads the environment only through its operands. -/
theorem evalAtomic_off {Tgt : Type} (i : Inst) (hf : freeOp x i.op = true) :
    (evalAtomic f env i : Zig.CM Tgt Frame Value) = evalAtomic f env' i := by
  obtain ⟨id, ty, op⟩ := i
  simp only [freeOp] at hf
  cases op
  case atomicLoad | atomicStore | atomicRmw | cmpxchg =>
    simp only [opVals, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hf
    simp only [evalAtomic, atomicAt?, ptrOperand, packedOperand, operand_off h f, operandTy_off h, hf]
  all_goals rfl

theorem asmCell?_off {o : AsmOperand} (ho : ∀ v, o.ref = some v → freeVal x v = true) :
    asmCell? f env o = asmCell? f env' o := by
  cases h' : o.ref with
  | none => simp only [asmCell?, h', Option.bind_none]
  | some r => simp only [asmCell?, h', Option.bind_some, operand_off h f (ho r h')]

theorem asmCells_off (op : Op) (hf : freeOp x op = true) : asmCells f env op = asmCells f env' op := by
  cases op
  case asm source vol clobbers outs ins =>
    exact List.map_congr_left fun o ho => asmCell?_off h f fun v hv =>
      List.all_eq_true.mp hf v (List.mem_filterMap.2 ⟨o, List.mem_append_left _ ho, hv⟩)
  all_goals rfl

/-- An assembly block reads the environment only through its operands. -/
theorem evalAsm_off (run : AsmRun) (cells : InstId → Option Value) (i : Inst) (hf : freeOp x i.op = true) :
    evalAsm run f env cells i = evalAsm run f env' cells i := by
  obtain ⟨id, ty, op⟩ := i
  cases op
  case asm source vol clobbers outs ins =>
    have hr : ∀ o ∈ outs.toList ++ ins.toList, ∀ v, o.ref = some v → freeVal x v = true := fun o ho v hv =>
      List.all_eq_true.mp hf v (List.mem_filterMap.2 ⟨o, ho, hv⟩)
    have ho : ∀ o ∈ outs.toList, asmOutput f env cells ty o = asmOutput f env' cells ty o := fun o ho => by
      have hc := asmCell?_off h f (hr o (List.mem_append_left _ ho))
      cases h' : o.ref with
      | none => simp only [asmOutput, h']
      | some r =>
        have hv := hr o (List.mem_append_left _ ho) r h'
        simp only [asmOutput, h', hc, ptrOperand, operand_off h f hv, operandTy_off h hv]
    have hi : ∀ o ∈ ins.toList, asmInput f env o = asmInput f env' o := fun o ho => by
      cases h' : o.ref with
      | none => simp only [asmInput, h']
      | some r =>
        have hv := hr o (List.mem_append_right _ ho) r h'
        simp only [asmInput, h', operand_off h f hv, operandTy_off h hv]
    simp only [evalAsm, mapM_agree _ _ _ ho, mapM_agree _ _ _ hi]
  all_goals rfl

/-- A step on the program's device reads the environment only through its operands. -/
theorem envStep?_off (w : ProgramEnv) (i : Inst) (hf : freeOp x i.op = true) :
    envStep? w f env i = envStep? w f env' i := by
  obtain ⟨id, ty, op⟩ := i
  simp only [freeOp] at hf
  cases op
  case asm source vol clobbers outs ins =>
    have hi : ∀ o ∈ ins.toList, asmWord f env o = asmWord f env' o := fun o ho => by
      cases h' : o.ref with
      | none => simp only [asmWord, h']
      | some r =>
        simp only [asmWord, h', operand_off h f
          (List.all_eq_true.mp hf r (List.mem_filterMap.2 ⟨o, List.mem_append_right _ ho, h'⟩))]
    simp only [envStep?, deviceAsm, mapM_agree _ _ _ hi]
  case load | store | ptrElemVal | fieldPtr | ptrAdd | elemPtr =>
    simp only [opVals, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hf
    simp only [envStep?, deviceStep?, volatileOperand, indexOperand, operand_off h f, operandTy_off h, hf]
  all_goals rfl

theorem evalOn_off (w : ProgramEnv) (i : Inst) (hf : freeOp x i.op = true) :
    evalOn w f env i = evalOn w f env' i := by
  rw [evalOn, evalOn, envStep?_off h f w i hf, evalMem_off h f i hf]

theorem onEnv_off {M : Type → Type} {Tgt : Type} [Monad M] [BodyMonad M Tgt] (w : ProgramEnv) (i : Inst)
    (hf : freeOp x i.op = true) (other : StateT Frame M Value) :
    onEnv w f env i other = onEnv w f env' i other := by
  rw [onEnv, onEnv, envStep?_off h f w i hf]

theorem evalStep_off {M : Type → Type} {Tgt : Type} [Monad M] [BodyMonad M Tgt] (w : ProgramEnv) (i : Inst)
    (hf : freeOp x i.op = true) : (evalStep w f env i : StateT Frame M Value) = evalStep w f env' i := by
  unfold evalStep
  simp only [onEnv_off h f w i hf, asmStep, asmCells_off h f i.op hf, evalAtomic_off h f i hf, fun cells => evalAsm_off h f w.asm cells i hf,
    evalMem_off h f i hf]

end Off

theorem sameVal_off {x : InstId} {env env' : Env} (h : EnvOff x env env') (f : Func) {v : Val}
    (hv : freeVal x v = true) : SameVal f env env' v v := ⟨operand_off h f hv, operandTy_off h hv⟩

theorem caseHit_off {x : InstId} {env env' : Env} (h : EnvOff x env env') (f : Func) (xv : Value)
    (sc : SwitchCase) (hi : sc.items.toList.all (freeVal x) = true)
    (hr : sc.ranges.toList.all (fun r => freeVal x r.1 && freeVal x r.2) = true) :
    caseHit f env xv sc = caseHit f env' xv sc := by
  have hc := caseHit_congr (f := f) (E₁ := env) (E₂ := env') _root_.id xv sc sc.body
    (fun v hv => sameVal_off h f (List.all_eq_true.mp hi v hv)) fun r hr' => by
      have hc := List.all_eq_true.mp hr _ hr'
      simp only [Bool.and_eq_true] at hc
      exact ⟨sameVal_off h f hc.1, sameVal_off h f hc.2⟩
  simp only [_root_.id, Prod.eta, Array.map_id', Array.map_id] at hc
  exact hc

/-! ## The body -/

section Body
variable {M : Type → Type} {Tgt : Type} [Monad M] [LawfulMonad M] [∀ α, Lean.Order.CCPO (M α)]
  [Lean.Order.MonoBind M] [BodyMonad M Tgt] (c : Ctx M) (x : InstId)

/-- A body that does not name `x` runs the same in two environments that agree off `x`. -/
theorem execBody_off : ∀ l env, ∀ env', EnvOff x env env' → freeBody x l = true →
    execBody c l env = execBody c l env' := by
  apply execBody.induct c
    (motive2 := fun i rest env => ∀ env', EnvOff x env env' → freeBody x (i :: rest) = true →
      execInst c i rest env = execInst c i rest env')
    (motive4 := fun xv cs el env => ∀ env', EnvOff x env env' → freeCases x cs = true →
      freeBody x el.toList = true → execSwitch c xv cs el env = execSwitch c xv cs el env')
    (motive5 := fun id body env => ∀ env', EnvOff x env env' → freeBody x body.toList = true →
      execLoop c id body env = execLoop c id body env')
    (motive3 := fun id cs el env => ∀ env', EnvOff x env env' → freeCases x cs.toList = true →
      freeBody x el.toList = true → execDispatch c id cs el env = execDispatch c id cs el env')
  case case1 => intro env env' _ _; simp only [execBody]
  case case2 => intro i rest env ih env' h hf; simp only [execBody]; exact ih env' h hf
  case case33 =>
    intro xv el env ih env' h _ hel
    simp only [execSwitch]
    exact ih env' h hel
  case case34 =>
    intro xv sc more el env ihb ihm env' h hcs hel
    simp only [freeCases, Bool.and_eq_true] at hcs
    simp only [execSwitch, caseHit_off h c.func xv sc hcs.1.1.1 hcs.1.1.2]
    refine bind_congr fun hit => ?_
    rw [ihb env' h hcs.1.2, ihm env' h hcs.2 hel]
  case case35 =>
    intro id body env ih env' h hf
    simp only [execLoop]
    rw [ih env' h hf]
  case case32 =>
    intro id cs el env ih env' h hcs hel
    simp only [execDispatch, ih _ env' h hcs hel]
  case case3 =>
    intro i rest env index hop v hv ih env' h hf
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [execInst, hv]
    exact ih _ (h.set _ _ _) (freeBody_cons hf).2
  case case4 =>
    intro i rest env index hop hv env' h hf
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [execInst, hv]
  case case5 =>
    intro i rest env body hop ihb ihr env' h hf
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    obtain ⟨hi, hrest⟩ := freeBody_cons hf
    unfold freeInst at hi
    simp only [Bool.and_eq_true] at hi
    simp only [execInst]
    rw [ihb env' h hi.2]
    refine bind_congr fun e => ?_
    cases e with
    | br t v =>
      by_cases ht : t = id
      · subst ht
        simp only [↓reduceIte]
        exact ihr _ _ rfl _ (h.set _ _ _) hrest
      · simp only [ht, ↓reduceIte]
    | rep t => rfl
    | ret v => rfl
  case case6 =>
    intro i rest env body hop ih env' h hf
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    obtain ⟨hi, hrest⟩ := freeBody_cons hf
    unfold freeInst at hi
    simp only [Bool.and_eq_true] at hi
    simp only [execInst]
    exact ih env' h hi.2
  case case7 =>
    intro i rest env t v hop env' h hf
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have hv : freeVal x v = true := by
      simpa only [freeOp, opVals, List.all_cons, List.all_nil, Bool.and_true] using
        freeInst_op (freeBody_cons hf).1
    simp only [execInst, operand_off h c.func hv]
  case case8 =>
    intro i rest env t hop env' h hf
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [execInst]
  case case9 =>
    intro i rest env v hop env' h hf
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have hv : freeVal x v = true := by
      simpa only [freeOp, opVals, List.all_cons, List.all_nil, Bool.and_true] using
        freeInst_op (freeBody_cons hf).1
    simp only [execInst, operand_off h c.func hv]
  case case10 =>
    intro i rest env hop env' h hf
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [execInst]
  case case11 =>
    intro i rest env hop env' h hf
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [execInst]
  case case12 =>
    intro i rest env cv th el hop iht ihe env' h hf
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    obtain ⟨hi, hrest⟩ := freeBody_cons hf
    have hv : freeVal x cv = true := by
      simpa only [freeOp, opVals, List.all_cons, List.all_nil, Bool.and_true] using freeInst_op hi
    unfold freeInst at hi
    simp only [Bool.and_eq_true] at hi
    simp only [execInst, operand_off h c.func hv]
    refine bind_congr fun w => bind_congr fun bv => ?_
    rw [iht env' h hi.2.1, ihe env' h hi.2.2]
  case case13 =>
    intro i rest env v cs el hop ih env' h hf
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    obtain ⟨hi, hrest⟩ := freeBody_cons hf
    have hv : freeVal x v = true := by
      have := freeInst_op hi
      simp only [freeOp, opVals, List.all_cons, Bool.and_eq_true] at this
      exact this.1
    unfold freeInst at hi
    simp only [Bool.and_eq_true] at hi
    simp only [execInst, selectorOf_congr (sameVal_off h c.func hv)]
    exact bind_congr fun xv => ih xv env' h hi.2.1 hi.2.2
  case case28 =>
    intro i rest env v cs el hop ih env' h hf
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have hi := (freeBody_cons hf).1
    have hv : freeVal x v = true := by
      have := freeInst_op hi
      simp only [freeOp, opVals, List.all_cons, Bool.and_eq_true] at this
      exact this.1
    unfold freeInst at hi
    simp only [Bool.and_eq_true] at hi
    simp only [execInst, selectorOf_congr (sameVal_off h c.func hv)]
    exact bind_congr fun xv => bind_congr fun _ => ih env' h hi.2.1 hi.2.2
  case case29 =>
    intro i rest env t v hop env' h hf
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have hv : freeVal x v = true := by
      simpa only [freeOp, opVals, List.all_cons, List.all_nil, Bool.and_true] using
        freeInst_op (freeBody_cons hf).1
    simp only [execInst, selectorOf_congr (sameVal_off h c.func hv)]
  case case14 =>
    intro i rest env hop hr ih env' h hf
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only at hr
    simp only [execInst, hr, ↓reduceIte]
    exact bind_congr fun _ => ih _ (h.set _ _ _) (freeBody_cons hf).2
  case case15 =>
    intro i rest env hop hr v hv ih env' h hf
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only at hr hv
    simp only [execInst, hr, Bool.false_eq_true, ↓reduceIte, hv]
    exact ih _ (h.set _ _ _) (freeBody_cons hf).2
  case case16 =>
    intro i rest env hop hr hv env' h hf
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only at hr hv
    simp only [execInst, hr, Bool.false_eq_true, ↓reduceIte, hv]
  case case17 =>
    intro i rest env p hop ih env' h hf
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    obtain ⟨hi, hrest⟩ := freeBody_cons hf
    have hp : freeVal x p = true := by
      simpa only [freeOp, opVals, List.all_cons, List.all_nil, Bool.and_true] using freeInst_op hi
    simp only [execInst, operand_off h c.func hp, onEnv_off h c.func _ ⟨id, ty, .load p⟩ (freeInst_op hi),
      evalMem_off h c.func ⟨id, ty, .load p⟩ (freeInst_op hi)]
    exact bind_congr fun v => ih v _ (h.set _ _ _) hrest
  case case18 =>
    intro i rest env p v hop ih env' h hf
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    obtain ⟨hi, hrest⟩ := freeBody_cons hf
    have hpv : freeVal x p = true ∧ freeVal x v = true := by
      simpa only [freeOp, opVals, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] using
        freeInst_op hi
    simp only [execInst, operand_off h c.func hpv.1, cellVal_off h c.func hpv.2,
      refStore_off h c.func hpv.1 hpv.2, onEnv_off h c.func _ ⟨id, ty, .store p v⟩ (freeInst_op hi),
      evalMem_off h c.func ⟨id, ty, .store p v⟩ (freeInst_op hi)]
    exact bind_congr fun held => ih held _ ((h.hold p held).set _ _ _) hrest
  case case19 =>
    intro i rest env name nr sp args hop e he env' h hf
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [execInst, he]
  case case20 =>
    intro i rest env name nr sp args hop hn ih env' h hf
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    obtain ⟨hi, hrest⟩ := freeBody_cons hf
    have hargs : args.toList.all (freeVal x) = true := by
      have := freeInst_op hi
      simp only [freeOp, opVals, List.all_cons, Bool.and_eq_true] at this
      exact this.2
    have hm : (callValue c env name sp args : StateT Frame _ Value) = callValue c env' name sp args := by
      have h := callValue_congr c (E₁ := env) (E₂ := env') name sp _root_.id args fun a ha =>
        ⟨operand_off h c.func (List.all_eq_true.mp hargs a ha), operandTy_off h (List.all_eq_true.mp hargs a ha)⟩
      rwa [Array.map_id] at h
    simp only [execInst, hn, hm]
    exact bind_congr fun v => ih v _ (h.set _ _ _) hrest
  case case30 =>
    intro i rest env callee args hnf hop ih env' h hf
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    obtain ⟨hi, hrest⟩ := freeBody_cons hf
    have hv := freeInst_op hi
    simp only [freeOp, opVals, List.all_cons, Bool.and_eq_true] at hv
    have hm : (callPtr c env callee args : StateT Frame _ Value) = callPtr c env' callee args := by
      have h := callPtr_congr c (E₁ := env) (E₂ := env') _root_.id callee args
        ⟨operand_off h c.func hv.1, operandTy_off h hv.1⟩ fun a ha =>
        ⟨operand_off h c.func (List.all_eq_true.mp hv.2 a ha), operandTy_off h (List.all_eq_true.mp hv.2 a ha)⟩
      rwa [Array.map_id] at h
    rw [execInst_call hnf, execInst_call hnf, hm]
    exact bind_congr fun v => ih v _ (h.set _ _ _) hrest
  case case21 =>
    intro i rest env n hop ih env' h hf
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [execInst]
    exact ih env' h (freeBody_cons hf).2
  case case22 =>
    intro i rest env n v hop ih env' h hf
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [execInst]
    exact ih env' h (freeBody_cons hf).2
  case case23 =>
    intro i rest env v eb hop ihr ihe env' h hf
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    obtain ⟨hi, hrest⟩ := freeBody_cons hf
    have hv : freeVal x v = true := by
      simpa only [freeOp, opVals, List.all_cons, List.all_nil, Bool.and_true] using freeInst_op hi
    unfold freeInst at hi
    simp only [Bool.and_eq_true] at hi
    simp only [execInst, errUnionOperand_off h c.func hv]
    refine bind_congr fun w => ?_
    cases w
    case errOk xv => exact ihr xv _ (h.set _ _ _) hrest
    case errErr n => exact ihe env' h hi.2
    all_goals rfl
  case case24 =>
    intro i rest env k idx hop items hv ih env' h hf
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    obtain ⟨hi, hrest⟩ := freeBody_cons hf
    have hki : freeVal x (.inst k) = true ∧ freeVal x idx = true := by
      simpa only [freeOp, opVals, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] using
        freeInst_op hi
    simp only [execInst, hv, sliceOperand_off h c.func hki.1, indexOperand_off h c.func hki.2]
    refine bind_congr fun sa => bind_congr fun j => ?_
    cases hI : itemLayout c.func ty sa.2 with
    | none => rfl
    | some lay => exact bind_congr fun v => ih v _ (h.set _ _ _) hrest
  case case25 =>
    intro i rest env k idx hop hv ih env' h hf
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    obtain ⟨hi, hrest⟩ := freeBody_cons hf
    simp only [execInst, hv, evalMem_off h c.func ⟨id, ty, .sliceElemVal (.inst k) idx⟩ (freeInst_op hi)]
    exact bind_congr fun v => ih v _ (h.set _ _ _) hrest
  case case26 =>
    intro i rest env p hop env' h hf
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have hp : freeVal x p = true := by
      simpa only [freeOp, opVals, List.all_cons, List.all_nil, Bool.and_true] using
        freeInst_op (freeBody_cons hf).1
    have hl (t : TyId) : evalMem c.func env ⟨id, t, .load p⟩ = evalMem c.func env' ⟨id, t, .load p⟩ :=
      evalMem_off h c.func ⟨id, t, .load p⟩
        (show freeOp x (.load p) = true from freeInst_op (freeBody_cons hf).1)
    simp only [execInst, retLoadVal, operand_off h c.func hp, operandTy_off h hp, hl]
  case case27 =>
    intro i rest env p eb hop ihr ihe env' h hf
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    obtain ⟨hi, hrest⟩ := freeBody_cons hf
    have he := evalMem_off h c.func ⟨id, ty, .tryPtr p eb⟩ (freeInst_op hi)
    unfold freeInst at hi
    simp only [Bool.and_eq_true] at hi
    simp only [execInst, he]
    refine bind_congr fun w => ?_
    cases w
    case errOk xv => exact ihr xv _ (h.set _ _ _) hrest
    case errErr n => exact ihe env' h hi.2
    all_goals rfl
  case case31 =>
    intro i rest env h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 ih
      env' h hf
    obtain ⟨id, ty, op⟩ := i
    obtain ⟨hi, hrest⟩ := freeBody_cons hf
    rw [Renumber.execInst_default h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h23 h15 h16 h17 h18 h19 h20 h21 h22,
      Renumber.execInst_default h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h23 h15 h16 h17 h18 h19 h20 h21 h22,
      evalStep_off h c.func c.prog.toProgramEnv ⟨id, ty, op⟩ (freeInst_op hi)]
    exact bind_congr fun v => ih v _ (h.set _ _ _) hrest

end Body

end Air2Lean.Sem
