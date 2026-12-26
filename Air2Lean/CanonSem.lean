import Air2Lean.SemRewrite

/-!
# Debug-definition IDs preserve the AIR interpreter

The erasure changes only `.line`/`.dbg` definition IDs, recursively. Live definitions,
operands, branch targets, register-local cells and oracle values keep their names.
The preservation equality is unconditional over `Sem.Oracle`, arguments and full memory;
it is relative to the existing fragment interpreter, not a native-language theorem.
-/

namespace Air2Lean.DebugIds

open Air2Lean.Sem

mutual

/-- Rename only debug definition IDs; every operand and live definition keeps its name. -/
def mapDebugBody (rename : InstId → InstId) : List Inst → List Inst
  | [] => []
  | i :: rest => mapDebugInst rename i :: mapDebugBody rename rest
termination_by l => (sizeOf l, 0)

def mapDebugInst (rename : InstId → InstId) (i : Inst) : Inst :=
  let id := match i.op with
    | .line _ | .dbg .. => rename i.id
    | _ => i.id
  let op := match _h : i.op with
    | .block b => .block (mapDebugBody rename b.toList).toArray
    | .loop b => .loop (mapDebugBody rename b.toList).toArray
    | .condBr v t e => .condBr v (mapDebugBody rename t.toList).toArray (mapDebugBody rename e.toList).toArray
    | .switchBr v cs e =>
      .switchBr v (mapDebugCases rename cs.toList).toArray (mapDebugBody rename e.toList).toArray
    | .loopSwitchBr v cs e =>
      .loopSwitchBr v (mapDebugCases rename cs.toList).toArray (mapDebugBody rename e.toList).toArray
    | .«try» v b => .«try» v (mapDebugBody rename b.toList).toArray
    | .tryPtr v b => .tryPtr v (mapDebugBody rename b.toList).toArray
    | op => op
  { i with id, op }
termination_by (sizeOf i, 1)
decreasing_by
  all_goals
    obtain ⟨id, ty, op⟩ := i
    simp only at _h
    subst _h
    simp_wf
    try simp only [sizeOf_toList]
    omega

def mapDebugCases (rename : InstId → InstId) : List SwitchCase → List SwitchCase
  | [] => []
  | sc :: more =>
    { sc with body := (mapDebugBody rename sc.body.toList).toArray } :: mapDebugCases rename more
termination_by cs => (sizeOf cs, 0)
decreasing_by
  all_goals simp_wf
  all_goals try simp only [sizeOf_toList]
  all_goals (try have := sizeOf_case_body sc); omega

end

abbrev eraseBody : List Inst → List Inst := mapDebugBody (fun _ => 0)
abbrev eraseInst : Inst → Inst := mapDebugInst (fun _ => 0)
abbrev eraseCases : List SwitchCase → List SwitchCase := mapDebugCases (fun _ => 0)

mutual

theorem mapDebugBody_comp (first second : InstId → InstId) (body : List Inst) :
    mapDebugBody first (mapDebugBody second body) =
      mapDebugBody (fun id => first (second id)) body := by
  cases body with
  | nil => rw [mapDebugBody, mapDebugBody, mapDebugBody]
  | cons i rest =>
    rw [mapDebugBody, mapDebugBody, mapDebugBody,
      mapDebugInst_comp first second i, mapDebugBody_comp first second rest]
termination_by (sizeOf body, 0)
decreasing_by all_goals simp_wf; omega

theorem mapDebugInst_comp (first second : InstId → InstId) (i : Inst) :
    mapDebugInst first (mapDebugInst second i) =
      mapDebugInst (fun id => first (second id)) i := by
  obtain ⟨id, ty, op⟩ := i
  cases op <;>
    (conv => lhs; arg 2; rw [mapDebugInst]) <;>
    rw [mapDebugInst, mapDebugInst] <;>
    dsimp only
  all_goals try rfl
  case block b => rw [mapDebugBody_comp first second b.toList]
  case loop b => rw [mapDebugBody_comp first second b.toList]
  case condBr v t e =>
    rw [mapDebugBody_comp first second t.toList, mapDebugBody_comp first second e.toList]
  case switchBr v cs e =>
    rw [mapDebugCases_comp first second cs.toList, mapDebugBody_comp first second e.toList]
  case loopSwitchBr v cs e =>
    rw [mapDebugCases_comp first second cs.toList, mapDebugBody_comp first second e.toList]
  case «try» v b => rw [mapDebugBody_comp first second b.toList]
  case tryPtr v b => rw [mapDebugBody_comp first second b.toList]
termination_by (sizeOf i, 1)
decreasing_by
  all_goals simp_wf
  all_goals try simp only [sizeOf_toList]
  all_goals omega

theorem mapDebugCases_comp (first second : InstId → InstId) (cs : List SwitchCase) :
    mapDebugCases first (mapDebugCases second cs) =
      mapDebugCases (fun id => first (second id)) cs := by
  cases cs with
  | nil => rw [mapDebugCases, mapDebugCases, mapDebugCases]
  | cons sc more =>
    obtain ⟨items, ranges, body⟩ := sc
    rw [mapDebugCases, mapDebugCases, mapDebugCases, List.toList_toArray,
      mapDebugBody_comp first second body.toList, mapDebugCases_comp first second more]
termination_by (sizeOf cs, 0)
decreasing_by
  all_goals simp_wf
  all_goals try simp only [sizeOf_toList]
  all_goals (try have := sizeOf_case_body sc); omega

end

def mapDebugArray (rename : InstId → InstId) (body : Array Inst) : Array Inst :=
  (mapDebugBody rename body.toList).toArray

/-- This applies to every body and every debug-ID map; no concrete body is reduced. -/
theorem erase_mapDebugArray (rename : InstId → InstId) (body : Array Inst) :
    eraseBody body.toList = eraseBody (mapDebugArray rename body).toList := by
  simp only [eraseBody, mapDebugArray, List.toList_toArray, mapDebugBody_comp]

/-- `f` with its debug IDs erased (`Func.withBody`: everything but the body reads the same,
`SemRewrite`). -/
abbrev eraseFunc (f : Func) : Func := f.withBody (eraseBody f.body.toList).toArray

abbrev eraseCtx {M : Type → Type} (c : Ctx M) : Ctx M := { c with func := eraseFunc c.func }

theorem eraseCases_all (cs : List SwitchCase)
    (p : Array Val → Array (Val × Val) → Bool) :
    (eraseCases cs).all (fun sc => p sc.items sc.ranges) =
      cs.all (fun sc => p sc.items sc.ranges) := by
  induction cs with
  | nil => simp only [eraseCases, mapDebugCases, List.all_nil]
  | cons sc more ih => simp only [eraseCases, mapDebugCases, List.all_cons, ih]

mutual

theorem regBody_erase (a : InstId) (l : List Inst) :
    regBody a (eraseBody l) = regBody a l := by
  cases l with
  | nil => simp only [eraseBody, mapDebugBody, regBody]
  | cons i rest =>
    rw [eraseBody, mapDebugBody, regBody, regBody, regInst_erase a i, regBody_erase a rest]
termination_by (sizeOf l, 0)
decreasing_by all_goals simp_wf; omega

theorem regInst_erase (a : InstId) (i : Inst) :
    regInst a (eraseInst i) = regInst a i := by
  obtain ⟨id, ty, op⟩ := i
  cases op <;> simp [eraseInst, mapDebugInst, regInst, regUse]
  case block b => exact regBody_erase a b.toList
  case loop b => exact regBody_erase a b.toList
  case condBr v t e => rw [regBody_erase a t.toList, regBody_erase a e.toList]
  case switchBr v cs e =>
    rw [regCases_erase a cs.toList, regBody_erase a e.toList,
      eraseCases_all cs.toList (fun items ranges =>
        items.all (clearOf a ·) && ranges.all (fun x => clearOf a x.1 && clearOf a x.2)),
      Array.all_toList]
  case «try» v b => rw [regBody_erase a b.toList]
termination_by (sizeOf i, 1)
decreasing_by
  all_goals simp_wf
  all_goals try simp only [sizeOf_toList]
  all_goals omega

theorem regCases_erase (a : InstId) (cs : List SwitchCase) :
    regCases a (eraseCases cs) = regCases a cs := by
  cases cs with
  | nil => simp only [eraseCases, mapDebugCases, regCases]
  | cons sc more =>
    rw [eraseCases, mapDebugCases, regCases, regCases, List.toList_toArray,
      regBody_erase a sc.body.toList, regCases_erase a more]
termination_by (sizeOf cs, 0)
decreasing_by
  all_goals simp_wf
  all_goals try simp only [sizeOf_toList]
  all_goals (try have := sizeOf_case_body sc); omega

end

theorem regAlloc_erase (f : Func) (a : InstId) :
    regAlloc (eraseFunc f) a = regAlloc f a := by
  simp only [regAlloc, eraseFunc, Func.withBody, List.toList_toArray, regBody_erase]

section Count
variable (P Q : Inst → Bool) (h : ∀ i, P (eraseInst i) = Q i)
include h

-- `cntCases_erase` uses `h` only through `cntBody_erase`, which the linter does not follow.
set_option linter.unusedSectionVars false in
mutual

theorem cntBody_erase : ∀ l, cntBody P (eraseBody l) = cntBody Q l
  | [] => by simp only [eraseBody, mapDebugBody, cntBody]
  | i :: rest => by
    rw [eraseBody, mapDebugBody, cntBody, cntBody, cntInst_erase i, cntBody_erase rest]
termination_by l => (sizeOf l, 0)

theorem cntInst_erase (i : Inst) : cntInst P (eraseInst i) = cntInst Q i := by
  have hi := h i
  obtain ⟨id, ty, op⟩ := i
  cases op <;> simp only [eraseInst, mapDebugInst] at hi ⊢ <;> unfold cntInst <;> simp only [hi]
  case block b | loop b | «try» _ b | tryPtr _ b => exact congrArg _ (cntBody_erase b.toList)
  case condBr v t e =>
    exact congrArg _ (congr (congrArg _ (cntBody_erase t.toList)) (cntBody_erase e.toList))
  case switchBr v cs e | loopSwitchBr v cs e =>
    exact congrArg _ (congr (congrArg _ (cntCases_erase cs.toList)) (cntBody_erase e.toList))
termination_by (sizeOf i, 1)
decreasing_by
  all_goals simp_wf
  all_goals try simp only [sizeOf_toList]
  all_goals omega

theorem cntCases_erase : ∀ cs, cntCases P (eraseCases cs) = cntCases Q cs
  | [] => by simp only [eraseCases, mapDebugCases, cntCases]
  | sc :: more => by
    rw [eraseCases, mapDebugCases, cntCases, cntCases, List.toList_toArray,
      cntBody_erase sc.body.toList, cntCases_erase more]
termination_by cs => (sizeOf cs, 0)
decreasing_by
  all_goals simp_wf
  all_goals try simp only [sizeOf_toList]
  all_goals (try have := sizeOf_case_body sc); omega

end

end Count

theorem regUse_erase (a : InstId) (i : Inst) : regUse a (eraseInst i).op = regUse a i.op := by
  obtain ⟨id, ty, op⟩ := i
  cases op <;> simp only [eraseInst, mapDebugInst, regUse]
  case switchBr v cs e =>
    exact congrArg (clearOf a v && ·) (by
      simpa only [List.toList_toArray] using eraseCases_all cs.toList (fun items ranges =>
        items.toList.all (clearOf a ·) && ranges.toList.all (fun x => clearOf a x.1 && clearOf a x.2)))

theorem readUse_erase (a : InstId) (i : Inst) : readUse a (eraseInst i).op = readUse a i.op := by
  have h := regUse_erase a i
  obtain ⟨id, ty, op⟩ := i
  cases op <;> simp only [eraseInst, mapDebugInst] at h ⊢ <;> first | rfl | exact h

theorem onlyRead_erase (f : Func) : ∀ n b pt, onlyRead (eraseFunc f) n b pt = onlyRead f n b pt
  | 0, _, _ => rfl
  | n + 1, b, pt => by
    rw [onlyRead_succ, onlyRead_succ]
    simp only [onlyRead_erase f n]
    simp only [Func.withBody, List.toList_toArray]
    refine congrArg (· == 0) (cntBody_erase _ (fun i => !(readUse b i.op || (copyPart f b pt i &&
      onlyRead f n i.id i.ty))) (fun i => ?_) _)
    have hr := readUse_erase b i
    obtain ⟨id, ty, op⟩ := i
    cases op <;> simp only [eraseInst, mapDebugInst] at hr ⊢ <;>
      first | rfl | (rw [hr]; rfl) | simp only [hr, copyPart, Bool.false_and]

/-- Debug definition IDs do not make a local a read-only copy, nor keep it from being one. -/
theorem copyAlloc_erase (f : Func) (a : InstId) (pt : TyId) :
    copyAlloc (eraseFunc f) a pt = copyAlloc f a pt := by
  have hs : ∀ i, copyStore a (eraseInst i).op = copyStore a i.op := fun ⟨_, _, op⟩ => by
    cases op <;> simp only [eraseInst, mapDebugInst, copyStore, copyCast]
  have hc : ∀ i, copyCast a (eraseInst i).op = copyCast a i.op := fun ⟨_, _, op⟩ => by
    cases op <;> simp only [eraseInst, mapDebugInst, copyStore, copyCast]
  have hu : ∀ i, copyUse (eraseFunc f) a pt (eraseInst i) = copyUse f a pt i := fun i => by
    have hr := readUse_erase a i
    have h1 := hs i
    have h2 := hc i
    obtain ⟨id, ty, op⟩ := i
    unfold copyUse otherUse
    rw [h1, h2]
    cases op <;> simp only [eraseInst, mapDebugInst, copyPtr, pointee_withBody, tyOf_withBody] at hr ⊢ <;>
      first | rfl | exact congrArg _ hr
  have ho := onlyRead_erase f (f.types.size + 1)
  simp only [copyAlloc_eq, Func.withBody, List.toList_toArray] at ho ⊢
  rw [cntBody_erase _ (fun i => copyStore a i.op) hs,
    cntBody_erase _ (fun i => !copyUse f a pt i) (fun i => congrArg _ (hu i)),
    cntBody_erase _ (fun i => copyCast a i.op && !onlyRead f (f.types.size + 1) i.id i.ty)
      fun i => by
        rw [hc i, ho]
        obtain ⟨id, ty, op⟩ := i
        cases op <;> simp only [eraseInst, mapDebugInst, copyCast, Bool.false_and]]
  rfl

mutual

theorem allocsBody_erase : ∀ l, allocsBody (eraseBody l) = allocsBody l
  | [] => by simp only [eraseBody, mapDebugBody]
  | i :: rest => by
    rw [eraseBody, mapDebugBody, allocsBody, allocsBody, allocsInst_erase i, allocsBody_erase rest]
termination_by l => (sizeOf l, 0)

theorem allocsInst_erase (i : Inst) : allocsInst (eraseInst i) = allocsInst i := by
  obtain ⟨id, ty, op⟩ := i
  cases op <;> simp only [eraseInst, mapDebugInst] <;> unfold allocsInst <;> simp only
  case block b | loop b | «try» _ b | tryPtr _ b => exact allocsBody_erase b.toList
  case condBr v t e => exact congr (congrArg _ (allocsBody_erase t.toList)) (allocsBody_erase e.toList)
  case switchBr v cs e | loopSwitchBr v cs e =>
    exact congr (congrArg _ (allocsCases_erase cs.toList)) (allocsBody_erase e.toList)
termination_by (sizeOf i, 1)
decreasing_by
  all_goals simp_wf
  all_goals try simp only [sizeOf_toList]
  all_goals omega

theorem allocsCases_erase : ∀ cs, allocsCases (eraseCases cs) = allocsCases cs
  | [] => by simp only [eraseCases, mapDebugCases]
  | sc :: more => by
    rw [eraseCases, mapDebugCases, allocsCases, allocsCases, List.toList_toArray,
      allocsBody_erase sc.body.toList, allocsCases_erase more]
termination_by cs => (sizeOf cs, 0)
decreasing_by
  all_goals simp_wf
  all_goals try simp only [sizeOf_toList]
  all_goals (try have := sizeOf_case_body sc); omega

end

/-- Debug definition IDs do not change a function's stack blocks. -/
theorem slotsOf_erase (f : Func) : slotsOf (eraseFunc f) = slotsOf f := by
  simp only [slotsOf, show (eraseFunc f).body.toList = eraseBody f.body.toList from rfl, allocsBody_erase]
  exact congrArg (List.filterMap · _) (funext fun i =>
    slotOf_withBody f _ (regAlloc_erase f i.id) (copyAlloc_erase f i.id i.ty))

section Run
variable {M : Type → Type} {Tgt : Type} [Monad M] [LawfulMonad M] [∀ α, Lean.Order.CCPO (M α)]
  [Lean.Order.MonoBind M] [MonadExceptOf Zig.Error M] [BodyMonad M Tgt] [LawfulBody M]

theorem allocVal?_erase (f : Func) (slots : List (InstId × Zig.Ptr)) (i : Inst) :
    allocVal? (eraseFunc f) slots i = allocVal? f slots i := by
  simp only [allocVal?, copyAlloc_erase]

theorem execBody_erase (c : Ctx M) : ∀ l env,
    execBody (eraseCtx c) (eraseBody l) env = execBody c l env := by
  apply execBody.induct c
    (motive2 := fun i rest env =>
      execInst (eraseCtx c) (eraseInst i) (eraseBody rest) env = execInst c i rest env)
    (motive3 := fun s w x cs el env =>
      execSwitch (eraseCtx c) s x (eraseCases cs) (eraseBody el.toList).toArray env =
        execSwitch c s x cs el env)
    (motive4 := fun id body env =>
      execLoop (eraseCtx c) id (eraseBody body.toList).toArray env = execLoop c id body env)
  case case1 => intros; simp only [eraseBody, mapDebugBody, execBody]
  case case2 =>
    intro i rest env ih
    simp only [eraseBody, mapDebugBody, execBody]
    exact ih
  case case29 =>
    intro s w x el env ih
    simpa only [eraseCases, mapDebugCases, execSwitch, List.toList_toArray] using ih
  case case30 =>
    intro s w x sc more el env ihb ihm
    simp only [eraseCases, mapDebugCases, execSwitch, ihb, ihm]
    rfl
  case case31 =>
    intro id body env ih
    simp only [execLoop, iteration_withBody, ih]
  all_goals
    intro i
    obtain ⟨id, ty, op⟩ := i
    intro rest env
    intros
    simp only at *
    subst_vars
    simp_all only [eraseInst, mapDebugInst, eraseCtx, execInst,
      regAlloc_erase, allocVal?_erase, refStore_withBody, operand_withBody, cellVal_withBody, errUnionOperand_withBody,
      sliceOperand_withBody, indexOperand_withBody, itemLayout_withBody, tyOf_withBody,
      pointee_withBody, layoutOf_withBody, ptrAlignOf_withBody, evalStep_withBody, evalMem_withBody,
      retLoadVal_withBody, ite_true, ite_false, Bool.false_eq_true]
    try rfl
  case case28 =>
    cases op <;> simp_all <;> try rfl

theorem execFunc_erase (prog : Prog) (call : Oracle M) (f : Func) (args : List Value) :
    execFunc prog call (eraseFunc f) args = execFunc prog call f args := by
  refine (execFunc_of_body (r := .eq) prog call f (eraseBody f.body.toList).toArray args
    (slotsOf_erase f) fun slots => ?_).symm
  exact congrArg (StateT.run · ({} : Frame))
    (execBody_erase ⟨prog, f, args, call, fun _ => none, slots⟩ f.body.toList fun _ => none).symm

theorem execFunc_of_erase_eq (prog : Prog) (call : Oracle M) (f g : Func) (args : List Value)
    (h : eraseFunc f = eraseFunc g) : execFunc prog call f args = execFunc prog call g args := by
  calc
    execFunc prog call f args = execFunc prog call (eraseFunc f) args := (execFunc_erase prog call f args).symm
    _ = execFunc prog call (eraseFunc g) args := congrArg (fun k => execFunc prog call k args) h
    _ = execFunc prog call g args := execFunc_erase prog call g args

/-- Keep shared metadata opaque while checking the actual bodies. The conclusion is the
same full execution equality; the certificate discharges the body-erasure equality. -/
theorem execFunc_of_body_erase_eq (prog : Prog) (call : Oracle M) (metadata : Func)
    (before after : Array Inst) (args : List Value)
    (h : eraseBody before.toList = eraseBody after.toList) :
    execFunc prog call { metadata with body := before } args =
      execFunc prog call { metadata with body := after } args := by
  apply execFunc_of_erase_eq
  exact congrArg (fun body => { metadata with body := body.toArray }) h

/-- One generic preservation theorem for every reified function and debug-ID map.
Actual Raw snapshots are bound to this map by native evidence, never per-case re-proofs.
The equality may hold vacuously when both executions are stuck outside Sem's fragment
or because a reference cannot be resolved; it does not prove defined execution. -/
theorem execFunc_mapDebugArray (prog : Prog) (call : Oracle M) (f : Func) (rename : InstId → InstId)
    (args : List Value) :
    execFunc prog call f args = execFunc prog call { f with body := mapDebugArray rename f.body } args := by
  exact execFunc_of_body_erase_eq prog call f f.body _ args (erase_mapDebugArray rename f.body)

end Run

end Air2Lean.DebugIds
