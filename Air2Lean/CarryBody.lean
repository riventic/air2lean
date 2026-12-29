import Air2Lean.CarryStep
import Air2Lean.SemFree

/-!
# Carried values: one body (V02)

`Retype.Plan` says which instructions, arguments and results of a function carry their value as bytes, and
`retypeBody` gives these instructions the type of the bytes (`carriedId`). `Retype.ok` decides, instruction by
instruction, that a body only does with such a value what the bytes do as well: load it, store it, read a field or an
item of it, pass it on, return it. `body_sim` then relates the two bodies (`DefS`): whenever the one before ends
without `.illegal` or `.unspecified`, the one after ends alike, with the bytes of the value and the same memory.
-/

namespace Air2Lean

/-- `f` with another body and signature and the same types: what the carry step changes. -/
def Func.withCarried (f : Func) (b : Array Inst) (ps : Array TyId) (r : TyId) (raw : RawValues := f.raw) : Func :=
  { f with body := b, params := ps, ret := r, raw }

namespace Sem

open Zig

/-! ## A function reads its body and its signature only where it starts and ends -/

section WithCarried
variable (f : Func) (b : Array Inst) (ps : Array TyId) (r : TyId) (raw : RawValues)

theorem evalMem_withCarried (env : Env) (i : Inst) :
    evalMem (f.withCarried b ps r raw) env i = evalMem f env i := by
  obtain ⟨id, ty, op⟩ := i
  cases op <;> rfl

theorem evalStep_withCarried (env : Env) (i : Inst) :
    (evalStep (f.withCarried b ps r raw) env i : SM Value) = evalStep f env i := by
  obtain ⟨id, ty, op⟩ := i
  cases op <;> rfl

theorem evalOs_withCarried (env : Env) (fn : OsFn) (args : List Val) :
    (evalOs (f.withCarried b ps r raw) env fn args : SM Value) = evalOs f env fn args := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨e, _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩⟩⟩⟩⟩ <;> cases fn <;> rfl

theorem cellWrite_withCarried : cellWrite (f.withCarried b ps r raw) = cellWrite f := by
  have h : Value.setPart (f.withCarried b ps r raw) = Value.setPart f := by
    funext w p
    induction p with
    | nil => rfl
    | cons k p ih => funext t v; simp only [Value.setPart, ih]; rfl
  funext t c x p
  cases p <;> simp only [cellWrite, h] <;> rfl

theorem valOkIn_withCarried (n : Nat) (t : TyId) (v : Value) :
    valOkIn (f.withCarried b ps r raw) n t v = valOkIn f n t v := by
  induction n generalizing t v with
  | zero => rfl
  | succ n ih =>
    simp only [Func.withCarried] at ih
    simp only [valOkIn, Func.withCarried]
    split <;> (try rw [ih]) <;> (try simp only [ih]) <;> rfl

theorem argsOk_withCarried (ts : List TyId) (args : List Value) :
    argsOk (f.withCarried b ps r raw) ts args = argsOk f ts args := by
  induction ts generalizing args with
  | nil => cases args <;> rfl
  | cons t ts ih =>
    cases args with
    | nil => rfl
    | cons v vs => simp only [argsOk, valOkIn_withCarried, ih]; rfl

end WithCarried

/-! ## The renaming that changes no name -/

mutual

theorem renVal_id : ∀ v, Renumber.renVal _root_.id v = v
  | .agg t ⟨elems⟩ => by simp only [Renumber.renVal, renParts_id elems]
  | .optSome t v | .errUnionOk t v | .unionVal t _ v => by simp only [Renumber.renVal, renVal_id v]
  | .sliceConst t p n => by simp only [Renumber.renVal, renVal_id p, renVal_id n]
  | .inst _ | .int .. | .enumTag .. | .float .. | .bool _ | .void | .optNull _ | .err .. | .errUnionErr .. | .undef _
  | .func .. | .ptrConst .. | .ptrNull _ | .ptrOther .. | .ptrInt .. => rfl

theorem renParts_id : ∀ l, Renumber.renParts _root_.id l = l
  | [] => rfl
  | v :: vs => by simp only [Renumber.renParts, renVal_id v, renParts_id vs]

end

theorem renVal_id' : Renumber.renVal _root_.id = _root_.id := funext renVal_id

theorem renFlat_id (op : Op) : Renumber.renFlat _root_.id op = op := by
  have hl : Renumber.renLane _root_.id = _root_.id := by
    funext l; cases l <;> simp only [Renumber.renLane, renVal_id, _root_.id]
  have ha : Renumber.renAsm _root_.id = _root_.id := by
    funext o; simp only [Renumber.renAsm, renVal_id', Option.map_id, _root_.id]
  cases op <;> simp only [Renumber.renFlat, renVal_id, renVal_id', hl, ha, Array.map_id, Option.map_id, _root_.id]

namespace Retype

/-! ## The plan -/

/-- The shapes of the arguments and of the result that a function takes and gives as bytes; `none`: the value. -/
structure Sig where
  params : List (Option Shape)
  ret : Option Shape
  deriving DecidableEq, Repr

structure Plan where
  /-- The instructions that give bytes, each with the type of its value. -/
  ids : List (InstId × TyId)
  /-- The arguments and stack locals that carried values are loaded from and stored to. -/
  ptrs : List InstId
  /-- The signatures of the functions that take or give bytes. -/
  sigs : List (String × Sig)
  /-- The signature of the function itself. -/
  me : Sig
  deriving Repr

namespace Plan
variable (P : Plan) (f : Func)

def at? (x : InstId) : Option TyId := P.ids.lookup x

/-- The type of the value that the operand carries; `none`: the operand is the value. -/
def of? : Val → Option TyId
  | .inst x => P.at? x
  | _ => none

def plain (v : Val) : Bool := (P.of? v).isNone

def isPtr : Val → Bool
  | .inst x => P.ptrs.contains x
  | _ => false

/-- The shape of the instruction's value, if it gives bytes. -/
def sh (x : InstId) : Option Shape := (P.at? x).bind (shape? f)

def shOf (v : Val) : Option Shape := (P.of? v).bind (shape? f)

def ty (x : InstId) (t : TyId) : TyId := if (P.at? x).isSome then carriedId f t else t

/-- Every carried type has a shape. -/
def wf : Bool := P.ids.all fun (_, t) => (shape? f t).isSome

end Plan

mutual

/-- The body with the type of the bytes at every instruction of the plan. -/
def retypeBody (P : Plan) (f : Func) : List Inst → List Inst
  | [] => []
  | i :: rest => retypeInst P f i :: retypeBody P f rest
termination_by l => (sizeOf l, 0)

def retypeInst (P : Plan) (f : Func) (i : Inst) : Inst :=
  { i with
    ty := P.ty f i.id i.ty
    op := match _h : i.op with
      | .block b => .block (retypeBody P f b.toList).toArray
      | .loop b => .loop (retypeBody P f b.toList).toArray
      | .condBr v t e => .condBr v (retypeBody P f t.toList).toArray (retypeBody P f e.toList).toArray
      | .switchBr v cs e => .switchBr v (retypeCases P f cs.toList).toArray (retypeBody P f e.toList).toArray
      | .loopSwitchBr v cs e => .loopSwitchBr v (retypeCases P f cs.toList).toArray (retypeBody P f e.toList).toArray
      | .«try» v b => .«try» v (retypeBody P f b.toList).toArray
      | .tryPtr v b => .tryPtr v (retypeBody P f b.toList).toArray
      | op => op }
termination_by (sizeOf i, 1)
decreasing_by
  all_goals
    obtain ⟨id, ty, op⟩ := i
    simp only at _h
    subst _h
    simp_wf
    try simp only [sizeOf_toList]
    omega

def retypeCases (P : Plan) (f : Func) : List SwitchCase → List SwitchCase
  | [] => []
  | sc :: more => { sc with body := (retypeBody P f sc.body.toList).toArray } :: retypeCases P f more
termination_by cs => (sizeOf cs, 0)
decreasing_by
  all_goals simp_wf
  all_goals try simp only [sizeOf_toList]
  all_goals (try have := sizeOf_case_body sc); omega

end

/-! ## The bodies that the theorem is about -/

/-- The operands of a case are values. -/
def caseOk (P : Plan) (sc : SwitchCase) : Bool :=
  sc.items.toList.all P.plain && sc.ranges.toList.all fun r => P.plain r.1 && P.plain r.2

/-- An index that an instruction or an integer constant gives. -/
def idxOk (P : Plan) : Val → Bool
  | .inst x => (P.at? x).isNone
  | .int .. => true
  | _ => false

/-- A read of the part `r` of `s` as the instruction's own type `t` has it. -/
def partOk (f : Func) (t : TyId) (r : Option Shape) : Bool := r.isSome && shape? f t == r

/-- Does the function, whose body and signature `g` has after the step, do with its carried values at `i` only what the
bytes do as well? -/
def ok (P : Plan) (f g : Func) (i : Inst) : Bool :=
  (match P.at? i.id with | none => true | some t => t == i.ty) &&
  (!P.ptrs.contains i.id || ((P.at? i.id).isNone && f.ptrTy i.ty &&
    match i.op with | .arg _ | .alloc => true | _ => false)) &&
  match i.op with
  | .arg k => P.me.params[k]? == some (P.sh f i.id)
  | .block _ => true
  | .br t v => P.of? v == P.at? t
  | .ret v => P.shOf f v == P.me.ret
  | .alloc => (P.at? i.id).isNone && regAlloc g i.id i.ty == regAlloc f i.id i.ty &&
      copyAlloc g i.id i.ty == copyAlloc f i.id i.ty &&
      (!P.ptrs.contains i.id || (!regAlloc f i.id i.ty && !copyAlloc f i.id i.ty))
  | .load p => P.plain p && ((P.at? i.id).isNone || P.isPtr p)
  | .store p v => (P.at? i.id).isNone && P.plain p && (P.plain v || P.isPtr p)
  | .structFieldVal a k => match P.of? a with
    | none => (P.at? i.id).isNone
    | some t => partOk f i.ty ((shape? f t).bind (·.field? k))
  | .arrayElemVal a idx => match P.of? a with
    | none => (P.at? i.id).isNone && P.plain idx
    | some t => idxOk P idx && partOk f i.ty ((shape? f t).bind (·.item?))
  | .call (.func n _ _) args => (panicOf? n).isSome ||
      match P.sigs.lookup n with
      | some s => (boundFn? f n).isNone && (f.abiCall? n none).isNone && args.toList.map (P.shOf f) == s.params &&
          P.sh f i.id == s.ret
      | none => (P.at? i.id).isNone && args.toList.all P.plain
  | .call .. => false
  | .retLoad p => P.me.ret.isNone && P.plain p
  | .switchBr v cs _ | .loopSwitchBr v cs _ => (P.at? i.id).isNone && P.plain v && cs.toList.all (caseOk P)
  | op => (P.at? i.id).isNone && (Renumber.topVals op).all P.plain

/-! ## The relations -/

/-- What an instruction gives before and after, by the shape that it has in the plan. -/
def ExitRel (P : Plan) (f : Func) : Exit → Exit → Prop
  | .br t v, .br t' w => t = t' ∧ HeldAs (P.sh f t) v w
  | .rep t, .rep t' => t = t'
  | .ret v, .ret w => HeldAs P.me.ret v w
  | _, _ => False

/-- The environments: the same value, or a value and its bytes; an address of the plan is one of memory. -/
structure EnvRel (P : Plan) (f : Func) (E E' : Env) : Prop where
  plain : ∀ x, P.at? x = none → E' x = E x
  held : ∀ x t, P.at? x = some t → (E x = none ∧ E' x = none) ∨
    ∃ v w, E x = some (t, v) ∧ E' x = some (carriedId f t, w) ∧ HeldAs (shape? f t) v w
  ptr : ∀ x, P.ptrs.contains x = true → ∀ t v, E x = some (t, v) → f.ptrTy t = true ∧ v.noCell = true

/-- Arguments before and after. -/
inductive HeldAll : List (Option Shape) → List Value → List Value → Prop
  | nil : HeldAll [] [] []
  | cons {s ss v vs w ws} (h : HeldAs s v w) (t : HeldAll ss vs ws) : HeldAll (s :: ss) (v :: vs) (w :: ws)

/-- The callees: a function of the plan takes and gives values and their bytes, any other one the same values. -/
def OracleRel (P : Plan) (o o' : Oracle) : Prop := ∀ n, match P.sigs.lookup n with
  | some s => ∀ vs ws, HeldAll s.params vs ws → DefM (HeldAs s.ret) (o n vs) (o' n ws)
  | none => ∀ vs, DefM (· = ·) (o n vs) (o' n vs)

theorem HeldAll.get {ss : List (Option Shape)} {vs ws : List Value} (h : HeldAll ss vs ws) :
    ∀ {k : Nat} {s : Option Shape}, ss[k]? = some s →
      (vs[k]? = none ∧ ws[k]? = none) ∨ ∃ v w, vs[k]? = some v ∧ ws[k]? = some w ∧ HeldAs s v w := by
  induction h with
  | nil => intro k s hs; cases hs
  | cons h _ ih =>
    intro k s hs
    cases k with
    | zero => cases hs; exact .inr ⟨_, _, rfl, rfl, h⟩
    | succ k => exact ih hs

section Steps
variable {P : Plan} {f : Func} {E E' : Env} (h : EnvRel P f E E')
include h

theorem operand_plain {v : Val} (hv : P.plain v = true) : operand f E' v = operand f E v := by
  cases v <;> first
    | rfl
    | (simp only [operand, h.plain _ (Option.isNone_iff_eq_none.1 hv)])

theorem operandTy_plain {v : Val} (hv : P.plain v = true) :
    operandTy E' v = operandTy E v := by
  cases v <;> first
    | rfl
    | (simp only [operandTy, h.plain _ (Option.isNone_iff_eq_none.1 hv)])

theorem same_plain {v : Val} (hv : P.plain v = true) : SameVal f E' E v v :=
  ⟨operand_plain h hv, operandTy_plain h hv⟩

theorem agree_plain {v : Val} (hv : P.plain v = true) : Renumber.Agree _root_.id f E' E v := by
  unfold Renumber.Agree
  rw [renVal_id]
  exact same_plain h hv

theorem evalMem_plain (id : InstId) (ty : TyId) {op : Op} (hv : (Renumber.topVals op).all P.plain = true) :
    evalMem f E' ⟨id, ty, op⟩ = evalMem f E ⟨id, ty, op⟩ := by
  have := Renumber.evalMem_congr _root_.id f E' E id id ty op fun v hm => agree_plain h (List.all_eq_true.1 hv v hm)
  rwa [renFlat_id] at this

theorem evalStep_plain (id : InstId) (ty : TyId) {op : Op} (hv : (Renumber.topVals op).all P.plain = true) :
    (evalStep f E' ⟨id, ty, op⟩ : SM Value) = evalStep f E ⟨id, ty, op⟩ := by
  have := Renumber.evalStep_congr (M := MemM) _root_.id f E' E id id ty op fun v hm =>
    agree_plain h (List.all_eq_true.1 hv v hm)
  rwa [renFlat_id] at this

theorem cellVal_plain {v : Val} (hv : P.plain v = true) : cellVal f E' v = cellVal f E v := by
  cases v <;> first
    | rfl
    | simp only [cellVal, operand_plain h hv]

theorem refStore_plain {p v : Val} (hp : P.plain p = true) (hv : P.plain v = true) :
    refStore f E' p v = refStore f E p v := by
  simp only [refStore, operand_plain h hv, operandTy_plain h hp, operandTy_plain h hv]

theorem caseHit_plain (x : Value) {sc : SwitchCase} (hs : caseOk P sc = true) (b : Array Inst) :
    caseHit f E' x { sc with body := b } = caseHit f E x sc := by
  simp only [caseOk, Bool.and_eq_true] at hs
  have := caseHit_congr (f := f) (E₁ := E') (E₂ := E) _root_.id x sc b
    (fun v hv => same_plain h (List.all_eq_true.1 hs.1 v hv)) fun r hr => by
      have := List.all_eq_true.1 hs.2 r hr
      simp only [Bool.and_eq_true] at this
      exact ⟨same_plain h this.1, same_plain h this.2⟩
  simpa only [_root_.id, Prod.eta, Array.map_id', Array.map_id] using this

/-- An operand before and after. -/
theorem operand_held (v : Val) : DefR (HeldAs (P.shOf f v)) (operand f E v) (operand f E' v) := by
  by_cases hv : P.plain v = true
  · have hs : P.shOf f v = none := by simp only [Plan.shOf, Option.isNone_iff_eq_none.1 hv, Option.bind_none]
    rw [operand_plain h hv, hs]
    exact DefR.refl _
  · cases v with
    | inst x =>
      cases hx : P.at? x with
      | none => exact absurd (by simp only [Plan.plain, Plan.of?, hx, Option.isNone_none]) hv
      | some t =>
        simp only [Plan.shOf, Plan.of?, hx, Option.bind_some, operand]
        rcases h.held x t hx with ⟨h₁, -⟩ | ⟨v, w, h₁, h₂, hh⟩
        · rw [h₁]; exact .stuck
        · rw [h₁, h₂]; exact .pure hh
    | _ => exact absurd rfl hv

theorem operands_held : ∀ l : List Val,
    DefR (HeldAll (l.map (P.shOf f))) (l.mapM (operand f E)) (l.mapM (operand f E'))
  | [] => by simp only [List.mapM_nil, List.map_nil]; exact .pure .nil
  | v :: l => by
    simp only [List.mapM_cons, List.map_cons]
    exact .bind (operand_held h v) fun _ _ hv => .bind (operands_held l) fun _ _ hl => .pure (.cons hv hl)

theorem operands_plain {l : List Val} (hl : l.all P.plain = true) :
    l.mapM (operand f E') = l.mapM (operand f E) :=
  mapM_agree _ _ l fun v hv => operand_plain h (List.all_eq_true.1 hl v hv)

/-- The value of an instruction in the two environments. -/
theorem EnvRel.set {x : InstId} {t : TyId} {v w : Value} (ht : ∀ u, P.at? x = some u → u = t)
    (hv : HeldAs (P.sh f x) v w) (hp : P.ptrs.contains x = true → f.ptrTy t = true ∧ v.noCell = true) :
    EnvRel P f (E.set x t v) (E'.set x (P.ty f x t) w) where
  plain y hy := by
    simp only [Env.set]
    split
    · next e =>
      subst e
      simp only [Plan.sh, hy, Option.bind_none, HeldAs] at hv
      simp only [Plan.ty, hy, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hv]
    · exact h.plain y hy
  held y u hy := by
    simp only [Env.set]
    split
    · next e =>
      subst e
      cases ht u hy
      simp only [Plan.sh, hy, Option.bind_some] at hv
      exact .inr ⟨v, w, rfl, by simp only [Plan.ty, hy, Option.isSome_some, ↓reduceIte], hv⟩
    · exact h.held y u hy
  ptr y hy u v' := by
    simp only [Env.set]
    split
    · next e => subst e; intro he; cases he; exact hp hy
    · exact h.ptr y hy u v'

/-- A store through the address of a read-only copy. -/
theorem EnvRel.hold {p : Val} (hp : P.plain p = true) {held : Option Value}
    (hn : ∀ w, held = some w → P.isPtr p = false) : EnvRel P f (E.hold p held) (E'.hold p held) := by
  cases held with
  | none => exact h
  | some w =>
    cases p with
    | inst a =>
      have ha : P.at? a = none := Option.isNone_iff_eq_none.1 hp
      have hq : P.ptrs.contains a = false := hn w rfl
      refine ⟨fun y hy => ?_, fun y u hy => ?_, fun y hy u v => ?_⟩ <;> simp only [Env.hold] <;> split
      · rw [h.plain a ha]
      · exact h.plain y hy
      · next e => subst e; rw [ha] at hy; cases hy
      · exact h.held y u hy
      · next e => subst e; rw [hq] at hy; cases hy
      · exact h.ptr y hy u v
    | _ => exact h

end Steps

/-! ## Loads and stores of a carried value -/

/-- The step of a `load` through an address of memory. -/
theorem load_ptr {f : Func} {E : Env} {x : InstId} {tp : TyId} {q : Value} (hx : E x = some (tp, q))
    (ht : f.ptrTy tp = true) (hq : q.noCell = true) (id : InstId) (ty : TyId) :
    (do match ← liftR (operand f E (.inst x)) with
        | .cell k _ path => liftR (cellRead f ty ((← get).cells k) path)
        | .ref t v => liftR (if t = ty then pure v else stuck)
        | _ => liftMem (evalMem f E ⟨id, ty, .load (.inst x)⟩) : SM Value) =
      StateT.lift (StateT.lift (ptrOperand f E (.inst x)) >>= fun qa => loadAs f ty qa.1 qa.2) := by
  have hm : evalMem f E ⟨id, ty, .load (.inst x)⟩ =
      StateT.lift (ptrOperand f E (.inst x)) >>= fun qa => loadAs f ty qa.1 qa.2 := by
    have hp : (operandTy E (.inst x)).bind (place? f) = none := by
      simp only [operandTy, hx, Option.map_some, Option.bind_some, place?_ptrTy ht]
    simp only [evalMem, hp]
  rw [hm]
  simp only [operand, hx]
  cases q <;> first | exact absurd hq Bool.false_ne_true | (funext fr m; rfl)

theorem lift_drop {α β γ : Type} (x : MemM α) (k : α → MemM Unit) (b : β) (c : γ) :
    (liftMem (x >>= fun a => k a >>= fun _ => pure b) >>= fun _ => pure c : SM γ) =
      StateT.lift (x >>= k) >>= fun _ => pure c := by
  show (StateT.lift (x >>= fun a => k a >>= fun _ => pure b) >>= fun _ => pure c : SM γ) = _
  refine StateT.ext fun fr => ?_
  simp

/-- The step of a `store` through an address of memory. -/
theorem store_ptr {f : Func} {E : Env} {x : InstId} {tp : TyId} {q : Value} (hx : E x = some (tp, q))
    (ht : f.ptrTy tp = true) (hq : q.noCell = true) (id : InstId) (ty : TyId) (v : Val) :
    (do match ← liftR (operand f E (.inst x)) with
        | .cell k pt path => do
          let x ← liftR (cellVal f E v)
          let w ← liftR (cellWrite f pt ((← get).cells k) x path)
          modify (·.setCell k w)
          pure none
        | .refNew => some <$> liftR (refStore f E (.inst x) v)
        | _ => do let _ ← liftMem (evalMem f E ⟨id, ty, .store (.inst x) v⟩); pure none : SM (Option Value)) =
      StateT.lift (StateT.lift (ptrOperand f E (.inst x)) >>= fun qa => storeAs f E qa.1 qa.2 v) >>= fun _ => pure none := by
  have hm : evalMem f E ⟨id, ty, .store (.inst x) v⟩ =
      StateT.lift (ptrOperand f E (.inst x)) >>= fun qa => (storeAs f E qa.1 qa.2 v >>= fun _ => pure .void) := by
    have hp : (operandTy E (.inst x)).bind (place? f) = none := by
      simp only [operandTy, hx, Option.map_some, Option.bind_some, place?_ptrTy ht]
    simp only [evalMem, hp]
  have hs : (liftMem (evalMem f E ⟨id, ty, .store (.inst x) v⟩) >>= fun _ => pure none : SM (Option Value)) =
      StateT.lift (StateT.lift (ptrOperand f E (.inst x)) >>= fun qa => storeAs f E qa.1 qa.2 v) >>= fun _ => pure none := by
    rw [hm]
    exact lift_drop _ _ _ _
  rw [← hs]
  simp only [operand, hx]
  cases q <;> first | exact absurd hq Bool.false_ne_true | (funext fr m; rfl)

theorem storeAs_none {f : Func} {E : Env} {x : InstId} (hx : E x = none) (q : Zig.Ptr) (a : Nat) :
    storeAs f E q a (.inst x) = StateT.lift stuck := by
  simp only [storeAs, operand, operandTy, hx, undefIn, nanIn, Bool.and_false, Bool.or_false, Bool.false_eq_true,
    ↓reduceIte, Option.map_none]
  rfl

section Held
variable {P : Plan} {f : Func} {E E' : Env} (h : EnvRel P f E E')
include h

/-- A carried value before and after. -/
theorem held_shape (hwf : P.wf f = true) {x : InstId} {t : TyId} (hx : P.at? x = some t) :
    ∃ s, shape? f t = some s ∧ ShapeOf f t s ∧ ((E x = none ∧ E' x = none) ∨
      ∃ v, E x = some (t, v) ∧ s.ok v = true ∧ E' x = some (carriedId f t, .bytes (s.enc.encode v))) := by
  have hs : (shape? f t).isSome = true := by
    have : (x, t) ∈ P.ids := by
      unfold Plan.at? at hx
      obtain ⟨l₁, l₂, he, -⟩ := List.lookup_eq_some_iff.1 hx
      rw [he]; simp
    exact List.all_eq_true.1 hwf _ this
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hs
  refine ⟨s, hs, shape?_of hs, ?_⟩
  rcases h.held x t hx with h₁ | ⟨v, w, h₁, h₂, hh⟩
  · exact .inl h₁
  · rw [hs] at hh
    obtain ⟨hv, rfl⟩ := hh
    exact .inr ⟨v, h₁, hv, h₂⟩

/-- **A load** of a carried value. -/
theorem load_held {x : InstId} (hp : P.isPtr (.inst x) = true) (hpl : P.plain (.inst x) = true) (id : InstId)
    {ty : TyId} {s : Shape} (hs : ShapeOf f ty s) :
    DefS (HeldAs (some s))
      (do match ← liftR (operand f E (.inst x)) with
        | .cell k _ path => liftR (cellRead f ty ((← get).cells k) path)
        | .ref t v => liftR (if t = ty then pure v else stuck)
        | _ => liftMem (evalMem f E ⟨id, ty, .load (.inst x)⟩) : SM Value)
      (do match ← liftR (operand f E' (.inst x)) with
        | .cell k _ path => liftR (cellRead f (carriedId f ty) ((← get).cells k) path)
        | .ref t v => liftR (if t = carriedId f ty then pure v else stuck)
        | _ => liftMem (evalMem f E' ⟨id, carriedId f ty, .load (.inst x)⟩) : SM Value) := by
  cases hx : E x with
  | none =>
    simp only [operand, hx]
    exact DefS.bind (R := fun _ _ => False) (DefS.stuck _) fun _ _ h => h.elim
  | some q =>
    obtain ⟨tp, q⟩ := q
    have hx' : E' x = some (tp, q) := by rw [h.plain x (Option.isNone_iff_eq_none.1 hpl), hx]
    obtain ⟨ht, hq⟩ := h.ptr x hp tp q hx
    rw [load_ptr hx ht hq, load_ptr hx' ht hq]
    have hpo : ptrOperand f E' (.inst x) = ptrOperand f E (.inst x) := by
      simp only [ptrOperand, operandTy, operand, hx, hx']
    rw [hpo]
    exact .lift (.bind_same fun qa => loadAs_held hs qa.1 qa.2)

/-- **A store** of a carried value. -/
theorem store_held (hwf : P.wf f = true) {x y : InstId} {t : TyId} (hp : P.isPtr (.inst x) = true)
    (hpl : P.plain (.inst x) = true) (hy : P.at? y = some t) (id : InstId) (ty : TyId) :
    DefS (fun u w => u = none ∧ w = none)
      (do match ← liftR (operand f E (.inst x)) with
        | .cell k pt path => do
          let x ← liftR (cellVal f E (.inst y))
          let w ← liftR (cellWrite f pt ((← get).cells k) x path)
          modify (·.setCell k w)
          pure none
        | .refNew => some <$> liftR (refStore f E (.inst x) (.inst y))
        | _ => do let _ ← liftMem (evalMem f E ⟨id, ty, .store (.inst x) (.inst y)⟩); pure none : SM (Option Value))
      (do match ← liftR (operand f E' (.inst x)) with
        | .cell k pt path => do
          let x ← liftR (cellVal f E' (.inst y))
          let w ← liftR (cellWrite f pt ((← get).cells k) x path)
          modify (·.setCell k w)
          pure none
        | .refNew => some <$> liftR (refStore f E' (.inst x) (.inst y))
        | _ => do let _ ← liftMem (evalMem f E' ⟨id, ty, .store (.inst x) (.inst y)⟩); pure none : SM (Option Value)) := by
  cases hx : E x with
  | none =>
    simp only [operand, hx]
    exact DefS.bind (R := fun _ _ => False) (DefS.stuck _) fun _ _ h => h.elim
  | some q =>
    obtain ⟨tp, q⟩ := q
    have hx' : E' x = some (tp, q) := by rw [h.plain x (Option.isNone_iff_eq_none.1 hpl), hx]
    obtain ⟨ht, hq⟩ := h.ptr x hp tp q hx
    rw [store_ptr hx ht hq, store_ptr hx' ht hq]
    have hpo : ptrOperand f E' (.inst x) = ptrOperand f E (.inst x) := by
      simp only [ptrOperand, operandTy, operand, hx, hx']
    rw [hpo]
    refine .bind (R := (· = ·)) (.lift (.bind_same fun qa => ?_)) fun _ _ _ => .pure ⟨rfl, rfl⟩
    obtain ⟨s, -, hs, he⟩ := held_shape h hwf hy
    rcases he with ⟨h₁, -⟩ | ⟨v, h₁, hv, h₂⟩
    · rw [storeAs_none h₁]; exact .stuck _
    · rw [storeAs_inst hs h₁ hv, storeAs_inst_carried hs.lt h₂]
      exact .refl _

/-- The type of a part that `partOk` accepts. -/
theorem part_cond {id : InstId} {ty : TyId} {r : Shape} (ht : ∀ u, P.at? id = some u → u = ty)
    (hr : shape? f ty = some r) :
    P.sh f id = (if (P.at? id).isSome then some r else none) ∧
      P.ty f id ty = if (P.at? id).isSome then carriedId f ty else ty := by
  cases hi : P.at? id with
  | none => simp [Plan.sh, Plan.ty, hi]
  | some u => cases ht u hi; simp [Plan.sh, Plan.ty, hi, hr]

/-- **A read of a field.** -/
theorem fieldVal_held (hwf : P.wf f = true) {x id : InstId} {t ty : TyId} {k : Nat} (hx : P.at? x = some t)
    (ht : ∀ u, P.at? id = some u → u = ty) (hr : partOk f ty ((shape? f t).bind (·.field? k)) = true) :
    DefS (HeldAs (P.sh f id)) (evalStep f E ⟨id, ty, .structFieldVal (.inst x) k⟩ : SM Value)
      (evalStep f E' ⟨id, P.ty f id ty, .structFieldVal (.inst x) k⟩) := by
  obtain ⟨s, hst, hs, he⟩ := held_shape h hwf hx
  simp only [partOk, hst, Option.bind_some, Bool.and_eq_true, beq_iff_eq] at hr
  obtain ⟨r, hk⟩ := Option.isSome_iff_exists.1 hr.1
  have hrt : shape? f ty = some r := hr.2.trans hk
  obtain ⟨h₁, h₂⟩ := part_cond h ht hrt
  rw [h₁, h₂]
  show DefS _ (StateT.lift (StateT.lift (evalPure f E _)) : SM Value) (StateT.lift (StateT.lift (evalPure f E' _)))
  refine .lift (.lift ?_)
  have hstr : structTy f t = true := by
    cases hs.kind with
    | int _ _ _ _ hs | bool _ hs | enum _ _ _ _ _ _ _ _ _ hs | items _ _ _ _ _ _ hs => subst hs; cases hk
    | fields cs hc _ =>
      have hc : partTys? f t = some cs := hc
      unfold partTys? at hc
      unfold structTy
      split at hc
      · next hty =>
        rw [hty]
        split at hc
        · cases hc
        · next hl => simp only [bne, hl, Bool.not_false, Bool.true_or]
      · next hty => rw [hty]
      · cases hc
  rcases he with ⟨h₁, -⟩ | ⟨v, h₁, hv, h₂⟩
  · simp only [evalPure, operandTy, operand, h₁, Option.map_none, Option.getD_none]
    exact .of_undefined _ (.inl (by split <;> (try split) <;> (try split) <;> rfl))
  · have hn : f.types[carriedId f t]? = none := types_carriedId
    have hn' := tyOf_none hn
    simp only [evalPure, operandTy, operand, h₁, h₂, Option.map_some, Option.getD_some, hstr, ↓reduceIte, pure_bind,
      show structTy f (carriedId f t) = false by simp only [structTy, hn],
      show unionTy f (carriedId f t) = false by simp [unionTy, hn, hn'],
      show untaggedUnion f (carriedId f t) = false by simp [untaggedUnion, hn, hn'], Bool.false_eq_true]
    exact field_held hs (shape?_of hrt) hk hv _

theorem errs_index {v : Val} (hv : idxOk P v = true) : Errs (indexOperand f E v) := by
  have ho : Errs (operand f E v) := by
    cases v <;> first
      | exact absurd hv Bool.false_ne_true
      | (simp only [operand]; split <;> first | exact .pure _ | (intro e he; cases he))
      | (simp only [operand, constVal]; repeat' split
         all_goals first | exact .pure _ | (intro e he; cases he))
  have hi : ∀ w (x : Value), Errs (x.asInt w) := fun w x => by
    unfold Value.asInt
    repeat' split
    all_goals first | exact .pure _ | (intro e he; cases he)
  unfold indexOperand
  refine ho.bind fun x => ?_
  split
  · exact (hi 32 x).bind fun _ => .pure _
  · exact hi 64 x

/-- **A read of an item.** -/
theorem itemVal_held (hwf : P.wf f = true) {x id : InstId} {t ty : TyId} {idx : Val} (hx : P.at? x = some t)
    (ht : ∀ u, P.at? id = some u → u = ty) (hi : idxOk P idx = true)
    (hr : partOk f ty ((shape? f t).bind (·.item?)) = true) :
    DefS (HeldAs (P.sh f id)) (evalStep f E ⟨id, ty, .arrayElemVal (.inst x) idx⟩ : SM Value)
      (evalStep f E' ⟨id, P.ty f id ty, .arrayElemVal (.inst x) idx⟩) := by
  obtain ⟨s, hst, hs, he⟩ := held_shape h hwf hx
  simp only [partOk, hst, Option.bind_some, Bool.and_eq_true, beq_iff_eq] at hr
  obtain ⟨r, hk⟩ := Option.isSome_iff_exists.1 hr.1
  have hrt : shape? f ty = some r := hr.2.trans hk
  obtain ⟨h₁, h₂⟩ := part_cond h ht hrt
  rw [h₁, h₂]
  show DefS _ (StateT.lift (StateT.lift (evalPure f E _)) : SM Value) (StateT.lift (StateT.lift (evalPure f E' _)))
  refine .lift (.lift ?_)
  have harr : arrayTy f t = true := by
    cases hs.kind with
    | int _ _ _ _ hs | bool _ hs | enum _ _ _ _ _ _ _ _ _ hs => subst hs; cases hk
    | fields _ _ hs => obtain ⟨_, _, _, _, -, -, -, -, rfl⟩ := fieldsShape?_eq hs; cases hk
    | items _ _ _ _ hty =>
      have hty : f.types[t]? = some _ := hty
      simp only [arrayTy, hty, Bool.true_or]
  have hidx : indexOperand f E' idx = indexOperand f E idx := by
    have : P.plain idx = true := by cases idx <;> first | rfl | exact hi | exact absurd hi Bool.false_ne_true
    simp only [indexOperand, operand_plain h this]
  rcases he with ⟨h₁, -⟩ | ⟨v, h₁, hv, h₂⟩
  · simp only [evalPure, operandTy, operand, h₁, Option.map_none, Option.getD_none]
    exact .of_undefined _ (.inl (by split <;> rfl))
  · have hn : f.types[carriedId f t]? = none := types_carriedId
    simp only [evalPure, operandTy, operand, h₁, h₂, Option.map_some, Option.getD_some, harr, ↓reduceIte, pure_bind,
      show arrayTy f (carriedId f t) = false by simp [arrayTy, hn], Bool.false_eq_true, hidx]
    have he := errs_index h (P := P) (E := E) hi
    generalize indexOperand f E idx = k at he ⊢
    cases hk' : k.run with
    | none => exact .of_undefined _ (.inl (by obtain rfl : k = ExceptT.mk none := hk'; rfl))
    | some o => cases o with
      | error e =>
        obtain rfl : k = throw e := hk'
        rcases he e rfl with rfl | rfl
        · exact .of_undefined _ (.inr (.inl rfl))
        · exact .of_undefined _ (.inr (.inr rfl))
      | ok i =>
        obtain rfl : k = pure i := hk'
        rw [pure_bind]
        exact item_held hs (shape?_of hrt) hk hv i _

end Held

end Retype

end Sem

end Air2Lean
