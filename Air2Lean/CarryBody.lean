import Air2Lean.CarryStep
import Air2Lean.SemFree
import Air2Lean.SemUb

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

open Zig Walk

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
    | some t => P.plain idx && partOk f i.ty ((shape? f t).bind (·.item?))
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

/-- A store through a pointer that is no local holds nothing back. -/
theorem store_ptr_none {f : Func} {E : Env} {x : InstId} {tp : TyId} {q : Value} (hx : E x = some (tp, q))
    (ht : f.ptrTy tp = true) (hq : q.noCell = true) (id : InstId) (ty : TyId) (v : Val) :
    DefS (fun u w => u = none ∧ w = none)
      (do match ← liftR (operand f E (.inst x)) with
        | .cell k pt path => do
          let x ← liftR (cellVal f E v)
          let w ← liftR (cellWrite f pt ((← get).cells k) x path)
          modify (·.setCell k w)
          pure none
        | .refNew => some <$> liftR (refStore f E (.inst x) v)
        | _ => do let _ ← liftMem (evalMem f E ⟨id, ty, .store (.inst x) v⟩); pure none : SM (Option Value))
      (do match ← liftR (operand f E (.inst x)) with
        | .cell k pt path => do
          let x ← liftR (cellVal f E v)
          let w ← liftR (cellWrite f pt ((← get).cells k) x path)
          modify (·.setCell k w)
          pure none
        | .refNew => some <$> liftR (refStore f E (.inst x) v)
        | _ => do let _ ← liftMem (evalMem f E ⟨id, ty, .store (.inst x) v⟩); pure none : SM (Option Value)) := by
  rw [store_ptr hx ht hq]
  exact .bind_same fun _ => .pure ⟨rfl, rfl⟩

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

omit h in
theorem evalMem_fieldVal (id : InstId) (ty : TyId) (a : Val) (k : Nat) :
    evalMem f E ⟨id, ty, .structFieldVal a k⟩ = StateT.lift (evalPure f E ⟨id, ty, .structFieldVal a k⟩) := by
  simp only [evalMem, evalLanes, laneOf?, evalVec]

omit h in
theorem evalMem_itemVal (id : InstId) (ty : TyId) (a k : Val) :
    evalMem f E ⟨id, ty, .arrayElemVal a k⟩ = StateT.lift (evalPure f E ⟨id, ty, .arrayElemVal a k⟩) := by
  simp only [evalMem, evalLanes, laneOf?, evalVec]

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
  rw [evalStep_memM, evalStep_memM, evalMem_fieldVal, evalMem_fieldVal]
  refine .lift (.lift ?_)
  have hstr : structTy f t = true := by
    cases hs.kind with
    | int _ _ _ _ hs | bool _ hs | enum _ _ _ _ _ _ _ _ _ hs | items _ _ _ _ _ _ hs => subst hs; cases hk
    | fields cs hc _ =>
      have hc : partTys? f t = some cs := hc
      unfold partTys? at hc
      unfold structTy
      split at hc
      · split at hc
        · cases hc
        · next hl => simp only [bne, hl, Bool.not_false, Bool.true_or]
      · rfl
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

/-- **A read of an item.** -/
theorem itemVal_held (hwf : P.wf f = true) {x id : InstId} {t ty : TyId} {idx : Val} (hx : P.at? x = some t)
    (ht : ∀ u, P.at? id = some u → u = ty) (hi : P.plain idx = true)
    (hr : partOk f ty ((shape? f t).bind (·.item?)) = true) :
    DefS (HeldAs (P.sh f id)) (evalStep f E ⟨id, ty, .arrayElemVal (.inst x) idx⟩ : SM Value)
      (evalStep f E' ⟨id, P.ty f id ty, .arrayElemVal (.inst x) idx⟩) := by
  obtain ⟨s, hst, hs, he⟩ := held_shape h hwf hx
  simp only [partOk, hst, Option.bind_some, Bool.and_eq_true, beq_iff_eq] at hr
  obtain ⟨r, hk⟩ := Option.isSome_iff_exists.1 hr.1
  have hrt : shape? f ty = some r := hr.2.trans hk
  obtain ⟨h₁, h₂⟩ := part_cond h ht hrt
  rw [h₁, h₂]
  rw [evalStep_memM, evalStep_memM, evalMem_itemVal, evalMem_itemVal]
  refine .lift (.lift ?_)
  have harr : arrayTy f t = true := by
    cases hs.kind with
    | int _ _ _ _ hs | bool _ hs | enum _ _ _ _ _ _ _ _ _ hs => subst hs; cases hk
    | fields _ _ hs => obtain ⟨_, _, _, _, -, -, -, -, rfl⟩ := fieldsShape?_eq hs; cases hk
    | items _ _ _ _ hty =>
      have hty : f.types[t]? = some _ := hty
      simp only [arrayTy, hty, Bool.true_or]
  have hidx : indexOperand f E' idx = indexOperand f E idx := by simp only [indexOperand, operand_plain h hi]
  rcases he with ⟨h₁, -⟩ | ⟨v, h₁, hv, h₂⟩
  · simp only [evalPure, operandTy, operand, h₁, Option.map_none, Option.getD_none]
    exact .of_undefined _ (.inl (by split <;> rfl))
  · have hn : f.types[carriedId f t]? = none := types_carriedId
    simp only [evalPure, operandTy, operand, h₁, h₂, Option.map_some, Option.getD_some, harr, ↓reduceIte, pure_bind,
      show arrayTy f (carriedId f t) = false by simp [arrayTy, hn], Bool.false_eq_true, hidx]
    have he := indexOperand_run f E idx
    generalize indexOperand f E idx = k at he ⊢
    rcases he with he | ⟨i, he⟩
    · obtain rfl : k = ExceptT.mk none := he
      exact .of_undefined _ (.inl rfl)
    · obtain rfl : k = pure i := he
      rw [pure_bind]
      exact item_held hs (shape?_of hrt) hk hv i _

/-- **A call** of a function of values with values. -/
theorem call_plain {c : Ctx MemM} (hc : c.func = f) {q : Prog} {o' : Oracle} {ws : List Value} {b : Array Inst}
    {ps : Array TyId} {r : TyId} {raw : RawValues} {name : String} {sp : Option String} {args : Array Val}
    (ho : ∀ vs, DefM (· = ·) (c.call name vs) (o' name vs)) (ha : args.toList.all P.plain = true) :
    DefS (· = ·) (callValue c E name sp args)
      (callValue { c with prog := q, func := c.func.withCarried b ps r raw, args := ws, call := o' } E' name sp args) := by
  subst hc
  rw [callValue_memM, callValue_memM]
  simp only [show boundFn? (c.func.withCarried b ps r raw) name = boundFn? c.func name from rfl]
  split
  · have hop : args.toList.mapM (operand (c.func.withCarried b ps r raw) E') = args.toList.mapM (operand c.func E) :=
      operands_plain h ha
    rw [hop]
    refine .bind_same fun vs => ?_
    unfold callFn
    simp only [show (c.func.withCarried b ps r raw).abiCall? name none = c.func.abiCall? name none from rfl]
    split
    · exact .lift (ho vs)
    · exact .bind_same fun vs => .bind (.lift (ho vs)) fun _ _ hv => hv ▸ .refl _
  · exact .stuck _
  · rw [evalOs_withCarried]
    have := evalOs_congr (M := MemM) (f := c.func) (E₁ := E') (E₂ := E) ‹OsFn› _root_.id args.toList fun v hv =>
      same_plain h (List.all_eq_true.1 ha v hv)
    rw [List.map_id] at this
    rw [this]
    exact .refl _

/-- **An instruction** without an arm of its own in `execInst`. -/
theorem step_held (hwf : P.wf f = true) {g : Func} {id : InstId} {ty : TyId} {op : Op}
    (hk : ok P f g ⟨id, ty, op⟩ = true)
    (hn : (∀ k, op ≠ .arg k) ∧ (∀ b, op ≠ .block b) ∧ (∀ t v, op ≠ .br t v) ∧ (∀ v, op ≠ .ret v) ∧ op ≠ .alloc ∧
      (∀ p, op ≠ .load p) ∧ (∀ p v, op ≠ .store p v) ∧ (∀ v as, op ≠ .call v as) ∧ (∀ p, op ≠ .retLoad p) ∧
      (∀ v cs e, op ≠ .switchBr v cs e) ∧ ∀ v cs e, op ≠ .loopSwitchBr v cs e) :
    DefS (HeldAs (P.sh f id)) (evalStep f E ⟨id, ty, op⟩ : SM Value) (evalStep f E' ⟨id, P.ty f id ty, op⟩) := by
  have ht : ∀ u, P.at? id = some u → u = ty := fun u hu => by
    simp only [ok, hu, Bool.and_eq_true, beq_iff_eq] at hk
    exact hk.1.1
  have plain (hi : (P.at? id).isNone = true) (hv : (Renumber.topVals op).all P.plain = true) :
      DefS (HeldAs (P.sh f id)) (evalStep f E ⟨id, ty, op⟩ : SM Value) (evalStep f E' ⟨id, P.ty f id ty, op⟩) := by
    have h₁ : P.sh f id = none := by simp only [Plan.sh, Option.isNone_iff_eq_none.1 hi, Option.bind_none]
    have h₂ : P.ty f id ty = ty := by
      simp only [Plan.ty, Option.isNone_iff_eq_none.1 hi, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rw [h₁, h₂, evalStep_plain h id ty hv]
    exact .refl _
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11⟩ := hn
  simp only [ok, Bool.and_eq_true] at hk
  replace hk := hk.2
  cases op
  case structFieldVal a k =>
    cases ha : P.of? a with
    | none =>
      simp only [ha] at hk
      exact plain hk (by simp [Renumber.topVals, Plan.plain, ha])
    | some t =>
      simp only [ha] at hk
      cases a with
      | inst x => exact fieldVal_held h hwf ha ht hk
      | _ => cases ha
  case arrayElemVal a idx =>
    cases ha : P.of? a with
    | none =>
      simp only [ha, Bool.and_eq_true] at hk
      exact plain hk.1 (by simpa [Renumber.topVals, Plan.plain, ha] using hk.2)
    | some t =>
      simp only [ha, Bool.and_eq_true] at hk
      cases a with
      | inst x => exact itemVal_held h hwf ha ht hk.1 hk.2
      | _ => cases ha
  case arg => exact (n1 _ rfl).elim
  case block => exact (n2 _ rfl).elim
  case br => exact (n3 _ _ rfl).elim
  case ret => exact (n4 _ rfl).elim
  case alloc => exact (n5 rfl).elim
  case load => exact (n6 _ rfl).elim
  case store => exact (n7 _ _ rfl).elim
  case call => exact (n8 _ _ rfl).elim
  case retLoad => exact (n9 _ rfl).elim
  case switchBr => exact (n10 _ _ _ rfl).elim
  case loopSwitchBr => exact (n11 _ _ _ rfl).elim
  all_goals exact plain (Bool.and_eq_true_iff.1 hk).1 (Bool.and_eq_true_iff.1 hk).2

end Held

/-! ## The body -/

theorem retypeInst_flat {P : Plan} {f : Func} (id : InstId) (ty : TyId) {op : Op}
    (h2 : ∀ b, op ≠ .block b) (h3 : ∀ b, op ≠ .loop b) (h9 : ∀ v t e, op ≠ .condBr v t e)
    (h10 : ∀ v cs e, op ≠ .switchBr v cs e) (h17 : ∀ v b, op ≠ .«try» v b) (h20 : ∀ p b, op ≠ .tryPtr p b)
    (h21 : ∀ v cs e, op ≠ .loopSwitchBr v cs e) :
    retypeInst P f ⟨id, ty, op⟩ = ⟨id, P.ty f id ty, op⟩ := by
  cases op <;> first
    | (simp only [retypeInst]; done)
    | exact (h2 _ rfl).elim | exact (h3 _ rfl).elim | exact (h9 _ _ _ rfl).elim | exact (h10 _ _ _ rfl).elim
    | exact (h17 _ _ rfl).elim | exact (h20 _ _ rfl).elim | exact (h21 _ _ _ rfl).elim

/-- An instruction of the plan has the type of the plan. -/
theorem ok_ty {P : Plan} {f g : Func} {i : Inst} (h : ok P f g i = true) : ∀ u, P.at? i.id = some u → u = i.ty := by
  intro u hu
  simp only [ok, hu, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1

theorem ok_ptr {P : Plan} {f g : Func} {i : Inst} (h : ok P f g i = true) (hp : P.ptrs.contains i.id = true) :
    f.ptrTy i.ty = true ∧ ((∃ k, i.op = .arg k) ∨ i.op = .alloc) := by
  simp only [ok, hp, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
  refine ⟨h.1.2.1.2, ?_⟩
  have := h.1.2.2
  split at this
  · next k hk => exact .inl ⟨k, hk⟩
  · next hk => exact .inr hk
  · cases this

theorem ok_op {P : Plan} {f g : Func} {id : InstId} {ty : TyId} {op : Op} (h : ok P f g ⟨id, ty, op⟩ = true)
    (hp : (∃ k, op = .arg k) ∨ op = .alloc → False) : P.ptrs.contains id = false := by
  cases hc : P.ptrs.contains id with
  | false => rfl
  | true => exact (hp (ok_ptr h hc).2).elim

theorem sh_none {P : Plan} {f : Func} {x : InstId} (h : (P.at? x).isNone = true) : P.sh f x = none := by
  simp only [Plan.sh, Option.isNone_iff_eq_none.1 h, Option.bind_none]

theorem ty_none {P : Plan} {f : Func} {x : InstId} (h : (P.at? x).isNone = true) (t : TyId) : P.ty f x t = t := by
  simp only [Plan.ty, Option.isNone_iff_eq_none.1 h, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]

/-- An instruction whose operands and result are values. -/
theorem EnvRel.set_plain {P : Plan} {f : Func} {E E' : Env} (h : EnvRel P f E E') {x : InstId} {t : TyId} {v : Value}
    (hn : (P.at? x).isNone = true) (hp : P.ptrs.contains x = false) : EnvRel P f (E.set x t v) (E'.set x t v) := by
  have := h.set (x := x) (t := t) (v := v) (w := v)
    (fun u hu => by rw [Option.isNone_iff_eq_none.1 hn] at hu; cases hu) (by rw [sh_none hn]; rfl)
    (fun hc => by rw [hp] at hc; cases hc)
  rwa [ty_none hn] at this

theorem everyBody_cons {Q : Inst → Bool} {i : Inst} {rest : List Inst} (h : everyBody Q (i :: rest) = true) :
    everyInst Q i = true ∧ everyBody Q rest = true := by
  simpa only [everyBody, Bool.and_eq_true] using h

theorem everyInst_self {Q : Inst → Bool} {i : Inst} (h : everyInst Q i = true) : Q i = true := by
  unfold everyInst at h
  exact (Bool.and_eq_true_iff.1 h).1

section Sim
variable {P : Plan} {c : Ctx MemM} {q : Prog} {o' : Oracle} {ws : List Value} {b : Array Inst} {ps : Array TyId}
  {r : TyId} {raw : RawValues}

theorem iteration_sim {α β : Type} {R : α → β → Prop} (htick : q.ticked c.func.name = c.prog.ticked c.func.name)
    {x : SM α} {y : SM β} (h : DefS R x y) : DefS R (iteration c x)
      (iteration { c with prog := q, func := c.func.withCarried b ps r raw, args := ws, call := o' } y) := by
  have hn : (c.func.withCarried b ps r raw).name = c.func.name := rfl
  simp only [iteration, hn, htick]
  split
  · exact .bind_same fun _ => h
  · exact h

theorem again_rel {f : Func} {id : InstId} : ∀ e e', ExitRel P f e e' → Exit.again id e = Exit.again id e'
  | .br .., .br .., _ => rfl
  | .rep t, .rep t', h => by cases h; rfl
  | .ret _, .ret _, _ => rfl

/-- **The body after the step** ends as the body before it, with the bytes of the carried values. -/
theorem body_sim (hwf : P.wf c.func = true) (hargs : HeldAll P.me.params c.args ws)
    (hnc : ∀ v ∈ c.args, v.noCell = true) (hcall : OracleRel P c.call o')
    (htick : q.ticked c.func.name = c.prog.ticked c.func.name) :
    ∀ l E, ∀ E', EnvRel P c.func E E' → everyBody (ok P c.func (c.func.withCarried b ps r raw)) l = true →
      DefS (ExitRel P c.func) (execBody c l E)
        (execBody { c with prog := q, func := c.func.withCarried b ps r raw, args := ws, call := o' }
          (retypeBody P c.func l) E') := by
  let c' : Ctx MemM := { c with prog := q, func := c.func.withCarried b ps r raw, args := ws, call := o' }
  let Q := ok P c.func (c.func.withCarried b ps r raw)
  apply execBody.induct c
    (motive2 := fun i rest E => ∀ E', EnvRel P c.func E E' → everyBody Q (i :: rest) = true →
      DefS (ExitRel P c.func) (execInst c i rest E)
        (execInst c' (retypeInst P c.func i) (retypeBody P c.func rest) E'))
    (motive4 := fun x cs el E => ∀ E', EnvRel P c.func E E' → cs.all (caseOk P) = true → everyCases Q cs = true →
      everyBody Q el.toList = true → DefS (ExitRel P c.func) (execSwitch c x cs el E)
        (execSwitch c' x (retypeCases P c.func cs) (retypeBody P c.func el.toList).toArray E'))
    (motive5 := fun id body E => ∀ E', EnvRel P c.func E E' → everyBody Q body.toList = true →
      DefS (ExitRel P c.func) (execLoop c id body E)
        (execLoop c' id (retypeBody P c.func body.toList).toArray E'))
    (motive3 := fun id cs el E => ∀ E', EnvRel P c.func E E' → cs.toList.all (caseOk P) = true →
      everyCases Q cs.toList = true → everyBody Q el.toList = true →
      DefS (ExitRel P c.func) (execDispatch c id cs el E)
        (execDispatch c' id (retypeCases P c.func cs.toList).toArray (retypeBody P c.func el.toList).toArray E'))
  case case1 => intro E E' _ _; simp only [retypeBody, execBody]; exact .stuck _
  case case2 => intro i rest E ih E' h hk; simp only [retypeBody, execBody]; exact ih E' h hk
  case case33 =>
    intro x el E ih E' h _ _ hel
    simp only [retypeCases, execSwitch]
    exact ih E' h hel
  case case34 =>
    intro x sc more el E ihb ihm E' h hcs hc hel
    simp only [List.all_cons, Bool.and_eq_true] at hcs
    simp only [everyCases, Bool.and_eq_true] at hc
    simp only [retypeCases, execSwitch]
    rw [show caseHit c'.func E' x { sc with body := (retypeBody P c.func sc.body.toList).toArray } =
      caseHit c.func E x sc from caseHit_plain h x hcs.1 _]
    refine .bind_same fun hit => ?_
    cases hit
    · exact ihm E' h hcs.2 hc.2 hel
    · exact ihb E' h hc.1
  case case35 =>
    intro id body E ih E' h hk
    simp only [execLoop]
    exact .loop (iteration_sim htick (ih E' h hk)) again_rel
  case case32 =>
    intro id cs el E ih E' h hcs hc hel
    simp only [execDispatch]
    refine .loop (iteration_sim htick (.bind_same fun fr => ?_)) again_rel
    cases fr.cells id with
    | none => exact .stuck _
    | some x => exact ih x E' h hcs hc hel
  case case3 =>
    intro i rest E index hop v hv ih E' h hk
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    obtain ⟨hi, hrest⟩ := everyBody_cons hk
    have hi := everyInst_self hi
    have ha : P.me.params[index]? = some (P.sh c.func id) := by
      have := hi
      simp only [Q, ok, Bool.and_eq_true, beq_iff_eq] at this
      exact this.2
    rcases hargs.get ha with ⟨h₁, -⟩ | ⟨v', w, h₁, h₂, hh⟩
    · rw [h₁] at hv; cases hv
    · rw [h₁] at hv; cases hv
      rw [retypeInst]
      simp only [execInst, h₁, show c'.args[index]? = some w from h₂]
      exact ih _ (h.set (ok_ty hi) hh fun hp => ⟨(ok_ptr hi hp).1, hnc _ (List.mem_of_getElem? h₁)⟩) hrest
  case case4 =>
    intro i rest E index hop hv E' h hk
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [execInst, hv]
    exact .stuck _
  case case5 =>
    intro i rest E body hop ihb ihr E' h hk
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    obtain ⟨hi, hrest⟩ := everyBody_cons hk
    have hq := everyInst_self hi
    unfold everyInst at hi
    simp only [Bool.and_eq_true] at hi
    rw [retypeInst]
    simp only [execInst]
    refine .bind (ihb E' h hi.2) fun e e' he => ?_
    cases e <;> cases e' <;> try exact he.elim
    · next t v t' w =>
      obtain ⟨rfl, hh⟩ := he
      by_cases ht : t = id
      · subst ht
        simp only [↓reduceIte]
        refine ihr _ _ rfl _ (h.set (ok_ty hq) hh fun hp => ?_) hrest
        rw [ok_op hq (by rintro (⟨_, h⟩ | h) <;> cases h)] at hp; cases hp
      · simp only [ht, ↓reduceIte]
        exact .pure ⟨rfl, hh⟩
    · exact .pure he
    · exact .pure he
  case case6 =>
    intro i rest E body hop ih E' h hk
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    obtain ⟨hi, hrest⟩ := everyBody_cons hk
    unfold everyInst at hi
    simp only [Bool.and_eq_true] at hi
    rw [retypeInst]
    simp only [execInst]
    exact ih E' h hi.2
  case case7 =>
    intro i rest E t v hop E' h hk
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have hi := everyInst_self (everyBody_cons hk).1
    simp only [Q, ok, Bool.and_eq_true, beq_iff_eq] at hi
    rw [retypeInst]
    simp only [execInst]
    refine .bind (.result (operand_held h v)) fun v w hv => .pure ⟨rfl, ?_⟩
    rw [Plan.shOf, hi.2] at hv
    exact hv
  case case8 =>
    intro i rest E t hop E' h hk
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    rw [retypeInst]
    simp only [execInst]
    exact .pure rfl
  case case9 =>
    intro i rest E v hop E' h hk
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have hi := everyInst_self (everyBody_cons hk).1
    simp only [Q, ok, Bool.and_eq_true, beq_iff_eq] at hi
    rw [retypeInst]
    simp only [execInst]
    refine .bind (.result (operand_held h v)) fun v w hv => .pure ?_
    rw [hi.2] at hv
    exact hv
  case case10 =>
    intro i rest E hop E' h hk
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    rw [retypeInst]
    simp only [execInst]
    exact .result .illegal
  case case11 =>
    intro i rest E hop E' h hk
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    rw [retypeInst]
    simp only [execInst]
    exact .result (.error _)
  case case12 =>
    intro i rest E cv th el hop iht ihe E' h hk
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    obtain ⟨hi, hrest⟩ := everyBody_cons hk
    have hq := everyInst_self hi
    simp only [Q, ok, Renumber.topVals, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hq
    unfold everyInst at hi
    simp only [Bool.and_eq_true] at hi
    rw [retypeInst]
    simp only [execInst, show operand c'.func E' cv = operand c.func E cv from operand_plain h hq.2.2]
    refine .bind_same fun w => .bind_same fun bv => ?_
    cases bv
    · exact ihe E' h hi.2.2
    · exact iht E' h hi.2.1
  case case13 =>
    intro i rest E v cs el hop ih E' h hk
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    obtain ⟨hi, hrest⟩ := everyBody_cons hk
    have hq := everyInst_self hi
    simp only [Q, ok, Bool.and_eq_true] at hq
    unfold everyInst at hi
    simp only [Bool.and_eq_true] at hi
    rw [retypeInst]
    simp only [execInst, show selectorOf c'.func E' v = selectorOf c.func E v from
      selectorOf_congr (f := c.func) (same_plain h hq.2.1.2)]
    exact .bind_same fun xv => ih xv E' h hq.2.2 hi.2.1 hi.2.2
  case case28 =>
    intro i rest E v cs el hop ih E' h hk
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    obtain ⟨hi, hrest⟩ := everyBody_cons hk
    have hq := everyInst_self hi
    simp only [Q, ok, Bool.and_eq_true] at hq
    unfold everyInst at hi
    simp only [Bool.and_eq_true] at hi
    rw [retypeInst]
    simp only [execInst, show selectorOf c'.func E' v = selectorOf c.func E v from
      selectorOf_congr (f := c.func) (same_plain h hq.2.1.2)]
    exact .bind_same fun xv => .bind_same fun _ => ih E' h hq.2.2 hi.2.1 hi.2.2
  case case29 =>
    intro i rest E t v hop E' h hk
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have hq := everyInst_self (everyBody_cons hk).1
    simp only [Q, ok, Renumber.topVals, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hq
    rw [retypeInst]
    simp only [execInst, show selectorOf c'.func E' v = selectorOf c.func E v from
      selectorOf_congr (f := c.func) (same_plain h hq.2.2)]
    exact .bind_same fun xv => .bind_same fun _ => .pure rfl
  case case14 =>
    intro i rest E hop hr ih E' h hk
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only at hr
    obtain ⟨hi, hrest⟩ := everyBody_cons hk
    have hq := everyInst_self hi
    simp only [Q, ok, Bool.and_eq_true, beq_iff_eq] at hq
    have hr' : regAlloc c'.func id ty = true := hq.2.1.1.2.trans hr
    have hp : P.ptrs.contains id = false := by
      cases hp : P.ptrs.contains id with
      | false => rfl
      | true =>
        have := hq.2.2
        simp only [hp, hr, Bool.not_true, Bool.false_or, Bool.false_and] at this
        cases this
    rw [retypeInst, ty_none hq.2.1.1.1]
    simp only [execInst, hr, hr', ↓reduceIte]
    exact .bind_same fun _ => ih _ (h.set_plain hq.2.1.1.1 hp) hrest
  case case15 =>
    intro i rest E hop hr v hv ih E' h hk
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only at hr hv
    obtain ⟨hi, hrest⟩ := everyBody_cons hk
    have hi := everyInst_self hi
    have hq := hi
    simp only [Q, ok, Bool.and_eq_true, beq_iff_eq] at hq
    have hr' : ¬regAlloc c'.func id ty = true := fun e => hr (hq.2.1.1.2.symm.trans e)
    have hv' : allocVal? c'.func c'.slots ⟨id, ty, .alloc⟩ = some v := by
      rw [← hv]
      simp only [allocVal?]
      rw [show copyAlloc c'.func id ty = copyAlloc c.func id ty from hq.2.1.2]
    rw [retypeInst, ty_none hq.2.1.1.1]
    simp only [execInst, hr, hr', Bool.false_eq_true, ↓reduceIte, hv, hv']
    have := h.set (x := id) (t := ty) (v := v) (w := v) (ok_ty hi) (by rw [sh_none hq.2.1.1.1]; rfl) fun hp => by
      refine ⟨(ok_ptr hi hp).1, ?_⟩
      have hc : copyAlloc c.func id ty = false := by
        have := hq.2.2
        simp only [hp, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at this
        exact this.2
      simp only [allocVal?, hc, Bool.false_eq_true, ↓reduceIte] at hv
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 hv
      rfl
    rw [ty_none hq.2.1.1.1] at this
    exact ih _ this hrest
  case case16 =>
    intro i rest E hop hr hv E' h hk
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only at hr hv
    simp only [execInst, hr, Bool.false_eq_true, ↓reduceIte, hv]
    exact .stuck _
  case case17 =>
    intro i rest E p hop ih E' h hk
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    obtain ⟨hi, hrest⟩ := everyBody_cons hk
    have hi := everyInst_self hi
    have hq := hi
    simp only [Q, ok, Bool.and_eq_true, Bool.or_eq_true] at hq
    have hnp := ok_op hi (by rintro (⟨_, h⟩ | h) <;> cases h)
    rw [retypeInst]
    simp only [execInst]
    cases hat : P.at? id with
    | none =>
      have hat' : (P.at? id).isNone = true := by rw [hat]; rfl
      rw [ty_none hat']
      simp only [show operand c'.func E' p = operand c.func E p from operand_plain h hq.2.1,
        show evalMem c'.func E' ⟨id, ty, .load p⟩ = evalMem c.func E ⟨id, ty, .load p⟩ from
          (evalMem_withCarried ..).trans (evalMem_plain h id ty (by simpa [Renumber.topVals] using hq.2.1))]
      exact .bind_same fun v => ih v _ (h.set_plain hat' hnp) hrest
    | some u =>
      cases ok_ty hi u hat
      have hpp : P.isPtr p = true := hq.2.2.resolve_left (by rw [hat]; exact Bool.false_ne_true)
      cases p with
      | inst x =>
        obtain ⟨s, hst, hs, -⟩ := held_shape h hwf hat
        have hty : P.ty c.func id ty = carriedId c.func ty := by simp [Plan.ty, hat]
        rw [hty]
        have he : ∀ t, evalMem c'.func E' ⟨id, t, .load (.inst x)⟩ = evalMem c.func E' ⟨id, t, .load (.inst x)⟩ :=
          fun t => evalMem_withCarried ..
        simp only [he]
        refine .bind (load_held h hpp hq.2.1 id hs) fun v w hv => ?_
        have := h.set (x := id) (t := ty) (v := v) (w := w) (ok_ty hi)
          (by simp only [Plan.sh, hat, Option.bind_some, hst]; exact hv) (fun hp => by rw [hnp] at hp; cases hp)
        rw [hty] at this
        exact ih v _ this hrest
      | _ => exact absurd hpp Bool.false_ne_true
  case case18 =>
    intro i rest E p v hop ih E' h hk
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    obtain ⟨hi, hrest⟩ := everyBody_cons hk
    have hi := everyInst_self hi
    have hq := hi
    simp only [Q, ok, Bool.and_eq_true, Bool.or_eq_true] at hq
    have hnp := ok_op hi (by rintro (⟨_, h⟩ | h) <;> cases h)
    have hn := hq.2.1.1
    rw [retypeInst, ty_none hn]
    simp only [execInst]
    by_cases hv : P.plain v = true
    · simp only [show operand c'.func E' p = operand c.func E p from operand_plain h hq.2.1.2,
        show cellVal c'.func E' v = cellVal c.func E v from cellVal_plain h hv,
        show cellWrite c'.func = cellWrite c.func from cellWrite_withCarried ..,
        show refStore c'.func E' p v = refStore c.func E p v from refStore_plain h hq.2.1.2 hv,
        show evalMem c'.func E' ⟨id, ty, .store p v⟩ = evalMem c.func E ⟨id, ty, .store p v⟩ from
          (evalMem_withCarried ..).trans (evalMem_plain h id ty (by simp [Renumber.topVals, hq.2.1.2, hv]))]
      cases hpp : P.isPtr p with
      | false => exact .bind_same fun held => ih held _ ((h.hold hq.2.1.2 fun _ _ => hpp).set_plain hn hnp) hrest
      | true =>
        cases p with
        | inst x =>
          cases hx : E x with
          | none =>
            simp only [operand, hx]
            exact DefS.bind (R := fun _ _ => False) (.bind (R := fun _ _ => False) (.stuck _) fun _ _ h => h.elim)
              fun _ _ h => h.elim
          | some z =>
            obtain ⟨tp, z⟩ := z
            obtain ⟨ht, hz⟩ := h.ptr x hpp tp z hx
            refine .bind (store_ptr_none hx ht hz id ty v) fun u w hu => ?_
            obtain ⟨rfl, rfl⟩ := hu
            exact ih none _ (h.set_plain hn hnp) hrest
        | _ => exact absurd hpp Bool.false_ne_true
    · have hpp := hq.2.2.resolve_left hv
      cases p with
      | inst x =>
        cases v with
        | inst y =>
          cases hy : P.at? y with
          | none => exact absurd (by simp only [Plan.plain, Plan.of?, hy, Option.isNone_none]) hv
          | some t =>
            have he : evalMem c'.func E' ⟨id, ty, .store (.inst x) (.inst y)⟩ =
                evalMem c.func E' ⟨id, ty, .store (.inst x) (.inst y)⟩ := evalMem_withCarried ..
            simp only [he, show cellWrite c'.func = cellWrite c.func from cellWrite_withCarried ..]
            refine .bind (store_held h hwf hpp hq.2.1.2 hy id ty) fun u w hu => ?_
            obtain ⟨rfl, rfl⟩ := hu
            exact ih none _ (h.set_plain hn hnp) hrest
        | _ => exact absurd rfl hv
      | _ => exact absurd hpp Bool.false_ne_true
  case case19 =>
    intro i rest E name nr sp args hop e he E' h hk
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    rw [retypeInst]
    simp only [execInst, he]
    exact .result (.error _)
  case case20 =>
    intro i rest E name nr sp args hop hn ih E' h hk
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    obtain ⟨hi, hrest⟩ := everyBody_cons hk
    have hi := everyInst_self hi
    have hq := hi
    simp only [Q, ok, hn, Option.isSome_none, Bool.false_or, Bool.and_eq_true] at hq
    have hnp := ok_op hi (by rintro (⟨_, h⟩ | h) <;> cases h)
    have ho := hcall name
    rw [retypeInst]
    simp only [execInst, hn]
    cases hs : P.sigs.lookup name with
    | none =>
      simp only [hs] at ho
      simp only [hs, Bool.and_eq_true] at hq
      rw [ty_none hq.2.1]
      refine .bind (R := (· = ·)) (call_plain h rfl ho hq.2.2) fun v w hv => ?_
      subst hv
      exact ih v _ (h.set_plain hq.2.1 hnp) hrest
    | some s =>
      simp only [hs] at ho
      simp only [hs, Bool.and_eq_true, beq_iff_eq] at hq
      have hb := Option.isNone_iff_eq_none.1 hq.2.1.1.1
      have ha := Option.isNone_iff_eq_none.1 hq.2.1.1.2
      rw [callValue_call hb, callValue_call (c := c') (show boundFn? c'.func name = none from hb)]
      simp only [callFn_plain ha, callFn_plain (c := c') (show c'.func.abiCall? name none = none from ha), bind_assoc]
      refine .bind (.result (operands_held h args.toList)) fun vs ws' hvs => ?_
      rw [hq.2.1.2] at hvs
      refine .bind (.lift (ho vs ws' hvs)) fun v w hv => ?_
      rw [← hq.2.2] at hv
      exact ih v _ (h.set (ok_ty hi) hv fun hp => by rw [hnp] at hp; cases hp) hrest
  case case30 =>
    intro i rest E callee args hnf hop ih E' h hk
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have hq := everyInst_self (everyBody_cons hk).1
    simp only [Q, ok, Bool.and_eq_true] at hq
    exact absurd hq.2 Bool.false_ne_true
  case case21 =>
    intro i rest E n hop ih E' h hk
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    rw [retypeInst]
    simp only [execInst]
    exact ih E' h (everyBody_cons hk).2
  case case22 =>
    intro i rest E n v hop ih E' h hk
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    rw [retypeInst]
    simp only [execInst]
    exact ih E' h (everyBody_cons hk).2
  case case23 =>
    intro i rest E v eb hop ihr ihe E' h hk
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    obtain ⟨hi, hrest⟩ := everyBody_cons hk
    have hq := everyInst_self hi
    have hnp := ok_op hq (by rintro (⟨_, h⟩ | h) <;> cases h)
    simp only [Q, ok, Renumber.topVals, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hq
    unfold everyInst at hi
    simp only [Bool.and_eq_true] at hi
    rw [retypeInst, ty_none hq.2.1]
    have he : errUnionOperand c'.func E' v = errUnionOperand c.func E v := by
      show errUnionOperand c.func E' v = _
      simp only [errUnionOperand, operand_plain h hq.2.2, operandTy_plain h hq.2.2]
    simp only [execInst, he]
    refine .bind_same fun w => ?_
    cases w
    case errOk xv => exact ihr xv _ (h.set_plain hq.2.1 hnp) hrest
    case errErr n => exact ihe E' h hi.2
    all_goals exact .stuck _
  case case24 =>
    intro i rest E k idx hop items hv ih E' h hk
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    obtain ⟨hi, hrest⟩ := everyBody_cons hk
    have hq := everyInst_self hi
    have hnp := ok_op hq (by rintro (⟨_, h⟩ | h) <;> cases h)
    simp only [Q, ok, Renumber.topVals, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hq
    rw [retypeInst, ty_none hq.2.1]
    have he : sliceOperand c'.func E' (.inst k) = sliceOperand c.func E (.inst k) := by
      show sliceOperand c.func E' (.inst k) = _
      simp only [sliceOperand, operand_plain h hq.2.2.1, operandTy_plain h hq.2.2.1]
    have hj : indexOperand c'.func E' idx = indexOperand c.func E idx := by
      show indexOperand c.func E' idx = _
      simp only [indexOperand, operand_plain h hq.2.2.2]
    simp only [execInst, hv, show c'.view k = some items from hv, he, hj]
    refine .bind_same fun sa => .bind_same fun j => ?_
    have hl : itemLayout c'.func ty sa.2 = itemLayout c.func ty sa.2 := rfl
    rw [hl]
    cases itemLayout c.func ty sa.2 with
    | none => exact .stuck _
    | some lay => exact .bind_same fun v => ih v _ (h.set_plain hq.2.1 hnp) hrest
  case case25 =>
    intro i rest E k idx hop hv ih E' h hk
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    obtain ⟨hi, hrest⟩ := everyBody_cons hk
    have hq := everyInst_self hi
    have hnp := ok_op hq (by rintro (⟨_, h⟩ | h) <;> cases h)
    simp only [Q, ok, Bool.and_eq_true] at hq
    rw [retypeInst, ty_none hq.2.1]
    simp only [execInst, hv, show c'.view k = none from hv,
      show evalMem c'.func E' ⟨id, ty, .sliceElemVal (.inst k) idx⟩ = evalMem c.func E ⟨id, ty, .sliceElemVal (.inst k) idx⟩
        from (evalMem_withCarried ..).trans (evalMem_plain h id ty hq.2.2)]
    exact .bind_same fun v => ih v _ (h.set_plain hq.2.1 hnp) hrest
  case case26 =>
    intro i rest E p hop E' h hk
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have hq := everyInst_self (everyBody_cons hk).1
    simp only [Q, ok, Bool.and_eq_true] at hq
    have hl (t : TyId) : evalMem c.func E' ⟨id, t, .load p⟩ = evalMem c.func E ⟨id, t, .load p⟩ :=
      evalMem_plain h id t (by simpa [Renumber.topVals] using hq.2.2)
    have hr : (retLoadVal c'.func E' id p : SM Value) = retLoadVal c.func E id p := by
      show retLoadVal c.func E' id p = _
      simp only [retLoadVal, operand_plain h hq.2.2, operandTy_plain h hq.2.2, hl]
    rw [retypeInst]
    simp only [execInst, hr]
    refine .bind_same fun v => .pure ?_
    simp only [ExitRel, Option.isNone_iff_eq_none.1 hq.2.1, HeldAs]
  case case27 =>
    intro i rest E p eb hop ihr ihe E' h hk
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    obtain ⟨hi, hrest⟩ := everyBody_cons hk
    have hq := everyInst_self hi
    have hnp := ok_op hq (by rintro (⟨_, h⟩ | h) <;> cases h)
    simp only [Q, ok, Bool.and_eq_true] at hq
    unfold everyInst at hi
    simp only [Bool.and_eq_true] at hi
    rw [retypeInst, ty_none hq.2.1]
    have he : evalMem c'.func E' ⟨id, ty, .tryPtr p (retypeBody P c.func eb.toList).toArray⟩ =
        evalMem c.func E ⟨id, ty, .tryPtr p eb⟩ := (evalMem_withCarried ..).trans
      ((evalMem_plain h id ty (op := .tryPtr p (retypeBody P c.func eb.toList).toArray) hq.2.2).trans rfl)
    simp only [execInst, he]
    refine .bind_same fun w => ?_
    cases w
    case errOk xv => exact ihr xv _ (h.set_plain hq.2.1 hnp) hrest
    case errErr n => exact ihe E' h hi.2
    all_goals exact .stuck _
  case case31 =>
    intro i rest E h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 ih
      E' h hk
    obtain ⟨id, ty, op⟩ := i
    obtain ⟨hi, hrest⟩ := everyBody_cons hk
    have hi := everyInst_self hi
    have hnp := ok_op hi fun hc => hc.elim (fun ⟨_, h⟩ => h1 _ h) h11
    rw [retypeInst_flat id ty h2 h3 h9 h10 h17 h20 h21]
    rw [Renumber.execInst_default h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h23 h15 h16 h17 h18 h19 h20 h21 h22,
      Renumber.execInst_default h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h23 h15 h16 h17 h18 h19 h20 h21 h22,
      show (evalStep c'.func E' ⟨id, P.ty c.func id ty, op⟩ : SM Value) = evalStep c.func E' ⟨id, P.ty c.func id ty, op⟩
        from evalStep_withCarried ..]
    refine .bind (step_held h hwf hi ?_) fun v w hv =>
      ih v _ (h.set (ok_ty hi) hv fun hp => by rw [hnp] at hp; cases hp) hrest
    exact ⟨h1, h2, h4, h6, h11, h12, h13, h23, h19, h10, h21⟩

end Sim

end Retype

end Sem

end Air2Lean
