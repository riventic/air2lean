import Air2Lean.CarryTheorem

/-!
# The plan of the carry step (V02)

`Retype.planOf` reads the plan of a function's carry step (`Air2Lean/CarryTheorem.lean`) from the translator's record
of its carried values (`Func.raw`), and `Retype.reason` says why a function has no step. Both are hints: a certificate
evaluates `Retype.step` at the plan.
-/

namespace Air2Lean.Sem.Retype

/-- The signature of `f` after the step. -/
def sigOf (f : Func) : Sig :=
  { params := f.params.toList.zipIdx.map fun (t, k) => if f.raw.params.contains k then shape? f t else none
    ret := if f.raw.ret then shape? f f.ret else none }

/-- The plan of `f`, with the signatures `sigs` of the functions that it calls. -/
def planOf (sigs : List (String × Sig)) (f : Func) : Plan :=
  let insts := f.allInsts.toList
  let ids := insts.filterMap fun i =>
    let param := match i.op with
      | .arg k => f.raw.params.contains k
      | _ => false
    if param || f.raw.insts.contains i.id then some (i.id, i.ty) else none
  let carried (x : InstId) : Bool := (ids.lookup x).isSome
  let ptrs := insts.filterMap fun i => match i.op with
    | .load (.inst p) => if carried i.id then some p else none
    | .store (.inst p) (.inst v) => if carried v then some p else none
    | _ => none
  { ids, ptrs := ptrs.eraseDups, sigs, me := sigOf f }

/-- Why the step of the plan does not hold of `f`: the first cause. -/
def reason (P : Plan) (f : Func) : String :=
  let g := f.withCarried (retypeBody P f f.body.toList).toArray f.params f.ret f.raw
  let insts := f.allInsts
  let blockless := insts.find? fun i => P.ptrs.contains i.id && i.op matches .alloc &&
    (regAlloc f i.id i.ty || copyAlloc f i.id i.ty)
  let shapeless := P.ids.find? fun (_, t) => (shape? f t).isNone
  if blockless.isSome then "a register local or read-only copy of bytes, a stack block after the pass"
  else if shapeless.isSome || f.raw.ret && P.me.ret.isNone then
    "bytes of a type that `Sem.shape?` does not have"
  else match insts.find? (!ok P f g ·) with
    | some i => s!"a use of bytes in `{i.op.ctorName}` outside `Sem.Retype.ok`"
    | none => "instructions that the pass adds"

end Air2Lean.Sem.Retype
