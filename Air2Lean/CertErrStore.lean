import Air2Lean.Emit
import Air2Lean.Sem

/-!
# Which stores of declared errors have a certificate

A store in memory of a value that holds an error of a declared set has a rule where the step of a certificate can prove
that the set has the error (`Sem.Stored.storeEncOn`). The step computes the value on each path of the function: a
constant's error is a name, and a parameter's has the hypothesis `e<i>` (`Sig.errNames`). What a call, a load or a loop
gives is a variable there, and nothing says which names it has. So this file follows a stored value to its parts.

The result of a task is the exception: the caller of `Io.async` can run it itself and then stores its result. The
certificate has a theorem `errs_<fn>` for the function of the task, that each of its results has an error of the
set, and `errResults` says for which functions it can: each `ret` has a known value, as above, or one with the error of a call
with that theorem or of `Io.checkCancel`.
-/

namespace Air2Lean.Certificate

/-- Holds a value of the type `t` an error of a declared set? The Lean type `Zig.ErrName` has every name, so an
encoding need not be a value of the type (`Sem.Typed`): a parameter has a hypothesis, a store a test
(`errStores`). -/
partial def hasDeclaredErr (f : Func) (t : TyId) : Bool :=
  let isSet (s : TyId) : Bool := f.types[s]? matches some (.errorSet (some _))
  isSet t || match f.types[t]? with
    | some (.optional c) | some (.array _ c _) | some (.vector _ c) | some (.future c) => hasDeclaredErr f c
    | some (.errorUnion s c) => isSet s || hasDeclaredErr f c
    | some (.struct _ _ fields) | some (.union _ _ _ fields) => fields.any fun (_, c) => hasDeclaredErr f c
    | some (.tuple fields) => fields.any (hasDeclaredErr f)
    | _ => false

/-- Has the type `t` a test of its errors (`Sem.TypedOn`)? A tagged union with a declared error in it has none. -/
partial def hasErrTest (f : Func) (t : TyId) : Bool :=
  !hasDeclaredErr f t || match f.types[t]? with
    | some (.errorSet _) => true
    | some (.optional c) | some (.array _ c _) | some (.errorUnion _ c) | some (.future c) => hasErrTest f c
    | some (.struct _ _ fields) => fields.all fun (_, c) => hasErrTest f c
    | some (.tuple fields) => fields.all (hasErrTest f)
    | _ => false

/-- The instructions of `body` up to its loops: nested bodies are part of it, the body of a loop is not. -/
partial def outsideLoops (body : Array Inst) : Array Inst :=
  body.flatMap fun i => #[i] ++ match i.op.effects.control with
    | .loop _ => #[]
    | c => c.bodies.flatMap outsideLoops

/-- `body` and the bodies of its loops, each up to the loops in it (`outsideLoops`). A certificate has a lemma of its
own for the round of a loop, over any values of what the loop takes from outside. -/
partial def loopRegions (body : Array Inst) : Array (Array Inst) :=
  let region := outsideLoops body
  #[region] ++ region.flatMap fun i => match i.op.effects.control with
    | .loop bodies => bodies.flatMap loopRegions
    | _ => #[]

/-- Has every name of `names` the error set `s` of `f`? -/
def setHas (f : Func) (s : TyId) (names : Array String) : Bool :=
  match f.types[s]? with
  | some (.errorSet (some set)) => names.all set.contains
  | some (.errorSet none) => true
  | _ => false

/-- What a value can have its errors from: `funcs` have a theorem about their results. In the `result` of such a
function the error of a call counts, in a store only the future of a task does. -/
structure ErrSource where
  funcs : Array Func := #[]
  result : Bool := false

/-- The errors that a call `op` in the function `f` gives by a theorem: `errs_<fn>` of a function in `funcs`, and
`Sem.returns_checkCancel`. -/
def ErrSource.callErrs (src : ErrSource) (f : Func) (op : Op) : Option (Array String) :=
  match op with
  | .call (.func n ..) _ => if !src.result then none else match Sem.boundFn? f n with
    | some (.thread .checkCancel) => some #["Canceled"]
    | some _ => none
    | none => do
      let g ← src.funcs.find? (·.name == n)
      let some (.errorUnion s _) := g.types[g.ret]? | none
      let some (.errorSet (some names)) := g.types[s]? | none
      some names
  | _ => none

/-- Has every error in the value `v` of the type `t` a name of its set, by the instructions `region` that the step of a
certificate computes `v` from? -/
partial def errKnown (src : ErrSource) (f : Func) (region : Std.HashMap InstId Inst)
    (brs : Std.HashMap InstId (Array (InstId × Val))) (t : TyId) (v : Val) : Bool :=
  if !hasDeclaredErr f t then true else
  let known := errKnown src f region brs
  match v with
  | .inst x => match (region[x]?).map Inst.op with
    -- The hypothesis of a parameter is about the set of its own type. A theorem about results has none.
    | some (.arg k) => match (f.params[k]?).bind (f.types[·]?), f.types[t]? with
      | some (.errorSet (some names)), some (.errorSet (some set)) => !src.result && names == set
      | _, _ => false
    | some (.wrapOptional a) => match f.types[t]? with
      | some (.optional c) => known c a
      | _ => false
    | some (.wrapErrPayload a) => match f.types[t]? with
      | some (.errorUnion _ c) => known c a
      | _ => false
    | some (.wrapErr a) => match f.types[t]? with
      | some (.errorUnion s _) => known s a
      | _ => false
    | some (.aggregateInit elems) => match f.types[t]? with
      | some (.array _ c _) => elems.all (known c)
      | some (.struct _ _ fields) => elems.size == fields.size && (fields.zip elems).all fun ((_, c), a) => known c a
      | some (.tuple fields) => elems.size == fields.size && (fields.zip elems).all fun (c, a) => known c a
      | _ => false
    -- The value of a `br` out of a loop is a variable after the loop.
    | some (.block _) => (brs.getD x #[]).all fun (i, a) => region.contains i && known t a
    -- The future of a task: `Certificate.fragment` compares the result types.
    | some (.call (.func n _ (some w)) _) => Sem.boundFn? f n matches some (.thread .futureAsync) && src.funcs.any (·.name == w)
    -- `@errorCast`, and the wider set of a function that passes an error on.
    | some (.bitcast _ (.inst y)) => (region[y]?).any fun i => (f.types[i.ty]? matches some (.errorSet _)) && known t (.inst y)
    | some (.errCode (.inst y)) => ((region[y]?).bind (src.callErrs f ·.op)).any (setHas f t)
    | some op => match f.types[t]? with
      | some (.errorUnion s c) => !hasDeclaredErr f c && (src.callErrs f op).any (setHas f s)
      | _ => false
    | _ => false
  | .undef _ => false
  | v => match (Sem.constAgg f.noBody v).run with
    | some (.ok w) => Sem.valOkIn f (f.types.size + 1) t w
    | _ => false

/-- The values of the `br`s to each block in `regions`, with their instructions. -/
def brValues (regions : Array (Array Inst)) : Std.HashMap InstId (Array (InstId × Val)) :=
  regions.foldl (init := ∅) fun m region => region.foldl (init := m) fun m i => match i.op with
    | .br b v => m.insert b ((m.getD b #[]).push (i.id, v))
    | _ => m

/-- The functions of the program whose results with a declared error have a theorem `errs_<fn>`, a callee before its
callers: no loop, and each `ret` has a value that `errKnown` knows. -/
def errResults (funcs : Array Func) : Array Func := Id.run do
  let holds (known : Array Func) (f : Func) : Bool :=
    let regions := loopRegions f.body
    let region := outsideLoops f.body
    let byId : Std.HashMap InstId Inst := region.foldl (fun m i => m.insert i.id i) {}
    regions.size == 1 && region.all fun i => match i.op with
      | .ret v => errKnown { funcs := known, result := true } f byId (brValues regions) f.ret v
      | .retLoad _ => false
      | _ => true
  let mut known := #[]
  let mut left := funcs.filter fun f => !f.body.isEmpty && hasDeclaredErr f f.ret && hasErrTest f f.ret
  for _ in [0:left.size] do
    let (more, rest) := left.partition (holds known)
    if more.isEmpty then break
    known := known ++ more
    left := rest
  return known

/-- The stores of `f` of a value with an error of a declared set that have no rule: the value has a type without a
test, or an error whose name the step does not know. A store of `undefined` writes no error. `tasks`: `errResults`;
a function with a loop does not use them, as the lemmas of its parts have no such rule. -/
def errStores (f : Func) (tasks : Array Func) : Array InstId :=
  let regions := loopRegions f.body
  let types : Std.HashMap InstId TyId := regions.foldl (fun m r => r.foldl (fun m i => m.insert i.id i.ty) m) {}
  let brs := brValues regions
  let src : ErrSource := { funcs := if regions.size == 1 then tasks else #[] }
  regions.flatMap fun region =>
    let byId : Std.HashMap InstId Inst := region.foldl (fun m i => m.insert i.id i) {}
    region.filterMap fun i => match i.op with
      | .store _ v => match (match v with | .inst x => types[x]? | _ => v.constTy?) with
        | some t => if !hasDeclaredErr f t || (hasErrTest f t && (v matches .undef _ || errKnown src f byId brs t v)) then none
          else some i.id
        | none => none
      | _ => none

end Air2Lean.Certificate
