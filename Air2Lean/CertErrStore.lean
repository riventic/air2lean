import Air2Lean.Emit
import Air2Lean.Sem

/-!
# Which stores of declared errors have a certificate

A store in memory of a value that holds an error of a declared set has a rule where the step of a certificate can prove
that the set has the error (`Sem.Stored.storeEncOn`). The step computes the value on each path of the function: a
constant's error is a name, and a parameter's has the hypothesis `e<i>` (`Sig.errNames`). What a call, a load or a loop
gives is a variable there, and nothing says which names it has. So this file follows a stored value to its parts.
-/

namespace Air2Lean.Certificate

/-- Holds a value of the type `t` an error of a declared set? The Lean type `Zig.ErrName` has every name, so an
encoding need not be a value of the type (`Sem.Typed`): a parameter has a hypothesis, a store a test
(`errStores`). -/
partial def hasDeclaredErr (f : Func) (t : TyId) : Bool :=
  let isSet (s : TyId) : Bool := f.types[s]? matches some (.errorSet (some _))
  isSet t || match f.types[t]? with
    | some (.optional c) | some (.array _ c _) | some (.vector _ c) => hasDeclaredErr f c
    | some (.errorUnion s c) => isSet s || hasDeclaredErr f c
    | some (.struct _ _ fields) | some (.union _ _ _ fields) => fields.any fun (_, c) => hasDeclaredErr f c
    | some (.tuple fields) => fields.any (hasDeclaredErr f)
    | _ => false

/-- Has the type `t` a test of its errors (`Sem.TypedOn`)? A tagged union with a declared error in it has none. -/
partial def hasErrTest (f : Func) (t : TyId) : Bool :=
  !hasDeclaredErr f t || match f.types[t]? with
    | some (.errorSet _) => true
    | some (.optional c) | some (.array _ c _) | some (.errorUnion _ c) => hasErrTest f c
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

/-- Has every error in the value `v` of the type `t` a name of its set, by the instructions `region` that the step of a
certificate computes `v` from? -/
partial def errKnown (f : Func) (region : Std.HashMap InstId Inst) (brs : Std.HashMap InstId (Array (InstId × Val)))
    (t : TyId) (v : Val) : Bool :=
  if !hasDeclaredErr f t then true else
  let known := errKnown f region brs
  match v with
  | .inst x => match (region[x]?).map Inst.op with
    -- The hypothesis of a parameter is about the set of its own type.
    | some (.arg k) => match (f.params[k]?).bind (f.types[·]?), f.types[t]? with
      | some (.errorSet (some names)), some (.errorSet (some set)) => names == set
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
    | _ => false
  | .undef _ => false
  | v => match (Sem.constAgg f.noBody v).run with
    | some (.ok w) => Sem.valOkIn f (f.types.size + 1) t w
    | _ => false

/-- The stores of `f` of a value with an error of a declared set that have no rule: the value has a type without a
test, or an error whose name the step does not know. A store of `undefined` writes no error. -/
def errStores (f : Func) : Array InstId :=
  let regions := loopRegions f.body
  let types : Std.HashMap InstId TyId := regions.foldl (fun m r => r.foldl (fun m i => m.insert i.id i.ty) m) {}
  let brs := regions.foldl (init := (∅ : Std.HashMap InstId (Array (InstId × Val)))) fun m region =>
    region.foldl (init := m) fun m i => match i.op with
      | .br b v => m.insert b ((m.getD b #[]).push (i.id, v))
      | _ => m
  regions.flatMap fun region =>
    let byId : Std.HashMap InstId Inst := region.foldl (fun m i => m.insert i.id i) {}
    region.filterMap fun i => match i.op with
      | .store _ v => match (match v with | .inst x => types[x]? | _ => v.constTy?) with
        | some t => if !hasDeclaredErr f t || (hasErrTest f t && (v matches .undef _ || errKnown f byId brs t v)) then none
          else some i.id
        | none => none
      | _ => none

end Air2Lean.Certificate
