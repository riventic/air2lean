import Air2Lean.Emit
import Air2Lean.Sem

/-!
# Where the errors of a declared set come from, in certificates

The Lean type `Zig.ErrName` has every name, and an error set that a program declares has some. Two rules of a
certificate need that an error is one of its set: a store in memory of a value that holds it (`Sem.Stored.storeEncOn`),
and the theorem about the results of a called function (below). The step computes the value on each path of the function,
so this file follows a value to its parts (`errFacts`), and names for each what says that the set has it (`ErrFact`):

* a constant's error is a name, and a parameter has a hypothesis, which `Sem.argsOk` gives (`Sig.errNames`);
* a load through the type's dictionary reads only the errors of the set (`Sem.Stored.readErrs`);
* a called function has a theorem that every result passes the test of its type (`errLaws`, `<g>_errs`; as `<g>_defined`
  for the tagged unions, `Air2Lean/SemDefined.lean`), and so has the function of a task;
* an error that moves to a larger set is one of it (`.within`).

What has none of these is refused with its source as the reason: a tagged union with an error in it, a value that a loop
takes from outside or gives, and the result of a call without such a theorem.
-/

namespace Air2Lean.Certificate

/-- Holds a value of the type `t` an error of a declared set? The Lean type `Zig.ErrName` has every name, so an
encoding need not be a value of the type (`Sem.Typed`): a parameter has a hypothesis, and a store and a result a test
(`errFacts`). -/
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

/-- What a step uses to know that an error is one of its declared set. -/
inductive ErrFact where
  /-- A load of the type `t` through its dictionary. -/
  | load (t : TyId)
  /-- A call of the function: `ErrLaw`. -/
  | call (callee : String)
  /-- An `Io.async` of the function: `ErrLaw`. -/
  | task (worker : String)
  /-- `Io.checkCancel` (`Sem.returns_checkCancel`). -/
  | cancel
  /-- The set of names `small` is a part of `large`. -/
  | within (small large : Array String)
  deriving BEq

/-- A function with the theorem that each of its results passes the test of its type, and what the proof uses. -/
structure ErrLaw where
  func : Func
  facts : Array ErrFact

/-- What the values of a function can have their errors from: `laws` of the functions that it calls, and `noLaw` with why
another one has none. `tasks`: also of those that it runs by `Io.async`. -/
structure ErrSource where
  laws : Array ErrLaw := #[]
  noLaw : Array (String × String) := #[]
  tasks : Bool := false

/-- Why the function `n` has no law. -/
def ErrSource.why (src : ErrSource) (n : String) : String :=
  ((src.noLaw.find? (·.1 == n)).map (·.2)).getD "which nothing describes"

/-- The instructions of a function as `errFacts` reads them: `region` is what one step of its certificate computes,
`brs` the values of the `br`s to each block, `localOf` the local that a pointer is into, of those that have the value
itself (register locals and read-only copies), and `stored` the values that the function writes to each and to its parts. -/
structure ErrRegion where
  region : Std.HashMap InstId Inst
  brs : Std.HashMap InstId (Array (InstId × Val))
  localOf : InstId → Option InstId
  stored : InstId → Option (Array (TyId × Val))

/-- Is the error set of each error in a value of the type `u` a part of that in the type `t`? The pairs that are not the
same set. -/
partial def errsWithin (f : Func) (u t : TyId) : Option (Array ErrFact) :=
  if u == t || !hasDeclaredErr f t then some #[] else
  match f.types[u]?, f.types[t]? with
  | some (.errorSet (some l)), some (.errorSet (some m)) =>
    if l == m then some #[] else if l.all m.contains then some #[.within l m] else none
  | some (.errorUnion s c), some (.errorUnion s' c') => return (← errsWithin f s s') ++ (← errsWithin f c c')
  | some (.optional c), some (.optional c') => errsWithin f c c'
  | _, _ => none

/-- Is the result type of the called function `g` the type `t` of its caller `f`, as far as the test of its errors goes? -/
partial def sameErrs (g : Func) (u : TyId) (f : Func) (t : TyId) : Bool :=
  match g.types[u]?, f.types[t]? with
  | some (.errorSet l), some (.errorSet m) => l == m
  | some (.errorUnion s c), some (.errorUnion s' c') => sameErrs g s f s' && sameErrs g c f c'
  | some (.optional c), some (.optional c') | some (.array _ c _), some (.array _ c' _) => sameErrs g c f c'
  | some (.struct n ..), some (.struct n' ..) => n == n'
  | some (.tuple us), some (.tuple ts) => us.size == ts.size && (us.zip ts).all fun (u, t) => sameErrs g u f t
  | _, _ => !hasDeclaredErr g u && !hasDeclaredErr f t

/-- What says that every error in the value `v` of the type `t` has a name of its set, or where the one comes from of which
nothing does. `seen`: the locals whose stored values are being followed. -/
partial def errFacts (src : ErrSource) (f : Func) (r : ErrRegion) (t : TyId) (v : Val) (seen : List InstId := []) :
    Except String (Array ErrFact) := do
  if !hasDeclaredErr f t then return #[]
  if !hasErrTest f t then throw "in a tagged union, which has no test of its errors"
  let known (t : TyId) (v : Val) := errFacts src f r t v seen
  let each (parts : Array (TyId × Val)) := parts.foldlM (init := #[]) fun out (t, v) => return out ++ (← known t v)
  let other : Except String (Array ErrFact) := throw "in a value of another type"
  match v with
  | .inst x =>
    let some i := r.region[x]? | throw "that a loop takes from outside, or gives"
    -- A value of the type `i.ty` whose errors `facts` are about.
    let own (facts : Array ErrFact) : Except String (Array ErrFact) := match errsWithin f i.ty t with
      | some more => pure (facts ++ more)
      | none => throw "of a larger set"
    let part (a : Val) : Except String (Array ErrFact) := match a with
      | .inst y => match r.region[y]? with
        | some j => do own (← known j.ty a)
        | none => throw "that a loop takes from outside, or gives"
      | _ => other
    match i.op with
    | .arg _ => own #[]
    | .wrapOptional a => match f.types[t]? with
      | some (.optional c) => known c a
      | _ => other
    | .wrapErrPayload a => match f.types[t]? with
      | some (.errorUnion _ c) => known c a
      | _ => other
    | .wrapErr a => match f.types[t]? with
      | some (.errorUnion s _) => known s a
      | _ => other
    | .aggregateInit elems =>
      let all (ts : Array TyId) := if elems.size == ts.size then each (ts.zip elems) else other
      match f.types[t]? with
      | some (.array _ c _) => each (elems.map (c, ·))
      | some (.struct _ _ fields) => all (fields.map (·.2))
      | some (.tuple fields) => all fields
      | _ => other
    -- The value of a `br` out of a loop is a variable after the loop.
    | .block _ => (r.brs.getD x #[]).foldlM (init := #[]) fun out (k, a) => do
      unless r.region.contains k do throw "that a loop takes from outside, or gives"
      return out ++ (← known t a)
    -- `@errorCast`, and the wider set of a function that passes an error on.
    | .bitcast _ a => if f.types[i.ty]? matches some (.errorSet _) | some (.errorUnion ..) then known t a else other
    | .optPayload a | .errPayload a | .errCode a | .«try» a _ | .structFieldVal a _ => part a
    | .load (.inst p) =>
      let some a := r.localOf p | own #[.load i.ty]
      if seen.contains a then own #[] else
      match r.stored a with
      | some vs => do own (← vs.foldlM (init := #[]) fun out (t, v) => return out ++ (← errFacts src f r t v (a :: seen)))
      | none => throw "of a local in a function with a loop"
    | .load _ | .ptrElemVal .. | .sliceElemVal .. => own #[.load i.ty]
    | .call (.func n _ worker) args => match Sem.boundFn? f n with
      | some (.thread .checkCancel) => own #[.cancel]
      | some (.thread .futureAsync) => match worker with
        | some w =>
          if !src.tasks then throw "of a task, in a function with a loop"
          -- `Certificate.fragment` compares the result types.
          else if let some law := src.laws.find? (·.func.name == w) then
            if law.func.params.any (hasDeclaredErr law.func) then
              throw s!"that the task `{w}` gives, which takes a declared error"
            else own #[.task w]
          else throw s!"that the task `{w}` gives, {src.why w}"
        | none => other
      | some _ => throw s!"from `{n}`"
      | none => match src.laws.find? (·.func.name == n) with
        | none => throw s!"from the call of `{n}`, {src.why n}"
        | some law =>
          let g := law.func
          unless sameErrs g g.ret f i.ty do throw s!"from the call of `{n}`, whose type is another one there"
          -- The theorem has the hypotheses of the parameters.
          let facts ← (g.params.zip args).foldlM (init := #[ErrFact.call n]) fun out (p, a) => do
            if !hasDeclaredErr g p then return out
            let u := match a with
              | .inst y => (r.region[y]?).map (·.ty)
              | _ => a.constTy?
            let some u := u | throw "that a loop takes from outside, or gives"
            unless sameErrs g p f u do throw s!"from the call of `{n}`, whose parameter has another type there"
            return out ++ (← known u a)
          own facts
    | .call .. => throw "from a call through a pointer"
    | .arrayElemVal .. => throw "in an item of an array"
    | _ => throw "from an instruction that no theorem describes"
  | .undef _ => throw "that is undefined"
  | v => match (Sem.constAgg f.noBody v).run with
    | some (.ok w) => if Sem.valOkIn f (f.types.size + 1) t w then return #[] else throw "in a constant that is no value of its type"
    | _ => throw "in a constant with an undefined part"

/-- The values of the `br`s to each block in `regions`, with their instructions. -/
def brValues (regions : Array (Array Inst)) : Std.HashMap InstId (Array (InstId × Val)) :=
  regions.foldl (init := ∅) fun m region => region.foldl (init := m) fun m i => match i.op with
    | .br b v => m.insert b ((m.getD b #[]).push (i.id, v))
    | _ => m

/-- The locals of a function that have the value itself, `locals`, which a pointer is into. -/
partial def localOf? (insts : Std.HashMap InstId Inst) (locals : Array InstId) (p : InstId) : Option InstId :=
  if locals.contains p then some p else match (insts[p]?).map Inst.op with
    | some (.fieldPtr (.inst b) _) | some (.elemPtr (.inst b) _) | some (.sliceFieldPtr _ (.inst b)) | some (.bitcast _ (.inst b)) =>
      localOf? insts locals b
    | _ => none

/-- `f` as `errFacts` reads it: one region for the function and one for the body of each loop. `locals`: its register
locals and read-only copies. -/
def errRegions (f : Func) (locals : Array InstId) : Array (Array Inst × ErrRegion) :=
  let regions := loopRegions f.body
  let brs := brValues regions
  let all : Std.HashMap InstId Inst := regions.foldl (fun m is => is.foldl (fun m i => m.insert i.id i) m) {}
  let localOf := localOf? all locals
  -- Around a loop, a local is a field of the state, of which the lemmas of the parts say nothing.
  let stored (a : InstId) : Option (Array (TyId × Val)) := if regions.size != 1 then none else
    some <| (regions.flatMap id).filterMap fun i => match i.op with
      | .store (.inst q) v =>
        if localOf q != some a || v matches .undef _ then none else
          (match v with | .inst x => (all[x]?).map Inst.ty | _ => v.constTy?).map (·, v)
      | _ => none
  regions.map fun insts => (insts, { region := insts.foldl (fun m i => m.insert i.id i) {}, brs, localOf, stored })

/-- The functions of `funcs` whose results with a declared error have the theorem `<fn>_errs`, a callee before its
callers, and why the others have none. `locals`: a function's locals, as `errRegions` has them. -/
def errLaws (funcs : Array Func) (locals : Func → Array InstId) : ErrSource := Id.run do
  let facts (src : ErrSource) (f : Func) (regions : Array (Array Inst × ErrRegion)) : Except String (Array ErrFact) := do
    unless hasErrTest f f.ret do throw "which gives a tagged union with an error in it"
    let #[(insts, r)] := regions | throw "which has a loop"
    insts.foldlM (init := #[]) fun out i => match i.op with
      | .ret v => return out ++ (← (errFacts src f r f.ret v).mapError (s!"which gives an error {·}"))
      | .retLoad (.inst p) => do
        let some a := r.localOf p | return out.push (.load f.ret)
        let some vs := r.stored a | throw "which has a loop"
        vs.foldlM (init := out) fun out (t, v) =>
          return out ++ (← (errFacts src f r t v [a]).mapError (s!"which gives an error {·}"))
      | .retLoad _ => return out.push (.load f.ret)
      | _ => return out
  let mut src : ErrSource := {}
  let mut left := (funcs.filter fun f => !f.body.isEmpty && hasDeclaredErr f f.ret).map fun f => (f, errRegions f (locals f))
  for _ in [0:left.size] do
    let (more, rest) := left.partition fun (f, rs) => (facts src f rs).isOk
    if more.isEmpty then break
    src := { src with laws := src.laws ++ more.filterMap fun (f, rs) =>
      (facts src f rs).toOption.map fun facts => { func := f, facts := facts.toList.eraseDups.toArray } }
    left := rest
  return { src with noLaw := left.filterMap fun (f, rs) => match facts src f rs with
    | .error e => some (f.name, e)
    | .ok _ => none }

/-- For each store of `f` of a value with an error of a declared set: what says that the set has it, or why nothing does.
A store of `undefined` writes no error. A function with a loop does not use the theorems about tasks, as the lemmas of its
parts have no such rule. `needed`: does the store of a value to a place need the fact? `casts`: also the operand of a
`@bitCast` between two such types. -/
def errStores (f : Func) (locals : Array InstId) (needed : Val → Val → Bool) (casts : TyId → TyId → Bool)
    (src : ErrSource) :
    Array (InstId × Except String (Array ErrFact)) :=
  let regions := errRegions f locals
  let types : Std.HashMap InstId TyId := regions.foldl (fun m (is, _) => is.foldl (fun m i => m.insert i.id i.ty) m) {}
  let src := { src with tasks := regions.size == 1 }
  let tyOf (v : Val) : Option TyId := match v with | .inst x => types[x]? | _ => v.constTy?
  regions.flatMap fun (insts, r) => insts.filterMap fun i => match i.op with
    | .bitcast _ v => ((tyOf v).filter fun t => hasDeclaredErr f t && casts t i.ty).map fun t => (i.id, errFacts src f r t v)
    | .store p v => match tyOf v with
      | some t =>
        if !hasDeclaredErr f t || !needed p v || (match p with | .inst p => (r.localOf p).isSome | _ => false) then none
        else some (i.id, if v matches .undef _ then (if hasErrTest f t then pure #[] else errFacts src f r t v) else errFacts src f r t v)
      | none => none
    | _ => none

end Air2Lean.Certificate
