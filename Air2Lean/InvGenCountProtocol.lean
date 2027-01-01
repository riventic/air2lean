import Air2Lean.InvGenCount
import Air2Lean.InvGenFollow

/-!
# The counted statement in a protocol (P09, docs/invariant-synthesis.md)

A loop that counts a local up to a bound, in a function that runs in a protocol (`Zig.Conc.Proto`). What holds after `i`
iterations is what the specification says of the bound, at `i` (`Air2Lean/InvGenCount.lean` does the same for a triple). The
specification (`--contract`) is one of two:

* **a statement about the function that runs the loop**, a definition `params → Prop` that says `P.WP t (F …) Q G m d`. The
  invariant is the postcondition at the value that the function returns at the exit of the loop's test. It says where the
  thread is, with what it owns there, so no step of the protocol has to give the place;
* **a theorem that starts the protocol**, `… → P.inv G m`, for a loop before the start: the thread runs alone there and has
  no place yet (`Air2Lean/InvGenProtocol.lean` refuses it). The invariant is what the theorem asks for, with its ghost
  values `G`.

In both, the count is in the place of the bound. A bound that is a term of the function's parameters (`cap`) is replaced
where it occurs. A bound that is a number of the program (`4`) can also be something else in the specification, such as a
size. So it is replaced where a quantifier ranges over it (`∀ k < 4, …`), or if the specification has it once; else the loop
is refused.

A bound on the stops left (`d' ≤ d`) is left out: the loop's rule gives it at the exits (`Zig.Conc.Proto.WP.loop_within`),
whose post is the goal's own, so there is no exit post. Before the protocol starts the thread passes no stop, so such a loop
has a measure. A local that every iteration keeps is a parameter of the invariant.

The loops are those of a translated function or of a code structure, as in `Air2Lean/InvGenProtocol.lean`. The generator does
not walk the step, as for the other loops over a protocol: a wrong invariant fails in the module's proof.
-/

open Lean Meta

namespace Air2Lean.InvGen

namespace Count

open Offer (norm show')
open Protocol (stepOf? placeOf? conjuncts conjunct Code ways repeats? countersOn startsAt localAt)

/-- What an invariant is written from. -/
structure Parts where
  doc : String
  /-- What the definition can have as parameters, in this order: it has the ones that it names, with the ones of
  their types. -/
  params : Array Expr
  /-- The locals. -/
  s : Expr
  /-- The ghost values and the memory. -/
  G : Expr
  m : Expr
  exs : Array Expr
  facts : Array Expr
  /-- The locals that every iteration keeps, terms of `s`, with their names. -/
  kept : Array (Name × Expr)
  /-- The iterations left, a term of `s`. -/
  meas? : Option Expr := none
  /-- A term over the definition's own variables. -/
  out : Expr → Expr

/-- The definitions of the loop `name`, checked to elaborate. -/
def write (ns : Name) (name : String) (p : Parts) : MetaM LoopOut := do
  let kept ← p.kept.mapM fun (n, e) => return (n, ← inferType e)
  withLocalDeclsDND kept fun vs => do
  let facts := (← (p.kept.zip vs).mapM fun ((_, e), v) => mkEq e v) ++ p.facts |>.map p.out
  let params := p.params ++ vs
  let mut used := #[]
  for x in params.reverse do
    let names (e : Expr) : Bool := (p.out e).containsFVar x.fvarId!
    if facts.any names || (← (used ++ p.exs ++ #[p.s, p.G]).anyM fun y => return names (← inferType y)) then
      used := used.push x
  used := used.reverse
  -- (the definition's own variables are `s`, `G` and `m`)
  let mut lctx ← getLCtx
  let mut taken := #[`s, `G, `m]
  for (x, n) in #[p.s, p.G, p.m].zip taken do lctx := lctx.setUserName x.fvarId! n
  for x in params ++ p.exs do
    if used.contains x || p.exs.contains x then
      let mut n := (lctx.get! x.fvarId!).userName.eraseMacroScopes
      while taken.contains n do n := n.appendAfter "'"
      taken := taken.push n
      lctx := lctx.setUserName x.fvarId! n
    else lctx := lctx.setUserName x.fvarId! `_
  withLCtx lctx (← getLocalInstances) do
  let text (e : Expr) : MetaM String := show' ns (p.out e)
  let binders (names : Expr → Bool) : MetaM String := do
    let bs ← (used.filter names).mapM fun x => do
      let d ← x.fvarId!.getDecl
      let ty ← text d.type
      return if d.binderInfo.isInstImplicit then s!"[{ty}] " else
        if d.binderInfo.isImplicit || ty == "Type" then s!"\{{d.userName} : {ty}} " else s!"({d.userName} : {ty}) "
    return String.join bs.toList
  let quantified ← p.exs.mapM fun x => return s!"∃ {← x.fvarId!.getUserName} : {← text (← inferType x)}, "
  let (inner, outer) := facts.partition fun f => p.exs.any fun x => f.containsFVar x.fvarId!
  let conj (fs : Array Expr) : MetaM (List String) := return (← fs.mapM (conjunct text)).toList
  let last := String.join quantified.toList ++ " ∧\n    ".intercalate (← conj inner)
  let locals ← text (← inferType p.s)
  let inv := s!"/-- The invariant of `{name}`, {p.doc} -/\n\
    def {name}.inv {← binders fun _ => true}(s : {locals}) (G : {← text (← inferType p.G)}) \
    (m : Zig.Mem) (_ : Nat) : Prop :=\n  \
    {" ∧\n  ".intercalate ((← conj outer) ++ (if inner.isEmpty then [] else [last]))}\n"
  let meas ← match p.meas? with
    | none => pure ""
    | some e => do
      -- (the ones that the measure or the locals' type names, with the ones of their types)
      let mut own := #[]
      for x in used.reverse do
        let names (e : Expr) : Bool := (p.out e).containsFVar x.fvarId!
        if names e || (← (own.push p.s).anyM fun y => return names (← inferType y)) then own := own.push x
      pure s!"\n/-- The iterations of `{name}` that are left. -/\n\
        def {name}.meas {← binders own.contains}(s : {locals}) : Nat :=\n  {← text e}\n"
  Protocol.elaborate ns (inv ++ meas)
  return {
    family := "count", text := inv ++ meas, pruned := #[], imports := #[]
    credits := Json.mkObj [("none", "a concurrent loop: its run in a protocol counts the stops left, not credits")]
    unwalked? := some "the step is the module's proof: the premises of the body's calls are its arguments" }

/-- The conjuncts of the postcondition `Q` of the statement `rule` at the value `v`, with its existentials, the ghost
values and the memory after the run. `d`: the stops left before it. -/
def promise {α : Type} (rule : Name) (post d : Expr) (k : (facts exs : Array Expr) → (G m : Expr) → MetaM α) : MetaM α :=
  lambdaTelescope post fun state post => do
  let #[G, m, d'] := state | throwError "a statement `{rule}` whose post is not a function of the value and the state"
  conjuncts post #[] #[] fun facts exs => do
  -- (the loop's rule bounds the stops left)
  let facts := facts.filter fun f => !(f.isAppOfArity ``LE.le 4 && f.getArg! 2 == d' && f.getArg! 3 == d)
  if facts.any (·.containsFVar d'.fvarId!) then
    throwError "the postcondition of `{rule}` says more of the stops left than that they are no more than at the start"
  k facts exs G m

/-- The loop `body` with the exit test `again` of a translated function, by the statement `rule` about the function;
`none`: the loop counts nothing. -/
def defineIn (ns body again rule : Name) : MetaM (Option LoopOut) := do
  Option.join <$> withStatement (says := (stepOf? · |>.isSome)) rule fun ps qs concl => do
  let some (cmd, Q) := stepOf? concl | throwError "a statement `{rule}` that is no run in a protocol"
  let vars := ps ++ qs
  withLoop ns body again vars (← norm cmd) fun L => do
  let props ← vars.filterM fun v => do isProp (← inferType v)
  let vars := vars.filter (!props.contains ·)
  let A ← L.atCount props
  let { n, iN, nN, mapped, .. } := A
  let given ← props.mapM inferType
  promise rule (← atExit (← norm Q) L.last.2 L.last.1 L.s) (concl.getArg! 9) fun facts exs G m => do
  -- (a conjunct that a hypothesis has word for word stays as it is)
  let counted := facts.map fun f => if given.contains f then f else A.sub f
  if counted == facts then
    throwError "the postcondition of `{rule}` does not depend on the number of iterations `{← show' ns n}`"
  let mut kept := #[]
  for (f, start) in L.starts do
    if start matches .pinned _ then kept := kept.push (f, ← field L.σ.constName! L.s f)
  write ns (relName ns body) {
    doc := s!"a loop that counts `{L.index}`: the postcondition of `{relName ns rule}`\nfor as many iterations as are done."
    params := L.xs ++ vars.filter fun v => !mapped.any (·.1 == v)
    s := L.s, G, m, exs, kept
    facts := #[← mkAppM ``LE.le #[iN, nN]] ++ counted
    out := (·.replaceFVars (mapped.map (·.1)) (mapped.map (·.2))) }

/-- How often the number `n` occurs in `e`. -/
partial def occurrences (n : Nat) (e : Expr) : Nat :=
  if e.nat? == some n then 1 else match e with
    | .app f a => occurrences n f + occurrences n a
    | .lam _ t b _ | .forallE _ t b _ => occurrences n t + occurrences n b
    | .letE _ t v b _ => occurrences n t + occurrences n v + occurrences n b
    | .mdata _ b | .proj _ _ b => occurrences n b
    | _ => 0

/-- The facts with `v` for the bound `n`, a number: where a quantifier ranges over it, else where they have it once. -/
def atNumber (rule : Name) (n : Nat) (v : Expr) (facts : Array Expr) : MetaM (Array Expr) := do
  let ranges := facts.map (·.replace fun e =>
    if e.isAppOfArity ``LT.lt 4 && (e.getArg! 2).isBVar && (e.getArg! 3).nat? == some n then some (.app e.appFn! v) else none)
  if ranges != facts then return ranges
  match facts.foldl (fun k f => k + occurrences n f) 0 with
  | 0 => throwError "`{rule}` says nothing of the number of iterations, {n}"
  | 1 => return facts.map (·.replace fun e => if e.nat? == some n then some v else none)
  | k => throwError "`{rule}` has the number of iterations, {n}, {k} times, and no quantifier ranges over it: \
      nothing says which of them is the count"

/-- What the iterations of a loop of a code structure do to its locals. -/
structure Counts where
  /-- The locals that every iteration raises by 1 after a test that they are below a number. -/
  counts : Array (Expr × Nat)
  /-- The locals that every iteration keeps. -/
  kept : Array Expr

/-- `k` with the count of the loop `b` with the exit test `a`, which the program `runner` runs from 0, over the locals `s`;
`none`: a path that repeats it makes one of the protocol's steps `rules`, or no local counts it. -/
def withCount {α : Type} (code : Code) (rules : Array Name) (b a runner : Expr)
    (k : (s count : Expr) → (n : Nat) → (kept : Array (Name × Expr)) → MetaM α) : MetaM (Option α) := do
  withReducible <| forallTelescopeReducing (← inferType b) fun bs ty => withDefault do
  unless ty.isAppOfArity `Zig.CM 3 do return none
  let σ := ty.getArg! 1
  withLocalDeclD `s σ fun s => do
  let locals ← code.fields.filterM fun f => do
    let .forallE _ d t _ ← inferType f | return false
    return d == σ && !t.hasLooseBVars && t != σ
  let found ← IO.mkRef (none : Option Counts)
  let out ← IO.mkRef false
  ways { code, rules } (b.beta bs) { state? := some s } fun w => do
    if w.loop || !w.steps.isEmpty then out.set true
    match ← w.value?.bindM (repeats? code a) with
    | none => out.set true
    | some false => pure ()
    | some true =>
      let some last := w.state? | out.set true
      let counts ← (← countersOn code s w).filterMapM fun c => do
        let below := w.tests.findSome? fun t => do
          let (_, l, r) ← t.eq?
          guard (r.isConstOf ``Bool.true && l.isAppOfArity `Zig.lt 4 && l.getArg! 2 == c.value &&
            (l.getArg! 1).isConstOf ``Bool.false)
          return l.getArg! 3
        let some n ← below.bindM (getBitVecValue? ·) | return none
        return if c.step == 1 then some (c.value, n.2.toNat) else none
      let kept ← locals.filterM fun f => return (← localAt code (mkApp f last)) == mkApp f s
      found.modify fun
        | none => some { counts, kept }
        | some c => some { counts := c.counts.filter counts.contains, kept := c.kept.filter kept.contains }
  if ← out.get then return none
  let some { counts, kept } := ← found.get | return none
  let some (count, n) := counts[0]? | return none
  let entries ← IO.mkRef 0
  ways { code, rules, target? := b.getAppFn } runner {} fun w => do
    unless w.loop do return
    unless w.steps.isEmpty do out.set true
    entries.modify (· + 1)
    let starts ← (w.state?.map (startsAt code s #[{ value := count, step := 1, tested := true }])).getD (pure #[])
    unless starts.any (·.2 == 0) do throwError "the count `{count}` does not start at 0"
  if (← entries.get) == 0 || (← out.get) then return none
  some <$> k s count n (← kept.mapM fun f => return (← f.fvarId!.getUserName, mkApp f s))

/-- The field of the code structure that `cmd` calls, and the structure (`K` in `K.work p`). -/
def callOf? (code : Code) (cmd : Expr) : MetaM (Option (Expr × Expr)) := do
  let some f := cmd.getAppFn.constName? | return none
  let some info ← getProjectionFnInfo? f | return none
  unless info.ctorName.getPrefix == code.struct do return none
  let some K := cmd.getAppArgs[info.numParams]? | return none
  return (code.fields[info.i]?).map (·, K)

/-- The loop `b` with the exit test `a` of the code structure `code`, which the program `runner` runs, by the specification
`rule`: a statement about the function of the structure that runs it, or a theorem that starts the protocol. `none`: it is
about neither, or the loop is not of the family's kind. `rules`: the protocol's steps. -/
def defineShared (ns : Name) (name : String) (code : Code) (b a runner : Expr) (rule : Name) (rules : Array Name) :
    MetaM (Option LoopOut) := do
  -- the definitions by the facts `facts` at the bound: `K` is the code structure
  let define (K : Expr) (what : String) (before : Bool) (params exs facts : Array Expr) (G m : Expr) :
      MetaM (Option LoopOut) := withCount code (if before then rules else #[]) b a runner fun s count n kept =>
    withLocalDeclD `k (mkConst ``Nat) fun v => do
      let facts ← atNumber rule n v facts
      let fields ← (getStructureFields (← getEnv) code.struct).mapM (mkProjection K)
      let args := (← whnf (← inferType K)).getAppArgs
      let own (e : Expr) : Expr := (e.replaceFVars code.fields fields).replaceFVars code.params args
      let counted ← mkEq (← mkAppM ``BitVec.toNat #[count]) v
      write ns name {
        doc := s!"a loop that counts `{← show' ns count}`: {what} `{relName ns rule}`\nfor as many iterations as are done."
        params, s, G, m, exs := #[v] ++ exs, kept
        facts := #[counted, ← mkAppM ``LE.le #[v, mkNatLit n]] ++ facts
        meas? := ← if before then some <$> mkAppM ``HSub.hSub #[mkNatLit n, ← mkAppM ``BitVec.toNat #[count]] else pure none
        out := own }
  let run ← withStatement (says := (stepOf? · |>.isSome)) rule fun ps qs concl => do
    let some (cmd, Q) := stepOf? concl | return none
    let some (f, K) ← callOf? code cmd | return none
    -- (the function has to be the one that runs the loop)
    let runs ← code.eqs.anyM fun eq => forallTelescope eq fun _ c => do
      let (lhs, rhs) := (c.getArg! 1, c.getArg! 2)
      return lhs.getAppFn == f && (rhs.find? (· == b)).isSome
    unless runs do return none
    let ty ← whnfR (← inferType Q)
    withLocalDeclD `a ty.bindingDomain! fun a => do
    promise rule (Q.beta #[a]) (concl.getArg! 9) fun facts exs G m => do
      if facts.any (·.containsFVar a.fvarId!) then
        throwError "the postcondition of `{rule}` depends on the value that the function returns"
      let params ← (ps ++ qs).filterM fun v => return !(← isProp (← inferType v))
      define K "the postcondition of" false params exs facts G m
  if let some out := run then return out
  unless (← getConstInfo rule).isTheorem do return none
  forallTelescope (← getConstInfo rule).type fun xs concl => do
    unless concl.isAppOfArity `Zig.Conc.Proto.inv 5 && (concl.getArg! 4).isFVar do return none
    let (G₀, m) := (concl.getArg! 3, concl.getArg! 4)
    let props ← xs.filterM fun x => do isProp (← inferType x)
    let params := xs.filter fun x => x != m && !props.contains x
    withLocalDeclD `K (mkAppN (← mkConstWithLevelParams code.struct) code.params) fun K => do
    withLocalDeclD `G (← inferType G₀) fun G => do
      define K "what starts the protocol by" true (code.params ++ #[K] ++ params) #[]
        (#[← mkEq G G₀] ++ (← props.mapM inferType)) G m

end Count

/-- The counted statement in a protocol (`Air2Lean/InvGenCountProtocol.lean`): a loop that counts, in a function with a statement
about its run in a protocol, or before the protocol starts. -/
def countProtocolFamily : Family := fun ns body again contracts => do
  let S := body.getPrefix
  let env ← getEnv
  unless isStructure env S do
    let some (rule, _) ← Retry.statementOf? body contracts fun e => (Protocol.stepOf? e).map (·.1) | return none
    return ← Count.defineIn ns body again rule
  let some idx := env.getModuleIdxFor? S | return none
  let rules ← Protocol.steps (contracts.map (·.2))
  let out ← IO.mkRef (none : Option LoopOut)
  Protocol.forLoops env.header.moduleNames[idx.toNat]! S fun code b a runner => do
    if S ++ (← b.fvarId!.getUserName) == body then
      for (_, rule) in contracts do
        if (← out.get).isNone then out.set (← Count.defineShared ns (relName ns body) code b a runner rule rules)
  out.get

end Air2Lean.InvGen
