import Air2Lean.InvGenProtocol

/-!
# Loops whose thread is where the value last read says (P09, docs/invariant-synthesis.md)

The family of `Air2Lean/InvGenProtocol.lean` where a step has more than one **outcome**: a load of a futex word or a
compare-exchange leaves the thread at a place that depends on the value it gives. Such a step is stated in
**continuation form**, for every post `Q`:

    (∀ …, facts → P.inv (upd G₁ t place) m' → Q (v, s) G₁ m' k) → P.WP t (cmd.run s) Q G m n

with a case (a conjunct, or an alternative of a premise) for each outcome. The generator reads every outcome as a way of
its own through the loop's body: the outcome's value decides the tests that follow (`state != 1`), so only the outcomes
that the code repeats the loop with are left. Along a way it follows the thread's place from step to step. What it
finds at the end of a way that goes round again is a **place of the loop**:

* a value that a step takes from the iteration, or that an outcome quantifies, is the local that holds it at the start of the
  next iteration (`state`), and an existential without one. What the outcomes say of it is a fact of the invariant, and so
  is what the last one says of the memory, if no command follows it;
* the place at which the loop is entered is another place of the loop, if it is not an instance of these.

The invariant is that the thread is at one of the places of the loop. It has to be kept: the generator follows the body again
from each of them, and refuses the loop if a step is not from there or an iteration ends at none of them. Two places are compared
up to the equations between places that are given with the steps (`E.set (E.set g p) q = E.set g q`).

The loop's rule is `Zig.Conc.Proto.WP.loop_within` (`ZigLean/Sep/Inv/Protocol.lean`), which also bounds the stops that are left:
the invariant says nothing of them.
-/

open Lean Meta

namespace Air2Lean.InvGen

namespace Protocol

open Offer (show')

/-- The largest number of places that a loop's invariant has. -/
def maxPlaces : Nat := 4

/-- What is closed over in `Places`: `places P t alt…`, where an `alt` is `fun vars => alt place fact…`. -/
def placesTag : Expr := mkConst `Air2Lean.InvGen.Protocol.places

/-- `e` with metavariables for its first `n` variables, under their names. -/
def openMeta (e : Expr) (n : Nat) : MetaM Expr := do
  let mut e := e
  for _ in [0:n] do
    let .lam x d b _ := e | break
    e := b.instantiate1 (← mkFreshExprMVar d (userName := x))
  return e

/-- Places of a loop: `fun params m => places P t alt…`. The locals at the start of an iteration are free in it. -/
structure Places where
  params : Nat
  body : Expr
  deriving BEq, Inhabited

/-- The metavariables of `body`, a function of the memory, become the parameters. -/
def Places.close (body : Expr) : MetaM Places := do
  let r ← abstractMVars (← instantiateMVars body)
  return { params := r.numMVars, body := r.expr.instantiateLevelParamsArray r.paramNames (r.paramNames.map fun _ => Level.one) }

/-- The terms of the code that read a local from the locals `s`. -/
def readers (code : Code) (s : Expr) : MetaM (Array Expr) := do
  let ty ← whnfR (← inferType s)
  if let some c := ty.getAppFn.constName? then
    if isStructure (← getEnv) c then return ← (getStructureFields (← getEnv) c).mapM (mkProjection s)
  code.fields.filterMapM fun f => do
    let .forallE _ d b _ := (← inferType f).cleanupAnnotations | return none
    return if d == ty && !b.hasLooseBVars && !b.isForall && b != ty then some (mkApp f s) else none

/-- The places after the way `w`, for the locals `s` at the start of an iteration (`last?`: the locals after the way, as terms). -/
def placesAfter (code : Code) (s : Expr) (last? : Option Expr) (t : Trail) : MetaM Places := do
  if let some why := t.lost? then throwError "{why}"
  let some now := t.at? | throwError "none of the given steps is made: nothing says where the thread is"
  unless now.now do throwError "the last step says where the thread was before it only"
  let m ← mkFreshExprMVar (mkConst `Zig.Mem)
  let ofMem := match t.mem? with
    | some m' => t.memFacts.map (·.replaceFVar m' m)
    | none => #[]
  let mut place ← instantiateMVars now.place
  let mut facts ← (t.facts ++ ofMem).mapM fun f => instantiateMVars f
  -- the locals that hold the values
  let reads ← match last? with
    | some last => (← readers code s).mapM fun f => return (f, ← localAt code (f.replaceFVar s last))
    | none => pure #[]
  let mut vars := #[]
  for (x, term) in t.vars do
    let term ← valued code term
    match reads.find? fun (_, v) => v == term || v == x with
    | some (f, _) =>
      place := place.replaceFVar x f
      facts := facts.map (·.replaceFVar x f)
    | none => vars := vars.push x
  -- the facts on the variables of the place, and on theirs
  let has (e x : Expr) := e.containsFVar x.fvarId!
  let mut used := vars.filter (has place)
  let mut kept := #[]
  for _ in [0:facts.size + 1] do
    for f in facts do
      let own := vars.filter (has f)
      let shares := own.any used.contains || (own.isEmpty && (has f s || (f.find? (· == m)).isSome))
      if shares && !kept.contains f then
        kept := kept.push f
        used := used ++ own.filter (!used.contains ·)
  let used' := vars.filter used.contains
  for e in #[place] ++ kept do
    for v in (collectFVars {} e).fvarIds do
      unless code.has v || v == s.fvarId! || used'.any (·.fvarId! == v) do
        throwError "the place `{← ppExpr place}` after an iteration depends on the value `{← v.getUserName}` of the \
          iteration, which no step gives"
  -- (the open variables first: they are the parameters, so they do not depend on the iteration's)
  let pack := mkAppN placesTag (#[← instantiateMVars now.proto, ← instantiateMVars now.thread, m, place] ++ kept)
  let r ← abstractMVars (← instantiateMVars pack)
  lambdaBoundedTelescope (r.expr.instantiateLevelParamsArray r.paramNames (r.paramNames.map fun _ => Level.one)) r.numMVars
    fun ps pack => do
      let args := pack.getAppArgs
      let m := args[2]!
      let alt ← mkLambdaFVars used' (mkAppN (mkConst `Air2Lean.InvGen.Protocol.alt) (args.extract 3 args.size))
      return { params := ps.size - 1, body := ← mkLambdaFVars ((ps.erase m).push m) (mkAppN placesTag #[args[0]!, args[1]!, alt]) }

/-- The thread is at one of the places `body` (`places P t alt…`, its parameters open) for the locals `last?`. -/
def isAt (r : Reading) (s : Expr) (last? : Option Expr) (body : Expr) (now : After) : MetaM Bool := do
  let args := body.getAppArgs
  (args.extract 2 args.size).anyM fun alt => withoutModifyingState do
    unless (← isDefEq args[0]! now.proto) && (← isDefEq args[1]! now.thread) do return false
    let place := (← openMeta alt alt.getNumHeadLambdas).getArg! 0
    let last ← match last? with
      | some last => pure last
      | none => mkFreshExprMVar (← inferType s)
    samePlace r.same (← valued r.code (place.replaceFVar s last)) (← instantiateMVars now.place)

/-- The places of both `a` and `b`, whose protocol and thread are the same. -/
def Places.and (a b : Places) : MetaM Places := do
  let (x, y) := (← openMeta a.body a.params, ← openMeta b.body b.params)
  withLocalDeclD `m (mkConst `Zig.Mem) fun m => do
    let (x, y) := (x.beta #[m], y.beta #[m])
    unless (← isDefEq (x.getArg! 0) (y.getArg! 0)) && (← isDefEq (x.getArg! 1) (y.getArg! 1)) do
      throwError "the ways to the loop and through it are in two protocols, or of two threads"
    sameNames x y
    Places.close (← mkLambdaFVars #[m] (mkAppN x (y.getAppArgs.extract 2 y.getAppNumArgs)))

/-- `k` with names for the variables `xs` that are neither each other's nor the definition's own. -/
def withNames {α : Type} (xs : Array Expr) (k : MetaM α) : MetaM α := do
  let mut lctx ← getLCtx
  let mut taken := [`σ, `G, `m, `s, `K]
  for x in xs do
    let n := (← x.fvarId!.getUserName).eraseMacroScopes
    let n := if taken.contains n then
        ((List.range 100).map fun i => n.appendAfter s!"{subscript (i + 1)}").find? (!taken.contains ·) |>.getD n
      else n
    taken := n :: taken
    lctx := lctx.setUserName x.fvarId! n
  withLCtx lctx (← getLocalInstances) k
where
  subscript (n : Nat) : String := String.join ((toString n).toList.map fun c => String.singleton (Char.ofNat (c.toNat - 48 + 0x2080)))

/-- The definition of the invariant of the loop `name`, whose thread is at one of the places that the outcomes of the
steps give. `rounds from? k`: the ways that go round again. -/
def defineFollowed (ns : Name) (name : String) (r : Reading) (s : Expr) (runner : Expr)
    (rounds : Trail → (Way → MetaM Unit) → MetaM Unit) : MetaM String := do
  let code := r.code
  let all ← IO.mkRef (#[] : Array Places)
  let known (last? : Option Expr) (now : After) : MetaM Bool := do
    (← all.get).anyM fun p => withoutModifyingState do
      isAt r s last? ((← openMeta p.body p.params).beta #[← mkFreshExprMVar (mkConst `Zig.Mem)]) now
  rounds {} fun w => do
    if w.steps.isEmpty then
      throwError "a path that goes round again makes none of the given steps: nothing says where the thread is \
        after it"
    let p ← placesAfter code s w.state? w.trail
    unless ← known w.state? w.trail.at?.get! do all.modify (·.push p)
  let repeated := (← all.get).size
  if repeated == 0 then throwError "no path through the body goes round again"
  let (count, entries) := (← IO.mkRef 0, ← IO.mkRef 0)
  ways r runner {} fun w => do
    count.modify (· + 1)
    if (← count.get) > maxWays then throwError "a loop that more than {maxWays} ways lead to"
    unless w.loop do return
    entries.modify (· + 1)
    if w.trail.at?.isNone && w.trail.lost?.isNone then
      throwError "a path that leads to the loop makes none of the given steps: nothing says where the thread is \
        at the loop"
    let p ← placesAfter code s none w.trail
    unless ← known w.state? w.trail.at?.get! do all.modify (·.push p)
  if (← entries.get) == 0 then throwError "no way to the loop is read"
  let all ← all.get
  if all.size > maxPlaces then throwError "a loop with more than {maxPlaces} places of the thread"
  let places ← (all.extract 1 all.size).foldlM (·.and ·) all[0]!
  -- each iteration from one of the places ends at one of them
  lambdaBoundedTelescope places.body places.params fun xs body => lambdaTelescope body fun ms body => do
    let args := body.getAppArgs
    let (proto, thread, alts) := (args[0]!, args[1]!, args.extract 2 args.size)
    for alt in alts, i in [0:alts.size] do
      lambdaTelescope alt fun _ pack => do
        let place := pack.getArg! 0
        let start ← show' ns place
        let entered := if i < repeated then "" else s!"the loop is entered at the place `{start}`, and "
        rounds { at? := some { proto, thread, place, now := true, vars := #[], facts := #[] } } fun w => do
          if let some why := w.trail.lost? then throwError "{entered}{why}"
          let now := w.trail.at?.get!
          unless ← isAt r s w.state? body now do
            throwError "{entered}an iteration moves the thread from the place `{start}` to \
              `{← show' ns (← instantiateMVars now.place)}`, which is no place of the loop"
    -- the definition's text
    let write (after : After) : MetaM String := do
      let locals := (#[after.place] ++ after.facts).any fun e => (#[s] ++ code.fields).any (e.containsFVar ·.fvarId!)
      let doc := s!"The invariant of `{name}`, a loop whose thread is where the value that it read last says: the places\n\
        after the outcomes of the protocol's steps{if all.size > repeated then ", and the one at which the loop is entered" else ""}."
      withNames (xs ++ after.vars) do
        let rule := r.rules[0]!
        let write (K? : Option Expr) : MetaM String := do
          let parts ← match K? with
            | some K => (getStructureFields (← getEnv) code.struct).mapM (mkProjection K)
            | none => pure code.fields
          render ns name doc rule (if locals then xs else code.params ++ xs) after code (if locals then some s else none)
            (out := fun e => e.replaceFVars code.fields parts)
        if code.struct.isAnonymous || !locals then write none
        else withLocalDeclD `K (mkAppN (← mkConstWithLevelParams code.struct) code.params) fun K => write (some K)
    -- (the memory of the definition is named `m`)
    withLCtx (ms.foldl (fun l m => l.setUserName m.fvarId! `m) (← getLCtx)) (← getLocalInstances) do
    if let #[alt] := alts then
      lambdaTelescope alt fun vars pack => do
        write { proto, thread, place := pack.getArg! 0, now := true, vars, facts := pack.getAppArgs.extract 1 pack.getAppNumArgs }
    else
      let γ ← inferType ((← openMeta alts[0]! alts[0]!.getNumHeadLambdas).getArg! 0)
      withLocalDeclD `g γ fun g => do
        let any ← alts.mapM fun alt => lambdaTelescope alt fun vars pack => do
          let facts := (pack.getAppArgs.extract 1 pack.getAppNumArgs).push (← mkEq g (pack.getArg! 0))
          vars.foldrM (init := mkAndN facts.toList) fun v e => do mkAppM ``Exists #[← mkLambdaFVars #[v] e]
        let any := (any.extract 0 (any.size - 1)).foldr mkOr any.back!
        write { proto, thread, place := g, now := true, vars := #[g], facts := #[any] }

/-- The step `rule` is in continuation form: its post is any. -/
def continues (rule : Name) : MetaM Bool := do
  forallTelescope (← statementOf rule) fun _ concl =>
    return ((stepOf? concl).map (·.2.isFVar)).getD false

/-- The theorem `rule` is an equation between places. -/
def isPlaceEq (rule : Name) : MetaM Bool := do
  let ty := (← getConstInfo rule).type
  unless ← isProp ty do return false
  forallTelescope ty fun _ c => return c.isAppOfArity ``Eq 3

/-- The loop with the body `body` and the exit test `again`, which the program `runner` reaches. -/
def read (ns : Name) (name : String) (code : Code) (body again runner : Expr) (rules : Array Name)
    (same : Array Name := #[]) : MetaM LoopOut := do
  let out ← withReducible <| forallTelescopeReducing (← inferType body) fun bs ty => withDefault do
    unless ty.isAppOfArity `Zig.CM 3 do throwError "a loop whose body is not a program over the locals: `{ty}`"
    withLocalDeclD `s (ty.getArg! 1) fun s => do
      if ← rules.anyM continues then
        let r : Reading := { code, rules, fixed := bs, follow := true, same, Tgt? := some (ty.getArg! 0) }
        let rounds (t : Trail) (k : Way → MetaM Unit) : MetaM Unit := do
          let count ← IO.mkRef 0
          ways r (body.beta bs) { state? := some s, trail := t } fun w => do
            count.modify (· + 1)
            if (← count.get) > maxWays then throwError "a loop with more than {maxWays} ways through its body"
            if w.loop then throwError "a loop in the loop's body"
            let some again? ← w.value?.bindM (repeats? code again)
              | throwError "{(w.trail.lost?.map (· ++ "; ")).getD ""}a path through the body whose exit is not read: nothing \
                  says whether it goes round again"
            if again? then k w
        return ← defineFollowed ns name { r with target? := body.getAppFn } s runner rounds
      -- the paths that go round again
      let rounds ← IO.mkRef (#[] : Array Round)
      let count ← IO.mkRef 0
      ways { code, rules } (body.beta bs) { state? := some s } fun w => do
        count.modify (· + 1)
        if (← count.get) > maxWays then throwError "a loop with more than {maxWays} ways through its body"
        if w.loop then throwError "a loop in the loop's body"
        let some again? ← w.value?.bindM (repeats? code again)
          | throwError "a path through the body whose exit is not read: nothing says whether it goes round again"
        unless again? do return
        if w.steps.isEmpty then
          throwError "a path that goes round again makes none of the given steps: nothing says where the thread is \
            after it"
        let round : Round := { steps := w.steps, counters := ← countersOn code s w }
        unless (← rounds.get).contains round do rounds.modify (·.push round)
      -- the ways to the loop
      let entries ← IO.mkRef (#[] : Array Entry)
      count.set 0
      let counters := (← rounds.get).flatMap (·.counters)
      ways { code, rules, target? := body.getAppFn } runner {} fun w => do
        count.modify (· + 1)
        if (← count.get) > maxWays then throwError "a loop that more than {maxWays} ways lead to"
        unless w.loop do return
        let starts ← (w.state?.map (startsAt code s counters)).getD (pure #[])
        let entry : Entry := { step? := w.steps.back?, starts }
        unless (← entries.get).contains entry do entries.modify (·.push entry)
      if (← entries.get).isEmpty then throwError "no way to the loop is read"
      define ns name code s (ty.getArg! 0) (← rounds.get) (← entries.get)
  elaborate ns out
  return {
    family := "protocol", text := out, pruned := #[], imports := #[]
    credits := Json.mkObj [("none", "a concurrent loop: its run in a protocol counts the stops left, not credits")]
    unwalked? := some "the step is the module's proof: the premises of the protocol's steps are its arguments" }

end Protocol

/-- The loops over a protocol's shared state (`Air2Lean/InvGenProtocol.lean`): a loop of a code structure or of a
translated function, with the protocol's steps among the given contracts. -/
def protocolFamily : Family := fun ns body again contracts => do
  let rules ← Protocol.steps body.getPrefix (contracts.map (·.2))
  let same ← (contracts.map (·.2)).filterM Protocol.isPlaceEq
  if rules.isEmpty then return none
  let name := relName ns body
  let env ← getEnv
  let S := body.getPrefix
  let some idx := env.getModuleIdxFor? S | return none
  let module := env.header.moduleNames[idx.toNat]!
  unless isStructure env S do
    -- a translated function, which runs its own loops
    let some (.defnInfo d) := env.find? S | return none
    return some (← lambdaTelescope d.value fun _ runner =>
      Protocol.read ns name { module } (mkConst body) (mkConst again) runner rules same)
  let out ← IO.mkRef (none : Option LoopOut)
  Protocol.forLoops module S fun code b a runner => do
    if S ++ (← b.fvarId!.getUserName) == body && (← out.get).isNone then
      out.set (← Protocol.read ns name code b a runner rules same)
  out.get

end Air2Lean.InvGen
