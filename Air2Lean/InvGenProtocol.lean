import Air2Lean.InvGenOffer

/-!
# Loops over a protocol's shared state (P09, docs/invariant-synthesis.md)

A thread that waits for others runs a loop such as `while (!ready) cond.wait(&mutex)`. Its invariant is about
the ghost state of the protocol that the threads share (`Zig.Conc.Proto`): the **place** of the thread, which is
its ghost value, with what may differ from one iteration to the next left open. The specification is the protocol:
its invariant and its **steps**, the theorems `P.WP t (call …) Q G m d` that say from which place the thread may
make a call and at which place it is after it (`--contract`, in a module that the walks import too).

The family reads the loop and the code before it:

* a path that repeats the loop ends at the place that the last step on it gives: the step's post. The
  invariant is that post, without what it says of the call's value and of the steps left;
* the steps of each path that repeats the loop have to lead from that place to it. A loop whose iterations move the
  thread (a count of rounds in the ghost value) is refused, with the two places;
* the place at which the loop is entered, from the last step before it, has to be an instance of that place.

The variables of the step's theorem that the invariant names are its parameters; the ones that the post quantifies
are existentials. What the thread learns in its last iteration needs no statement: the loop's rule is
`Zig.Conc.Proto.WP.loop_on` (`ZigLean/Sep/Inv/Protocol.lean`), whose post is the goal's own.

The loops are those of a **code structure**: the generated code of several translations as one structure, whose fields
are the parts (`body`, `again`) and their equations over normal forms (`body_eq`, `main_eq`;
`Proofs/Shared/Handoff/ThreadForms.lean`). A loop has the name of the field, or of the existential in an equation,
that is its body.

The family names no protocol, sync object or function. The generator does not walk the step: the steps' premises
(which mutex, which environment) are the proof's arguments. The proof of the function walks the loop with the
invariant, so a wrong one fails there; the record says so (`unwalked`).
-/

open Lean Meta

namespace Air2Lean.InvGen

namespace Protocol

open Offer (show')

/-- The post of a step, read: the thread, the protocol's assertion of the place (`P.inv (upd G' t place) m'`), and
the facts on its variables. -/
structure After where
  /-- The protocol `P`. -/
  proto : Expr
  thread : Expr
  place : Expr
  /-- The variables that the post quantifies, as local variables. -/
  vars : Array Expr
  /-- The conjuncts on these variables that name neither the call's value nor the state. -/
  facts : Array Expr
  deriving Inhabited

/-- The place of the thread `t` in the assertion `P.inv (upd G t place) m`. -/
def placeOf? (e : Expr) : Option (Expr × Expr × Expr) := do
  let e := e.consumeMData
  guard (e.isAppOfArity `Zig.Conc.Proto.inv 5)
  let g := (e.getArg! 3).consumeMData
  guard (g.isAppOfArity `Zig.Conc.upd 4)
  return (e.getArg! 2, g.getArg! 2, g.getArg! 3)

/-- The conjuncts of the proposition `e`, its existentials as local variables. -/
partial def conjuncts {α : Type} (e : Expr) (facts vars : Array Expr) (k : Array Expr → Array Expr → MetaM α) :
    MetaM α := do
  let e := e.consumeMData.headBeta
  if e.isAppOfArity ``And 2 then
    conjuncts (e.getArg! 0) facts vars fun fs vs => conjuncts (e.getArg! 1) fs vs k
  else if e.isAppOfArity ``Exists 2 then
    let f := e.getArg! 1
    let n := match f with | .lam n .. => n.eraseMacroScopes | _ => `x
    withLocalDeclD n (e.getArg! 0) fun x => conjuncts (f.beta #[x]) facts (vars.push x) k
  else k (facts.push e) vars

/-- What the step `rule` says: a theorem's type, or a **statement**, a definition `params → Prop`, for a step that a
later module proves or that a walk takes as a hypothesis. (The generator proves nothing by a step.) -/
def statementOf (rule : Name) : MetaM Expr := do
  match ← getConstInfo rule with
  | .defnInfo d => lambdaTelescope d.value fun ps v => mkForallFVars ps v
  | info => return info.type

/-- The conclusion `P.WP t cmd Q G m d` of a step of a protocol: the command and the post. -/
def stepOf? (concl : Expr) : Option (Expr × Expr) := do
  let concl := concl.consumeMData
  guard (concl.isAppOfArity `Zig.Conc.Proto.WP 10)
  return (concl.getArg! 5, concl.getArg! 6)

/-- Read the post `Q` of a step: `k after`, or a reason. -/
def readPost {α : Type} (rule : Name) (Q : Expr) (k : After → MetaM α) : MetaM α :=
  lambdaTelescope Q fun xs body => do
    let some G' := xs[1]? | throwError "a step `{rule}` whose post is not a function of the value and the state"
    let some m' := xs[2]? | throwError "a step `{rule}` whose post is not a function of the value and the state"
    conjuncts body #[] #[] fun cs vars => do
      let places := cs.filterMap fun c => (placeOf? c).filter fun _ => c.containsFVar m'.fvarId!
      let #[(proto, thread, place)] := places
        | throwError "a step `{rule}` whose post gives {places.size} places of the thread, not one"
      if (#[G', m'] ++ xs.extract 0 1).any (place.containsFVar ·.fvarId!) then
        throwError "a step `{rule}` whose place depends on the call's value or on the state"
      let facts := cs.filter fun c => !xs.any (c.containsFVar ·.fvarId!) && vars.any (c.containsFVar ·.fvarId!)
      k { proto, thread, place, vars, facts }

/-- What a code structure's programs are read by. -/
structure Code where
  /-- The equations `∀ …, lhs = rhs`. -/
  eqs : Array Expr := #[]
  /-- The module of the normal forms, whose definitions are unfolded. -/
  module : Name

/-- The equations among the facts `ty`, the existentials and the conjunctions on the way open. -/
partial def equations {α : Type} (ty : Expr) (eqs : Array Expr) (k : Array Expr → MetaM α) : MetaM α := do
  -- (a field with a default proof is an `autoParam`)
  let ty := ty.cleanupAnnotations.headBeta
  if ty.isAppOf ``And || ty.isAppOf ``Exists then
    conjuncts ty #[] #[] fun cs _ => go cs.toList eqs
  else k (if (← isEquation ty) then eqs.push ty else eqs)
where
  go (cs : List Expr) (eqs : Array Expr) : MetaM α := match cs with
    | [] => k eqs
    | c :: cs => do go cs (if (← isEquation c) then eqs.push c else eqs)
  isEquation (e : Expr) : MetaM Bool := forallTelescope e fun _ c => return c.isAppOfArity ``Eq 3

/-- The right side of the first of the equations whose left side is `e`. -/
def rewrite? (code : Code) (e : Expr) : MetaM (Option Expr) := do
  for eq in code.eqs do
    let s ← saveState
    let (ms, _, c) ← forallMetaTelescope eq
    let lhs := c.getArg! 1
    if lhs.getAppFn == e.getAppFn && !lhs.getAppFn.isMVar then
      if ← withReducible <| isDefEq lhs e then
        unless ← ms.anyM fun m => return (← instantiateMVars m).hasExprMVar do
          return some (← instantiateMVars (c.getArg! 2))
    s.restore
  return none

/-- `e` with the definition of the code's own module at its head unfolded. -/
def unfold? (code : Code) (e : Expr) : MetaM (Option Expr) := do
  let some c := e.getAppFn.constName? | return none
  let env ← getEnv
  let some i := env.getModuleIdxFor? c | return none
  if env.header.moduleNames[i.toNat]! != code.module || env.isProjectionFn c then return none
  let some (.defnInfo d) := env.find? c | return none
  return some ((d.value.instantiateLevelParams d.levelParams e.getAppFn.constLevels!).beta e.getAppArgs)

/-- A way through a program: the calls (`callC f`) that it makes, and its value, or the loop that it reaches. -/
structure Way where
  calls : Array Expr := #[]
  value? : Option Expr := none
  /-- The way ends at a loop. -/
  loop : Bool := false
  deriving Inhabited

/-- The largest number of ways that are read. -/
def maxWays : Nat := 256

/-- The ways through the program `e` that `w` leads to: `k` gets each one, with the local variables that stand for
what the commands give. -/
partial def ways (code : Code) (e : Expr) (w : Way) (k : Way → MetaM Unit) : MetaM Unit := do
  let e := (← instantiateMVars e).consumeMData.headBeta
  let args := e.getAppArgs
  match e with
  | .letE _ _ v b _ => return ← ways code (b.instantiate1 v) w k
  | _ => pure ()
  -- (an error ends the run)
  if [``throw, ``throwThe, ``MonadExcept.throw, ``MonadExceptOf.throw].any e.isAppOf then return
  if e.isAppOfArity ``Bind.bind 6 then
    ways code args[4]! w fun w => do
      if w.loop then return ← k w
      match w.value? with
      | some v => ways code (args[5]!.beta #[v]) { w with value? := none } k
      | none =>
        withLocalDeclD `a (← whnf (← inferType args[5]!)).bindingDomain! fun a =>
          ways code (args[5]!.beta #[a]) w k
  else if e.isAppOf ``Pure.pure then k { w with value? := args.back? }
  else if e.isAppOfArity ``ite 5 then
    ways code args[3]! w k
    ways code args[4]! w k
  else if e.isAppOfArity ``Functor.map 6 then ways code args[5]! w fun w => k { w with value? := none }
  else if e.isAppOfArity ``StateT.run' 6 then
    ways code args[4]! w fun w => k { w with value? := none }
  else if e.isAppOf `Zig.callC then k { w with calls := w.calls.push args.back!, value? := none }
  else if e.isAppOf `Zig.loop then k { w with loop := true }
  else if let .reduced e' ← reduceMatcher? e then ways code e' w k
  else if let some app ← matchMatcherApp? e then
    for alt in app.alts do
      lambdaTelescope alt fun _ b => ways code b w k
  else if let some e' ← rewrite? code e then ways code e' w k
  else if let some e' ← unfold? code e then ways code e' w k
  else k { w with value? := none }

/-- The value of the exit test `again` at `v`, if the code tells it. -/
def repeats? (code : Code) (again v : Expr) : MetaM (Option Bool) := do
  let e := (mkApp again v).headBeta
  let e ← whnf ((← rewrite? code e).getD e)
  return if e.isConstOf ``Bool.true then some true else if e.isConstOf ``Bool.false then some false else none

/-- `S.f s x…` for a definition `s` that makes the structure: the field's value at `x…`. -/
def fieldOf? (e : Expr) : MetaM (Option Expr) := do
  let some f := e.getAppFn.constName? | return none
  let some info := (← getEnv).getProjectionFnInfo? f | return none
  let args := e.getAppArgs
  let some s := args[info.numParams]? | return none
  let some (c, sargs) ← constructorApp? (← whnf s) | return none
  let some v := sargs[c.numParams + info.i]? | return none
  return some (v.beta (args.extract (info.numParams + 1) args.size))

/-- The step among `rules` that is about the call `c`: of the same operation, or of an implementation's operation
that `c` is. Two of them that are is an error. -/
def stepFor? (rules : Array Name) (c : Expr) : MetaM (Option Name) := do
  let mut found := #[]
  for r in rules do
    let ok ← withoutModifyingState do
      let (_, _, concl) ← forallMetaTelescope (← statementOf r)
      let some (cmd, _) := stepOf? concl | return false
      let some g := c.getAppFn.constName? | return false
      let mut e := cmd
      for _ in [0:32] do
        if e.getAppFn.isConstOf g then return ← isDefEq e c
        let some e' ← fieldOf? e | return false
        e := e'
      return false
    if ok then found := found.push r
  if found.size > 1 then
    throwError "the call `{c.getAppFn}` by more than one of the given steps: {found}"
  return found[0]?

/-- The steps on the way `w`, in its order. The other commands (a load under a mutex) leave the thread where it is. -/
def stepsOn (rules : Array Name) (w : Way) : MetaM (Array Name) := w.calls.filterMapM (stepFor? rules)

/-- The place before a step, from its premise on the state (`P.inv (upd G t place) m`, `xs`: the theorem's variables). -/
def placeBefore? (xs : Array Expr) (m : Expr) : MetaM (Option Expr) :=
  xs.findSomeM? fun x => do
    let ty ← inferType x
    let some (_, _, place) := placeOf? ty | return none
    return if ty.getArg! 4 == m then some place else none

/-- The place `place`, whose variables `vars` are open, has the instance `other` (both in their own steps'
variables; `ours`: the ones of `other`'s step, open too). -/
def hasInstance (place : Expr) (vars : Array Expr) (other : Expr) (ours : Array Expr) : MetaM Bool :=
  withoutModifyingState do
    let ms ← (vars ++ ours).mapM fun v => do mkFreshExprMVar (← inferType v)
    let inst (e : Expr) := e.replaceFVars (vars ++ ours) ms
    isDefEq (inst place) (inst other)

/-- The place of the thread after the steps `rules` from the place `place`. What the post of a step quantifies stays a
metavariable, which is new at each step. -/
def placeAfter (ns : Name) (rules : List Name) (place : Expr) : MetaM Expr := do
  match rules with
  | [] => return place
  | r :: rest =>
    let (xs, _, concl) ← forallMetaTelescope (← statementOf r)
    let some (_, Q) := stepOf? concl | throwError "not a step `{r}`"
    let some before ← placeBefore? xs (concl.getArg! 8)
      | throwError "the step `{r}`: no premise says where the thread is before it"
    let shown ← show' ns before
    unless ← isDefEq before place do
      throwError "a path that goes round again makes the step `{r}` from the place `{shown}`, and the thread is \
        at `{← show' ns (← instantiateMVars place)}`"
    let next ← readPost r Q fun after => mkLambdaFVars after.vars after.place
    let (_, _, next) ← lambdaMetaTelescope (← instantiateMVars next)
    placeAfter ns rest next

/-- The definition of the invariant of the loop `name`: the place after the last step of the paths that repeat it
(`rounds`: the steps on each), if each of them leads from this place to it, and the last step before the loop
(`entry`) too. -/
def define (ns : Name) (name : String) (rounds : Array (Array Name)) (entry : Name) : MetaM String := do
  let text := show' ns
  let some rule := rounds[0]?.bind (·.back?) | throwError "no path through the body goes round again"
  forallTelescope (← statementOf rule) fun xs concl => do
    let some (_, Q) := stepOf? concl | throwError "not a step `{rule}`"
    readPost rule Q fun after => do
      let place ← text after.place
      for round in rounds do
        withoutModifyingState do
          let last ← placeAfter ns round.toList after.place
          unless ← hasInstance after.place after.vars last #[] do
            throwError "an iteration moves the thread from the place `{place}` to `{← text (← instantiateMVars last)}`, \
              so no place is the same at every iteration"
      -- the place at which the loop is entered, in the variables of the step before it
      forallTelescope (← statementOf entry) fun ys concl' => do
        let some (_, Q') := stepOf? concl' | throwError "not a step `{entry}`"
        readPost entry Q' fun first => do
          unless ← hasInstance after.place after.vars first.place ys do
            throwError "the loop is entered at the place `{← text first.place}` (the step `{entry}`), and its \
              iterations end at `{place}` (the step `{rule}`)"
      -- the step's variables that the invariant names, with the ones of their types, in its order
      let cur ← text after.thread
      let mut used := #[]
      let all := #[after.proto, after.thread, after.place] ++ after.facts
      for x in xs.reverse do
        let uses (e : Expr) := e.containsFVar x.fvarId!
        if all.any uses || (← used.anyM fun y => return uses (← inferType y)) then used := used.push x
      let mut binders := ""
      for x in used.reverse do
        let d ← x.fvarId!.getDecl
        if !d.binderInfo.isInstImplicit && (d.userName.hasMacroScopes || [`σ, `G, `m].contains d.userName) then
          throwError "a variable of the step `{rule}` with the name `{d.userName}`"
        let ty ← text d.type
        binders := binders ++ (if d.binderInfo.isInstImplicit then s!"[{ty}] "
          else if ty == "Type" then s!"\{{d.userName} : {ty}} " else s!"({d.userName} : {ty}) ")
      let (P, γ) := (← text after.proto, ← text (← inferType after.place))
      let ex := String.join (← after.vars.mapM fun v => do
        return s!"∃ {(← v.fvarId!.getDecl).userName} : {← text (← inferType v)}, ").toList
      let facts := String.join (← after.facts.mapM fun f => return s!"{← text f} ∧ ").toList
      return s!"/-- The invariant of `{name}`, a loop of a thread that waits: each iteration ends at the place\n\
        that it started from, which the step `{relName ns rule}` gives. -/\n\
        def {name}.inv \{σ : Type} {binders}(_ : σ) (G : Zig.ThreadId → {γ}) (m : Zig.Mem) (_ : Nat) : Prop :=\n  \
        m.current = {cur} ∧ {ex}{facts}\n    \
        {paren P}.inv (Zig.Conc.upd G {paren cur} {paren place}) m\n"

/-- Elaborate the definition `text` as the generated file has it; its first error is thrown. -/
def elaborate (ns : Name) (text : String) : MetaM Unit := do
  let (_, msgs) ← Lean.Elab.process s!"namespace {ns}\n{opens}\n\n{text}\nend {ns}\n" (← getEnv) {}
    (some "<air2lean-invgen check>")
  for m in msgs.toList do
    if m.severity == .error then throwError "the invariant does not elaborate: {← m.data.toString}"

/-- The loop with the body `body` and the exit test `again`, which the program `runner` reaches. -/
def read (ns : Name) (name : String) (code : Code) (body again runner : Expr) (rules : Array Name) :
    MetaM LoopOut := do
  -- the steps on the paths that go round again
  let rounds ← IO.mkRef (#[] : Array (Array Name))
  let count ← IO.mkRef 0
  withReducible <| forallTelescopeReducing (← inferType body) fun bs _ => withDefault do
    ways code (body.beta bs) {} fun w => do
      count.modify (· + 1)
      if (← count.get) > maxWays then throwError "a loop with more than {maxWays} ways through its body"
      if w.loop then throwError "a loop in the loop's body"
      let some again? ← w.value?.bindM (repeats? code again)
        | throwError "a path through the body whose exit is not read: nothing says whether it goes round again"
      unless again? do return
      let made ← stepsOn rules w
      if made.isEmpty then
        throwError "a path that goes round again makes none of the given steps: nothing says where the thread is \
          after it"
      unless (← rounds.get).contains made do rounds.modify (·.push made)
  -- the step before the loop
  let entries ← IO.mkRef (#[] : Array Name)
  count.set 0
  ways code runner {} fun w => do
    count.modify (· + 1)
    if (← count.get) > maxWays then throwError "a loop that more than {maxWays} ways lead to"
    unless w.loop do return
    let some r := (← stepsOn rules w).back?
      | throwError "a path that leads to the loop makes none of the given steps: nothing says where the thread is \
          at the loop"
    unless (← entries.get).contains r do entries.modify (·.push r)
  let #[entry] ← entries.get
    | throwError "the ways to the loop end with {(← entries.get).size} steps, not one: {← entries.get}"
  let out ← define ns name (← rounds.get) entry
  elaborate ns out
  return {
    family := "protocol", text := out, pruned := #[], imports := #[]
    credits := Json.mkObj [("none", "a concurrent loop: its run in a protocol counts the stops left, not credits")]
    unwalked? := some "the step is the module's proof: the premises of the protocol's steps are its arguments" }

/-- The rules that are steps of a protocol. -/
def steps (rules : Array Name) : MetaM (Array Name) :=
  rules.filterM fun r => do
    forallTelescope (← statementOf r) fun _ concl => return (stepOf? concl).isSome

/-- `k` with the fields and the equations of the code structure `S`. -/
def withStructure {α : Type} (module S : Name) (k : Array Expr → Code → MetaM α) : MetaM α := do
  let ctor := getStructureCtor (← getEnv) S
  forallTelescope ctor.type fun xs _ => go module xs xs.toList #[] k
where
  go (module : Name) (xs : Array Expr) (todo : List Expr) (eqs : Array Expr) (k : Array Expr → Code → MetaM α) :
      MetaM α := match todo with
    | [] => k xs { eqs, module }
    | x :: todo => do
      let ty ← inferType x
      if ← isProp ty then equations ty eqs fun eqs => go module xs todo eqs k
      else go module xs todo eqs k

/-- The loops of the code structure `S`: `k` gets each loop's body and exit test, whose heads are local variables,
and the program that runs it (the right side of an equation, its variables open). -/
def forLoops (module S : Name) (k : Code → (body again runner : Expr) → MetaM Unit) : MetaM Unit :=
  withStructure module S fun _ code => do
    for eq in code.eqs do
      forallTelescope eq fun _ c => do
        let mut rhs := c.getArg! 2
        for _ in [0:8] do
          let some e ← unfold? code rhs | break
          rhs := e
        let found ← IO.mkRef (#[] : Array (Expr × Expr))
        rhs.forEachWhere (·.isAppOfArity `Zig.loop 7) fun l => do
          let (b, a) := ((l.getArg! 5).getAppFn, l.getArg! 6)
          if b.isFVar && a.isFVar && !(← found.get).contains (b, a) then found.modify (·.push (b, a))
        for (b, a) in ← found.get do k code b a rhs

/-- The structures of `module` with the loops that their equations run, by name (`S.body`, `S.again`): the loops of a
module of code structures (`generate`). -/
def structureLoops (module : Name) : MetaM (Array (Name × Name × Name)) := do
  let env ← getEnv
  let some idx := env.getModuleIdx? module | throwError "module {module} is not imported"
  let out ← IO.mkRef #[]
  for S in env.header.moduleData[idx.toNat]!.constNames do
    if isStructure env S then
      forLoops module S fun _ b a _ => do
        let l := (S ++ (← b.fvarId!.getUserName), S ++ (← a.fvarId!.getUserName), S)
        unless (← out.get).contains l do out.modify (·.push l)
  out.get

end Protocol

/-- The loops over a protocol's shared state (`Air2Lean/InvGenProtocol.lean`): a code structure's loop, with the
protocol's steps among the given contracts. -/
def protocolFamily : Family := fun ns body _ contracts => do
  let rules ← Protocol.steps (contracts.map (·.2))
  if rules.isEmpty then return none
  let name := relName ns body
  let env ← getEnv
  let S := body.getPrefix
  unless isStructure env S do return none
  let some idx := env.getModuleIdxFor? S | return none
  let module := env.header.moduleNames[idx.toNat]!
  let out ← IO.mkRef (none : Option LoopOut)
  Protocol.forLoops module S fun code b a runner => do
    if S ++ (← b.fvarId!.getUserName) == body && (← out.get).isNone then
      out.set (← Protocol.read ns name code b a runner rules)
  out.get

end Air2Lean.InvGen
