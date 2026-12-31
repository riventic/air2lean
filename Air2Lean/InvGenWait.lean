import Air2Lean.InvGenRetry

/-!
# The wait of the invariant generator (P09, docs/invariant-synthesis.md)

A loop of the family asks until the answer is the one that it waits for: `while (status.* & 1 == 0) {}` on a device's
register, `while (!poll(q)) {}`. Its body is one call, or one load that a rule describes, and a test of the answer; it
changes no local. The rule (`--contract`) says what **one** question does, by cases on the answer. In the case that goes round
again:

* what the rule asks for holds again, of other values: the assertion of the precondition and the premises about it (a
  device whose trace has one read more, with the answers that are left);
* a **count** has gone down by one: a fact `count = count' + 1`;
* some terms over these values are the same as before: facts `kept' = kept` (the trace when the wait is over).

The invariant at the count `n` is what the rule asks for, of values whose count is `n` and at which each kept term has the
value that it has at the loop's entry, a parameter of the invariant. The exit post is the rule's other case, with the kept
terms by these parameters. The generator reads which case goes round again, which values change and which terms are
kept off the rule, and names none of them.

The count is a value of the ghost state, not of a local, so the definitions are those of the **credit mode**: the loop runs its
body `n + 1` times. The check is one iteration by the rule (`floopExact`).
-/

open Lean Meta

namespace Air2Lean.InvGen

namespace Wait

open Offer (Run norm mentions conjuncts)

/-- A case of a rule's postcondition: the answer, if the case is about one, and its operands. -/
structure Case where
  ans? : Option Expr
  facts : Array Expr
  atoms : Array Expr
  vars : Array Expr

/-- The cases of the assertion `e`, a postcondition at the answer `v`: the branches of a test, and an assertion for each
answer of an enumeration. -/
partial def cases {α : Type} (taken : Array Name) (v e : Expr) (k : Array Case → MetaM α) : MetaM α :=
  go [(none, e)] #[]
where
  go (todo : List (Option Expr × Expr)) (out : Array Case) : MetaM α := do
    let (ans?, e) :: todo := todo | k out
    let e ← norm e
    if e.isAppOfArity ``ite 5 then return ← go ((ans?, e.getArg! 3) :: (ans?, e.getArg! 4) :: todo) out
    if let some m ← matchMatcherApp? e then
      if m.discrs == #[v] then
        let vals ← if (← inferType v).isConstOf ``Bool then pure (some #[mkConst ``Bool.true, mkConst ``Bool.false])
          else enumeration? (← inferType v)
        if let some vals := vals then
          return ← go ((← vals.mapM fun c => return (some c, ← whnfR (e.replaceFVar v c))).toList ++ todo) out
    Retry.openConn taken e #[] #[] #[] fun facts atoms vars => go todo (out.push { ans?, facts := facts.flatMap conjuncts, atoms, vars })

/-- What an iteration that goes round again does: the values that it changes with the new ones, and the terms that it
keeps. -/
structure Again where
  changed : Array (Expr × Expr)
  kept : Array Expr

/-- The case `c` as the one that goes round again: the precondition's `atoms` and the premises `hyps` hold again of
other values of the variables `vs`. `none`: they do not, or of the same values. The count is `none` if the case says of
none that it goes down by one (the case that ends the wait may be such a one). -/
def again? (vs hyps atoms : Array Expr) (c : Case) : MetaM (Option (Again × Option Expr)) := do
  let ms ← vs.mapM fun v => do mkFreshExprMVar (← inferType v)
  let over (e : Expr) : Expr := e.replaceFVars vs ms
  let holds (es : Array Expr) (e : Expr) : MetaM Bool := es.anyM fun e' => do
    let s ← saveState
    if ← withReducible (isDefEq (over e) e') then return true
    s.restore
    return false
  unless ← atoms.allM (holds c.atoms) do return none
  unless ← hyps.allM (holds c.facts) do return none
  -- (a variable that nothing fixes has not changed)
  for m in ms, v in vs do
    unless ← m.mvarId!.isAssigned do discard <| isDefEq m v
  let new ← ms.mapM instantiateMVars
  let changed := (vs.zip new).filter fun (v, n) => v != n
  if changed.isEmpty then return none
  let after (e : Expr) : Expr := e.replaceFVars vs new
  let mut count? := none
  let mut kept := #[]
  for φ in c.facts do
    let some (_, a, b) := φ.eq? | continue
    for (a, b) in [(a, b), (b, a)] do
      if after a == a then continue
      if after a == b then
        unless kept.contains a do kept := kept.push a
      else if b.nat?.isNone && (← isDefEq (← inferType a) (mkConst ``Nat)) then
        if ← withReducible (isDefEq b (mkNatAdd (after a) (mkNatLit 1))) then count? := some a
  return some ({ changed, kept }, count?)

/-- The definitions of the loop `body` with the exit test `again` by the rule `rule` of the question, checked; `none`: the rule
does not say of an answer that the question can be asked again. -/
def define (ns body again f rule : Name) : MetaM (Option LoopOut) := do
  let some (.defnInfo d) := (← getEnv).find? body | return none
  let text := Retry.showTyped ns
  let name := relName ns body
  lambdaTelescope (nameInsts 0 d.value) fun xs code => do
  let ty ← inferType code
  unless ty.isAppOfArity `Zig.MM 2 do return none
  let (σ, ε) := (ty.getArg! 0, ty.getArg! 1)
  let some structName := σ.constName? | return none
  withLocalDeclD `s σ fun s => do
  let runs ← try Offer.steps #[(f, rule)] code { locals := s, anyCmd := true, loops := true } catch _ => return none
  let repeats (r : Run) : MetaM Bool := return (← whnf (mkApp (.const again []) r.res)).isConstOf ``Bool.true
  -- (a loop that goes on by a local is another family's)
  for r in ← runs.filterM repeats do
    unless (← norm r.locals) == s do return none
  let some call := runs.findSome? (·.call?) | return none
  let (ms, _, concl) ← forallMetaTelescope (← getConstInfo rule).type
  let some (P, cmd, Q) := tripleParts? concl | return none
  unless ← withReducible (isDefEq (unlift cmd) call.cmd) do return none
  if mentions s (← instantiateMVars cmd) then return none
  let names ← xs.mapM (·.fvarId!.getUserName)
  Offer.withVars ms.toList names fun vars => Retry.withFresh vars do
  let (P, Q) := (← norm P, ← norm Q)
  let names ← (xs ++ vars).mapM (·.fvarId!.getUserName)
  let props ← vars.filterM fun v => do isProp (← inferType v)
  let vs := vars.filter (!props.contains ·)
  let over (e : Expr) : Bool := vs.any fun v => e.containsFVar v.fvarId!
  let prem ← props.mapM fun h => do norm (← inferType h)
  let hyps := (prem.filter over).flatMap conjuncts
  Retry.openConn names P #[] #[] #[] fun preFacts atoms preVars => do
  unless preVars.isEmpty do return none
  let hyps := hyps ++ preFacts.flatMap conjuncts
  withLocalDeclD `v (← inferType call.res) fun v => do
  cases names v (← norm (.app Q v)) fun cs => do
  let found ← cs.filterMapM fun c => return (← again? vs hyps atoms c).map (·, c)
  if found.isEmpty then return none
  let counted := found.filterMap fun ((go, count?), c) => count?.map (go, ·, c)
  if counted.isEmpty then throwError "the rule `{rule}` says of no count that it goes down by one"
  let #[(go, count, goCase)] := counted
    | throwError "a rule `{rule}` with more than one case in which the question is asked again"
  let #[out] := cs.filter fun c => c.facts != goCase.facts || c.atoms != goCase.atoms
    | throwError "a rule `{rule}` without one case that ends the wait"
  -- The loop: one question in each iteration, and nothing else.
  unless concl.isAppOf `Zig.FTotalTriple do
    throwError "the rule `{rule}` is no total triple: the number of iterations is a count of the steps of a total proof"
  for r in runs do
    unless r.call?.isSome && r.cmds.isEmpty && r.stores.isEmpty && r.ops.isEmpty && r.tick do
      throwError "an iteration that does more than ask by the rule `{rule}`"
    unless (← norm r.locals) == s do throwError "an exit that changes a local"
  let exits ← runs.filterM fun r => return !(← repeats r)
  if exits.isEmpty then throwError "a loop that never ends"
  -- The kept terms' values at the entry are parameters.
  let changed := go.changed.map (·.1)
  let keptNames := (Array.range go.kept.size).map fun i => Id.run do
    let mut n := Name.mkSimple s!"u{i}"
    while names.contains n do n := n.appendAfter "'"
    return n
  let keptDecls ← (keptNames.zip go.kept).mapM fun (n, e) => return (n, ← inferType e)
  withLocalDeclsDND keptDecls fun us => do
  let atEntry (e : Expr) : Expr := e.replace fun x => (go.kept.idxOf? x).map (us[·]!)
  let params := vs.filter fun v => !changed.contains v
  let mut binders := ""
  for v in xs ++ params ++ us do
    binders := binders ++ s!"({← v.fvarId!.getUserName} : {← text (← inferType v)}) "
  let args := String.join (← (xs ++ params ++ us).mapM fun v => return s!"{← v.fvarId!.getUserName} ").toList
  let ex (vs : Array Expr) (ind : String) : MetaM String := return String.join (← vs.mapM fun v => do
    return s!"FAssn.ex fun {← v.fvarId!.getUserName} : {← text (← inferType v)} =>\n{ind}").toList
  let fields := getStructureFields (← getEnv) structName
  let still (at_ : String) := if fields.isEmpty then #[] else #[s!"{at_} = s0"]
  let conj (fs : Array String) (ind : String) := if fs.isEmpty then #[] else #[s!"⟪{s!" ∧\n{ind}    ".intercalate fs.toList}⟫"]
  let facts ← (hyps.mapM text : MetaM (Array String))
  let keeps ← (go.kept.zip us).mapM fun (e, u) => return s!"{← text e} = {← text u}"
  let inv := (← ex changed "  ") ++ " ⋆\n    ".intercalate
    (conj (#[s!"n = {← text count}"] ++ facts ++ keeps ++ still "s") "  " ++ (← atoms.mapM text)).toList
  -- The exits: the rule's other case.
  let mut arms : Array String := #[]
  for r in exits do
    let some c ← isConstructorApp? r.res | throwError "an exit that no test decides"
    let pays := r.res.getAppArgs.extract c.numParams r.res.getAppNumArgs
    let ctor := s!".{c.name.componentsRev.head!}"
    let some q := r.call? | unreachable!
    let isZero (φ : Expr) : MetaM Bool := do
      let some (_, a, b) := φ.eq? | return false
      return a == count && b.nat? == some 0
    let facts := (← out.facts.filterM fun φ => return !(← isZero φ)).map atEntry
    let atoms := out.atoms.map atEntry
    let used (y : Expr) : Bool := (facts ++ atoms).any (·.containsFVar y.fvarId!)
    let (pat, more, ys) ← match pays with
      | #[] => pure (ctor, #[], if used v then #[v] else #[])
      | #[x] =>
        if x == q.res then pure (s!"{ctor} v", (← out.ans?.mapM fun c => return s!"v = {← text c}").toArray, #[])
        else if x.hasExprMVar || mentions s x then throwError "an exit with a value that the loop computes"
        else pure (s!"{ctor} v", #[s!"v = {← text x}"], #[])
      | _ => throwError "an exit with two values"
    if used v && !ys.contains v && pays.size == 1 && pays[0]! != q.res then throwError "an exit that drops the answer"
    let arm := s!"| {pat} =>\n    {← ex (changed.filter used ++ out.vars ++ ys) "    "}" ++ " ⋆\n      ".intercalate
      (conj (more ++ (← facts.mapM text) ++ still "r.2") "    " ++ (← atoms.mapM text)).toList
    unless arms.contains arm do arms := arms.push arm
  let heads := arms.map fun a => (a.splitOn " =>").head!
  if (List.range heads.size).any fun i => (heads.extract 0 i).contains heads[i]! then
    throwError "two exits by one label with different values"
  let loc ← text σ
  let defs := s!"/-- The invariant of `{name}`, a loop that waits for an answer, when `n` answers are left before it: what\n\
    `{relName ns rule}` asks for. `s0` holds the locals at loop entry. -/\n\
    @[fsym_inv] def {name}.credits.inv {binders}(s0 s : {loc}) (n : Nat) : FAssn :=\n  {inv}\n\n\
    /-- The exit of `{name}`: the case of `{relName ns rule}` that ends the wait. -/\n\
    @[fsym_inv] def {name}.credits.post {binders}(s0 : {loc}) (r : {← text ε} × {loc}) : FAssn :=\n  \
    match r.1 with\n  {"\n  ".intercalate arms.toList}\n  | _ => ⟪False⟫\n"
  -- The premises about the loop's parameters alone are the caller's.
  let given := prem.filter (!over ·)
  let hs := String.join (← given.mapIdxM fun i φ => return s!"(h{i} : {← text φ}) ").toList
  let q (n : String) := s!"_root_.{ns}.{n}"
  let run := s!"@_root_.{body} {String.join (← xs.mapM fun x => return s!"{← x.fvarId!.getUserName} ").toList}"
  let residuals ← stepResiduals ns s!"{defs}\nset_option fsym.report true in\n\
    theorem {name}.credits.step {binders}{hs}(s0 s : {loc}) (n : Nat) :\n    \
    FTotalTriple ({q name}.credits.inv {args}s0 s n ⋆ credits 1) (({run}).run s)\n      \
    (fun r => floopExact {q (relName ns again)} ({q name}.credits.inv {args}s0) ({q name}.credits.post {args}s0) n r ⋆ \
    spent 1) := by\n  \
    unfold {q name} {q name}.credits.inv {q name}.credits.post\n  fsym [@{rule}]\n"
  if let some r := residuals[0]? then
    let part (k f : String) := ((r.getObjValD k).getObjValAs? String f).toOption.getD ""
    throwError "an iteration by the rule `{rule}` leaves `{part "goal" "text"}` ({part "origin" "reason"})"
  return some { family := "wait", text := defs, imports := #[], pruned := #[]
                credits := Json.mkObj [("count", Json.str (← text count))] }

end Wait

/-- The wait (`Air2Lean/InvGenWait.lean`): a loop that asks by a given rule until the answer ends it. -/
def waitFamily : Family := fun ns body again contracts => do
  let some code ← codeOf? body | return none
  for (f, rule) in contracts do
    if f != rule && (code.find? (·.isConstOf f)).isSome then
      if let some out ← Wait.define ns body again f rule then return some out
  return none

end Air2Lean.InvGen
