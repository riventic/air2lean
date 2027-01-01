import Air2Lean.InvGenOffer

/-!
# The retry loop of the invariant generator (P09, docs/invariant-synthesis.md)

A loop of the family tries once per iteration to do what its function promises: `while (true)` around a
compare-exchange that returns when it succeeds and goes round again with the value that it found when it
does not. Each iteration starts from the state that the function starts from, and each exit is the
function's return. So the family reads the invariant off the **statement of the function** (`--contract`, a
definition `params → Prop` that says a triple about the function; it need not be proved):

* the statement's precondition, with its definitions open as far as the locals need: a local that the
  function loads before the loop holds a part of the state, so it equals one of the state's existentials
  (an allocator's list head, a counter's value). Which one is tried, not guessed from a name;
* a local that the loop assigns and that starts with a value (a constant, a parameter) keeps that value,
  if the walk proves it, and a local that the loop does not assign keeps its value from the loop's entry;
* a variable of the statement that only the precondition names (the old link of a node that the loop
  writes) may change: it is an existential of the invariant;
* the exit post is the statement's postcondition at the value returned.

The generator names no function, allocator or local. Its check is the walk of the whole function against the
statement with the generated definitions: the entry, the step in the loop's context and the return. A body
that is a member of a recursive group (an allocator whose child can be another one like it) calls functions
by contracts that only the module's proofs have, so there the walk checks the loop's entry and the return, the
step is the module's proof, and the record says so (`unwalked`).

A statement of partial correctness leaves open whether the loop ends: a weak compare-exchange may fail every
time. For a statement of **total correctness** the family takes the loops whose iterations never repeat: a call
that is repeated only at an answer that its contract excludes (a system call at `EINTR`). Their measure is `0`, so
the walk proves each path that goes round again contradictory, and a loop with a path that can repeat gets no
invariant.

The walks use the rules (`@[fsym]`) of the specification modules, as the proofs do: what a pure function says of a
call's answer (an `errno`) is stated there.
-/

open Lean Meta

namespace Air2Lean.InvGen

namespace Retry

open Offer (Run norm show')

/-- The largest number of definitions that are opened one after the other to find what a local holds. -/
def maxOpens : Nat := 6

/-- The largest number of candidates that are walked at each of them. -/
def maxCands : Nat := 16

/-- The connectives that an assertion is read through. -/
def isConn (e : Expr) : Bool :=
  e.isAppOfArity `Zig.FAssn.sep 2 || e.isAppOfArity `Zig.FAssn.ex 2 || e.isAppOfArity `Zig.FAssn.lift 1

/-- `fsym`'s own step from an assertion to its definition (`Zig.Auto.unfold1`), read from the environment, whose
library has it: what `fsym` keeps as one atom stays one here. -/
unsafe def unfold1Unsafe (e : Expr) : MetaM (Option Expr) := do
  let f ← evalConst (Expr → MetaM (Option Expr)) `Zig.Auto.unfold1
  f e

@[implemented_by unfold1Unsafe] opaque unfold1 (e : Expr) : MetaM (Option Expr)

/-- The assertion that the definition at the head of `e` stands for, if it is made of connectives. -/
def unfold? (e : Expr) : MetaM (Option Expr) := do
  let mut e := e
  for _ in [0:16] do
    let some e' ← unfold1 e | return none
    e := e'.headBeta
    if isConn e then return some e
  return none

/-- The operands of the assertion `e`, its existentials as local variables: `k facts atoms vars`. Two
variables have two names, none of `taken`. -/
partial def openConn {α : Type} (taken : Array Name) (e : Expr) (facts atoms vars : Array Expr)
    (k : Array Expr → Array Expr → Array Expr → MetaM α) : MetaM α := do
  let e := e.consumeMData.headBeta
  if e.isAppOfArity `Zig.FAssn.sep 2 then
    openConn taken (e.getArg! 0) facts atoms vars fun fs as vs => openConn taken (e.getArg! 1) fs as vs k
  else if e.isAppOfArity `Zig.FAssn.lift 1 then k (facts.push e.appArg!) atoms vars
  else if e.isAppOfArity `Zig.FAssn.ex 2 then
    let f := e.getArg! 1
    let mut n := match f with | .lam n .. => n.eraseMacroScopes | _ => `y
    while taken.contains n || reserved n || (← vars.anyM fun v => return (← v.fvarId!.getUserName) == n) do
      n := n.appendAfter "'"
    withLocalDeclD n (e.getArg! 0) fun y => openConn taken (.app f y) facts atoms (vars.push y) k
  else k facts (atoms.push e) vars

/-- `openConn` on each of the assertions `as`, whose definitions are unfolded once if `unfold`; the last
argument of `k`: one of them was. -/
partial def openAll {α : Type} (taken : Array Name) (unfold : Bool) (as : List Expr) (facts atoms vars : Array Expr)
    (k : Array Expr → Array Expr → Array Expr → Bool → MetaM α) (any := false) : MetaM α := do
  let a :: as := as | k facts atoms vars any
  let a'? ← if unfold then unfold? a else pure none
  openConn taken (a'?.getD a) facts atoms vars fun fs as' vs => openAll taken unfold as fs as' vs k (any || a'?.isSome)

/-- `k` with names of the variables `vs` that the generated text can write: none of its own, of another local
variable or hygienic. -/
def withFresh {α : Type} (vs : Array Expr) (k : MetaM α) : MetaM α := do
  let mut lctx ← getLCtx
  let mut names := lctx.foldl (init := #[]) fun ns d => if vs.contains d.toExpr then ns else ns.push d.userName
  for v in vs do
    let mut n := ((lctx.get! v.fvarId!).userName).eraseMacroScopes
    while names.contains n || reserved n do n := n.appendAfter "'"
    names := names.push n
    lctx := lctx.setUserName v.fvarId! n
  withLCtx lctx (← getLocalInstances) k

/-- `show'` with the types of the numerals if one is no `Nat`: a value `0` of a cell has no type of its own
(`up (pts p 4 0)`). -/
def showTyped (ns : Name) (e : Expr) : MetaM String :=
  let typed := (e.find? fun x => x.isAppOfArity ``OfNat.ofNat 3 && !(x.getArg! 0).isConstOf ``Nat).isSome
  withOptions (fun o => if typed then pp.numericTypes.set o true else o) (Offer.show' ns e)

/-- What a local holds when the function reaches the loop. -/
inductive Start where
  /-- The loop does not assign it; its value at the loop, if the parameters determine it. -/
  | pinned (v? : Option Expr)
  /-- A value that the parameters determine. -/
  | value (v : Expr)
  /-- What a command gave. -/
  | read
  /-- Nothing that is known. -/
  | unknown
  deriving Inhabited

/-- The fields of the locals' structure (constructor `mk`) that the loop body `body` or a loop in it assigns. -/
partial def assigned (body mk : Name) (fields : Array Name) (structName : Name) : MetaM (Array Name) := do
  let some code ← codeOf? body | throwError "a loop body `{body}` without code"
  let out ← IO.mkRef (#[] : Array Name)
  code.forEachWhere (·.isAppOfArity mk fields.size) fun e => do
    for f in fields, v in e.getAppArgs do
      unless v.getAppFn.isConstOf (structName ++ f) || (← out.get).contains f do out.modify (·.push f)
  for (b, _) in ← loopApps code do
    for f in ← assigned b mk fields structName do
      unless (← out.get).contains f do out.modify (·.push f)
  out.get

/-- The arguments of the loop's body and what each local holds where the function `code` reaches it. -/
def entry (body : Name) (code : Expr) (fields assigned : Array Name) (structName : Name) :
    MetaM (Array Expr × Array (Name × Start)) := do
  let some run := code.find? fun e => e.isApp && e.getAppFn.isConstOf ``StateT.run' && e.getAppNumArgs == 6 &&
      (e.find? (·.isConstOf body)).isSome
    | throwError "a function that does not run the loop over its locals"
  let (prog, init) := (run.getArg! 4, run.getArg! 5)
  if prog.hasLooseBVars || init.hasLooseBVars then throwError "a function whose locals start with a computed value"
  let runs ← Offer.steps #[] prog { locals := init, anyCmd := true, stop? := some body }
  let stops := runs.filterMap fun r => r.entry?.map (·, r.locals)
  let some (args, _) := stops[0]? | throwError "a function that does not reach the loop"
  if stops.any (·.1 != args) || args.any (·.hasExprMVar) then
    throwError "a loop that is reached with arguments that the function's parameters do not determine"
  let starts ← fields.mapM fun f => do
    let vs ← stops.mapM fun (_, l) => norm (mkApp (.const (structName ++ f) []) l)
    let fresh := vs.any (Offer.mentions init ·)
    let v? := if !fresh && vs.all (· == vs[0]!) && !vs[0]!.hasExprMVar then some vs[0]! else none
    unless assigned.contains f do return (f, Start.pinned v?)
    if !fresh && vs.any (·.isMVar) then return (f, .read)
    return (f, match v? with | some v => .value v | none => .unknown)
  return (args, starts)

/-- The variables `vs` of a statement as binders of a check's theorem: `props`, its hypotheses, are named `h1`, `h2`, …. -/
def stmtBinders (text : Expr → MetaM String) (vs props : Array Expr) : MetaM String := do
  let mut out := ""
  let mut hyps := 0
  for v in vs do
    let d ← v.fvarId!.getDecl
    let ty ← text (← norm d.type)
    if props.contains v then
      hyps := hyps + 1
      out := out ++ s!"(h{hyps} : {ty}) "
    else out := out ++ (if d.binderInfo.isInstImplicit then s!"[{d.userName} : {ty}] " else s!"({d.userName} : {ty}) ")
  return out

/-- The given statement of the function that runs the loop `body`, with the function. `command?`: the command that a
statement is about. -/
def statementOf? (body : Name) (contracts : Array (Name × Name))
    (command? : Expr → Option Expr := fun e => (tripleParts? e).map (·.2.1)) : MetaM (Option (Name × Name)) := do
  let statements ← contracts.filterMapM fun (_, rule) => do
    Option.join <$> withStatement (says := (command? · |>.isSome)) rule fun _ _ concl => do
      let some cmd := command? concl | return none
      let some F := cmd.headBeta.getAppFn.constName? | return none
      let some code ← codeOf? F | return none
      return if (← loopApps code).any (·.1 == body) then some (rule, F) else none
  if statements.size > 1 then
    throwError "more than one statement of the function that runs the loop: {statements.map (·.1)}"
  return statements[0]?

/-- The given contracts of the functions that `F` or its loop `body` calls, by name or through a pointer, and the
given updates of the ghost state. -/
def rulesFor (body F : Name) (contracts : Array (Name × Name)) : MetaM (Array Name) := do
  let codes := (← #[F, body].mapM codeOf?).filterMap id
  let calls (f : Name) : Bool := codes.any fun c => (c.find? fun e =>
    if f == `Zig.Table.callOr then (Offer.indirect? e).isSome else e.isConstOf f).isSome
  contracts.filterMapM fun (f, r) => do
    if f != r then return if calls f then some r else none
    return if (← getConstInfo r).type.getForallBody.isAppOf `Zig.EUpd then some r else none

/-- All ways to take one element of each list, the first elements first, at most `n`. -/
def products {α : Type} (n : Nat) (ls : List (List α)) : List (List α) :=
  (ls.foldr (fun l acc => (l.flatMap fun x => acc.map (x :: ·)).take n) [[]])

/-- The definitions of the loop `body` with the exit test `again`, which the function that the statement
`rule` is about runs, checked. `rules`: the contracts of the functions that the function calls. -/
def define (ns body again rule : Name) (rules : Array Name) :
    MetaM (Option LoopOut) := do
  let some bodyCode ← codeOf? body | throwError "a loop body `{body}` without code"
  let grouped := (← groupOf? body).isSome
  let text := show' ns
  let qual (n : String) := s!"_root_.{ns}.{n}"
  let name := relName ns body
  let againN := relName ns again
  withStatement rule fun ps qs concl => do
  let some (P, cmd, Q) := tripleParts? concl | throwError "a statement `{rule}` that is not a triple"
  let triple ← tripleHead text concl
  -- (the loop rule of every logic, a variable `L : FLogic`, takes a measure too)
  let total := [`Zig.FTotalTriple, `Zig.FTTotalTriple, `Zig.FLogic.T].any concl.isAppOf
  -- (the walk of the step is what shows that no iteration repeats)
  if total && grouped then
    throwError "the statement `{rule}` is of total correctness, and the loop's body is run through the recursion of \
      a group of functions: no walk here shows that an iteration never repeats"
  let (P, cmd, Q) := (← norm P, ← norm cmd, ← norm Q)
  let some F := cmd.getAppFn.constName? | throwError "a statement `{rule}` whose command is not a call"
  let some code ← codeOf? F | throwError "a function `{F}` without code"
  lambdaTelescope (nameInsts 0 bodyCode) fun xs bcode => withFresh (ps ++ qs) do
  let ty ← inferType bcode
  let (σ, ε) ←
    if ty.isAppOfArity `Zig.MM 2 then pure (ty.getArg! 0, ty.getArg! 1)
    else if ty.isAppOfArity `Zig.CM 3 then pure (ty.getArg! 1, ty.getArg! 2)
    else throwError "not a loop body of `Zig.MM` or `Zig.CM`"
  let some structName := σ.constName? | throwError "locals that are not a structure"
  let fields := getStructureFields (← getEnv) structName
  let assigned ← assigned body (getStructureCtor (← getEnv) structName).name fields structName
  let (args, starts) ← entry body (code.beta cmd.getAppArgs) fields assigned structName
  unless args.size == xs.size do throwError "a partly applied loop body"
  let mut names := #[]
  for x in xs do
    let n ← x.fvarId!.getUserName
    if n.hasMacroScopes || reserved n then throwError "a parameter named {n}"
    names := names.push n
  -- The statement's variables: one that is an argument of the loop's body is that parameter of the
  -- invariant, one that only the precondition names is an existential, any other one is a parameter if a
  -- definition names it.
  let vars := ps ++ qs
  let props ← vars.filterM fun v => do isProp (← inferType v)
  let vars := vars.filter (!props.contains ·)
  let mut mapped : Array (Expr × Expr) := #[]
  let mut given : Array (Expr × Expr) := #[]
  for x in xs, a in args do
    if a.isFVar && !mapped.any (·.1 == a) then mapped := mapped.push (a, x) else given := given.push (x, a)
  let inBody (e : Expr) : Expr := e.replaceFVars (mapped.map (·.1)) (mapped.map (·.2))
  let mentions (v e : Expr) : Bool := e.containsFVar v.fvarId!
  let values := starts.filterMap fun | (_, .value v) => some v | _ => none
  let rest := vars.filter fun v => !mapped.any (·.1 == v)
  let mut ghosts := rest.filter fun v => mentions v Q || (given.map (·.2) ++ values).any (mentions v)
  for v in rest do
    if mentions v P && !ghosts.contains v then
      for q in props do if mentions v (← inferType q) && !ghosts.contains v then ghosts := ghosts.push v
  -- (with what their types name, in the statement's order)
  for v in vars.reverse do
    for g in ghosts do
      if mentions v (← inferType g) && rest.contains v && !ghosts.contains v then ghosts := ghosts.push v
  -- A variable that only the postcondition names (what the function was called with, which its precondition owns
  -- nothing of) is fixed by the local that holds it: without one, nothing tells the loop's rule its value.
  let held := starts.filterMap fun | (_, .value v) | (_, .pinned (some v)) => some v | _ => none
  let loose := ghosts.filter fun v => !mentions v P && !(given.map (·.2)).any (mentions v)
  for v in loose do
    unless held.any (mentions v) || (← ghosts.anyM fun g => return mentions v (← inferType g)) do
      throwError "the variable `{← v.fvarId!.getUserName}` of the statement `{rule}`: only the postcondition names it, \
        and neither an argument of the loop nor a local holds it"
  let hidden := rest.filter fun v => mentions v P && !ghosts.contains v
  ghosts := rest.filter ghosts.contains
  for v in ghosts ++ hidden do
    names := names.push (← v.fvarId!.getUserName)
  let mut binders := ""
  for v in xs ++ ghosts do
    binders := binders ++ s!"({← v.fvarId!.getUserName} : {← text (inBody (← inferType v))}) "
  let atom (e : Expr) : MetaM String := return paren (← text e)
  let ghostArgs ← ghosts.mapM fun v => return (← v.fvarId!.getUserName).toString
  let useArgs := " ".intercalate ((← args.mapM atom) ++ ghostArgs).toList
  let loc ← text σ
  -- the statement's variables as binders of the checks' theorems
  let tbinders ← stmtBinders text (ps ++ qs) props
  let postText ← withLocalDeclD `r (← mkAppM ``Prod #[ε, σ]) fun _ => do
    let ret := ε.getAppFn.constName! ++ `ret
    let some (.ctorInfo c) := (← getEnv).find? ret | throwError "a function without a return exit"
    let (pat, v) ← if c.numFields == 0 then pure (".ret", Expr.const ``Unit.unit []) else do
      pure (".ret v", .bvar 0)
    let q ← if c.numFields == 0 then text (inBody (← norm (.app Q v))) else
      withLocalDeclD `v c.type.bindingDomain! fun v => do text (inBody (← norm (.app Q v)))
    pure s!"match r.1 with\n  | {pat} => {paren q}\n  | _ => ⟪False⟫"
  let fact (e : Expr) : MetaM String := text (inBody e)
  let givenFacts ← given.mapM fun (x, a) => return s!"{← x.fvarId!.getUserName} = {← fact a}"
  let pinned ← starts.filterMapM fun
    | (f, .pinned (some v)) => do
      if loose.any (mentions · v) then return some s!"s.{f} = {← fact v}" else return some s!"s.{f} = s0.{f}"
    | (f, .pinned none) => return some s!"s.{f} = s0.{f}"
    | _ => return none
  let consts ← starts.filterMapM fun
    | (f, .value v) => return some s!"s.{f} = {← fact v}"
    | _ => return none
  let read := starts.filterMap fun | (f, .read) => some f | _ => none
  let run := s!"@_root_.{body} {" ".intercalate (← args.mapM atom).toList}"
  let exitT ← text ε
  let define (hiddenT facts atoms : Array String) : String :=
    s!"/-- The invariant of `{name}`, a loop that tries again: the state that `{relName ns F}` starts from\n\
      (the precondition of `{relName ns rule}`), with the parts that the locals hold. -/\n\
      @[fsym_inv] def {name}.inv {binders}(s0 s : {loc}) : FAssn :=\n  {String.join hiddenT.toList}\
      {if facts.isEmpty then "" else s!"⟪{" ∧\n      ".intercalate facts.toList}⟫ ⋆\n    "}\
      {" ⋆\n    ".intercalate atoms.toList}\n\n\
      /-- The exits of `{name}`: the function's returns,\n\
      by the postcondition of `{relName ns rule}`. -/\n\
      @[fsym_inv] def {name}.post {binders}(s0 : {loc}) (r : {exitT} × {loc}) : FAssn :=\n  {postText}\n\
      {if total then s!"\n/-- An iteration of `{name}` that starts from the invariant never repeats: no count goes down. -/\n\
        @[fsym_inv] def {name}.meas {binders}(s : {loc}) : Nat := 0\n" else ""}"
  let (Pt, cmdT, Qt) := (← text P, ← text cmd, ← text Q)
  let ruleArgs := rules.map (s!"@{·}")
  let check (out : String) : String :=
    let hloop := if grouped then s!"\n    (loop_run : ∀ s0 : {loc}, {triple} ({qual name}.inv {useArgs} s0 s0) \
      ((Zig.loop ({run}) {qual againN}).run s0) ({qual name}.post {useArgs} s0))" else ""
    let use := (if grouped then #["loop_run"] else #[]) ++ ruleArgs
    s!"{out}\nset_option fsym.report true in\ntheorem {name}.run {tbinders}{hloop} :\n    \
      {triple} ({Pt}) ({cmdT}) ({Qt}) := by\n  \
      unfold {qual (relName ns F)}\n  fsym{if use.isEmpty then "" else s!" [{", ".intercalate use.toList}]"}\n"
  -- The candidates: the state one definition further open each time, each local that was read tied to a
  -- variable of its type, and the values at the entry, without the ones that change.
  let why ← IO.mkRef "no local that the function reads before the loop holds a part of the state"
  -- (a candidate whose walk ended at a limit is not refused, whatever the other ones give)
  let limit ← IO.mkRef (none : Option String)
  let rec go (n : Nat) (facts atoms vs : Array Expr) : MetaM (Option LoopOut) := do
    let ties ← read.mapM fun f => do
      let fty ← inferType (mkApp (.const (structName ++ f) []) (← mkFreshExprMVar σ))
      let xs' ← (vs ++ ghosts ++ mapped.map (·.1)).filterM fun v => return (← inferType v) == fty
      return (← xs'.mapM fun v => return some s!"s.{f} = {← fact v}").toList
    unless ties.any (·.isEmpty) do
      let hiddenT ← vs.mapM fun v => return s!"FAssn.ex fun {← v.fvarId!.getUserName} : {← fact (← inferType v)} =>\n  "
      let atomsT ← atoms.mapM fact
      let factsT ← facts.mapM fact
      let drops := if consts.size ≤ 3 then (List.range (2 ^ consts.size)).map fun m =>
          (consts.mapIdx fun i c => if m.testBit i then none else some c).toList
        else [consts.toList.map some, consts.toList.map fun _ => none]
      let drops := drops.mergeSort fun a b => (a.filter (·.isNone)).length ≤ (b.filter (·.isNone)).length
      for cand in (drops.flatMap fun d => (products maxCands ties.toList).map (d ++ ·)).take maxCands do
        let fs := givenFacts ++ pinned ++ (cand.filterMap id).toArray ++ factsT
        let out := define hiddenT fs atomsT
        let r : Except String (Array Json) ← withCurrHeartbeats <|
          tryCatchRuntimeEx (return .ok (← stepResiduals ns (check out))) fun ex =>
            return .error (← reasonOf ex)
        match r with
        | .ok #[] =>
          let dropped := consts.filter fun c => !cand.contains (some c)
          return some {
            family := "retry", text := out, imports := #[]
            pruned := dropped.map fun c => Json.mkObj [("fact", Json.str c)]
            credits := Json.mkObj [("none", if total then "an iteration never repeats: there are no steps to count" else
              "the invariant is of partial correctness: a loop that tries again may never succeed")]
            unwalked? := if grouped then some "the step is the module's proof: the body calls through a recursive group, \
              by contracts that only the proof has" else none }
        | .ok rs =>
          let part (k f : String) := ((rs[0]!.getObjValD k).getObjValAs? String f).toOption.getD ""
          let left (r : Json) := ((r.getObjValD "goal").getObjValAs? String "text").toOption.getD ""
          -- (the goal of a path that goes round again names the measure)
          let repeats := total && rs.any fun r => ((left r).splitOn "meas ").length > 1
          why.set s!"{if repeats then s!"the statement `{rule}` is of total correctness, and nothing shows that no iteration repeats: "
            else ""}the walk of `{relName ns F}` with the state of `{rule}` at the loop leaves \
            `{part "goal" "text"}` ({part "origin" "reason"})"
        | .error e =>
          let e := s!"the walk of `{relName ns F}` with the state of `{rule}` at the loop: {e}"
          if isLimit e then limit.set (some e) else why.set e
    match n with
    | 0 => return none
    | n + 1 =>
      openAll names true atoms.toList facts #[] vs fun facts atoms vs any => do
        if any then go n facts atoms vs else return none
  let some out ← openAll names false [P] #[] #[] hidden fun facts atoms vs _ => go maxOpens facts atoms vs
    | throwError (← limit.get).getD (← why.get)
  return out

end Retry

/-- The retry loop (`Air2Lean/InvGenRetry.lean`): a loop that is run by a function with a given statement. -/
def retryFamily : Family := fun ns body again contracts => do
  let some (rule, F) ← Retry.statementOf? body contracts | return none
  Retry.define ns body again rule (← Retry.rulesFor body F contracts)

end Air2Lean.InvGen
