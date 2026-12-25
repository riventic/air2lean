import Air2Lean.InvGenOffer

/-!
# The keeping walk of the invariant generator (P09, docs/invariant-synthesis.md)

A loop of the family walks a linked list with a cursor to the list's end, and its pointer locals keep
nodes that it has passed: the best fit with its predecessor, the last node, the first one that
matches. The specification gives the node's assertion (`--contract`, a definition
`params → Ptr → V → Option Ptr → FAssn`), so the family is one for every node layout. The generated
invariant is the library's `Zig.walked`: the nodes passed, last first, with the relation that **one
iteration makes on the pointer locals**, `F.loopN.step C s' s`. The generator reads that relation off
the body, one disjunct per way that a repeating path sets the pointer locals; it knows no role of a
local (`best`, `previous`). What a client wants of the locals follows from the relation by the
library's lemmas (`walked_last`, `walked_kept`, `walked_kept_prev`).

Three facts about the pointer locals are tried (`choose`): a local is null or a known pointer
(`Zig.Known`: a null test may read it); while a local `c` that some iterations set to the node is null, a
local that changes only together with `c` has the value that it starts with; and then no node has been
passed. The last says at the exit that a nonempty list leaves `c` set.

The body is run on expressions (`Offer.steps`, with every other command opaque: its result is an
unknown). A condition on the loop's parameters that the specification gives (a definition
`params → Prop`, its parameters named as the loop's) is stated by the invariant, so a client proves it at the
loop's entry.
-/

open Lean Meta

namespace Air2Lean.InvGen

namespace Keep

open Offer (Run norm show')

/-- The largest number of paths of an iteration that the family reads. -/
def maxPaths : Nat := 64

/-- The value that the local `f` starts with: the one closed value that the functions running the loop
`body` assign to it outside of the body (`f`: field `i` of the `n` of the structure with the constructor
`mk`). A guess: the client proves it at the loop's entry. -/
def startValue? (body mk : Name) (i n : Nat) (f : Name) : MetaM (Option Expr) := do
  let env ← getEnv
  let some idx := env.getModuleIdxFor? body | return none
  let vals ← IO.mkRef (#[] : Array Expr)
  for c in env.header.moduleData[idx.toNat]!.constNames do
    let some (.defnInfo d) := env.find? c | continue
    unless (d.value.find? (·.isConstOf body)).isSome do continue
    d.value.forEachWhere (·.isAppOfArity mk n) fun e => do
      let v := e.getArg! i
      unless v.getAppFn.isConstOf f || (← vals.get).contains v do vals.modify (·.push v)
  match ← vals.get with
  | #[v] => return if v.hasLooseBVars || v.hasFVar then none else some v
  | _ => return none

/-- What the family reads off the paths. -/
structure Shape where
  cursor : Name
  /-- The locals that no path changes. -/
  pinned : Array Name
  /-- What every repeating path sets the pointer locals to, and the ways in which the paths differ,
  as text over the node `C` and the locals `s'` before and `s` after the iteration. -/
  common : Array String
  ways : Array (Array String)
  /-- The optional pointer locals that a path changes, without the cursor. -/
  tested : Array Name
  /-- The optional pointer locals that some path sets to the node and another does not, each with the
  locals that change only when it is set. -/
  kept : Array (Name × Array Name)
  /-- The exit's value, over the locals `s`. -/
  exit : Expr

/-- The shape of the body from its repeating paths `rep` and its exits, at the locals `s`; `none` if
it is no walk of a list whose pointer locals change, which is another family's to read. -/
def shape (ns structName : Name) (s : Expr) (rep exits : Array Run) : MetaM (Option Shape) := do
  let field (e : Expr) (f : Name) : MetaM Expr := norm (mkApp (.const (structName ++ f) []) e)
  let fields := getStructureFields (← getEnv) structName
  let cmd? (r : Run) (x : Expr) : Option Expr := (r.cmds.find? (·.1 == x)).map (·.2)
  -- the outcome of the path's test of the local `f` for null
  let test? (r : Run) (f : Name) : MetaM (Option Bool) := do
    let v ← field s f
    return (r.conds.find? fun (x, _) => (cmd? r x).any fun c =>
      c.isAppOf `Zig.optPtrIsSome && c.appArg! == v).map (·.2)
  let some cursor ← fields.findM? fun f => (rep ++ exits).allM fun r => return (← test? r f).isSome
    | return none
  if rep.isEmpty then return none
  let sCur ← field s cursor
  let changes (r : Run) (f : Name) : MetaM Bool := return (← field r.locals f) != (← field s f)
  -- the pointers to the cursor's node: the payloads of the cursor
  let nodes (r : Run) : Array Expr := r.cmds.filterMap fun (x, c) =>
    if c.isAppOf `Zig.optPayload && c.appArg! == sCur then some x else none
  let ptrTy (f : Name) : MetaM (Option Bool) := do
    let ty ← inferType (← field s f)
    return if ty.isConstOf `Zig.Ptr then some false else if isOptPtr ty then some true else none
  let changed ← fields.filterM fun f => rep.anyM (changes · f)
  let tracked ← changed.filterM fun f => return f != cursor && (← ptrTy f).isSome
  if tracked.isEmpty then return none
  for r in rep do
    unless (← test? r cursor) == some true do throwError "an iteration that goes on at the list's end"
    let next ← field r.locals cursor
    let some c := cmd? r next | throwError "the cursor `{cursor}` does not go on to what the node holds"
    unless c.isAppOf `Zig.load && (nodes r).any (Offer.mentions · c) do
      throwError "the cursor `{cursor}` does not go on to a pointer loaded from the node"
  let some e := exits[0]? | throwError "a loop without an exit"
  for r in exits do
    if (← test? r cursor) == some true then
      throwError "an exit at a node (`break`, `return`): the walk ends before the list does"
    if let some f ← fields.findM? (changes r ·) then throwError "an exit that changes the local `{f}`"
    if r.res != e.res || r.res.hasExprMVar then throwError "an exit with a value that is no function of the locals"
  let oC := mkApp (.const ``Option.some [levelZero]) (.const `Zig.Ptr [])
  let setsNode (r : Run) (f : Name) : MetaM Bool := do
    let v ← field r.locals f
    return v != (← field s f) && (v == sCur || (nodes r).any (v == mkApp oC ·))
  let sTy ← inferType s
  let mut ways : Array (Array String) := #[]
  for r in rep do
    let way ← withLocalDeclD `C (.const `Zig.Ptr []) fun C => withLocalDeclD `s' sTy fun s' => do
      tracked.filterMapM fun f => do
        let v := (← field r.locals f).replace fun x =>
          if (nodes r).contains x then some C else if x == sCur then some (mkApp oC C)
          else if x == s then some s' else none
        -- (a value that only a command gives is not stated)
        if v.hasExprMVar then return none
        return some s!"s.{f} = {← show' ns v}"
    unless ways.contains way do ways := ways.push way
  let common := ways[0]!.filter fun t => ways.all (·.contains t)
  let mut kept := #[]
  for f in tracked do
    unless (← ptrTy f) == some true && (← rep.anyM (setsNode · f)) && !(← rep.allM (setsNode · f)) do continue
    let keys ← changed.filterM fun k => do
      if k == cursor || tracked.contains k then return false
      rep.allM fun r => return !(← changes r k) || (← setsNode r f)
    kept := kept.push (f, keys)
  let pinned := fields.filter (!changed.contains ·)
  return some { cursor, pinned, common, ways := ways.map (·.filter (!common.contains ·)), kept, exit := e.res,
                tested := ← tracked.filterM fun f => return (← ptrTy f) == some true }

/-- The candidate of the loop `body` (its parameters `xs`, its code `code`) with the exit test `again`
over the node assertion `node`, and the facts to try, each with what it gives the exit post. `conds`: the
conditions given (stated if the loop has their parameters), `rules`: the contracts of the functions that
the body calls. -/
def cand (ns body again node : Name) (conds rules : Array Name) (xs : Array Expr) (code : Expr) :
    MetaM (Option (Cand × Array (String × Option String))) := do
  let ty ← inferType code
  let (σ, ε, triple) ←
    if ty.isAppOfArity `Zig.MM 2 then pure (ty.getArg! 0, ty.getArg! 1, "FTotalTriple")
    else if ty.isAppOfArity `Zig.CM 3 then pure (ty.getArg! 1, ty.getArg! 2, "CTriple")
    else return none
  let some structName := σ.constName? | return none
  withLocalDeclD `s σ fun s => do
  let runs ← Offer.steps #[] code { locals := s, anyCmd := true }
  if runs.size > maxPaths then throwError "an iteration with {runs.size} paths (at most {maxPaths} are read)"
  let repeats (p : Run) : MetaM Bool :=
    return (← whnf (mkApp (.const again []) p.res)).isConstOf ``Bool.true
  let rep ← runs.filterM repeats
  let exits ← runs.filterM fun p => return !(← repeats p)
  let some sh ← shape ns structName s rep exits | return none
  let text := show' ns
  forallTelescope (← getConstInfo node).type fun ps _ => do
  if ps.size < 3 then throwError "a node assertion `{node}` without a pointer, an item and a next pointer"
  let (leads, last) := (ps.extract 0 (ps.size - 3), ps.extract (ps.size - 3) ps.size)
  unless (← inferType last[0]!).isConstOf `Zig.Ptr && isOptPtr (← inferType last[2]!) do
    throwError "a node assertion `{node}` that is not about a pointer, an item and a next pointer"
  let V ← inferType last[1]!
  let mut binders := ""
  let mut tbinders := ""
  let mut args := ""
  let mut names := #[]
  for x in xs ++ leads do
    let decl ← x.fvarId!.getDecl
    let n := decl.userName
    if n.hasMacroScopes || reserved n || names.contains n then throwError "a parameter named {n}"
    names := names.push n
    let ty ← text decl.type
    binders := binders ++ s!"({n} : {ty}) "
    tbinders := tbinders ++ (if decl.binderInfo.isInstImplicit then s!"[{n} : {ty}] " else s!"({n} : {ty}) ")
    args := args ++ s!"{n} "
  -- (an abbreviation of the specification is written out, as the walks see it)
  let app := mkAppN (.const node []) leads
  let N ← whnfR app
  let N := paren (← text (if N.isLambda then app else N))
  let name := relName ns body
  let LT := s!"List {paren (← text V)}"
  let run := s!"@_root_.{body} {String.join (← xs.toList.mapM fun x => return s!"{← x.fvarId!.getUserName} ")}"
  let env ← getEnv
  let fields := getStructureFields env structName
  let mk := (getStructureCtor env structName).name
  let mut facts : Array Fact := #[{ text := "xs = ys.reverse ++ zs" }, { text := "zs.length = n" }] ++
    sh.pinned.map fun f => { text := s!"s.{f} = s0.{f}" }
  for c in conds do
    let some e ← lambdaTelescope (← getConstInfoDefn c).value fun cs b => do
        let mut vs := #[]
        for y in cs do
          let d ← y.fvarId!.getDecl
          let some x ← xs.findM? fun x => return (← x.fvarId!.getUserName) == d.userName && (← inferType x) == d.type
            | return none
          vs := vs.push x
        return some (b.replaceFVars cs vs)
      | continue
    facts := facts.push { text := ← text e }
  let mut tries := sh.tested.map fun f => (s!"Known s.{f}", some s!"Known r.2.{f}")
  for (f, keys) in sh.kept do
    for k in keys do
      let start ← match ← startValue? body mk (fields.idxOf k) fields.size (structName ++ k) with
        | some v => text v
        | none => pure s!"s0.{k}"
      tries := tries.push (s!"(s.{f} = none → s.{k} = {start})", none)
    tries := tries.push (s!"(s.{f} = none → ys.length = 0)", some s!"(r.2.{f} = none → xs.length = 0)")
  let loc ← text σ
  let step := s!"{ns}.{name}.step"
  let conj (ts : Array String) := " ∧ ".intercalate ts.toList
  let relation := conj <| sh.common ++ if sh.ways.any (·.isEmpty) then #[] else
    #[s!"({" ∨\n    ".intercalate (sh.ways.map conj).toList})"]
  let plain := if runs.any (·.tick) then #[Owned.plain] else #[]
  let exitText ← withLocalDeclD `r (← mkAppM ``Prod #[ε, σ]) fun r => do
    text (sh.exit.replaceFVar s (← mkAppM ``Prod.snd #[r]))
  let cur := sh.cursor
  let what := ", ".intercalate (sh.kept.map (s!"`{·.1}`")).toList
  return some ({
    name, again := relName ns again, loc, run, triple
    binders := s!"{binders}(xs : {LT}) ", tbinders := s!"{tbinders}(xs : {LT}) ", args := s!"{args}xs "
    entry := "", vargs := "", measEntry := "", measArgs := "", meas := "", facts
    owned := #[.atom s!"walked {N} {step} s0.{cur} s0 s.{cur} s ys", .atom s!"listSeg {N} s.{cur} none zs"] ++ plain
    exit := ← text ε
    postFacts := #[s!"r.1 = {exitText}", s!"r.2.{cur} = none"] ++ sh.pinned.map fun f => s!"r.2.{f} = s0.{f}"
    postCells := #[], ghost := true, exs := #[("ys", LT), ("zs", LT)]
    postOwned? := some (#[.atom s!"walked {N} {step} s0.{cur} s0 none r.2 xs.reverse"] ++ plain)
    pre := s!"/-- What an iteration of `{name}` at the node `C` does to its pointer locals, `s'` before it and `s` after. -/\n\
      def {name}.step (C : Zig.Ptr) (s' s : {loc}) : Prop :=\n  {if relation.isEmpty then "True" else relation}\n\n"
    fsymArgs := if rules.isEmpty then "" else s!" [{", ".intercalate (rules.map (s!"@{·}")).toList}]"
    imports := #[`ZigLean.Sep.Inv.Walked], fam? := some "keeping-walk"
    doc := s!"/-- The invariant of `{name}`, a walk of the list `xs` at `{cur}` that keeps nodes{if what.isEmpty then "" else s!" ({what})"}: \
      `ys` are\nthe nodes passed, last first, with `{name}.step` for each, and `zs` the `n` nodes left.\n\
      `s0` holds the locals at loop entry. -/\n" }, tries)

/-- The output of the candidate `c` with the facts of `tries` that the walk of the step proves: all of
them, or else each in turn next to the ones before it that hold. (Not left to `houdini`: where `fsym`
cannot prove a fact next to the existential lists that a fold determines, its report names the whole
entailment and not the fact.) -/
def choose (ns : Name) (c : Cand) (tries : Array (String × Option String)) : MetaM LoopOut := do
  let add (fs : Array (String × Option String)) : Cand := { c with
    facts := c.facts ++ fs.map fun (t, _) => { text := t }
    postFacts := c.postFacts ++ fs.filterMap (·.2) }
  let attempt {α : Type} (x : MetaM α) : MetaM (Except String α) :=
    withCurrHeartbeats <| tryCatchRuntimeEx (.ok <$> x) fun ex => return .error (← ex.toMessageData.toString)
  if let .ok out ← attempt (finish ns (add tries)) then return out
  let mut kept := #[]
  let mut left := tries
  let mut pruned := #[]
  -- (a fact can need one that is tried after it: again, while a pass adds one)
  let mut more := true
  while more do
    more := false
    let mut failed := #[]
    pruned := #[]
    for f in left do
      let c := add (kept.push f)
      match ← attempt (walk ns c (Array.replicate c.facts.size true) (final := true)) with
      | .ok _ =>
        kept := kept.push f
        more := true
      | .error why =>
        failed := failed.push f
        pruned := pruned.push (Json.mkObj [("fact", f.1), ("walk", toJson (kept.size + 1)), ("residual", (why.splitOn "\n").head!)])
    left := failed
    more := more && !left.isEmpty
  let out ← finish ns (add kept)
  return { out with pruned := pruned ++ out.pruned }

end Keep

/-- The keeping walk (`Air2Lean/InvGenKeep.lean`): a loop that walks a list of the nodes that the
specification gives. -/
def keepFamily : Family := fun ns body again contracts => do
  let given ← contracts.filterMapM fun (f, rule) => do
    unless f == rule && !(← isStatement rule) do return none
    forallTelescope (← getConstInfo rule).type fun _ ty =>
      return if ty.isProp || ty.isConstOf `Zig.FAssn then some (rule, ty.isProp) else none
  let nodes := given.filterMap fun (c, prop) => if prop then none else some c
  if nodes.isEmpty then return none
  let some (.defnInfo d) := (← getEnv).find? body | return none
  unless (d.value.find? (·.isConstOf `Zig.optPtrIsSome)).isSome do return none
  let #[node] := nodes | throwError "more than one node assertion is given: {nodes}"
  let conds := given.filterMap fun (c, prop) => if prop then some c else none
  let rules := contracts.filterMap fun (f, rule) =>
    if f != rule && (d.value.find? (·.isConstOf f)).isSome then some rule else none
  let some (c, tries) ← lambdaTelescope (nameInsts 0 d.value) (Keep.cand ns body again node conds rules) | return none
  some <$> Keep.choose ns c tries

end Air2Lean.InvGen
