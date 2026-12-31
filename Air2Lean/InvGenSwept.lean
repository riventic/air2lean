import Air2Lean.InvGenOffer

/-!
# The sweep of the invariant generator (P09, docs/invariant-synthesis.md)

A loop of the family counts a local over the items of an array, a vector or a slice, and its body handles item
`i` by calls and inner loops with given contracts (`--contract`): `for (lists) |l| free_all(l)`. The
generated invariant is the library's `Zig.swept`: `F.loopN.after` of the items below the index and
`F.loopN.before` of the ones from it on, next to the frame.

The generator reads the two item assertions off the contracts, and it knows no resource and no name:

* the body is run on symbolic values as expressions (`Offer.steps`); the contracts of its calls are
  taken at the values of the path, one after the other. What a contract requires and no earlier one of
  the iteration gave is required of the state before (`need`), and what is left is the state after
  (`left`);
* an atom of both that says nothing of the iteration is the loop's **frame**; the rest of `need` is
  `before` and the rest of `left` is `after`, with the index as a variable;
* a variable of a contract that the frame names is a parameter of the invariant; one that only `before`
  or only `after` names is an existential of the item; one that both name is a parameter per item.

A body with **several ways** through an item, or with a result flag that the facts of the handled items
depend on, has no such assertions to read: its paths differ. Then the two item assertions are a
specification, a `Zig.ItemSpec` among the names of `--contract`, and the invariant is
`swept n (S.done f item gs) B i` at the loop's index `i` and flag `f`, `B` the specification's `before`. The specification's
arguments are matched with the loop's locals and parameters by type. The other names are the rules of the
step's walk: a contract with a condition gets the condition as a hypothesis of the step, and an equation
is used as a fact.

The items are any resource. Where the body takes them out of a vector, their number is a literal and the
invariant has a parameter per item. Where it loads them from memory at the index (a slice, or several side by
side), their number is the loop's bound, any expression that the loop does not change: the items are a list `xs` of
that length, each with its ghost values, and the slices own them as `Zig.itemCells`. The invariant splits the list at
the index, `xs = zs ++ ys`: `Zig.eachItem` of `F.loopN.after` over `zs` and of `F.loopN.before` over `ys`, so the loop
starts and ends with `Zig.eachItem` of the whole list. `fsym` checks one step.
With total contracts only, the items left are the measure; else the invariant is of partial correctness.
-/

open Lean Meta

namespace Air2Lean.InvGen

namespace Swept

open Offer (Run norm show' mentions conjuncts)

/-- The largest number of paths of an iteration that the family reads. -/
def maxPaths : Nat := 64

/-- The largest number of items for which a parameter per item is written out. -/
def maxGhosts : Nat := 64

/-- The largest number of characters of an open goal that a reason shows. -/
def maxGoal : Nat := 400

/-- The heartbeats of a step's walk: a body that calls an allocator and stores a node has long ones. -/
def stepHeartbeats : Nat := 8000000

/-- The assertion `e` with its definitions unfolded until it is a separating conjunction, an existential or
a fact, if one is reached (a contract that names its precondition). -/
partial def unfoldTop (e : Expr) : MetaM Expr := do
  let connective (e : Expr) : Bool :=
    e.isAppOf `Zig.FAssn.sep || e.isAppOf `Zig.FAssn.ex || e.isAppOf `Zig.FAssn.lift
  let rec go (e' : Expr) (fuel : Nat) : MetaM (Option Expr) := do
    let e' ← whnfR e'
    if connective e' then return some e'
    if fuel == 0 then return none
    let some e' ← unfoldDefinition? e' | return none
    go e' (fuel - 1)
  return (← go e 8).getD e

/-- The fact `φ` as a part of a conjunction. -/
def clause (text : Expr → MetaM String) (φ : Expr) : MetaM String := do
  let t ← text φ
  return if φ.isForall || [``Or, ``Iff, ``Exists].any φ.isAppOf then s!"({t})" else t

/-- `a = b` cannot hold: two constructors differ. -/
partial def clash (a b : Expr) : MetaM Bool := do
  let (some c, some d) := (← isConstructorApp? a, ← isConstructorApp? b) | return false
  if c.name != d.name then return true
  let k := c.numParams
  (a.getAppArgs.extract k a.getAppNumArgs |>.zip (b.getAppArgs.extract k b.getAppNumArgs)).anyM fun (x, y) => clash x y

/-- The equations `m = v` of an unknown `m` that `a = b` gives. -/
partial def solve (a b : Expr) : MetaM (Array (Expr × Expr)) := do
  if a.isMVar then return if a == b then #[] else #[(a, b)]
  if b.isMVar then return #[(b, a)]
  let (some c, some d) := (← isConstructorApp? a, ← isConstructorApp? b) | return #[]
  if c.name != d.name then return #[]
  let k := c.numParams
  (a.getAppArgs.extract k a.getAppNumArgs |>.zip (b.getAppArgs.extract k b.getAppNumArgs)).flatMapM fun (x, y) => solve x y

/-- Unify the contract's command `c` with the command `cmd` of the path. Where the contract states an
argument by its parts (`⟨⟨ctx, vt⟩, st⟩`) and the program passes a parameter of the loop (`xs`), the
equation of the two is returned. -/
partial def align (xs : Array Expr) (c cmd : Expr) : MetaM (Array (Expr × Expr)) := do
  -- (never by unfolding the program)
  if ← withReducibleAndInstances (isDefEq c cmd) then return #[]
  let (c, cmd) := (← instantiateMVars c, ← instantiateMVars cmd)
  if xs.contains cmd then return #[(cmd, c)]
  unless c.isApp && cmd.isApp && c.getAppFn == cmd.getAppFn && c.getAppNumArgs == cmd.getAppNumArgs do
    throwError "it is about `{c}`, the loop runs `{cmd}`"
  (c.getAppArgs.zip cmd.getAppArgs).flatMapM fun (a, b) => align xs a b

/-- What the contracts say of one path. -/
structure Path where
  run : Run
  /-- What the iteration takes from the state before it, and what it leaves. -/
  need : Array Expr := #[]
  left : Array Expr := #[]
  /-- The facts that the contracts require. -/
  facts : Array Expr := #[]
  /-- A loop's parameter as a contract states it. -/
  eqs : Array (Expr × Expr) := #[]
  /-- The existentials of the preconditions and of the postconditions. -/
  exs : Array Expr := #[]
  /-- The contracts used, with their variables. -/
  rules : Array (Name × Array Expr) := #[]
  /-- The path cannot be taken: a contract's result excludes it. -/
  dead : Bool := false

/-- The function of a contract that the command `cmd` runs: a call's, or an inner loop's body. -/
def commandFn? (cmd : Expr) : Option Name :=
  match cmd.find? (·.isAppOfArity `Zig.loop 7) with
  | some l => if cmd.isAppOf ``StateT.run then (l.getArg! 5).getAppFn.constName? else cmd.getAppFn.constName?
  | none => cmd.getAppFn.constName?

/-- The path `r` with the contracts of its commands applied in order. -/
partial def follow {α : Type} (contracts : Array (Name × Name)) (xs : Array Expr) (r : Run)
    (k : Path → MetaM α) : MetaM α :=
  go 0 { run := r }
where
  go (i : Nat) (p : Path) : MetaM α := do
    if p.dead then return ← k p
    let some (res, cmd) := p.run.cmds[i]? | k p
    let some (_, rule) := contracts.find? fun (f, _) => some f == commandFn? cmd | go (i + 1) p
    let (ms, _, concl) ← forallMetaTelescope (← getConstInfo rule).type
    let some (P, c, Q) := tripleParts? concl | throwError "a contract `{rule}` that is not a triple"
    let eqs ← try align xs (unlift c) cmd catch e => throwError "the contract `{rule}` does not apply: {e.toMessageData}"
    let atomsOf (e : Expr) : MetaM (Array Expr) := do
      return (← sepAtoms (← norm (← unfoldTop (← norm e)))).filter (!·.isConstOf `Zig.FAssn.emp)
    Offer.openEx (← atomsOf P) fun pre ys => do
    let mut p := { p with eqs := p.eqs ++ eqs, exs := p.exs ++ ys, rules := p.rules.push (rule, ms) }
    for a in pre do
      if a.isAppOfArity `Zig.FAssn.lift 1 then
        for φ in conjuncts (← norm a.appArg!) do
          -- (an equation that gives a variable of the contract)
          if let some (_, x, y) := φ.eq? then
            if (← instantiateMVars (← norm φ)).hasExprMVar && (← withReducibleAndInstances (isDefEq x y)) then continue
          p := { p with facts := p.facts.push φ }
      else
        let a ← norm a
        let mut found := none
        for h : j in [0:p.left.size] do
          if found.isNone && a.getAppFn == p.left[j].getAppFn && (← withReducibleAndInstances (isDefEq a p.left[j])) then found := some j
        match found with
        | some j => p := { p with left := p.left.eraseIdx! j }
        | none => p := { p with need := p.need.push a }
    Offer.openEx (← atomsOf (.app Q res)) fun post zs => do
    let mut p := { p with exs := p.exs ++ zs }
    for a in post do
      if a.isAppOfArity `Zig.FAssn.lift 1 then
        for φ in conjuncts (← norm a.appArg!) do
          let some (_, x, y) := φ.eq? | continue
          if ← clash x y then p := { p with dead := true }
          for (m, v) in ← solve x y do
            p := { p with run := p.run.subst m v }
      else p := { p with left := p.left.push (← norm a) }
    go (i + 1) p

/-- The item `x` of the vector `v`: the result of the command that reads it, at the index `i`. -/
structure Item where
  x : Expr
  v : Expr
  len : Nat

/-- Item `i` of the vector `v`, as the program reads it: `v[i]`, `h` its bound. -/
def itemVal (v i h : Expr) : MetaM Expr := do
  let len := (← whnfR (← inferType v)).appArg!
  let valid ← withLocalDeclD `xs (← inferType v) fun xs =>
    withLocalDeclD `i (.const ``Nat []) fun i => do mkLambdaFVars #[xs, i] (← mkAppM ``LT.lt #[i, len])
  mkAppOptM ``GetElem.getElem #[none, none, none, valid, none, v, i, h]

/-- The ghost value of item `i` in the vector `gs` of them. -/
def ghostVal (gs i h : Expr) : MetaM Expr := do
  mkAppM `Zig.ItemGhost.val #[← itemVal gs i h]

/-- The type of a vector of the ghost values, of the type `ty`, of `n` items. -/
def ghostVec (ty : Expr) (n : Nat) : MetaM Expr := do
  mkAppM ``Vector #[← mkAppM `Zig.ItemGhost #[ty], mkNatLit n]

/-- The items that the path reads at the index `idx` from vectors that the loop does not change. -/
def itemsOf (r : Run) (idx : Expr) (fixed : Expr → Bool) : MetaM (Array Item) :=
  r.cmds.filterMapM fun (x, c) => do
    let c := c.consumeMData
    unless (c.isAppOf `Zig.vindex || c.isAppOf `Zig.vindexOf) && c.appArg! == idx do return none
    let v := c.appFn!.appArg!
    let ty ← whnfR (← inferType v)
    unless ty.isAppOfArity ``Vector 2 do return none
    let some len := natLit? (← instantiateMVars ty.appArg!) | return none
    return if fixed v then some { x, v, len } else none

/-- The number that `e` is, if it is a literal of a bit vector. -/
def bvLit? (e : Expr) : MetaM (Option Nat) := do
  let some ⟨_, v⟩ ← getBitVecValue? e | return none
  return some v.toNat

/-- An item that an iteration loads from memory at the index: the value `x`, the pointer `base` to the first
item and the alignment `al` of each. -/
structure Cell where
  x : Expr
  base : Expr
  al : Expr

/-- The items that the path loads at the index `idx` from pointers that the loop does not change. -/
def cellsOf (r : Run) (idx : Expr) (fixed : Expr → Bool) : Array Cell :=
  r.cmds.filterMap fun (x, c) =>
    let ptr := c.appArg!
    if c.isAppOfArity `Zig.load 4 && ptr.isAppOfArity `Zig.Ptr.elem 3 && ptr.getArg! 2 == idx &&
        fixed (ptr.getArg! 0) then some { x, base := ptr.getArg! 0, al := c.getArg! 2 } else none

/-- The index of the loop: a local other than `skip` below a bound that a repeating path raises by 1, with the bound. -/
def indexOf? (structName : Name) (s : Expr) (r : Run) (skip : Name := .anonymous) :
    MetaM (Option (Name × Expr × Expr)) := do
  let field (e : Expr) (f : Name) : MetaM Expr := norm (mkApp (.const (structName ++ f) []) e)
  (getStructureFields (← getEnv) structName).findSomeM? fun f => do
    if f == skip then return none
    let i ← field s f
    let v ← field r.locals f
    let some (_, _, a, b) := r.ops.find? fun (x, op, _, _) => x == v && op == `Zig.add | return none
    unless (a == i && (← bvLit? b) == some 1) || (b == i && (← bvLit? a) == some 1) do return none
    for (c, o) in r.conds do
      if o && c.isAppOfArity `Zig.lt 4 && (c.getArg! 1).isConstOf ``Bool.false && c.getArg! 2 == i then
        return some (f, i, ← norm (c.getArg! 3))
    return none

/-- What a mode of the family has read, for the text of the loop's definitions. -/
structure Parts where
  /-- The loop's parameters, the types of its locals and exits, and whether it is of `Zig.CM`. -/
  xs : Array Expr
  σ : Expr
  ε : Expr
  structName : Name
  conc : Bool
  /-- Each contract is total: the items left are the measure. A contract is of a thread. -/
  total : Bool
  thread : Bool := false
  /-- The index, and the exit's value. -/
  index : Name
  exit : Expr
  /-- The number of items, and the bound of the index, as the text names them. -/
  len : String
  bound : String := len
  /-- Where the loop is at the exit `r`; the measure at the locals `s`, and what it is, in words. -/
  exitPlace : Array String := #[s!"r.2.{index}.toNat = {len}"]
  meas : String := s!"{bound} - s.{index}.toNat"
  measSays : String := "the items left"
  /-- The local that the handled items' assertions depend on, and other changed locals that the text states. -/
  flag? : Option Name := none
  said : Array Name := #[]
  /-- The repeating paths and the exits, from the locals `s`. -/
  rep : Array Run
  exits : Array Run
  s : Expr
  tick : Bool
  /-- The family in the record, and the assertion that a tick needs. -/
  family : String := "sweep"
  mode : String := "plain"
  /-- The parameters of the definitions, as binders (the step's, with instances) and as arguments. -/
  binders : String
  tbinders : String
  args : String
  /-- The definitions of the item assertions, if the loop has its own. -/
  items : String
  /-- What the invariant is, in words. -/
  says : String
  /-- Where the loop is at the locals `s`; the items there; and the items at the exit `r`. -/
  place : Array String := #[s!"s.{index}.toNat ≤ {len}"]
  sweep : Array String
  swept : Array String
  /-- The invariant's existentials, facts and frame. -/
  hidden : String := ""
  given : Array String := #[]
  /-- The exit's existentials and facts, and what it is, in words. -/
  left : String := ""
  kept : Array String := #[]
  exitSays : String := "every item handled"
  frameText : Array String
  /-- The step's hypotheses, its first tactics and the rules it is walked with. -/
  hyps : String
  /-- What the caller shows at the locals `s` of an iteration: hypotheses of the step, named `hp0`, `hp1`, …. -/
  owed : Array String := #[]
  first : String := ""
  uses : Array String
  /-- The recursion depth that the definitions need, if more than usual (a table written out). -/
  depth : Nat := 0
  /-- Why there is no invariant where the step does not check. -/
  fails : String := "the contracts do not make the sweep invariant"
  imports : Array Name := #[`ZigLean.Sep.Inv.Swept]

/-- The definitions of the loop `body`, once `fsym` has walked its step with them. -/
def output (ns body again : Name) (o : Parts) : MetaM LoopOut := do
  let text := show' ns
  let bodyArgs := String.join (← o.xs.mapM fun x => return s!"{← x.fvarId!.getUserName} ").toList
  let loc ← text o.σ
  let run := s!"@_root_.{body} {bodyArgs}"
  let name := relName ns body
  let q (n : String) := s!"_root_.{ns}.{n}"
  let index := o.index
  let fields := getStructureFields (← getEnv) o.structName
  let same (r : Run) (f : Name) : MetaM Bool := do
    let field (e : Expr) : MetaM Expr := norm (mkApp (.const (o.structName ++ f) []) e)
    return (← field r.locals) == (← field o.s)
  let pinned ← fields.filterM fun f => (o.rep ++ o.exits).allM (same · f)
  let changed := fields.filter fun f => f != index && !pinned.contains f && o.flag? != some f && !o.said.contains f
  let plain := if o.tick then #[o.mode] else #[]
  let frameText := o.frameText ++ plain.filter (!o.frameText.contains ·)
  let sep (as : Array String) := " ⋆\n    ".intercalate as.toList
  -- the locals that an iteration keeps, as one equation of structures: the caller's walk replaces the locals by it. (One
  -- equation a field would leave two names of each pointer, and arithmetic does not rewrite with equations of pointers.)
  let moved := if pinned.isEmpty then #[] else fields.filter (!pinned.contains ·)
  let new (f : Name) : Name := f.appendAfter "'"
  let movedText := String.join (← moved.mapM fun f => do
    return s!"FAssn.ex fun {new f} : {← text (← inferType (mkApp (.const (o.structName ++ f) []) o.s))} =>\n  ").toList
  let pins (at_ : String) : Array String := if pinned.isEmpty then #[] else
    #[if moved.isEmpty then s!"{at_} = s0"
      else s!"{at_} = \{ s0 with {", ".intercalate (moved.map fun f => s!"{f} := {new f}").toList} }"]
  let conj (fs : Array String) := s!"⟪{" ∧\n      ".intercalate fs.toList}⟫"
  let inv := movedText ++ o.hidden ++ sep (#[conj (o.given ++ o.place ++ pins "s")] ++ o.sweep ++ frameText)
  let post := movedText ++ o.left ++ sep (#[conj (#[s!"r.1 = {← text o.exit}"] ++ pins "r.2" ++
    o.exitPlace ++ o.kept)] ++ o.swept ++ frameText)
  let unsaid := if changed.isEmpty then "" else
    s!"\nNothing is said of {", ".intercalate (changed.map (s!"`{·}`")).toList}, which an iteration changes."
  let owes := if o.owed.isEmpty then "" else
    s!"\nThe caller's walk of an iteration shows: {", and ".intercalate (o.owed.map (s!"`{·}`")).toList}."
  let deep := if o.depth ≤ 512 then "" else s!"set_option maxRecDepth {o.depth} in\n"
  let out := s!"{o.items}{deep}/-- The invariant of `{name}`, {o.says}. `s0` holds the locals at loop entry.{unsaid}{owes} -/\n\
    @[fsym_inv] def {name}.inv {o.binders}(s0 s : {loc}) : FAssn :=\n  {inv}\n\n\
    {deep}/-- The exit of `{name}`: {o.exitSays}. -/\n\
    @[fsym_inv] def {name}.post {o.binders}(s0 : {loc}) (r : {← text o.ε} × {loc}) : FAssn :=\n  {post}\n"
  let triple := if o.conc then "CTriple" else
    s!"F{if o.thread then "T" else ""}{if o.total then "Total" else ""}Triple"
  let bodyBinders := String.join (← o.xs.mapM fun x => do
    return s!"({← x.fvarId!.getUserName} : {← text (← inferType x)}) ").toList
  let out := if !o.total then out else s!"{out}\n/-- The measure of `{name}`: {o.measSays}. -/\n\
    @[fsym_inv] def {name}.meas {bodyBinders}(s : {loc}) : Nat :=\n  {o.meas}\n"
  let less := if o.total then s!"⟪{q name}.meas {bodyArgs}r.2 < {q name}.meas {bodyArgs}s⟫ ⋆ " else ""
  let hps := (Array.range o.owed.size).map (s!"hp{·}")
  let owed := String.join ((hps.zip o.owed).map fun (h, φ) => s!"({h} : {φ}) ").toList
  let residuals ← stepResiduals ns s!"{out}\n\
    set_option fsym.report true in\n\
    set_option maxHeartbeats {stepHeartbeats} in\n{deep}\
    theorem {name}.step {o.tbinders}{o.hyps}(s0 s : {loc}) {owed}:\n    \
      {triple} ({q name}.inv {o.args}s0 s) (({run}).run s)\n      \
      (fun r => if {q (relName ns again)} r.1 then {less}{q name}.inv {o.args}s0 r.2 else {q name}.post {o.args}s0 r) := by\n  \
      {o.first}unfold {q name} {q name}.inv {q name}.post{if o.total then s!" {q name}.meas" else ""}\n  fsym [{", ".intercalate (o.uses ++ hps).toList}]\n"
  if let some r := residuals[0]? then
    let part (k f : String) := ((r.getObjValD k).getObjValAs? String f).toOption.getD ""
    let goal := part "goal" "text"
    let goal := if goal.length ≤ maxGoal then goal else s!"{goal.take maxGoal}…"
    throwError "{o.fails}: `{goal}` ({part "origin" "reason"})"
  return { family := o.family, text := out, pruned := #[],
           credits := Json.mkObj [("none", "the contracts of the calls state no count of steps")],
           imports := o.imports }

/-- The definitions of the loop `body` (its parameters `xs`, its code `code`) with the exit test
`again`, checked; `none` if it does not count over items (`claims`: it is this family's then, too). -/
def define (ns body again : Name) (xs : Array Expr) (code : Expr) (contracts : Array (Name × Name))
    (claims : Bool) : MetaM (Option LoopOut) := do
  let ty ← inferType code
  let (σ, ε, conc) ←
    if ty.isAppOfArity `Zig.MM 2 then pure (ty.getArg! 0, ty.getArg! 1, false)
    else if ty.isAppOfArity `Zig.CM 3 then pure (ty.getArg! 1, ty.getArg! 2, true)
    else if claims then throwError "not a loop body of `Zig.MM` or `Zig.CM`" else return none
  let some structName := σ.constName?
    | if claims then throwError "locals that are not a structure" else return none
  let text := show' ns
  let clause := clause text
  withLocalDeclD `s σ fun s => do
  let runs ← try Offer.steps #[] code { locals := s, anyCmd := true, loops := true }
    catch e => if claims then throw e else return none
  if runs.size > maxPaths then
    if claims then throwError "an iteration with {runs.size} paths (at most {maxPaths} are read)" else return none
  let repeats (r : Run) : MetaM Bool :=
    return (← whnf (mkApp (.const again []) r.res)).isConstOf ``Bool.true
  -- the paths that the contracts leave
  let alive (r : Run) : MetaM Bool := withNewMCtxDepth <| follow contracts xs r fun p => return !p.dead
  let live ← runs.filterM alive
  let rep ← live.filterM repeats
  let exits ← live.filterM fun r => return !(← repeats r)
  let some r := rep[0]? | if claims then throwError "no path repeats" else return none
  follow contracts xs r fun p => do
  let some (index, idx, bound) ← indexOf? structName s p.run
    | if claims then
        throwError "no local counts the items: a repeating iteration raises none by 1 below a bound"
      else return none
  if p.rules.isEmpty then return none
  let fixed (e : Expr) : Bool := !e.hasExprMVar && !e.containsFVar s.fvarId!
  -- the items in memory: then they are a list (`listed`), of any length
  let cells := cellsOf p.run idx fixed
  let listed := !cells.isEmpty
  let lit? ← bvLit? bound
  if listed then
    unless fixed bound do throwError "the bound `{← text bound}` of the index `{index}` changes in the loop"
  else if lit?.isNone then
    if claims then throwError "the index `{index}` has no literal bound, and no item is loaded from memory at it"
    else return none
  let n := lit?.getD 0
  if rep.size > 1 then
    throwError "an iteration that handles its item in {rep.size} ways: the items below the index \
      `{index}` have no one assertion"
  -- the exits: at the loop's own test only
  for e in exits do
    unless e.conds.any fun (c, o) => !o && c.isAppOfArity `Zig.lt 4 && c.getArg! 2 == idx do
      throwError "an exit before the last item (`break`, `return`): the items from the index `{index}` on are not handled"
  let some e := exits[0]? | throwError "a loop without an exit"
  if exits.any (·.res != e.res) || e.res.hasExprMVar || e.res.containsFVar s.fvarId! then
    throwError "an exit with a value that is no constant"
  -- (the names of the generated definitions' own variables)
  let own := #[`i, `h] ++ if listed then #[`x, `xs, `ys, `zs] else #[]
  let mut names := #[]
  for x in xs do
    let n := (← x.fvarId!.getDecl).userName
    if n.hasMacroScopes || reserved n || own.contains n then throwError "a parameter named {n}"
    names := names.push n
  -- the variables of the contracts that the calls leave open
  Offer.withVars (p.rules.flatMap (·.2)).toList (names ++ #[`s, `s0, `r] ++ own) fun vars => do
  let need ← p.need.mapM (norm ·)
  let left ← p.left.mapM (norm ·)
  let eqs ← p.eqs.mapM fun (x, v) => return (x, ← norm v)
  let props ← vars.filterM fun v => do isProp (← inferType v)
  let values := vars.filter (!props.contains ·)
  let dyn (e : Expr) : Bool := e.hasExprMVar || e.containsFVar s.fvarId! || p.exs.any (mentions · e)
  let frame := need.filter fun a => !dyn a && left.contains a
  let before := need.filter (!frame.contains ·)
  let after := left.filter (!frame.contains ·)
  let framed (v : Expr) : Bool := frame.any (mentions v ·)
  -- (a resource that is not the item's and that the iteration changes: a counter, a buffer)
  let varying (a : Expr) : Bool := dyn a || values.any fun v => !framed v && mentions v a
  for a in before do
    if !(a.hasExprMVar || a.containsFVar s.fvarId!) && after.any (·.getAppFn == a.getAppFn) then
      throwError "`{← text a}` is not about the item, and the iteration changes it"
  -- a fact of the contracts, or a hypothesis, about the item is the item's; another is the loop's
  let hypTys ← props.mapM fun v => return (v, ← norm (← inferType v))
  let inBefore := (← p.facts.mapM (norm ·)).filter varying ++ (hypTys.filter (varying ·.2)).map (·.2)
  let facts := (← p.facts.mapM (norm ·)).filter (!varying ·)
  let hyps := hypTys.filter (!varying ·.2)
  -- the kinds of the variables
  let within (as : Array Expr) (v : Expr) : Bool := as.any (mentions v ·)
  let isParam (v : Expr) : Bool := framed v || within (facts ++ hyps.map (·.2)) v
  let types ← values.mapM fun v => return (v, ← norm (← inferType v))
  let isParam (v : Expr) : Bool := isParam v || types.any fun (w, ty) => isParam w && mentions v ty
  let (params, items) := values.partition isParam
  let inB := within (before ++ inBefore)
  let inA := within after
  let ghosts := items.filter fun v => inB v && inA v
  let (hidden, rest) := (items.filter (!ghosts.contains ·)).partition fun v => !inB v && !inA v
  for v in rest do
    if within (eqs.map (·.2)) v then
      throwError "`{← text v}` is both a part of a loop parameter and the item's"
  for (v, ty) in types do
    if varying ty then throwError "`{← text v}`, a variable of a contract, has a type that the item gives"
  if !listed && !ghosts.isEmpty && n > maxGhosts then
    throwError "a parameter for each of {n} items (at most {maxGhosts} are written out)"
  let num := mkApp2 (.const ``BitVec.toNat []) (← whnfR (← inferType idx)).appArg! idx
  -- a value of the iteration is no part of an item assertion
  let known (e : Expr) : MetaM Expr := do
    if let some m := e.find? (·.isMVar) then
      let some (_, c) := p.run.cmds.find? fun (x, _) => mentions m x
        | throwError "a contract names a value that the iteration computes: `{← text e}`"
      throwError "a contract names what `{← text c.getAppFn}` returns, which is no item"
    if e.containsFVar s.fvarId! then throwError "a contract names another local than the index `{index}`: `{← text e}`"
    return e
  -- an item assertion: the facts `fs` and the atoms `as`, as `put` writes them
  let assertion (put : Expr → MetaM Expr) (as fs : Array Expr) : MetaM (String × Array Expr) := do
    let as ← as.mapM put
    let fs ← fs.mapM put
    let used := as ++ fs
    let exs ← (p.exs ++ rest).filterMapM fun y => do
      unless within used y do return none
      return some s!"FAssn.ex fun {← y.fvarId!.getUserName} : {← text (← put (← inferType y))} =>\n  "
    let facts ← fs.mapM clause
    let atoms := (if fs.isEmpty then #[] else #[s!"⟪{" ∧ ".intercalate facts.toList}⟫"]) ++ (← as.mapM text)
    return (String.join exs.toList ++ if atoms.isEmpty then "FAssn.emp" else " ⋆ ".intercalate atoms.toList, used)
  -- of an item `x` of the list: what each load gives, then the ghost values
  let mut parts : Array Cell := #[]
  for c in cells do
    unless parts.any (·.base == c.base) do parts := parts.push c
  let partTys ← (parts.map (·.x) ++ ghosts).mapM fun v => do norm (← inferType v)
  let part (x : Expr) (k : Nat) : MetaM Expr := do
    let rest ← k.foldM (fun _ _ e => mkAppM ``Prod.snd #[e]) x
    if k + 1 == partTys.size then return rest else mkAppM ``Prod.fst #[rest]
  let itemTy ← if listed then partTys.pop.foldrM (fun a b => mkAppM ``Prod #[a, b]) partTys.back! else pure default
  let ofItem (as fs : Array Expr) : MetaM String :=
    withLocalDeclD `x itemTy fun x => do
      let vals ← cells.mapM fun c => return (c.x, ← part x ((parts.findIdx? (·.base == c.base)).getD 0))
      let gs ← ghosts.mapIdxM fun k v => return (v, ← part x (parts.size + k))
      let put (e : Expr) : MetaM Expr := do
        let e := e.replace fun y => (vals.find? (·.1 == y)).map (·.2) <|> (gs.find? (·.1 == y)).map (·.2)
        if mentions idx e then throwError "a contract names the index `{index}` itself, not only the item: `{← text e}`"
        known e
      return (← assertion put as fs).1
  -- the item assertions, over the index `i` with its bound `h`
  let reads ← if listed then pure #[] else itemsOf p.run idx fixed
  if let some it := reads.find? (·.len < n) then throwError "`{← text it.v}` has fewer items than the loop counts"
  let w := (← whnfR (← inferType idx)).appArg!
  let vecNames ← ghosts.mapM fun v => return (← v.fvarId!.getUserName).appendAfter "s"
  -- (the item names its bound itself, `inBounds`)
  let itemText (as fs : Array Expr) : MetaM String :=
    withLocalDeclD `i (.const ``Nat []) fun i => do
    withLocalDeclD `h (← mkAppM ``LT.lt #[i, mkNatLit n]) fun h => do
    withLocalDeclsDND (← (ghosts.zip vecNames).mapM fun (v, vn) => return (vn, ← ghostVec (← inferType v) n)) fun vecs => do
      let at_ (v : Expr) (len : Nat) : MetaM Expr := do
        let hl ← if len == n then pure h else do
          mkAppM ``Nat.lt_of_lt_of_le #[h, ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit n, mkNatLit len])]
        itemVal v i hl
      let vals ← reads.mapM fun it => return (it.x, ← at_ it.v it.len)
      let gs ← (ghosts.zip vecs).mapM fun (v, vec) => return (v, ← ghostVal vec i h)
      let put (e : Expr) : MetaM Expr := do
        let e := e.replace fun x =>
          if x == num then some i else if x == idx then some (mkApp2 (.const ``BitVec.ofNat []) w i)
          else (vals.find? (·.1 == x)).map (·.2) <|> (gs.find? (·.1 == x)).map (·.2)
        known e
      let (t, used) ← assertion put as fs
      return if used.any (mentions h ·) then s!"inBounds {n} i fun h =>\n  {t}" else t
  -- the text
  let name := relName ns body
  let mut binders := ""
  let mut tbinders := ""
  let mut args := ""
  -- (the item assertions take the parameters that they name)
  let mut shown := before ++ after ++ inBefore ++ reads.map (·.v) ++ (types.filter (ghosts.contains ·.1)).map (·.2)
  let mut itemVars := #[]
  for x in (xs ++ params).reverse do
    if within shown x then
      shown := shown.push (← inferType x)
      itemVars := itemVars.push x
  let mut itemBinders := ""
  let mut itemArgs := ""
  for x in xs ++ params do
    let decl ← x.fvarId!.getDecl
    let ty ← text (← norm decl.type)
    let b := s!"({decl.userName} : {ty}) "
    binders := binders ++ b
    tbinders := tbinders ++ (if decl.binderInfo.isInstImplicit then s!"[{decl.userName} : {ty}] " else b)
    args := args ++ s!"{decl.userName} "
    if itemVars.contains x then
      itemBinders := itemBinders ++ b
      itemArgs := itemArgs ++ s!"{decl.userName} "
  if listed then
    let b := s!"(xs : List {paren (← text itemTy)}) "
    binders := binders ++ b
    tbinders := tbinders ++ b
    args := args ++ "xs "
  else for (v, vec) in ghosts.zip vecNames do
    let ty ← text (← norm (← inferType v))
    let each := (List.range n).map fun k => s!"{(vec.toString.dropEnd 1).toString}{k}"
    let b := s!"({" ".intercalate each} : {ty}) "
    binders := binders ++ b
    tbinders := tbinders ++ b
    args := args ++ " ".intercalate each ++ " "
    itemBinders := itemBinders ++ s!"({vec} : Vector (ItemGhost {paren ty}) {n}) "
    itemArgs := itemArgs ++ s!"#v[{", ".intercalate (each.map (s!"⟨{·}⟩"))}] "
  let frameText ← frame.mapM text
  let itemFn (f : String) := if itemArgs.isEmpty then s!"{name}.{f}" else s!"({name}.{f} {itemArgs.trimAscii})"
  let hiddenText ← hidden.mapM fun v => return s!"FAssn.ex fun {← v.fvarId!.getUserName} : {← text (← inferType v)} =>\n  "
  let given := (← eqs.mapM fun (x, v) => return s!"{← text x} = {← text v}") ++ (← facts.mapM clause)
  -- (an iteration that changes nothing of its item: no item assertion)
  let bare := listed && before.isEmpty && inBefore.isEmpty && after.isEmpty
  -- (a fact of an item stays one: the handled items of a list keep those that name no value of the iteration)
  let kept := if listed then inBefore.filter fun φ => !(p.exs ++ rest).any (mentions · φ) else #[]
  if listed && !bare then
    if before.isEmpty && inBefore.isEmpty then
      throwError "the contracts leave something of an item and take nothing of it"
    if after.isEmpty && kept.isEmpty then
      throwError "the contracts leave nothing of an item: nothing says which items the loop has handled"
  let len := if listed then "xs.length" else toString n
  let bound ← match lit? with
    | some n => pure (toString n)
    | none => pure s!"{← Offer.define.atomText text bound}.toNat"
  let counted ← if !listed then pure #[] else do
    let lens ← parts.filterMapM fun c => do
      unless c.base.isAppOfArity `Zig.Slice.ptr 1 do return none
      return some s!"{← Offer.define.atomText text (.app (.const `Zig.Slice.len []) c.base.appArg!)}.toNat"
    let all := lens.foldl (fun as a => if as.contains a then as else as.push a) #[bound]
    pure (all.map (s!"{·} = {len}"))
  let owned ← parts.mapIdxM fun k c => do
    let of ← withLocalDeclD `x itemTy fun x => do text (← mkLambdaFVars #[x] (← part x k))
    return s!"itemCells {← Offer.define.atomText text c.base} {← Offer.define.atomText text c.al} {if partTys.size == 1 then "xs" else s!"(xs.map {paren of})"}"
  let sweep :=
    if bare then #[]
    else if listed then #[s!"eachItem (handled {itemFn "after"}) zs", s!"eachItem {itemFn "before"} ys"]
    else #[s!"swept {n} {itemFn "after"} {itemFn "before"} s.{index}.toNat"]
  let swept := if !listed then #[s!"sweptAll {n} {itemFn "after"}"]
    else if bare then #[] else #[s!"eachItem {itemFn "after"} xs"]
  let place := if listed && !bare then #["xs = zs ++ ys", s!"s.{index}.toNat = zs.length"]
    else #[s!"s.{index}.toNat ≤ {len}"]
  let split := if listed && !bare then "FAssn.ex fun zs => FAssn.ex fun ys =>\n  " else ""
  let handled := ", ".intercalate (p.rules.map fun (r, _) => s!"`{r.componentsRev.head!}`").toList
  let items ← if bare then pure "" else if listed then do
      let b := s!"(x : {← text itemTy})"
      pure s!"/-- An item `x` of `{name}` before the loop handles it: what {handled} requires. -/\n\
        abbrev {name}.before {itemBinders}{b} : FAssn :=\n  {← ofItem before inBefore}\n\n\
        /-- An item `x` of `{name}` once the loop has handled it: what {handled} leaves. -/\n\
        abbrev {name}.after {itemBinders}{b} : FAssn :=\n  {← ofItem after kept}\n\n"
    else pure s!"/-- Item `i` of `{name}` before the loop handles it: what {handled} requires. -/\n\
      def {name}.before {itemBinders}(i : Nat) : FAssn :=\n  {← itemText before inBefore}\n\n\
      /-- Item `i` of `{name}` once the loop has handled it: what {handled} leaves. -/\n\
      def {name}.after {itemBinders}(i : Nat) : FAssn :=\n  {← itemText after #[]}\n\n"
  let says := if bare then "a loop over the items `xs`, which it only reads"
    else if listed then s!"a loop over the items `xs`: \
      `{name}.after` of the ones below `{index}` (`zs`),\n`{name}.before` of the ones from it on (`ys`)"
    else s!"a loop over {n} items: `{name}.after` of the ones below `{index}`,\n\
      `{name}.before` of the others"
  let isFixed (e : Expr) : Bool := !varying e && !hidden.any (mentions · e)
  let heads ← p.rules.mapM fun (rule, _) => do
    forallTelescope (← getConstInfo rule).type fun _ concl => return concl.getAppFn.constName
  let total := !conc && heads.all fun h => h == `Zig.FTotalTriple || h == `Zig.FTTotalTriple
  let thread := heads.any fun h => h == `Zig.FTTotalTriple || h == `Zig.FTTriple
  let imports := #[`ZigLean.Sep.Inv.Swept] ++ if listed then #[`ZigLean.Sep.Mem.ItemCells] else #[]
  some <$> output ns body again {
    xs, σ, ε, structName, conc, total, thread, index, len, bound, exit := e.res, binders, tbinders, args, items, says
    place, sweep := sweep ++ owned, swept := swept ++ owned, given := given ++ counted, frameText, rep, exits, s, imports
    tick := runs.any (·.tick)
    hidden := String.join hiddenText.toList ++ split
    hyps := String.join (← hyps.mapM fun (v, ty) => return s!"({← v.fvarId!.getUserName} : {← text ty}) ").toList
    uses := ← p.rules.mapM fun (rule, ms) => Offer.define.ruleUse text rule ms isFixed }

/-! ## Items by a specification

An iteration may handle its item in several ways (`if (resize) … else if (alloc) … else ok = false`), and
what it leaves may depend on a local. No single run of the contracts says what the item becomes then: the
specification does (`Zig.ItemSpec`, given by `--contract`), and `fsym` checks each way against it. The
generator reads off the loop which vectors the items are in, which local is the flag and which parameters
the specification takes, by their types. -/

/-- The type of the specification `rule` of an item, if it is one: `Zig.ItemSpec φ α γ`. -/
def itemSpec? (rule : Name) : MetaM (Option (Expr × Expr × Expr)) := do
  let some (.defnInfo d) := (← getEnv).find? rule | return none
  forallTelescope d.type fun _ ty => do
    unless ty.isAppOfArity `Zig.ItemSpec 3 do return none
    let parts := (ty.getArg! 0, ty.getArg! 1, ty.getArg! 2)
    if ty.hasFVar then throwError "the specification `{rule}` has item types that depend on its parameters"
    return some parts

/-- The components of the item type `α`, a tuple. -/
partial def components (α : Expr) : MetaM (Array Expr) := do
  let α ← whnfR α
  if α.isAppOfArity ``Prod 2 then return #[α.getArg! 0] ++ (← components (α.getArg! 1)) else return #[α]

/-- The tuple of `es`. -/
def tuple (es : Array Expr) : MetaM Expr := do
  let some e := es.back? | throwError "an item without a component"
  es.pop.foldrM (fun a b => mkAppM ``Prod.mk #[a, b]) e

/-- The proposition `φ` is a hypothesis about what the specification is over (`CAllocSpec …`), not a
comparison or an equation, which is a side goal of the walk. -/
def isPremise (φ : Expr) : Bool :=
  φ.getAppFn.constName?.any fun c => ![``LT.lt, ``LE.le, ``Eq, ``Ne, ``Not, ``And, ``Or].contains c

/-- Give each unknown of `ms` whose type is that of one of the values `known` alone, and of no other
unknown, that value. -/
def fixByType (ms known : Array Expr) : MetaM Unit := do
  let ms ← ms.filterM fun m => return !(← m.mvarId!.isAssigned)
  let tys ← ms.mapM fun m => do instantiateMVars (← inferType m)
  for (m, ty) in ms.zip tys do
    if ty.hasExprMVar || (← isProp ty) || (tys.filter (· == ty)).size > 1 then continue
    let #[v] ← known.filterM fun v => do withReducible (isDefEq (← inferType v) ty) | continue
    m.mvarId!.assign v

/-- The rules `rules` and the conditions `conds` for the step, over the values `known` of the
specification. A condition, and a premise of a rule about these values only, is a hypothesis of the
step; it is the premise of every other rule that it unifies with. An equation is a fact of the step. The
rest of a rule's variables are the walk's. Returns the hypotheses, the first tactics and the rules' texts. -/
def rulesOf (text : Expr → MetaM String) (rules conds : Array Name) (known : Array Expr) :
    MetaM (String × String × Array String) := do
  let mut hyps : Array (Expr × Name) := #[]
  let mut facts := #[]
  for cond in conds do
    let (ms, _, _) ← forallMetaTelescope (← getConstInfo cond).type
    fixByType ms known
    let φ ← instantiateMVars (mkAppN (.const cond []) ms)
    if φ.hasExprMVar then throwError "the condition `{cond}` has a parameter that is no value of the specification's"
    hyps := hyps.push (φ, (`hc).appendIndexAfter (hyps.size + 1))
  let mut insts := #[]
  for rule in rules do
    let (ms, _, concl) ← forallMetaTelescope (← getConstInfo rule).type
    if (tripleParts? concl).isSome then insts := insts.push (rule, ms) else
      fixByType ms known
      let args ← ms.mapM fun m => instantiateMVars m
      if args.any (·.hasExprMVar) then
        throwError "the equation `{rule}` has a variable that is no value of the specification's"
      facts := facts.push s!"have h{facts.size} := @{rule}{String.join (← args.mapM fun a => return s!" ({← text a})").toList}\n  "
  let premises (ms : Array Expr) : MetaM (Array Expr) := ms.filterM fun m => do
    if ← m.mvarId!.isAssigned then return false
    let ty ← instantiateMVars (← inferType m)
    return (← isProp ty) && isPremise ty
  for (rule, ms) in insts do
    for m in ← premises ms do
      let s ← saveState
      let ty ← inferType m
      fixByType ((← getMVars ty).map .mvar) known
      let ty ← norm ty
      if ty.hasExprMVar then s.restore; continue
      if hyps.any (·.1 == ty) then continue
      let n := (← m.mvarId!.getDecl).userName.eraseMacroScopes
      if n.isAnonymous || reserved n then throwError "a premise of `{rule}` without a name: {ty}"
      let mut n := n
      while hyps.any (·.2 == n) || (← known.anyM fun v => return (← v.fvarId!.getUserName) == n) do
        n := n.appendAfter "'"
      hyps := hyps.push (ty, n)
  let decls := hyps.map fun (ty, n) => (n, ty)
  withLocalDeclsDND decls fun hs => do
  for (_, ms) in insts do
    for m in ← premises ms do
      for h in hs do
        if ← withReducible (isDefEq (← inferType m) (← inferType h)) then
          m.mvarId!.assign h
          break
  let uses ← insts.mapM fun (rule, ms) => do
    if ← ms.allM fun m => return !(← m.mvarId!.isAssigned) then return s!"@{rule}"
    Offer.define.ruleUse text rule ms (!·.hasExprMVar)
  return (String.join (← hyps.mapM fun (ty, n) => return s!"({n} : {← text ty}) ").toList, String.join facts.toList, uses)

/-- The definitions of the loop `body` by the specification `spec` of its items, or `none` if the loop's
items are not of its types. `rules`: the contracts given, `conds`: the conditions. -/
def defineBy (ns body again : Name) (xs : Array Expr) (code : Expr) (spec : Name) (φ α γ : Expr)
    (rules conds : Array Name) : MetaM (Option LoopOut) := do
  let ty ← inferType code
  let (σ, ε, conc) ←
    if ty.isAppOfArity `Zig.MM 2 then pure (ty.getArg! 0, ty.getArg! 1, false)
    else if ty.isAppOfArity `Zig.CM 3 then pure (ty.getArg! 1, ty.getArg! 2, true)
    else return none
  let some structName := σ.constName? | return none
  let text := show' ns
  let same (a b : Expr) : MetaM Bool := withReducible (isDefEq a b)
  withLocalDeclD `s σ fun s => do
  let runs ← try Offer.steps #[] code { locals := s, anyCmd := true, loops := true } catch _ => return none
  let repeats (r : Run) : MetaM Bool :=
    return (← whnf (mkApp (.const again []) r.res)).isConstOf ``Bool.true
  -- (the result of an inner loop is any value here, also one that repeats this loop at once: `fsym` shows
  -- by its contract that no such path is taken)
  let rep ← runs.filterMapM fun r => do
    unless ← repeats r do return none
    let some (f, i, bound) ← indexOf? structName s r | return none
    return (← bvLit? bound).map (r, f, i, ·)
  let some (r, index, idx, n) := rep[0]? | return none
  if rep.any fun (_, f, _, m) => f != index || m != n then throwError "more than one local counts the items"
  let rep := rep.map (·.1)
  -- the items: a vector read at the index for each component
  let reads ← itemsOf r idx fun e => !e.hasExprMVar && !e.containsFVar s.fvarId!
  let cs ← components α
  unless reads.size == cs.size do return none
  let mut items := #[]
  for c in cs do
    let #[it] ← reads.filterM fun it => do same (← inferType it.x) c | return none
    items := items.push it
  let item := s!"`{spec}`"
  if let some it := items.find? (·.len < n) then throwError "`{← text it.v}` has fewer items than the loop counts"
  -- the exit at the loop's own test (`fsym` shows that no other is reached)
  let exits := (← runs.filterM fun r => return !(← repeats r)).filter fun r =>
    r.conds.any fun (c, o) => !o && c.isAppOfArity `Zig.lt 4 && c.getArg! 2 == idx
  let some e := exits[0]? | throwError "a loop without an exit at its index's test"
  if exits.any (·.res != e.res) || e.res.hasExprMVar || e.res.containsFVar s.fvarId! then
    throwError "an exit with a value that is no constant"
  -- the flag: the one local of its type that an iteration changes, besides the index
  let field (e : Expr) (f : Name) : MetaM Expr := norm (mkApp (.const (structName ++ f) []) e)
  let flag? ← if φ.isConstOf ``Unit then pure none else do
    let fs ← (getStructureFields (← getEnv) structName).filterM fun f => do
      if f == index then return false
      let v ← field s f
      unless ← same (← inferType v) φ do return false
      rep.anyM fun r => return (← field r.locals f) != v
    let #[f] := fs
      | throwError "the items' specification {item} depends on a value of type `{← text φ}`, and \
          {if fs.isEmpty then "no local" else "more than one local"} of that type changes: {fs}"
    pure (some f)
  let mut names := #[]
  for x in xs do
    let n := (← x.fvarId!.getDecl).userName
    if n.hasMacroScopes || reserved n || [`i, `h, `gs].contains n then throwError "a parameter named {n}"
    names := names.push n
  -- the specification's parameters: the loop's of the same type, else the invariant's
  let (ps, _, _) ← forallMetaTelescope (← getConstInfo spec).type
  let mut pTys := #[]
  for p in ps do pTys := pTys.push (← instantiateMVars (← inferType p))
  for (p, ty) in ps.zip pTys do
    if ty.hasExprMVar then continue
    let of ← xs.filterM fun x => do same (← inferType x) ty
    if of.isEmpty then continue
    unless of.size == 1 && (← pTys.filterM (same ty)).size == 1 do
      throwError "the parameter `{(← p.mvarId!.getDecl).userName}` of {item} has the type of more than one value"
    p.mvarId!.assign of[0]!
  Offer.withVars ps.toList (names ++ #[`s, `s0, `r, `i, `h, `gs]) fun vars => do
  let S ← ps.foldlM (fun e p => return .app e (← instantiateMVars p)) (.const spec [])
  let some mk ← (do
      let v ← whnf S
      return if v.isAppOf `Zig.ItemSpec.mk then some v else none)
    | throwError "the specification {item} is no `Zig.ItemSpec.mk` by its definition"
  let params := xs ++ vars
  let binder (inst : Bool) (x : Expr) : MetaM String := do
    let d ← x.fvarId!.getDecl
    let b := s!"{d.userName} : {← text (← norm d.type)}"
    return if inst && d.binderInfo.isInstImplicit then s!"[{b}] " else s!"({b}) "
  let name := relName ns body
  -- a ghost value per item
  let unit := γ.isConstOf ``Unit
  let mut gn := `g
  while (names ++ (← vars.mapM (·.fvarId!.getUserName))).any fun x => (List.range n).any fun k => x == gn.appendAfter (toString k) do
    gn := gn.appendAfter "'"
  if !unit && n > maxGhosts then throwError "a parameter for each of {n} items (at most {maxGhosts} are written out)"
  let each := (List.range n).map fun k => if unit then "()" else toString (gn.appendAfter (toString k))
  let ghosts := s!"#v[{", ".intercalate (each.map (s!"⟨{·}⟩"))}]"
  let ghostTy ← text γ
  let gBinder := if unit then "" else s!"({" ".intercalate each} : {ghostTy}) "
  -- the item to come, written out
  let atItem {α : Type} (k : Expr → Expr → Expr → MetaM α) : MetaM α :=
    withLocalDeclD `i (.const ``Nat []) fun i => do
    withLocalDeclD `h (← mkAppM ``LT.lt #[i, mkNatLit n]) fun h => do
      let vals ← items.mapM fun it => do
        let hl ← if it.len == n then pure h else do
          mkAppM ``Nat.lt_of_lt_of_le #[h, ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit n, mkNatLit it.len])]
        itemVal it.v i hl
      k i h (← tuple vals)
  let itemText ← atItem fun i h a => do text (← mkLambdaFVars #[i, h] a)
  let gsTy ← ghostVec γ n
  let (beforeText, used) ← atItem fun i h a => withLocalDeclD `gs gsTy fun gs => do
    let g ← ghostVal gs i h
    let e ← mkAppM `Zig.ItemSpec.before #[S, a, g]
    -- (the parameters that it names, with those of their types)
    let mut shown := #[e]
    let mut used := #[]
    for x in params.reverse do
      if shown.any (mentions x ·) then
        shown := shown.push (← inferType x)
        used := #[x] ++ used
    let bound := if mentions h e then s!"inBounds {n} i fun h =>\n  " else ""
    return (s!"{bound}{← text e}", used)
  let bParams ← used.mapM (binder false)
  let bArgs := String.join (← used.mapM fun x => return s!"{← x.fvarId!.getUserName} ").toList
  let bodyText := s!"/-- Item `i` of `{name}` before the loop handles it: `{spec}`'s. -/\n\
    def {name}.before {String.join bParams.toList}(gs : {← text gsTy}) (i : Nat) : FAssn :=\n  {beforeText}\n\n"
  let frame ← sepAtoms (← norm (mk.getArg! 7))
  let frame := frame.filter (!·.isAppOf `Zig.FAssn.emp)
  let known := vars ++ (← ps.filterMapM fun p => do
    let v ← instantiateMVars p
    return if xs.contains v then some v else none)
  let (hyps, first, uses) ← rulesOf text rules conds known
  let specText := paren (← text S)
  let mayFall := match flag? with
    | some f => s!", and an iteration may change `{f}` only as its `weaker` allows"
    | none => ""
  let after (at_ : String) := s!"({specText}.done {(flag?.map (s!"{at_}.{·}")).getD "()"} ({itemText}) {ghosts})"
  some <$> output ns body again {
    xs, σ, ε, structName, conc, total := false, index, exit := e.res, flag?, rep, exits, s, first, hyps, uses
    binders := String.join (← params.mapM (binder false)).toList ++ gBinder
    tbinders := String.join (← params.mapM (binder true)).toList ++ gBinder
    args := String.join (← params.mapM fun x => return s!"{← x.fvarId!.getUserName} ").toList ++
      (if unit then "" else " ".intercalate each ++ " ")
    items := bodyText, frameText := ← frame.mapM text, tick := runs.any (·.tick)
    len := toString n
    sweep := #[s!"swept {n} {after "s"} ({name}.before {bArgs}{ghosts}) s.{index}.toNat"]
    swept := #[s!"sweptAll {n} {after "r.2"}"]
    says := s!"a loop over {n} items: what `{spec}` makes of the ones below `{index}`,\n`{name}.before` of the others"
    fails := s!"an iteration does not make `{spec}` of its item (each way through it must{mayFall})" }

end Swept

/-- The sweep (`Air2Lean/InvGenSwept.lean`): a loop that counts over items and handles each by calls and
inner loops with given contracts. -/
def sweptFamily : Family := fun ns body again contracts => do
  let some (.defnInfo d) := (← getEnv).find? body | return none
  let used := contracts.filter fun (f, rule) => f != rule && (d.value.find? (·.isConstOf f)).isSome
  let specs ← contracts.filterMapM fun (f, rule) => do
    unless f == rule do return none
    return (← Swept.itemSpec? rule).map (rule, ·)
  let rules ← contracts.filterMapM fun (f, rule) => do
    return if f != rule || (← isProof (← mkConstWithLevelParams rule)) then some rule else none
  let conds ← contracts.filterMapM fun (f, rule) => do
    unless f == rule do return none
    forallTelescope (← getConstInfo rule).type fun _ ty => return if ty.isProp then some rule else none
  lambdaTelescope (nameInsts 0 d.value) fun xs code => do
  let outs ← specs.filterMapM fun (spec, φ, α, γ) => Swept.defineBy ns body again xs code spec φ α γ rules conds
  if outs.size > 1 then throwError "more than one specification of its items: {specs.map (·.1)}"
  if let some out := outs[0]? then return some out
  if used.isEmpty then return none
  -- (an inner loop by its contract is no other family's)
  let inner := (← loopApps d.value).any fun (b, _) => used.any (·.1 == b)
  Swept.define ns body again xs code used inner

end Air2Lean.InvGen
