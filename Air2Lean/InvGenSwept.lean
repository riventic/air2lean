import Air2Lean.InvGenOffer

/-!
# The sweep of the invariant generator (P09, docs/invariant-synthesis.md)

A loop of the family counts a local over the items of an array or vector, and its body handles item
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

The items are any resource, and their number any literal: `fsym` checks one step at a symbolic index.
With total contracts only, the items left are the measure; else the invariant is of partial correctness.
-/

open Lean Meta

namespace Air2Lean.InvGen

namespace Swept

open Offer (Run norm show' mentions)

/-- The largest number of paths of an iteration that the family reads. -/
def maxPaths : Nat := 64

/-- The largest number of items for which a parameter per item is written out. -/
def maxGhosts : Nat := 64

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

/-- The conjuncts of the proposition `φ`. -/
partial def conjuncts (φ : Expr) : Array Expr :=
  match φ.and? with
  | some (a, b) => conjuncts a ++ conjuncts b
  | none => #[φ]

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
    let eqs ← try align xs c cmd catch e => throwError "the contract `{rule}` does not apply: {e.toMessageData}"
    let atomsOf (e : Expr) : MetaM (Array Expr) := do sepAtoms (← norm (← unfoldTop (← norm e)))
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

/-- Item `i` of the vector `v` as the library names it where only its value counts, as of a ghost value. -/
def ghostVal (v i : Expr) : MetaM Expr := do
  mkAppM `Zig.Item.val #[← mkAppM `Zig.itemOf #[v, i]]

/-- Item `i` of the vector `v`, which the program reads, `h` its bound: numbers and pointers by their value, an
item of another type by the program's own term (`Zig.itemRead`). -/
def itemVal (v i h : Expr) : MetaM Expr := do
  let g ← ghostVal v i
  let ty ← whnfR (← inferType g)
  if ty.isConstOf `Zig.Ptr || ty.isAppOfArity ``BitVec 1 then return g
  mkAppM `Zig.itemRead #[v, i, h]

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

/-- The index of the loop: a local below a literal bound that a repeating path raises by 1. -/
def indexOf? (structName : Name) (s : Expr) (r : Run) : MetaM (Option (Name × Expr × Nat)) := do
  let field (e : Expr) (f : Name) : MetaM Expr := norm (mkApp (.const (structName ++ f) []) e)
  (getStructureFields (← getEnv) structName).findSomeM? fun f => do
    let i ← field s f
    let v ← field r.locals f
    let some (_, _, a, b) := r.ops.find? fun (x, op, _, _) => x == v && op == `Zig.add | return none
    unless (a == i && (← bvLit? b) == some 1) || (b == i && (← bvLit? a) == some 1) do return none
    for (c, o) in r.conds do
      if o && c.isAppOfArity `Zig.lt 4 && (c.getArg! 1).isConstOf ``Bool.false && c.getArg! 2 == i then
        if let some (n + 1) ← bvLit? (c.getArg! 3) then return some (f, i, n + 1)
    return none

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
  -- a fact as a part of a conjunction
  let clause (φ : Expr) : MetaM String := do
    let t ← text φ
    return if φ.isForall || [``Or, ``Iff, ``Exists].any φ.isAppOf then s!"({t})" else t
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
  let some (index, idx, n) ← indexOf? structName s p.run
    | if claims then
        throwError "no local counts the items: a repeating iteration raises none by 1 below a literal bound"
      else return none
  if p.rules.isEmpty then return none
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
  let mut names := #[]
  for x in xs do
    let n := (← x.fvarId!.getDecl).userName
    if n.hasMacroScopes || reserved n || [`i, `h].contains n then throwError "a parameter named {n}"
    names := names.push n
  -- the variables of the contracts that the calls leave open
  Offer.withVars (p.rules.flatMap (·.2)).toList (names ++ #[`s, `s0, `r, `i, `h]) fun vars => do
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
  if !ghosts.isEmpty && n > maxGhosts then
    throwError "a parameter for each of {n} items (at most {maxGhosts} are written out)"
  -- the item assertions, over the index `i` with its bound `h`
  let fixed (e : Expr) : Bool := !e.hasExprMVar && !e.containsFVar s.fvarId!
  let reads ← itemsOf p.run idx fixed
  if let some it := reads.find? (·.len < n) then throwError "`{← text it.v}` has fewer items than the loop counts"
  let w := (← whnfR (← inferType idx)).appArg!
  let vecNames ← ghosts.mapM fun v => return (← v.fvarId!.getUserName).appendAfter "s"
  let vecTy (v : Expr) : MetaM Expr := do mkAppM ``Vector #[← inferType v, mkNatLit n]
  -- (`names`: the item names its bound itself, `inBounds`; else the bound is its argument)
  let itemText (as fs : Array Expr) (names : Bool) : MetaM String :=
    withLocalDeclD `i (.const ``Nat []) fun i => do
    withLocalDeclD `h (← mkAppM ``LT.lt #[i, mkNatLit n]) fun h => do
    withLocalDeclsDND (← (ghosts.zip vecNames).mapM fun (v, n) => return (n, ← vecTy v)) fun vecs => do
      let at_ (v : Expr) (len : Nat) : MetaM Expr := do
        let hl ← if len == n then pure h else do
          mkAppM ``Nat.lt_of_lt_of_le #[h, ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit n, mkNatLit len])]
        itemVal v i hl
      let vals ← reads.mapM fun it => return (it.x, ← at_ it.v it.len)
      let gs ← (ghosts.zip vecs).mapM fun (v, vec) => return (v, ← ghostVal vec i)
      let num := mkApp2 (.const ``BitVec.toNat []) w idx
      let put (e : Expr) : MetaM Expr := do
        let e := e.replace fun x =>
          if x == num then some i else if x == idx then some (mkApp2 (.const ``BitVec.ofNat []) w i)
          else (vals.find? (·.1 == x)).map (·.2) <|> (gs.find? (·.1 == x)).map (·.2)
        if let some m := e.find? (·.isMVar) then
          let some (_, c) := p.run.cmds.find? fun (x, _) => mentions m x
            | throwError "a contract names a value that the iteration computes: `{← text e}`"
          throwError "a contract names what `{← text c.getAppFn}` returns, which is no item of a vector"
        if e.containsFVar s.fvarId! then throwError "a contract names another local than the index `{index}`: `{← text e}`"
        return e
      let as ← as.mapM put
      let fs ← fs.mapM put
      let used := as ++ fs
      let exs ← (p.exs ++ rest).filterMapM fun y => do
        unless within used y do return none
        return some s!"FAssn.ex fun {← y.fvarId!.getUserName} : {← text (← put (← inferType y))} =>\n  "
      let facts ← fs.mapM clause
      let atoms := (if fs.isEmpty then #[] else #[s!"⟪{" ∧ ".intercalate facts.toList}⟫"]) ++ (← as.mapM text)
      let t := String.join exs.toList ++ if atoms.isEmpty then "FAssn.emp" else " ⋆ ".intercalate atoms.toList
      return if names && used.any (mentions h ·) then s!"inBounds {n} i fun h =>\n  {t}" else t
  -- the text
  let mut binders := ""
  let mut tbinders := ""
  let mut args := ""
  let mut bodyArgs := ""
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
    if xs.contains x then bodyArgs := bodyArgs ++ s!"{decl.userName} "
    if itemVars.contains x then
      itemBinders := itemBinders ++ b
      itemArgs := itemArgs ++ s!"{decl.userName} "
  for (v, vec) in ghosts.zip vecNames do
    let ty ← text (← norm (← inferType v))
    let each := (List.range n).map fun k => s!"{(vec.toString.dropEnd 1).toString}{k}"
    let b := s!"({" ".intercalate each} : {ty}) "
    binders := binders ++ b
    tbinders := tbinders ++ b
    args := args ++ " ".intercalate each ++ " "
    itemBinders := itemBinders ++ s!"({vec} : Vector {paren ty} {n}) "
    itemArgs := itemArgs ++ s!"#v[{", ".intercalate each}] "
  let hypText := String.join (← hyps.mapM fun (v, ty) => return s!"({← v.fvarId!.getUserName} : {← text ty}) ").toList
  let loc ← text σ
  let run := s!"@_root_.{body} {bodyArgs}"
  let name := relName ns body
  let q (n : String) := s!"_root_.{ns}.{n}"
  let fields := getStructureFields (← getEnv) structName
  let field (e : Expr) (f : Name) : MetaM Expr := norm (mkApp (.const (structName ++ f) []) e)
  let pinned ← fields.filterM fun f =>
    return (← field p.run.locals f) == (← field s f) && (← exits.allM fun r => return (← field r.locals f) == (← field s f))
  let changed := fields.filter fun f => f != index && !pinned.contains f
  let plain := if runs.any (·.tick) then #["plain"] else #[]
  let frameText ← frame.mapM text
  let frameText := frameText ++ plain.filter (!frameText.contains ·)
  let itemFn (f : String) := if itemArgs.isEmpty then s!"{name}.{f}" else s!"({name}.{f} {itemArgs.trimAscii})"
  let sep (as : Array String) := " ⋆\n    ".intercalate as.toList
  let hiddenText ← hidden.mapM fun v => return s!"FAssn.ex fun {← v.fvarId!.getUserName} : {← text (← inferType v)} =>\n  "
  let given := (← eqs.mapM fun (x, v) => return s!"{← text x} = {← text v}") ++ (← facts.mapM clause)
  let pins (at_ : String) := pinned.map fun f => s!"{at_}.{f} = s0.{f}"
  let conj (fs : Array String) := s!"⟪{" ∧\n      ".intercalate fs.toList}⟫"
  let inv := String.join hiddenText.toList ++ sep (#[conj (given ++ #[s!"s.{index}.toNat ≤ {n}"] ++ pins "s"),
    s!"swept {itemFn "after"} {itemFn "before"} s.{index}.toNat"] ++ frameText)
  let post := sep (#[conj (#[s!"r.1 = {← text e.res}", s!"r.2.{index}.toNat = {n}"] ++ pins "r.2"),
    s!"sweptAll {itemFn "after"}"] ++ frameText)
  let unsaid := if changed.isEmpty then "" else
    s!"\nNothing is said of {", ".intercalate (changed.map (s!"`{·}`")).toList}, which an iteration changes."
  let handled := ", ".intercalate (p.rules.map fun (r, _) => s!"`{r.componentsRev.head!}`").toList
  let out := s!"/-- Item `i` of `{name}` before the loop handles it: what {handled} requires. -/\n\
    def {name}.before {itemBinders}(i : Nat) : FAssn :=\n  {← itemText before inBefore true}\n\n\
    /-- Item `i` of `{name}` once the loop has handled it: what {handled} leaves. -/\n\
    def {name}.after {itemBinders}(i : Nat) (h : i < {n}) : FAssn :=\n  {← itemText after #[] false}\n\n\
    /-- The invariant of `{name}`, a loop over {n} items: `{name}.after` of the ones below `{index}`,\n\
    `{name}.before` of the others. `s0` holds the locals at loop entry.{unsaid} -/\n\
    @[fsym_inv] def {name}.inv {binders}(s0 s : {loc}) : FAssn :=\n  {inv}\n\n\
    /-- The exit of `{name}`: every item handled. -/\n\
    @[fsym_inv] def {name}.post {binders}(s0 : {loc}) (r : {← text ε} × {loc}) : FAssn :=\n  {post}\n"
  let isFixed (e : Expr) : Bool := !varying e && !hidden.any (mentions · e)
  let total ← pure !conc <&&> p.rules.allM fun (rule, _) => do
    forallTelescope (← getConstInfo rule).type fun _ concl => return concl.isAppOf `Zig.FTotalTriple
  let triple := if conc then "CTriple" else if total then "FTotalTriple" else "FTriple"
  let bodyBinders := String.join (← xs.mapM fun x => do
    return s!"({← x.fvarId!.getUserName} : {← text (← inferType x)}) ").toList
  let out := if !total then out else s!"{out}\n/-- The measure of `{name}`: the items left. -/\n\
    @[fsym_inv] def {name}.meas {bodyBinders}(s : {loc}) : Nat :=\n  {n} - s.{index}.toNat\n"
  let less := if total then s!"⟪{q name}.meas {bodyArgs}r.2 < {q name}.meas {bodyArgs}s⟫ ⋆ " else ""
  let uses ← p.rules.mapM fun (rule, ms) => Offer.define.ruleUse text rule ms isFixed
  let residuals ← stepResiduals ns s!"{out}\n\
    set_option fsym.report true in\n\
    theorem {name}.step {tbinders}{hypText}(s0 s : {loc}) :\n    \
      {triple} ({q name}.inv {args}s0 s) (({run}).run s)\n      \
      (fun r => if {q (relName ns again)} r.1 then {less}{q name}.inv {args}s0 r.2 else {q name}.post {args}s0 r) := by\n  \
      unfold {q name} {q name}.inv {q name}.post{if total then s!" {q name}.meas" else ""}\n  fsym [{", ".intercalate uses.toList}]\n"
  if let some r := residuals[0]? then
    let part (k f : String) := ((r.getObjValD k).getObjValAs? String f).toOption.getD ""
    throwError "the contracts do not make the sweep invariant: `{part "goal" "text"}` ({part "origin" "reason"})"
  return some { family := "sweep", text := out, pruned := #[],
                credits := Json.mkObj [("none", "the contracts of the calls state no count of steps")],
                imports := #[`ZigLean.Sep.Inv.Swept] }

end Swept

/-- The sweep (`Air2Lean/InvGenSwept.lean`): a loop that counts over items and handles each by calls and
inner loops with given contracts. -/
def sweptFamily : Family := fun ns body again contracts => do
  let some (.defnInfo d) := (← getEnv).find? body | return none
  let used := contracts.filter fun (f, rule) => f != rule && (d.value.find? (·.isConstOf f)).isSome
  if used.isEmpty then return none
  -- (an inner loop by its contract is no other family's)
  let inner := (← loopApps d.value).any fun (b, _) => used.any (·.1 == b)
  lambdaTelescope (nameInsts 0 d.value) fun xs code => Swept.define ns body again xs code used inner

end Air2Lean.InvGen
