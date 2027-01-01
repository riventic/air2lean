import Air2Lean.InvGenRetry

/-!
# The counted statement of the invariant generator (P09, docs/invariant-synthesis.md)

A loop of the family counts a local `i` up to a bound `n` and does one thing per iteration that only a contract
describes: a call through a pointer, a step on an abstract state. What `i` iterations did is what the **function that runs
the loop** promises for the bound `i`. So the family reads the invariant off the statement of the function
(`--contract`, a definition `params → Prop` that says a triple about the function; it need not be proved):

* the function is run after the loop for each exit of the loop, which gives the value that it returns there;
* the invariant is the statement's postcondition at the value for the exit of the loop's test, with the count in the
  place of the bound. Where a hypothesis says that the bound is the length of a list of the statement, the list's first
  `i` items stand for the list. An assertion that the precondition has too, word for word, is a frame and stays as it is;
* the exit post is the postcondition at the value returned, for each exit;
* the measure is `n - i`;
* a postcondition that gives the number of iterations (the function returns `i`, and `r = N` is a fact of it) bounds the
  count: `i ≤ N` stands for the fact, and `i` for `N` in the rest.

**A statement that counts its steps** (credits `T` in the precondition and no plain mode, receipts `T` in the
postcondition) gets the definitions of the credit mode: the exact count `N - i` of the iterations left, one credit each
and one for the last run of the body, is the loop rule's (`FLogic.loop_exact`). Where an iteration costs more (`T` is
not `N + 1`), the invariant holds the rest: the credits that the function needs from the state after `i` iterations, the
statement's `T` for the state that the postcondition gives at the count and the part of the bound (the list without its first
`i` items) that is left, and the receipts of what is spent.

The generator names no function, relation or contract. What makes the postcondition at the count an invariant are laws of
the statement's relations, pure lemmas of the library or the specification (`@[fsym]`): it holds of no iteration, of
one more, and what an exit from it gives. The generator's check is the walk of the whole function against the statement, with
the rules of the calls (`--contract`), as in the retry loop (`Air2Lean/InvGenRetry.lean`).
-/

open Lean Meta

namespace Air2Lean.InvGen

namespace Count

open Offer (Run norm mentions)

/-- The value of the field `f` of the locals `l`. -/
def field (structName : Name) (l : Expr) (f : Name) : MetaM Expr := norm (mkApp (.const (structName ++ f) []) l)

/-- The local that every repeating path `rep` counts up by 1 after a test that it is below a bound that no
iteration changes, and the bound (over the body's parameters). `s`: the locals at the iteration's start. -/
def counted? (structName : Name) (s : Expr) (rep : Array Run) : MetaM (Option (Name × Expr)) := do
  if rep.isEmpty then return none
  for f in getStructureFields (← getEnv) structName do
    let i ← field structName s f
    let some w := bitVecWidth? (← whnfR (← inferType i)) | continue
    let one := mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit w) (mkRawNatLit 1)
    let ups ← rep.allM fun r => do
      let v ← field structName r.locals f
      let some (_, `Zig.add, a, b) := r.ops.find? (·.1 == v) | return false
      return a == i && !b.hasExprMVar && !b.hasFVar && (← isDefEq b one)
    unless ups do continue
    let bounds := rep.map fun r => r.conds.findSome? fun (t, o) =>
      if o && t.isAppOfArity `Zig.lt 4 && (t.getArg! 1).isConstOf ``Bool.false && t.getArg! 2 == i &&
        !mentions s (t.getArg! 3) && !(t.getArg! 3).hasExprMVar then some (t.getArg! 3) else none
    if let some (some n) := bounds[0]? then
      if bounds.all (· == some n) then return some (f, n)
  return none

/-- What the function `code` returns after its loop `body`: for each exit that does not fail, the exit, the locals there and
the value (`none`: it returns nothing). The function may do nothing else after the loop. -/
def returns (body : Name) (code : Expr) : MetaM (Array (Expr × Expr × Option Expr)) := do
  let some run := code.find? fun e => e.isApp && e.getAppFn.isConstOf ``StateT.run' && e.getAppNumArgs == 6 &&
      (e.find? (·.isConstOf body)).isSome
    | throwError "a function that does not run the loop over its locals"
  let (prog, init) := (run.getArg! 4, run.getArg! 5)
  let before ← Offer.steps #[] prog { locals := init, anyCmd := true, stop? := some body }
  let some start := before.find? (·.entry?.isSome) | throwError "a function that does not reach the loop"
  let runs ← Offer.steps #[] prog { locals := init, anyCmd := true, loops := true }
  runs.filterMapM fun r => do
    let some k := r.cmds.findIdx? fun (_, c) => (c.find? (·.isConstOf body)).isSome | return none
    let x := r.cmds[k]!.1
    unless x.isAppOfArity ``Prod.mk 4 do throwError "a loop whose result is not read"
    let some c ← isConstructorApp? r.res | throwError "a function that returns a computed exit after the loop"
    unless c.name.componentsRev.head! == `ret do return none
    if r.cmds.size > k + 1 || r.stores.size > start.stores.size || r.ops.size > start.ops.size then
      throwError "a function that does more after the loop than return"
    return some (x.getArg! 2, x.getArg! 3, if c.numFields == 0 then none else some r.res.appArg!)

/-- `e` with the definitions and matches reduced that a known constructor decides (`outcome .capped`). -/
def reduceKnown (e : Expr) : MetaM Expr := do
  Core.transform (← norm (← whnfR e)) (post := fun e => do
    unless e.isApp && !e.hasLooseBVars && e.getAppArgs.any (fun a => a.isConst) do return .done e
    let e' ← whnfR e
    if e' != e && (← isConstructorApp? e').isSome then return .done e' else return .done e)

/-- The count of the first atom of `atoms` that is an application of `head`. -/
def countOf? (head : Name) (atoms : Array Expr) : Option Expr :=
  (atoms.find? (·.isAppOfArity head 1)).map (·.appArg!)

/-- What the variables of the assertions `pre` became in the assertions `now`: the arguments of an atom of `pre` that
are variables and differ in an atom of `now` that agrees with it else. -/
def changed (pre now : Array Expr) : Array (Expr × Expr) := Id.run do
  let mut out := #[]
  for a in pre do
    for b in now do
      unless a.getAppFn == b.getAppFn && a.getAppNumArgs == b.getAppNumArgs do continue
      let diff := (a.getAppArgs.zip b.getAppArgs).filter fun (x, y) => x != y
      if diff.all (·.1.isFVar) then out := out ++ diff.filter fun (x, _) => !out.any (·.1 == x)
  return out

/-- A loop that counts, read in the function that runs it. -/
structure Loop where
  /-- The parameters of the loop's body, and the arguments that the function passes for them. -/
  xs : Array Expr
  args : Array Expr
  /-- The locals' type and the exits' type. -/
  σ : Expr
  ε : Expr
  /-- The locals at the start of an iteration. -/
  s : Expr
  index : Name
  /-- The count, a term of `s`, and its bound, a term of `xs`. -/
  i : Expr
  bound : Expr
  starts : Array (Name × Retry.Start)
  /-- What the function returns after the loop (`returns`). -/
  rets : Array (Expr × Expr × Option Expr)
  /-- The locals and the value that it returns at the exit of the loop's test. -/
  last : Expr × Option Expr
  /-- The number of paths of an iteration after which the function returns. -/
  exits : Nat

/-- `k` with the loop `body`, which the function call `cmd` runs; `none`: the loop counts nothing. `vars`: the variables of
the statement about the call. -/
def withLoop {α : Type} (ns body again : Name) (vars : Array Expr) (cmd : Expr) (k : Loop → MetaM α) :
    MetaM (Option α) := do
  let some F := cmd.getAppFn.constName? | throwError "a statement whose command is not a call"
  let some bodyCode ← codeOf? body | throwError "a loop body `{body}` without code"
  let some code ← codeOf? F | throwError "a function `{F}` without code"
  lambdaTelescope (nameInsts 0 bodyCode) fun xs bcode => Retry.withFresh vars do
  let ty ← inferType bcode
  let (σ, ε) ←
    if ty.isAppOfArity `Zig.MM 2 then pure (ty.getArg! 0, ty.getArg! 1)
    else if ty.isAppOfArity `Zig.CM 3 then pure (ty.getArg! 1, ty.getArg! 2)
    else throwError "not a loop body of `Zig.MM` or `Zig.CM`"
  let some structName := σ.constName? | throwError "locals that are not a structure"
  let fields := getStructureFields (← getEnv) structName
  withLocalDeclD `s σ fun s => do
  let runs ← Offer.steps #[] bcode { locals := s, anyCmd := true, loops := true }
  let rep ← runs.filterM fun r => return (← whnf (mkApp (.const again []) r.res)).isConstOf ``Bool.true
  let some (index, bound) ← counted? structName s rep | return none
  let i ← field structName s index
  if (← groupOf? body).isSome then throwError "a counted loop that is run through the recursion of a group of functions"
  let assigned ← Retry.assigned body (getStructureCtor (← getEnv) structName).name fields structName
  let (args, starts) ← Retry.entry body (code.beta cmd.getAppArgs) fields assigned structName
  unless args.size == xs.size do throwError "a partly applied loop body"
  for x in xs do
    let n ← x.fvarId!.getUserName
    if n.hasMacroScopes || reserved n then throwError "a parameter named {n}"
  match starts.find? (·.1 == index) with
  | some (_, .value v) =>
    unless ← isDefEq v (← mkAppM ``BitVec.ofNat #[(← inferType v).appArg!, mkRawNatLit 0]) do
      throwError "the count `{index}` starts at `{← Retry.showTyped ns v}`, not at 0"
  | _ => throwError "the count `{index}` does not start at a known value"
  -- the value at the exit of the loop's test
  let rets ← returns body (code.beta cmd.getAppArgs)
  let i? (t : Expr) (o : Bool) := !o && t.isAppOfArity `Zig.lt 4 && t.getArg! 2 == i && t.getArg! 3 == bound
  let ends := runs.filter fun r => r.conds.size == 1 && r.conds.all fun (t, o) => i? t o
  let #[last] := ends | throwError "a count that is not tested before all else"
  let value (e : Expr) : Option (Expr × Option Expr) :=
    (rets.find? fun r => r.1.getAppFn == e.getAppFn).map (·.2)
  let some last := value last.res | throwError "the function does not return after the last iteration"
  let exits := (runs.filter fun r => (value r.res).isSome).size
  some <$> k { xs, args, σ, ε, s, index, i, bound, starts, rets, last, exits }

/-- The postcondition `Q` at the value `v?` of an exit after which the locals `l` are `at'`. -/
def atExit (Q : Expr) (v? : Option Expr) (l at' : Expr) : MetaM Expr := do
  let v := (v?.getD (.const ``Unit.unit [])).replace fun x => if x == l then some at' else none
  if v.hasExprMVar then throwError "the function returns a value that it computes after the loop"
  reduceKnown (.app Q (← norm v))

/-- A statement's terms at the count of a loop. -/
structure AtCount where
  /-- The bound, a term of the statement's variables; the count and the bound as natural numbers. -/
  n : Expr
  iN : Expr
  nN : Expr
  /-- What stands for a term at the count: the count for the bound, and for a list whose length it is its first items. -/
  prefixes : Array (Expr × Expr)
  /-- The statement's variables that are parameters of the loop's body, with these, and the other parameters, each with
  its argument. -/
  mapped : Array (Expr × Expr)
  given : Array (Expr × Expr)

/-- A term of the statement with the count for the bound, and for the number of iterations `ended?` that the statement
gives. -/
def AtCount.sub (A : AtCount) (e : Expr) (ended? : Option Expr := none) : Expr := e.replace fun x => do
  if some x == ended? then return A.iN
  -- (the first `i` items of the first `i` items are these)
  if x.isAppOfArity ``List.take 3 && (x.getArg! 1 == A.iN || some (x.getArg! 1) == ended?) then
    if let some (_, ys) := A.prefixes.find? (·.1 == x.appArg!) then return ys
  (A.prefixes.find? (·.1 == x)).map (·.2)

/-- The terms of a statement with the hypotheses `props` at the count of the loop `L`. -/
def Loop.atCount (L : Loop) (props : Array Expr) : MetaM AtCount := do
  let { xs, args, i, bound, .. } := L
  -- The bound, over the statement's variables, and the lists whose length it is.
  let n ← norm (bound.replaceFVars xs args)
  let toNat (e : Expr) : MetaM Expr := mkAppM ``BitVec.toNat #[e]
  let (iN, nN) := (← toNat i, ← toNat n)
  let mut prefixes : Array (Expr × Expr) := #[(n, i)]
  for q in props do
    let some (_, a, b) := (← inferType q).eq? | continue
    for (a, b) in [(a, b), (b, a)] do
      if a == nN && b.isAppOfArity ``List.length 2 && b.appArg!.isFVar then
        prefixes := prefixes.push (b.appArg!, ← mkAppM ``List.take #[iN, b.appArg!])
  -- the statement's variables over the loop's parameters
  let mut mapped : Array (Expr × Expr) := #[]
  let mut given : Array (Expr × Expr) := #[]
  for x in xs, a in args do
    if a.isFVar && !mapped.any (·.1 == a) then mapped := mapped.push (a, x) else given := given.push (x, a)
  return { n, iN, nN, prefixes, mapped, given }

/-- The definitions of the loop `body` with the exit test `again`, which the function `F` that the statement `rule` is
about runs, checked; `none`: the loop counts nothing. `rules`: the contracts of the functions that are called. -/
def define (ns body again rule F : Name) (rules : Array Name) : MetaM (Option LoopOut) := do
  let text := Retry.showTyped ns
  let name := relName ns body
  Option.join <$> withStatement rule fun ps qs concl => do
  let some (P, cmd, Q) := tripleParts? concl | throwError "a statement `{rule}` that is not a triple"
  let triple ← tripleHead text concl
  let (P, cmd, Q) := (← norm P, ← norm cmd, ← norm Q)
  withLoop ns body again (ps ++ qs) cmd fun L => do
  let { xs, σ, ε, s, index, starts, rets, last, exits, .. } := L
  let (l, v?) := last
  let unit := Expr.const ``Unit.unit []
  let vars := ps ++ qs
  let props ← vars.filterM fun v => do isProp (← inferType v)
  let vars := vars.filter (!props.contains ·)
  let A ← L.atCount props
  let { n, iN, nN, prefixes, mapped, given } := A
  let names ← (xs ++ vars).mapM (·.fvarId!.getUserName)
  let Qn ← atExit Q v? l s
  -- the number of iterations that the postcondition gives, if the function returns the count
  let ended? ← Retry.openConn names Qn #[] #[] #[] fun facts _ ys => return (facts.flatMap Offer.conjuncts).findSome? fun f => do
    let (_, a, b) ← f.eq?
    let e ← if a == iN then some b else if b == iN then some a else none
    if e == nN || mentions s e || ys.any (mentions · e) then none else some e
  let fact (e : Expr) : MetaM String := do
    text (← norm (e.replaceFVars (mapped.map (·.1)) (mapped.map (·.2))))
  -- (an operand of a connective: in parentheses if it is one that binds less)
  let operand (e : Expr) : MetaM String := do
    let loose := e.isForall || #[``Or, ``Iff, ``Exists, ``ite, ``dite].any e.isAppOf || (← matchMatcherApp? e).isSome
    let t ← fact e
    return if loose then s!"({t})" else t
  let frame ← Retry.openAll names false [P] #[] #[] #[] fun _ as _ _ => pure as
  -- the credits `T` of a statement that counts its steps (`fsym`'s `loopModeOf`), and the exact number of iterations
  let credits? := if frame.any fun a => a.isConstOf `Zig.plain || a.isConstOf `Zig.unmetered then none
    else countOf? `Zig.credits frame
  let some ended := ended? <|> (if exits == 1 then some nN else none) <|>
      (if credits?.isNone then some nN else none)
    | throwError "the statement `{rule}` counts its steps and does not say how many iterations run: the loop has another exit"
  let succ (e : Expr) : MetaM Expr := mkAppM ``HAdd.hAdd #[e, mkNatLit 1]
  -- (what the iterations cost beyond a credit each)
  let more? ← match credits? with
    | some t => pure (if ← isDefEq t (← succ ended) then none else some t)
    | none => pure none
  -- the assertion `e` as text, with its connectives written out and the facts `more`, its lines indented by `ind`;
  -- the credits and the receipts of a counted statement are the loop rule's, and what `rest` adds to the atoms
  let assertion (e : Expr) (more : Array String) (ind : String) (f : Expr → Expr := id)
      (rest : Array Expr → MetaM (Array Expr × Array Expr) := fun _ => pure (#[], #[])) : MetaM String :=
    Retry.openConn names e #[] #[] #[] fun facts atoms ys => do
      let facts := facts.flatMap Offer.conjuncts
      let atoms := if credits?.isNone then atoms else atoms.filter fun a =>
        !(a.isAppOfArity `Zig.credits 1 || a.isAppOfArity `Zig.spent 1)
      let (restFacts, restAtoms) ← rest (atoms.map f)
      let more := more ++ (← restFacts.mapM operand)
      let exs ← ys.mapM fun y => return s!"FAssn.ex fun {← y.fvarId!.getUserName} : {← fact (← inferType y)} =>\n{ind}"
      let facts := more ++ (← facts.mapM (operand <| f ·))
      let facts := if facts.isEmpty then #[] else #[s!"⟪{s!" ∧\n{ind}    ".intercalate facts.toList}⟫"]
      return String.join exs.toList ++ s!" ⋆\n{ind}  ".intercalate (facts ++ (← atoms.mapM (operand <| f ·)) ++ (← restAtoms.mapM operand)).toList
  let atMost (a : Expr) : Option Expr := do
    let (_, x, y) ← a.eq?
    let e ← ended?
    guard ((x == iN && y == e) || (x == e && y == iN))
    return mkApp4 (mkConst ``LE.le [0]) (mkConst ``Nat) (mkConst ``instLENat) iN e
  let atCount (a : Expr) : Expr := if frame.contains a then a else (atMost a).getD (A.sub a ended?)
  let uses ← Retry.openConn names Qn #[] #[] #[] fun facts atoms _ => do
    let facts := facts.flatMap Offer.conjuncts
    if (facts ++ atoms).all fun a => atCount a == a then
      throwError "the postcondition of `{rule}` does not depend on the number of iterations `{← text n}`"
    return (facts ++ atoms).map atCount
  -- The variables that the definitions name are parameters, with what their types name.
  let rest := vars.filter fun v => !mapped.any (·.1 == v)
  let used (e : Expr) (v : Expr) : Bool := e.containsFVar v.fvarId!
  let mut ghosts := rest.filter fun v => (uses ++ given.map (·.2) ++ credits?.toArray).push Q |>.any (used · v)
  for v in vars.reverse do
    for g in ghosts do
      if used (← inferType g) v && rest.contains v && !ghosts.contains v then ghosts := ghosts.push v
  ghosts := rest.filter ghosts.contains
  let mut binders := ""
  for v in xs ++ ghosts do
    binders := binders ++ s!"({← v.fvarId!.getUserName} : {← fact (← inferType v)}) "
  let givenFacts ← given.mapM fun (x, a) => return s!"{← x.fvarId!.getUserName} = {← fact a}"
  -- What the counted loop rule does not add: the credits that the function needs from the state after `i` iterations
  -- (`left`) but for one each, and the receipts of what is spent beyond one each.
  let receipts ← Retry.openConn names Qn #[] #[] #[] fun _ atoms _ => return countOf? `Zig.spent atoms
  if let (some t, some u) := (credits?, receipts) then
    unless t == u do throwError "the receipts of the statement `{rule}` are not its credits"
  let nat (f : Name) (a b : Expr) : MetaM Expr := mkAppM f #[a, b]
  let atom (head : Name) (e : Expr) : Expr := .app (.const head []) e
  withLocalDeclD `n (mkConst ``Nat) fun runsLeft => do
  let restAtCount (now : Array Expr) : MetaM (Array Expr × Array Expr) := do
    let some t := more? | return (#[], #[])
    let became := changed frame now
    let boundLeft ← nat ``HSub.hSub nN iN
    let lists ← (prefixes.extract 1 prefixes.size).mapM fun (ys, _) => return (ys, ← mkAppM ``List.drop #[iN, ys])
    let left := t.replace fun x =>
      if x == nN then some boundLeft else ((lists ++ became).find? (·.1 == x)).map (·.2)
    let credits := atom `Zig.credits (← nat ``HSub.hSub left (← succ runsLeft))
    if receipts.isNone then return (#[], #[credits])
    let spent := atom `Zig.spent (← nat ``HSub.hSub (← nat ``HSub.hSub t left) iN)
    return (#[← nat ``LE.le (← nat ``HAdd.hAdd iN left) t], #[credits, spent])
  let restAtExit (_ : Array Expr) : MetaM (Array Expr × Array Expr) := do
    let some t := more? | return (#[], #[])
    if receipts.isNone then return (#[], #[])
    return (#[← nat ``LE.le (← succ ended) t], #[atom `Zig.spent (← nat ``HSub.hSub t (← succ ended))])
  let count ← fact (← nat ``HSub.hSub ended iN)
  let pinned := starts.filterMap fun | (f, .pinned _) => some s!"s.{f} = s0.{f}" | _ => none
  let limit ← fact (← mkAppM ``LE.le #[iN, nN])
  let loc ← text σ
  let postText ← withLocalDeclD `r (← mkAppM ``Prod #[ε, σ]) fun r => do
    let ret := ε.getAppFn.constName! ++ `ret
    let some (.ctorInfo c) := (← getEnv).find? ret | throwError "a function without a return exit"
    let mut arms := #[]
    if c.numFields == 0 then arms := arms.push s!"| .ret =>\n    {← assertion (← reduceKnown (.app Q unit)) #[] "    " id restAtExit}"
    else
      arms := arms.push (← withLocalDeclD `v c.type.bindingDomain! fun v => do
        return s!"| .ret v =>\n    {← assertion (← norm (.app Q v)) #[] "    " id restAtExit}")
    let mut seen := #[ret]
    for (e, l, v?) in rets do
      let some c ← isConstructorApp? e | throwError "an exit that no test decides"
      if c.name == ret then continue
      if seen.contains c.name then throwError "a function that branches after the loop"
      seen := seen.push c.name
      unless c.numFields == 0 do throwError "an exit `{c.name}` with a value"
      arms := arms.push s!"| .{c.name.componentsRev.head!} =>\n    \
        {← assertion (← atExit Q v? l (← mkAppM ``Prod.snd #[r])) #[] "    " id restAtExit}"
    return s!"match r.1 with\n  {"\n  ".intercalate arms.toList}\n  | _ => ⟪False⟫"
  let counted := if credits?.isSome then #[s!"n = {count}"] else #[]
  let inv ← assertion Qn (#[limit] ++ counted ++ givenFacts ++ pinned) "  " atCount restAtCount
  -- (the credit mode: the exact count is the invariant's last parameter, and there is no measure)
  let (part, last, how) := if credits?.isSome then
      (s!"{name}.credits", " (n : Nat)", s!", with `n` iterations left{if more?.isSome then "\nand the credits and receipts beyond one for each" else ""}")
    else (name, "", "")
  let meas ← if credits?.isSome then pure "" else
    pure s!"/-- The iterations of `{name}` that are left. -/\n\
      @[fsym_inv] def {name}.meas {binders}(s : {loc}) : Nat :=\n  {← fact (← mkAppM ``HSub.hSub #[nN, iN])}\n\n"
  let defs := s!"/-- The invariant of `{name}`, a loop that counts `{index}`: the postcondition of `{relName ns rule}`\n\
    for as many iterations as are done{how}. -/\n\
    @[fsym_inv] def {part}.inv {binders}(s0 s : {loc}){last} : FAssn :=\n  {inv}\n\n\
    {meas}\
    /-- The exits of `{name}`: the postcondition of `{relName ns rule}` at the value that the function returns. -/\n\
    @[fsym_inv] def {part}.post {binders}(s0 : {loc}) (r : {← text ε} × {loc}) : FAssn :=\n  {postText}\n"
  let use := if rules.isEmpty then "" else s!" [{", ".intercalate (rules.map (s!"@{·}")).toList}]"
  let residuals ← stepResiduals ns s!"{defs}\nset_option fsym.report true in\n\
    theorem {name}.run {← Retry.stmtBinders text (ps ++ qs) props}:\n    \
    {triple} ({← text P}) ({← text cmd}) ({← text Q}) := by\n  \
    unfold _root_.{ns}.{relName ns F}\n  fsym{use}\n"
  if let some r := residuals[0]? then
    let part (k f : String) := ((r.getObjValD k).getObjValAs? String f).toOption.getD ""
    throwError "the walk of `{relName ns F}` with the postcondition of `{rule}` at the count leaves \
      `{part "goal" "text"}` ({part "origin" "reason"})"
  return { family := "count", text := defs, imports := #[], pruned := #[]
           credits := if credits?.isSome then Json.mkObj [("count", Json.str count)]
             else Json.mkObj [("none", "the statement counts no steps")] }

end Count

/-- The counted statement (`Air2Lean/InvGenCount.lean`): a loop that counts, run by a function with a given statement. -/
def countFamily : Family := fun ns body again contracts => do
  let some (rule, F) ← Retry.statementOf? body contracts | return none
  Count.define ns body again rule F (← Retry.rulesFor body F contracts)

end Air2Lean.InvGen
