import Air2Lean.InvGenOffer

/-!
# The consuming walk of the invariant generator (P09, docs/invariant-synthesis.md)

A loop of the family walks a linked list with a cursor, and each iteration that goes on gives its node
away by a call. The specification gives two things (`--contract`):

* the node's assertion, a definition `params → Ptr → V → Option Ptr → FAssn`;
* the call's contract, a triple whose precondition is one such node next to a **frame**, and whose
  postcondition is the frame next to what is **left of the node** (often nothing).

The generator reads the frame and what is left off the contract. The call is a function of the module,
or an indirect call: the contract is then about the call through the module's table (`Table.callOr`,
`CVTable.dispatch`), and the frame owns the vtable that the loop loads the function pointer from.

What the contract says of the loop's parameters is read off the two calls (`equate`): where the loop
passes a part of a parameter and the contract names a term (the child's context pointer), the invariant
says that the parameter is the structure with that term there; its other fields are parameters of the
invariant. A value that the loop loads from a parameter's memory is handled likewise: the invariant owns
its bytes with their labels, so that a client gets back what it had.

The invariant owns the nodes left, `zs`. If the contract leaves nothing of a node, `zs` is a suffix of the
list `xs`, and everything that a client wants to know of `zs` (a bound on a sum over it) follows from
that; otherwise the nodes passed, `ys`, stand next to them as what is left of each.

A loop may also exit at a node, before or after the call: the exit post then has the node, and the nodes
after it, for that exit (`match r.1 with`). If every iteration that goes on has seen that the next pointer
is not null, then a null cursor means that the list was empty, and the invariant says so.
-/

open Lean Meta

namespace Air2Lean.InvGen

namespace Consume

open Offer (Run norm show')

/-- `show'`, with the types of the numerals if one is no `Nat`: nothing else in a contract's assertion need fix
them (`pts p 4 0`). -/
def text (ns : Name) (e : Expr) : MetaM String :=
  let typed := (e.find? fun e => e.isAppOfArity ``OfNat.ofNat 3 && !(e.getArg! 0).isConstOf ``Nat).isSome
  withOptions (if typed then (·.setBool `pp.numericTypes true) else id) (show' ns e)

/-- The largest number of paths of an iteration that the family reads. -/
def maxPaths : Nat := 64

/-! ## The contract -/

/-- The contract of the call that takes a node, over the rule's variables. -/
structure Rule where
  name : Name
  vars : Array Expr
  cmd : Expr
  /-- The node's assertion without its last three arguments, and these three: the pointer (a term), the
  item and the next pointer (variables). -/
  node : Expr
  ptr : Expr
  item : Expr
  next : Expr
  /-- What the precondition owns besides the node. -/
  frame : Array Expr
  /-- What the postcondition owns besides the frame. -/
  left : Array Expr

/-- `e` mentions a variable of `vs`. -/
def names (vs : Array Expr) (e : Expr) : Bool := e.hasAnyFVar fun x => vs.any (·.fvarId! == x)

/-- The variables of `vs` that `es` mention. -/
def varsOf (vs es : Array Expr) : Array Expr := vs.filter fun v => es.any (·.containsFVar v.fvarId!)

/-- Reads the contract `rule` with the node assertion `node`; its parts are over local variables. -/
def readRule {α : Type} (node rule : Name) (k : Rule → MetaM α) : MetaM α := do
  forallTelescope (← getConstInfo rule).type fun vars concl => do
    let some (P, cmd, Q) := tripleParts? concl | throwError "a contract `{rule}` that is not a triple"
    let pre ← sepAtoms (← norm P)
    let (ms, _, _) ← forallMetaTelescope (← getConstInfo node).type
    if ms.size < 3 then throwError "a node assertion `{node}` without a pointer, an item and a next pointer"
    let mut frame := pre
    for a in ← sepAtoms (mkAppN (.const node []) ms) do
      let some i ← frame.findIdxM? fun b => return a.getAppFn == b.getAppFn && (← isDefEq a b)
        | throwError "the contract `{rule}` does not take a node `{node}`"
      frame := frame.eraseIdxIfInBounds i
    let ms ← ms.mapM instantiateMVars
    if ms.any (·.hasExprMVar) then throwError "the contract `{rule}` does not fix the node `{node}` that it takes"
    let n := ms.size - 3
    let (ptr, item, next) := (ms[n]!, ms[n + 1]!, ms[n + 2]!)
    unless item.isFVar && next.isFVar && item != next do
      throwError "the contract `{rule}` is not about every node: its item is `{item}`, its next pointer `{next}`"
    let own := varsOf vars #[ptr, item, next]
    for a in frame do
      if names own a then throwError "the contract `{rule}` takes `{← ppLine a}` next to the node, which changes with the node"
    let .lam _ rTy body _ ← whnfR Q | throwError "the contract `{rule}` without a postcondition of the call's result"
    let mut left ← withLocalDeclD `r rTy fun r => do
      let as ← sepAtoms (← norm (body.instantiate1 r))
      if as.any (·.containsFVar r.fvarId!) then throwError "the contract `{rule}` leaves something that depends on the call's result"
      return as.filter (!·.isAppOf `Zig.FAssn.emp)
    for a in frame do
      let some i ← left.findIdxM? fun b => return a.getAppFn == b.getAppFn && (← withReducible <| isDefEq a b)
        | throwError "the contract `{rule}` does not return `{← ppLine a}`"
      left := left.eraseIdxIfInBounds i
    k { name := rule, vars, cmd, node := mkAppN (.const node []) (ms.extract 0 n), ptr, item, next, frame, left }

/-- The arms of the table call `e` (`Table.callOr`, by definition a `callIndirect`): each function pointer
with its command. -/
partial def armsOf? (e : Expr) : MetaM (Option (Array (Expr × Expr))) := do
  let e ← whnfHeadPred e fun e => return !e.isAppOf `Zig.callIndirect
  unless e.isAppOfArity `Zig.callIndirect 5 do return none
  let rec go (l : Expr) (out : Array (Expr × Expr)) : MetaM (Option (Array (Expr × Expr))) := do
    let l ← whnf l
    if l.isAppOf ``List.nil then return some out
    unless l.isAppOfArity ``List.cons 3 do return none
    let a ← whnf (l.getArg! 1)
    unless a.isAppOfArity ``Prod.mk 4 do return none
    go (l.getArg! 2) (out.push (← norm (a.getArg! 2), ← norm (a.getArg! 3)))
  go (e.getArg! 3) #[]

/-- The function call under the lifts between the monads. -/
partial def unlift (e : Expr) : Expr :=
  let e := e.consumeMData
  if [``liftM, ``MonadLiftT.monadLift, `Zig.callM, `Zig.callMC, `Zig.callC, `Zig.callR, `Zig.callRC, `Zig.ConcM.liftMem].any
    e.isAppOf then unlift e.appArg! else e

/-- The arguments of the call `c` of an iteration with those of the contract's command, if it is the call
that the contract is about; and the function pointer that an indirect call tests. -/
def matchCall? (R : Rule) (c : Expr) : MetaM (Option (Array (Expr × Expr) × Option Expr)) := do
  let zip (a b : Expr) : Option (Array (Expr × Expr)) :=
    if a.getAppFn == b.getAppFn && a.getAppNumArgs == b.getAppNumArgs then some (a.getAppArgs.zip b.getAppArgs) else none
  match Offer.indirect? c with
  | none => return (zip R.cmd (unlift c)).map (·, none)
  | some (f, arms) =>
    let some arms' ← armsOf? R.cmd | return none
    unless arms.size == arms'.size && (arms.zip arms').all (fun ((a, _), (b, _)) => a == b) do return none
    let (some (_, x), some (_, y)) := (arms[0]?, arms'[0]?) | return none
    return (zip (unlift y) (unlift x)).map (·, some f)

/-! ## What the contract says of the loop's parameters -/

/-- The root and the fields of the projection `e` (`x.f.g`: `x` and `[f, g]`). -/
partial def pathOf (e : Expr) (fields : List Name := []) : MetaM (Expr × List Name) := do
  let .const f _ := e.getAppFn | return (e, fields)
  let some info ← getProjectionFnInfo? f | return (e, fields)
  if info.fromClass || e.getAppNumArgs != info.numParams + 1 then return (e, fields)
  pathOf e.appArg! (f.componentsRev.head! :: fields)

/-- The structure type `ty` with its fields' types, if it has no parameters. -/
def fieldsOf? (ty : Expr) : MetaM (Option (Array (Name × Expr))) := do
  let some n := (← whnfR ty).constName? | return none
  let env ← getEnv
  unless isStructure env n do return none
  withLocalDeclD `x ty fun x => do
    let fs ← (getStructureFields env n).mapM fun f => return (f, ← inferType (← mkProjection x f))
    return if fs.any fun (_, t) => t.containsFVar x.fvarId! then none else some fs

/-- What is known of the contract's variables and of the loop's values. -/
structure Known where
  /-- A variable of the contract and its value in the loop. -/
  solved : Array (Expr × Expr) := #[]
  /-- A value of the loop (its root and the fields to it) and the contract's term for it. -/
  eqs : Array (Expr × List Name × Expr) := #[]
  /-- A variable that only the contract's command and hypotheses name, and its value; none if it changes
  with the iterations or the calls. -/
  passed : Array (Expr × Option Expr) := #[]

/-- `e` with the solved variables. -/
def Known.apply (K : Known) (e : Expr) : Expr := e.replaceFVars (K.solved.map (·.1)) (K.solved.map (·.2))

/-- The variables of a contract: those that its frame and its node assertion name, which are parameters of the
invariant, and those that only its command and hypotheses name. The others are about one node. -/
structure Vars where
  shared : Array Expr
  passed : Array Expr
  own : Array Expr

/-- The contract's term `c` is the loop's value `b`: a variable of the contract is solved, a structure is
compared field by field, a term about one node says nothing, anything else is an equation. `fixed`: a value over
the loop's parameters; `cell`: one that the loop loads from their memory. -/
partial def equate (V : Vars) (fixed cell : Expr → Bool) (c b : Expr) (K : Known) : MetaM Known := do
  let c ← norm (K.apply c)
  if V.passed.contains c then
    let v ← if fixed b then
        match K.passed.find? (·.1 == c) with
        | some (_, some v) => return if ← withoutModifyingState (isDefEq v b) then K else { K with passed := K.passed.push (c, none) }
        | some (_, none) => return K
        | none => pure (some b)
      else pure none
    return { K with passed := K.passed.push (c, v) }
  if ← withoutModifyingState (isDefEq c b) then return K
  if V.shared.contains c && fixed b then
    return { K with solved := (K.solved.map fun (x, v) => (x, v.replaceFVar c b)).push (c, b)
                    eqs := K.eqs.map fun (r, fs, t) => (r, fs, t.replaceFVar c b) }
  if let some ctor ← isConstructorApp? c then
    if let some fs ← fieldsOf? (← inferType c) then
      let mut K := K
      for (f, _) in fs, x in c.getAppArgs.extract ctor.numParams c.getAppNumArgs do
        K ← equate V fixed cell x (← norm (← mkProjection b f)) K
      return K
  if names (V.passed ++ V.own) c then return K
  let (root, fields) ← pathOf b
  unless fixed root || cell root do throwError "the call is made with `{← ppLine b}`, where the contract has `{← ppLine c}`"
  return { K with eqs := K.eqs.push (root, fields, c) }

/-- With the values of the variables that every call agrees on. -/
def Known.withPassed (K : Known) : Known :=
  { K with solved := K.solved ++ K.passed.filterMap fun (x, v) =>
      if K.passed.any fun (y, w) => y == x && w.isNone then none else v.map (x, ·) }

/-- The text of the value of type `ty` whose fields `eqs` are known, and the other fields as new parameters
(name and type), called after `name`. -/
partial def valueText (text : Expr → MetaM String) (name : String) (ty : Expr) (eqs : Array (List Name × Expr)) :
    MetaM (String × Array (String × String)) := do
  if let some (_, c) := eqs.find? (·.1.isEmpty) then return (← text c, #[])
  if eqs.isEmpty then return (name, #[(name, ← text ty)])
  let some fs ← fieldsOf? ty | throwError "a value of the type {ty} of which only a part is known"
  let mut new := #[]
  let mut parts := #[]
  for (f, fTy) in fs do
    let (t, ps) ← valueText text s!"{name}_{f}" fTy (eqs.filterMap fun (p, c) => if p.head? == some f then some (p.tail, c) else none)
    new := new ++ ps
    parts := parts.push s!"{f} := {t}"
  return (s!"\{ {", ".intercalate parts.toList} }", new)

/-! ## The loop -/

/-- An exit of the loop, or its repetition. -/
structure Way where
  run : Run
  /-- The node that the path is at: the payload of the cursor; none at the end of the list. -/
  node? : Option Expr
  /-- The next pointer that the path loads from the node, and the outcome of a test of it (`true`: null). -/
  next? : Option Expr := none
  isNull? : Option Bool := none
  /-- The call by the contract, if the path makes it: the pairs of arguments and the tested pointer. -/
  call? : Option (Array (Expr × Expr) × Option Expr) := none

/-- Reads the path `r` at the cursor's value `cur`. -/
def wayOf (R : Rule) (cur : Expr) (r : Run) : MetaM Way := do
  let atNode := r.nullTest? cur == some false
  unless atNode do
    if (← r.cmds.findSomeM? fun (_, c) => matchCall? R c).isSome then
      throwError "a call by the contract `{R.name}` that is not at a node of the cursor"
    return { run := r, node? := none }
  let nodes := r.payloads cur
  let some node := nodes[0]? | return { run := r, node? := some (← Offer.unknown (.const `Zig.Ptr [])) }
  let nexts := r.cmds.filterMap fun (x, c) =>
    if c.isAppOf `Zig.load && nodes.any (Offer.mentions · c) && isOptPtr (c.getArg! 0) then some x else none
  let calls ← r.cmds.filterMapM fun (_, c) => matchCall? R c
  if calls.size > 1 then throwError "an iteration with two calls by the contract `{R.name}`"
  let next? := nexts.find? fun x => (r.nullTest? x).isSome || Offer.mentions x r.locals
  return { run := r, node? := some node, next?, isNull? := next?.bind r.nullTest?, call? := calls[0]? }

/-- What the repetition `w` adds to a word local: `new` is its value after the iteration and `old` before,
`V` the type of the list's items. -/
def incOf (V : Expr) (w : Way) (f : Name) (old new : Expr) : MetaM Acc := do
  let outside {α : Type} : MetaM α := throwError "a local `{f}` that does not go up by the item or a constant"
  let some (_, `Zig.add, a, b) := w.run.ops.find? (·.1 == new) | outside
  let t ← if a == old then pure b else if b == old then pure a else outside
  if let some k := natLit? t then
    if k == 0 then outside else return .count k
  let cmd? (t : Expr) := (w.run.cmds.find? (·.1 == t)).map (·.2)
  -- (the item, widened to the local)
  let wide? := (cmd? t).filter fun c => c.isAppOfArity `Zig.intCast 6 && c.getArg! 1 == mkConst ``false && c.getArg! 2 == mkConst ``false
  let some c := cmd? ((wide?.map (·.getArg! 4)).getD t) | outside
  unless c.isAppOf `Zig.load && c.getArg! 0 == V && (bitVecWidth? V).isSome do outside
  return .item

/-- The candidate of the loop `body` (its parameters `xs`, its code `code`) with the exit test `again` over
the node assertion `node` and the contract `R` of the call that takes a node. -/
def cand (ns body again : Name) (R : Rule) (xs : Array Expr) (code : Expr) : MetaM (Option Cand) := do
  let ty ← inferType code
  let (σ, ε, triple) ←
    if ty.isAppOfArity `Zig.MM 2 then pure (ty.getArg! 0, ty.getArg! 1, "FTotalTriple")
    else if ty.isAppOfArity `Zig.CM 3 then pure (ty.getArg! 1, ty.getArg! 2, "CTriple")
    else return none
  let some structName := σ.constName? | return none
  let text := text ns
  withLocalDeclD `s σ fun s => do
  let runs ← Offer.steps #[] code { locals := s, anyCmd := true }
  if runs.size > maxPaths then throwError "an iteration with {runs.size} paths (at most {maxPaths} are read)"
  let field (e : Expr) (f : Name) : MetaM Expr := norm (mkApp (.const (structName ++ f) []) e)
  let fields := getStructureFields (← getEnv) structName
  let some cursor ← fields.findM? fun f => do
      let v ← field s f
      return isOptPtr (← inferType v) && runs.all (·.nullTest? v |>.isSome)
    | return none
  let cur ← field s cursor
  let ways ← runs.mapM (wayOf R cur)
  unless ways.any (·.call?.isSome) do return none
  let repeats (w : Way) : MetaM Bool := return (← whnf (mkApp (.const again []) w.run.res)).isConstOf ``Bool.true
  let rep ← ways.filterM repeats
  let exits ← ways.filterM fun w => return !(← repeats w)
  -- the repetitions: each gives the node away and goes on to the next one
  if rep.isEmpty then throwError "no path repeats"
  for w in rep do
    if w.node?.isNone then throwError "an iteration that goes on at the list's end"
    if w.call?.isNone then throwError "an iteration that goes on without the call by the contract `{R.name}`: it keeps its node"
    unless w.next? == some (← field w.run.locals cursor) do
      throwError "the cursor `{cursor}` does not go on to a pointer loaded from the node"
  for w in ways do
    unless w.run.stores.isEmpty do throwError "a store: the family only gives nodes away"
  -- the accumulators: the other locals that the repetitions change
  let mut accs : Array (Name × Nat × Acc) := #[]
  for f in fields do
    if f == cursor then continue
    let old ← field s f
    for w in exits do
      if (← field w.run.locals f) != old then throwError "an exit that changes the local `{f}`"
    let news ← rep.mapM fun w => field w.run.locals f
    if news.all (· == old) then continue
    let some width := bitVecWidth? (← inferType old) | throwError "a local `{f}` that is not a word changes"
    let incs ← (rep.zip news).mapM fun (w, new) => do incOf (← inferType R.item) w f old new
    unless incs.all (· == incs[0]!) do throwError "a local `{f}` that goes up differently on two paths"
    accs := accs.push (f, width, incs[0]!)
  let pinned := fields.filter fun f => f != cursor && !accs.any (·.1 == f)
  -- the contract's variables: those that the invariant names, and those of one call
  let own := varsOf R.vars #[R.ptr, R.item, R.next]
  let shared := (varsOf R.vars (R.frame.push R.node)).filter (!own.contains ·)
  let vars : Vars := { shared, own, passed := (varsOf R.vars #[R.cmd]).filter fun v => !own.contains v && !shared.contains v }
  let mut K : Known := {}
  -- (its instances are the loop's)
  for v in R.vars do
    if (← v.fvarId!.getBinderInfo).isInstImplicit then
      let t ← inferType v
      let i ← match ← xs.findM? fun x => return (← inferType x) == t with
        | some x => pure x
        | none => synthInstance t
      K := { K with solved := K.solved.push (v, i) }
  -- the loads from memory that the loop's parameters point to
  let fixedPtr (p : Expr) : Bool := !p.hasExprMVar && !p.containsFVar s.fvarId!
  let callees := ways.filterMap fun w => w.call?.bind (·.2)
  let mut cells : Array (Expr × Expr × Expr × Expr) := #[]
  for w in ways do
    for (x, c) in w.run.cmds do
      if c.isAppOf `Zig.load && fixedPtr c.appArg! && !callees.contains x then
        cells := cells.push (x, c.getArg! 0, c.appFn!.appArg!, c.appArg!)
  let isCell (e : Expr) : Bool := cells.any (·.1 == e)
  -- the arguments of each call, and the vtable that its function pointer comes from
  for w in ways do
    let some (args, callee?) := w.call? | continue
    let mut pairs := args
    if let some f := callee? then
      let some (_, load) := w.run.cmds.find? (·.1 == f) | throwError "an indirect call through a pointer that is not loaded"
      unless load.isAppOf `Zig.load && load.appArg!.isAppOfArity `Zig.Ptr.add 2 do
        throwError "an indirect call through a pointer that is not loaded from a vtable's field"
      let #[vt] := R.frame.filter (·.isAppOfArity `Zig.vtR 2)
        | throwError "the contract `{R.name}` does not own the vtable of the indirect call"
      pairs := pairs.push (vt.getArg! 0, load.appArg!.getArg! 0)
    for (c, b) in pairs do
      K ← equate vars fixedPtr isCell c b K
  K := K.withPassed
  let see (e : Expr) : MetaM String := do text (← norm (K.apply e))
  let solved (v : Expr) : Bool := K.solved.any (·.1 == v)
  -- the parameters
  let mut binders := ""
  let mut tbinders := ""
  let mut args := ""
  let mut taken := #[]
  for x in xs ++ shared.filter (!solved ·) do
    let decl ← x.fvarId!.getDecl
    let n := decl.userName
    if n.hasMacroScopes || reserved n || taken.contains n.toString then throwError "a parameter named {n}"
    taken := taken.push n.toString
    let ty ← see decl.type
    binders := binders ++ s!"({n} : {ty}) "
    tbinders := tbinders ++ (if decl.binderInfo.isInstImplicit then s!"[{n} : {ty}] " else s!"({n} : {ty}) ")
    args := args ++ s!"{n} "
  -- the equations about parameters, and the memory that the loop reads
  let mut new : Array (String × String) := #[]
  let mut known : Array String := #[]
  let mut roots : Array Expr := #[]
  for (root, fs, c) in K.eqs do
    if isCell root || roots.contains root then continue
    roots := roots.push root
    if fs.isEmpty then known := known.push s!"{← text root} = {← see c}" else
      let some n := root.fvarId? | throwError "a part of `{← ppLine root}`, which is not a parameter"
      let (t, ps) ← valueText see (toString (← n.getUserName)) (← inferType root)
        (K.eqs.filterMap fun (r, p, c) => if r == root then some (p, c) else none)
      new := new ++ ps
      known := known.push s!"{← text root} = {t}"
  let mut memory : Array Owned := #[]
  let mut read : Array Expr := #[]
  for (_, T, al, p) in cells do
    if read.contains p then continue
    let n ← if p.isFVar then toString <$> p.fvarId!.getUserName else pure s!"cell{read.size}"
    read := read.push p
    let same := cells.filter (·.2.2.2 == p)
    unless same.all fun (_, T', al', _) => T' == T && al' == al do
      throwError "two loads of different types from `{← text p}`"
    let some size := (← withTransparency .all <| whnf (← mkAppOptM `Zig.Enc.size #[T, none])) |> natLit?
      | throwError "a loaded value of unknown size: {T}"
    let mut eqs := #[]
    for (r, fs, c) in K.eqs do
      if same.any (·.1 == r) && !eqs.any (·.1 == fs) then eqs := eqs.push (fs, c)
    let (t, ps) ← valueText see s!"{n}_v" T eqs
    new := new ++ ps ++ #[(s!"{n}_A", "Nat"), (s!"{n}_S", "Nat"), (s!"{n}_K", "Zig.BlockKind"), (s!"{n}_bs", "Array Zig.Byte")]
    known := known ++ #[s!"{n}_bs.size = {size}", s!"Zig.Enc.decode {n}_bs = pure ({t} : {← text T})"]
    memory := memory.push (.atom s!"up (regionIn {paren (← text p)} {n}_A {n}_S {n}_K {← text al} {n}_bs)")
  for (n, ty) in new do
    if reserved (.mkSimple n) || taken.contains n then throwError "a parameter named {n}"
    taken := taken.push n
    binders := binders ++ s!"({n} : {ty}) "
    tbinders := tbinders ++ s!"({n} : {ty}) "
    args := args ++ s!"{n} "
  -- the contract's other variables, which its hypotheses name: the check's
  for v in R.vars do
    let ty ← inferType v
    if shared.contains v || solved v || own.contains v || names own ty then continue
    tbinders := tbinders ++ s!"({← v.fvarId!.getUserName} : {← see ty}) "
  let name := relName ns body
  let V ← see (← inferType R.item)
  let LT := s!"List {paren V}"
  -- (an abbreviation of the specification is written out, as the walks see it)
  let node ← norm (K.apply R.node)
  let N ← whnfR node
  let N := paren (← text (if N.isLambda then node else N))
  let what := s!"the contract `{R.name}`"
  -- what is left of a node
  let shows (vs : Array Expr) : MetaM (Array String) := vs.mapM fun v => return toString (← v.fvarId!.getUserName)
  let (pre, done) ← if R.left.isEmpty then pure ("", "") else do
    withLocalDeclD `p (.const `Zig.Ptr []) fun p => do
    let left := R.left.map fun a => a.replace fun e => if e == R.ptr then some p else none
    let vs := varsOf R.vars left
    if let some x := vs.find? fun v => v != R.item && v != R.next && !shared.contains v then
      throwError "{what} leaves `{← ppLine x}` of a node, which its precondition does not name"
    let vs := (vs.filter fun v => shared.contains v && !solved v)
    let ps ← vs.mapM fun v => return s!"({← v.fvarId!.getUserName} : {← see (← inferType v)}) "
    -- (a solved variable names the loop's parameters)
    let zs ← (xs.filter fun x => left.any fun a => (K.apply a).containsFVar x.fvarId!).mapM fun x =>
      return (s!"({← x.fvarId!.getUserName} : {← text (← inferType x)}) ", toString (← x.fvarId!.getUserName))
    let app := " ".intercalate (s!"{ns}.{name}.done" :: ((zs.map (·.2)) ++ (← shows vs)).toList)
    let atoms ← left.mapM fun a => return paren (← see a)
    pure (s!"/-- A node that `{name}` has passed: what {what} leaves of it. -/\n\
      abbrev {name}.done {String.join (zs.map (·.1)).toList}{String.join ps.toList}(p : Zig.Ptr) \
      ({← R.item.fvarId!.getUserName} : {V}) ({← R.next.fvarId!.getUserName} : Option Zig.Ptr) : FAssn :=\n  \
      {" ⋆ ".intercalate atoms.toList}\n\n", paren app)
  let gone := pre.isEmpty
  -- the invariant
  let stops := rep.all (·.isNull? == some false)
  let rest := memory ++ (← R.frame.mapM fun a => return Owned.atom (paren (← see a))) ++
    if runs.any (·.tick) then #[Owned.plain] else #[]
  let facts := #[if gone then "zs <:+ xs" else "xs = ys.reverse ++ zs", "zs.length = n"] ++
    pinned.map (fun f => s!"s.{f} = s0.{f}") ++
    accs.flatMap (fun (f, width, a) => #[s!"s.{f}.toNat + {a.over "zs"} = s0.{f}.toNat + {a.over "xs"}",
      s!"s0.{f}.toNat + {a.over "xs"} < 2 ^ {width}"]) ++ known ++ if stops then
      #[s!"(s.{cursor} = none → s0.{cursor} = none)", s!"(s.{cursor} = none → zs.length = xs.length)"] else #[]
  let passed (tl ys : String) : Array String := if gone then #[] else #[s!"listSegRev {done} s0.{cursor} {tl} {ys}"]
  -- an exit: its pattern, its existentials, its facts and its resources
  let exitOf (w : Way) : MetaM (String × Bool × String) := do
    let (pat, vs) ← Offer.pattern (fun e => w.node? == some e) w.run.res
    -- (the locals, with the nodes `l` left: an exit changes none)
    let keeps (l? : Option String) := (pinned.map fun f => s!"r.2.{f} = s0.{f}") ++ accs.map fun (f, _, a) =>
      s!"r.2.{f}.toNat{(l?.map (s!" + {a.over ·}")).getD ""} = s0.{f}.toNat + {a.over "xs"}"
    let some node := w.node? | do
      let fs := #[s!"r.2.{cursor} = none"] ++ (if stops then #["xs.length = 0", s!"s0.{cursor} = none"] else #[]) ++ keeps none
      return (pat, !vs.isEmpty, assn #[] fs (passed "none" "xs.reverse"))
    let c ← field w.run.locals cursor
    let moved := c != cur
    if moved && some c != w.next? then throwError "an exit at a node that sets the cursor `{cursor}` to `{← ppLine c}`"
    let C := ((vs.find? (·.1 == node)).map (toString ·.2)).getD "C"
    let last := w.isNull? == some true
    let q := if last then "none" else "q"
    let exs := (if gone then #[] else #[("ys", LT)]) ++ (if vs.any (·.1 == node) then #[] else #[("C", "Zig.Ptr")]) ++
      (if last then #[] else #[("q", "Option Zig.Ptr"), ("zs", LT)])
    let tail := if last then #[] else #[s!"listSeg {N} q none zs"]
    let at_ := s!"r.2.{cursor} = {if moved then q else s!"some {C}"}"
    let zs := if last then "[]" else "zs"
    if w.call?.isSome then
      unless accs.isEmpty do throwError "an exit after the call in a walk that adds to `{accs[0]!.1}`"
      let rel := if !gone then s!"xs = ys.reverse ++ {zs}" else s!"{zs} <:+ xs"
      return (pat, !vs.isEmpty, assn exs (#[rel, at_] ++ keeps none) (passed q "ys" ++ tail))
    let keeps := keeps (some (if last then "[z]" else "(z :: zs)"))
    let zs := if last then "[z]" else "z :: zs"
    let rel := if gone then s!"{zs} <:+ xs" else s!"xs = ys.reverse ++ {zs}"
    return (pat, !vs.isEmpty, assn (exs.push ("z", V)) (#[rel, at_] ++ keeps) (passed s!"(some {C})" "ys" ++ #[s!"{N} {C} z {q}"] ++ tail))
  let mut arms : Array (String × Bool × String) := #[]
  for w in exits do
    let a ← exitOf w
    match arms.find? (·.1 == a.1) with
    | some b => unless a.2 == b.2 do throwError "two exits `{a.1}` that leave the list differently"
    | none => arms := arms.push a
  let post := match arms with
    | #[(pat, false, t)] => s!"⟪r.1 = {pat}⟫ ⋆ {t}"
    | _ => s!"(match r.1 with\n{String.join (arms.map fun (p, _, t) => s!"    | {p} => {t}\n").toList}    | _ => ⟪False⟫)"
  let run := s!"@_root_.{body} {String.join (← xs.toList.mapM fun x => return s!"{← x.fvarId!.getUserName} ")}"
  return some {
    name, again := relName ns again, loc := ← text σ, run, triple, pre
    binders := s!"{binders}(xs : {LT}) ", tbinders := s!"{tbinders}(xs : {LT}) ", args := s!"{args}xs "
    entry := "", vargs := "", measEntry := "", measArgs := "", meas := "", facts := facts.map fun t => { text := t }
    owned := (passed s!"s.{cursor}" "ys").map Owned.atom ++ #[.atom s!"listSeg {N} s.{cursor} none zs"] ++ rest
    exit := ← text ε, postFacts := #[], postCells := #[], postOwned? := some (#[.atom post] ++ rest)
    ghost := true, exs := (if gone then #[] else #[("ys", LT)]).push ("zs", LT)
    fsymArgs := s!" [@{R.name}]", imports := #[`ZigLean.Sep.Inv.Consumed], fam? := some "consuming-walk"
    doc := s!"/-- The invariant of `{name}`, a walk of the list `xs` at `{cursor}` that gives each node away by {what}: `zs` are\n\
      the `n` nodes left{if gone then "" else s!" and `ys` the nodes passed, last first (`{name}.done`)"}. `s0` holds the locals at loop entry. -/\n" }
where
  /-- An assertion of an exit: the facts `fs` and the resources `as` under the existentials `exs`. -/
  assn (exs : Array (String × String)) (fs as : Array String) : String :=
    String.join (exs.toList.map fun (y, ty) => s!"FAssn.ex fun {y} : {ty} => ") ++
      " ⋆ ".intercalate (s!"⟪{" ∧ ".intercalate fs.toList}⟫" :: as.toList)

end Consume

/-- The consuming walk (`Air2Lean/InvGenConsume.lean`): a loop that gives each node of a list away by a call,
from the node's assertion and the call's contract. -/
def consumeFamily : Family := fun ns body again contracts => do
  let nodes ← contracts.filterM fun (f, rule) => do
    unless f == rule do return false
    forallTelescope (← getConstInfo rule).type fun _ ty => return ty.isConstOf `Zig.FAssn
  let some (.defnInfo d) := (← getEnv).find? body | return none
  unless (d.value.find? (·.isConstOf `Zig.optPayload)).isSome do return none
  for (node, _) in nodes do
    for (f, rule) in contracts do
      if f == rule then continue
      let c? ← lambdaTelescope (nameInsts 0 d.value) fun xs code => do
        -- (a contract about another call is no reason to stop)
        unless ← calls f d.value do return none
        Consume.readRule node rule fun R => Consume.cand ns body again R xs code
      if let some c := c? then return some (← finish ns c)
  return none
where
  /-- The body may call by a contract about `f`: it names `f`, or it makes an indirect call and `f` is no
  function of the module that it could name. -/
  calls (f : Name) (code : Expr) : MetaM Bool := do
    if (code.find? (·.isConstOf f)).isSome then return true
    return (code.find? fun e => (Offer.indirect? e).isSome).isSome && (`Zig).isPrefixOf f

end Air2Lean.InvGen
