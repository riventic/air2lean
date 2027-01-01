import Air2Lean.InvGen

/-!
# The offer family of the invariant generator (P09, docs/invariant-synthesis.md)

A loop of the family offers the items of a slice from an index on to a call, and advances the index
by the call's result: `while (i < xs.len) i += try f(xs[i..])`, a write of all of a buffer by an
operation that may accept a part. The call's contract (`--contract`) says what a call on a list of
items does, by a relation between the state before, the state after, the items and the result. If
that relation composes (a call on a whole of which `i` items are taken, then one on the rest), then
what the contract says of **one call on the whole with the index as its result** is invariant:

* the contract's facts at all of the items, with the index in the place of the count that the call
  returned, from the state at the loop's entry to a state `l'` now;
* what the contract owns: its frame, the state at `l'`, the items (whole: `Zig.offered`), and a
  local's stack slot that holds the rest's header (`Zig.slotAt`).

At an exit on the call's error the contract's facts hold of that error. The generator knows no
contract and no relation: it reads which variable of the contract is the list of the offered items,
which one the state, and where the result stands. The relation's laws are pure lemmas of the library
or the specification (`@[fsym]`), and `fsym` checks the step with them.

The contract may return other items than it was offered, a new variable of its postcondition: the call fills the
rest of a buffer (**the fill family**, `while (i < buf.len) { n = try f(buf[i..]); if (n == 0) break; i += n; }`). The
invariant is the same, over the items `ys` now next to the ones `xs` at the loop's entry, with two facts of its own: the
buffer keeps its length, which the contract must say of a call, and nothing has changed at index 0 (`Zig.Untouched`),
where every repeating path tested the count. Such a loop may also leave after a call that returned 0. The exit post
then has the facts before the last test and how the loop ended (`Zig.Refilled`).

A fact of the contract that does not hold of a call that took nothing and changed nothing (`starts`) is no
invariant: the loop starts there. The main one says that the call makes progress: offered some items, it takes at
least one (`Zig.SomeOf`). Where the walk of the step finds the items left fewer after each iteration, by such a
fact or by a test in the body (`if (n == 0) break`), their number is the loop's measure, and the definitions serve
a proof of termination. Otherwise the invariant is of partial correctness, and the record says what was missing.

The body is run on symbolic values as expressions (`steps`): a result that only a fact describes
(a difference, the call's result) is an opaque unknown, and a `match` on one is run for each
constructor.
-/

open Lean Meta

namespace Air2Lean.InvGen

namespace Offer

/-- The call by a contract on a path: the rule, the call, the stores before it and its result (an
unknown, or a constructor of unknowns after a `match` on it). -/
structure Call where
  rule : Name
  cmd : Expr
  stores : Array (Expr × Expr × Expr × Expr)
  res : Expr
  deriving Inhabited

/-- A run of the loop body along one path. -/
structure Run where
  /-- The locals, as an expression over their value `s` at the iteration's start. -/
  locals : Expr
  /-- The value of the last statement. -/
  res : Expr := default
  /-- The tests on the path, each with its outcome. -/
  conds : Array (Expr × Bool) := #[]
  /-- The checked sums and differences: the unknown result, the operation and its operands. -/
  ops : Array (Expr × Name × Expr × Expr) := #[]
  /-- The stores: type, alignment, pointer and value. -/
  stores : Array (Expr × Expr × Expr × Expr) := #[]
  call? : Option Call := none
  /-- The path takes a step (`Zig.tick`). -/
  tick : Bool := false
  /-- Run a command that `steps` does not know as opaque: its result is an unknown. -/
  anyCmd : Bool := false
  /-- Run an inner loop as opaque too: its result and the locals after it are unknowns. -/
  loops : Bool := false
  /-- The opaque commands: the unknown result and the command. -/
  cmds : Array (Expr × Expr) := #[]
  /-- The indices that the path has checked, each with the length it is checked against (`Zig.checkIndex`). -/
  bounds : Array (Expr × Expr) := #[]
  /-- The body of the loop at which the run ends. -/
  stop? : Option Name := none
  /-- The run has reached that loop: its body's arguments there. -/
  entry? : Option (Array Expr) := none
  deriving Inhabited

/-- `r` with the unknown `m` as `v`. -/
def Run.subst (r : Run) (m v : Expr) : Run :=
  let f (e : Expr) := e.replace fun x => if x == m then some v else none
  let st := fun ((a, b, c, d) : Expr × Expr × Expr × Expr) => (f a, f b, f c, f d)
  let conds := r.conds.map fun (c, o) => (f c, o)
  let ops := r.ops.map fun (x, n, a, b) => (x, n, f a, f b)
  let call? := r.call?.map fun c => { c with cmd := f c.cmd, stores := c.stores.map st, res := f c.res }
  let cmds := r.cmds.map fun (x, c) => (f x, f c)
  let bounds := r.bounds.map fun (i, n) => (f i, f n)
  { r with locals := f r.locals, res := f r.res, conds, ops, stores := r.stores.map st, call?, cmds, bounds }

/-- The outcome of the path's test of the optional pointer `x` for null (`true`: it is null). -/
def Run.nullTest? (r : Run) (x : Expr) : Option Bool :=
  r.conds.findSome? fun (t, o) => (r.cmds.find? (·.1 == t)).bind fun (_, c) =>
    if c.appArg! != x then none
    else if c.isAppOf `Zig.optPtrIsSome then some !o
    else if c.isAppOf `Zig.optPtrIsNull then some o else none

/-- The pointers that the path takes out of the optional pointer `x`. -/
def Run.payloads (r : Run) (x : Expr) : Array Expr :=
  r.cmds.filterMap fun (p, c) => if c.isAppOf `Zig.optPayload && c.appArg! == x then some p else none

/-- The indirect call `e`, as the translation writes it: a chain of tests of one function pointer against the
address-taken functions, with a last arm that fails or calls the environment. The tested pointer, and each
function's pointer with its call. -/
partial def indirect? (e : Expr) : Option (Expr × Array (Expr × Expr)) := do
  let rec go (e : Expr) (f? : Option Expr) (arms : Array (Expr × Expr)) : Option (Expr × Array (Expr × Expr)) := do
    let e := e.consumeMData
    if e.isAppOfArity ``ite 5 then
      let (_, t, o) ← (e.getArg! 1).eq?
      guard (o.isConstOf ``Bool.true && t.isAppOfArity ``BEq.beq 4 && (t.getArg! 0).isConstOf `Zig.Ptr)
      let (f, p) := (t.getArg! 2, t.getArg! 3)
      guard (p.isAppOfArity `Zig.Ptr.mk 2 && !p.hasLooseBVars && f?.all (· == f))
      go (e.getArg! 4) f (arms.push (p, e.getArg! 3))
    else
      guard (e.isAppOf ``throwThe || e.isAppOf ``MonadExcept.throw || e.isAppOf `Zig.callC)
      return (← f?, arms)
  go e none #[]

/-- `e` with its redexes reduced: applied functions, and fields of a structure's constructor. -/
def norm (e : Expr) : MetaM Expr := do
  Core.transform (← instantiateMVars e) (post := fun e => do
    if let .mdata _ b := e then return .visit b
    if e.isApp && e.getAppFn.isLambda then return .visit e.headBeta
    let .const f _ := e.getAppFn | return .done e
    let some info ← getProjectionFnInfo? f | return .done e
    if info.fromClass then return .done e
    let args := e.getAppArgs
    let some x := args[info.numParams]? | return .done e
    let some c ← isConstructorApp? x | return .done e
    let some v := x.getAppArgs[c.numParams + info.i]? | return .done e
    return .visit (mkAppN v (args.extract (info.numParams + 1) args.size)))

/-- An unknown that nothing assigns. -/
def unknown (ty : Expr) : MetaM Expr := mkFreshExprSyntheticOpaqueMVar ty

/-- The values of the unknown `m` of an inductive type: each constructor of unknowns. -/
def casesOf (m : Expr) : MetaM (Array Expr) := do
  let ty ← whnf (← inferType m)
  let some (.inductInfo info) := ty.getAppFn.constName?.bind (← getEnv).find?
    | throwError "a `match` on a value of the type {ty}"
  let .const _ us := ty.getAppFn | unreachable!
  info.ctors.toArray.mapM fun c => do
    let mut v := mkAppN (.const c us) (ty.getAppArgs.extract 0 info.numParams)
    let mut t ← whnf (← inferType v)
    while t.isForall do
      let x ← unknown t.bindingDomain!
      v := .app v x
      t ← whnf (t.bindingBody!.instantiate1 x)
    return v

/-- The type of the value that the function `f` returns in its monad. -/
def resultType (f : Name) : MetaM Expr := do
  forallTelescope (← getConstInfo f).type fun _ ty => return ty.appArg!

/-- The paths of the program `e` from the run `r` that do not fail. `contracts`: the rules about the
functions that the body may call. -/
partial def steps (contracts : Array (Name × Name)) (e : Expr) (r : Run) : MetaM (Array Run) := do
  let e := e.headBeta.consumeMData
  let args := e.getAppArgs
  let some f := e.getAppFn.constName? | throwError "a statement that is no known operation: {e}"
  let ret (v : Expr) : MetaM (Array Run) := return #[{ r with res := ← norm v }]
  let unit := Expr.const ``Unit.unit []
  -- the runs of `e` for each constructor of the unknown `m`
  let split (e m : Expr) : MetaM (Array Run) := do
    (← casesOf m).flatMapM fun v =>
      steps contracts (e.replace fun x => if x == m then some v else none) (r.subst m v)
  match f, args.size with
  | ``Bind.bind, 6 => (← steps contracts args[4]! r).flatMapM fun r =>
      if r.entry?.isSome then return #[r] else steps contracts (mkApp args[5]! r.res) r
  | ``Pure.pure, 4 => ret args[3]!
  | ``MonadState.get, 3 => ret r.locals
  | ``modify, 4 => return #[{ r with locals := ← norm (.app args[3]! r.locals), res := unit }]
  | ``ite, 5 =>
    -- (an indirect call is one command)
    if r.anyCmd && (indirect? e).isSome then
      let res ← unknown (← inferType e).appArg!
      return #[{ r with res, cmds := r.cmds.push (res, ← norm e) }]
    let c ← norm args[1]!
    let some (_, b, o) := c.eq? | throwError "a test that is not a `Bool`: {c}"
    unless o.isConstOf ``Bool.true do throwError "a test that is not a `Bool`: {c}"
    if b.isConstOf ``Bool.true then return ← steps contracts args[3]! r
    if b.isConstOf ``Bool.false then return ← steps contracts args[4]! r
    -- a test of the call's result (`Zig.isNonErr`): its constructors decide it
    if let some m := b.getAppArgs.find? fun x => r.call?.any (·.res == x) then
      if b.isAppOf `Zig.isNonErr || b.isAppOf `Zig.isErr then
        return ← (← casesOf m).flatMapM fun v => do
          let sub (e : Expr) := e.replace fun x => if x == m then some v else none
          let k := if (← whnf (sub b)).isConstOf ``Bool.true then args[3]! else args[4]!
          steps contracts (sub k) (r.subst m v)
    return (← steps contracts args[3]! { r with conds := r.conds.push (b, true) }) ++
      (← steps contracts args[4]! { r with conds := r.conds.push (b, false) })
  | ``liftM, _ | `Zig.callM, _ | `Zig.callMC, _ | `Zig.callC, _ | `Zig.callR, _ | `Zig.callRC, _ =>
    steps contracts args.back! r
  | `Zig.tick, _ => return #[{ r with res := unit, tick := true }]
  | `Zig.checkSliceEnd, _ => ret unit
  | `Zig.checkIndex, 3 => return #[{ r with res := unit, bounds := r.bounds.push (← norm args[2]!, ← norm args[1]!) }]
  | `Zig.ptrProject, 2 => ret (.app args[1]! args[0]!)
  | `Zig.add, 5 | `Zig.sub, 5 =>
    let x ← unknown (mkApp (mkConst ``BitVec) args[0]!)
    return #[{ r with res := x, ops := r.ops.push (x, f, ← norm args[2]!, ← norm args[3]!) }]
  | `Zig.store, 5 =>
    let st := (← norm args[0]!, ← norm args[2]!, ← norm args[3]!, ← norm args[4]!)
    return #[{ r with res := unit, stores := r.stores.push st }]
  | `Zig.unwrapErr, 2 =>
    let v ← norm args[1]!
    if v.isAppOfArity ``Except.error 3 then ret v.appArg!
    else if v.isAppOfArity ``Except.ok 3 then return #[]
    -- (the result of a command that no rule is read for: an error, by the test before)
    else if r.conds.any fun (b, o) => b.appArg! == v && (b.isAppOf `Zig.isNonErr && !o || b.isAppOf `Zig.isErr && o) then
      ret (← unknown (← inferType e).appArg!)
    else if r.anyCmd then
      let res ← unknown (← inferType e).appArg!
      return #[{ r with res, cmds := r.cmds.push (res, ← norm e) }]
    else throwError "the error of a result that no `match` tests: {v}"
  | ``MonadExcept.throw, _ | ``throwThe, _ => return #[]
  | `Zig.loop, _ =>
    let some body := args[5]? | throwError "a partly applied loop"
    if r.stop?.isSome && r.stop? == body.getAppFn.constName? then
      return #[{ r with entry? := some (← body.getAppArgs.mapM (norm ·)) }]
    unless r.loops do throwError "an inner loop"
    let (x, locals) := (← unknown (← inferType e).appArg!, ← unknown (← inferType r.locals))
    let cmd ← mkAppM ``StateT.run #[← norm e, r.locals]
    return #[{ r with res := x, locals, cmds := r.cmds.push (← mkAppM ``Prod.mk #[x, locals], cmd) }]
  | _, _ =>
    if let some (_, rule) := contracts.find? (·.1 == f) then
      if r.call?.isSome then throwError "an iteration with two calls by the given contracts"
      let res ← unknown (← inferType e).appArg!
      return #[{ r with res, call? := some { rule, cmd := ← norm e, stores := r.stores, res } }]
    let some m ← matchMatcherApp? e
      | unless r.anyCmd do throwError "the statement `{← ppLine e.getAppFn}` is outside the offer family"
        let res ← unknown (← inferType e).appArg!
        return #[{ r with res, cmds := r.cmds.push (res, ← norm e) }]
    let discrs ← m.discrs.mapM (norm ·)
    let e := { m with discrs }.toExpr
    if let .reduced e' ← reduceMatcher? e then return ← steps contracts e' r
    let some x := discrs.find? (·.isMVar) | throwError "a `match` that no case decides: {discrs}"
    split e x

/-- The conjuncts of the proposition `φ`. -/
partial def conjuncts (φ : Expr) : Array Expr :=
  match φ.and? with
  | some (a, b) => conjuncts a ++ conjuncts b
  | none => #[φ]

/-- `x` is a part of `e`. -/
def mentions (x e : Expr) : Bool := (e.find? (· == x)).isSome

/-- What the family reads off the paths: the index, the call and its result. -/
structure Shape where
  /-- The index, a local. -/
  index : Name
  /-- The locals that no path changes. -/
  pinned : Array Name
  /-- The call, on a repeating path. -/
  call : Call
  /-- The count in the call's result, an unknown of `call.res`. -/
  count : Expr
  ops : Array (Expr × Name × Expr × Expr)

/-- The index and the call of the body from its repeating paths `rep` and all of its paths. -/
def shape (structName : Name) (s : Expr) (rep all : Array Run) : MetaM Shape := do
  let field (e : Expr) (f : Name) : MetaM Expr := norm (mkApp (.const (structName ++ f) []) e)
  let fields := getStructureFields (← getEnv) structName
  let some r := rep[0]? | throwError "no path repeats"
  if rep.size > 1 then throwError "more than one path repeats"
  let some call := r.call? | throwError "a repeating path without a call by a given contract"
  let changed ← fields.filterM fun f => return (← field r.locals f) != (← field s f)
  let pinned ← fields.filterM fun f => all.allM fun p => return (← field p.locals f) == (← field s f)
  for f in changed do
    let v ← field r.locals f
    let i ← field s f
    let some (_, `Zig.add, a, b) := r.ops.find? (·.1 == v) | continue
    let n := if a == i then b else a
    if (a == i || b == i) && n.isMVar && mentions n call.res then
      return { index := f, pinned, call, count := n, ops := r.ops }
  throwError "no local goes on by the result of the call `{← ppLine call.cmd.getAppFn}` (a repeating \
    iteration writes {changed})"

/-- The outcome of the path's test of a count in its call's result for 0 (`true`: the call took nothing). -/
def Run.tookNone? (r : Run) : MetaM (Option Bool) := do
  let some c := r.call? | return none
  for (t, o) in r.conds do
    unless t.isAppOfArity ``BEq.beq 4 || t.isAppOfArity ``bne 4 do continue
    let (x, z) := (t.getArg! 2, t.getArg! 3)
    unless x.isMVar && mentions x c.res && (← inferType z).isAppOfArity ``BitVec 1 do continue
    if ← isDefEq z (← mkAppM ``BitVec.ofNat #[(← inferType z).appArg!, mkRawNatLit 0]) then
      return some (if t.isAppOf ``bne then !o else o)
  return none

/-- `e` on one line, as the generated file writes it: in its namespace, under its opens. -/
def show' (ns : Name) (e : Expr) : MetaM String :=
  withTheReader Core.Context (fun c => { c with
    currNamespace := ns, openDecls := [.simple `Zig [], .simple `Zig.FAssn []] }) do
  withOptions (·.setBool `pp.proofs true) do ppLine e

/-- The rule's variables that the call does not fix (`ms`, unassigned) as local variables, under their
names in the rule; a name of the loop's (`taken`) gets a `_`. -/
partial def withVars {α : Type} (ms : List Expr) (taken : Array Name) (k : Array Expr → MetaM α) : MetaM α := do
  go ms #[]
where
  go (ms : List Expr) (vars : Array Expr) : MetaM α := do
    let m :: ms := ms | k vars
    if (← instantiateMVars m) != m then return ← go ms vars
    let ty ← instantiateMVars (← inferType m)
    if (← isClass? ty).isSome then
      if let some i ← synthInstance? ty then
        m.mvarId!.assign i
        return ← go ms vars
      -- (an instance that the rule assumes, of a variable of it)
      if ty.hasExprMVar || !ty.hasFVar then throwError "no instance of `{ty}`"
      return ← withLocalDecl (← mkFreshUserName `inst).eraseMacroScopes .instImplicit ty fun v => do
        m.mvarId!.assign v
        go ms (vars.push v)
    let mut n := (← m.mvarId!.getDecl).userName
    if n.hasMacroScopes || n.isAnonymous then throwError "a variable of the contract without a name: {ty}"
    while taken.contains n || (← vars.anyM fun v => return (← v.fvarId!.getUserName) == n) do
      n := n.appendAfter "_"
    withLocalDeclD n ty fun v => do
      m.mvarId!.assign v
      go ms (vars.push v)

/-- The atoms `as` with their existentials opened: the atoms and the local variables. -/
partial def openEx {α : Type} (as : Array Expr) (k : Array Expr → Array Expr → MetaM α) : MetaM α :=
  go as.toList #[] #[]
where
  go (todo : List Expr) (out ys : Array Expr) : MetaM α := do
    let a :: todo := todo | k out ys
    unless a.isAppOfArity `Zig.FAssn.ex 2 do return ← go todo (out.push a) ys
    let f := a.getArg! 1
    let n := match f with | .lam n .. => n.eraseMacroScopes | _ => `y
    withLocalDeclD n (a.getArg! 0) fun y => do
      go ((← sepAtoms (mkApp f y).headBeta).toList ++ todo) out (ys.push y)

/-- The pattern of the exit `e` in a `match`: its constructors, a variable for an unknown of `known`,
`_` for any other value; with the variables' names. -/
partial def pattern (known : Expr → Bool) (e : Expr) (vars : Array (Expr × Name) := #[]) :
    MetaM (String × Array (Expr × Name)) := do
  if known e then
    let n := if vars.isEmpty then `e else Name.mkSimple s!"e{vars.size}"
    return (n.toString, vars.push (e, n))
  let some c ← isConstructorApp? e | return ("_", vars)
  let mut vars := vars
  let mut out := s!".{c.name.componentsRev.head!}"
  let args := e.getAppArgs.extract c.numParams e.getAppNumArgs
  for a in args do
    let (p, vs) ← pattern known a vars
    vars := vs
    out := out ++ " " ++ p
  return (if args.isEmpty then out else s!"({out})", vars)

/-- The definitions of the loop `body` (its parameters `xs`, its code `code`) with the exit test
`again`, checked. -/
def define (ns body again : Name) (xs : Array Expr) (code : Expr) (contracts : Array (Name × Name)) :
    MetaM LoopOut := do
  let ty ← inferType code
  let (σ, ε, triple) ←
    if ty.isAppOfArity `Zig.MM 2 then pure (ty.getArg! 0, ty.getArg! 1, "FTriple")
    else if ty.isAppOfArity `Zig.CM 3 then pure (ty.getArg! 1, ty.getArg! 2, "CTriple")
    else throwError "not a loop body of `Zig.MM` or `Zig.CM`"
  let some structName := σ.constName? | throwError "locals that are not a structure"
  let mut names := #[]
  for x in xs do
    let n := (← x.fvarId!.getDecl).userName
    if n.hasMacroScopes || reserved n then throwError "a parameter named {n}"
    names := names.push n
  let text := show' ns
  withLocalDeclD `s σ fun s => do
  let runs ← steps contracts code { locals := s }
  let repeats (p : Run) : MetaM Bool :=
    return (← whnf (mkApp (.const again []) p.res)).isConstOf ``Bool.true
  let rep ← runs.filterM repeats
  let exits ← runs.filterM fun p => return !(← repeats p)
  let sh ← shape structName s rep runs
  let call := sh.call
  let callee := relName ns call.cmd.getAppFn.constName!
  let idx := mkApp (.const (structName ++ sh.index) []) s
  let item := s!"`{sh.index}`"
  if runs.any fun p => p.stores.size > (p.call?.map (·.stores.size)).getD 0 then
    throwError "a store that no call reads"
  if exits.any fun p => p.call?.any fun c => c.rule != call.rule then throwError "calls by two contracts"
  -- The contract at the call. The call fixes some of its variables, and a cell that the iteration
  -- stored before the call another: the value there.
  let (ms, _, concl) ← forallMetaTelescope (← getConstInfo call.rule).type
  let some (P, cmd, Q) := tripleParts? concl | throwError "a contract `{call.rule}` that is not a triple"
  unless ← isDefEq cmd call.cmd do throwError "the contract `{call.rule}` is not about the call {call.cmd}"
  let mut slots : Array (Expr × Expr × Nat) := #[]
  for a in ← sepAtoms P do
    let some (T, d, q, al, v) := cell? (← norm a) | continue
    let some (_, al', _, w) := call.stores.reverse.find? (·.2.2.1 == q) | continue
    unless (← isDefEq v w) && (← isDefEq al al') do
      throwError "the cell `{← text q}` does not hold what the contract `{call.rule}` reads there"
    let some n := (← withTransparency .all <| whnf (mkApp2 (.const `Zig.Enc.size []) T d)) |> natLit?
      | throwError "a stored value of unknown size: {T}"
    slots := slots.push (q, al, n)
  for (_, _, q, _) in call.stores do
    unless slots.any (·.1 == q) do throwError "a store to `{← text q}`, which the call does not read"
    unless q.isApp && q.appArg! == s do throwError "a store before the call that is not to a local's stack slot"
  withVars ms.toList (names ++ #[`s, `s0, `r, `q, `ys, `zs, `i0]) fun vars => do
  let pre ← sepAtoms (← norm P)
  let dyn (e : Expr) : Bool := e.hasExprMVar || e.containsFVar s.fvarId!
  let isSlot (a : Expr) : Bool := (cell? a).any fun (_, _, q, _) => slots.any (·.1 == q)
  -- the items: an atom at the pointer to item `idx`, and the number of the items left
  let owned := pre.filter (!isSlot ·)
  let offers (e : Expr) : Bool := e.isAppOfArity `Zig.Ptr.elem 3 && e.getArg! 2 == idx
  let some at_ := owned.findSome? (·.find? offers)
    | throwError "`{callee}` is not offered the items from the index {item} on"
  let (base, sz) := (at_.getArg! 0, at_.getArg! 1)
  let some (_, _, len, _) := sh.ops.find? fun (x, op, _, b) => op == `Zig.sub && b == idx &&
      (mentions x call.cmd || call.stores.any (mentions x ·.2.2.2))
    | throwError "`{callee}` is not told how many items are left from the index {item} on"
  if dyn base || dyn len then throwError "the slice itself changes in the loop"
  let #[data] := owned.filter (mentions at_ ·)
    | throwError "the contract `{call.rule}` states the offered items in more than one atom"
  let #[items] ← vars.filterM fun v => return mentions v data && (← inferType v).isAppOfArity ``List 1
    | throwError "the contract `{call.rule}` does not state the offered items as one list"
  let itemsN := (← items.fvarId!.getUserName).toString
  let listTy ← inferType items
  let family ← withLocalDeclD `q (.const `Zig.Ptr []) fun q => withLocalDeclD `ys listTy fun ys => do
    let b := (data.replace fun x => if x == at_ then some q else none).replaceFVar items ys
    if dyn b then throwError "the contract `{call.rule}` states the offered items by another value of the iteration"
    return s!"(fun (q : {← text (← inferType q)}) (ys : {← text (← inferType ys)}) => {← text b})"
  let resTy ← inferType call.res
  let resName := `res_of_call
  withLocalDeclD resName resTy fun res => do
  openEx (← sepAtoms (← norm (.app Q res))) fun post ys => do
  let (facts, after) := post.partition (·.isAppOfArity `Zig.FAssn.lift 1)
  let facts := facts.flatMap (conjuncts ·.appArg!)
  -- the state: each existential of the postcondition is the new value of a variable of the
  -- precondition (the items: a call that stores items in the part of the buffer that it is given)
  let mut state : Array (Expr × Expr) := #[]
  for y in ys do
    let ty ← inferType y
    let holds (l : Expr) : Bool := after.any (mentions y ·) &&
      after.all fun a => !mentions y a || pre.contains (a.replaceFVar y l)
    let some l ← vars.findM? fun l => do
        return !state.any (·.2 == l) && (← isDefEq (← inferType l) ty) && holds l
      | throwError "the contract `{call.rule}` returns `{← text y}`, which is no new value of what it takes"
    state := state.push (y, l)
  let back (a : Expr) : Expr := a.replaceFVars (state.map (·.1)) (state.map (·.2))
  let after := after.map back
  for a in pre do
    unless after.contains a do throwError "the contract `{call.rule}` does not return `{← text a}`"
  let isState (a : Expr) : Bool := state.any fun (_, l) => mentions l a
  let refill? := (state.find? (·.2 == items)).map (·.1)
  if let some y := refill? then
    let length (l : Expr) : MetaM Expr := mkAppM ``List.length #[l]
    let (a, b) := (← length y, ← length items)
    unless facts.any fun φ => φ.eq?.any fun (_, x, z) => (x == a && z == b) || (x == b && z == a) do
      throwError "the contract `{call.rule}` returns other items, and does not say that there are as many of them: \
        the fact `{← text (← mkEq a b)}`"
  let frame := owned.filter (· != data)
  for a in frame do
    if dyn a then throwError "the contract `{call.rule}` takes `{← text a}`, which changes with the iteration"
  -- The text.
  let mut binders := ""
  let mut tbinders := ""
  let mut args := ""
  for x in xs do
    let decl ← x.fvarId!.getDecl
    let ty ← text decl.type
    binders := binders ++ s!"({decl.userName} : {ty}) "
    tbinders := tbinders ++ (if decl.binderInfo.isInstImplicit then s!"[{decl.userName} : {ty}] "
      else s!"({decl.userName} : {ty}) ")
    args := args ++ s!"{decl.userName} "
  let run := s!"@_root_.{body} {args}"
  -- (a hypothesis of the contract is the step's if it says nothing of the iteration)
  let fixed (e : Expr) : Bool := !dyn e && !mentions items e && !state.any fun (_, l) => mentions l e
  let mut hyps := ""
  for v in vars do
    let ty ← norm (← inferType v)
    let b := s!"({← v.fvarId!.getUserName} : {← text ty}) "
    if ← isProp ty then
      if fixed ty then hyps := hyps ++ b
    else
      if dyn ty then throwError "a variable of the contract `{call.rule}` whose type changes with the iteration"
      binders := binders ++ b
      tbinders := tbinders ++ b
      args := args ++ s!"{← v.fvarId!.getUserName} "
  let use ← ruleUse text call.rule ms fixed
  let loc ← text σ
  let exs ← ys.mapM fun y => return s!"FAssn.ex fun {← y.fvarId!.getUserName} : {← text (← inferType y)} =>\n  "
  let atoms (at_ : Expr → Expr) : MetaM (Array String) := do
    let frame ← frame.mapM fun a => text <| if isState a then
      a.replaceFVars (state.map (·.2)) (state.map (·.1)) else a
    let slots ← slots.mapM fun (q, al, n) => return s!"slotAt {← text (at_ q)} {← text al} {n}"
    let now ← refill?.elim (pure itemsN) fun y => return (← y.fvarId!.getUserName).toString
    return frame ++ slots ++ #[s!"offered {family} {← text sz} {← atomText text base} {now}"] ++
      if runs.any (·.tick) && !frame.contains "plain" then #["plain"] else #[]
  -- the contract's facts at a result `v`
  -- (a constructor with its type: a fact may not fix the error set)
  let relation (v : Expr) (facts : Array Expr) : MetaM (Array String) := do
    if v.isMVar || v.isFVar || (← isConstructorApp? v).isNone then
      return ← facts.mapM fun φ => do text (← norm (φ.replaceFVar res v))
    let typed := s!"({← text v} : {← text resTy})"
    facts.mapM fun φ => return (← text φ).replace resName.toString typed
  let counted (i : Expr) : Expr := call.res.replace fun x => if x == sh.count then some i else none
  let pinned (at_ : String) := sh.pinned.map fun f => s!"{at_}.{f} = s0.{f}"
  let lenT ← atomText text len
  -- the facts that hold where the loop starts: of a call that took nothing and left the state as it was
  let starts (φ : Expr) : MetaM (Option String) := do
    withLocalDeclD `i0 (← inferType idx) fun i => do
      let residuals ← stepResiduals ns s!"set_option fsym.report true in\n\
        theorem {relName ns body}.start {tbinders}{hyps}(i0 : {← text (← inferType idx)}) (_ : i0.toNat = 0)\n    \
          (_ : {lenT}.toNat = {itemsN}.length) :\n    \
          FTotalTriple emp (pure ()) (fun _ => ⟪{(← relation (counted i) #[back φ])[0]!}⟫) := by\n  fsym\n"
      return residuals[0]?.map residualText
  let mut pruned := #[]
  let mut kept := #[]
  for φ in facts do
    match ← starts φ with
    | none => kept := kept.push φ
    | some why => pruned := pruned.push (Json.mkObj [("fact", Json.str (← text φ)), ("residual", Json.str why)])
  let all := facts
  let relation' := relation
  let relation (v : Expr) := relation v kept
  let assnOf (exs : Array String) (facts : Array String) (atoms : Array String) : String :=
    String.join exs.toList ++ s!"⟪{" ∧\n      ".intercalate facts.toList}⟫ ⋆\n    \
      {" ⋆\n    ".intercalate atoms.toList}\n"
  let assn := assnOf exs
  -- (a loop that ends when the call stored nothing: at index 0 no iteration has changed the state)
  let untouched (at_ : String) (names : Array String) : MetaM (Array String) := do
    unless refill?.isSome && (← rep.allM fun p => return (← p.tookNone?) == some false) do return #[]
    let eqs ← (names.zip state).mapM fun (n, _, l) => return s!"{n} = {← text l}"
    return #[s!"Untouched {at_}.{sh.index} ({" ∧ ".intercalate eqs.toList})"]
  let stateNames ← state.mapM fun (y, _) => return (← y.fvarId!.getUserName).toString
  let inv := assn (pinned "s" ++ #[s!"s.{sh.index}.toNat ≤ {lenT}.toNat", s!"{lenT}.toNat = {itemsN}.length"] ++
    (← relation (counted idx)) ++ (← untouched "s" stateNames)) (← atoms id)
  -- (an answer of the call that says that it stored nothing ends the loop)
  let stopped ← if refill?.isSome then exits.anyM fun p => return (← p.tookNone?) == some true else pure false
  let post ← withLocalDeclD `r (← mkAppM ``Prod #[ε, σ]) fun r => do
    let s' ← mkAppM ``Prod.snd #[r]
    let now (e : Expr) : Expr := e.replaceFVar s s'
    let ended (p : Run) : Bool := p.conds.any fun (c, o) =>
      !o && (c.isAppOfArity `Zig.lt 4 || c.isAppOfArity ``bne 4) && c.getArg! 2 == idx && c.getArg! 3 == len
    -- the result of the path's call, if that is an error
    let failed? (p : Run) : Option Expr := p.call?.bind fun c =>
      if c.res.getAppFn == call.res.getAppFn || call.res.isMVar then none else some c.res
    let exit (p : Run) := pattern (fun e => e.isMVar && p.call?.any (mentions e ·.res)) p.res
    let failure (v : Expr) (evs : Array (Expr × Name)) : MetaM (Array String) := do
      -- (the parts of the result that the exit does not return: some values)
      let parts := (v.getAppArgs.filter (·.isMVar)).map fun m =>
        (m, (evs.find? (·.1 == m)).map (·.2))
      withLocalDeclsDND (← parts.mapIdxM fun i (m, n?) => return (n?.getD (Name.mkSimple s!"x{i}"), ← inferType m)) fun es => do
        let v := v.replace fun x => (parts.findIdx? (·.1 == x)).map (es[·]!)
        let hidden ← (es.zip parts).filterMapM fun (e, _, n?) => do
          if n?.isSome then return none
          return some s!"∃ {← e.fvarId!.getUserName} : {← text (← inferType e)}, "
        (← relation v).mapM fun f => return if hidden.isEmpty then f else s!"({String.join hidden.toList}{f})"
    let cases (arms : Array (String × Array String)) : String :=
      let arm := fun ((pat, fs) : String × Array String) =>
        s!"      | {pat} => {if fs.isEmpty then "True" else " ∧ ".intercalate fs.toList}\n"
      s!"(match r.1 with\n{String.join (arms.map arm).toList}      | _ => False)"
    if let some y := refill? then
      if stopped then
        -- The exit says what the invariant says of the state before the last call (`y₁`, for each existential `y`),
        -- and what the contract says of that call.
        let names ← ys.mapM fun y => return (← y.fvarId!.getUserName).appendAfter "₁"
        return ← withLocalDeclsD (names.mapIdx fun i n => (n, fun prev => do
            return (← inferType ys[i]!).replaceFVars (ys.extract 0 prev.size) prev)) fun mids => do
          let mid (e : Expr) : Expr := e.replaceFVars ys mids
          let i ← text (now idx)
          let last ← withLocalDeclD `zs listTy fun zs => do
            let rest ← mkAppM ``List.drop #[← mkAppM ``BitVec.toNat #[now idx], mid y]
            let facts := all.map (·.replaceFVars (state.map fun (z, _) => z) (state.map fun (z, _) => if z == y then zs else z))
            let facts := facts.map (·.replaceFVars (state.map (·.2)) (state.map fun (z, _) => if z == y then rest else mid z))
            let zero ← mkAppM ``BitVec.ofNat #[(← inferType sh.count).appArg!, mkRawNatLit 0]
            return s!"(fun zs => {" ∧ ".intercalate (← relation' (counted zero) facts).toList})"
          let same := (ys.zip names).filterMap fun (z, _) => if z == y then none else some z
          let same ← same.mapM fun z => return s!"{← text z} = {← text (mid z)}"
          let same := if same.isEmpty then "True" else " ∧ ".intercalate same.toList
          -- each exit: whether the full buffer gives it, whether an answer 0 does, and its facts after an error
          let mut arms : Array (String × Bool × Bool × Array String) := #[]
          for p in exits do
            let (pat, evs) ← exit p
            let still := (← norm (mkApp (.const (structName ++ sh.index) []) p.locals)) == idx
            let one ← match failed? p with
              | some v => pure (false, false, ← failure v evs)
              | none =>
                if ended p then pure (true, false, #[])
                else if (← p.tookNone?) == some true && still then pure (false, true, #[])
                else throwError "the exit `{pat}`, which the full buffer, an error of `{callee}` and an answer 0 do not give"
            arms := match arms.findIdx? (·.1 == pat) with
              | some k => arms.modify k fun (_, f, n, es) => (pat, f || one.1, n || one.2.1, es ++ one.2.2)
              | none => arms.push (pat, one)
          let before := (← relation' (counted (now idx)) (kept.map mid)) ++ (← untouched "r.2" (names.map (·.toString)))
          let texts ← arms.mapM fun (pat, full, stop, es) => do
            if !full && !stop then return (pat, before ++ es)
            unless es.isEmpty do throwError "the exit `{pat}` of an error of `{callee}` and of the loop's end"
            return (pat, before.push s!"Refilled ({if full then same else "False"}) {if stop then last else "(fun _ => False)"} \
              {i} {← atomText text len} {← text (mid y)} {← text y}")
          let exs := exs ++ (← mids.mapM fun z => return s!"FAssn.ex fun {← z.fvarId!.getUserName} : {← text (← inferType z)} =>\n  ")
          return assnOf exs (pinned "r.2" ++ #[cases texts]) (← atoms now)
    -- the exits by their pattern: the facts that hold at each path to it
    let mut arms : Array (String × Array String) := #[]
    for p in exits do
      let (pat, evs) ← exit p
      let fs ← match failed? p with
        | none => pure <| (if ended p then #[s!"r.2.{sh.index}.toNat = {lenT}.toNat"] else #[]) ++ (← relation (counted (now idx)))
        | some v => failure v evs
      arms := match arms.findIdx? (·.1 == pat) with
        | some k => arms.modify k fun (_, gs) => (pat, gs.filter fs.contains)
        | none => arms.push (pat, fs)
    return assn (pinned "r.2" ++ #[cases arms]) (← atoms now)
  let name := relName ns body
  let out := s!"/-- The invariant of `{name}`, a loop that {if refill?.isSome then s!"lets `{callee}` fill" else s!"offers `{callee}`"} the items `{itemsN}` from `{sh.index}` on: what the\n\
    contract says of one call on all of them, with `{sh.index}` as its result. `s0` holds the locals at loop entry. -/\n\
    @[fsym_inv] def {name}.inv {binders}(s0 s : {loc}) : FAssn :=\n  {inv}\n\
    /-- The exits of `{name}`: the invariant's facts {if stopped then "before the last test and how the loop ended" else
      "at the index"}, or the contract's at the error returned. -/\n\
    @[fsym_inv] def {name}.post {binders}(s0 : {loc}) (r : {← text ε} × {loc}) : FAssn :=\n  {post}"
  let q (n : String) := s!"_root_.{ns}.{n}"
  -- the first goal that the walk of the step leaves in the judgment `triple`; `less`: a fact of each repetition
  let step? (triple less : String) : MetaM (Option Json) := do
    let residuals ← stepResiduals ns s!"{out}\n\
      set_option fsym.report true in\n\
      theorem {name}.step {tbinders}{hyps}(s0 s : {loc}) :\n    \
        {triple} ({q name}.inv {args}s0 s) (({run}).run s)\n      \
        (fun r => if {q (relName ns again)} r.1 then {less}{q name}.inv {args}s0 r.2 else {q name}.post {args}s0 r) := by\n  \
        unfold {q name} {q name}.inv {q name}.post\n  fsym [{use}]\n"
    return residuals[0]?
  if let some why ← step? triple "" then
    throwError "the contract `{call.rule}` does not make its facts invariant: {residualText why}"
  let left (at_ : String) := s!"{lenT}.toNat - {at_}.{sh.index}.toNat"
  let partial? ← if triple == "CTriple" then pure (some "a concurrent loop's rule takes no measure") else
    try pure ((← step? "FTotalTriple" s!"⟪{left "r.2"} < {left "s"}⟫ ⋆ ").map fun r =>
      s!"`{call.rule}` does not prove that each iteration ends and leaves fewer items ({residualReason r})")
    catch ex => pure (some (← ex.toMessageData.toString))
  let meas := if partial?.isSome then "" else
    s!"\n/-- The items that `{name}` has still to {if refill?.isSome then "fill" else "offer"}: each iteration takes one or more. -/\n\
      @[fsym_inv] def {name}.meas {binders}(s : {loc}) : Nat :=\n  {left "s"}\n"
  return { family := if refill?.isSome then "fill" else "offer", text := out ++ meas, pruned,
           credits := Json.mkObj [("none", match partial? with
             | some why => s!"the invariant is of partial correctness: {why}"
             | none => "the steps of the call are not counted")],
           imports := #[`ZigLean.Sep.Inv.Offer] ++ if slots.isEmpty then #[] else #[`ZigLean.Sep.Inv.Slot] }
where
  /-- What a report's residual says: its goal, and why it is left. -/
  residualText (r : Json) : String := s!"`{residualPart r "goal" "text"}` ({residualReason r})"
  residualReason (r : Json) : String := residualPart r "origin" "reason"
  residualPart (r : Json) (k f : String) : String := ((r.getObjValD k).getObjValAs? String f).toOption.getD ""
  /-- The parts of a typed cell `up (pts q al v)`. -/
  cell? (a : Expr) : Option (Expr × Expr × Expr × Expr × Expr) := do
    guard (a.isAppOfArity `Zig.FAssn.up 1 && a.appArg!.isAppOfArity `Zig.pts 5)
    let x := a.appArg!
    return (x.getArg! 0, x.getArg! 1, x.getArg! 2, x.getArg! 3, x.getArg! 4)
  /-- `e` as an operand. -/
  atomText (text : Expr → MetaM String) (e : Expr) : MetaM String := do
    let t ← text e
    return if t.any (· == ' ') then s!"({t})" else t
  /-- The rule with the values that the loop fixes (`fixed`), as a function of the others. -/
  ruleUse (text : Expr → MetaM String) (rule : Name) (ms : Array Expr) (fixed : Expr → Bool) : MetaM String := do
    let rec go (k : Nat) (ty : Expr) (binders args : String) : MetaM String := do
      if h : k < ms.size then
        let .forallE _ d b _ := ty | throwError "the contract `{rule}` with a computed type"
        let v ← norm ms[k]
        if fixed v && (!(← isProp (← inferType v)) || fixed (← norm (← inferType v))) then
          return ← go (k + 1) (b.instantiate1 v) binders (args ++ s!" ({← text v})")
        let n := Name.mkSimple s!"y{k}"
        withLocalDeclD n d fun y => do
          go (k + 1) (b.instantiate1 y) (binders ++ s!" ({n} : {← text d})") (args ++ s!" {n}")
      else return s!"(fun{binders} => @{rule}{args})"
    termination_by ms.size - k
    go 0 (← getConstInfo rule).type "" ""

end Offer

/-- The offer family (`Air2Lean/InvGenOffer.lean`): a loop that calls by a contract whose call returns
a value. -/
def offerFamily : Family := fun ns body again contracts => do
  let some (.defnInfo d) := (← getEnv).find? body | return none
  let used ← contracts.filterM fun (f, _) => do
    unless (d.value.find? (·.isConstOf f)).isSome do return false
    return !(← Offer.resultType f).isConstOf ``Unit
  if used.isEmpty then return none
  lambdaTelescope (nameInsts 0 d.value) fun xs code => some <$> Offer.define ns body again xs code used

end Air2Lean.InvGen
