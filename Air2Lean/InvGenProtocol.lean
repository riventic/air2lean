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
* the steps of each path that repeats the loop have to lead from that place to it, or, if they move the thread, by a
  number that the path adds to a local: the place is then a function of the local (`defineCounted`). The local is read
  off the sums and the changes of the locals on the path, the function off the step's post, the bound of the local off
  the steps' premises (`k < 2`). Else the loop is refused, with the two places;
* the place at which the loop is entered, from the last step before it, has to be an instance of that place, at the
  number that the local starts with. A counted loop may have no step before it.

A step may be any command: a call, a store that the thread makes under a mutex, an atomic operation, a spawn or a join.
Its place may be the one of an earlier memory, as between a spawn and the store of the thread's handle. The command can
be an operation that is a parameter of the code; its step is the statement that the proof has as a hypothesis.

The variables of the step's theorem that the invariant names are its parameters; the ones that the post quantifies
are existentials. What the thread learns in its last iteration needs no statement: the loop's rule is
`Zig.Conc.Proto.WP.loop_on` (`ZigLean/Sep/Inv/Protocol.lean`), whose post is the goal's own.

The loops are those of a **code structure**: the generated code of several translations as one structure, whose fields
are the parts (`body`, `again`) and their equations over normal forms (`body_eq`, `main_eq`;
`Proofs/Shared/Handoff/ThreadForms.lean`). A loop has the name of the field, or of the existential in an equation,
that is its body. A translated function's own loops are read the same way.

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
  /-- The assertion is about the state after the step; else about an earlier one, which the post quantifies (a spawn: the
  thread is there until it stores the handle). -/
  now : Bool
  /-- The variables that the post quantifies, as local variables. -/
  vars : Array Expr
  /-- The conjuncts on these variables that name neither the call's value nor the state. -/
  facts : Array Expr

/-- The place of the thread `t` in the assertion `P.inv (upd G t place) m`: `P`, `t`, the place, `m`. -/
def placeOf? (e : Expr) : Option (Expr × Expr × Expr × Expr) := do
  let e := e.consumeMData
  guard (e.isAppOfArity `Zig.Conc.Proto.inv 5)
  let g := (e.getArg! 3).consumeMData
  guard (g.isAppOfArity `Zig.Conc.upd 4)
  return (e.getArg! 2, g.getArg! 2, g.getArg! 3, e.getArg! 4)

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
      let all := cs.filterMap placeOf?
      let after := all.filter fun (_, _, _, m) => m.containsFVar m'.fvarId!
      let places := if after.isEmpty then all.filter fun (_, _, _, m) => vars.contains m else after
      let #[(proto, thread, place, _)] := places
        | throwError "a step `{rule}` whose post gives {places.size} places of the thread, not one"
      if (#[G', m'] ++ xs.extract 0 1).any (place.containsFVar ·.fvarId!) then
        throwError "a step `{rule}` whose place depends on the call's value or on the state"
      let facts := cs.filter fun c => (placeOf? c).isNone && !xs.any (c.containsFVar ·.fvarId!) &&
        vars.any (c.containsFVar ·.fvarId!)
      k { proto, thread, place, now := !after.isEmpty, vars, facts }

/-- What a loop's programs are read by. -/
structure Code where
  /-- The equations `∀ …, lhs = rhs` of a code structure (a translated function has none). -/
  eqs : Array Expr := #[]
  /-- The module of the normal forms, whose definitions are unfolded. -/
  module : Name
  /-- The code structure, with its parameters and its fields, which are local variables. -/
  struct : Name := .anonymous
  params : Array Expr := #[]
  fields : Array Expr := #[]

/-- The local variable `v` is a part of the code. -/
def Code.has (code : Code) (v : FVarId) : Bool := (code.params ++ code.fields).any (·.fvarId! == v)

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

/-- The value `e` of a local after changes of the locals, by the fields' equations and the updates of a record. -/
def localAt (code : Code) (e : Expr) : MetaM Expr := do
  let mut e := (← instantiateMVars e).consumeMData.headBeta
  for _ in [0:64] do
    if let some e' ← fieldOf? e then e := e'.consumeMData.headBeta
    else if let some e' ← rewrite? code e then e := e'.consumeMData.headBeta
    else break
  return e

/-- The command `e` without the lifts to the monad of a function's body, and without the locals that it runs from. -/
partial def command (e : Expr) : Expr :=
  let e := e.consumeMData.headBeta
  if e.isAppOfArity ``StateT.run 5 then command (e.getArg! 3)
  else if e.isApp && [`Zig.callC, `Zig.callMC, `Zig.ConcM.liftMem, ``StateT.lift, ``liftM, ``monadLift,
      ``MonadLiftT.monadLift, ``MonadLift.monadLift].any e.isAppOf then command e.appArg!
  else e

/-- `e` with a metavariable for each local variable that is no part of the code: a parameter of the loop and the value of
a command stand for any value. -/
def openValues (code : Code) (e : Expr) : MetaM Expr := do
  let decls ← ((collectFVars {} e).fvarIds.filter (!code.has ·)).mapM (·.getDecl)
  let mut (xs, ms) := (#[], #[])
  for d in decls.qsort (·.index < ·.index) do
    ms := ms.push (← mkFreshExprMVar (d.type.replaceFVars xs ms))
    xs := xs.push d.toExpr
  return e.replaceFVars xs ms

/-- The other parts of the code that are operations of the type of its part `x`. -/
def rivals (code : Code) (x : Expr) : MetaM (Array Expr) := do
  let ty ← inferType x
  (code.params ++ code.fields).filterM fun y => do
    if y == x then return false
    withoutModifyingState <| withReducible <| isDefEq (← inferType y) ty

/-- The step among `rules` that is about the command `c`: of the same operation, or of an implementation's operation
that `c` is. Two of them that are is an error. The command can also run an **operation that is a part of the code** (a
parameter of its structure, as the wait of a receiver): then the step is one that a statement gives for an operation
that is its variable (`Zig.Handoff.WaitStep`), and which the theorem over the structure has as a hypothesis. Such a
step says nothing of a name, so the code may have no second operation of that type. -/
def stepFor? (code : Code) (rules : Array Name) (c : Expr) : MetaM (Option Name) := do
  let head := c.getAppFn
  let part := head.isFVar && code.has head.fvarId!
  unless part || head.isConst do return none
  let mut found := #[]
  for r in rules do
    let ok ← withoutModifyingState do
      let (_, _, concl) ← forallMetaTelescope (← statementOf r)
      let some (cmd, _) := stepOf? concl | return false
      let mut e := command cmd
      let sameArgs (e : Expr) : MetaM Bool := do
        -- (the arguments in turn: two different stores are not unfolded)
        let (as, bs) := (e.getAppArgs, (← openValues code c).getAppArgs)
        return as.size == bs.size && (← (as.zip bs).allM fun (a, b) => isDefEq a b)
      if part then
        return e.getAppFn.isMVar && (← isDefEq (← inferType e.getAppFn) (← inferType head)) &&
          (← isDefEq e.getAppFn head) && (← sameArgs e)
      for _ in [0:32] do
        if e.getAppFn.isConstOf head.constName! then return ← sameArgs e
        let some e' ← fieldOf? e | return false
        e := e'
      return false
    if ok then found := found.push r
  if part && !found.isEmpty then
    let others ← rivals code head
    unless others.isEmpty do
      throwError "the step `{found[0]!}` is about any operation of the type of `{head}`, and the code has another one, \
        `{others[0]!}`: nothing says which of them the step is about"
  if found.size > 1 then
    throwError "the call `{c.getAppFn}` by more than one of the given steps: {found}"
  return found[0]?

/-- `k` with the value that the post of the step `rule` gives (`r = .ok x`), if it is a constructor's: it says which arm of
a `match` the code goes on with. Its variables are local variables in `k`. -/
def withValue (rule : Name) (k : Option Expr → MetaM Unit) : MetaM Unit := do
  forallTelescope (← statementOf rule) fun _ concl => do
    let some (cmd, Q) := stepOf? concl | k none
    lambdaTelescope Q fun xs body => conjuncts body #[] #[] fun cs _ => do
      let v? := cs.findSome? fun c => do
        guard (c.isAppOfArity ``Eq 3 && xs[0]? == some (c.getArg! 1))
        let v := c.getArg! 2
        if cmd.isAppOf ``StateT.run then
          guard (v.isAppOfArity ``Prod.mk 4)
          return v.getArg! 2
        return v
      let some v := v? | k none
      k (if (← constructorApp? v).isSome then some v else none)

/-- A way through a program: the steps that it makes, its value and the locals after it, or the loop that it reaches. -/
structure Way where
  steps : Array Name := #[]
  value? : Option Expr := none
  /-- The way ends at a loop. -/
  loop : Bool := false
  /-- The locals. -/
  state? : Option Expr := none
  /-- The command whose value is not known, and the sums `Zig.add … x c` so far, each with the variable that stands for its
  value. -/
  command? : Option Expr := none
  sums : Array (Expr × Expr) := #[]
  /-- The tests that hold on the way. -/
  tests : Array Expr := #[]

/-- What a program is read for. -/
structure Reading where
  code : Code
  rules : Array Name
  /-- The head of the body of the loop that is looked for: the ways go past the other loops. -/
  target? : Option Expr := none

/-- The largest number of ways that are read. -/
def maxWays : Nat := 256

/-- The ways through the program `e` that `w` leads to: `k` gets each one, with the local variables that stand for
what the commands give. -/
partial def ways (r : Reading) (e : Expr) (w : Way) (k : Way → MetaM Unit) : MetaM Unit := do
  let e := (← instantiateMVars e).consumeMData.headBeta
  let args := e.getAppArgs
  let w := { w with value? := none, command? := none }
  match e with
  | .letE _ _ v b _ => return ← ways r (b.instantiate1 v) w k
  | _ => pure ()
  -- (an error ends the run)
  if [``throw, ``throwThe, ``MonadExcept.throw, ``MonadExceptOf.throw].any e.isAppOf then return
  if e.isAppOfArity ``Bind.bind 6 then
    ways r args[4]! w fun w => do
      if w.loop then return ← k w
      match w.value? with
      | some v => ways r (args[5]!.beta #[v]) w k
      | none =>
        withLocalDeclD `a (← whnf (← inferType args[5]!)).bindingDomain! fun a => do
          let sums := match w.command? with
            | some c => if c.isAppOfArity `Zig.add 5 then w.sums.push (a, c) else w.sums
            | none => w.sums
          ways r (args[5]!.beta #[a]) { w with sums } k
  else if e.isAppOf ``Pure.pure then k { w with value? := args.back? }
  else if [``MonadState.get, ``MonadStateOf.get, ``getThe].any e.isAppOf then k { w with value? := w.state? }
  else if [``modify, ``modifyThe].any e.isAppOf then
    k { w with state? := w.state?.map fun s => (args.back!.beta #[s]) }
  else if [``MonadState.set, ``MonadStateOf.set].any e.isAppOf then k { w with state? := args.back? }
  else if e.isAppOfArity ``ite 5 then
    ways r args[3]! { w with tests := w.tests.push args[1]! } k
    ways r args[4]! w k
  else if e.isAppOfArity ``Functor.map 6 then
    ways r args[5]! w fun w => k { w with value? := none, command? := none }
  else if e.isAppOfArity ``StateT.run' 6 then
    ways r args[4]! { w with state? := args[5]! } fun w' =>
      k (if w'.loop then w' else { w' with value? := none, command? := none, state? := w.state? })
  else if e.isAppOfArity `Zig.loop 7 then
    match r.target? with
    | none => k { w with loop := true }
    | some target =>
      if args[5]!.getAppFn == target then k { w with loop := true } else past args[5]! args[6]! w
  else if let .reduced e' ← reduceMatcher? e then ways r e' w k
  else if let some app ← matchMatcherApp? e then
    for alt in app.alts do
      lambdaTelescope alt fun _ b => ways r b w k
  else if let some e' ← rewrite? r.code e then ways r e' w k
  else if let some e' ← unfold? r.code e then ways r e' w k
  else
    let c := command e
    match ← stepFor? r.code r.rules c with
    | none => k { w with command? := some c }
    | some rule => withValue rule fun v? => k { w with steps := w.steps.push rule, value? := v? }
where
  /-- The ways past another loop: with the value of each of its exits, and with any locals. The place of the thread after
  it is not read (`steps`). -/
  past (body again : Expr) (w : Way) : MetaM Unit := do
    let fresh (k : Option Expr → MetaM Unit) : MetaM Unit := do
      let some s := w.state? | k none
      withLocalDeclD `s (← inferType s) fun s => k (some s)
    let go (v? : Option Expr) := fresh fun s? => k { w with steps := #[], state? := s?, value? := v? }
    fresh fun s? => ways { r with target? := none } body { state? := s? } fun w' => do
      if w'.loop then return ← go none
      match ← w'.value?.bindM (repeats? r.code again) with
      | some true => return
      | some false => go w'.value?
      | none => go none

/-- A local that an iteration adds a number to. -/
structure Counter where
  /-- The local, a term of the locals at the start of the iteration. -/
  value : Expr
  step : Nat
  /-- A test on the way reads it. -/
  tested : Bool
  deriving BEq

/-- The locals that the way `w` through a loop's body adds a number to (`s`: the locals at its start). -/
def countersOn (code : Code) (s : Expr) (w : Way) : MetaM (Array Counter) := do
  let some last := w.state? | return #[]
  let mut out := #[]
  for (a, c) in w.sums do
    let value ← localAt code (c.getArg! 2)
    let some ⟨_, d⟩ ← getBitVecValue? (c.getArg! 3) | continue
    if d.toNat == 0 || !value.containsFVar s.fvarId! then continue
    if (collectFVars {} value).fvarIds.any fun v => v != s.fvarId! && !code.has v then continue
    if (← localAt code (value.replaceFVar s last)) == a then
      out := out.push { value, step := d.toNat, tested := w.tests.any fun t => (t.find? (· == value)).isSome }
  return out

/-- A way that goes round again: its steps and the locals that count it. -/
structure Round where
  steps : Array Name
  counters : Array Counter
  deriving BEq

/-- A way to the loop: the last step before it, if there is one, and the numbers that the rounds' counters start at, as far
as the code tells them. -/
structure Entry where
  step? : Option Name
  starts : Array (Expr × Nat)
  deriving BEq

/-- What the locals `counters` (terms of the locals `s`) are at the locals `last`. -/
def startsAt (code : Code) (s : Expr) (counters : Array Counter) (last : Expr) : MetaM (Array (Expr × Nat)) :=
  counters.filterMapM fun c => do
    return (← getBitVecValue? (← localAt code (c.value.replaceFVar s last))).map fun n => (c.value, n.2.toNat)

/-- The thread's place before a step, from its premise on the state (`P.inv (upd G t place) m`, `xs`: the theorem's
variables); without one, from its premise on an earlier memory (`After.now`). -/
def placeBefore? (xs : Array Expr) (m : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let all := (← xs.mapM inferType).filterMap placeOf?
  let found := all.find? (fun (_, _, _, m₁) => m₁ == m) <|> all.find? (fun (_, _, _, m₁) => xs.contains m₁)
  return found.map fun (proto, thread, place, _) => (proto, thread, place)

/-- The place `place`, whose variables `vars` are open, has the instance `other` (both in their own steps'
variables; `ours`: the ones of `other`'s step, open too). -/
def hasInstance (place : Expr) (vars : Array Expr) (other : Expr) (ours : Array Expr) : MetaM Bool :=
  withoutModifyingState do
    let ms ← (vars ++ ours).mapM fun v => do mkFreshExprMVar (← inferType v)
    let inst (e : Expr) := e.replaceFVars (vars ++ ours) ms
    isDefEq (inst place) (inst other)

/-- The place of the thread after the steps `rules` from the place `place`, in the protocol and of the thread of `after`,
and the steps' premises `a < b` on numbers. What the post of a step quantifies stays a metavariable, which is new at each
step. -/
def placeAfter (ns : Name) (after : After) (rules : List Name) (place : Expr) (limits : Array Expr := #[]) :
    MetaM (Expr × Array Expr) := do
  match rules with
  | [] => return (← instantiateMVars place, ← limits.mapM fun l => instantiateMVars l)
  | r :: rest =>
    let (xs, _, concl) ← forallMetaTelescope (← statementOf r)
    let some (_, Q) := stepOf? concl | throwError "not a step `{r}`"
    let some (proto, thread, before) ← placeBefore? xs (concl.getArg! 8)
      | throwError "the step `{r}`: no premise says where the thread is before it"
    let shown ← show' ns before
    unless ← isDefEq before place do
      throwError "a path that goes round again makes the step `{r}` from the place `{shown}`, and the thread is \
        at `{← show' ns (← instantiateMVars place)}`"
    discard <| isDefEq proto after.proto
    discard <| isDefEq thread after.thread
    let premises ← xs.mapM inferType
    let limits := limits ++ premises.filter fun p => p.isAppOfArity ``LT.lt 4 && (p.getArg! 0).isConstOf ``Nat
    let next ← readPost r Q fun after => mkLambdaFVars after.vars after.place
    let (_, _, next) ← lambdaMetaTelescope (← instantiateMVars next)
    placeAfter ns after rest next limits

/-- The terms `es` with `v` for the number that the step's variable `k` gives in them: `k`, or `k + c` if this is what they
have. `none`: more than one number. -/
def atCount? (k v : Expr) (es : Array Expr) : Option (Array Expr) :=
  let sum (e : Expr) := e.isAppOfArity ``HAdd.hAdd 6 && e.getArg! 4 == k && (e.getArg! 5).nat?.isSome
  let term := (es.findSome? fun e => e.find? sum).getD k
  let out := es.map fun e => e.replace fun e => if e == term then some v else none
  if out.any (·.containsFVar k.fvarId!) then none else some out

/-- The binder of the variable `x` in the source text, its type by `type`. -/
def binder (x : Expr) (type : Expr → MetaM String) : MetaM String := do
  let d ← x.fvarId!.getDecl
  let ty ← type d.type
  return if d.binderInfo.isInstImplicit then s!"[{ty}] "
    else if ty == "Type" then s!"\{{d.userName} : {ty}} " else s!"({d.userName} : {ty}) "

/-- `k` where the variables `xs` have no names, so that they do not shadow the ones that a text has. -/
def nameless {α : Type} (xs : Array Expr) (k : MetaM α) : MetaM α := do
  withLCtx (xs.foldl (fun l x => l.setUserName x.fvarId! `_) (← getLCtx)) (← getLocalInstances) k

/-- The definition of an invariant. `locals?`: the locals `s` that it speaks of. `out` writes a term of the code and of the
step in terms of the definition's own variables. -/
def render (ns : Name) (name doc : String) (rule : Name) (xs : Array Expr) (after : After) (code : Code)
    (locals? : Option Expr) (hidden : Array Expr := #[]) (out : Expr → Expr := id) :
    MetaM String := do
  let text (e : Expr) := show' ns (out e)
  -- the step's variables that the invariant names, with the ones of their types, in its order
  let mut used := #[]
  let all := #[after.proto, after.thread, after.place] ++ after.facts
  for x in xs.reverse do
    let uses (e : Expr) := e.containsFVar x.fvarId!
    if !hidden.contains x && (all.any uses || (← used.anyM fun y => return uses (← inferType y))) then
      used := used.push x
  nameless (xs.filter (!used.contains ·)) do
  let reserved := [`σ, `G, `m] ++ (if locals?.isSome then [`s, `K] else [])
  for x in used ++ after.vars do
    let d ← x.fvarId!.getDecl
    if !d.binderInfo.isInstImplicit && (d.userName.hasMacroScopes || reserved.contains d.userName) then
      throwError "a variable of the step `{rule}` with the name `{d.userName}`"
  let mut binders := ""
  for x in used.reverse do binders := binders ++ (← binder x text)
  let (P, γ) := (← text after.proto, ← text (← inferType after.place))
  let cur ← text after.thread
  let vars ← after.vars.mapM fun v => do
    return s!"∃ {(← v.fvarId!.getDecl).userName} : {← text (← inferType v)},"
  -- (a quantifier or a weaker connective would take what follows it)
  let conj (e : Expr) : MetaM String := do
    let bare := [``Eq, ``Ne, ``LE.le, ``LT.lt, ``Membership.mem].any e.isAppOf
    let e ← text e
    return if bare then s!"{e} ∧" else s!"({e}) ∧"
  let parts := #[s!"m.current = {cur} ∧"] ++ vars ++ (← after.facts.mapM conj)
  let locals ← match locals? with
    | some s => do
      let mut bs := ""
      for x in code.params do bs := bs ++ (← binder x text)
      unless code.struct.isAnonymous do
        bs := bs ++ s!"(K : {← text (mkAppN (← mkConstWithLevelParams code.struct) code.params)}) "
      pure (bs ++ binders ++ s!"(s : {← text (← inferType s)}) ")
    | none => pure s!"\{σ : Type} {binders}(_ : σ) "
  return s!"/-- {doc} -/\n\
    def {name}.inv {locals}(G : Zig.ThreadId → {γ}) (m : Zig.Mem) (_ : Nat) : Prop :=\n  \
    {" ".intercalate parts.toList}\n    \
    {paren P}.inv (Zig.Conc.upd G {paren cur} {paren (← text after.place)}) m\n"

/-- The invariant of a loop whose iterations move the thread, if a local says where it is: a variable `k` of the step
`rule` such that each round leads from the place at `v` to the one at `v + by`, where `by` is what the round adds to the
local. `moved`: the reason without such a local. -/
def defineCounted (ns : Name) (name moved : String) (code : Code) (s Tgt : Expr) (rounds : Array Round)
    (entries : Array Entry) (rule : Name) (xs : Array Expr) (after : After) : MetaM String := do
  let text := show' ns
  let common := rounds.foldl (init := (rounds[0]?.map (·.counters)).getD #[]) fun cs r =>
    cs.filter fun c => r.counters.any fun c' => c'.value == c.value && c'.step == c.step
  let some main := common.find? (·.tested) <|> common[0]?
    | throwError "{moved}, so no place is the same at every iteration, and no local counts the iterations"
  withLocalDeclD `v (mkConst ``Nat) fun v => do
    let plus (n : Nat) := if n == 0 then v else mkNatAdd v (mkNatLit n)
    -- the variables that count, with the invariant's terms and the bounds of the count
    let mut found := #[]
    for k in xs do
      unless (← inferType k).isConstOf ``Nat && after.place.containsFVar k.fvarId! do continue
      let some terms := atCount? k v (#[after.place] ++ after.facts) | continue
      let place := terms[0]!
      let bounds ← rounds.mapM fun round => withoutModifyingState do
        try
          let (last, limits) ← placeAfter ns after round.steps.toList place
          unless ← hasInstance (place.replaceFVar v (plus main.step)) after.vars last #[] do return none
          -- (the last value that the premises admit, one round before the bound)
          let below := limits.filterMapM (m := MetaM) fun l => do
            let bound := l.getArg! 3
            if bound.hasExprMVar || bound.containsFVar v.fvarId! || !(← isDefEq (l.getArg! 2) (plus (main.step - 1))) then
              return none
            return some bound
          return some (← below)
        catch _ => return none
      let some bounds := bounds.mapM id | continue
      let all := (bounds[0]?.getD #[]).filter fun b => bounds.all (·.contains b)
      found := found.push (k, place, terms.extract 1 terms.size, all.foldl (fun bs b => if bs.contains b then bs else bs.push b) #[])
    let shown ← nameless xs (text main.value)
    let #[(k, place, facts, bounds)] := found
      | throwError "{moved}, and {found.size} variables of the step `{rule}` give the place by the local `{shown}`, \
          to which an iteration adds {main.step}"
    -- the locals at the start
    let mut same := common.filter fun c => c.value != main.value && c.step == main.step
    for entry in entries do
      let start (c : Counter) : Option Nat := (entry.starts.find? (·.1 == c.value)).map (·.2)
      let some n := start main
        | throwError "the loop is entered with the local `{shown}` at a value that the code does not tell"
      same := same.filter fun c => start c == some n
      -- (without a step before the loop the proof's premise says where the thread is: a start or another loop's end)
      let some step := entry.step? | continue
      let first' := place.replaceFVar v (mkNatLit n)
      let given ← text first'
      forallTelescope (← statementOf step) fun ys concl => do
        let some (_, Q) := stepOf? concl | throwError "not a step `{step}`"
        readPost step Q fun first => do
          unless ← hasInstance first' after.vars first.place (ys ++ first.vars) do
            throwError "the loop is entered at the place `{← text first.place}` (the step `{step}`), and the local \
              `{shown}`, which is {n} there, gives `{given}`"
    -- (the number has a name, the step's own: a walk takes it from the place, not from the local)
    let counts ← (#[main] ++ same).mapM fun c => do mkEq (← mkAppM ``BitVec.toNat #[c.value]) v
    let bounds ← bounds.mapM fun b => mkAppM ``LE.le #[v, b]
    let after := { after with place, vars := #[v] ++ after.vars, facts := counts ++ bounds ++ facts }
    -- the step's spawn targets are the program's
    let target := (← inferType after.proto).getArg! 0
    let hidden := if target.isFVar && xs.contains target then #[target] else #[]
    let doc := s!"The invariant of `{name}`, a loop whose iterations move the thread: the place, which the step \
      `{relName ns rule}` gives,\nis the one at the local `{shown}`."
    let lctx := (← getLCtx).setUserName v.fvarId! (← k.fvarId!.getUserName)
    let write (K? : Option Expr) : MetaM String := do
      let parts ← match K? with
        | some K => (getStructureFields (← getEnv) code.struct).mapM (mkProjection K)
        | none => pure #[]
      render ns name doc rule xs after code (some s) hidden fun e =>
        (e.replaceFVars hidden (hidden.map fun _ => Tgt)).replaceFVars code.fields parts
    withLCtx lctx (← getLocalInstances) do
    if code.struct.isAnonymous then write none
    else withLocalDeclD `K (mkAppN (← mkConstWithLevelParams code.struct) code.params) fun K => write (some K)

/-- The definition of the invariant of the loop `name`: the place after the last step of the paths that repeat it, if each
of them leads from this place to it, and the last step before the loop too; or the place that a local gives
(`defineCounted`). `s`: the locals at the start of an iteration, `Tgt`: the program's spawn targets. -/
def define (ns : Name) (name : String) (code : Code) (s Tgt : Expr) (rounds : Array Round)
    (entries : Array Entry) : MetaM String := do
  let text := show' ns
  let some rule := rounds[0]?.bind (·.steps.back?) | throwError "no path through the body goes round again"
  forallTelescope (← statementOf rule) fun xs concl => do
    let some (_, Q) := stepOf? concl | throwError "not a step `{rule}`"
    readPost rule Q fun after => do
      unless after.now do
        throwError "the step `{rule}`, the last one of a path that goes round again, says where the thread was before it only"
      let place ← text after.place
      let moved ← rounds.findSomeM? fun round => withoutModifyingState do
        let (last, _) ← placeAfter ns after round.steps.toList after.place
        if ← hasInstance after.place after.vars last #[] then return none
        return some s!"an iteration moves the thread from the place `{place}` to `{← text last}`"
      if let some moved := moved then
        return ← defineCounted ns name moved code s Tgt rounds entries rule xs after
      let steps := entries.foldl (init := #[]) fun es e => if es.contains e.step? then es else es.push e.step?
      if steps.contains none then
        throwError "a path that leads to the loop makes none of the given steps: nothing says where the thread is \
          at the loop"
      let #[some entry] := steps
        | throwError "the ways to the loop end with {steps.size} steps, not one: {steps.filterMap id}"
      -- the place at which the loop is entered, in the variables of the step before it
      forallTelescope (← statementOf entry) fun ys concl' => do
        let some (_, Q') := stepOf? concl' | throwError "not a step `{entry}`"
        readPost entry Q' fun first => do
          unless ← hasInstance after.place after.vars first.place ys do
            throwError "the loop is entered at the place `{← text first.place}` (the step `{entry}`), and its \
              iterations end at `{place}` (the step `{rule}`)"
      let doc := s!"The invariant of `{name}`, a loop of a thread that waits: each iteration ends at the place\n\
        that it started from, which the step `{relName ns rule}` gives."
      render ns name doc rule xs after code none

/-- Elaborate the definition `text` as the generated file has it; its first error is thrown. -/
def elaborate (ns : Name) (text : String) : MetaM Unit := do
  let (_, msgs) ← Lean.Elab.process s!"namespace {ns}\n{opens}\n\n{text}\nend {ns}\n" (← getEnv) {}
    (some "<air2lean-invgen check>")
  for m in msgs.toList do
    if m.severity == .error then throwError "the invariant does not elaborate: {← m.data.toString}"

/-- The loop with the body `body` and the exit test `again`, which the program `runner` reaches. -/
def read (ns : Name) (name : String) (code : Code) (body again runner : Expr) (rules : Array Name) :
    MetaM LoopOut := do
  let out ← withReducible <| forallTelescopeReducing (← inferType body) fun bs ty => withDefault do
    unless ty.isAppOfArity `Zig.CM 3 do throwError "a loop whose body is not a program over the locals: `{ty}`"
    withLocalDeclD `s (ty.getArg! 1) fun s => do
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

/-- The rules that are steps of a protocol. -/
def steps (rules : Array Name) : MetaM (Array Name) :=
  rules.filterM fun r => do
    forallTelescope (← statementOf r) fun _ concl => return (stepOf? concl).isSome

/-- `k` with the equations of the code structure `S`, its fields as local variables. -/
def withStructure {α : Type} (module S : Name) (k : Code → MetaM α) : MetaM α := do
  let ctor := getStructureCtor (← getEnv) S
  forallTelescope ctor.type fun xs _ =>
    let params := xs.extract 0 ctor.numParams
    let fields := xs.extract ctor.numParams xs.size
    go fields.toList #[] fun eqs => k { eqs, module, struct := S, params, fields }
where
  go (todo : List Expr) (eqs : Array Expr) (k : Array Expr → MetaM α) : MetaM α := match todo with
    | [] => k eqs
    | x :: todo => do
      let ty ← inferType x
      if ← isProp ty then equations ty eqs fun eqs => go todo eqs k else go todo eqs k

/-- The loops of the code structure `S`: `k` gets each loop's body and exit test, whose heads are local variables,
and the program that runs it (the right side of an equation, its variables open). -/
def forLoops (module S : Name) (k : Code → (body again runner : Expr) → MetaM Unit) : MetaM Unit :=
  withStructure module S fun code => do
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

/-- The loops over a protocol's shared state (`Air2Lean/InvGenProtocol.lean`): a loop of a code structure or of a
translated function, with the protocol's steps among the given contracts. -/
def protocolFamily : Family := fun ns body again contracts => do
  let rules ← Protocol.steps (contracts.map (·.2))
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
      Protocol.read ns name { module } (mkConst body) (mkConst again) runner rules)
  let out ← IO.mkRef (none : Option LoopOut)
  Protocol.forLoops module S fun code b a runner => do
    if S ++ (← b.fvarId!.getUserName) == body && (← out.get).isNone then
      out.set (← Protocol.read ns name code b a runner rules)
  out.get

end Air2Lean.InvGen
