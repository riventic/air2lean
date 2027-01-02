import Air2Lean.InvGenRetry
import Air2Lean.Revision

/-!
# States at the joins of a body (P09, docs/invariant-synthesis.md)

A translated body is a tree of labelled blocks: paths leave a block by a label `br`, and the rest of the program at the
label goes on. Where several paths meet, one walk of the whole body costs more than the kernel's limit allows once the paths
have no common form. This module generates the state at such a label, `E.br.at` (`E`: the exits of the program), which `fsym`
shows at the end of each path and from which it walks the rest once (`@[fsym_inv]`).

**Which labels.** The rule reads the program and the walk, no name:
* the rest at the label names no value of the body besides the label's own ones and the locals, so that the state is a
  function of these (at other labels `fsym` joins the paths itself);
* the rest splits again, and at least two paths of the walk arrive.

**Which state.** The body is walked in parts, in the order of the program, each part once, from the state before it. The
arms of the labels are taken out, so that the walk of a part ends at them; what it leaves is the state of each path there
(`arrivals`). The common state is
* a shape: the atoms of the state where the part starts at new values, which every path must prove (`reshape?`), or the atoms of
  the paths, with a variable where they differ (`meet?`);
* the facts that all paths prove among candidates read off the paths (`factsOf`): a local that is read later is a constant, a
  parameter or a variable of the shape; the facts of the start; what the paths know of these; the same under the value of a
  `Bool` in which the paths differ; an upper bound of a word.

The generator is untrusted: the definitions are checked where the proofs use them, and by one walk of the function here.
-/

open Lean Meta

namespace Air2Lean.InvGen.Join

open Offer (norm)

/-! ## The program: blocks, labels and the locals that are read later -/

/-- What is read off a program whose exits are the type `exits` over the locals `locals`. -/
structure Prog where
  exits : Name
  locals : Name
  fields : Array Name

/-- The exit that `pure (E.br xs)` leaves by. -/
def Prog.exit? (p : Prog) (e : Expr) : MetaM (Option (Name × Array Expr)) := do
  unless e.isAppOfArity ``Pure.pure 4 do return none
  let v := e.appArg!.consumeMData
  let .const c _ := v.getAppFn | return none
  let some (.ctorInfo i) := (← getEnv).find? c | return none
  return if i.induct == p.exits then some (c, v.getAppArgs) else none

/-- An arm of `match r with | .br xs => e | r => pure r`: the label (`none`: any other) and its place among the
arguments of the `match`. -/
structure Arm where
  label : Option Name
  arg : Nat
  fields : Nat

/-- The arms of the `match` on an exit that `f` starts with. -/
def Prog.arms? (p : Prog) (f : Expr) : MetaM (Option (Array Arm)) := do
  let .lam _ ty b _ := f.consumeMData | return none
  unless ty.isConstOf p.exits do return none
  let b := b.consumeMData
  let .const m us := b.getAppFn | return none
  let some info ← getMatcherInfo? m | return none
  unless info.numDiscrs == 1 && b.getAppNumArgs == info.arity && b.getArg! info.getFirstDiscrPos == .bvar 0 do return none
  let first := info.getFirstAltPos
  forallTelescope (← instantiateTypeLevelParams (← getConstInfo m).toConstantVal us) fun xs _ => do
    let mut out := #[]
    for i in [0:info.numAlts] do
      let (label, n) ← forallTelescope (← inferType xs[first + i]!) fun _ r => do
        let pat := r.appArg!
        let some c := pat.getAppFn.constName? | return (none, 0)
        return (some c, pat.getAppNumArgs)
      out := out.push { label, arg := first + i, fields := n }
    return some out

/-- `k` under the arm `a` of the `match` in `f`: its values and its program. -/
def underArm {α : Type} (f : Expr) (a : Arm) (k : Array Expr → Expr → MetaM α) : MetaM α := do
  let .lam _ _ b _ := f.consumeMData | throwError "no `match` on an exit"
  -- (an arm without values takes a `Unit`)
  lambdaBoundedTelescope (b.consumeMData.getArg! a.arg) (Nat.max a.fields 1) fun xs e => k (xs.extract 0 a.fields) e

/-- A constant that splits the walk. -/
def splits (e : Expr) : MetaM Bool := do
  let env ← getEnv
  return (e.find? fun
    | .const c _ => c == ``ite || c == `Zig.loop || c == `Zig.callIndirect || (isMatcherCore env c && !(`Zig).isPrefixOf c)
    | _ => false).isSome

instance : Inhabited Arm := ⟨⟨none, 0, 0⟩⟩

/-- How many paths leave the program `e` by each label (`anonymous`: by any), when the paths that meet at a label
whose rest splits are one from there on. -/
partial def Prog.paths (p : Prog) (e : Expr) : MetaM (Std.HashMap Name Nat) := do
  let add (m n : Std.HashMap Name Nat) (k := 1) := n.fold (init := m) fun m l c => m.insert l (m.getD l 0 + k * c)
  let e := e.consumeMData
  if let some (l, _) ← p.exit? e then return ({} : Std.HashMap Name Nat).insert l 1
  if e.isAppOfArity ``Bind.bind 6 then
    let f := e.getArg! 5
    if let some arms ← p.arms? f then
      let mut out ← p.paths (e.getArg! 4)
      for a in arms do
        let some l := a.label | continue
        let n := out.getD l 0 + out.getD .anonymous 0
        out := out.erase l
        if n == 0 then continue
        let (m, one) ← underArm f a fun _ e => return (← p.paths e, ← splits e)
        out := add out m (if one then 1 else n)
      return out
    return ← lambdaTelescope f fun _ e => p.paths e
  if e.isAppOfArity ``ite 5 then return add (← p.paths (e.getArg! 3)) (← p.paths (e.getArg! 4))
  if e.isAppOfArity `Zig.loop 7 then return ({} : Std.HashMap Name Nat).insert .anonymous 1
  if let some m ← matchMatcherApp? e then
    let mut out := {}
    for a in m.alts do out := add out (← lambdaTelescope a fun _ e => p.paths e)
    return out
  return {}

/-- The fields of the locals that `e` names, without those that an update `{ s with f := v }` copies. -/
partial def Prog.reads (p : Prog) (e : Expr) : NameSet := Id.run do
  let ctor := p.locals ++ `mk
  let mut out : NameSet := {}
  let mut todo := #[e]
  while !todo.isEmpty do
    let e := todo.back!
    todo := todo.pop
    match e with
    | .app .. =>
      let args := e.getAppArgs
      if e.isAppOfArity ctor p.fields.size then
        for f in p.fields, a in args do
          unless a.isAppOfArity (p.locals ++ f) 1 do todo := todo.push a
      else todo := (todo ++ args).push e.getAppFn
    | .lam _ t b _ | .forallE _ t b _ => todo := (todo.push t).push b
    | .letE _ t v b _ => todo := ((todo.push t).push v).push b
    | .mdata _ b | .proj _ _ b => todo := todo.push b
    | .const c _ => for f in p.fields do if c == p.locals ++ f then out := out.insert f
    | _ => pure ()
  return out

/-- The fields that the locals' update `modify F` writes. -/
def Prog.writes (p : Prog) (cmd : Expr) : NameSet := Id.run do
  let some r := cmd.find? (·.isAppOfArity (p.locals ++ `mk) p.fields.size) | return {}
  unless cmd.isAppOf ``modify do return {}
  let mut out : NameSet := {}
  for f in p.fields, a in r.getAppArgs do unless a.isAppOfArity (p.locals ++ f) 1 do out := out.insert f
  return out

/-- The fields that the program `e` may read before it writes them; `env`: those read after an exit by each label
(`anonymous`: by any other). Each label's are noted. -/
partial def Prog.live (p : Prog) (e : Expr) (env : NameMap NameSet) : StateRefT (NameMap NameSet) MetaM NameSet := do
  let e := e.consumeMData
  let union (a b : NameSet) : NameSet := b.foldl (·.insert ·) a
  let after (l : Name) : NameSet := (env.find? l).getD ((env.find? .anonymous).getD {})
  let under (f : Expr) : StateRefT (NameMap NameSet) MetaM NameSet := lambdaTelescope f fun _ e => p.live e env
  if let some (l, _) ← p.exit? e then return union (p.reads e) (after l)
  if e.isAppOfArity ``Bind.bind 6 then
    let (x, f) := (e.getArg! 4, e.getArg! 5)
    if let some arms ← p.arms? f then
      let mut env' := env
      for a in arms do
        let some l := a.label | continue
        let .lam _ _ b _ := f.consumeMData | continue
        let n ← lambdaBoundedTelescope (b.consumeMData.getArg! a.arg) (Nat.max a.fields 1) fun _ e => p.live e env
        modify (·.insert l n)
        env' := env'.insert l n
      return ← p.live x env'
    let w := p.writes x
    return union (p.reads x) ((← under f).filter (!w.contains ·))
  if e.isAppOfArity ``ite 5 then
    return union (p.reads (e.getArg! 1)) (union (← p.live (e.getArg! 3) env) (← p.live (e.getArg! 4) env))
  if e.isAppOfArity `Zig.loop 7 then
    let some code ← codeOf? ((e.getArg! 5).getAppFn.constName?.getD .anonymous) | throwError "a loop without code"
    return env.foldl (fun s _ t => union s t) (p.reads code)
  if let some m ← matchMatcherApp? e then
    let mut out := p.reads e
    for a in m.alts do out := union out (← under a)
    return out
  return p.reads e

/-- A label where the walk is cut: the rest of the program there, a function of the label's values. -/
structure Label where
  name : Name
  rest : Expr
  deriving Inhabited

/-- The program `e` without the arms of the labels that it is cut at, and these labels with their rests, in the order of
the program. `params`: the local variables that are the body's parameters; `wrap`: what follows `e`. -/
partial def Prog.cut (p : Prog) (params : Array Expr) (e : Expr) (wrap : Expr → MetaM Expr) :
    StateRefT (Array Label) MetaM Expr := do
  let e := e.consumeMData
  let setArg (e : Expr) (i : Nat) (v : Expr) := mkAppN e.getAppFn (e.getAppArgs.set! i v)
  let under (f : Expr) : StateRefT (Array Label) MetaM Expr :=
    lambdaTelescope f fun xs e => do mkLambdaFVars xs (← p.cut params e wrap)
  if e.isAppOfArity ``Bind.bind 6 then
    let (x, f) := (e.getArg! 4, e.getArg! 5)
    let some arms ← p.arms? f | return setArg e 5 (← under f)
    let .lam n ty b bi := f.consumeMData | throwError "no `match` on an exit"
    let b := b.consumeMData
    let counts ← p.paths x
    let inner := params.map (·.fvarId!)
    let arm (a : Arm) {α : Type} (k : Array Expr → Expr → MetaM α) : MetaM α :=
      lambdaBoundedTelescope (b.getArg! a.arg) (Nat.max a.fields 1) k
    -- each arm with the labels inside it cut; the arm of a label that is cut passes the label on
    let mut b' := b
    let mut inside : Array (Option Label × Array Label) := #[]
    for a in arms do
      let n := match a.label with
        | some l => counts.getD l 0 + counts.getD .anonymous 0
        | none => 0
      let (body, found) ← arm a fun xs e => do
        let values := xs.extract 0 a.fields
        let (e', ls) ← (p.cut params e wrap).run #[]
        let some l := a.label | return (← mkLambdaFVars xs e', (none, ls))
        let own := (Lean.collectFVars {} (← mkLambdaFVars xs (← wrap e))).fvarIds.all inner.contains
        unless own && n ≥ 2 && (← splits e) do return (← mkLambdaFVars xs e', (none, ls))
        let pass ← mkAppOptM ``Pure.pure #[(← inferType e).appFn!, none, none, mkAppN (mkConst l) values]
        return (← mkLambdaFVars xs pass, (some { name := l, rest := ← mkLambdaFVars values (← wrap e') }, ls))
      b' := setArg b' a.arg body
      inside := inside.push found
    let f' := Expr.lam n ty b' bi
    let x' ← p.cut params x fun e' => wrap (setArg (setArg e 4 e') 5 f')
    for (l?, ls) in inside do modify (· ++ l?.toArray ++ ls)
    return setArg (setArg e 4 x') 5 f'
  if e.isAppOfArity ``ite 5 then
    let t ← p.cut params (e.getArg! 3) wrap
    return setArg (setArg e 3 t) 4 (← p.cut params (e.getArg! 4) wrap)
  if let some m ← matchMatcherApp? e then
    return { m with alts := ← m.alts.mapM under }.toExpr
  return e

/-! ## The walk of a part -/

/-- A path that ends at a label: its context, the values that the statement's variables have there (a case of one
replaces it), its state, the label's values and the locals. -/
structure Arrival where
  goal : MVarId
  given : Array Expr
  label : Name
  pre : Expr
  args : Array Expr
  locals : Expr
  deriving Inhabited

/-- The triple `T P c Q` in the logic of `concl`. -/
def tripleLike (concl P c Q : Expr) : MetaM Expr := do
  if concl.isAppOfArity `Zig.CTriple 5 then mkAppOptM `Zig.CTriple #[concl.getArg! 0, none, P, c, Q]
  else if concl.isAppOfArity `Zig.FLogic.T 5 then mkAppOptM `Zig.FLogic.T #[concl.getArg! 0, none, P, c, Q]
  else mkAppM concl.getAppFn.constName! #[P, c, Q]

/-- What the tactic `tac` leaves of the goal `g`. -/
def tactic (g : MVarId) (tac : String) : MetaM (List MVarId) := g.withContext do
  match Parser.runParserCategory (← getEnv) `tactic tac with
  | .error e => throwError "no tactic `{tac}`: {e}"
  | .ok stx => (Elab.Tactic.run g (Elab.Tactic.evalTactic stx)).run'

/-- A state: its variables, facts and atoms, over the context `ctx`; `args` and `locals` stand for the label's values and
the locals. -/
structure State where
  ctx : LocalContext
  args : Array Expr
  locals : Expr
  vars : Array Expr
  facts : Array Expr
  atoms : Array Expr
  deriving Inhabited

/-- The goals at which the walk of the part `g` ends, `stop` being the postcondition at the cut labels, a function of the
statement's variables and the exit. -/
def arrivals (ns : Name) (g : MVarId) (stop : Expr) (fsym : String) : MetaM (Array Arrival) := do
  let mut out := #[]
  for g in ← tactic g fsym do
    let a ← g.withContext do
      let t ← instantiateMVars (← g.getType)
      let some s := t.find? fun e => e.isApp && e.getAppFn == stop
        | throwError "a part of the body leaves `{← Offer.show' ns t}`"
      let r ← whnf s.appArg!
      unless r.isAppOfArity ``Prod.mk 4 && t.isAppOfArity `Zig.EUpd 2 do throwError "a part of the body leaves `{← Offer.show' ns t}`"
      let l ← whnf (r.getArg! 2)
      let some br := l.getAppFn.constName? | throwError "an exit that is not known: `{← Offer.show' ns l}`"
      return { goal := g, given := s.getAppArgs.pop, label := br, pre := t.getArg! 0, args := l.getAppArgs, locals := r.getArg! 3 }
    out := out.push a
  return out

/-! ## The state at a label -/

def mkLift (φ : Expr) : Expr := mkApp (mkConst `Zig.FAssn.lift) φ

def sepOf (as : Array Expr) : Expr :=
  if as.isEmpty then mkConst `Zig.FAssn.emp else as.pop.foldr (mkApp2 (mkConst `Zig.FAssn.sep)) as.back!

/-- The state as an assertion. -/
def State.assertion (s : State) (facts := s.facts) : MetaM Expr := do
  let φ := if facts.isEmpty then #[] else #[mkLift (facts.pop.foldr mkAnd facts.back!)]
  s.vars.foldrM (init := sepOf (φ ++ s.atoms)) fun y b => do
    mkAppM `Zig.FAssn.ex #[← mkLambdaFVars #[y] b]

/-- The separating conjuncts of `e` without the trivial one. -/
partial def conjuncts (e : Expr) : Array Expr :=
  let e := e.consumeMData.headBeta
  if e.isAppOfArity `Zig.FAssn.sep 2 then conjuncts (e.getArg! 0) ++ conjuncts (e.getArg! 1)
  else if e.isConstOf `Zig.FAssn.emp then #[] else #[e]

/-- `e` with the value of each term of `m`. -/
def assign (m : Array (Expr × Expr)) (e : Expr) : Expr := e.replace fun s => (m.find? (·.1 == s)).map (·.2)

/-- The values that the terms `gen` have to have for the path `a` to have the atoms `as`, if it has them: `fsym` proves
it with unknowns for the terms. `data`: the statement's variables. -/
def reshape? (concl : Expr) (data : Array Expr) (a : Arrival) (gen : Array (Expr × Expr)) (as : Array Expr) :
    MetaM (Option (Array Expr)) := a.goal.withContext do
  let s ← saveState
  try
    let given (e : Expr) := e.replaceFVars data a.given
    let mut ms := #[]
    let mut m := #[]
    for (v, ty) in gen do
      let x ← mkFreshExprMVar (given (assign m ty))
      ms := ms.push x
      m := m.push (v, x)
    let want := given (assign m (sepOf as))
    let unit := mkConst ``PUnit.unit [1]
    let M := (← whnfR (← inferType (concl.getArg! (concl.getAppNumArgs - 2)))).appFn!
    let c ← mkAppOptM ``Pure.pure #[M, none, none, unit]
    let g ← mkFreshExprSyntheticOpaqueMVar (← tripleLike concl a.pre c (.lam `_u (mkConst ``PUnit [1]) want .default))
    let left ← tactic g.mvarId! "fsym"
    let vals ← ms.mapM instantiateMVars
    if left.isEmpty && !vals.any (·.hasExprMVar) then return some vals
    s.restore; return none
  catch _ => s.restore; return none

/-- The common form of the terms `ts` of the paths `as`: a variable of the statement (`given`, with its values), equal terms with
an unknown for each variable outside the context `Γ`, applications of one function part by part, other data an unknown, with its values. -/
partial def meetTerm (Γ : LocalContext) (given : Array (Expr × Array Expr)) (as : Array Arrival) (ts : Array Expr) :
    StateRefT (Array (Expr × Array Expr)) MetaM Expr := do
  let outer (e : Expr) : Bool := !e.hasAnyFVar (!Γ.contains ·)
  let t := ts[0]!
  if ts.all (· == t) && outer t then return t
  if let some (x, _) := given.find? (·.2 == ts) then return x
  if let some (y, _) := (← get).find? (·.2 == ts) then return y
  if !t.isFVar && ts.all (· == t) then
    let inner := (Lean.collectFVars {} t).fvarIds.filter (!Γ.contains ·) |>.map mkFVar
    let data ← inner.allM fun x => as[0]!.goal.withContext do
      let ty ← instantiateMVars (← inferType x)
      return outer ty && !(← whnf ty).isForall && !(← isProp ty)
    if data then return t.replaceFVars inner (← inner.mapM fun x => meetTerm Γ given as (as.map fun _ => x))
  let tys ← (as.zip ts).mapM fun (a, t) => a.goal.withContext do instantiateMVars (← inferType t)
  let ty := tys[0]!
  let (isData, ctor, name) ← as[0]!.goal.withContext do
    let w ← whnf ty
    let data := !w.isForall && !w.isSort && !ty.isConstOf `Zig.FAssn && !(← isProp ty)
    let ctor := (← isConstructorApp? t).isSome && !w.isAppOf ``BitVec && !w.isConstOf ``Nat && !w.isConstOf ``Int
    return (data, ctor, ← if t.isFVar then (·.eraseMacroScopes) <$> t.fvarId!.getUserName else pure `a)
  if t.isApp && (!isData || ctor) && ts.all fun u => u.getAppFn == t.getAppFn && u.getAppNumArgs == t.getAppNumArgs then
    let mut args := #[]
    for i in [0:t.getAppNumArgs] do args := args.push (← meetTerm Γ given as (ts.map (·.getArg! i)))
    return mkAppN t.getAppFn args
  unless isData && tys.all (· == ty) && outer ty do throwError "the paths have no common form"
  let y ← withLCtx Γ {} (mkFreshExprMVar ty .syntheticOpaque name)
  modify (·.push (y, ts))
  return y

/-- The address of an atom: its first argument that is a pointer. -/
def address? (a : Arrival) (e : Expr) : MetaM (Option Expr) := a.goal.withContext do
  let e := if e.isAppOfArity `Zig.FAssn.up 1 then e.appArg! else e
  e.getAppArgs.findM? fun x => return (← instantiateMVars (← inferType x)).isConstOf `Zig.Ptr

/-- The atoms of the paths `as`, one row for each atom of the first: of the same head and, where the paths have it from
before they part, the same address. `none`: an atom of one path has no partner. -/
def pairAtoms (Γ : LocalContext) (as : Array Arrival) : MetaM (Option (Array (Array Expr))) := do
  let all := as.map fun a => conjuncts a.pre
  unless all.all (·.size == all[0]!.size) do return none
  let core (e : Expr) : Expr := if e.isAppOfArity `Zig.FAssn.up 1 then e.appArg! else e
  let outer (e : Expr) : Bool := !e.hasAnyFVar (!Γ.contains ·)
  let mut rows := all[0]!.map (#[·])
  for (a, ats) in (as.zip all).extract 1 as.size do
    let mut left := ats
    let mut out := rows.map fun _ => (none : Option Expr)
    -- (an atom that both have first)
    for (r, i) in rows.zipIdx do
      if let some j := left.idxOf? r[0]! then out := out.set! i (some r[0]!); left := left.eraseIdx! j
    for (r, i) in rows.zipIdx do
      if out[i]!.isSome then continue
      let ka ← address? as[0]! r[0]!
      let some j ← (List.range left.size).findM? fun j => do
          let (x, y) := (core r[0]!, core left[j]!)
          unless x.getAppFn == y.getAppFn && x.getAppNumArgs == y.getAppNumArgs do return false
          match ka, ← address? a left[j]! with
          | some p, some q => return p == q || !(outer p && outer q)
          | none, none => return true
          | _, _ => return false
        | return none
      out := out.set! i (some left[j]!); left := left.eraseIdx! j
    rows := (rows.zip out).map fun (r, x) => r.push x.get!
  return some rows

/-- The literals of words that the program `e` names, the largest first, at most a page. -/
def literals (e : Expr) : Array Nat := Id.run do
  let mut out := #[]
  let mut todo := #[e]
  while !todo.isEmpty do
    let e := todo.back!
    todo := todo.pop
    if let some n := natLit? e then
      if 0 < n && n ≤ 4096 && !out.contains n then out := out.push n
    match e with
    | .app f a => todo := (todo.push f).push a
    | .lam _ t b _ => todo := (todo.push t).push b
    | .mdata _ b | .proj _ _ b => todo := todo.push b
    | _ => pure ()
  return out.qsort (· > ·)

/-- The locals, the label's values and the variables in the common state, with the value of each in every path. -/
structure Row where
  term : Expr
  vals : Array Expr

/-- The facts that the paths `as` prove at their values: candidates read off the paths, about the terms `rows` (the
fields that are read later and the label's values, then the variables `vars`). `given`: the statement's variables that a path
has a value for; `old`: the facts of the state where the part starts, over the same terms, and others to try; `consts`: the
literals that an upper bound is tried with. -/
def factsOf (Γ : LocalContext) (as : Array Arrival) (rows vars given : Array Row) (old : Array Expr) (consts : Array Nat) :
    MetaM (Array Expr) := do
  let all := rows ++ vars
  let values := all ++ given
  let outer (e : Expr) : Bool := !e.hasAnyFVar (!Γ.contains ·)
  let known : Array Expr := all.map (·.term)
  let names := (known.foldl (fun s e => Lean.collectFVars s e) {}).fvarSet
  let allowed (e : Expr) : Bool := !e.hasAnyFVar fun f => !Γ.contains f && !names.contains f
  let at' (i : Nat) (φ : Expr) : MetaM Expr := do
    norm (φ.replace fun e => (values.find? (·.term == e)).map (·.vals[i]!))
  let holds (φ : Expr) (i : Nat) : MetaM Bool := as[i]!.goal.withContext do
    let ψ ← at' i φ
    if ψ.isAppOfArity ``Eq 3 && ψ.getArg! 1 == ψ.getArg! 2 then return true
    if (← getLCtx).any fun d => !d.isImplementationDetail && d.type == ψ then return true
    let s ← saveState
    try
      let g ← mkFreshExprSyntheticOpaqueMVar ψ
      let left ← tactic g.mvarId! "first | assumption | rfl | fsym_arith"
      if left.isEmpty then return true
      s.restore; return false
    catch _ => s.restore; return false
  let every (φ : Expr) : MetaM Bool := (List.range as.size).allM (holds φ)
  -- a fact of the path `i` about the terms of the state
  let about (i : Nat) (φ : Expr) : Expr := φ.replace fun e =>
    if e.isFVar || e.isApp then (all.find? fun r => r.vals[i]! == e && !outer e).map (·.term) else none
  let mut out : Array Expr := #[]
  let mut pinned : Array Expr := #[]
  for r in rows do
    let fact? ← if r.vals.all (· == r.vals[0]!) && outer r.vals[0]! then pure (some r.vals[0]!)
      else match (given ++ vars).find? (·.vals == r.vals) with
        | some y => pure (some y.term)
        | none => do
          let some y := vars.find? fun y => (r.vals.zip y.vals).all fun (v, w) =>
              v.isAppOfArity ``Option.some 2 && v.appArg! == w | pure none
          pure (some (← mkAppM ``Option.some #[y.term]))
    if let some v := fact? then out := out.push (← mkEq r.term v); pinned := pinned.push r.term
  for φ in old do
    unless out.contains φ || !allowed φ do if ← every φ then out := out.push φ
  let hyps (i : Nat) : MetaM (Array Expr) := as[i]!.goal.withContext do
    let mut hs := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail || Γ.contains d.fvarId then continue
      let ty ← instantiateMVars d.type
      if ty.isAppOf `Zig.Auto.Paths || ty.isAppOf `Zig.Auto.JoinRest then continue
      unless ← isProp ty do continue
      let φ := about i ty
      if allowed φ && !outer φ && !hs.contains φ then hs := hs.push φ
    return hs
  -- (an equation of numbers that only some paths have is a bound for the others)
  for i in [0:as.size] do
    for φ in ← hyps i do
      let weaker ← match φ.eq? with
        | some (ty, a, b) => if ty.isConstOf ``Nat then pure #[← mkAppM ``LE.le #[a, b], ← mkAppM ``LE.le #[b, a]] else pure #[]
        | none => pure #[]
      unless out.contains φ do
        if ← every φ then out := out.push φ
        else for ψ in weaker do unless out.contains ψ do if ← every ψ then out := out.push ψ
  -- what the paths know under the value of a `Bool` in which they differ
  for r in rows do
    unless r.vals.any (·.isConstOf ``true) && r.vals.any (·.isConstOf ``false) do continue
    for b in [``false, ``true] do
      let group := (List.range as.size).filter fun i => r.vals[i]!.isConstOf b
      let some i := group.head? | continue
      for φ in ← hyps i do
        if out.contains φ || (φ.find? (· == r.term)).isSome then continue
        if ← (List.range as.size).allM fun j => do
            if r.vals[j]!.isConstOf b then holds φ j else return (r.vals[j]!.isConstOf ``true || r.vals[j]!.isConstOf ``false) then
          out := out.push (← mkArrow (← mkEq r.term (mkConst b)) φ)
  -- the order of a word and the others of its type, and the largest of the program's literals that fits above it
  let words := (known ++ (Γ.decls.toArray.reduceOption.map (·.toExpr)))
  for r in rows do
    if pinned.contains r.term then continue
    let ty ← whnfR (← inferType r.term)
    unless ty.isAppOfArity ``BitVec 1 do continue
    let nat (e : Expr) := mkAppM ``BitVec.toNat #[e]
    for w in words do
      if w == r.term || (← inferType w) != ty then continue
      for (a, b) in [(r.term, w), (w, r.term)] do
        let φ ← mkAppM ``LE.le #[← nat a, ← nat b]
        unless out.contains φ do if ← every φ then out := out.push φ
    for c in consts.push 0 do
      let φ ← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[← mkAppM ``BitVec.toNat #[r.term], mkNatLit c],
        ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 63]]
      if ← every φ then out := out.push φ; break
  return out

/-- New local variables after those of `Γ`, one for each name and type; a type may name the ones before it as the terms `old`. -/
def declare (Γ : LocalContext) (ds : Array (Name × Expr)) (old : Array Expr := #[]) : MetaM (LocalContext × Array Expr) := do
  let mut ctx := Γ
  let mut xs : Array Expr := #[]
  for (n, ty) in ds do
    let id ← mkFreshFVarId
    ctx := ctx.mkLocalDecl id n (assign ((old.extract 0 xs.size).zip xs) ty)
    xs := xs.push (mkFVar id)
  return (ctx, xs)

/-- The terms of the atoms of the state `st` that another state of its shape has other values for, with their names: its
variables and the locals, then, one step more each, the statement's variables `data` that no atom is at, without and with the
pointers. -/
def generals (st : State) (data : Array Expr) : MetaM (Array (Array (Expr × Name))) := do
  let all := sepOf st.atoms
  let fields ← IO.mkRef (#[] : Array (Expr × Name))
  all.forEach fun e => do
    if let .app (.const c _) l := e then
      if l == st.locals && !(← fields.get).any (·.1 == e) then fields.modify (·.push (e, .mkSimple c.getString!))
  let base := (← st.vars.mapM fun y => return (y, ← y.fvarId!.getUserName)) ++ (← fields.get)
  let mut values := #[]
  let mut pointers := #[]
  for x in data do
    unless all.containsFVar x.fvarId! do continue
    let ty ← whnfR (← inferType x)
    let n ← x.fvarId!.getUserName
    if ty.isConstOf `Zig.Ptr then continue
    if (ty.find? (·.isConstOf `Zig.Ptr)).isSome then pointers := pointers.push (x, n)
    -- (an argument of its own in an atom: a value, not what the atom is about)
    else if st.atoms.any fun a => (if a.isAppOfArity `Zig.FAssn.up 1 then a.appArg! else a).getAppArgs.contains x then
      values := values.push (x, n)
  let mut out := #[base]
  unless values.isEmpty do out := out.push (base ++ values)
  unless pointers.isEmpty do out := out.push (base ++ values ++ pointers)
  return out

/-- The common state of the paths `as` at the label `l`, over `Γ`. `data`: the statement's variables; `starts`: the states where
the paths' parts start; `live`: the fields that the rest reads. -/
def stateAt (p : Prog) (Γ : LocalContext) (concl : Expr) (data : Array Expr) (l : Label) (live : NameSet) (as : Array Arrival)
    (starts : Array State) : MetaM State := do
  let .ctorInfo c ← getConstInfo l.name | throwError "`{l.name}` is no exit"
  let fields ← forallTelescope c.type fun xs _ => xs.mapM fun x => return (← x.fvarId!.getUserName, ← inferType x)
  let (Γs, xs) ← declare Γ ((fields.mapIdx fun i (_, ty) => (Name.mkSimple s!"v{i}", ty)).push (`s, mkConst p.locals))
  let (args, locals) := (xs.pop, xs.back!)
  let given : Array Row := (data.mapIdx fun i x => { term := x, vals := as.map (·.given[i]!) : Row }).filter fun r =>
    r.vals.any (· != r.term)
  let rows ← withLCtx Γs {} do
    let mut rows := #[]
    for f in p.fields do
      unless live.contains f do continue
      let proj := mkConst (p.locals ++ f)
      rows := rows.push { term := mkApp proj locals, vals := ← as.mapM fun a => a.goal.withContext (norm (mkApp proj a.locals)) : Row }
    for x in args, i in [0:args.size] do rows := rows.push { term := x, vals := as.map (·.args[i]!) }
    return rows
  let consts := literals l.rest
  let ofStart (st : State) : Expr → Expr := assign #[(st.locals, locals)]
  for st in starts do
    for gen in ← withLCtx st.ctx {} (generals st data) do
      let terms := gen.map (·.1)
      let types ← withLCtx st.ctx {} (terms.mapM inferType)
      let vals ← as.mapM (reshape? concl data · (terms.zip types) st.atoms)
      unless vals.all (·.isSome) do continue
      let vals := vals.map (·.get!)
      let (ctx, ys) ← declare Γs (gen.zip types |>.map fun ((_, n), ty) => (n, ty)) terms
      let m := terms.zip ys
      let new (e : Expr) : Expr := ofStart st (assign m e)
      let vars : Array Row := ys.mapIdx fun i y => { term := y, vals := vals.map (·[i]!) }
      -- (a variable that has the value of the statement's in every path is that one)
      let pinned := (gen.zip vars).filterMap fun ((x, _), y) =>
        if data.contains x && (((data.idxOf? x).map fun i => as.map (·.given[i]!)) == some y.vals) then some (y.term, x) else none
      let vars := vars.filter fun y => !pinned.any (·.1 == y.term)
      let atoms := st.atoms.map (assign pinned ∘ new)
      -- the facts of the start, and of a list for another one its length
      let lengths ← withLCtx ctx {} <| (gen.zip ys).filterMapM fun ((x, _), y) => do
        unless data.contains x && vars.any (·.term == y) && (← whnfR (← inferType y)).isAppOfArity ``List 1 do return none
        return some (← mkEq (← mkAppM ``List.length #[y]) (← mkAppM ``List.length #[x]))
      let old := lengths ++ st.facts.map fun φ => assign pinned (new φ)
      return ← withLCtx ctx {} do
        return { ctx, args, locals, vars := vars.map (·.term), atoms, facts := ← factsOf Γ as rows vars given old consts }
  let some paired ← pairAtoms Γ as | throwError "the paths at `{l.name}` have no common form"
  let (atoms, unknowns) ← (paired.mapM (meetTerm Γ (given.map fun r => (r.term, r.vals)) as)).run #[]
  let ds ← unknowns.mapM fun (y, _) => return ((← y.mvarId!.getDecl).userName, ← y.mvarId!.getType)
  let (ctx, ys) ← declare Γs ds
  let atoms := atoms.map (assign ((unknowns.map (·.1)).zip ys))
  let vars : Array Row := (unknowns.zip ys).map fun ((_, vals), y) => { term := y, vals }
  withLCtx ctx {} do
    return { ctx, args, locals, vars := ys, atoms,
             facts := ← factsOf Γ as rows vars given (starts.flatMap fun st => st.facts.map (ofStart st)) consts }

/-- The state `st` at the label `l` as the definition `E.br.at`; its parameters are the variables of `Γ` that it names. -/
def defText (ns : Name) (p : Prog) (Γ : LocalContext) (l : Label) (st : State) : MetaM String := withLCtx st.ctx {} do
  Retry.withFresh (st.vars) do
  let text := Retry.showTyped ns
  let e ← instantiateMVars (← st.assertion)
  let mut used := Lean.collectFVars {} e
  let mut ghosts : Array Expr := #[]
  for d in Γ.decls.toArray.reduceOption.reverse do
    if used.fvarSet.contains d.fvarId then
      ghosts := ghosts.push d.toExpr
      used := Lean.collectFVars used (← instantiateMVars d.type)
  let binder (x : Expr) : MetaM String := return s!"({← x.fvarId!.getUserName} : {← text (← inferType x)})"
  let binders := (← (ghosts.reverse ++ st.args).mapM binder) ++ #[s!"(s : {← text (mkConst p.locals)})"]
  let vars ← st.vars.mapM fun y => return s!"  FAssn.ex fun {← y.fvarId!.getUserName} : {← text (← inferType y)} =>\n"
  let facts ← st.facts.mapM fun φ => return if φ.isArrow then s!"({← text φ})" else ← text φ
  let atoms ← st.atoms.mapM text
  let facts := if facts.isEmpty then "" else s!"⟪{" ∧\n      ".intercalate facts.toList}⟫{if atoms.isEmpty then "" else " ⋆\n    "}"
  return s!"/-- The state at the label `{relName ns l.name}`, where several paths meet. -/\n\
    @[fsym_inv] def {relName ns l.name}.at {" ".intercalate binders.toList} : FAssn :=\n\
    {String.join vars.toList}  {facts}{" ⋆\n    ".intercalate (atoms.map paren).toList}\n"

/-- The states at the labels of the program `body` where several paths meet, as text. It is walked from `start`, in the
logic of `concl`, against the postcondition `Q`; `after`: the fields that `Q` reads; `fsym`: the walk. Where the paths have
no common state, each goes on alone, as it does in `fsym`; such a label comes with the reason in place of a state. -/
def states (ns : Name) (concl : Expr) (p : Prog) (Γ₀ : LocalContext) (body : Expr) (start : State) (Q : Expr) (after : NameSet)
    (fsym : String) : MetaM (Array (Name × Except String String)) := withLCtx Γ₀ {} do
  let params := Γ₀.decls.toArray.reduceOption.filter (!·.isImplementationDetail) |>.map (·.toExpr)
  let data ← params.filterM fun x => return !(← isProp (← inferType x))
  let (body, labels) ← (p.cut params body pure).run #[]
  if labels.isEmpty then return #[]
  let (_, live) ← (p.live body (({} : NameMap NameSet).insert .anonymous after)).run {}
  let res ← mkAppM ``Prod #[mkConst p.exits, mkConst p.locals]
  let assn := mkConst `Zig.FAssn
  withLCtx start.ctx {} <| withLocalDeclD `Stop (← mkForallFVars data (← mkArrow res assn)) fun stop => do
  let .inductInfo exits ← getConstInfo p.exits | throwError "`{p.exits}` is no type of exits"
  let post ← withLocalDeclD `r res fun r => do
    let minors ← exits.ctors.toArray.mapM fun c => do
      forallTelescope (← getConstInfo c).type fun xs _ => do
        let v ← mkAppM ``Prod.mk #[mkAppN (mkConst c) xs, ← mkAppM ``Prod.snd #[r]]
        mkLambdaFVars xs (← if labels.any (·.name == c) then pure (mkApp (mkAppN stop data) v) else whnfR (Q.beta #[v]))
    let motive := .lam `_r (mkConst p.exits) assn .default
    mkLambdaFVars #[r] (mkAppN (mkConst (p.exits ++ `casesOn) [← getLevel assn]) (#[motive, ← mkAppM ``Prod.fst #[r]] ++ minors))
  -- (the labels' states are over the statement's variables and `Stop`)
  let Γ := Γ₀.addDecl (← stop.fvarId!.getDecl)
  let walk (P c s : Expr) (Q := post) : MetaM (Array Arrival) := do
    let g ← mkFreshExprSyntheticOpaqueMVar (← tripleLike concl P (← mkAppM ``StateT.run #[c, s]) Q)
    arrivals ns g.mvarId! stop fsym
  let mut arrived := (← walk (← start.assertion) body start.locals).map (·, start)
  let mut out := #[]
  for l in labels do
    let here := arrived.filter (·.1.label == l.name)
    let st? ← if here.size < 2 then pure none else do
      let starts := here.foldl (init := #[]) fun ss (_, st) => if ss.any (·.locals == st.locals) then ss else ss.push st
      try some <$> stateAt p Γ concl data l ((live.find? l.name).getD {}) (here.map (·.1)) starts
      catch ex =>
        out := out.push (l.name, .error (← reasonOf ex))
        pure none
    if let some st := st? then
      out := out.push (l.name, .ok (← defText ns p Γ l st))
      let new ← withLCtx st.ctx {} do walk (← st.assertion) (l.rest.beta st.args) st.locals
      arrived := arrived ++ new.map (·, st)
    else
      for (a, st) in here do
        let own (e : Expr) := e.replaceFVars data a.given
        let new ← a.goal.withContext do walk a.pre ((own l.rest).beta a.args) a.locals (own post)
        arrived := arrived ++ new.map (·, st)
  return out

/-- The environment with the definitions `text`, in the namespace `ns`. -/
def withDefs {α : Type} (ns : Name) (text : String) (k : MetaM α) : MetaM α := do
  let src := s!"namespace {ns}\n{opens}\nset_option linter.unusedVariables false\n{text}\nend {ns}\n"
  let (env, msgs) ← Lean.Elab.process src (← getEnv) (({} : Options).setBool `Elab.async false) (some "<air2lean-invgen joins>")
  for m in msgs.toList do
    if m.severity == .error then throwError "the states do not elaborate: {← m.data.toString}"
  withEnv env k

/-- Whether the contract `c` is a condition, a definition `def c … : Prop` over variables of the statement and of the loop (by their names):
what is known of them where the function reaches its loop. -/
def isCondition (c : Name) : MetaM Bool := do
  let .defnInfo d ← getConstInfo c | return false
  forallTelescope d.type fun xs ty => return !xs.isEmpty && ty.isProp

/-- The states at the joins of the function of the statement `rule`, and of the loops that it runs by a registered
invariant, checked by one walk of the function; `contracts`: of the functions that it calls, and conditions (`isCondition`). -/
def define (ns rule : Name) (contracts : Array Name) : MetaM (Array (Name × Except String String)) := do
  let text (e : Expr) : MetaM String := withOptions (fun o => pp.funBinderTypes.set o true) (Retry.showTyped ns e)
  let conds ← contracts.filterM isCondition
  let rules := contracts.filter (!conds.contains ·)
  let fsym := if rules.isEmpty then "fsym" else s!"fsym [{", ".intercalate (rules.map (s!"@{·}")).toList}]"
  let some out ← withStatement rule fun ps qs concl => do
      let some (P, cmd, Q) := tripleParts? concl | throwError "a statement `{rule}` that is not a triple"
      let cmd := cmd.headBeta
      let some F := cmd.getAppFn.constName? | throwError "a statement `{rule}` whose command is not a call"
      let some code ← codeOf? F | throwError "a function `{F}` without code"
      let code := code.beta cmd.getAppArgs
      let some run := code.find? fun e => e.isAppOfArity ``StateT.run' 6 && !(e.getArg! 4).hasLooseBVars
        | throwError "a function that does not run over its locals"
      let some locals := (run.getArg! 0).constName? | throwError "locals that are not a structure"
      let some exits := (run.getArg! 3).constName? | throwError "exits that are no type"
      let p : Prog := { exits, locals, fields := getStructureFields (← getEnv) locals }
      let Γ ← getLCtx
      -- the loops first: the walks of the function's own body go through them
      let loops ← (← loopApps code).flatMapM fun (body, again) => do
        try loopStates ns concl p body again code ps qs conds fsym
        catch ex => return #[(body, .error (← reasonOf ex))]
      let ret := exits ++ `ret
      let init := run.getArg! 5
      let start : State := { ctx := Γ, args := #[], locals := init, vars := #[], facts := #[], atoms := conjuncts P }
      let inner := String.join (loops.filterMap (·.2.toOption)).toList
      let out := loops ++ (← withDefs ns inner do states ns concl p Γ (run.getArg! 4) start (← returned p ret Q) {} fsym)
      let defs := out.filterMap fun (_, d) => d.toOption
      if defs.isEmpty then return out
      -- the walk of the function with the states
      let tbinders ← Retry.stmtBinders text (ps ++ qs) (← (ps ++ qs).filterM fun v => do isProp (← inferType v))
      let check := String.join (defs.map (· ++ "\n")).toList ++
        s!"set_option fsym.report true in\ntheorem {relName ns F}.run {tbinders}:\n    \
          {← tripleHead text concl} ({← text P}) ({← text cmd}) ({← text Q}) := by\n  unfold {F}\n  {fsym}\n"
      IO.FS.writeFile s!"/tmp/p09js-check-{F}.lean" check -- DEBUG
      if let some r := (← stepResiduals ns check)[0]? then
        throwError "the walk of `{relName ns F}` with the states leaves \
          `{((r.getObjValD "goal").getObjValAs? String "text").toOption.getD ""}`"
      return out
    | throwError "`{rule}` is no statement"
  return out
where
  /-- The postcondition `Q` of a function at the exits of its body: a returned value, and no other exit. -/
  returned (p : Prog) (ret : Name) (Q : Expr) : MetaM Expr := do
    withLocalDeclD `r (← mkAppM ``Prod #[mkConst p.exits, mkConst p.locals]) fun r => do
      let .inductInfo i ← getConstInfo p.exits | throwError "`{p.exits}` is no type of exits"
      let assn := mkConst `Zig.FAssn
      let minors ← i.ctors.toArray.mapM fun c => do
        forallTelescope (← getConstInfo c).type fun xs _ => do
          mkLambdaFVars xs (if c == ret then Q.beta #[xs[0]?.getD (mkConst ``Unit.unit)] else mkLift (mkConst ``False))
      mkLambdaFVars #[r] (mkAppN (mkConst (p.exits ++ `casesOn) [← getLevel assn])
        (#[.lam `_r (mkConst p.exits) assn .default, ← mkAppM ``Prod.fst #[r]] ++ minors))
  /-- The states in the loop body `body`, walked from its invariant. -/
  loopStates (ns : Name) (concl : Expr) (p : Prog) (body again : Name) (code : Expr) (ps qs : Array Expr) (conds : Array Name) (fsym : String) :
      MetaM (Array (Name × Except String String)) := do
    let env ← getEnv
    let (inv, post) := (body ++ `inv, body ++ `post)
    unless env.contains inv && env.contains post do return #[]
    let some bodyCode ← codeOf? body | throwError "a loop body `{body}` without code"
    let assigned ← Retry.assigned body (p.locals ++ `mk) p.fields p.locals
    let (args, _) ← Retry.entry body code p.fields assigned p.locals
    withLocalDeclD `s0 (mkConst p.locals) fun s0 => withLocalDeclD `s (mkConst p.locals) fun s => do
      -- the definition's parameters: the body's, the statement's variables by their names, the locals
      let names (c : Name) : MetaM (Array Name) := return (← inferType (mkConst c)).getForallBinderNames.toArray
      let known := ((← names body).zip args).push (`s0, s0) ++ (← (ps ++ qs).mapM fun v => return (← v.fvarId!.getUserName, v))
      let given (c : Name) (names : Array Name) : MetaM Expr := mkAppN (mkConst c) <$> names.mapM fun n =>
        match known.find? (·.1 == n) with
        | some (_, v) => pure v
        | none => throwError "the parameter {n} of `{c}` is no variable of the statement or of the loop"
      let at' (c : Name) (last : Expr) : MetaM Expr := return .app (← given c (← names c).pop) last
      -- (the conditions, as hypotheses)
      let φs ← conds.flatMapM fun c => do
        let φ ← given c (← names c)
        return ands ((← unfoldDefinition? φ).getD φ).headBeta
      withLocalDeclsD (φs.mapIdx fun i φ => (.mkSimple s!"given{i}", fun _ => pure φ)) fun _ => do
      let Γ ← getLCtx
      let P ← at' inv s
      let some d := env.find? inv | unreachable!
      let taken := Γ.decls.toArray.reduceOption.map (·.userName)
      Retry.openConn taken (d.value!.beta P.getAppArgs) #[] #[] #[] fun facts atoms vars => do
        let facts := facts.flatMap ands
        let start : State := { ctx := ← getLCtx, args := #[], locals := s, vars, facts, atoms }
        let Q ← withLocalDeclD `r (← mkAppM ``Prod #[mkConst p.exits, mkConst p.locals]) fun r => do
          let .inductInfo i ← getConstInfo p.exits | throwError "`{p.exits}` is no type of exits"
          let assn := mkConst `Zig.FAssn
          let s' ← mkAppM ``Prod.snd #[r]
          let minors ← i.ctors.toArray.mapM fun c => do
            forallTelescope (← getConstInfo c).type fun xs _ => do
              let l := mkAppN (mkConst c) xs
              let goesOn := (← whnf (mkApp (mkConst again) l)).isConstOf ``true
              mkLambdaFVars xs (← if goesOn then at' inv s' else do at' post (← mkAppM ``Prod.mk #[l, s']))
          mkLambdaFVars #[r] (mkAppN (mkConst (p.exits ++ `casesOn) [← getLevel assn])
            (#[.lam `_r (mkConst p.exits) assn .default, ← mkAppM ``Prod.fst #[r]] ++ minors))
        let reads := [inv, post].foldl (init := ({} : NameSet)) fun m c =>
          (p.reads ((env.find? c).get!.value!)).foldl (·.insert ·) m
        states ns concl p Γ (bodyCode.beta args) start Q reads fsym
  /-- The conjuncts of `φ`. -/
  ands : Expr → Array Expr
    | .app (.app (.const ``And _) a) b => ands a ++ ands b
    | φ => #[φ]

/-- The generated file with the states at the joins of the functions of the statements `joins` (`module`, `ns`, `specs`,
`contracts`, `fingerprints`, `generator` and `inputs` as `Air2Lean.InvGen.generate`'s), and the statements without one. -/
def generate (module ns : Name) (generator inputs : Json) (specs contracts joins : Array Name)
    (fingerprints : Array (String × String)) : MetaM (String × Array (String × String)) := do
  let mut defs := #[]
  let mut records := #[]
  let mut skipped := #[]
  for rule in joins do
    let some F ← withStatement rule fun _ _ concl => return (tripleParts? concl).bind (·.2.1.headBeta.getAppFn.constName?)
      | throwError "`{rule}` is no statement"
    let some F := F | throwError "a statement `{rule}` whose command is not a call"
    let f := relName ns F
    let some (_, fp) := fingerprints.find? (·.1 == f) | throwError "no fingerprint of {f}"
    let head : List (String × Json) := [("function", Json.str f), ("fingerprint", Json.str fp), ("statement", Json.str rule.toString)]
    let r : Except String (Array (Name × Except String String)) ← withCurrHeartbeats <| tryCatchRuntimeEx
      (return .ok (← define ns rule contracts)) fun ex => return .error (← reasonOf ex)
    match r with
    | .ok out =>
      records := records.push (Json.mkObj (head ++ [("labels", Json.arr (out.map fun (l, d) => Json.mkObj
        ([("label", Json.str (relName ns l))] ++ match d with | .ok _ => [] | .error why => [("none", Json.str why)])))]))
      defs := defs ++ out.filterMap fun (_, d) => d.toOption
    | .error why =>
      records := records.push (Json.mkObj (head ++ [("none", Json.str why)]))
      skipped := skipped.push (f, why)
  let body := s!"import {module}\n\
    {String.join ((specs.toList.filter (· != module)).map (s!"import {·}\n"))}\
    import ZigLean.Sep.Fsym.AutoAttr\n\n\
    /-!\n\
    Generated by `air2lean-invgen` (`docs/invariant-synthesis.md`) from `{module}`: do not edit.\n\
    Untrusted: the proofs that use these definitions are checked by the kernel.\n\
    -/\n\n\
    set_option linter.unusedVariables false\n\n\
    namespace {ns}\n\
    {opens}\n\n\
    {"\n".intercalate defs.toList}\n\
    end {ns}\n"
  let record := Json.mkObj [
    ("version", (3 : Nat)), ("generator", generator), ("inputs", inputs),
    ("module", module.toString), ("namespace", ns.toString), ("loops", Json.arr #[]), ("joins", Json.arr records),
    ("output", Air2Lean.Revision.sha256 body.toUTF8),
    ("specs", Json.arr (specs.map (Json.str ·.toString))),
    ("contracts", Json.arr (contracts.map (Json.str ·.toString)))]
  return (s!"-- air2lean-invgen: {record.compress}\n" ++ body, skipped)

end Air2Lean.InvGen.Join
