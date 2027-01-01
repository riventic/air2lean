import ZigLean.Basic
import Lean

/-!
# Data reported by `fsym`

The executor supplies origins; this module collects and renders them without running proof
search. Temporary goal tags belong to Lean's metavariable state, so restoring a failed rule
also restores its attribution. The tags are removed before goals are returned to the caller.
-/

register_option fsym.report : Bool := {
  defValue := false
  descr := "emit a versioned JSON report of fsym's residual goals"
}

namespace Zig.Auto

/-- The program `f` after a command with several paths (a function of the command's result): a path
whose program is `atJoin n f v` has ended, and waits for the other paths of the join `n`. The mark `0`
is a join point of the program (`have k := f; if c then … k v … else k w`) that no walk has opened.

An abbreviation to the kernel alone: where the walk drops a mark, the kernel compares `atJoin n f v` with `f v`, a
`match` on the path's result. It would unfold the `match` first (a matcher is an abbreviation), then the `if` in its arm,
and evaluate the condition, a test of items read from memory, before it opens the mark. -/
abbrev atJoin {α : Type u} (_n : Nat) (f : α) : α := f

set_option allowUnsafeReducibility true in
attribute [semireducible] atJoin

/-- The command that a path runs where it ends at a label with a registered state (`@[fsym_inv]`, `E.br.at`):
it does nothing, and its rule has the state as its pre- and its postcondition. So the path shows the state as it shows
the precondition of any command, and the rest of the program starts from it. -/
@[irreducible] def atLabel {m : Type u → Type v} [Monad m] : m PUnit := pure ⟨⟩

theorem atLabel_bind {m : Type u → Type v} [Monad m] [LawfulMonad m] {α : Type u} (n : Nat) (c : m α) :
    (atLabel >>= fun u => atJoin n (fun _ : PUnit => c) u) = c := by
  unfold atLabel; exact pure_bind _ _

open Lean in
/-- The marks of the joins removed (`atJoin n f` is `f`). -/
partial def unmark (e : Expr) : Expr :=
  if (e.find? (·.isConstOf ``atJoin)).isNone then e else
    e.replace fun s => if s.isAppOf ``atJoin && s.getAppNumArgs ≥ 3 then
        some (mkAppN (unmark (s.getArg! 2)) (s.getAppArgs[3:].toArray.map unmark)).headBeta
      else none

end Zig.Auto

namespace Zig.Auto.Report

open Lean Meta Elab Tactic

/-- A term for display, with a separately accessible constant head. The text is Lean pretty
printing, not a serialization of the expression. -/
structure Term where
  head : Option String
  text : String
  deriving Inhabited, BEq, ToJson

def term (e : Expr) : MetaM Term := do
  let e ← instantiateMVars e
  return { head := e.getAppFn.constName?.map toString, text := (← ppExpr e).pretty }

/-- An unknown of an atom that a plan missed (P09-E3): its display name (`?u0`, …, as in the
atom's text) and its type. -/
structure Unknown where
  name : String
  type : Term
  deriving Inhabited, BEq, ToJson

/-- An atom that a plan missed, with the unknowns that the plan left in it (`noteWanted`). -/
structure Missing where
  atom : Term
  unknowns : Array Unknown
  deriving Inhabited, BEq, ToJson

/-- A rule whose precondition had no plan in the state (P09-E3): the rule, and the atoms of
its precondition that no atom of the state provided. -/
structure Plan where
  rule : Term
  missing : Array Missing
  deriving Inhabited, BEq, ToJson

/-- The AIR instruction of a residual's command (P08, ledger #residual-air-site): the generated
binder of the command's result (`i<id>`/`_i<id>`, `inst` its canonical instruction ID) and the
locals structure of the generated function the same step packs it with (`locals`, which names
the function and so the ID space). A command that ends its block has no binder: the error of a
generated `throw` carries both (`Zig.Error.site`), and a loop's body is named after its
instruction (`tailSite?`). A field that the program does not determine is null, and
`reason` says why: `no_continuation` (another command that ends its block), `unnamed_binder` (the
binder is not a generated one: a hand-written command, or a rewrite that did not keep the
name), `unknown_function` (no locals packed with it). A binder
`i<id>` claims the generated convention: hand-written normal forms of generated bodies that use
it (`IoCond.sbodyOf`) name the instructions of the translation they were written from. -/
structure AirSite where
  inst : Option Nat := none
  binder : Option String := none
  locals : Option String := none
  reason : Option String := none
  deriving Inhabited, BEq, ToJson

/-- A generated instruction binder `i<id>` or `_i<id>`: its canonical instruction ID. -/
def instBinder? (n : Name) : Option Nat :=
  match n with
  | .str .anonymous s =>
    let ds := match s.toList with
      | '_' :: 'i' :: ds => ds
      | 'i' :: ds => ds
      | _ => []
    if ds.isEmpty || !ds.all Char.isDigit then none else ds.asString.toNat?
  | _ => none

/-- `b` packs the value of the enclosing binder with a state, `pure (x, s)` for that binder `x`
(loose bound variable 0): the step `StateT.run` makes of a generated command. -/
def packsBound (b : Expr) : Bool :=
  let b := b.consumeMData
  b.isAppOfArity ``Pure.pure 4 &&
    let v := (b.getArg! 3).consumeMData
    v.isAppOfArity ``Prod.mk 4 && (v.getArg! 2).consumeMData == .bvar 0

/-- The first bind satisfying `p` on the head spine of `e` (through the commands of binds,
`StateT.run`, `StateT.lift` and maps: the walk's head, never a term elsewhere and never under a
binder). -/
partial def spineBind? (p : Expr → Bool) (e : Expr) : Option Expr :=
  let e := e.consumeMData
  if e.isAppOfArity ``Bind.bind 6 then
    if p e then some e else spineBind? p (e.getArg! 4)
  else if e.isAppOfArity ``StateT.run 5 then spineBind? p (e.getArg! 3)
  else if e.isAppOfArity ``StateT.lift 5 then spineBind? p (e.getArg! 4)
  else if e.isAppOfArity ``Functor.map 6 then spineBind? p (e.getArg! 5)
  else none

/-- The locals of the function the command bound to `n` runs in, read from the same step: on
the head spine of the continuation's body, `n` is packed with that function's state,
`pure (n, s) >>= fun n => …` (the shape `StateT.run` of a generated `let n ← c` takes), and the
state `σ` of the pair is a structure. Any other body (normalized further, a `Zig.Result`
function) gives none. -/
def localsOf (n : Name) (body : Expr) : MetaM (Option Name) := do
  let some b := spineBind? (fun b => packsBound (b.getArg! 4)) body | return none
  let .lam m ty _ _ := (b.getArg! 5).consumeMData | return none
  if m != n || ty.hasLooseBVars then return none
  let ty ← whnfR ty
  unless ty.isAppOfArity ``Prod 2 do return none
  let .const σ _ := (ty.getArg! 1).consumeMData.getAppFn | return none
  return if isStructure (← getEnv) σ then some σ else none

/-- A generated loop body `<fn>.loop<id> …`, with its loop's instruction ID. -/
def loopBody? (e : Expr) : Option (Expr × Nat) := do
  let .const (.str _ s) _ := e.getAppFn | none
  guard (s.startsWith "loop")
  return (e, ← (s.drop 4).toString.toNat?)

/-- The site that a generated command carries itself (`AirSite`): the instruction and locals of the
error it throws (`Zig.Error.site`), or of a loop, whose body is a definition `<fn>.loop<id>` over
the function's locals. -/
def tailSite? (program : Expr) : MetaM (Option AirSite) := do
  let structure? (ty : Expr) : MetaM (Option String) := do
    let .const σ _ := ty.consumeMData.getAppFn | return none
    return if isStructure (← getEnv) σ then some σ.toString else none
  let site (id : Nat) (locals : Option String) : AirSite :=
    { inst := id, locals, reason := if locals.isNone then "unknown_function" else none }
  if program.getAppFn.isConst && program.getAppNumArgs > 0 then
    let e := program.appArg!.consumeMData
    if e.isAppOfArity ``Zig.Error.site 3 then
      let some id := (e.getArg! 1).nat? | return none
      return some (site id (← structure? (e.getArg! 0)))
  -- the loop itself, below the steps' `StateT.run` and lifts (one of each at most)
  let peel (e : Expr) (f : Name) (n i : Nat) := if e.isAppOfArity f n then (e.getArg! i).consumeMData else e
  let loop := peel (peel program ``StateT.lift 5 4) ``StateT.run 5 3
  unless loop.isAppOf ``Zig.loop do return none
  let some (body, id) := loop.getAppArgs.findSome? loopBody? | return none
  let ty ← whnfR (← inferType body)
  return some (site id (← if ty.isAppOf ``StateT then structure? (ty.getArg! 0) else pure none))

/-- The AIR site of the command `program` in the goal `t` (`AirSite`): its own (`tailSite?`), else
that of the continuation of the bind on the head spine of one of `t`'s arguments whose command is
`program`, else of `program` itself when it is a bind. -/
def airSite (t program : Expr) : MetaM AirSite := do
  let program := (← instantiateMVars program).consumeMData
  if let some site ← tailSite? program then return site
  let own := if program.isAppOfArity ``Bind.bind 6 then some program else none
  let isCmd (e : Expr) := (e.getArg! 4).consumeMData == program
  let some e := (t.getAppArgs.findSome? (spineBind? isCmd)).orElse fun _ => own
    | return { reason := "no_continuation" }
  let k := e.getArg! 5
  let .lam n _ body _ := k.consumeMData | return { reason := "no_continuation" }
  let locals := (← localsOf n body).map toString
  match instBinder? n with
  | some id => return { inst := id, binder := n.toString, locals,
                        reason := if locals.isNone then "unknown_function" else none }
  | none => return { binder := n.toString, locals, reason := "unnamed_binder" }

/-- Where a residual was generated. `program` is the command at that point, not the entry's
whole program; `rule` includes the arguments of a caller-supplied rule. `plans` are the rules
of the stopped step whose precondition had no plan (only at a stop with no rule). `air` is
the command's instruction (only with a command). -/
structure Origin where
  judgment : Option String
  source : Term
  program : Option Term
  rule : Option Term
  condition : String
  reason : String
  plans : Array Plan := #[]
  air : Option AirSite := none
  deriving Inhabited

/-- `plans` and `air` are left out when empty: optional keys of schema version 1. -/
instance : ToJson Origin where
  toJson o := Json.mkObj <|
    [("judgment", toJson o.judgment), ("source", toJson o.source), ("program", toJson o.program),
     ("rule", toJson o.rule), ("condition", toJson o.condition), ("reason", toJson o.reason)] ++
    (if o.plans.isEmpty then [] else [("plans", toJson o.plans)]) ++
    (match o.air with | some a => [("air", toJson a)] | none => [])

structure Residual where
  index : Nat
  goal : Term
  origin : Origin
  deriving Inhabited, ToJson

/-- A postcondition that the walk inferred (P09-E2): of the goal (`kind` `return`: the
strongest post of the program's returns) or of a loop with a registered invariant and no
registered exit post (`kind` `loop_exit`, `program` the loop: the strongest post of its step's
exits). -/
structure Post where
  kind : String
  program : Option Term
  post : Term
  deriving Inhabited, ToJson

/-- Schema version 1. Array indices are local to this report; metavariable names are not IDs. -/
structure Result where
  schemaVersion : Nat := 1
  status : String
  residuals : Array Residual
  posts : Array Post := #[]
  deriving Inhabited

/-- `posts` is left out when it is empty: the key is optional in schema version 1. -/
instance : ToJson Result where
  toJson r := Json.mkObj <|
    [("schemaVersion", toJson r.schemaVersion), ("status", toJson r.status),
     ("residuals", toJson r.residuals)] ++
    (if r.posts.isEmpty then [] else [("posts", toJson r.posts)])

def line (r : Result) : String := "fsym-report " ++ (toJson r).compress

private structure Entry where
  originalTag : Name
  origin : Origin

/-- An unknown postcondition to report once the run ends: its kind and the loop it belongs to. -/
private structure PostEntry where
  post : MVarId
  kind : String
  program : Option Expr

private structure Collector where
  entries : IO.Ref (Std.HashMap Name Entry)
  posts : IO.Ref (Array PostEntry)
  tagPrefix : Name

private initialize collectors : IO.Ref (Std.HashMap Nat Collector) ← IO.mkRef {}
private initialize nextCollector : IO.Ref Nat ← IO.mkRef 0

private def current : CoreM (Option Collector) := do
  let id := (← getOptions).get `fsym.report.collector (0 : Nat)
  if id == 0 then return none
  return (← collectors.get).get? id

/-- A report is being collected: the executor renders report data only then. -/
def active : CoreM Bool := return (← current).isSome

/-- A missed atom `r` (`abstractMVars` of the atom: a `fun` over its unknowns) for display,
its unknowns named `?u0`, `?u1`, … in their order. -/
def missing (r : AbstractMVarsResult) : MetaM Missing := do
  let rec go (i : Nat) (e : Expr) (us : Array Unknown) : MetaM Missing := do
    match i, e with
    | i + 1, .lam _ ty b _ =>
      let n := Name.mkSimple s!"?u{r.numMVars - (i + 1)}"
      let u := { name := n.toString, type := ← term ty }
      withLocalDeclD n ty fun x => go i (b.instantiate1 x) (us.push u)
    | _, e => return { atom := ← term e, unknowns := us }
  go r.numMVars r.expr #[]

/-- A rule whose precondition had no plan, for display (`rule` as the caller passed it). -/
def plan (rule : Expr) (missed : Array AbstractMVarsResult) : MetaM Plan := do
  return { rule := ← term rule, missing := ← missed.mapM missing }

/-- Report the unknown postcondition `post` once the run ends, if the walk determines it
(P09-E2). `program` is the loop of a `loop_exit` post. -/
def notePost (post : MVarId) (kind : String) (program : Option Expr := none) : MetaM Unit := do
  let some c ← current | return
  c.posts.modify (·.push { post, kind, program })

/-- These labels are metadata, not names callers can use to find goals. Leave Lean's
user-name lookup table alone while they are installed. -/
private def setLabel (g : MVarId) (tag : Name) : MetaM Unit :=
  modify fun s => { s with mctx := s.mctx.setMVarUserNameTemporarily g tag }

private def cleanup (c : Collector) : MetaM Unit := do
  let entries ← c.entries.get
  if entries.isEmpty then return
  for (g, decl) in (← getMCtx).decls do
    if let some e := entries.get? decl.userName then setLabel g e.originalTag
  c.entries.set {}

/-- Keep the caller's original label even when a nested collection replaces an origin. -/
private def remember (c : Collector) (g : MVarId) (origin : Origin) : MetaM Unit := do
  let old ← g.getTag
  let originalTag := ((← c.entries.get).get? old).map (·.originalTag) |>.getD old
  let tag := Name.num c.tagPrefix (← c.entries.get).size
  c.entries.modify (·.insert tag { originalTag, origin })
  setLabel g tag

/-- Attach an origin only to residuals actually returned by a step. Formatting is performed
only inside a report collection. Goal tags make this survive successful state replacement and
disappear with an abandoned speculative branch. -/
def record (source : MVarId) (goals : List MVarId) (reason condition : String)
    (program : Option Expr := none) (rule : Option Expr := none) (plans : Array Plan := #[]) :
    TacticM Unit := do
  if goals.isEmpty then return
  let some c ← current | return
  let mut origin? : Option Origin := none
  for g in goals do
    let old ← g.getTag
    -- A nested walk's more precise attribution takes precedence.
    if (← c.entries.get).contains old then continue
    let origin ← match origin? with
      | some o => pure o
      | none => source.withContext do
        -- without the marks of joins: a report is about the program that was given
        let t := unmark (← instantiateMVars (← source.getType))
        let program ← program.mapM fun e => return unmark (← instantiateMVars e)
        return {
          judgment := t.getAppFn.constName?.map toString
          source := ← term t
          program := ← program.mapM (fun e => do term e)
          rule := ← rule.mapM (fun e => do term e)
          condition
          reason
          plans
          air := ← program.mapM (fun e => airSite t e) }
    origin? := some origin
    remember c g origin

def leave (source : MVarId) (goals : List MVarId) (reason condition : String)
    (program : Option Expr := none) (rule : Option Expr := none) (plans : Array Plan := #[]) :
    TacticM (List MVarId) := do
  record source goals reason condition program rule plans
  return goals

/-- The posts noted in the run that it determined: an unknown restored away by backtracking
(no longer declared) or left undetermined is not reported. -/
private def finishPosts (c : Collector) : MetaM (Array Post) := do
  let mut out := #[]
  for e in ← c.posts.get do
    let some decl := (← getMCtx).findDecl? e.post | continue
    unless ← e.post.isAssigned do continue
    let v ← instantiateMVars (mkMVar e.post)
    if v.hasExprMVar then continue
    out := out.push (← withLCtx decl.lctx decl.localInstances do
      return { kind := e.kind, program := ← e.program.mapM term, post := ← term v })
  return out

private def finish (c : Collector) (goals : List MVarId) : TacticM Result := do
  -- Read every origin before removing labels: a goal may occur more than once in the list.
  let origins ← goals.mapM fun g => do
    let some e := (← c.entries.get).get? (← g.getTag)
      | throwError "fsym report: residual goal has no origin"
    return e.origin
  cleanup c
  let mut out := #[]
  for (g, origin) in goals.zip origins do
    out := out.push { index := out.size, goal := ← g.withContext (term (← g.getType)), origin }
  return { status := if out.isEmpty then "complete" else "stopped", residuals := out,
           posts := ← finishPosts c }

/-- Collect one run. This neither emits a message nor changes which goals the walk returns. -/
def collect (run : TacticM (List MVarId)) : TacticM (List MVarId × Result) := do
  let parent ← current
  let id ← nextCollector.modifyGet fun n => (n + 1, n + 1)
  let c : Collector := { entries := ← IO.mkRef {}, posts := ← IO.mkRef #[],
                         tagPrefix := Name.num `fsym.report.goal id }
  collectors.modify (·.insert id c)
  try
    let (goals, report) ← withOptions (·.set `fsym.report.collector id) do
      let goals ← run
      return (goals, ← finish c goals)
    if let some parent := parent then
      for (g, residual) in goals.zip report.residuals.toList do
        remember parent g residual.origin
      parent.posts.modify (· ++ (← c.posts.get))
    return (goals, report)
  finally
    cleanup c
    collectors.modify (·.erase id)

/-- A human-readable stop message; a JSON-reporting walk emits just its report. -/
def stopMessage (msg : MessageData) : TacticM Unit := do
  unless (← current).isSome do logInfo msg

end Zig.Auto.Report
