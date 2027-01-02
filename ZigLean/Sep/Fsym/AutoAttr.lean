import Lean.Elab.Command
import Lean.Meta.Tactic.Simp.RegisterCommand

/-!
# Registries of the full-state symbolic executor (`fsym`, `docs/proof-automation.md`)

* `@[fsym]` marks a **step rule**: a theorem whose conclusion is a triple about one command `c`:
  total (`FTotalTriple P c Q`, every backend) or partial (`FTriple P c Q`: `FLogic.partial` and the
  concurrent `CTriple` backend, where it executes `ConcM.liftMem c`), or a thread's
  (`FTTotalTriple`, `FTTriple`: the thread backend, where the sequential ones apply too, with
  the locality of their command), or a `WP` of a thread's run in a protocol (`P.WP t c Q G m n`:
  only in a `WP` walk, keyed by the head of `c` through `StateT.run`). `fsym` tries the
  rules whose command unifies with the command it executes; the rule's hypotheses become side
  goals (blocks, providers, arithmetic), solved by `fsym`'s solvers. On a theorem `EncField T U o get
  set` it marks a **view of a value's bytes at another element type**: the field rules
  (`FTotalTriple.encField_load`/`_store`) find it where `T` is not a struct (`Auto.lean`
  `encView?`).
  It also marks a **pure lemma** `… → K …`: a theorem that concludes a proposition `K` which is
  neither a triple nor the solver's own (an equation, an order, a connective). A pure goal `K …`
  (a postcondition's fact, a rule's side goal) that no hypothesis states is closed by a lemma
  whose conclusion unifies with it and whose premises the solver proves (`pureLemma`).
* `@[fsym_atom]` marks an assertion constant that `fsym` must not unfold in a precondition
  (library atoms such as `Junk`; a user may mark an opaque representation predicate).
* `@[fsym_provider]` marks a **provider lemma** `AddrOf b A X`/`Reaches b k X` of an atom `X`
  (the address or the extent of the block of memory that `X` owns), or of another provider
  kind (a constant `K` with `K.of_within`: `Live`, `Active`, `ReadsAt`, `ThreadLocal`,
  `OwnsPtr`, …): side goals of rules.
* `@[fsym_facts]` marks a **facts lemma** `AtomFacts X φ` or `MemFacts X φ`: the pure facts `φ`
  that an assertion `X` implies (the block, offset and alignment of an owned pointer), or that
  it implies in a memory that holds it (`X` an atom or a pair `X₁ ⋆ X₂`). `fsym` adds the facts of the
  precondition's atoms when it needs more facts (a rule's side goal, an `if`, a panic).
* `@[fsym_plan]` marks a **range law** `X … lo m … ⋆ X … m hi … = X … lo hi …` (byte-range
  claims, `bclaim_split`): when `fsym` closes an update `EUpd P Q`, after regions and shares, it
  carves each range atom of `Q` out of a state atom of the same head that covers it, joining
  adjacent state atoms first when none does. The laws are data (a declared table checked when
  the attribute is added), not code `fsym` evaluates. A head with a law is an atom (never unfolded).
  It also marks a **sum law** `X … (a + b) … = X … a … ⋆ X … b …` (counted atoms: `credits_add`,
  `spent_add`): at the same point `fsym` joins the state's atoms of `X` and splits off each count
  that `Q` names (the credits of a call from the credits held; the receipts of the calls as one sum).
* `@[fsym_drop]` marks a **drop lemma** `EUpd (X ⋆ R) R`: an atom `X` of the state that the
  postcondition does not use is forgotten (knowledge, claims).
* `@[fsym_view]` marks a **view lemma** `EUpd X Y`: the atom `X` seen as `Y` (an atomic word
  as a region of plain bytes; bytes with their facts as a typed view; an error union that holds a
  payload as the payload's cell and the rest). When the planner does
  not find an atom of the head that `Y` provides (a rule's precondition, a return's
  postcondition), `fsym` applies the view to the state atoms of that block and walks on. With
  several atoms `X₁ ⋆ X₂` it is a **join**: one atom `Y` that the planner wants, made of the state
  atoms `X₁`, `X₂` (the payload's cell and the rest as the union again).
* `@[fsym_inv]` marks a **loop's invariant** `B.inv`, its measure `B.meas` and its exit post
  `B.post`, definitions next to the loop body `B` (P09-E4): at `(Zig.loop (B …) again).run s`
  with no rule, `fsym` applies its backend's loop rule with them and walks the body's step. A
  body registers a second invariant for the credit mode (`B.credits.inv … s n` with its exact
  count `n`, and `B.credits.post`; `LoopMode`): `fsym` takes it when the state at the loop holds
  credits and no plain mode, with the backend's counted loop rule (`loop_exact`).
  It also marks the **state at a label** `E.br.at` of a program whose exits are the type `E`: the state where the
  paths that leave a block by `br` meet. `fsym` shows it at the end of each of these paths and walks the rest of the
  program once, from it (`Auto.lean`, §Joins of paths).
* `@[fsym_upd]` marks a **ghost update** `EUpd P Q` of a library family (the bump ledger,
  `ZigLean/Sep/Inv/Bump.lean`; P09-E5). At a return that neither the planner nor the caller's
  updates close, `fsym` tries the registered updates whose `@[fsym_atom]`s are there: those of `P`
  in the state and those of `Q` in the postcondition. Their unknowns come from the state and from
  the postcondition (`Auto.lean` `readReturn`).
* `fsym_norm` is the simp set that normalizes generated programs (pushes `StateT.run` through the
  generated `MM` layer, flattens binds, folds trivial results).
* `fsym_arith` is the simp set that prepares arithmetic side goals for `omega` (`Ptr` offsets,
  `BitVec` values, casts).
-/

namespace Zig.Auto

open Lean

/-- The judgments of the step rules' conclusions (`ruleConcl?`, `wpArgs?`). -/
def stepJudgments : List Name :=
  [`Zig.FTotalTriple, `Zig.FTriple, `Zig.FLogic.T, `Zig.FTTotalTriple,
    `Zig.FTTriple, `Zig.TLogic.T, `Zig.FErrTriple, `Zig.CTriple,
    `Zig.Conc.Proto.WP]

/-- The heads of propositions that a pure lemma may not conclude: the arithmetic solver's
relations and the connectives the planner splits. A lemma `a = b` or `p ↔ q` is a rewrite. -/
def notPureHeads : List Name :=
  [``Eq, ``HEq, ``Iff, ``Ne, ``Not, ``And, ``Or, ``Exists, ``True, ``False, ``LE.le, ``LT.lt,
    ``GE.ge, ``GT.gt, ``Dvd.dvd]

open Meta in
/-- The conclusion `c` of a theorem states a step rule: a judgment of `stepJudgments`, also behind
definitions (a contract `RemapContract …`, a proposition that unfolds to a triple). -/
partial def isStepConcl (c : Expr) : MetaM Bool := do
  if c.getAppFn.constName?.any stepJudgments.contains then return true
  forallTelescope (← whnfCore c) fun _ c => do
    if c.getAppFn.constName?.any stepJudgments.contains then return true
    let some c' ← unfoldDefinition? c | return false
    isStepConcl c'

open Meta in
/-- `none` for a step rule, else the head `K` of a **pure lemma**'s conclusion `K …`: a
proposition of the library or the user that the lemma proves (`ItemsOk bs' xs`). -/
def pureLemmaHead? (decl : Name) : MetaM (Option Name) := do
  forallTelescope (← getConstInfo decl).type fun _ concl => do
    if ← isStepConcl concl then return none
    let fail {α} (why : MessageData) : MetaM α :=
      throwError "@[fsym] {decl}: {why}; expected a step rule (a triple about one command) or a \
        pure lemma `… → K …` of a proposition `K`"
    let .const head _ := (← whnfR concl).getAppFn
      | fail m!"the conclusion{indentExpr concl}\nhas no constant at its head"
    if notPureHeads.contains head then
      fail m!"the conclusion{indentExpr concl}\nis the solver's own (a rewrite is `@[fsym_arith]`)"
    return some head

/-- The declarations of `@[fsym]`: the step rules, in declaration order, and the pure lemmas by the
head of their conclusion (`pureLemmaHead?`, read when the attribute is added). -/
structure FsymRules where
  steps : Array Name := #[]
  pures : NameMap (Array Name) := {}
  deriving Inhabited

/-- The step rules and pure lemmas (`@[fsym]`). An entry is a declaration with, for a pure lemma,
the head of its conclusion. -/
initialize fsymRuleExt : SimpleScopedEnvExtension (Name × Option Name) FsymRules ←
  registerSimpleScopedEnvExtension {
    addEntry := fun s (n, head?) => match head? with
      | none => { s with steps := s.steps.push n }
      | some k => { s with pures := s.pures.insert k ((s.pures.getD k #[]).push n) }
    initial := {}
  }

/-- The views of a stored value's bytes at another element type (`@[fsym]` on an `EncField T U o get
set`), in declaration order: the part of the rule registry that answers the field rules' `EncField`
side goal, apart from the step rules because no command selects them. -/
initialize fsymEncViewExt : SimpleScopedEnvExtension Name (Array Name) ←
  registerSimpleScopedEnvExtension {
    addEntry := fun s n => s.push n
    initial := #[]
  }

initialize registerBuiltinAttribute {
  name := `fsym
  descr := "a step rule or a pure lemma of the full-state symbolic executor `fsym`, or an \
    `EncField` view that its field rules use"
  add := fun decl _ kind => do
    if (← getConstInfo decl).type.getForallBody.isAppOfArity `Zig.EncField 7 then
      fsymEncViewExt.add decl kind
    else
      fsymRuleExt.add (decl, ← (pureLemmaHead? decl).run' {} {}) kind
}

/-- Assertion constants that `fsym` keeps opaque in preconditions (also imported ones: the
library's `Junk` is tagged where `fsym`'s rules are). -/
initialize fsymAtomExt : SimpleScopedEnvExtension Name NameSet ←
  registerSimpleScopedEnvExtension {
    addEntry := fun s n => s.insert n
    initial := {}
  }

initialize registerBuiltinAttribute {
  name := `fsym_atom
  descr := "an assertion that `fsym` keeps opaque"
  add := fun decl _ kind => fsymAtomExt.add decl kind
}

/-- The facts lemmas (`@[fsym_facts]`), in declaration order. -/
initialize fsymFactsExt : SimpleScopedEnvExtension Name (Array Name) ←
  registerSimpleScopedEnvExtension {
    addEntry := fun s n => s.push n
    initial := #[]
  }

initialize registerBuiltinAttribute {
  name := `fsym_facts
  descr := "a facts lemma `AtomFacts X φ` of the full-state symbolic executor `fsym`"
  add := fun decl _ kind => fsymFactsExt.add decl kind
}

/-- The run lemmas (`@[fsym_run]`): a premise is a step's run, `(x.run m).run = some (.ok (a, m'))`,
the conclusion facts of its value and of the memories (`m'.atomics = m.atomics`); in declaration
order. -/
initialize fsymRunExt : SimpleScopedEnvExtension Name (Array Name) ←
  registerSimpleScopedEnvExtension {
    addEntry := fun s n => s.push n
    initial := #[]
  }

initialize registerBuiltinAttribute {
  name := `fsym_run
  descr := "a run lemma of the full-state symbolic executor `fsym`: facts of a step's run"
  add := fun decl _ kind => fsymRunExt.add decl kind
}

/-- The provider lemmas (`@[fsym_provider]`: `AddrOf b A X`, `Reaches b k X` of an atom `X`), in
declaration order. -/
initialize fsymProviderExt : SimpleScopedEnvExtension Name (Array Name) ←
  registerSimpleScopedEnvExtension {
    addEntry := fun s n => s.push n
    initial := #[]
  }

initialize registerBuiltinAttribute {
  name := `fsym_provider
  descr := "a provider lemma `AddrOf b A X` or `Reaches b k X` of the full-state symbolic executor `fsym`"
  add := fun decl _ kind => fsymProviderExt.add decl kind
}

/-- A **range law** (`@[fsym_plan]`): the theorem `decl` states
`X … lo m … ⋆ X … m hi … = X … lo hi …` for the assertion constant `head`, whose range bounds are
its arguments `lo` and `hi` (positions); its other hypotheses are side goals (bounds). -/
structure RangeLaw where
  decl : Name
  head : Name
  lo : Nat
  hi : Nat
  deriving Inhabited

/-- A **sum law** (`@[fsym_plan]`): the theorem `decl` states
`X … (a + b) … = X … a … ⋆ X … b …` (`symm`: the equation the other way round) for the assertion
constant `head`, whose count, a natural number, is its argument at the position `arg`; its
hypotheses are side goals (bounds). -/
structure SumLaw where
  decl : Name
  head : Name
  arg : Nat
  symm : Bool
  deriving Inhabited

open Meta in
/-- The range law of `decl`, or why its statement is not one. -/
def RangeLaw.ofDecl (decl : Name) : MetaM (Except MessageData RangeLaw) := do
  let info ← getConstInfo decl
  forallTelescopeReducing info.type fun _ concl => do
    let some (_, lhs, c) := concl.eq? | return .error "the conclusion is not an equation"
    unless lhs.isAppOfArity `Zig.FAssn.sep 2 do
      return .error "the left side is not a separating conjunction"
    let a := lhs.appFn!.appArg!
    let b := lhs.appArg!
    let some head := c.getAppFn.constName? | return .error "the right side is not a constant application"
    let n := c.getAppNumArgs
    unless a.isAppOfArity head n && b.isAppOfArity head n do
      return .error "the left side's atoms are not applications of the right side's constant"
    let (as, bs, cs) := (a.getAppArgs, b.getAppArgs, c.getAppArgs)
    let diff (xs : Array Expr) := (List.range n).filter fun i => xs[i]! != cs[i]!
    let ([hi], [lo]) := (diff as, diff bs)
      | return .error "the atoms differ from the right side in more than one bound"
    unless lo != hi && as[hi]! == bs[lo]! && as[hi]!.isFVar && cs[lo]!.isFVar && cs[hi]!.isFVar do
      return .error "the bounds are not variables `lo m hi` split at `m`"
    return .ok { decl, head, lo, hi }

open Meta in
/-- The sum law of `decl`, or why its statement is not one. -/
def SumLaw.ofDecl (decl : Name) : MetaM (Except MessageData SumLaw) := do
  let info ← getConstInfo decl
  forallTelescopeReducing info.type fun _ concl => do
    let some (_, l, r) := concl.eq? | return .error "the conclusion is not an equation"
    let isSep (e : Expr) := e.isAppOfArity `Zig.FAssn.sep 2
    unless isSep l != isSep r do
      return .error "not exactly one side is a separating conjunction"
    let symm := isSep l
    let (c, parts) := if symm then (r, l) else (l, r)
    let (a, b) := (parts.appFn!.appArg!, parts.appArg!)
    let some head := c.getAppFn.constName? | return .error "the sum's side is not a constant application"
    let n := c.getAppNumArgs
    unless a.isAppOfArity head n && b.isAppOfArity head n do
      return .error "the conjunction's atoms are not applications of the other side's constant"
    let (as, bs, cs) := (a.getAppArgs, b.getAppArgs, c.getAppArgs)
    let diff (xs : Array Expr) := (List.range n).filter fun i => xs[i]! != cs[i]!
    let ([i], [j]) := (diff as, diff bs)
      | return .error "the atoms differ from the other side in more than one argument"
    let s := cs[i]!
    unless i == j && as[i]!.isFVar && bs[i]!.isFVar && as[i]! != bs[i]! &&
        s.isAppOfArity ``HAdd.hAdd 6 && s.getArg! 4 == as[i]! && s.getArg! 5 == bs[i]! do
      return .error "the count is not the sum `a + b` of the atoms' counts, two variables"
    -- (a natural number: the planner decides `n ≤ c` and takes `c - n` for the rest)
    unless (← whnfR (← inferType s)).isConstOf ``Nat do
      return .error "the count is not a natural number"
    return .ok { decl, head, arg := i, symm }

/-- The **zero** of a counted head (`@[fsym_plan]`): the theorem `decl` states `X … 0 … = emp`. -/
structure ZeroLaw where
  decl : Name
  head : Name
  deriving Inhabited

open Meta in
/-- The zero of `decl`, or why its statement is not one. -/
def ZeroLaw.ofDecl (decl : Name) : MetaM (Except MessageData ZeroLaw) := do
  forallTelescopeReducing (← getConstInfo decl).type fun _ concl => do
    let some (_, l, r) := concl.eq? | return .error "the conclusion is not an equation"
    unless r.isConstOf `Zig.FAssn.emp do return .error "the right side is not `emp`"
    let some head := l.getAppFn.constName? | return .error "the left side is not a constant application"
    unless (l.getAppArgs.filter (·.nat? == some 0)).size == 1 do
      return .error "the left side has not one count `0`"
    return .ok { decl, head }

/-- A law that the planner plans a head's atoms by (`@[fsym_plan]`). -/
inductive PlanLaw where
  | range (law : RangeLaw)
  | sum (law : SumLaw)
  | zero (law : ZeroLaw)
  deriving Inhabited

def PlanLaw.head : PlanLaw → Name
  | .range l => l.head
  | .sum l => l.head
  | .zero l => l.head

/-- A head has one law to split its atoms and one zero. -/
def PlanLaw.isZero : PlanLaw → Bool
  | .zero _ => true
  | _ => false

/-- The law's theorem and its kind, for a message. -/
def PlanLaw.describe : PlanLaw → MessageData
  | .range l => m!"the range law {l.decl}"
  | .sum l => m!"the sum law {l.decl}"
  | .zero l => m!"the zero {l.decl}"

/-- The laws (`@[fsym_plan]`), in declaration order: the planner's declared table. A head has
one law (its atoms are planned in one way), and a counted head its zero. -/
initialize fsymPlanExt : SimpleScopedEnvExtension PlanLaw (Array PlanLaw) ←
  registerSimpleScopedEnvExtension {
    addEntry := fun s n => s.push n
    initial := #[]
  }

/-- The range laws, in declaration order. -/
def rangeLaws (env : Environment) : Array RangeLaw :=
  (fsymPlanExt.getState env).filterMap fun | .range l => some l | _ => none

/-- The sum laws, in declaration order. -/
def sumLaws (env : Environment) : Array SumLaw :=
  (fsymPlanExt.getState env).filterMap fun | .sum l => some l | _ => none

/-- The zero of the counted head `head`. -/
def zeroLaw? (env : Environment) (head : Name) : Option Name :=
  (fsymPlanExt.getState env).findSome? fun | .zero l => if l.head == head then some l.decl else none | _ => none

initialize registerBuiltinAttribute {
  name := `fsym_plan
  descr := "a range law `X lo m ⋆ X m hi = X lo hi`, a sum law `X (a + b) = X a ⋆ X b` or a zero \
    `X 0 = emp` that the full-state symbolic executor `fsym` plans by"
  add := fun decl _ kind => do
    let law ← match ← (RangeLaw.ofDecl decl).run' {} {} with
      | .ok law => pure (PlanLaw.range law)
      | .error noRange =>
        match ← (SumLaw.ofDecl decl).run' {} {} with
        | .ok law => pure (PlanLaw.sum law)
        | .error noSum =>
          match ← (ZeroLaw.ofDecl decl).run' {} {} with
          | .ok law => pure (PlanLaw.zero law)
          | .error noZero =>
            throwError "@[fsym_plan] {decl}: expected a range law `X … lo m … ⋆ X … m hi … = X … lo hi …` \
              ({noRange}), a sum law `X … (a + b) … = X … a … ⋆ X … b …` ({noSum}) or a zero \
              `X … 0 … = emp` ({noZero})"
    if let some l := (fsymPlanExt.getState (← getEnv)).find? fun l => l.head == law.head && l.isZero == law.isZero then
      throwError "@[fsym_plan] {decl}: `{law.head}` already has {l.describe}"
    fsymPlanExt.add law kind
}

/-- The drop lemmas (`@[fsym_drop]`: `EUpd (X ⋆ R) R`), in declaration order. -/
initialize fsymDropExt : SimpleScopedEnvExtension Name (Array Name) ←
  registerSimpleScopedEnvExtension {
    addEntry := fun s n => s.push n
    initial := #[]
  }

initialize registerBuiltinAttribute {
  name := `fsym_drop
  descr := "a drop lemma `EUpd (X ⋆ R) R` of the full-state symbolic executor `fsym`"
  add := fun decl _ kind => fsymDropExt.add decl kind
}

/-- The view lemmas (`@[fsym_view]`: `EUpd X Y` of one atom `X`, or a join `EUpd (X₁ ⋆ …) Y` into
one atom `Y`), in declaration order. -/
initialize fsymViewExt : SimpleScopedEnvExtension Name (Array Name) ←
  registerSimpleScopedEnvExtension {
    addEntry := fun s n => s.push n
    initial := #[]
  }

initialize registerBuiltinAttribute {
  name := `fsym_view
  descr := "a view lemma `EUpd X Y` (one atom `X` seen as `Y`, or atoms `X₁ ⋆ X₂` joined into one \
    atom `Y`) of the full-state symbolic executor `fsym`"
  add := fun decl _ kind => do
    let ty := (← getConstInfo decl).type
    let ok : Bool ← Meta.MetaM.run' (Meta.forallTelescope ty fun _ concl => do
      unless concl.isAppOfArity `Zig.EUpd 2 do return false
      let X := concl.appFn!.appArg!
      let Y := concl.appArg!
      let isSep (e : Expr) := e.isAppOfArity `Zig.FAssn.sep 2
      return !X.isConstOf `Zig.FAssn.emp && !(isSep X && isSep Y))
    unless ok do
      throwError "@[fsym_view] {decl}: expected a view lemma `EUpd X Y` of one atom `X`, or a join \
        `EUpd (X₁ ⋆ X₂) Y` into one atom `Y`"
    fsymViewExt.add decl kind
}

/-- The parts of a loop body `B` that `@[fsym_inv]` registers: `B.inv`, `B.meas` and `B.post`. -/
def loopInvParts : List String := ["inv", "meas", "post"]

/-- **The mode of a registered loop invariant** (P09, maintainer 2026-11-24): a loop body registers
one invariant per mode, and `fsym` takes the one of the walk's mode.
* `plain`: `B.inv`, `B.meas`, `B.post`, for a walk that bounds no steps (the backend's loop rule
  with a measure, or the partial one).
* `credits`: `B.credits.inv` and `B.credits.post`, for a walk that pays its steps with credits
  (the state at the loop holds `credits` and no plain mode). The invariant's last parameter is
  the exact count: the body runs left before the last one (`B.credits.inv … s n`). The rule is
  the backend's counted loop rule (`loop_exact`), which adds the credits and the receipts, so the
  invariant names neither. -/
inductive LoopMode where
  | plain
  | credits
  deriving BEq, Hashable, Inhabited, Repr

/-- The name of the part `part` (`inv`, `meas`, `post`) of the loop body `body` in a mode. -/
def LoopMode.name (mode : LoopMode) (body : Name) (part : String) : Name :=
  match mode with
  | .plain => body.str part
  | .credits => (body.str "credits").str part

/-- A registered name read as `(B, mode, part)`: `B.credits.part` is the credit mode's part of `B`
unless `B.credits` is itself a declaration (a loop body of that name: its plain-mode part). -/
def loopInvKey? (env : Environment) : Name → Option (Name × LoopMode × String)
  | .str (.str b "credits") part =>
    if env.contains (b.str "credits") then some (b.str "credits", .plain, part)
    else some (b, .credits, part)
  | .str b part => some (b, .plain, part)
  | _ => none

/-- The parameter of `B.inv` (and `B.meas`, `B.post`) that is the locals at the loop's entry. -/
def loopEntryParam : Name := `s0

open Meta in
/-- The parameters `xs` of `B.inv` end in a ghost measure (`B.inv … s n`): a last parameter of
type `Nat` after the locals, of a type `σ` other than `Nat` (`none`: locals that depend on the
body's parameters). Locals of type `Nat` have no ghost measure: their invariant's last parameter
is the locals. Only the signature's shape decides, so the registration (`checkLoopInv`, which then
checks the locals' parameter) and the loop's use (`registeredLoop?`, with the instantiated `σ`)
read an invariant alike. -/
def isGhostInv (xs : Array Expr) (σ? : Option Expr) : MetaM Bool := do
  unless xs.size ≥ 2 do return false
  unless ← isDefEq (← inferType xs.back!) (mkConst ``Nat) do return false
  let some σ := σ? | return true
  return !(← isDefEq σ (mkConst ``Nat))

/-- The part that `@[fsym_inv]` registers of a label `E.br`: `E.br.at`. -/
def labelStatePart : String := "at"

open Meta in
/-- Check that `decl` is the state `E.br.at` at the label `E.br`, or say why not: a definition of an `FAssn` without
universe parameters whose last parameters are the values that the label carries and the locals. -/
def checkLabelState (decl label : Name) : MetaM Unit := do
  let fail {α} (why : MessageData) : MetaM α :=
    throwError "@[fsym_inv] {decl}: {why}; expected the definition `E.br.at` of the state at the label `E.br`"
  let some (.ctorInfo c) := (← getEnv).find? label | fail m!"`{label}` is not an exit of a program"
  unless c.numParams == 0 && c.levelParams.isEmpty do fail m!"`{label}` is of a type with parameters"
  let some (.defnInfo d) := (← getEnv).find? decl | fail "not a definition"
  unless d.levelParams.isEmpty do fail "a definition with universe parameters"
  forallTelescope d.type fun xs res => do
    unless ← isDefEq res (mkConst `Zig.FAssn) do fail "its value is not of type FAssn"
    unless xs.size > c.numFields do fail "no parameter for the locals"
    for x in xs do unless (← x.fvarId!.getBinderInfo).isExplicit do fail m!"the parameter {x} is not explicit"
    let vs := xs.extract (xs.size - 1 - c.numFields) (xs.size - 1)
    forallTelescope c.type fun ys _ => do
      for v in vs, y in ys do
        unless ← isDefEq (← inferType v) (← inferType y) do
          fail m!"its parameter {v} is not of the type of the label's value"

open Meta in
/-- Check that `decl` is `B.inv`, `B.meas` or `B.post` of a loop body `B` (a definition of a
`StateT σ m ε` program, `Zig.MM σ ε` or `CM Tgt σ ε`), or say why not: a definition without
universe parameters whose parameters are explicit and named apart (`fsym` matches them by name with
`B.inv`'s), whose last parameter is the loop's locals (`s : σ`; `r : ε × σ` for the post; for
the invariant, the locals may be followed by a ghost measure `n : Nat`), whose
parameter of the locals at the loop's entry is named `s0` and whose value is an `FAssn` (a `Nat`
for the measure). In the credit mode (`B.credits.inv`, `B.credits.post`) the invariant ends in
the exact count `n : Nat` and there is no measure. -/
def checkLoopInv (decl : Name) : MetaM Unit := do
  let fail {α} (why : MessageData) : MetaM α :=
    throwError "@[fsym_inv] {decl}: {why}; expected the definition `B.inv`, `B.meas` or `B.post` of \
      a loop body `B`"
  let some (body, mode, last) := loopInvKey? (← getEnv) decl
    | fail "not a name `B.inv`, `B.meas` or `B.post`"
  if last == labelStatePart then return ← checkLabelState decl body
  unless last ∈ loopInvParts do fail "its name does not end in `inv`, `meas` or `post`"
  let credits := mode == .credits
  if credits && last == "meas" then
    fail m!"the credit mode has no measure (`{body}.credits.inv … s n` ends in its exact count `n`)"
  let some (.defnInfo b) := (← getEnv).find? body
    | fail m!"`{body}` is not a definition (declared before its invariant)"
  let some (.defnInfo d) := (← getEnv).find? decl | fail "not a definition"
  unless d.levelParams.isEmpty do fail "a definition with universe parameters"
  -- the locals `σ` and the exit `ε` of the body's program
  -- (`none` when they depend on the body's parameters: `fsym` checks the types where it applies
  -- the loop rule)
  let types? ← forallTelescope b.type fun ys ty => do
    let ty ← whnfR ty
    unless ty.isAppOfArity ``StateT 3 do fail m!"`{body}` is not a program over locals"
    let (σ, ε) := (ty.getArg! 0, ty.getArg! 2)
    let dep (e : Expr) := e.hasAnyFVar fun v => ys.any (·.fvarId! == v)
    return if dep σ || dep ε then none else some (σ, ε)
  forallTelescope d.type fun xs res => do
    -- a ghost measure (`B.inv … s n`: a last parameter `n : Nat` after the locals; the loop rule
    -- is `loop_ghost_ex`, so there is no `B.meas`)
    let ghost ← if last == "inv" then isGhostInv xs (types?.map (·.1)) else pure false
    if credits && last == "inv" && !ghost then
      fail m!"a credit-mode invariant ends in its exact count (`{body}.credits.inv … s n`, with \
        `n : Nat` the body runs left before the last one, after the locals)"
    let xs := if ghost then xs.pop else xs
    let some s := xs.back? | fail "no parameter for the loop's locals"
    if let some (σ, ε) := types? then
      let loc ← if last == "post" then mkAppM ``Prod #[ε, σ] else pure σ
      unless ← isDefEq (← inferType s) loc do fail m!"its last parameter is not of type {loc}"
    let env ← getEnv
    let locStruct := types?.any fun (σ, _) => σ.getAppFn.constName?.any (isStructure env)
    let mut seen : NameSet := {}
    for h : i in [0:xs.size] do
      let l ← xs[i].fvarId!.getDecl
      unless l.binderInfo.isExplicit do fail m!"the parameter {l.userName} is not explicit"
      if l.userName.hasMacroScopes || seen.contains l.userName then
        fail m!"the parameter {l.userName} has no name of its own"
      seen := seen.insert l.userName
      -- the locals at the entry: the parameter `s0` (`fsym` binds it by name), and no other of a
      -- locals structure's type
      if let some (σ, _) := types? then
        if i + 1 < xs.size then
          let isLoc ← isDefEq l.type σ
          if l.userName == loopEntryParam && !isLoc then
            fail m!"its parameter {loopEntryParam} is not of type {σ}"
          if l.userName != loopEntryParam && isLoc && locStruct then
            fail m!"its parameter {l.userName} of the locals' type is not named {loopEntryParam} \
              (the locals at the loop's entry)"
    let want := if last == "meas" then mkConst ``Nat else mkConst `Zig.FAssn
    unless ← isDefEq res want do fail m!"its value is not of type {want}"

/-- The loops' invariants (`@[fsym_inv]`): at a loop with no rule, `fsym` applies its backend's
loop rule with them (`walkCore`). -/
initialize fsymInvExt :
    SimpleScopedEnvExtension ((Name × LoopMode × String) × Name)
      (PersistentHashMap (Name × LoopMode × String) Name) ←
  registerSimpleScopedEnvExtension {
    addEntry := fun s (key, decl) => s.insert key decl
    initial := {}
  }

initialize registerBuiltinAttribute {
  name := `fsym_inv
  descr := "a loop's invariant `B.inv`, measure `B.meas` or exit post `B.post` (loop body `B`) for \
    the full-state symbolic executor `fsym`"
  add := fun decl _ kind => do
    (checkLoopInv decl).run' {} {}
    -- (keyed as `checkLoopInv` read the name, once: a later declaration does not re-read it)
    let some key := loopInvKey? (← getEnv) decl
      | throwError "@[fsym_inv] {decl}: not a name `B.inv`, `B.meas` or `B.post`"
    fsymInvExt.add (key, decl) kind
}

/-- The registered invariant, measure and exit post of the loop body `body` in the mode `mode`
(`@[fsym_inv]`: the registry is keyed by the body, the mode and the part, as `loopInvKey?` read
the name at its registration). -/
def loopInvOf (env : Environment) (body : Name) (mode : LoopMode := .plain) :
    Option Name × Option Name × Option Name :=
  let s := fsymInvExt.getState env
  let get (part : String) := s.find? (body, mode, part)
  (get "inv", get "meas", get "post")

/-- The registered state at the label `label` (`E.br.at`, `@[fsym_inv]`). -/
def labelStateOf (env : Environment) (label : Name) : Option Name :=
  (fsymInvExt.getState env).find? (label, .plain, labelStatePart)

/-- `c` is an `@[fsym_atom]` or the head of a range law or a sum law (planned by its law, never
unfolded). -/
def isFsymAtom (env : Environment) (c : Name) : Bool :=
  (fsymAtomExt.getState env).contains c || (fsymPlanExt.getState env).any (·.head == c)

/-- A registered ghost update (`@[fsym_upd]`): the theorem `decl : … → EUpd P Q` with its key, the
`@[fsym_atom]` heads (`isFsymAtom`) that `P` and `Q` name. Each is a list of the names it may have in a
state: an assertion that is no atom and is defined over atoms (`NodeLayout.Used`, by cases on the list's
head) is met as itself, while it does not unfold, or as what it unfolds to (`headsBelow`). -/
structure GhostUpd where
  decl : Name
  pre : Array (Array Name)
  post : Array (Array Name)
  deriving Inhabited

/-- Does `e` name each of the key's heads? -/
def GhostUpd.names (key : Array (Array Name)) (e : Expr) : Bool :=
  key.all fun alts => (e.find? fun x => alts.any x.isConstOf).isSome

/-- The heads that the assertion `c` may have in a state once it is unfolded in part: the `@[fsym_atom]`s that
its definition names, through the assertions that it is defined by, and those assertions (`NodeLayout.Kept` is
met as the `NodeLayout.Whole` of its case). An assertion over no atom (`FAssn.sep`) is none. -/
partial def headsBelow (env : Environment) (c : Name) : Array Name :=
  (go c {}).1.toArray.filterMap fun (n, over) => if over then some n else none
where
  /-- The assertions seen, each with whether it is over an atom (or one), and that of `c`. -/
  go (c : Name) (seen : NameMap Bool) : NameMap Bool × Bool :=
    if let some over := seen.find? c then (seen, over) else
    if isFsymAtom env c then (seen.insert c true, true) else
    match env.find? c with
    | some (.defnInfo d) =>
      if !d.type.getForallBody.isConstOf `Zig.FAssn then (seen, false) else
      let (seen, over) := d.value.getUsedConstants.foldl (init := (seen.insert c false, false))
        fun (seen, over) c => let (seen, more) := go c seen; (seen, over || more)
      (seen.insert c over, over)
    | _ => (seen, false)

/-- The registered ghost updates (`@[fsym_upd]`), in declaration order. -/
initialize fsymUpdExt : SimpleScopedEnvExtension GhostUpd (Array GhostUpd) ←
  registerSimpleScopedEnvExtension {
    addEntry := fun s u => s.push u
    initial := #[]
  }

open Meta in
/-- The key of the update `decl` (`GhostUpd`), or why it is not one. -/
def GhostUpd.ofDecl (decl : Name) : MetaM GhostUpd := do
  let env ← getEnv
  forallTelescope (← getConstInfo decl).type fun _ concl => do
    unless concl.isAppOfArity `Zig.EUpd 2 do
      throwError "@[fsym_upd] {decl}: expected an update `EUpd P Q`"
    let heads (e : Expr) := e.getUsedConstants.filterMap fun c =>
      if isFsymAtom env c then some #[c] else
        let below := headsBelow env c
        if below.isEmpty then none else some below
    let (pre, post) := (heads concl.appFn!.appArg!, heads concl.appArg!)
    -- (without an atom of its own it would be tried at every return)
    if (pre ++ post).all fun alts => alts.all fun c => (fsymPlanExt.getState env).any (·.head == c) then
      throwError "@[fsym_upd] {decl}: neither side names an `@[fsym_atom]`, the key of the update"
    return { decl, pre, post }

initialize registerBuiltinAttribute {
  name := `fsym_upd
  descr := "a ghost update `EUpd P Q` of a library family's atoms (`@[fsym_atom]`), which the \
    full-state symbolic executor `fsym` tries at a return"
  add := fun decl _ kind => do fsymUpdExt.add (← (GhostUpd.ofDecl decl).run' {} {}) kind
}

/-- A constant of the library or of Lean (not generated code, not the user's). The simprocs ask
this for every application, so it indexes `env.header.modules` directly: `moduleNames` would
build the array of all imported module names on each call. -/
def isLibraryConst (env : Environment) (c : Name) : Bool :=
  match env.getModuleIdxFor? c with
  | some idx => [`ZigLean, `Init, `Std, `Lean].contains env.header.modules[idx.toNat]!.module.getRoot
  | none => false

/-- The user definitions the simprocs evaluated (`evalUserCtor`, `reduceUserProj`), by `fsym` run
(the option `fsym.run`) and term; `withRunCaches` drops a run's entries. -/
initialize fsymEvalCache : IO.Ref (Std.HashMap (Nat × Expr) Expr) ← IO.mkRef {}

open Meta in
/-- `whnf` at default transparency, cached for the current `fsym` run (a term without
metavariables: its value does not change within the run). -/
def whnfDCached (e : Expr) : MetaM Expr := do
  let id := (← getOptions).get `fsym.run (0 : Nat)
  if id == 0 || e.hasMVar then return ← withTransparency .default (whnf e)
  if let some v := (← fsymEvalCache.get).get? (id, e) then return v
  let v ← withTransparency .default (whnf e)
  fsymEvalCache.modify (·.insert (id, e) v)
  return v

open Meta in
/-- The imports' environment, for the kernel's work on a term `e` without locals that uses only
imported constants (a reduction `Kernel.whnf`, a check): there the kernel does what it does in the
current environment. The kernel reads an environment only once it is checked
(`Environment.toKernelEnv` waits for `checked`), and the current one is checked only when every
earlier theorem of the file is (`Elab.async`): the kernel's work in a proof would wait for all of
them, and the file's theorems would run one after the other (the pattern of
`Lean.Meta.evalExprCore`). `none`: the current environment. -/
def importEnvFor? (e : Expr) : MetaM (Option Environment) := do
  let env ← getEnv
  if e.hasFVar || (e.find? fun c => c.isConst && !env.isImportedConst c.constName!).isSome then
    return none
  return env.importEnv?

/-- Whether the kernel finds `decide p` (`decP`) to be `true` in `env`: the check `decide +kernel`
makes of its proof `of_decide_eq_true inst rfl` (`Kernel.isDefEq`); `none` where the kernel fails
(it runs without the heartbeat limit, as `Kernel.whnf` in `reduceClosedSize`). -/
def kernelDecides? (env : Environment) (decP : Expr) : Option Bool :=
  match Kernel.isDefEq env {} decP (mkConst ``Bool.true) with
  | .ok b => some b
  | .error _ => none

end Zig.Auto

register_simp_attr fsym_norm
register_simp_attr fsym_arith
