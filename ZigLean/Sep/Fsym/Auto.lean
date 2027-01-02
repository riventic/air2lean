import ZigLean.Sep.Fsym.AutoConc
import ZigLean.Sep.Thread.ThreadLoop
import ZigLean.Sep.Fsym.AutoThread
import ZigLean.Sep.Core.ErrTriple
import ZigLean.Sep.Mem.Typed
import ZigLean.Sep.Mem.Parts
import ZigLean.Sep.Fsym.AutoReport
import ZigLean.Sep.Mem.Struct
import ZigLean.Sep.Mem.Tagged
import ZigLean.PackedLayout
import ZigLean.EndianLemmas
import ZigLean.TagTree
import Lean.Elab.PreDefinition.PartialFixpoint.Eqns

/-!
# `fsym`: symbolic execution of generated code in the full-state logic

`fsym` proves a goal `FTotalTriple P c Q`, `FTriple P c Q` or `L.T P c Q` (any `FLogic`),
`CTriple P c Q` (a call of a concurrent function, stop by stop: the backend `Bk.conc`, rules in
`AutoConc.lean`; its `MemM` steps take thread rules, as in `Bk.thr`), or a thread's step `FTTotalTriple P c Q`, `FTTriple P c Q` (`Bk.thr`, rules in
`AutoThread.lean`: a sequential rule applies with the locality of its command, `ofSeq`), or a
total triple with an error postcondition `FErrTriple E P c Q` (`Bk.err`, `ErrTriple.lean`: a
`throw e` closes a branch by `E e`), by
walking the generated program `c` (`docs/proof-automation.md`); a thread's run in a protocol
`P.WP t c Q G m n` is walked the same way with the context as its state (§The `WP` backend):

* **Preconditions** are kept as a flat list of atoms. Definitions that build assertions from
  `⋆`, `⟪φ⟫` and `FAssn.ex` (an invariant, a token, `pshare`, a projection of an `FAllocInv`) are
  unfolded; existentials and facts move into the context (conjunctions are split, equations of a
  variable are substituted, user definitions of facts are unfolded). Atoms are what is left: the
  library's assertions (`up`, `known`, `bshare`, …), `@[fsym_atom]`s and opaque terms.
* **Programs** are normalized with `fsym_norm` (the `MM`/`StateT` layer of generated code, binds,
  trivial results) at the head only (`lazyMethods`: a continuation is normalized once it is the
  head). A call of a generated function (or of a pure generated helper under `StateT.lift`) is
  inlined; a projection of a vtable is reduced.
* **Facts of atoms** (`@[fsym_facts]`): when a step needs more facts, the block, offset and
  alignment of the pointers that the precondition owns memory at are added (`addFacts`). A fact
  on demand (`OnDemand`: an owned region's end) only when the step is still stuck and the
  arithmetic failed on a bound by a closed number that shares an atom with it (`noteAsk`).
* **Commands** are executed by the first `@[fsym]` rule (or rule given to `fsym [...]`) whose
  command unifies. A rule about a part of the precondition is framed (the part is found by
  unification, the rest is the frame, the reordering is proved by `ac_rfl`); a rule about any
  precondition takes the whole. Its hypotheses are side goals: blocks (`p.block = some b`, from
  the context), providers (`AddrOf`, `Reaches`, from the atoms, with backtracking over the
  candidates) and arithmetic (`fsym_arith` + `omega`); an arithmetic goal that is not proved is
  left to the caller.
* **Branches**: an `if` whose condition (or its negation) is proved takes one side; otherwise
  both are walked with the condition as a fact. A `match`/`Option.elim` on a variable is split by
  cases. A `throw` must be unreachable: the context is refuted, else the goal is left (in an
  `FErrTriple E` goal, a `throw e` with `E e` ends the branch: `Er.throw`). A branch
  where the walk would stop is closed too when the context is refuted.
* **Returns** `pure v`: the goal becomes the frame-preserving update `EUpd P (Q v)`, which
  `fsym` closes when `Q v` is the precondition up to its existentials (found by unification),
  its facts (by the arithmetic solver), `Junk` (which absorbs `up` atoms) and AC of `⋆`;
  otherwise the update goal is left to the caller.

Every step elaborates to applications of `ZigLean/Sep/Fsym/AutoRules.lean` and the library's
rules: the kernel checks the result.
-/

namespace Zig.Auto

open Lean Meta Elab Tactic

initialize registerTraceClass `fsym
initialize registerTraceClass `fsym.arith
initialize registerTraceClass `fsym.prof
initialize registerTraceClass `fsym.join
initialize registerTraceClass `fsym.total

/-! ## Expressions -/

def sepN : Name := ``Zig.FAssn.sep
def empN : Name := ``Zig.FAssn.emp
def liftN : Name := ``Zig.FAssn.lift
def exN : Name := ``Zig.FAssn.ex

/-- The atoms of a `⋆`-tree (`emp` dropped). -/
partial def atoms (e : Expr) : Array Expr :=
  go [e] #[]
where
  go : List Expr → Array Expr → Array Expr
    | [], acc => acc
    | e :: rest, acc =>
      let e := e.consumeMData.headBeta
      if e.isAppOfArity sepN 2 then go (e.appFn!.appArg! :: e.appArg! :: rest) acc
      else if e.isConstOf empN then go rest acc
      else go rest (acc.push e)

/-- An item read `c[i]'h` (`GetElem.getElem`) without bound variables (`itemFacts`). -/
def isItemRead (e : Expr) : Bool := e.isAppOfArity ``GetElem.getElem 8 && !e.hasLooseBVars

/-- `f` over the subterms of `e`, a term before its parts and each term once, without the in-bounds proofs of item
reads: a proof is no term of the problem, and it can be large (the cases of what joined paths know, `byPaths`),
much larger still as a tree. -/
partial def foldTerms {σ : Type} (f : σ → Expr → σ) (init : σ) (e : Expr) : σ :=
  (go e (init, {})).1
where
  go (e : Expr) (s : σ × Std.HashSet Expr) : σ × Std.HashSet Expr :=
    if e.isAtomic then (f s.1 e, s.2)
    else if s.2.contains e then s
    else
      let s := (f s.1 e, s.2.insert e)
      match e with
      | .app g a => if g.isAppOfArity ``GetElem.getElem 7 then go g s else go a (go g s)
      | .lam _ t b _ | .forallE _ t b _ => go b (go t s)
      | .letE _ t v b _ => go b (go v (go t s))
      | .mdata _ b | .proj _ _ b => go b s
      | _ => s

/-- The applications in a term (each once, outermost first; `foldTerms`). -/
def subterms (e : Expr) : Array Expr :=
  foldTerms (init := #[]) (e := e) fun acc e => if e.isApp then acc.push e else acc

/-- The number that the closed term `e` is by evaluation: a numeral, a sum of such numbers (the index
`0 + 1` of the second item), or a word's numeral read by `toNat` (a loop's index at its entry). -/
partial def natLit? (e : Expr) : Option Nat :=
  let e := e.consumeMData
  match e with
  | .lit (.natVal n) => some n
  | _ =>
    if e.isAppOfArity ``OfNat.ofNat 3 && (e.getArg! 0).isConstOf ``Nat &&
        (e.getArg! 2).isAppOfArity ``instOfNatNat 1 then natLit? (e.getArg! 1)
    else if e.isAppOfArity ``HAdd.hAdd 6 && (e.getArg! 0).isConstOf ``Nat &&
        (e.getArg! 3).isAppOfArity ``instHAdd 2 && ((e.getArg! 3).getArg! 1).isConstOf ``instAddNat then
      return (← natLit? (e.getArg! 4)) + (← natLit? (e.getArg! 5))
    else if e.isAppOfArity ``BitVec.toNat 2 then do
      let v := e.appArg!.consumeMData
      let n ← if v.isAppOfArity ``BitVec.ofNat 2 then some v.appArg!
        else if v.isAppOfArity ``OfNat.ofNat 3 && (v.getArg! 2).isAppOfArity ``BitVec.instOfNat 2 then
          some (v.getArg! 1) else none
      return (← natLit? n) % 2 ^ (← natLit? (e.getArg! 0))
    else none

/-- The items of the literal collection `c`: a list `[a, b]`, an array `#[a, b]` or a vector `#v[a, b]`. -/
partial def literalItems? (c : Expr) : Option (Array Expr) :=
  let c := c.consumeMData
  if c.isAppOfArity ``Vector.mk 4 then literalItems? (c.getArg! 2)
  else if c.isAppOfArity ``List.toArray 2 || c.isAppOfArity ``Array.mk 2 then literalItems? c.appArg!
  else go c #[]
where go (l : Expr) (acc : Array Expr) : Option (Array Expr) :=
  let l := l.consumeMData
  if l.isAppOfArity ``List.nil 1 then some acc
  else if l.isAppOfArity ``List.cons 3 then go l.appArg! (acc.push (l.getArg! 1))
  else none

/-- The item that `e` reads, if `e` is `c[i]'h` for a literal collection `c` and a literal index `i` in it:
`#v[a, b][0]'h` is `a` by `rfl`, whatever proves the bound (`h` may be an unknown that a fact of the
postcondition finds). An index outside `c`, a computed one and another collection are left. -/
def literalItem? (e : Expr) : Option Expr := do
  guard <| e.isAppOfArity ``GetElem.getElem 8 &&
    [``List.instGetElemNatLtLength, ``Array.instGetElemNatLtSize, ``Vector.instGetElemNatLt].any
      (e.getArg! 4).isAppOf
  let i ← natLit? (e.getArg! 6)
  (← literalItems? (e.getArg! 5))[i]?

/-- `e` mentions an item of a literal collection at a literal index (`literalItem?`). -/
def hasLiteralItem (e : Expr) : Bool := (e.find? (literalItem? · |>.isSome)).isSome

def mkSep (a b : Expr) : Expr := mkApp2 (mkConst sepN) a b

def sepOf (xs : Array Expr) : Expr :=
  if xs.isEmpty then mkConst empN
  else xs.pop.foldr mkSep xs.back!

/-- A constant of the library or of Lean (not generated code, not the user's). -/
def isLibrary (c : Name) : MetaM Bool :=
  return isLibraryConst (← getEnv) c

/-- One unfolding step of a term: a projection of a structure value, or a definition. -/
def unfold1 (e : Expr) : MetaM (Option Expr) := do
  let e := e.headBeta
  let .const c _ := e.getAppFn | return none
  if let some info ← getProjectionFnInfo? c then
    let args := e.getAppArgs
    let some s := args[info.numParams]? | return none
    let s ← whnfD s
    let some ctor := s.getAppFn.constName? | return none
    unless ctor == info.ctorName do return none
    let some fld := s.getAppArgs[info.numParams + info.i]? | return none
    return some (mkAppN fld args[info.numParams + 1:]).headBeta
  if c == sepN || c == empN || c == liftN || c == exN || c == ``ite || c == ``dite then return none
  if isFsymAtom (← getEnv) c then return none
  let some e' ← unfoldDefinition? e | return none
  let e' := e'.headBeta
  -- a definition by cases on a constructor (`resizePost … true`): reduce the match
  if ← isMatcherApp e' then
    let r ← whnfCore e'
    return some r.headBeta
  return some e'

/-- A projection function of a structure (not of a class: an instance stays folded) applied to its
value (`π s …`): the projection's info and the value. -/
def structProjApp? (e : Expr) : MetaM (Option (ProjectionFunctionInfo × Expr)) := do
  let .const c _ := e.getAppFn | return none
  let some info ← getProjectionFnInfo? c | return none
  if info.fromClass then return none
  let some s := e.getAppArgs[info.numParams]? | return none
  return some (info, s)

/-- Whether `e` mentions a projection function of a structure (not of a class) at all: a pure,
conservative test before a traversal that reduces them (`reduceProjsEq`). -/
def hasStructProj (env : Environment) (e : Expr) : Bool :=
  (e.find? fun x => match x with
    | .const c _ => (env.getProjectionFnInfo? c).any (!·.fromClass)
    | _ => false).isSome

/-- `e` with the projections that `sel` selects reduced (`unfold1`), and the items of literal collections
(`literalItem?`). -/
def reduceProjsBy (sel : Expr → MetaM Bool) (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun x => do
    unless ← sel x do return .continue
    match ← (match literalItem? x with | some x' => pure (some x') | none => unfold1 x) with
    | some x' => return .visit x'
    | none => return .continue)

/-- The projections that `reduceProjs` reduces, and `reduceProjsEq`: of a structure value;
`data`: only the data fields of a value that a user definition builds (a ghost value's component
`(gH x r).2`); a predicate (a protocol's invariant `P.inv G m`, a lock's resource `L.R G r`) and
a field of an abbreviation (a lock `L`'s `set`) stay folded, as the protocol's lemmas state
them. An item of a literal collection at a literal index is one more (`literalItem?`): an atom then
names the item itself before the planner ranks and matches it (ledger #item-read-ranks-after-free-atom). -/
def reducesProj (data : Bool) (x : Expr) : MetaM Bool := do
  if (literalItem? x).isSome then return true
  let some (_, s) ← structProjApp? x | return false
  if data then
    let .const d _ := s.getAppFn | return false
    let env ← getEnv
    unless env.isConstructor d do
      if isLibraryConst env d || (← getReducibilityStatus d) == .reducible then
        return false
    if ← forallTelescopeReducing (← inferType x) fun _ b => return b.isProp then
      return false
  return true

/-- Reduce the projections of structure values in `e` (`(finv ctx B).tag` to its field):
`reducesProj`'s. -/
def reduceProjs (e : Expr) (data := false) : MetaM Expr :=
  reduceProjsBy (reducesProj data) e

/-- `e` with its functions `fun x => f x` eta-reduced (`upd_snd_apply` under a binder). -/
def etaAll (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun x => return .done (if x.isLambda then x.eta else x))

/-- The projections that `reduceCtorProjs` reduces, and `reduceCtorProjsEq`: of a constructor
application only (a structure written out, such as an update's bundle `v` that `etaStructArgs`
expanded), not of a definition whose value is a structure (`(inv CI γ e ctx).own` stays as the
caller wrote it). -/
def reducesCtorProj (x : Expr) : MetaM Bool := do
  let some (_, s) ← structProjApp? x | return false
  let .const sc _ := s.getAppFn | return false
  return (← getEnv).isConstructor sc

/-- `reduceProjs` of `reducesCtorProj`'s projections. -/
def reduceCtorProjs (e : Expr) : MetaM Expr :=
  reduceProjsBy reducesCtorProj e

/-- `e` rewritten to `e'`, definitionally equal, by `rfl` as a proof step of its own: the kernel
checks `e =?= e'` alone, not as part of a larger comparison. -/
def rflResult (e e' : Expr) : MetaM (Option Simp.Result) := do
  return some { expr := e', proof? := some (← rflProof e e') }
where
  /-- `rfl : e = e'`, stated as such. -/
  rflProof (e e' : Expr) : MetaM Expr := do
    return mkExpectedPropHint (← mkEqRefl e) (← mkEq e e')

/-- A projection of a structure value that reduces to a constructor application at reducible
transparency but is not one (`(a, r).2.f`) rewritten to its field, with an explicit proof: the
value equals its constructor application `c` by `rfl`, then the projection of `c` is its field by
`rfl`. These are the projections simp's own step (`reduceProjFn?`, `whnf` at simp's reducible
transparency) reduces definitionally; `whnf` reduces the value (`whnfD`: `unfold1`'s,
`unfold1Eq?`).

As one definitional step (simp's `proj` step, or `eq_self` unified up to it) the kernel compares
the two projections' arguments first and can run into its recursion limit on a literal field
(`tests/roadmap/sep-auto/SepAuto/ProjCtorKernel.lean`, ledger `kernel-proj-ctor`); each step here
is one the kernel reduces at once.

`none`: not a projection, a class projection (an instance stays folded), its argument already a
constructor application (one step, reduced at once), not reducing to one, or a field whose type
depends on the value (`congrArg` does not apply; simp's definitional step remains, ledger
`kernel-proj-ctor`). With `unfold` (`unfold1Eq?`) the value is reduced as `unfold1` does
(`whnfD`), and the projection of a constructor application and a dependent field are a step too,
by `rfl` of their own. -/
def projCtorStep? (e : Expr) (unfold := false) : MetaM (Option Simp.Result) := do
  let some (s, i, body, extra) ← view | return none
  let ctorApp := (← isConstructorAppCore? s).isSome
  if ctorApp && !unfold then return none
  let c ← if ctorApp then pure s else if unfold then whnfD s else whnfR s
  let some fld ← projectCore? c i | return none
  let e' := (mkAppN fld extra).headBeta
  if ctorApp then return ← rflResult e e'
  try
    -- `congrArg (fun x => …x…) (rfl : s = c) : e = π c`, stated as `e = e'` (`π c` is `e'` at once)
    let pf ← mkCongrArg (.lam `x (← inferType s) body .default) (← rflResult.rflProof s c)
    return some { expr := e', proof? := some (mkExpectedPropHint pf (← mkEq e e')) }
  catch ex =>
    trace[fsym] "projCtorStep? {e}: {ex.toMessageData}"
    if unfold then rflResult e e' else return none
where
  /-- The structure value, the field index, `e` with the value as `.bvar 0`, and the field's
  arguments. -/
  view : MetaM (Option (Expr × Nat × Expr × Array Expr)) := do
    match e with
    | .proj sn i s =>
      if isClass (← getEnv) sn then return none
      return some (s, i, .proj sn i (.bvar 0), #[])
    | _ =>
      let some (info, s) ← structProjApp? e | return none
      let args := e.getAppArgs
      return some (s, info.i, mkAppN e.getAppFn (args.set! info.numParams (.bvar 0)),
        args.extract (info.numParams + 1))

/-- `m` with `projCtorStep?` at every node that `m.pre` leaves (`pre`): a projection of a value
that reduces to a constructor application gets an explicit proof before simp's own definitional
`proj` step (`reduceStep`) would reduce it. -/
def withProjCtor (m : Simp.Methods) : Simp.Methods :=
  { m with pre := fun e => do
      match ← m.pre e with
      | .continue none =>
        if let some r ← projCtorStep? e then return .visit r
        return .continue none
      | s => return s }

/-- The simp methods of every fsym simp run (`Lean.Meta.simpCore`'s, with `withProjCtor`); a run
that customizes them starts from these (`lazyMethods`, `recConditionalView?`). The remaining
definitional steps: ledger `kernel-proj-ctor`. -/
def fsymMethods (simprocs : Simp.SimprocsArray) (discharge? : Option Simp.Discharge := none) :
    Simp.Methods :=
  withProjCtor <| match discharge? with
    | none => Simp.mkDefaultMethodsCore simprocs
    | some d => Simp.mkMethods simprocs d (wellBehavedDischarge := false)

/-- `Lean.Meta.simp` (Simp/Main.lean) with `fsymMethods`. -/
def fsimp (e : Expr) (ctx : Simp.Context) (simprocs : Simp.SimprocsArray := #[])
    (discharge? : Option Simp.Discharge := none) : MetaM (Simp.Result × Simp.Stats) := do
  profileitM Exception "simp" (← getOptions) do
  Simp.main e ctx (methods := fsymMethods simprocs discharge?)

/-- `unfold1` with a proof. A projection: of a value that reduces to a constructor application
by `projCtorStep?` (the value reduced as `unfold1` does, `whnfD`), else (a projection of a
constructor application, a field whose type depends on the value) by `rfl` as a step of its own,
which the kernel then checks alone: two such steps checked as one definitional step
(`(a, c).2.f` to `c.f` to `s.f`) are `((a, c).2).f =?= s.f`, which can exhaust its recursion
(ledger `kernel-proj-ctor`). A definition: `proof? := none`, definitional (the kernel unfolds
it). -/
def unfold1Eq? (e : Expr) : MetaM (Option Simp.Result) := do
  let e := e.headBeta
  -- (`unfold1` reduces the projection functions, not a raw `.proj`)
  let .const c _ := e.getAppFn | return none
  if (← structProjApp? e).isSome then return ← projCtorStep? e (unfold := true)
  let some e' ← unfold1 e | return none
  -- (a class projection, which `projCtorStep?` keeps folded: `unfold1`'s step by `rfl`)
  if (← getEnv).isProjectionFn c then return ← rflResult e e'
  return some { expr := e' }

/-- The simp result `res` of `e` as one of `r`, definitionally `res.expr` (a reduction that has
no proof step: ledger `kernel-proj-ctor`): its proof restated as `e = r`. -/
def retypeResult (e : Expr) (res : Simp.Result) (r : Expr) : MetaM Simp.Result := do
  if res.expr == r then return res
  let some pf := res.proof? | return { expr := r }
  return { expr := r, proof? := some (mkExpectedPropHint pf (← mkEq e r)) }

/-- `e = r` for the reduction `r` of `e` at the projections `sel` selects (`reduceProjs`,
`reduceCtorProjs`) as a simp result: each step `unfold1Eq?`'s, joined by simp's congruence (no
lemmas, no reduction of its own); `none` when no step has a proof (definitional, as simp's).
Where simp does not reach (an implicit or instance argument, a binder's domain, a dependent
`let`, a proof, a raw `.proj`), the rest is a definitional step from simp's result to `r`
(ledger `kernel-proj-ctor`). -/
def projsEq (e r : Expr) (sel : Expr → MetaM Bool) : MetaM Simp.Result := do
  if r == e then return { expr := e }
  let tr ← getTransparency
  let post : Simp.Simproc := fun x => withTransparency tr do
    unless ← sel x do return .continue
    match ← (match literalItem? x with | some x' => rflResult x x' | none => unfold1Eq? x) with
    | some s => return .visit s
    | none => return .continue
  let (res, _) ← Simp.main e (← Simp.mkContext projEqConfig) (methods := { post })
  if res.expr != r then
    trace[fsym] "reduceProjsEq: simp's {res.expr} is not {r}: the rest definitional"
  retypeResult e res r
where
  /-- simp with no reduction of its own (`reduceStep`, `dsimp`): the only steps are `post`'s. -/
  projEqConfig : Simp.Config :=
    { Simp.neutralConfig with zetaHave := false, dsimp := false, failIfUnchanged := false }

/-- No projection to reduce in `e` (`hasStructProj`), and no literal item: `reduceProjs` and `projsEq`
leave it as it is. Only for `e` without metavariables, which `reduceProjs` (its binders) would instantiate. -/
def noStructProj (e : Expr) : MetaM Bool :=
  return !e.hasExprMVar && !hasStructProj (← getEnv) e && !hasLiteralItem e

/-- `reduceProjs e data` (then `etaAll` when `eta`, definitionally) as a simp result
(`projsEq`): the engine's reductions of projections, each with a proof of its own, as the
kernel needs them (ledger `kernel-proj-ctor`). `reduced`: `reduceProjs e data`, computed
already. The `etaAll` step stays definitional: it is not a projection step. -/
def reduceProjsEq (e : Expr) (data := false) (eta := false) (reduced : Option Expr := none) :
    MetaM Simp.Result := do
  let eta? (r0 : Expr) : MetaM Expr := if eta then etaAll r0 else pure r0
  if ← noStructProj e then return { expr := ← eta? (reduced.getD e) }
  let r0 ← match reduced with
    | some r0 => pure r0
    | none => reduceProjs e data
  retypeResult e (← projsEq e r0 (reducesProj data)) (← eta? r0)

/-- `reduceCtorProjs` as a simp result (`projsEq`). -/
def reduceCtorProjsEq (e : Expr) : MetaM Simp.Result := do
  if ← noStructProj e then return { expr := e }
  projsEq e (← reduceCtorProjs e) reducesCtorProj

/-- `Eq.mp pf h` (`mp`) or `Eq.mpr pf h` for `pf : a = b`, built as it is: `h`'s type is the
proof's side up to an unfolding, which the kernel checks (`mkEqMP` would unify them first). -/
def eqCast (pf h : Expr) (mp := true) : MetaM Expr := do
  let some (_, a, b) := (← instantiateMVars (← inferType pf)).eq? |
    if mp then mkEqMP pf h else mkEqMPR pf h
  return mkApp4 (mkConst (if mp then ``Eq.mp else ``Eq.mpr) [← getLevel a]) a b pf h

/-- A proof `h` of a term (or of one definitionally it: an unfolding) as a proof of its simp
result `r`: by its proof, else definitionally. Its type is `r.expr`: the proof states the side
before simp's last steps without a proof (a `dsimproc`'s fold, `2 ^ 64 - 4096`), and a later
pass reading the fact's type would fold them again. -/
def mpResult (r : Simp.Result) (h : Expr) : MetaM Expr := do
  match r.proof? with
  | some pf =>
    let p ← eqCast pf h
    let some (_, _, b) := (← instantiateMVars (← inferType pf)).eq? | return p
    return if b == r.expr then p else mkExpectedPropHint p r.expr
  | none => return mkExpectedPropHint h r.expr

/-- A proof `h` of the simp result `r` of `t` as a proof of `t`: by its proof, else
definitionally. -/
def mprResult (t : Expr) (r : Simp.Result) (h : Expr) : MetaM Expr :=
  match r.proof? with
  | some pf => eqCast pf h (mp := false)
  | none => return mkExpectedPropHint h t

/-- `List.map f` over a list literal (or a definition of one) expanded to the literal of the
images, beta-reduced (a
table's arms at a call's arguments, `Table.callOr`). Then `reduceProjs` turns an argument of the
call (`(c, ?n, …).2.1`) into the metavariable itself, which unification assigns the program's
literal as written; left as a projection, unification unfolds the literal (`4#64` to its
structure) to meet it. -/
def expandMapLits (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun x => do
    if x.isHeadBetaTarget then return .visit x.headBeta
    unless x.isAppOfArity ``List.map 4 do return .continue
    -- the list itself may be a definition of the proof (a table `targets := [(c₁, g₁), …]`)
    let l ← whnfD x.appArg!
    unless l.isAppOfArity ``List.cons 3 || l.isAppOfArity ``List.nil 1 do return .continue
    return .visit (← whnfD (mkApp x.appFn! l)))

/-- Raw natural-number literals as numerals (`OfNat.ofNat n`): unification can assign a rule's
argument a raw literal (`BitVec.ofNat 6 ?k =?= 3`, an interface's alignment), which the
precondition's atoms (`2 ^ ?k`) must match as the state writes them. Equal up to `instOfNatNat`. -/
def normNatLits (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun x => do
    if x.isAppOfArity ``OfNat.ofNat 3 then return .done x
    if let .lit (.natVal n) := x then return .done (mkNatLit n)
    return .continue)

/-- `f x` of the simp result `r` of `x` (a position `f` in a term: the command of a goal):
`congrArg` at the motive `fun z => f z`. -/
def congrAt (f : Expr → Expr) (x : Expr) (r : Simp.Result) : MetaM Simp.Result := do
  let some pf := r.proof? | return { expr := f r.expr }
  let mot ← withLocalDeclD `z (← inferType x) fun z => mkLambdaFVars #[z] (f z)
  return { expr := f r.expr, proof? := some (← mkCongrArg mot pf) }

/-- `a ⋆ b` of the simp results of `a` and `b`. -/
def sepResult (a b : Simp.Result) : MetaM Simp.Result := do
  Simp.mkCongr (← Simp.mkCongrArg (mkConst sepN) a) b

/-- Unfold an assertion atom while it unfolds to a combination of assertions (not to a raw
predicate `fun r => …`), as a simp result: each step `unfold1Eq?`'s (a projection with a proof),
a `match` reduced definitionally. -/
partial def unfoldAtom (e : Expr) : MetaM Simp.Result := do
  let e := e.consumeMData.headBeta
  if e.isAppOfArity sepN 2 then
    return ← sepResult (← unfoldAtom e.appFn!.appArg!) (← unfoldAtom e.appArg!)
  if e.isAppOf liftN || e.isAppOf exN || e.isConstOf empN then return { expr := e }
  -- a `match` on a constructor (an error union after the case split)
  if let .reduced e' ← reduceMatcher? e then return ← unfoldAtom e'.headBeta
  match ← unfold1Eq? e with
  | some r => if r.expr.consumeMData.isLambda then return { expr := e } else
      r.mkEqTrans (← unfoldAtom r.expr)
  | none => return { expr := e }

/-- `unfoldAtom` on each leaf of a separating conjunction. -/
partial def unfoldLeaves (e : Expr) : MetaM Simp.Result := do
  let e := e.consumeMData.headBeta
  if e.isAppOfArity sepN 2 then
    return ← sepResult (← unfoldLeaves e.appFn!.appArg!) (← unfoldLeaves e.appArg!)
  unfoldAtom e

/-- `unfoldLeaves`, also under the assertion's existentials. -/
partial def unfoldLeavesEx (e : Expr) : MetaM Simp.Result := do
  let r ← unfoldLeaves e
  let e := r.expr
  if e.isAppOfArity sepN 2 then
    return ← r.mkEqTrans (← sepResult (← unfoldLeavesEx e.appFn!.appArg!) (← unfoldLeavesEx e.appArg!))
  unless e.isAppOfArity exN 2 do return r
  let .lam n d b _ := e.appArg! | return r
  withLocalDeclD n d fun x => do
    let b := b.instantiate1 x
    let rb ← unfoldLeavesEx b
    if rb.expr == b then return r
    let pf? ← rb.proof?.mapM fun h => do mkCongrArg e.appFn! (← mkFunExt (← mkLambdaFVars #[x] h))
    r.mkEqTrans { expr := mkApp e.appFn! (← mkLambdaFVars #[x] rb.expr), proof? := pf? }

/-- An assertion unfolded (`unfoldLeaves`), then its projections reduced (`reduceProjsEq`): each
step with its proof. -/
def unfoldReduceEq (X : Expr) : MetaM Simp.Result := do
  let rU ← unfoldLeaves X
  rU.mkEqTrans (← reduceProjsEq rU.expr)

/-- The logic of a goal (the backend): `L.T` of an `FLogic` `L` (sequential programs), the
concurrent `CTriple` (`conc`; `L` is the target type `Tgt`), `L.T` of a `TLogic` `L` (`thr`: a
thread's step, `AutoThread.lean`), or `FErrTriple L` (`err`: a total triple whose errors meet the
predicate `L`, `ErrTriple.lean`). -/
structure Bk where
  conc : Bool
  L : Expr
  thr : Bool := false
  err : Bool := false
  /-- `CTriple P (c.deadline d) Q` (`Core/Deadline.lean`): `(Tgt, d)`; `L` is then `DLine.mk Tgt d`,
  and the goal's program is `c`. -/
  dl : Option (Expr × Expr) := none
  deriving Inhabited, BEq

/-- A field of a literal `DLine`, reduced: a goal that a rule of `D` leaves has its deadline so. -/
partial def dlineField (e : Expr) : Expr :=
  let field? (l : Expr) (i : Nat) :=
    if l.isAppOfArity ``DLine.mk 2 then some (dlineField (l.getArg! i)) else none
  let r? := match e.consumeMData with
    | .proj ``DLine i l => field? l.consumeMData i
    | e =>
      if e.isAppOfArity ``DLine.Tgt 1 then field? e.appArg!.consumeMData 0
      else if e.isAppOfArity ``DLine.stops 1 then field? e.appArg!.consumeMData 1
      else none
  r?.getD e

/-- A goal of the rules of `D`, with its target type and its deadline written out. -/
partial def dlineRead (e : Expr) : Expr :=
  if (e.find? (·.isConstOf ``DLine.mk)).isNone then e else
    e.replace fun s => let r := dlineField s; if r == s then none else some (dlineRead r)

/-- The backend of a call with the deadline `d`. -/
def Bk.deadline (tgt d : Expr) : Bk :=
  let (tgt, d) := (dlineField tgt, dlineField d)
  { conc := true, L := mkApp2 (mkConst ``DLine.mk) tgt d, dl := some (tgt, d) }

/-- The deadline of the goal in the form of the rules of `D`, `L.stops`. A deadline whose length the walk
determines ends in an unknown `?b`, and unification does not see that `?b` is `(DLine.mk Tgt ?b).stops`:
every goal states it so. -/
def Bk.stops (B : Bk) : Expr := mkApp (mkConst ``DLine.stops) B.L

/-- The target type of a call's backend. -/
def Bk.tgt (B : Bk) : Expr := (B.dl.map (·.1)).getD B.L

/-- Partial correctness: partial (`FTriple`, `FTTriple`) rules apply too. -/
def Bk.part (B : Bk) : Bool :=
  B.conc && B.dl.isNone || B.L.isConstOf ``FLogic.partial || B.L.isConstOf ``TLogic.partial

/-- The backend's version of a structural lemma of `AutoRules.lean` (`C.n` for `CTriple`, `Th.n`
for a thread logic, with the same arguments). -/
def Bk.nm (B : Bk) (n : Name) : Name :=
  if B.dl.isSome then n.getPrefix ++ `D ++ .mkSimple n.getString!
  else if B.conc then n.getPrefix ++ `C ++ .mkSimple n.getString!
  else if B.thr then n.getPrefix ++ `Th ++ .mkSimple n.getString!
  else if B.err then n.getPrefix ++ `Er ++ .mkSimple n.getString!
  else n

/-- A goal `L.T P c Q`, `CTriple P c Q` or `FErrTriple E P c Q`: `(B, α, P, c, Q)`;
`FTotalTriple`/`FTriple` goals are restated as `L.T` of an `FLogic`, `FTTotalTriple`/`FTTriple`
goals as `L.T` of a `TLogic`. -/
def view (g : MVarId) : MetaM (MVarId × Bk × Expr × Expr × Expr × Expr) := do
  let t ← instantiateMVars (← g.getType)
  let t := t.consumeMData
  for (T, conc, thr, err) in [(``FLogic.T, false, false, false), (``CTriple, true, false, false),
      (``TLogic.T, false, true, false), (``FErrTriple, false, false, true)] do
    if t.isAppOfArity T 5 then
      let a := t.getAppArgs
      if conc && a[3]!.consumeMData.isAppOfArity ``ConcM.deadline 4 then
        let x := a[3]!.consumeMData
        -- (a rule of `D` gives the oracle's type as `(DLine.mk T d).Tgt`, also in the instances)
        let tgt (e : Expr) := e.replace fun s =>
          if s.isAppOfArity ``DLine.Tgt 1 && s.appArg!.isAppOfArity ``DLine.mk 2 then
            some (s.appArg!.getArg! 0) else none
        let a := a.set! 0 (tgt a[0]!)
        let (B, d, c) := (Bk.deadline a[0]! (x.getArg! 2), x.getArg! 2, tgt (x.getArg! 3))
        let t' := mkAppN t.getAppFn
          (a.set! 3 (mkApp4 x.getAppFn a[0]! (tgt (x.getArg! 1)) B.stops c))
        let g ← if t' == t then pure g else do
          let g' ← mkFreshExprSyntheticOpaqueMVar t' (← g.getTag)
          g.assign g'
          pure g'.mvarId!
        return (g, B, a[1]!, a[2]!, c.consumeMData, a[4]!)
      return (g, { conc, L := a[0]!, thr, err }, a[1]!, a[2]!, a[3]!.consumeMData, a[4]!)
  for (k, T, L, thr) in [(``FTotalTriple, ``FLogic.T, ``FLogic.total, false),
      (``FTriple, ``FLogic.T, ``FLogic.partial, false), (``FTTotalTriple, ``TLogic.T, ``TLogic.total, true),
      (``FTTriple, ``TLogic.T, ``TLogic.partial, true)] do
    if t.isAppOfArity k 4 then
      let a := t.getAppArgs
      let L := mkConst L
      let g' ← g.replaceTargetDefEq (mkAppN (mkConst T) #[L, a[0]!, a[1]!, a[2]!, a[3]!])
      return (g', { conc := false, L, thr }, a[0]!, a[1]!, a[2]!.consumeMData, a[3]!)
  throwError "fsym: expected an FTotalTriple, FTriple, FLogic.T, CTriple, FTTotalTriple, FTTriple, \
    TLogic.T or FErrTriple goal{indentExpr t}"

/-- The one goal that the lemma `e` leaves of `g`. An unknown that `e` names (a deadline's) is no goal. -/
def applyOne? (g : MVarId) (e : Expr) : MetaM (Option MVarId) := do
  let known ← getMVarsNoDelayed e
  let [g'] := (← g.apply e).filter (!known.contains ·) | return none
  return g'

def mkT (B : Bk) (α P c Q : Expr) : Expr :=
  if let some (tgt, _) := B.dl then
    mkAppN (mkConst ``CTriple) #[tgt, α, P, mkApp4 (mkConst ``ConcM.deadline) tgt α B.stops c, Q]
  else
  mkAppN (mkConst (if B.conc then ``CTriple else if B.thr then ``TLogic.T
      else if B.err then ``FErrTriple else ``FLogic.T))
    #[B.L, α, P, c, Q]

/-- `whnfR` can expose the kernel projection `L.1` in place of `FLogic.T L`. -/
private def ruleLogic? (concl : Expr) : Option Expr := do
  if concl.isAppOfArity ``FLogic.T 5 then return concl.getArg! 0
  let .proj ``FLogic 0 logic := concl.getAppFn | none
  guard (concl.getAppNumArgs == 4)
  return logic

/-- The kind of a rule's conclusion: a total (`FTotalTriple`) or partial (`FTriple`) triple,
a rule in a given `FLogic`, a thread's (`FTTotalTriple`, `FTTriple`), a concurrent `CTriple`, or
an error rule (`FErrTriple`, a command that throws); `(kind, command)`. -/
def ruleConcl? (concl : Expr) : Option (Name × Expr) :=
  if concl.isAppOfArity ``CTriple 5 then some (``CTriple, concl.getArg! 3)
  else if concl.isAppOfArity ``FErrTriple 5 then some (``FErrTriple, concl.getArg! 3)
  else if (ruleLogic? concl).isSome then some (``FLogic.T, concl.appFn!.appArg!)
  else
    [``FTotalTriple, ``FTriple, ``FTTotalTriple, ``FTTriple].findSome? fun k =>
      if concl.isAppOfArity k 4 then some (k, concl.getArg! 2) else none

/-- `P.WP t x Q G m n` (`Proto.WP`, a thread's run in a protocol: the `WP` backend). -/
def wpN : Name := ``Zig.Conc.Proto.WP

/-- The arguments `#[Tgt, γ, P, α, t, x, Q, G, m, n]` of a `WP` goal. -/
def wpArgs? (e : Expr) : Option (Array Expr) :=
  let e := e.consumeMData
  if e.isAppOfArity wpN 10 then some e.getAppArgs else none

/-- The postcondition argument of a goal's judgment (`view`'s and `wpArgs?`'s), without
restating the goal. -/
def postArg? (t : Expr) : Option Expr :=
  let t := t.consumeMData
  if [``FLogic.T, ``CTriple, ``TLogic.T, ``FErrTriple].any (t.isAppOfArity · 5) then some (t.getArg! 4)
  else if [``FTotalTriple, ``FTriple, ``FTTotalTriple, ``FTTriple].any (t.isAppOfArity · 4) then
    some (t.getArg! 3)
  else (wpArgs? t).map (·[6]!)

/-- The key of a `WP` rule or command `x`: the head of the command, through `StateT.run` (a
step of a concurrent body `(c : CM σ α).run s`). -/
def wpKey (x : Expr) : Name :=
  let x := x.consumeMData
  let x := if x.isAppOfArity ``StateT.run 5 then x.getArg! 3 else x
  match x.consumeMData.getAppFn with
  | .const c _ => `wp ++ c
  | .fvar _ => `wp.fvar
  | _ => `wp

/-- A thread's rule kind (`FTTotalTriple`, `FTTriple`). -/
def isThreadKind (k : Name) : Bool := k == ``FTTotalTriple || k == ``FTTriple

/-- The head of a command or an atom, through `StateT.lift` and `up`: a cheap filter before
unification (which may unfold definitions). -/
partial def headKey (e : Expr) : Name :=
  let e := e.consumeMData
  if e.isAppOfArity ``StateT.lift 5 || e.isAppOfArity ``Zig.FAssn.up 1 then
    let k := headKey e.appArg!
    if k == .anonymous then .anonymous else `lift ++ k
  else match e.getAppFn with
    | .const c _ => c
    | .fvar _ => `fvar
    | _ => .anonymous

/-- The heads of `a` and `b` may agree (`headKey`; an unknown head agrees with any head): the
filter of `unifyKeyed` and `unifyAtom`. -/
def headsMeet (a b : Expr) : Bool :=
  let ka := headKey a
  let kb := headKey b
  ka == kb || ka == .anonymous || kb == .anonymous

/-- One reducible unfolding of `e`'s head constant (`MM σ` to `StateT σ MemM`), beta-reduced. -/
def unfoldReducible? (e : Expr) : MetaM (Option Expr) := do
  let .const c _ := e.getAppFn | return none
  unless ← isReducible c do return none
  return (← withReducible (unfoldDefinition? e)).map (·.headBeta)

/-- A value type, whose ground values `unifyKeyed` compares by evaluation: `BitVec`, `Nat`,
`Int`, an enumeration (`Bool`, a generated exhaustive enum), or a structure whose fields are
values or proofs (a generated non-exhaustive enum `⟨bits⟩`, a packed or plain struct of values),
not through itself (`seen`). Never a command, a function, an assertion or a container. -/
partial def isValueType (ty : Expr) (seen : List Name := []) : MetaM Bool := do
  let ty ← whnfR ty
  if ty.isAppOfArity ``BitVec 1 || ty.isConstOf ``Nat || ty.isConstOf ``Int then return true
  let .const n us := ty.getAppFn | return false
  if ← isEnumType n then return true
  let env ← getEnv
  unless isStructure env n && !seen.contains n do return false
  let ctor := getStructureCtor env n
  let fieldsTy ← instantiateForall (ctor.toConstantVal.instantiateTypeLevelParams us) ty.getAppArgs
  forallTelescopeReducing fieldsTy fun fields _ => fields.allM fun f => do
    let t ← inferType f
    return (← isProp t) || (← isValueType t (n :: seen))

/-- `isDefEq a b` for a rule's term `a` that is not a bare unknown: `isDefEq` unfolds both sides,
and its structure eta can assign an unknown a value of another type, which only the kernel
rejects at the end of the walk (`fun x => x.elem 1 ?i` with `?i : BitVec 64` against
`fun x => x.elemOf 1 (4 : BitVec 32)` sets `?i := { toFin := ⟨4 % 2 ^ 32, _⟩ }`, a `Fin (2 ^ 32)`
in a `BitVec 64`; ledger unify-binder-ill-typed). So the rule's term with its assignments is
type-checked (`Meta.isTypeCorrect`, at every transparency, as the kernel), and so is the goal's
term when it had unknowns of its own; an ill-typed one fails the unification (its assignments
undone): the next rule is tried. -/
def isDefEqChecked (a b : Expr) : MetaM Bool :=
  commitWhen do
    let goalUnknowns := (← instantiateMVars b).hasExprMVar
    unless ← isDefEq a b do return false
    withTransparency .all do
      unless ← isTypeCorrect (← instantiateMVars a) do return false
      if goalUnknowns then isTypeCorrect (← instantiateMVars b) else pure true

/-- Unify when the heads agree. Applications of one constant are unified argument by argument
(without unfolding the constant when the arguments differ: `load (BitVec 64) …` against
`load Ptr …` fails without unfolding `load`). Ground terms whose heads differ are unfolded when
the heads are reducible (a rule stated at `StateT σ MemM` matches the generated `MM σ`, ledger
#4), and ground values of a value type (`isValueType`) are compared by evaluation (a generated
enum literal `mem_Alignment.«1»` against the `{ bits := 0#6 }` that Zig 0.14.1's run-time
`Alignment.fromByteUnits(1)` gives, ledger `enum-literal-unify`). Otherwise `isDefEq`, its
assignments type-checked unless `a` is a bare unknown (whose assignment `isDefEq` type-checks
itself; `isDefEqChecked`). -/
partial def unifyKeyed (a b : Expr) (anyGround := false) : MetaM Bool := do
  if !headsMeet a b then
    -- values (words, numbers, flags) of different heads may still be equal by unfolding
    -- (`os.protReadWrite` and the generated `Packed.toBits (Packed.ofBits 3)`)
    -- ground values only: a pattern with metavariables must not be matched by unfolding
    -- proofs are irrelevant (a generated `_proof_1` against the rule's proof argument)
    if ← isProof a then return ← isDefEq a b
    if (← instantiateMVars a).hasExprMVar || (← instantiateMVars b).hasExprMVar then return false
    if let some a' ← unfoldReducible? a then return ← unifyKeyed a' b anyGround
    if let some b' ← unfoldReducible? b then return ← unifyKeyed a b' anyGround
    -- (a `WP` rule's command is a sync op of values of any type: a lock's states `S.unl`)
    unless anyGround || (← isValueType (← inferType a)) do return false
    return ← isDefEq a b
  let a := a.consumeMData
  let b := b.consumeMData
  if let .const ca _ := a.getAppFn then
    if let .const cb _ := b.getAppFn then
      if ca == cb && a.getAppNumArgs == b.getAppNumArgs then
        unless ← isDefEq a.getAppFn b.getAppFn do return false
        for (x, y) in a.getAppArgs.zip b.getAppArgs do
          unless ← unifyKeyed x y anyGround do return false
        return true
  if a.isMVar then isDefEq a b else isDefEqChecked a b

/-- Unify atoms when the heads agree, without unfolding values. -/
def unifyAtom (a b : Expr) : MetaM Bool := do
  unless headsMeet a b do return false
  withReducibleAndInstances (isDefEq a b)

/-- Unify the atom `P y₁ … yₙ` with the unknown family `?P x₁ … xₙ` argument by argument, never by a
constant `?P := fun _ => …`: a state atom is taken as a family's only if it is about the family's
known arguments. -/
def unifyFamily (a b : Expr) : MetaM Bool := withReducibleAndInstances do
  let n := a.getAppNumArgs
  if b.getAppNumArgs < n then return false
  let bf := b.stripArgsN n
  unless ← isDefEq (← inferType a.getAppFn) (← inferType bf) do return false
  for x in a.getAppArgs, y in b.getAppArgsN n do
    unless ← isDefEq x y do return false
  isDefEq a.getAppFn bf

/-! ## Solvers -/

/-- Run a tactic on a goal; `true` if it closed the goal (else the state is restored). Without
error recovery: a failing step is a failure, never a goal closed by `sorry` with a logged error. -/
def closeWith (g : MVarId) (tac : Syntax) : TacticM Bool := do
  let s ← saveState
  try
    let gs ← withoutRecover <| evalTacticAt tac g
    if gs.isEmpty then return true
    s.restore; return false
  catch _ => s.restore; return false

/-- The unreachable-case check of the `WP` walk: `contradiction` with every hypothesis read up to
reducible unfolding (a hypothesis `False` or of another empty type, `p` and `¬p`, `a ≠ a`, an
equation of two constructors, a closed fact that `decide` refutes). Lean's `contradiction`
reduces each hypothesis and each side of an equation with default transparency, which evaluates
a fact of decoded bytes of a symbolic memory (ledger wp-contradiction-whnf). -/
def refute (g : MVarId) : MetaM Bool := g.withContext do
  let s ← saveState
  try
    if ← withReducible (g.contradictionCore { emptyType := false }) then return true
    -- (an empty type: `False`, `Empty`, as `whnfR` shows it; Lean's check reduces every
    -- hypothesis with `whnfD` and splits an indexed family, `Eq` of a decode among them)
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let .const c _ := (← whnfR (← instantiateMVars d.type)).getAppFn | continue
      let some (.inductInfo info) := (← getEnv).find? c | continue
      unless info.ctors.isEmpty && info.numIndices == 0 do continue
      -- (no constructor: no case)
      discard <| g.cases d.fvarId
      return true
    return false
  catch _ => s.restore; return false

/-- `e` is `2 ^ x` (natural numbers, `x` not a literal). -/
def isSymPow (e : Expr) : Bool :=
  e.isAppOfArity ``HPow.hPow 6 && (e.getAppArgs[4]!.nat? == some 2) &&
    (e.getAppArgs[5]!.nat?).isNone && (e.getArg! 0).isConstOf ``Nat

/-- The terms of a proposition that `extraFacts` states facts about, each once, in the order of the traversal. -/
structure ArithTerms where
  /-- The symbolic powers of two `2 ^ x` (`isSymPow`). -/
  pows : Array Expr := #[]
  /-- The remainders `z % 2 ^ x` of natural numbers by such a power. -/
  powMods : Array Expr := #[]
  /-- The remainders `z % m` of natural numbers by a divisor `m` that is neither a literal (which `omega`
  reads) nor a symbolic power of two; not under a binder whose variable they name (`∀ i, … (h + i) % c …`:
  no fact about them is a term of the context). -/
  symMods : Array Expr := #[]
  /-- The literal powers of two `L` of the remainders `z % L` of natural numbers. -/
  lits : Array Nat := #[]
  /-- The subterms `a &&& b` of natural numbers. -/
  ands : Array Expr := #[]
  /-- The truncated differences `2 ^ x - L` of natural numbers, `L` a literal power of two
  (`mem.Alignment`'s extra bytes over a page, `@max(alignment, page) - page`), as `(2 ^ x, L)`. -/
  powSubs : Array (Expr × Nat) := #[]
  /-- The widths `w` of the terms `x.toNat` (`x : BitVec w`, `w` a literal). -/
  widths : Array Nat := #[]

/-- The elements of `ys` added to `xs`, each once. -/
def addNew {α : Type} [BEq α] (xs ys : Array α) : Array α :=
  ys.foldl (fun xs y => if xs.contains y then xs else xs.push y) xs

/-- The terms of both. -/
def ArithTerms.union (s t : ArithTerms) : ArithTerms where
  pows := addNew s.pows t.pows
  powMods := addNew s.powMods t.powMods
  symMods := addNew s.symMods t.symMods
  lits := addNew s.lits t.lits
  ands := addNew s.ands t.ands
  powSubs := addNew s.powSubs t.powSubs
  widths := addNew s.widths t.widths

/-- The terms `extraFacts` states facts about in `e`, by one traversal. -/
def ArithTerms.of (e : Expr) : ArithTerms :=
  foldTerms (init := {}) (e := e) fun s e =>
    let isNat (i : Nat) := (e.getArg! i).isConstOf ``Nat
    let powTwo? (e : Expr) : Option Nat := e.nat?.filter fun c => c > 1 && c &&& (c - 1) == 0
    match e.getAppFn.constName? with
    | some ``HPow.hPow => if isSymPow e then { s with pows := addNew s.pows #[e] } else s
    | some ``HMod.hMod =>
      if !(e.isAppOfArity ``HMod.hMod 6 && isNat 0) then s
      else if isSymPow e.appArg! then { s with powMods := addNew s.powMods #[e] }
      else if e.appArg!.nat?.isSome then { s with lits := addNew s.lits (powTwo? e.appArg!).toArray }
      else if isNat 1 && !e.hasLooseBVars then { s with symMods := addNew s.symMods #[e] }
      else s
    | some ``HAnd.hAnd => if e.isAppOfArity ``HAnd.hAnd 6 && isNat 0 then { s with ands := addNew s.ands #[e] } else s
    | some ``HSub.hSub =>
      if e.isAppOfArity ``HSub.hSub 6 && isNat 0 && isSymPow (e.getArg! 4) && !(e.getArg! 4).hasLooseBVars then
        { s with powSubs := addNew s.powSubs ((powTwo? e.appArg!).map (e.getArg! 4, ·)).toArray }
      else s
    | some ``BitVec.toNat =>
      if e.isAppOfArity ``BitVec.toNat 2 then { s with widths := addNew s.widths (e.getArg! 0).nat?.toArray } else s
    | _ => s

/-- A hypothesis of a join of paths (`joinWalk`): the rest's statement, or what the paths know. No
search reads it as a fact. -/
def isJoinHyp (ty : Expr) : Bool :=
  ty.consumeMData.isAppOfArity ``JoinRest 1 || ty.consumeMData.isAppOfArity ``Paths 1

/-- The hypotheses (propositions) of the context. -/
def propHyps : MetaM (Array LocalDecl) := do
  let mut out := #[]
  for d in ← getLCtx do
    unless d.isImplementationDetail || isJoinHyp d.type do
      if ← isProp d.type then out := out.push d
  return out



/-- One resource/request/fact state on the active path of a speculative view retry. Facts are
deduplicated proposition types, so another proof of the same fact is not search progress. -/
structure ViewRetryState where
  resources : List Expr
  requests : List Expr
  facts : List Expr

def ViewRetryState.same (s t : ViewRetryState) : Bool :=
  s.resources.isPerm t.resources && s.requests.isPerm t.requests && s.facts.isPerm t.facts


/-- A recognized total-group step. This is traversal context, not a proof assumption or a
registry. Only the root's local contract can create it; every walk restores its caller's value. -/
structure RecBoundary where
  members : Array Name
  invocation : Expr
  entered : Bool := false

/-- A return into an unknown exit post `?E as` (a registered loop's exit `(label, s)`; P09-E2):
the update `proof : EUpd P (?E as)` that the return left, and the return's strongest post `sp`
(over `?E`'s context, `sp as` its state) with `pf : EUpd P (sp as)`. `finishExits` joins the
notes of `?E`. -/
structure ExitNote where
  post : MVarId
  proof : MVarId
  sp : Expr
  pf : Expr
  P : Expr
  args : Array Expr
  deriving Inhabited

/-- **The step budget**: the steps that a path of a walk may take without making the program shorter (an
inlining, a split on a variable, a retry with more facts or views). It bounds the engine's own loops,
not the program: each command that a rule runs and each `if` that is replaced by a branch starts it
anew, so a long function needs no more of it than a short one. `maxHeartbeats` bounds the whole walk. -/
def stepBudget : Nat := 400

/-- A path that reached the end of the command whose paths join (`joinWalk`): its goal, about the
rest of the program, and the walk's state there. -/
structure JoinPath where
  goal : MVarId
  /-- The goal's type when the path came to wait (`JoinPath.live`). -/
  type : Expr
  fuel : Nat
  substs : Std.HashMap FVarId Expr
  boundary : Option RecBoundary
  /-- It has shown the registered state at its label (`labelState?`): that state is its precondition. -/
  stated : Bool := false
  deriving Inhabited

/-- The join in progress `id`, with the paths that reached its end. The mark `shown` is the one that a path reaches
when it has shown the registered state at its label. -/
structure JoinFrame where
  id : Nat
  shown : Nat
  paths : Array JoinPath := #[]

/-- **The facts next to a constructor fold** (`closeEntail`, ledger #fold-hides-refuted-fact). A plan
tries every constructor for a list that an atom of the postcondition is stuck on. Where one of them
finds all atoms, and the others miss some, the update fails for the facts about that list and for
nothing else.
* `close`: only a fold that closes the update is kept; the update is left, for the views, updates and
  splits that may still close it.
* `seen`: the same, and a fold was the only one with a plan: the last attempt can keep it.
* `keep`: that attempt (`planFoldFacts`): the fold is kept and its unproved facts are the goals. -/
inductive FoldFacts where
  | close | seen | keep
  deriving BEq

/-- The caches of one run of `fsym` (theorems are elaborated in parallel: no global state).
* `hyp`: the `fsym_arith` normal form of each hypothesis, by `FVarId` (a hypothesis' type only
  changes up to definitional equality): `none` if unchanged, else the new proposition and its
  proof (over the original hypotheses only).
* `disch`: side conditions the discharger proved; a proof is reused where its free variables
  are in scope.
* `dischFail`: side conditions the discharger failed on, with the fact sets it failed with
  (retried only with other facts, `failCached`).
* `facts`: the facts of the current arithmetic problem (proofs over the goal's hypotheses of
  propositions in normal form), which the discharger works from.
* `probe`: probes (a mask, remainder, case or `if` fact for a term): a proof (reused where in
  scope), or the number of facts it failed with (retried only with more facts).
* `ctx`: the simp context of the arithmetic solver, built at the start of the run before any
  backtracking (adding a theorem may create auxiliary lemmas, which a restored state would
  lose). -/
structure RunCaches where
  hyp : IO.Ref (Std.HashMap FVarId (Option (Expr × Expr)))
  disch : IO.Ref (Std.HashMap Expr (Option Expr))
  dischFail : IO.Ref (Std.HashMap Expr (Array (Std.HashSet Expr)))
  facts : IO.Ref (Array Expr)
  probe : IO.Ref (Std.HashMap Expr (Expr ⊕ Nat))
  ctx : IO.Ref (Option (Simp.Context × Simp.SimprocsArray))
  /-- The program simp context (`fsym_norm`, the caller's lemmas, the simprocs). -/
  prog : IO.Ref (Option (Simp.Context × Simp.SimprocsArray))
  /-- The registered rules with the head of their command (`headKey`). -/
  rules : IO.Ref (Option (Array (Name × Name)))
  /-- The simp context that folds generated indirect calls (concurrent bodies). -/
  fold : IO.Ref (Option Simp.Context)
  /-- The facts lemmas (`@[fsym_facts]`) with the head of their assertion (`headKey`) and whether
  their fact is on demand (`OnDemand`). -/
  factLemmas : IO.Ref (Option (Array (Array Name × Name × Bool)))
  /-- Failed case probes of split terms (`detProbe`): the fact sets they failed with. -/
  detFail : IO.Ref (Std.HashMap Expr (Array (Std.HashSet Expr)))
  /-- The simp context that turns Boolean tests into propositions (`boolFactCtx`). -/
  boolCtx : IO.Ref (Option Simp.Context)
  /-- Derived fields (`encFieldOf?`) by the value's encoding, the field's encoding and offset:
  `get`, `set` and the `EncField` proof (closed terms), or `none`. -/
  fields : IO.Ref (Std.HashMap (Expr × Expr × Nat) (Option (Expr × Expr × Expr)))
  /-- Derived struct layouts (`structLayoutOf?`) and `LawfulEnc` and `LawfulPacked` instances
  (`lawfulEncOf?`, `lawfulPackedOf?`) by type, or `none`. -/
  layouts : IO.Ref (Std.HashMap Expr (Option (Expr × Array (Nat × Nat × Nat × Option Nat))))
  lawful : IO.Ref (Std.HashMap Expr (Option Expr))
  /-- The failed demands of the current step (unknowns abstracted): an original failed atom,
  or requested known atoms separated from that intact target on the right (`viewDemand`). -/
  wanted : IO.Ref (Array AbstractMVarsResult)
  /-- The conditions of the current step that a plan of a rule's precondition met undecided in
  an assertion-level `if` (the rule's `relBytes … n len …`, or the state's) while it had a frame
  to infer (`noteSplit`): one frame cannot serve both cases, so the planner's own split fails;
  when no rule applies, the walk splits the goal on such a condition (`walkCore`), as on a rule's
  undecided side condition. Also the locals that a `match` met there waits for (`noteLocal`), each
  a variable of a data type. -/
  splits : IO.Ref (Array Expr)
  /-- The atoms the innermost plan of a rule's precondition missed, each occurrence (`wanted`
  keeps each once per step; `none` outside a plan, `withPlanNotes`), and the rules of the
  current step whose precondition had no plan, for a report (P09-E3; collected only while a
  report is). -/
  planNotes : IO.Ref (Option (Array AbstractMVarsResult))
  plans : IO.Ref (Array Report.Plan)
  /-- The unknown posts that the walk infers at returns into them applied to computed arguments
  (P09-E2, `noteExit`): the exit posts that the engine created (a registered loop without
  `B.post`, `loopInvRule?`) and the goal's unknown postcondition (`run`; after a case split that
  reverted a variable it takes, the unknown it is assigned through, `?Q' true v`). No other
  unknown is noted at a return (`exitPosts`). -/
  inferPosts : IO.Ref (Array MVarId)
  /-- Nested existential witnesses shared with an enclosing WP obligation. -/
  wpWitnesses : IO.Ref (Std.HashSet MVarId)
  /-- Returns into an unknown exit post (`noteExit`): joined into the unknown when its walk ends
  (`finishExits`). -/
  exits : IO.Ref (Array ExitNote)
  /-- The program a view retries and its active retry states. A new intermediate resource or
  request, or a new fact, can progress; repeating the same state cannot start another view.
  The previous path is restored by `walk.viewed`, never cached as a negative result. -/
  viewProg : IO.Ref (Option (Expr × Array ViewRetryState))
  /-- The program whose step no case of the joined paths gets past (`perPath` in `walkCore`): a view's
  retry of it does not try the cases again. -/
  casesProg : IO.Ref (Option Expr)
  recBoundary : IO.Ref (Option RecBoundary)
  /-- The body of the registered loop whose step this path has entered and not yet opened
  (`groupBody?`). Scoped to a path by `walk`, as `recBoundary` is. -/
  loopBody : IO.Ref (Option Name)
  /-- The context the caller's terms (`fsym [t]`) were elaborated in (`refreshUser`). -/
  userCtx : IO.Ref LocalContext
  /-- The `WP` backend's simp contexts: concurrent bodies, and hypotheses after a stop. -/
  wpProg : IO.Ref (Option (Simp.Context × Simp.SimprocsArray))
  wpHyp : IO.Ref (Option Simp.Context)
  /-- The substitutions of the run (`destruct`): a local that a fact eliminated, by its value,
  and a local that a substitution reverted and introduced again, by the new local, and a
  hypothesis replaced at a reduced type (`replaceHyp`), by the new local cast back
  (`refreshUser` relates a caller's term to the context after them, `liveFVar?` a fact). -/
  substs : IO.Ref (Std.HashMap FVarId Expr)
  /-- The substitutions of each goal's branch (`eachBranch`): the branches of a split are split
  before either is walked, and each may substitute a local of the context they share. -/
  branchSubsts : IO.Ref (Std.HashMap MVarId (Std.HashMap FVarId Expr))
  /-- The heads of the assertions that the caller's updates produce (`fsym [u]`, `u : EUpd X Y`):
  a postcondition's atom of such a head is the update's to close, not unfolded (`instQ`), except
  in a return's last attempt, when no update applies (`updUnfold`). -/
  updHeads : IO.Ref (Array Name)
  updUnfold : IO.Ref Bool
  /-- An entailment that has no plan because a `match` waits for a local does not split on it, only
  notes it (`noteLocal`): a return's first attempt, whose facts and views come before a split. -/
  deferMatch : IO.Ref Bool
  /-- The facts of an atom or a pair of atoms (`atomFacts`, when there are some): reused while
  the locals of their proofs are in the context (each walk's `addFacts` probes every pair). -/
  atomFacts : IO.Ref (Std.HashMap Expr (Array (Name × Expr × Expr × Bool)))
  /-- The arithmetic goals the solver failed on since the last `addFacts` that bound a term by a
  closed number (`noteAsk`): the goals the facts on demand (`OnDemand`) are added for. Never
  rolled back: a failed attempt's goal is what the stuck step asks for. -/
  asks : IO.Ref (Array Expr)
  /-- The caller's lemmas whose conclusion is a proposition other than an equation, or an equation
  from another fact (`isChainEq`) (`fsym [l]`, a protocol's step lemma): a side goal of a `WP`
  walk that one concludes is proved by it, its premises side goals again (`wpChain`); and the
  depth of that chaining. -/
  chain : IO.Ref (Array Expr)
  chainDepth : IO.Ref Nat
  /-- The depth of the planner's constructor folds in progress (`closeEntail`, `ctorFold`: a
  postcondition's atom stuck on an unknown of a recursive type, tried at each constructor). -/
  foldDepth : IO.Ref Nat
  /-- Whether those folds keep one that leaves facts (`FoldFacts`). -/
  foldFacts : IO.Ref FoldFacts
  /-- The caller's lemmas whose conclusion is an arithmetic fact (`fsym [l]`, a protocol's
  `Shape X m → sum X ≤ 4`): applied to a new hypothesis of a `WP` walk that is their first
  premise, their conclusion a new fact for the arithmetic (`wpForward`). -/
  forward : IO.Ref (Array Expr)
  /-- The caller's run lemmas (`fsym [l]`, a premise a step's run: a protocol's spawn lemma), as
  the library's `@[fsym_run]` ones (`wpRunFacts`). -/
  runFwd : IO.Ref (Array Expr)
  /-- The caller's lemmas whose conclusion is an `∃` (`fsym [l]`, a protocol's start with the
  part a thread keeps, `∃ rM, …`): from a new hypothesis that is their first premise, the others
  side goals of the walk, their conclusion as new hypotheses (`wpForwardEx`); and an `∃` side goal
  as a whole (`wpChain`). -/
  forwardEx : IO.Ref (Array Expr)
  /-- The pairs (lemma, hypothesis) `wpForwardEx` tried. -/
  fwdTried : IO.Ref (Std.HashSet (Nat × FVarId))
  /-- A search in progress ran out of its fuel (`outOfFuel`, `limitedRun`). -/
  fuelOut : IO.Ref Bool
  /-- The subterms of the run's `omega` certificates (`omegaRaw`), each distinct term once, up to
  `Expr.equal` (binder names and annotations count). Never rolled back: an entry only shares. A
  persistent set: the caches of a run are shared between threads (`fsymRuns`), so the runtime
  never updates them in place, and an insertion into a hash set would copy all of it. -/
  omegaTerms : IO.Ref (PersistentHashSet ExprStructEq)
  /-- The run's matchers by their type, the first of each value (`canonMatcher`), and each
  matcher met with that first one. -/
  matchers : IO.Ref (PersistentHashMap Expr (Array Name))
  matcherOf : IO.Ref (PersistentHashMap Name Name)
  /-- What the arithmetic reads off a proposition (`arithTerms`), and the rewrites of the context's
  equations by their locals and types (`localRewrites`): functions of the key alone, so never rolled
  back. Persistent maps, as `omegaTerms`. -/
  arithTerms : IO.Ref (PersistentHashMap Expr ArithTerms)
  /-- The questions that `omega` did not prove (`omegaRaw`): the transparency, the statement and the
  propositions of the facts in their order. The answer depends on nothing else, so no restore of the
  walk drops it (`saveArith`). A persistent set, as `omegaTerms`: an insertion into a hash set would copy
  all of it. -/
  omegaFail : IO.Ref (PersistentHashSet (TransparencyMode × Expr × Array Expr))
  /-- The questions that `omega` proved (`omegaRaw`), under the same key: the numbers of the facts that the
  proof uses, and the proof as a function of these. -/
  omegaProved : IO.Ref (PersistentHashMap (TransparencyMode × Expr × Array Expr) (Array Nat × Expr))
  rewrites : IO.Ref (PersistentHashMap (Array (FVarId × Expr)) SimpTheorems)
  /-- The joins in progress, the innermost last (`joinWalk`), and the number of the next one. -/
  joins : IO.Ref (Array JoinFrame)
  joinCount : IO.Ref Nat

def RunCaches.new : IO RunCaches :=
  return { hyp := ← IO.mkRef {}, disch := ← IO.mkRef {}, dischFail := ← IO.mkRef {},
           facts := ← IO.mkRef #[],
           probe := ← IO.mkRef {}, ctx := ← IO.mkRef none, prog := ← IO.mkRef none,
           rules := ← IO.mkRef none, fold := ← IO.mkRef none, factLemmas := ← IO.mkRef none,
           detFail := ← IO.mkRef {}, boolCtx := ← IO.mkRef none, fields := ← IO.mkRef {},
           layouts := ← IO.mkRef {}, lawful := ← IO.mkRef {},
           wanted := ← IO.mkRef #[], splits := ← IO.mkRef #[], planNotes := ← IO.mkRef none, plans := ← IO.mkRef #[],
           inferPosts := ← IO.mkRef #[], wpWitnesses := ← IO.mkRef {},
           exits := ← IO.mkRef #[], viewProg := ← IO.mkRef none, casesProg := ← IO.mkRef none,
           recBoundary := ← IO.mkRef none, loopBody := ← IO.mkRef none, userCtx := ← IO.mkRef {},
           wpProg := ← IO.mkRef none, wpHyp := ← IO.mkRef none, substs := ← IO.mkRef {},
           branchSubsts := ← IO.mkRef {},
           updHeads := ← IO.mkRef #[], updUnfold := ← IO.mkRef false, deferMatch := ← IO.mkRef false, atomFacts := ← IO.mkRef {},
           chain := ← IO.mkRef #[], chainDepth := ← IO.mkRef 0, foldDepth := ← IO.mkRef 0,
           foldFacts := ← IO.mkRef .close,
           forward := ← IO.mkRef #[], asks := ← IO.mkRef #[],
           runFwd := ← IO.mkRef #[], forwardEx := ← IO.mkRef #[], fwdTried := ← IO.mkRef {},
           fuelOut := ← IO.mkRef false, omegaTerms := ← IO.mkRef {}, matchers := ← IO.mkRef {},
           matcherOf := ← IO.mkRef {}, arithTerms := ← IO.mkRef {}, omegaFail := ← IO.mkRef {},
           omegaProved := ← IO.mkRef {},
           rewrites := ← IO.mkRef {}, joins := ← IO.mkRef #[], joinCount := ← IO.mkRef 1 }

/-- Restore the existing arithmetic search state with a failed speculative proof choice.
The simp contexts are prepared before backtracking and are not part of this state. Off
(`on = false`), the restore does nothing. -/
def RunCaches.saveArith (c : RunCaches) (on := true) : IO (IO Unit) := do
  unless on do return pure ()
  let hyp ← c.hyp.get
  let disch ← c.disch.get
  let dischFail ← c.dischFail.get
  let facts ← c.facts.get
  let probe ← c.probe.get
  let detFail ← c.detFail.get
  return do
    c.hyp.set hyp
    c.disch.set disch
    c.dischFail.set dischFail
    c.facts.set facts
    c.probe.set probe
    c.detFail.set detFail

/-- Restore, with the arithmetic's (`saveArith`), the walk's records that a failed attempt at a
step may have added: the substitutions (`substs`, `branchSubsts`), the unknown posts and exits
noted (`inferPosts`, `exits`, whose unknowns the restored state no longer has) and the forward
pairs tried (`fwdTried`). A rule that failed is then tried again, or another one, as if the
attempt had not run (`wpRule`). -/
def RunCaches.saveWalk (c : RunCaches) : IO (IO Unit) := do
  let arith ← c.saveArith
  let substs ← c.substs.get
  let branchSubsts ← c.branchSubsts.get
  let inferPosts ← c.inferPosts.get
  let wpWitnesses ← c.wpWitnesses.get
  let exits ← c.exits.get
  let fwdTried ← c.fwdTried.get
  return do
    arith
    c.substs.set substs
    c.branchSubsts.set branchSubsts
    c.inferPosts.set inferPosts
    c.wpWitnesses.set wpWitnesses
    c.exits.set exits
    c.fwdTried.set fwdTried

/-- The caches of the runs in progress, by run id (the option `fsym.run` of a run). -/
initialize fsymRuns : IO.Ref (Std.HashMap Nat RunCaches) ← IO.mkRef {}
initialize fsymRunCounter : IO.Ref Nat ← IO.mkRef 0

/-- The caches of the current run (a fresh set outside a run: `fsym_arith` on its own). -/
def caches : CoreM RunCaches := do
  let id := (← getOptions).get `fsym.run (0 : Nat)
  if id != 0 then
    if let some c := (← fsymRuns.get).get? id then return c
  let c ← RunCaches.new
  if id != 0 then fsymRuns.modify (·.insert id c)
  return c

open Simp in
/-- **One matcher per `match` shape** for the arithmetic: Lean makes a matcher per module, so a
`match` spelled alike in a generated invariant (`Inv.lean`, P09) and in the statement that uses it
is two constants of one value, and the solver (`omega` reads its atoms syntactically) takes a sum
over each for an atom of its own. A matcher's application becomes one of the run's first matcher of
the same value, definitionally: both unfold to that value. -/
dsimproc [fsym_arith] canonMatcher (_) := fun e => do
  let .const c us := e.getAppFn | return .continue
  let env ← getEnv
  unless isMatcherCore env c do return .continue
  let some (.defnInfo info) := env.find? c | return .continue
  let cs ← caches
  let c' ← match (← cs.matcherOf.get).find? c with
    | some c' => pure c'
    | none => do
      -- (the run's first matchers of this type, one per value: each matcher's value names
      -- auxiliary definitions of its own, `_sparseCasesOn_1`, so values differ by name; the
      -- matchers are compared unfolded, at the same universe parameters)
      let lvls := info.levelParams.map mkLevelParam
      let mut c' := c
      for d in ((← cs.matchers.get).find? info.type).getD #[] do
        let some (.defnInfo dinfo) := env.find? d | continue
        unless dinfo.levelParams == info.levelParams do continue
        if ← withTransparency .default (withNewMCtxDepth (isDefEq (mkConst c lvls) (mkConst d lvls))) then
          c' := d
          break
      if c' == c then cs.matchers.modify fun m => m.insert info.type (((m.find? info.type).getD #[]).push c)
      cs.matcherOf.modify (·.insert c c')
      pure c'
  if c' == c then return .continue
  return .done (mkAppN (.const c' us) e.getAppArgs)

/-- Run `x` with fresh caches. -/
def withRunCaches {α : Type} (x : TacticM α) : TacticM α := do
  let id ← fsymRunCounter.modifyGet fun n => (n + 1, n + 1)
  fsymRuns.modify (·.insert id (← RunCaches.new))
  try withOptions (·.set `fsym.run id) x
  finally
    fsymRuns.modify (·.erase id)
    fsymEvalCache.modify (·.filter fun k _ => k.1 != id)

/-- The context of a negative cache entry: the number of facts and the last hypothesis (sibling
branches with as many facts are different contexts). -/
def ctxStamp (n : Nat) : MetaM Nat := do
  let last := ((← getLCtx).lastDecl.map (·.fvarId.name.hash)).getD 0
  return (mixHash (hash n) last).toNat

/-- The heartbeat limit of the context is reached (`maxHeartbeats`, or a probe's `withBudget`;
`omegaRaw` returns `none` at it). -/
def heartbeatsOut : CoreM Bool := do
  let c ← read
  return c.maxHeartbeats != 0 && (← IO.getNumHeartbeats) - c.initHeartbeats > c.maxHeartbeats

/-- A search fails for want of fuel (its nesting or step bound): `limitedRun`. -/
def outOfFuel : CoreM Unit := do (← caches).fuelOut.set true

/-- Run the search `x`, and whether it hit a limit: a search in it ran out of fuel (`outOfFuel`), or
the heartbeat limit is reached (`heartbeatsOut`). **Nothing obtained under a limit is cached as a
failure** (`probe`, `detProbe`, the derived fields, layouts and instances): such a failure says
nothing of the input, and a search with more room (another query order, an obligation without a
probe's budget) may succeed. A limit hit inside a search counts for the searches around it. -/
def limitedRun {m : Type → Type} {α : Type} [Monad m] [MonadLiftT CoreM m] [MonadFinally m]
    (x : m α) : m (α × Bool) := do
  let ref := (← (caches : CoreM RunCaches)).fuelOut
  let outer ← (ref.swap false : CoreM Bool)
  try
    let a ← x
    return (a, (← (ref.get : CoreM Bool)) || (← (heartbeatsOut : CoreM Bool)))
  finally
    (ref.modify (· || outer) : CoreM Unit)

/-- `e` mentions a free variable outside `lctx` (a cached proof or term that does not fit the
current context). `Expr.hasAnyFVar` walks `e` as a tree, which is exponential on a hash-consed
`omega` certificate (`internTerms`); `Expr.findExt?` visits each shared node once and skips the
subterms without free variables. -/
def hasFVarOutside (lctx : LocalContext) (e : Expr) : Bool :=
  e.hasFVar && (e.findExt? fun s =>
    if !s.hasFVar then .done
    else match s with
      | .fvar f => if lctx.contains f then .done else .found
      | _ => .visit).isSome

/-- The unknowns of `e` are declared in the current metavariable context. -/
def unknownsDeclared (e : Expr) : MetaM Bool := do
  if !e.hasExprMVar then return true
  let mctx ← getMCtx
  return (e.collectMVars {}).result.all mctx.decls.contains

/-- A cached proof `pf` can be used here: its locals are in scope and its unknowns are declared. A walk's
restore drops the unknowns made since, not the caches, so a proof from facts that name one of them outlives
it, and inferring its type then asks for an unknown that is gone (ledger #arith-fact-foreign-unknown). -/
def cachedFits (pf : Expr) : MetaM Bool := do
  if hasFVarOutside (← getLCtx) pf then return false
  unknownsDeclared pf

/-- The search `x` cached per run under `key` in `cache` (`fields`, `layouts`, `lawful`): a
cached result is returned; a failure under a limit is not cached (`limitedRun`). -/
def cachedSearch {m : Type → Type} {κ β : Type} [Monad m] [MonadLiftT CoreM m] [MonadFinally m]
    [BEq κ] [Hashable κ] (cache : RunCaches → IO.Ref (Std.HashMap κ (Option β))) (key : κ)
    (x : m (Option β)) : m (Option β) := do
  let ref := cache (← (caches : CoreM RunCaches))
  if let some r := (← (ref.get : CoreM _)).get? key then return r
  let (r, limited) ← limitedRun x
  unless r.isNone && limited do (ref.modify (·.insert key r) : CoreM Unit)
  return r

/-- A cached probe for `key`: `run` with `n` facts (a failure under a limit is not cached,
`limitedRun`). -/
def probe (key : Expr) (n : Nat) (run : MetaM (Option Expr)) : MetaM (Option Expr) := do
  let stamp ← ctxStamp n
  match (← (← caches).probe.get).get? key with
  | some (.inl pf) => if ← cachedFits pf then return some pf
  | some (.inr m) => if m == stamp then return none
  | none => pure ()
  let (r, limited) ← limitedRun run
  match r with
  | some pf => (← caches).probe.modify (·.insert key (.inl pf))
  | none => unless limited do (← caches).probe.modify (·.insert key (.inr stamp))
  return r

/-- The search `run` for `key` from the facts `base`, its failures cached in `cache` (`detFail`,
`dischFail`): not retried where it failed before with a superset of `base` (`subset`: a search
that proves nothing from fewer facts, plain `omega`), else with `base` itself, in any context
(the facts are proofs: the same term is the same proposition). A failure under a limit is not
recorded (`limitedRun`). -/
def failCached (cache : RunCaches → IO.Ref (Std.HashMap Expr (Array (Std.HashSet Expr))))
    (key : Expr) (base : Array Expr) (run : MetaM (Option Expr)) (subset := true) :
    MetaM (Option Expr) := do
  let failed := ((← (cache (← caches)).get).get? key).getD #[]
  -- (the number of distinct facts: an equal set has as many)
  let n := if subset then 0 else (Std.HashSet.ofArray base).size
  if failed.any fun s => (subset || s.size == n) && base.all s.contains then return none
  let (r, limited) ← limitedRun run
  if r.isNone && !limited then
    (cache (← caches)).modify (·.insert key (failed.push (Std.HashSet.ofArray base)))
  return r

/-- A cached case probe of a split term (`omegaFacts`) from the facts `base` (`failCached`): a
skipped probe only leaves the term to `omega`'s case split; a probe past its budget fails at
once. -/
def detProbe (key : Expr) (base : Array Expr) (run : MetaM (Option Expr)) : MetaM (Option Expr) :=
  failCached RunCaches.detFail key base (probe key base.size run)

/-- `internTerms`' walk: bottom up, its children replaced first, so that a lookup in `tbl`
compares children by address, and each node once (`memo`; the same node again is found by
address). A term already in `tbl` is not entered: a certificate contains its facts' proofs, often
earlier certificates. -/
partial def internVisit (tbl : IO.Ref (PersistentHashSet ExprStructEq))
    (memo : IO.Ref (Std.HashMap ExprStructEq Expr)) (e : Expr) : IO Expr := do
  if let some r := (← memo.get).get? ⟨e⟩ then return r
  if let some r := (← tbl.get).find? ⟨e⟩ then return r.val
  let visit := internVisit tbl memo
  let e' ← match e with
    | .app f a => pure (e.updateApp! (← visit f) (← visit a))
    | .lam _ t b _ => pure (e.updateLambdaE! (← visit t) (← visit b))
    | .forallE _ t b _ => pure (e.updateForallE! (← visit t) (← visit b))
    | .letE _ t v b _ => pure (e.updateLetE! (← visit t) (← visit v) (← visit b))
    | .mdata _ b => pure (e.updateMData! (← visit b))
    | .proj _ _ b => pure (e.updateProj! (← visit b))
    | _ => pure e
  let r ← match (← tbl.get).find? ⟨e'⟩ with
    | some r => pure r.val
    | none => tbl.modify (·.insert ⟨e'⟩); pure e'
  memo.modify (·.insert ⟨e⟩ r)
  return r

/-- `e` hash-consed against `tbl`: each subterm is replaced by the equal term in `tbl`
(`Expr.equal`), and the new ones are added. `shareCommon'` first turns `omega`'s tree into a
graph, so that the walk meets each distinct node once. -/
def internTerms (tbl : IO.Ref (PersistentHashSet ExprStructEq)) (e : Expr) : IO Expr := do
  internVisit tbl (← IO.mkRef {}) (ShareCommon.shareCommon' e)

/-- `omega` proves `ty` from `facts` (proof terms), as given; the state is kept clean.

`omega`'s certificate is a tree: each step serializes its coefficient lists again, a constraint
used twice is proved twice, and every call serializes its atoms and facts again. A walk's
certificates therefore repeat a few subterms millions of times (ArenaSpec `loop66_c0`: 64M term
nodes, 0.23M distinct, held until the theorem is checked). They are hash-consed against the run's
table (`RunCaches.omegaTerms`), so the run's caches, the goals' assignments and the final term
hold each distinct subterm once, and `omega`'s own goals, which hold the certificate unshared,
are dropped (`omegaRaw'`).

A question that failed is not searched again in the run (`RunCaches.omegaFail`): the paths of a walk, and
its attempts at one step, ask the same questions of the same facts. Not recorded, for they say nothing of
the question: a failure under a limit (heartbeats, recursion depth), and one with unknowns in the statement,
the facts or their proofs.

A question that was proved is not searched again either (`RunCaches.omegaProved`): the paths prove each fact anew,
so the proof is kept as a function of the facts that it uses, and applied to the proofs at hand. -/
def omegaRaw (facts : Array Expr) (ty : Expr) : MetaM (Option Expr) := do
  let h0 ← IO.getNumHeartbeats
  let ty' ← instantiateMVars ty
  let types ← facts.mapM fun f => do instantiateMVars (← inferType f)
  let key := (← getTransparency, ty', types)
  let failed := (← caches).omegaFail
  if (← failed.get).contains key then return none
  if let some (used, cert) := (← (← caches).omegaProved.get).find? key then
    if ← cachedFits cert then return ← applyCert used cert
  let limited ← IO.mkRef false
  let r ← omegaRaw' limited key facts ty
  -- (nor one with an unknown in a fact's proof: an undeclared one refuses the certificate, not the question)
  if r.isNone && !(← limited.get) && !(← heartbeatsOut) && !ty'.hasMVar && !types.any (·.hasMVar) &&
      !facts.any (·.hasMVar) then
    failed.modify (·.insert key)
  let d := ((← IO.getNumHeartbeats) - h0) / 1000
  trace[fsym.prof] "raw {d} {facts.size} {r.isSome}"
  if d > 1000 then trace[fsym.prof] "slow omega {ty} from {← facts.mapM inferType}"
  return r
where
  /-- The certificate `cert` at the facts that it uses; none where the proof of one names an unknown that is
  gone. -/
  applyCert (used : Array Nat) (cert : Expr) : MetaM (Option Expr) := do
    let args := used.map (facts[·]!)
    return if ← args.allM unknownsDeclared then some (mkAppN cert args) else none
  omegaRaw' (limited : IO.Ref Bool) (key : TransparencyMode × Expr × Array Expr) (facts : Array Expr)
      (ty : Expr) : MetaM (Option Expr) := do
  let s ← saveState
  -- `omega` may exhaust the recursion depth on a false goal with many case splits: a failure
  tryCatchRuntimeEx (do
    let prove (facts : Array Expr) : MetaM Expr := do
      let m ← mkFreshExprMVar ty
      let before := (← getLCtx).lastDecl.map (·.fvarId)
      if let some g ← m.mvarId!.falseOrByContra then
        g.withContext do
          let neg := match (← getLCtx).lastDecl with
            | some d => if some d.fvarId != before then #[d.toExpr] else #[]
            | none => #[]
          -- `omega`'s case splits on `/` and `%` by literals recurse deeply on a false goal
          withTheReader Core.Context
            (fun c => { c with maxRecDepth := Nat.max c.maxRecDepth 20000 }) do
            Lean.Elab.Tactic.Omega.omega (neg ++ facts).toList g
      instantiateMVars m
    -- The facts enter `omega` as locals, and the certificate is a function of those that it uses: `omega`'s
    -- own term operations, `mkLambdaFVars` at each case split and `instantiateMVars`, then walk the certificate
    -- only, not the facts' proofs, which contain locals and earlier certificates
    let proveAbs : MetaM (Array Nat × Expr) := do
      let decls ← facts.mapIdxM fun i f => do
        return (Name.mkSimple s!"fact{i}", ← instantiateMVars (← inferType f))
      withLocalDeclsDND decls fun hs => do
        let pf ← prove hs
        let names := (collectFVars {} pf).fvarSet
        let used := (Array.range hs.size).filter fun i => names.contains hs[i]!.fvarId!
        return (used, ← mkLambdaFVars (used.map (hs[·]!)) pf)
    -- Without unknowns, one depth deeper: `omega`'s goals (the unshared certificate) and
    -- postponed constraints are dropped with the depth; a proof needing one is no proof
    let proveClosed : MetaM (Option Expr) := do
      let some (used, cert) ← withNewMCtxDepth do
          let pf ← proveAbs
          return if (← getPostponed).isEmpty then some pf else none
        | return none
      let mctx ← getMCtx
      unless (← unknownsDeclared cert) &&
          (!cert.hasLevelMVar || (collectLevelMVars {} cert).result.all mctx.lDecls.contains) do return none
      let cert ← internTerms (← caches).omegaTerms cert
      unless cert.hasMVar do (← caches).omegaProved.modify (·.insert key (used, cert))
      applyCert used cert
    let isClosed (t : Expr) : MetaM Bool := return !(← instantiateMVars t).hasMVar
    let closed ← isClosed ty <&&> facts.allM fun f => do isClosed (← inferType f)
    -- with unknowns, at the context's depth, where `omega` may assign them
    let some pf ← if closed then proveClosed else some <$> prove facts | s.restore; return none
    return some (← internTerms (← caches).omegaTerms pf))
    fun ex => do limited.set ex.isRuntime; s.restore; return none

/-- A proposition `omega` reads: relations of natural numbers and integers under `¬ ∧ ∨ → ↔`. -/
partial def isArithProp (t : Expr) : MetaM Bool := do
  let t ← instantiateMVars t
  if t.isConstOf ``True || t.isConstOf ``False then return true
  if t.isAppOfArity ``Not 1 then return ← isArithProp t.appArg!
  if t.isAppOfArity ``And 2 || t.isAppOfArity ``Or 2 || t.isAppOfArity ``Iff 2 then
    return (← isArithProp t.appFn!.appArg!) && (← isArithProp t.appArg!)
  if t.isArrow then return (← isArithProp t.bindingDomain!) && (← isArithProp t.bindingBody!)
  let num (ty : Expr) := ty.isConstOf ``Nat || ty.isConstOf ``Int
  if t.isAppOfArity ``Eq 3 || t.isAppOfArity ``LT.lt 4 || t.isAppOfArity ``LE.le 4 ||
      t.isAppOfArity ``GT.gt 4 || t.isAppOfArity ``GE.ge 4 || t.isAppOfArity ``Dvd.dvd 4 then
    return num (← whnfR (t.getArg! 0))
  return false

/-- A term `omega` case-splits on: a truncated subtraction, `Int.toNat`, `min`, `max`. -/
def isSplitTerm (e : Expr) : Bool :=
  (e.isAppOfArity ``HSub.hSub 6 && (e.getArg! 0).isConstOf ``Nat) || e.isAppOfArity ``Int.toNat 1 ||
    (e.isAppOfArity ``Min.min 4 && (e.getArg! 0).isConstOf ``Nat) ||
    (e.isAppOfArity ``Max.max 4 && (e.getArg! 0).isConstOf ``Nat)

/-- A fact without case splits for `omega` (the negation of an order is one). -/
def isLinearProp (t : Expr) : Bool :=
  let ord (e : Expr) := e.isAppOfArity ``LT.lt 4 || e.isAppOfArity ``LE.le 4 ||
    e.isAppOfArity ``GT.gt 4 || e.isAppOfArity ``GE.ge 4
  let t := if t.isAppOfArity ``Not 1 && ord t.appArg! then t.appArg! else t
  !t.isArrow && !(t.find? fun e => isSplitTerm e || e.isAppOfArity ``Or 2 || e.isAppOfArity ``Iff 2 ||
    e.isAppOfArity ``Not 1).isSome

/-- The arithmetic operations and relations (with the number of trailing arguments that are
operands): `arithAtoms` looks through them. -/
def arithOps : Std.HashMap Name Nat := Std.HashMap.ofList [
  (``HAdd.hAdd, 2), (``HSub.hSub, 2), (``HMul.hMul, 2), (``HDiv.hDiv, 2), (``HMod.hMod, 2),
  (``HPow.hPow, 2), (``LE.le, 2), (``LT.lt, 2), (``GE.ge, 2), (``GT.gt, 2), (``Dvd.dvd, 2),
  (``Eq, 2), (``Ne, 2), (``Min.min, 2), (``Max.max, 2), (``And, 2), (``Or, 2), (``Iff, 2),
  (``Not, 1), (``Neg.neg, 1), (``Nat.cast, 1), (``Int.ofNat, 1), (``Int.toNat, 1), (``Nat.succ, 1),
  (``OfNat.ofNat, 0), (``subAtom, 2), (``minAtom, 2), (``maxAtom, 2), (``toNatAtom, 1),
  (``HShiftLeft.hShiftLeft, 2), (``HShiftRight.hShiftRight, 2), (``HAnd.hAnd, 2), (``HOr.hOr, 2),
  (``HXor.hXor, 2), (``Int.natAbs, 1), (``Int.subNatNat, 2), (``Int.negSucc, 1), (``Int.emod, 2),
  (``Int.ediv, 2), (``Nat.sub, 2), (``Nat.add, 2), (``Nat.mul, 2), (``Nat.div, 2), (``Nat.mod, 2)]

/-- The atoms of an arithmetic proposition or term: its maximal subterms that are not arithmetic
operations or literals (`omega`'s variables). With `powers`, as `omega` reads a power `b ^ (x + 1)` by a
variable exponent: `b ^ x` is an atom too, and says nothing of `x`. -/
partial def arithAtoms (e : Expr) (acc : Std.HashSet Expr := {}) (powers := false) : Std.HashSet Expr :=
  let e := e.consumeMData
  match e with
  | .lit _ => acc
  | .forallE _ d b _ =>
    if b.hasLooseBVars then acc.insert e else arithAtoms b (arithAtoms d acc powers) powers
  | _ =>
    match e.getAppFn with
    | .const c _ =>
      if e.isConstOf ``True || e.isConstOf ``False then acc
      else if powers && e.isAppOfArity ``HPow.hPow 6 && e.appArg!.nat?.isNone then
        acc.insert (.app e.appFn! (exponent e.appArg!))
      else match arithOps.get? c with
        | some k => (e.getAppArgs.extract (e.getAppNumArgs - k) e.getAppNumArgs).foldl
            (fun a x => arithAtoms x a powers) acc
        | none => acc.insert e
    | _ => acc.insert e
where
  /-- `x` of an exponent `x + 1 + 2`. -/
  exponent (x : Expr) : Expr :=
    if x.isAppOfArity ``HAdd.hAdd 6 && x.appArg!.nat?.isSome then exponent (x.getArg! 4) else x

/-- `e` with the in-bounds proof of every item read `c[i]'h` replaced by one constant, for a
comparison of terms only (the result is ill-typed). `omega` compares its atoms up to proof
irrelevance, so two reads of one item with different proofs are one atom to it. -/
partial def eraseReadProofs (e : Expr) : Expr :=
  e.replace fun
    | .app f _ => if f.isAppOfArity ``GetElem.getElem 7 then
        some (.app (mkAppN f.getAppFn (f.getAppArgs.map eraseReadProofs)) (mkConst ``True.intro))
      else none
    | _ => none

/-- The atoms of `t` for a comparison of propositions, up to the in-bounds proofs of item reads. -/
def comparedAtoms (t : Expr) (powers := false) : Array Expr :=
  (arithAtoms t (powers := powers)).toArray.map eraseReadProofs

/-- `e` with the index and the in-bounds proof of every item read replaced by constants, `none` without a
read: the same for all reads `c[i].f` of one collection (for a comparison of terms only). -/
def eraseReadIndices? (e : Expr) : Option Expr :=
  let e' := e.replace fun x =>
    if isItemRead x then
      let mark := mkConst ``True.intro
      some (mkAppN x.getAppFn ((x.getAppArgs.set! 6 mark).set! 7 mark))
    else none
  if e' == e then none else some e'

/-- The facts relevant to `ty`: those connected to it by shared atoms (transitively; an item read
is one atom whatever its in-bounds proof, `eraseReadProofs`), and those without atoms. All facts
for a goal without atoms (`False`: a refutation of the context, which is how an unreachable branch
is closed; a side goal on an unreachable path whose contradiction does not touch its atoms is left
to that refutation). With `reads`, two reads of one collection are connected whatever their indices: for
the congruence of atoms (`atomCongr`), which finds out whether they are one item. With `powers`, a fact about
`2 ^ x` alone is not connected to one about `x` (`arithAtoms`). -/
def relevantFacts (facts : Array (Expr × Expr)) (ty : Expr) (reads := false) (powers := false) :
    Array (Expr × Expr) := Id.run do
  let atoms (t : Expr) : Array Expr :=
    let as := comparedAtoms t powers
    if reads then as ++ as.filterMap eraseReadIndices? else as
  let mut seen : Std.HashSet Expr := .ofArray (atoms ty)
  if seen.isEmpty then return facts
  let fa := facts.map fun (_, t) => atoms t
  let mut used := Array.replicate facts.size false
  let mut changed := true
  while changed do
    changed := false
    for i in [0:facts.size] do
      if used[i]! || !(fa[i]!.isEmpty || fa[i]!.any seen.contains) then continue
      used := used.set! i true; changed := true
      seen := fa[i]!.foldl (·.insert ·) seen
  return (facts.zip used).filterMap fun (f, u) => if u then some f else none

/-- The facts about nothing but atoms of `ty` (none for a proposition without atoms). -/
def ownFacts (facts : Array (Expr × Expr)) (ty : Expr) (powers := false) : Array (Expr × Expr) :=
  let own : Std.HashSet Expr := .ofArray (comparedAtoms ty powers)
  if own.isEmpty then #[] else facts.filter fun (_, t) => (comparedAtoms t powers).all own.contains

/-- `x` and `y` of a disequality `¬x = y` of natural numbers or integers, which `omega` splits into
`x < y` and `y < x`, and whether they are integers. -/
def diseq? (t : Expr) : Option (Bool × Expr × Expr) := do
  let (α, x, y) ← if t.isAppOfArity ``Not 1 then t.appArg!.eq? else t.ne?
  if α.isConstOf ``Nat then return (false, x, y)
  if α.isConstOf ``Int then return (true, x, y)
  none

/-- `omega` proves `ty` from `facts`: only arithmetic facts; the split terms whose case the
linear facts decide become opaque atoms with linear defining facts (`subAtom`, `toNatAtom`,
`minAtom`, `maxAtom`), and a disequality `¬x = y` whose side they decide (`x ≤ y` or `y ≤ x`, an
undecided branch's `¬size = 24` where `24 ≤ size`) becomes the strict order (ledger
#undecided-eq-branch-cost): `omega` explores no case split for them. (The facts: arithmetic, relevant
to `ty`, `omegaFacts`.) -/
def omegaFactsOn (arith : Array (Expr × Expr)) (ty : Expr) : MetaM (Option Expr) := do
  let hasSplit := (arith.any fun (_, t) => (diseq? t).isSome || (t.find? isSplitTerm).isSome) ||
    (ty.find? isSplitTerm).isSome
  unless hasSplit do return ← omegaRaw (arith.map (·.1)) ty
  -- the linear facts, and the facts that the atoms make linear
  let linRef ← IO.mkRef ((arith.filter fun (_, t) => isLinearProp t).map (·.1))
  let atomsRef ← IO.mkRef (({} : Std.HashMap Expr Expr), (#[] : Array Expr))
  -- a proof of `prop`, a case of the split term or disequality `x`, from the linear facts so far
  let decide (x prop : Expr) : MetaM (Option Expr) := do
    let base := (← linRef.get) ++ (← atomsRef.get).2
    detProbe (mkApp2 (mkConst `fsym.det) x prop) base (omegaRaw base prop)
  -- the strict order of a disequality `f : t` whose side the linear facts decide
  let order? (f t : Expr) : MetaM (Option (Expr × Expr)) := do
    let some (int, x, y) := diseq? t | return none
    for (lem, a, b) in [(if int then ``int_lt_of_ne_le else ``lt_of_ne_le, x, y),
        (if int then ``int_lt_of_ne_ge else ``lt_of_ne_ge, y, x)] do
      if let some h ← decide t (← mkAppM ``LE.le #[a, b]) then
        return some (← mkAppM lem #[f, h], ← mkAppM ``LT.lt #[a, b])
    return none
  let rw (e : Expr) : MetaM Expr := Meta.transform e (post := fun x => do
    unless isSplitTerm x do return .continue
    let (m, _) ← atomsRef.get
    if let some a := m.get? x then return .done a
    let decide := decide x
    let args := x.getAppArgs
    let r : Option (Expr × Expr) ← do
      if x.isAppOfArity ``Int.toNat 1 then
        let v := x.appArg!
        match ← decide (← mkAppM ``LE.le #[mkIntLit 0, v]) with
        | some h => pure (some (mkApp (mkConst ``toNatAtom) v, ← mkAppM ``toNatAtom_eq #[h]))
        | none => pure none
      else
        let (a, b) := (args[args.size - 2]!, args[args.size - 1]!)
        if x.isAppOfArity ``HSub.hSub 6 then
          match ← decide (← mkAppM ``LE.le #[b, a]) with
          | some h => pure (some (mkApp2 (mkConst ``subAtom) a b, ← mkAppM ``subAtom_add #[h]))
          | none =>
            -- truncated to zero
            match ← decide (← mkAppM ``LE.le #[a, b]) with
            | some h => pure (some (mkApp2 (mkConst ``subAtom) a b, ← mkAppM ``subAtom_zero #[h]))
            | none => pure none
        else
          let isMin := x.isAppOfArity ``Min.min 4
          let c := if isMin then ``minAtom else ``maxAtom
          match ← decide (← mkAppM ``LE.le #[a, b]) with
          | some h => pure (some (mkApp2 (mkConst c) a b,
              ← mkAppM (if isMin then ``minAtom_left else ``maxAtom_right) #[h]))
          | none =>
            match ← decide (← mkAppM ``LE.le #[b, a]) with
            | some h => pure (some (mkApp2 (mkConst c) a b,
                ← mkAppM (if isMin then ``minAtom_right else ``maxAtom_left) #[h]))
            | none => pure none
    match r with
    | some (atom, d) =>
      atomsRef.modify fun (m, defs) => (m.insert x atom, defs.push d)
      return .done atom
    | none => return .continue)
  -- twice: a fact made linear joins the base that decides the split terms of the others
  let mut cur := arith
  for _ in [0:2] do
    let mut next : Array (Expr × Expr) := #[]
    for (f, t) in cur do
      if isLinearProp t then next := next.push (f, t); continue
      let t' ← rw t
      let f' ← if t' == t then pure f else mkExpectedTypeHint f t'
      let (f', t') := (← order? f' t').getD (f', t')
      if isLinearProp t' then linRef.modify (·.push f')
      next := next.push (f', t')
    cur := next
  let facts' := cur.map (·.1)
  let ty' ← rw ty
  let (_, defs) ← atomsRef.get
  let some pf ← omegaRaw (facts' ++ defs) ty' | return none
  return some (← mkExpectedTypeHint pf ty)

/-- A fact that `omega` proves by cases: a disjunction, a negated conjunction (pairwise
disjointness of the parts' bytes, `bs.size = 0 ∨ … ∨ …`). -/
def isCaseFact (t : Expr) : Bool :=
  (t.find? fun e => e.isAppOfArity ``Or 2 ||
    (e.isAppOfArity ``Not 1 && e.appArg!.isAppOfArity ``And 2)).isSome

/-- The heartbeats (in thousands, as `maxHeartbeats`) of a probe's search through the case facts
(a search that succeeds takes a few hundred). -/
def probeCaseBudget : Nat := 10000

/-- `x` within `n` thousand heartbeats of its own, and within the context's limit (the smaller):
`none` past its own, wherever in `x` the limit is hit (`omegaRaw` catches the heartbeat exception
in `omega`; any other step, `mkAppM` or a rewrite, throws it to here), the state restored; what
failed in `x` past it is not cached (`limitedRun`). Past the context's limit the exception is
rethrown: that limit ends the run. -/
def withBudget (n : Nat) (x : MetaM (Option α)) : MetaM (Option α) := do
  let c ← readThe Core.Context
  let used := (← IO.getNumHeartbeats) - c.initHeartbeats
  -- (at least one heartbeat: a limit of `0` is none)
  let lim := Nat.max 1 <|
    if c.maxHeartbeats == 0 then n * 1000 else Nat.min (n * 1000) (c.maxHeartbeats - used)
  let s ← saveState
  tryCatchRuntimeEx
    (withCurrHeartbeats <| withTheReader Core.Context (fun c => { c with maxHeartbeats := lim }) x)
    fun ex => do
      -- (the handler runs in the context's limit)
      if !ex.isMaxHeartbeat || (← heartbeatsOut) then throw ex
      s.restore; return none

/-- `omega` proves `ty` from `facts`: the relevant arithmetic facts (`relevantFacts`), first those about its
own atoms alone (`ownFacts`: `omega` eliminates every variable of a consistent problem before it looks at the
sides of a disequality, so an identity costs a search through all facts, unless it is asked without them), then
without the facts it would split on (`isCaseFact`: each doubles its search, and most goals do
not need them, ledger #53), then all unless `cases` is off or the plain facts refute `ty`. A
probe (`budget`) searches the case facts within `probeCaseBudget`: a failing search is
exponential in their number, and a probe may ask what no fact decides (two pointers' offsets in
blocks of unknown addresses, ledger #probe-case-budget). With `powers`, without the facts that speak of an
exponent only through its power (`relevantFacts`): for a question about the exponent, which they do not decide. -/
def omegaFacts (facts : Array Expr) (ty : Expr) (cases := true) (budget := false) (powers := false) :
    MetaM (Option Expr) := do
  let mut arith : Array (Expr × Expr) := #[]
  for f in facts do
    let t ← instantiateMVars (← inferType f)
    if ← isArithProp t then arith := arith.push (f, t)
  let ty ← instantiateMVars ty
  arith := relevantFacts arith ty (powers := powers)
  let plain := arith.filter fun (_, t) => !isCaseFact t
  let own := ownFacts plain ty (powers := powers)
  if own.size < plain.size && !ty.hasExprMVar then
    if let some pf ← omegaFactsOn own ty then return some pf
  if plain.size < arith.size then
    if let some pf ← omegaFactsOn plain ty then return some pf
    -- a goal that the plain facts refute (a planner's probe `p.off + 24 ≤ p.off`) follows only
    -- from contradictory facts: no search through the case facts, whose failing run is
    -- exponential in their number (a free in a large state, ledger #60)
    unless cases do return none
    if !ty.isFalse && (← omegaFactsOn plain (mkNot ty)).isSome then return none
    if budget then return ← withBudget probeCaseBudget (omegaFactsOn arith ty)
  omegaFactsOn arith ty

/-- `ArithTerms.of e`, once per proposition of a run: each failed side condition of a rewrite asks for the terms
of every fact again (`omegaDisch`), and a fact can be large (an invariant over a memory). -/
def arithTerms (e : Expr) : MetaM ArithTerms := do
  let ref := (← caches).arithTerms
  if let some t := (← ref.get).find? e then return t
  let t := ArithTerms.of e
  ref.modify (·.insert e t)
  return t

/-- The conjuncts of the fact `pf : ty` (`len + 2 ^ k ≤ N ∧ k ≤ 12`), each a fact of its own with
its type; the fact itself where it is no conjunction. -/
partial def factParts (pf ty : Expr) : Array (Expr × Expr) :=
  if ty.isAppOfArity ``And 2 then
    factParts (mkProj ``And 0 pf) ty.appFn!.appArg! ++ factParts (mkProj ``And 1 pf) ty.appArg!
  else #[(pf, ty)]

/-- Facts for `omega` about the symbolic powers of two `2 ^ x` of the target and the facts,
which `omega` treats as atoms: `0 < 2 ^ x`; `2 ^ x < 2 ^ c` from `x < c` (`c` a literal); a mask
`a &&& b` with `b = 2 ^ x - 1` (`a % 2 ^ x`) or, for a word `a` of width `w`,
`b = 2 ^ w - 2 ^ x` (`a - a % 2 ^ x`), by `omega`; and for a remainder `z % 2 ^ x`: it is below
`2 ^ x` and at most `z`, `z - z % 2 ^ x` is a multiple, and it is `z` (`z < 2 ^ x`) or `0`
(`z = 2 ^ x`) where `omega` shows so; where a fact says that it is `0`, `2 ^ x ≤ z` for a positive `z`, and
no question whose answer is that the remainder is `0` or a multiple; for a remainder `z % y` by another
divisor that is not a literal (`ArithTerms.symMods`): it is at most `z`, and below `y` where `omega` shows `0 < y`. Returns the new
facts. -/
def extraFacts (facts : Array Expr) (tgt : Expr) (cases := true) : MetaM (Array Expr) := do
  let mut terms ← arithTerms tgt
  let mut types : Array (Expr × Expr) := #[]
  for f in facts do
    let ty ← instantiateMVars (← inferType f)
    types := types.push (f, ty)
    terms := terms.union (← arithTerms ty)
  let pows := terms.pows
  -- the facts that may bound a power or its exponent: each conjunct
  let bounds := if pows.isEmpty then #[] else types.flatMap fun (f, ty) => factParts f ty
  -- literal power-of-two moduli (`z % 4096`)
  let lits := terms.lits
  -- `L = 2 ^ log2 L` for a literal power of two `L`
  let litPow (L : Nat) : MetaM Expr := do
    mkDecideProof (← mkEq (mkNatLit L) (← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit L.log2]))
  let mut out : Array Expr := #[]
  -- `(2 ^ x - L) % L = 0` (`@max(alignment, page) - page`, a multiple of the page)
  for (p, L) in terms.powSubs do
    let c := L.log2
    let hL ← litPow L
    out := out.push (← mkAppOptM ``two_pow_sub_mod #[p.getAppArgs[5]!, mkNatLit c, mkNatLit L, hL])
  for p in pows do
    let x := p.getAppArgs[5]!
    out := out.push (← mkAppM ``Nat.two_pow_pos #[x])
    -- `2 ^ x ≤ c` for a literal `c`: `x ≤ log2 c`; `c < 2 ^ x` (`c ≤ 2 ^ x`): `log2 c < x`
    -- (`log2 (c - 1) < x`)
    for (f, ty) in bounds do
      let lt := ty.isAppOfArity ``LT.lt 4
      unless lt || ty.isAppOfArity ``LE.le 4 do continue
      if !lt && ty.appFn!.appArg! == p then
        let some c := ty.appArg!.nat? | continue
        let j := c.log2
        let hc ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit c, ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit (j + 1)]])
        out := out.push (← mkAppOptM ``le_of_two_pow_le #[x, mkNatLit c, mkNatLit j, f, hc])
      else if ty.appArg! == p then
        let some c := ty.appFn!.appArg!.nat? | continue
        unless (if lt then 0 < c else 1 < c) do continue
        let j := if lt then c.log2 else (c - 1).log2
        let pj ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit j]
        let hc ← mkDecideProof (← mkAppM (if lt then ``LE.le else ``LT.lt) #[pj, mkNatLit c])
        out := out.push (← mkAppOptM (if lt then ``lt_of_lt_two_pow else ``lt_of_le_two_pow)
          #[x, mkNatLit c, mkNatLit j, f, hc])
    -- a literal power of two `L = 2 ^ c` of the problem with `c ≤ x` divides `2 ^ x`
    for L in lits do
      let c := L.log2
      let base := facts ++ out
      let some hx ← probe (mkApp3 (mkConst `fsym.powlit) p (mkNatLit L) (toExpr cases)) base.size
          (omegaFacts base (← mkAppM ``LE.le #[mkNatLit c, x]) cases (powers := true)) | continue
      let hL ← litPow L
      out := out.push (← mkAppOptM ``two_pow_mod_of_le #[x, mkNatLit c, mkNatLit L, hL, hx])
    for (f, ty) in bounds do
      let lt := ty.isAppOfArity ``LT.lt 4
      unless lt || ty.isAppOfArity ``LE.le 4 do continue
      unless ty.appFn!.appArg! == x do continue
      let some c := ty.appArg!.nat? | continue
      let lit := mkNatLit (2 ^ c)
      let pf ← if lt then mkAppM ``Nat.pow_lt_pow_right #[← mkAppM ``Nat.one_lt_two #[], f]
        else mkAppM ``Nat.pow_le_pow_right #[← mkAppM ``Nat.two_pos #[], f]
      out := out.push (← mkExpectedTypeHint pf (← mkAppM (if lt then ``LT.lt else ``LE.le) #[p, lit]))
  -- masks
  for t in terms.ands do
    let a := t.appFn!.appArg!
    let b := t.appArg!
    -- a literal high mask `2 ^ w - 2 ^ j`
    if let some bv := b.nat? then
      if bv > 0 then
        let j := Id.run do
          let mut j := 0
          while (bv >>> j) % 2 == 0 do j := j + 1
          return j
        let sum := bv + 2 ^ j
        if sum &&& (sum - 1) == 0 then
          let w := sum.log2
          let base := facts ++ out
          if let some ha ← omegaFacts base (← mkAppM ``LT.lt #[a, mkNatLit (2 ^ w)]) cases then
            let hj ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit j, mkNatLit w])
            let hb ← mkDecideProof (← mkEq b (← mkAppM ``HSub.hSub #[
              ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit w], ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit j]]))
            out := out.push (← mkAppOptM ``land_high #[a, b, mkNatLit j, mkNatLit w, ha, hj, hb])
            continue
    for p in pows do
      let x := p.getAppArgs[5]!
      let base := facts ++ out
      let found ← probe (mkApp3 (mkConst `fsym.mask) t p (toExpr cases)) base.size do
        if let some h ← omegaFacts base (← mkEq b (← mkAppM ``HSub.hSub #[p, mkNatLit 1])) cases then
          pure (some (← mkAppOptM ``land_low #[a, b, x, h]))
        else
          let mut r := none
          -- (the widths of the words in scope: `2 ^ w - 2 ^ x` masks)
          for w in terms.widths do
            let some hj ← omegaFacts base (← mkAppM ``LE.le #[x, mkNatLit w]) cases (powers := true) | continue
            let some h ← omegaFacts base (← mkEq b (← mkAppM ``HSub.hSub #[mkNatLit (2 ^ w), p])) cases | continue
            let some ha ← omegaFacts base (← mkAppM ``LT.lt #[a, mkNatLit (2 ^ w)]) cases | continue
            r := some (← mkAppOptM ``land_high #[a, b, x, mkNatLit w, ha, hj, h])
            break
          pure r
      if let some pf := found then out := out.push pf; break
  -- remainders by symbolic powers (also those the masks introduced)
  let zero? (m : Expr) : Option Expr := bounds.findSome? fun (f, ty) => do
    let (_, l, r) ← ty.eq?
    guard (l == m && r.nat? == some 0)
    return f
  let mut mods := terms.powMods
  for f in out do mods := addNew mods (ArithTerms.of (← inferType f)).powMods
  for m in mods do
    let z := m.appFn!.appArg!
    let M := m.appArg!
    let isZero := zero? m
    -- through a larger literal power of two `L = 2 ^ c` (`x ≤ c`): `z % 2 ^ x = z % L % 2 ^ x`;
    -- through a smaller one (`c ≤ x`): `z % 2 ^ x % L = z % L`; with the exponents unordered, a
    -- multiple `z` of `L` keeps `z % 2 ^ x` one (no news of a remainder that a fact says is `0`)
    for L in lits do
      let c := L.log2
      let x := M.getAppArgs[5]!
      let base := facts ++ out
      if let some hx ← probe (mkApp3 (mkConst `fsym.modlit) m (mkNatLit L) (toExpr cases)) base.size
          (omegaFacts base (← mkAppM ``LE.le #[x, mkNatLit c]) cases (powers := true)) then
        out := out.push (← mkAppOptM ``mod_pow_of_le #[z, x, mkNatLit c, mkNatLit L, ← litPow L, hx])
        out := out.push (← mkAppM ``Nat.mod_le #[← mkAppM ``HMod.hMod #[z, mkNatLit L], M])
      else if let some hx ← probe (mkApp3 (mkConst `fsym.modlitge) m (mkNatLit L) (toExpr cases))
          base.size (omegaFacts base (← mkAppM ``LE.le #[mkNatLit c, x]) cases (powers := true)) then
        out := out.push (← mkAppOptM ``mod_pow_mod_of_le #[z, x, mkNatLit c, mkNatLit L, ← litPow L, hx])
      else if isZero.isSome then continue
      else if let some hz ← probe (mkApp3 (mkConst `fsym.modlitz) m (mkNatLit L) (toExpr cases))
          base.size (omegaFacts base (← mkEq (← mkAppM ``HMod.hMod #[z, mkNatLit L]) (mkNatLit 0))
            cases) then
        out := out.push (← mkAppOptM ``mod_two_pow_mod_of_mod #[z, x, mkNatLit c, mkNatLit L, ← litPow L, hz])
    let pos ← mkAppM ``Nat.two_pow_pos #[M.getAppArgs[5]!]
    out := out.push (← mkAppM ``Nat.mod_lt #[z, pos])
    out := out.push (← mkAppM ``Nat.mod_le #[z, M])
    out := out.push (← mkAppM ``sub_mod_self_mod #[z, M])
    let base := facts ++ out
    -- a multiple of `2 ^ x`: at least `2 ^ x` where it is positive, else it may be `0`, below `2 ^ x`
    if let some h := isZero then
      let pos ← mkAppM ``LT.lt #[mkNatLit 0, z]
      if let some hz ← probe (mkApp (mkConst `fsym.modpos0) z) base.size do
          if let some pf ← omegaFacts #[] pos then return some pf
          omegaFacts base pos (cases := false) then
        out := out.push (← mkAppM ``le_of_mod_eq_zero #[h, hz])
        continue
    let r ← probe (mkApp2 (mkConst `fsym.mod) m (toExpr cases)) base.size do
      if let some h ← omegaFacts base (← mkAppM ``LT.lt #[z, M]) cases then
        return some (← mkAppM ``Nat.mod_eq_of_lt #[h])
      if isZero.isSome then return none
      if let some h ← omegaFacts base (← mkEq z M) cases then
        return some (← mkAppM ``mod_eq_zero_of_eq #[h])
      return none
    if let some pf := r then out := out.push pf
  -- remainders by other divisors (`x % y`, ledger #arith-rem-divisor-bound): at most `x`, and
  -- below `y` where `omega` shows `0 < y` (within the probe's budget for the case facts: a
  -- divisor that no fact bounds is the common case)
  for m in terms.symMods do
    let (z, M) := (m.appFn!.appArg!, m.appArg!)
    out := out.push (← mkAppM ``Nat.mod_le #[z, M])
    let base := facts ++ out
    if let some h ← probe (mkApp2 (mkConst `fsym.modpos) M (toExpr cases)) base.size
        (omegaFacts base (← mkAppM ``LT.lt #[mkNatLit 0, M]) cases (budget := true)) then
      out := out.push (← mkAppM ``Nat.mod_lt #[z, h])
  return out

/-- `t % M = c` from a fact `u % M = c` with `t = u` (by `omega`): `omega` treats a remainder by
a symbolic `M` as an atom. The facts whose `u` has the atoms of `t` come first: that `t` is another term is
a question that the facts rarely decide, and the search for it is long. With `own`, only those, each from the
facts about its atoms (`ownFacts`): another spelling of `u`. -/
def modCongr (facts : Array Expr) (tgt : Expr) (cases := true) (own := false) : MetaM (Option Expr) := do
  let some (_, l, c) := tgt.eq? | return none
  unless l.isAppOfArity ``HMod.hMod 6 && (l.getArg! 0).isConstOf ``Nat do return none
  let M := l.appArg!
  let tt := l.appFn!.appArg!
  let atoms (e : Expr) : Std.HashSet Expr := .ofArray (comparedAtoms e)
  let ats := atoms tt
  let mut same := #[]
  let mut others := #[]
  for f in facts do
    let ty ← instantiateMVars (← inferType f)
    let some (_, l2, c2) := ty.eq? | continue
    unless l2.isAppOfArity ``HMod.hMod 6 && l2.appArg! == M && c2 == c do continue
    let u := l2.appFn!.appArg!
    let as := atoms u
    if as.size == ats.size && as.all ats.contains then same := same.push (f, l2, u)
    else others := others.push (f, l2, u)
  let arith ← if !own || same.isEmpty then pure #[] else facts.filterMapM fun f => do
    let ty ← instantiateMVars (← inferType f)
    return if (← isArithProp ty) && !isCaseFact ty then some (f, ty) else none
  for (f, l2, u) in if own then same else same ++ others do
    let eq ← mkEq tt u
    let some e ← if own then omegaFactsOn (ownFacts arith eq) eq else omegaFacts facts eq cases | continue
    let fn ← withLocalDeclD `x (mkConst ``Nat) fun x => do mkLambdaFVars #[x] (← mkAppM ``HMod.hMod #[x, M])
    let e1 ← mkExpectedTypeHint (← mkCongrArg fn e) (← mkEq l l2)
    return some (← mkEqTrans e1 f)
  return none



/-- The simp context of the arithmetic solver: `fsym_arith` with its simprocs and Lean's. -/
def arithSimpCtx : MetaM (Simp.Context × Simp.SimprocsArray) := do
  if let some c ← (← caches).ctx.get then return c
  let c ← arithSimpCtxCore
  (← caches).ctx.set (some c)
  return c
where arithSimpCtxCore : MetaM (Simp.Context × Simp.SimprocsArray) := do
  let some ext ← getSimpExtension? `fsym_arith | throwError "fsym: no fsym_arith"
  let mut thms ← ext.getTheorems
  -- conditional rewrites (side conditions by `omegaDisch`): no wrap-around first
  for n in [``Zig.toNat_add_of_lt, ``Zig.toNat_sub_of_le, ``BitVec.toNat_mul_of_lt, ``toNat_ofNat_nowrap,
      ``toNat_ofInt_nowrap] do
    thms ← thms.addConst n (prio := 10000)
  -- (an `if` whose condition the facts decide: its case; a postcondition's value by cases,
  -- `severity`'s `if x = 0 then 0 else …`)
  for n in [``ite_eq_left, ``ite_eq_right] do
    thms ← thms.addConst n
  -- (the items of a list from an index past the end: none; after `List.drop_zero`. The item at
  -- the index and the rest, `List.drop_eq_getElem_cons`, only with a read item's equation,
  -- `itemEqCtx`)
  thms ← thms.addConst ``List.drop_eq_nil_of_le (prio := 100)
  for n in [``pow_mod_elim, ``Nat.mod_eq_of_lt, ``Int.emod_eq_of_lt, ``sub_wrap, ``Int.toNat_add,
      ``Int.toNat_add_nat, ``Nat.add_zero, ``Nat.zero_add, ``Int.add_zero, ``Int.zero_add, ``Int.one_mul,
      ``Int.mul_one, ``Nat.div_one, ``Nat.mod_one, ``Nat.min_self, ``Nat.max_self, ``Nat.add_sub_add_left,
      ``Nat.add_sub_add_right, ``Decidable.not_not, ``Bool.not_eq_false, ``beq_eq_false_iff_ne,
      ``bne_eq_false_iff_eq, ``ne_eq, ``eq_self, ``iff_self, ``false_or, ``or_false, ``true_or,
      ``or_true, ``true_and, ``and_true, ``not_false_eq_true, ``not_true_eq_false, ``true_implies,
      ``false_implies, ``implies_true] do
    thms ← thms.addConst n
  let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let mut procs : Simp.SimprocsArray := #[← Simp.getSimprocs]
  if let some pe ← Simp.getSimprocExtension? `fsym_arith then procs := procs.push (← pe.getSimprocs)
  return (ctx, procs)


/-- The discharger of the arithmetic simp set (no wrap-around, `pow_mod_elim`, …): the bound of
a word, else the side goal in normal form by `omega` from the current facts (`dischFacts`);
cached: a proof where it is in scope, a failure for the facts it failed with (`dischFail`, not
under a limit: `failCached`): each failed `omega` asks the side conditions of every relevant
fact again (`renormFacts`). A failure is reused for the same facts only: `omegaFacts` is not
monotone in them (the plain facts' refutation of the goal skips the search through the case
facts, a probe's budget cuts it off), and the probe's budget is the discharger's own at every
call. -/
def omegaDisch (cases := true) : Simp.Discharge := fun e => do
  let r : MetaM (Option Expr) := do
    let e ← instantiateMVars e
    if let some (some pf) := (← (← caches).disch.get).get? e then
      if ← cachedFits pf then return some pf
    let facts ← (← caches).facts.get
    let key := if cases then e else mkApp (mkConst `fsym.noCases) e
    let out ← failCached RunCaches.dischFail key facts (subset := false) do
      -- `x.toNat < 2 ^ w`
      let wordBound : MetaM (Option Expr) := do
        unless e.isAppOfArity ``LT.lt 4 do return none
        let x := e.appFn!.appArg!
        unless x.isAppOfArity ``BitVec.toNat 2 do return none
        let pf ← mkAppM ``BitVec.isLt #[x.appArg!]
        if ← isDefEq (← inferType pf) e then return some pf else return none
      match ← wordBound with
      | some pf => pure (some pf)
      | none =>
        let (ctx, procs) ← arithSimpCtx
        let (r, _) ← fsimp e ctx procs
        if r.expr.isTrue then
          match r.proof? with
          | some eq => pure (some (← mkOfEqTrue eq))
          | none => pure (some (mkConst ``True.intro))
        -- a condition that `omega` does not read (`b = true` of a Boolean term, an `if`'s): a fact, up to
        -- the proofs in it (`c[i]'h`)
        else if !(← isArithProp r.expr) && !r.expr.isFalse then
          let isFact (f : Expr) : MetaM Bool := do
            let ty ← instantiateMVars (← inferType f)
            if ty == r.expr then return true
            unless ty.getAppFn == r.expr.getAppFn do return false
            withNewMCtxDepth <| withReducible <| isDefEq ty r.expr
          let some pf ← facts.findM? isFact | pure none
          match r.proof? with
          | some eq => pure (some (← mkEqMPR eq pf))
          | none => pure (some pf)
        else
          let extra ← extraFacts facts r.expr cases
          -- (a rewrite's side condition, a bound: a probe, ledger #probe-case-budget)
          match ← omegaFacts (facts ++ extra) r.expr cases (budget := true) with
          | none => pure none
          | some pf => match r.proof? with
            | some eq => pure (some (← mkEqMPR eq pf))
            | none => pure (some pf)
    -- (stated as the side condition: a step by a `dsimproc`, `Enc.size (BitVec 16)` to `2`, leaves
    -- no proof, and the proof's type is then the reduced form, which simp's reducible assignment
    -- of the rewrite's hypothesis does not unify)
    let out ← out.mapM (mkExpectedTypeHint · e)
    if let some pf := out then (← caches).disch.modify (·.insert e (some pf))
    return out
  r

/-- `ctx` with the context's equations of an item read and a constructor (`c[i] = C …`: a split
on a read item, `splitDiscr`) as rewrites. `substCtor` replaces the read where a fact names it;
this is the read that only a fact's normal form exposes (the items `(c.toList.drop i).map f`
from the read on: `f c[i] + …`), so the case's constructor reaches the arithmetic. With the
collections `c` of the equations, and of the equations of a read item's value (`x.toNat =
c[i].toNat`), whose items from the read on come off the same way. -/
def itemEqCtx (ctx : Simp.Context) : MetaM (Simp.Context × Array Expr) := do
  let some base := ctx.simpTheorems[0]? | return (ctx, #[])
  -- (a constructor of a type with fields or several constructors: not a number)
  let ctor (e : Expr) : MetaM Bool := do
    let some ci ← isConstructorAppCore? e | return false
    return ci.induct != ``Nat
  let mut thms := base
  let mut colls := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some (_, l, r) := (← instantiateMVars d.type).eq? | continue
    let inv? : Option Bool ←
      if isItemRead l && (← ctor r) then pure (some false)
      else if isItemRead r && (← ctor l) then pure (some true)
      else pure none
    let some inv := inv? | do
      -- (an equation of a read word item's value, `x.toNat = c[i].toNat`: an item read and cast,
      -- no rewrite; the item comes off `c.toList.drop i` all the same)
      let value (e : Expr) :=
        if (e.isAppOfArity ``BitVec.toNat 2 || e.isAppOfArity ``BitVec.toInt 2) && isItemRead e.appArg! then
          some e.appArg! else none
      if let some e := value l <|> value r then colls := colls.push (e.getArg! 5)
      continue
    thms ← thms.add (.fvar d.fvarId) #[] d.toExpr (inv := inv)
    colls := colls.push ((if inv then r else l).getArg! 5)
  if colls.isEmpty then return (ctx, colls)
  -- (the items from an index on, `(c.toList.drop i)`: the item there and the rest, so the read
  -- item appears; after `List.drop_zero`. Not in the general simp set: a fact about the items
  -- from a symbolic index on would be unrolled as far as the facts bound the index)
  thms ← thms.addConst ``List.drop_eq_getElem_cons (prio := 100)
  return (ctx.setSimpTheorems (ctx.simpTheorems.set! 0 thms), colls)

/-- The facts relevant to `tgt` normalized again, each against all the facts. A hypothesis is
normalized against the facts before it, once, when it enters the context (`normFacts`, cached),
so a conditional rewrite whose side condition only a later fact proves did not apply to it
(`tsum b g - tsum x g` with `x < b`, `tsum_sub_of_lt`: the loop test `x < b` comes after the
invariant). A fact used for its own side condition is sound (every fact is a hypothesis), and
each fact stays beside its new form, which may have lost what it said about itself. Only the
arithmetic facts relevant to `tgt`; one that fails to normalize stays as it was. The facts with
their types (a new form was added iff there are more of them). Only after `omega` failed: the
normal form of every other use stays `normFacts`'. -/
def renormFacts (facts : Array Expr) (tgt : Expr) (cases := true) :
    MetaM (Array (Expr × Expr)) := do
  let (ctx, procs) ← arithSimpCtx
  let (ctx, colls) ← itemEqCtx ctx
  let typed ← facts.mapM fun f => return (f, ← instantiateMVars (← inferType f))
  let rel : Std.HashSet Expr := (relevantFacts typed tgt).foldl (fun s (f, _) => s.insert f) {}
  -- (and a fact about a collection with an item equation: its normal form may name the item,
  -- whose constructor's fields connect it to `tgt`)
  let rel := typed.foldl (init := rel) fun s (f, ty) =>
    if colls.any (fun c => (ty.find? (· == c)).isSome) then s.insert f else s
  let mut out := #[]
  for (f, ty) in typed do
    -- (the fact as it was stays: normalized against itself, `k % 8 = k` would become `True`)
    out := out.push (f, ty)
    unless rel.contains f && (← isArithProp ty) do continue
    let s ← saveState
    try
      let (r, _) ← fsimp ty ctx procs (discharge? := some (omegaDisch cases))
      unless r.expr == ty || r.expr.isTrue do
        out := out.push (← mpResult r f, r.expr)
    catch _ => s.restore
  return out

/-- The products in an arithmetic term whose factors both have free variables (`x * y`, not
`2 * x`): `omega` reads each as an atom of its own (`atomCongr`). -/
partial def varProducts (e : Expr) (acc : Std.HashSet Expr := {}) : Std.HashSet Expr := Id.run do
  let e := e.consumeMData
  -- (a bound under premises, as `arithAtoms`)
  if let .forallE _ d b _ := e then
    return if b.hasLooseBVars then acc else varProducts b (varProducts d acc)
  let .const c _ := e.getAppFn | return acc
  let some k := arithOps.get? c | return acc
  let args := e.getAppArgs
  let ops := args.extract (args.size - k) args.size
  let acc := if (c == ``HMul.hMul || c == ``Nat.mul) && ops.size == 2 && ops.all (·.hasFVar) then
    acc.insert e else acc
  return ops.foldl (fun a x => varProducts x a) acc

/-- Where `l` occurs in `e`: outside a proof, and where another term of its type cannot simply replace it. That
is an argument that a type depends on (the index of an item read `c[l]'p`, whose bound is a proof about it, a
width `BitVec l`), a proof, and a term that is no application (under a binder). -/
partial def occurs (l e : Expr) : MetaM (Bool × Bool) := do
  if e == l then return (true, false)
  if (e.find? (· == l)).isNone then return (false, false)
  let .app .. := e | return (true, true)
  let (f, as) := (e.getAppFn, e.getAppArgs)
  if (f.find? (· == l)).isSome then return (true, true)
  let info ← getFunInfoNArgs f as.size
  as.zipIdx.foldlM (init := (false, false)) fun (outside, fixed) (a, i) => do
    let param := info.paramInfo[i]?.getD { hasFwdDeps := true }
    if param.isProp then return (outside, fixed || (a.find? (· == l)).isSome)
    let (o, x) ← occurs l a
    return (outside || o, fixed || x || (o && (param.hasFwdDeps || info.resultDeps.contains i)))

/-- **Congruence of atoms**: an atom of `omega` that applies a function the solver does not read
(a library sum `tsum x.toNat g`, a caller's `f x.toNat`) to terms containing the side `l` of a
fact `l = r` (`l` itself an atom: a word's value, `x.toNat = i.toNat + 1`) equals the atom with
`r` for `l`, in normal form (`tsum (i.toNat + 1) g` is `tsum i.toNat g + g i.toNat`,
`fsym_arith`). These equations, for `omega`, which reads `tsum x.toNat g` and `tsum i.toNat g` as
unrelated atoms (ledger #arith-atom-congruence). The atoms are those of `tgt` and of the facts
relevant to it; only at `Nat` and `Int`. The equations are any fact's, each used at most
once for an atom: first one whose other side is not an atom (`x = i + 1`),
else the aliases (`x₃ = x`), so the rewrites end. The atoms that aliases join have one representative, so
that two names of a value give the same term (`x₁ = c`, `x₂ = c`: `x₁ * w` and `x₂ * w`), and it is one
with an equation of its own if there is one, so that an alias does not hide that equation. In a product, whose factors `omega` does not relate to
anything, a checked difference is an equation too: the rules state `a - y` as `x + y = a`, which gives
`x = a - y` (`(a - y) * w` for `x * w`). An atom whose step fails is skipped. `facts`: proofs with their
types. -/
def atomCongr (facts : Array (Expr × Expr)) (tgt : Expr) (cases := true) : MetaM (Array Expr) := do
  -- the equations `l = r` whose side `l` is an atom, as `(fact, l, r, proof of l = r)`, those
  -- whose `r` is no atom first
  let isAtom (e : Expr) : Bool := let s := arithAtoms e; s.size == 1 && s.contains e
  let mut eqs : Array (Nat × Expr × Expr × Expr) := #[]
  let mut aliases : Array (Nat × Expr × Expr × Expr) := #[]
  let mut diffs : Array (Nat × Expr × Expr × Expr) := #[]
  for i in [0:facts.size] do
    let (f, ty) := facts[i]!
    if ty.hasExprMVar then continue
    let some (T, l, r) := ty.eq? | continue
    unless T.isConstOf ``Nat || T.isConstOf ``Int do continue
    match isAtom l, isAtom r with
    | true, true => aliases := aliases ++ #[(i, l, r, f), (i, r, l, ← mkEqSymm f)]
    | true, false => eqs := eqs.push (i, l, r, f)
    | false, true => eqs := eqs.push (i, r, l, ← mkEqSymm f)
    | false, false => pure ()
    -- (the rules' form of a difference only: a sum is `z = x + y`, and neither summand is rewritten)
    if T.isConstOf ``Nat && l.isAppOfArity ``HAdd.hAdd 6 && isAtom (l.getArg! 4) then
      let (x, y) := (l.getArg! 4, l.getArg! 5)
      diffs := diffs.push (i, x, mkNatSub r y, mkApp4 (mkConst ``Nat.eq_sub_of_add_eq) r y x f)
  eqs := eqs ++ (← representatives facts.size aliases fun a => eqs.any (·.2.1 == a))
  if eqs.isEmpty && diffs.isEmpty then return #[]
  -- a fact `x.toNat = r` of a word variable says what the word is, too, in an operation that keeps the word
  -- (`y ^^^ x`, the byte that a checksum widens and mixes in)
  let words ← facts.zipIdx.filterMapM fun ((f, ty), i) => do
    if ty.hasExprMVar then return none
    let some (_, l, r) := ty.eq? | return none
    unless l.isAppOfArity ``BitVec.toNat 2 && l.appArg!.isFVar do return none
    let h ← mkAppM ``eq_ofNat_of_toNat #[f]
    return some (2 * (facts.size + eqs.size) + i, l.appArg!, ← mkAppM ``BitVec.ofNat #[l.appFn!.appArg!, r], h)
  -- (and the products of two variable terms, which `omega` reads as atoms of their own: the
  -- product of two words whose values the facts give, `i₁.toNat * i₂.toNat = w.toNat * h.toNat`)
  let ats := (relevantFacts facts tgt (reads := true)).foldl (fun s (_, ty) => varProducts ty (arithAtoms ty s))
    (varProducts tgt (arithAtoms tgt))
  -- (a difference's fact `x + y = a` for `x` and, apart from that, for its sum `a`: one after the other they
  -- undo each other where the fact is there twice)
  let inProduct := eqs.filter (fun e => !diffs.any (·.1 == e.1)) ++ diffs
  let mut out := #[]
  for t in ats do
    -- (a constant's application or a local function's: a caller's `f : Nat → Nat`)
    unless (t.getAppFn.isConst || t.getAppFn.isFVar) && t.getAppNumArgs > 0 && !t.hasLooseBVars &&
      !t.hasExprMVar do continue
    let T ← whnfR (← inferType t)
    unless T.isConstOf ``Nat || T.isConstOf ``Int do continue
    let isProduct := t.isAppOf ``HMul.hMul || t.isAppOf ``Nat.mul
    for es in if isProduct && !diffs.isEmpty then #[inProduct, eqs] else #[eqs] do
      let s ← saveState
      match ← (try at? es t cases catch _ => do s.restore; pure none) with
      | some e =>
        out := out.push e
        -- (and with the words, where the rewritten atom has one in an operation)
        let some (_, _, t') := (← inferType e).eq? | continue
        if words.any fun (_, x, _) => inOperation x t' then
          if let some e ← (try at? (es ++ words) t cases catch _ => do s.restore; pure none) then out := out.push e
      | none =>
        if words.any fun (_, x, _) => inOperation x t then
          if let some e ← (try at? (es ++ words) t cases catch _ => do s.restore; pure none) then out := out.push e
  return out
where
  /-- The word `x` occurs in `e` other than as `x.toNat`. -/
  inOperation (x e : Expr) : Bool :=
    (e.replace fun y => if y.isAppOfArity ``BitVec.toNat 2 && y.appArg! == x then some (mkNatLit 0) else none).containsFVar
      x.fvarId!
  /-- The equation `a = c` of each atom `a` of the equations `aliases` between atoms (in both directions)
  with the representative `c` of its class, one with `first c` if there is one, else an item read (`omega`
  identifies two reads of one item with different bound proofs, this rewrite does not); numbered from `n` on. -/
  representatives (n : Nat) (aliases : Array (Nat × Expr × Expr × Expr)) (first : Expr → Bool) :
      MetaM (Array (Nat × Expr × Expr × Expr)) := do
    let atoms := aliases.map (·.2.1)
    let mut seen : Std.HashSet Expr := {}
    let mut out := #[]
    let isRead (a : Expr) : Bool := (a.find? (·.isAppOfArity ``GetElem.getElem 8)).isSome
    for c in atoms.filter first ++ atoms.filter isRead ++ atoms do
      if seen.contains c then continue
      seen := seen.insert c
      -- (the atoms of the class found so far, each with its proof of `b = c`)
      let mut found : Array (Expr × Option Expr) := #[(c, none)]
      let mut k := 0
      while h : k < found.size do
        let (b, hb?) := found[k]
        k := k + 1
        for (_, a, b', ha) in aliases do
          if b' == b && !seen.contains a then
            seen := seen.insert a
            let pf ← match hb? with | some hb => mkEqTrans ha hb | none => pure ha
            found := found.push (a, some pf)
            out := out.push (n + out.size, a, c, pf)
    return out
  /-- `t = t'` for the atom `t`: each round the first equation that applies (each at most
  once), then `fsym_arith`'s normal form; `none` if nothing changed. -/
  at? (eqs : Array (Nat × Expr × Expr × Expr)) (t : Expr) (cases : Bool) : MetaM (Option Expr) := do
    let mut cur : Simp.Result := { expr := t }
    let mut used : Array Nat := #[]
    for _ in [0:eqs.size] do
      let mut step := false
      for (i, l, r, h) in eqs do
        if used.contains i || cur.expr == l then continue
        -- (in the bound proof of an item read alone, it is no part of the atom: `omega` compares up to proofs)
        let (outside, fixed) ← occurs l cur.expr
        unless outside do continue
        let mot ← withLocalDeclD `z (← inferType l) fun z => do
          mkLambdaFVars #[z] (cur.expr.replace fun y => if y == l then some z else none)
        let byMotive : MetaM (Option Simp.Result) := do
          let e' := (mkApp mot r).headBeta
          return some { expr := e', proof? := some (← mkExpectedTypeHint (← mkCongrArg mot h) (← mkEq cur.expr e')) }
        -- (the motive's type check, the last resort: it compares the types `i < n` and `z < n` of two bound
        -- proofs by unfolding all of both; in a `do` of its own, or it would run before the choice)
        let next? ← if !fixed then byMotive
          else if let some res ← rewriteDep? cur.expr l r h then pure (some res)
          else do
            if ← isTypeCorrect mot then byMotive else pure none
        let some next := next? | continue
        cur ← cur.mkEqTrans next
        used := used.push i; step := true; break
      unless step do break
    if used.isEmpty then return none
    let (ctx, procs) ← arithSimpCtx
    let (res, _) ← fsimp cur.expr ctx procs (discharge? := some (omegaDisch cases))
    let res ← cur.mkEqTrans res
    -- (`xs[i + 1 + 1]` of two steps is the read `xs[i + 2]`; after the normal form, which takes the steps
    -- of a sum up to `i + 1 + 1` one by one)
    let merge ← Simp.mkContext (congrTheorems := ← getSimpCongrTheorems)
    let (lits, _) ← fsimp res.expr merge #[← ({} : Simp.Simprocs).add ``reduceAddLits true]
    let res ← res.mkEqTrans lits
    if res.expr == t then return none
    let some pf := res.proof? | return none
    return some (← mkExpectedTypeHint pf (← mkEq t res.expr))
  /-- `e` with `r` for `l` (`h : l = r`) where a proof in `e` mentions `l` (the index of an item
  read `c[l]'p`): by `simp`'s congruence, which carries the proof over. `none` where nothing
  changes: any other dependent position, a width `BitVec w`, does not take another term. -/
  rewriteDep? (e l r h : Expr) : MetaM (Option Simp.Result) := do
    -- (a side that contains the other would be rewritten again)
    if (r.find? (· == l)).isSome then return none
    let thms ← ({} : SimpTheorems).add (.other `atomCongr) #[] h
    let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
    let (res, _) ← fsimp e ctx
    return if res.expr == e || res.proof?.isNone then none else some res

/-- `e` with the reducible aliases of `Nat` and `Int` (`ThreadId`) as those types: `omega` reads
an order or a numeral only at `Nat` or `Int` itself (`t < m.threads.size` of a `t : ThreadId`). -/
def numAliases (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun x => do
    let .const c _ := x | return .continue
    if c == ``Nat || c == ``Int then return .continue
    unless (← getReducibilityStatus c) == .reducible do return .continue
    let v ← whnfR x
    return if v.isConstOf ``Nat || v.isConstOf ``Int then .done v else .continue)

/-- `c` a full application of a constructor of a type with several: that constructor. -/
def caseCtorName? (env : Environment) (c : Expr) : Option Name := do
  let .const n _ := c.getAppFn | none
  let .ctorInfo ci ← env.find? n | none
  let .inductInfo ii ← env.find? ci.induct | none
  guard (ii.ctors.length ≥ 2 && c.getAppNumArgs == ci.numParams + ci.numFields)
  return n

/-- `ctorClash?` on one fact `pf : ty` (conjunctions looked into): its equations `t = c …` of a
constructor, each against the first of its term in `seen`. -/
partial def ctorClashFact (seen : IO.Ref (Std.HashMap Expr (Name × Expr))) (pf ty : Expr) :
    MetaM (Option Expr) := do
  let ty := ty.consumeMData
  if ty.isAppOfArity ``And 2 then
    if let some r ← ctorClashFact seen (mkProj ``And 0 pf) ty.appFn!.appArg! then return some r
    return ← ctorClashFact seen (mkProj ``And 1 pf) ty.appArg!
  let some (_, l, r) := ty.eq? | return none
  let env ← getEnv
  for flip in [false, true] do
    let (t, c) := if flip then (r, l) else (l, r)
    if let .const tn _ := t.getAppFn then
      if env.isConstructor tn then continue
    let some n := caseCtorName? env c | continue
    let p ← if flip then mkEqSymm pf else pure pf
    match (← seen.get).get? t with
    | some (n', p') =>
      if n' != n then
        try return some (← mkNoConfusion (mkConst ``False) (← mkEqTrans (← mkEqSymm p') p))
        catch _ => pure ()
    | none => seen.modify (·.insert t (n, p))
    return none
  return none

/-- Two facts that equate one term to different constructors of its type (`m b = some w` and,
from a later outcome in normal form, `m b = none`): the context is contradictory, by
`noConfusion` of the two constructors (ledger #ctor-term-two-ctors). The facts come with their
types; the term is compared syntactically. -/
def ctorClash? (facts : Array (Expr × Expr)) : MetaM (Option Expr) := do
  let seen ← IO.mkRef ({} : Std.HashMap Expr (Name × Expr))
  for (pf, ty) in facts do
    if let some r ← ctorClashFact seen pf ty then return some r
  return none

/-- What a fact `t` says under a premise that is no arithmetic: `(P, φ)` for `P → φ`, `(P, False)`
for `¬ P`. -/
def underPremise? (t : Expr) : MetaM (Option (Expr × Expr)) := do
  let (P, φ) ← if t.isAppOfArity ``Not 1 then pure (t.appArg!, mkConst ``False)
    else if t.isArrow then pure (t.bindingDomain!, t.bindingBody!)
    else return none
  if !(← isProp P) || (← isArithProp P) then return none
  return some (P, φ)

/-- A proof of the premise `P` from the facts `known` (compared syntactically: both are in normal
form), a conjunction part by part. -/
partial def premiseFrom? (known : Array (Expr × Expr)) (P : Expr) : Option Expr :=
  match known.find? (·.2 == P) with
  | some (pf, _) => some pf
  | none => do
    guard (P.isAppOfArity ``And 2)
    let (a, b) := (P.appFn!.appArg!, P.appArg!)
    return mkApp4 (mkConst ``And.intro) a b (← premiseFrom? known a) (← premiseFrom? known b)

/-- The conclusions `φ` of the facts `P → φ` whose premise is a fact too, `P` a proposition that
`omega` does not read (`b = true` of a Boolean term, `o = none`), each a fact of its own; the
facts and the conclusions conjunct by conjunct, until no premise is a fact. -/
def premiseFacts (typed : Array (Expr × Expr)) : MetaM (Array (Expr × Expr)) := do
  let split (fs : Array (Expr × Expr)) := fs.flatMap fun (pf, t) => factParts pf t
  let mut known := split typed
  let mut waiting := known
  let mut out := #[]
  -- (ends: a round without a conclusion is the last, and each conclusion is a part of its fact)
  repeat
    let mut rest := #[]
    let mut new := #[]
    for (pf, t) in waiting do
      let some (P, φ) ← underPremise? t | continue
      match premiseFrom? known P with
      | some h => unless known.any (·.2 == φ) do new := new.push (mkApp pf h, φ)
      | none => rest := rest.push (pf, t)
    if new.isEmpty then break
    out := out ++ new
    let parts := split new
    known := known ++ parts
    waiting := rest ++ parts
  return out

/-- The facts of the current context: its hypotheses in normal form, each normalized with the
facts before it, and the conclusions of those whose premise is a fact (`premiseFacts`); with a
proof of `False` where a hypothesis or a conclusion is `False` or two facts clash
(`ctorClash?`). -/
def normFacts (cases := true) : MetaM (Array Expr × Option Expr) := do
  let (ctx, procs) ← arithSimpCtx
  let mut facts : Array Expr := #[]
  -- (the facts with their types, for `ctorClash?`)
  let mut typed : Array (Expr × Expr) := #[]
  -- a cached proof is reused only where its free variables are in scope (`cases` and `subst`
  -- reintroduce the hypotheses it may use)
  let inScope : Option (Expr × Expr) → MetaM Bool
    | some (_, pf) => cachedFits pf
    | none => pure true
  for d in ← propHyps do
    -- A restricted pass must not leave a weaker normalization in the ordinary cache.
    let r ← if cases then
        match (← (← caches).hyp.get).get? d.fvarId with
        | some r => if ← inScope r then pure r else normHyp ctx procs facts d cases
        | none => normHyp ctx procs facts d cases
      else normHyp ctx procs facts d cases
    match r with
    | none =>
      facts := facts.push d.toExpr
      typed := typed.push (d.toExpr, ← instantiateMVars d.type)
    | some (t, pf) =>
      if t.isFalse then return (facts, some pf)
      unless t.isTrue do
        facts := facts.push pf
        typed := typed.push (pf, t)
  for (pf, t) in ← premiseFacts typed do
    if t.isFalse then return (facts, some pf)
    facts := facts.push pf
    typed := typed.push (pf, t)
  return (facts, ← ctorClash? typed)
where normHyp (ctx : Simp.Context) (procs : Simp.SimprocsArray) (facts : Array Expr) (d : LocalDecl)
    (cases : Bool) :
    MetaM (Option (Expr × Expr)) := do
  let ty0 ← instantiateMVars d.type
  let ty ← numAliases ty0
  let h ← if ty == ty0 then pure d.toExpr else mkExpectedTypeHint d.toExpr ty
  (← caches).facts.set facts
  let (r, _) ← fsimp ty ctx procs (discharge? := some (omegaDisch cases))
  let mut out ← if r.expr == ty0 then pure none else pure (some (r.expr, ← mpResult r h))
  -- Retain the normalized equality proof when Lean refutes its constructor equation.
  if !r.expr.hasExprMVar then
    let sides? := match r.expr.eq?, r.expr.heq? with
      | some (_, lhs, rhs), _ => some (lhs, rhs)
      | _, some (_, lhs, _, rhs) => some (lhs, rhs)
      | _, _ => none
    if let some (lhs, rhs) := sides? then
      if (← isConstructorAppCore? lhs).isSome && (← isConstructorAppCore? rhs).isSome then
        if let some refute ← commitWhenSomeNoEx? (do
            let ty ← mkArrow r.expr (mkConst ``False)
            unless Simp.isEqnThmHypothesis ty do return none
            Simp.dischargeEqnThmHypothesis? ty) then
          let hn := (out.map (·.2)).getD h
          out := some (mkConst ``False, mkApp refute hn)
  if cases then (← caches).hyp.modify (·.insert d.fvarId out)
  return out

/-- Close `g` by a hypothesis whose type is the target up to reducible unfolding and instances
(`assumption` unfolds at default transparency: a failed match of terms such as `bs ++ t` or
`(n + 4095) / 4096` unfolds the operations; what it would find beyond reducible unfolding the
arithmetic solver finds from the normalized facts). -/
def assumptionR (g : MVarId) : MetaM Bool := g.withContext do
  let t ← instantiateMVars (← g.getType)
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if ← withReducibleAndInstances (isDefEq d.type t) then
      g.assign d.toExpr; return true
  return false

/-- The arithmetic solver on one goal: its hypotheses as facts in `fsym_arith` normal form
(values of words and pointers as natural numbers, no wrap-around where it cannot happen, user
definitions of values unfolded), the target in normal form, facts about symbolic powers of two
and masks (`extraFacts`), then `omega`; unless `quick`, also the congruence of remainders
(`modCongr`); unless a probe (`quick` or `budget`), `omega` again with the relevant facts each
normalized against all the facts (`renormFacts`) and the congruence of atoms (`atomCongr`). Without `cases`, no search through the
case facts (`omegaFacts`); a probe (`quick` or `budget`) searches them within `probeCaseBudget`. -/
def arithCore (g : MVarId) (quick := false) (cases := true) (budget := false)
    (speculative := false) : TacticM Bool :=
    g.withContext do
  if ← assumptionR g then return true
  let s ← saveState
  try
    let tgt0 ← numAliases (← instantiateMVars (← g.getType))
    let h0 ← IO.getNumHeartbeats
    let (facts, ff) ← normFacts cases
    trace[fsym.prof] "normFacts {((← IO.getNumHeartbeats) - h0) / 1000}"
    if let some f := ff then
      g.assign (← mkFalseElim tgt0 f); return true
    (← caches).facts.set facts
    let (ctx, procs) ← arithSimpCtx
    let (r, _) ← fsimp tgt0 (← itemEqCtx ctx).1 procs (discharge? := some (omegaDisch cases))
    let close (pf : Expr) : MetaM Unit := do
      match r.proof? with
      | some eq => g.assign (← mkEqMPR eq pf)
      | none => g.assign (← mkExpectedTypeHint pf tgt0)
    if r.expr.isTrue then close (mkConst ``True.intro); return true
    -- an equation with an unknown side (a provider's `Enc.decode (bs.extract lo hi) = pure ?v`):
    -- the unknown is the other side's normal form (reducibly: no evaluation of a decoding that
    -- did not normalize)
    if let some (_, x, y) := r.expr.eq? then
      if r.expr.hasExprMVar && (!x.hasExprMVar || !y.hasExprMVar) then
        if ← withReducible (isDefEq x y) then close (← mkEqRefl x); return true
    -- a fact in normal form that is the target (`x0 = none` from `none = none → x0 = none`: no
    -- arithmetic for `omega`)
    unless r.expr.hasExprMVar do
      for f in facts do
        if ← withReducible (isDefEq (← inferType f) r.expr) then close f; return true
    unless quick do
      if let some pf ← modCongr facts r.expr cases (own := true) then close pf; return true
    let h0 ← IO.getNumHeartbeats
    let extra ← extraFacts facts r.expr cases
    let all := facts ++ extra
    trace[fsym.prof] "extra {((← IO.getNumHeartbeats) - h0) / 1000} facts {facts.size}+{extra.size}"
    trace[fsym.arith] "omega {r.expr} from {← all.mapM fun f => inferType f}"
    let h1 ← IO.getNumHeartbeats
    -- (a target that normalizes to `False`, `8 ∣ 1`, is refuted: the case facts only for a
    -- refutation of the context that the target asks for, `False` itself)
    let cs := cases && (!r.expr.isFalse || tgt0.consumeMData.isFalse)
    let ok ← omegaFacts all r.expr (cases := cs) (budget := quick || budget || speculative)
    trace[fsym.prof] "omegaT {((← IO.getNumHeartbeats) - h1) / 1000} {ok.isSome}"
    if let some pf := ok then close pf; return true
    unless quick do
      if let some pf ← modCongr all r.expr cases then close pf; return true
    -- not in a probe: the relevant facts each against all the facts, and the congruence of atoms
    unless quick || budget do
      let typed ← renormFacts facts r.expr cases
      let changed := typed.size != facts.size
      let facts' := typed.map (·.1)
      -- (the solver's facts are then all of them, for the dischargers below)
      if changed then (← caches).facts.set facts'
      let congr ← atomCongr typed r.expr cases
      if changed || !congr.isEmpty then
        let extra' ← if changed then extraFacts facts' r.expr cases else pure extra
        let all' := facts' ++ extra' ++ congr
        trace[fsym.arith] "omega again {r.expr} from {← all'.mapM fun f => inferType f}"
        -- (the case facts as for the first `omega`; a refutation of the context, a target
        -- `False`, searches them within the probe's budget: this pass runs on every failed one)
        if let some pf ← omegaFacts all' r.expr (cases := cs) (budget := r.expr.isFalse || speculative) then
          close pf; return true
    s.restore; return false
  catch ex =>
    trace[fsym.arith] "exception {ex.toMessageData}"
    s.restore; return false

/-- `a` is the rest of the list `x = i :: a` (`congrEq`, `proveEqGoal`: a smaller term). -/
def isListRest (x a : Expr) : Bool := x.isAppOfArity ``List.cons 3 && x.appArg! == a

/-- `x` and `y` apply one constant, or one local function (a caller's predicate
`tok : Ptr → … → FAssn`), to as many arguments. -/
def sameHead (x y : Expr) : Bool :=
  let (fx, fy) := (x.getAppFn, y.getAppFn)
  (fx.isConst && fy.isConst && fx.constName! == fy.constName! || fx.isFVar && fx == fy) &&
    x.getAppNumArgs == y.getAppNumArgs

/-- `x = y` for two applications of one function by its congruence theorem: `congrArgs` where an
argument that others depend on changes. -/
def congrArgsDep (x y : Expr) (prove : Expr → Expr → TacticM (Option Expr)) :
    TacticM (Option Expr) := do
  let (as, bs) := (x.getAppArgs, y.getAppArgs)
  let some thm ← mkCongrSimp? x.getAppFn (maxArgs? := some as.size) | return none
  unless thm.argKinds.size == as.size do return none
  let mut pf := thm.proof
  let mut ty := thm.type
  for (a, b) in as.zip bs, kind in thm.argKinds do
    let mut args := #[a]
    match kind with
    | .fixed => unless ← withReducibleAndInstances (isDefEq a b) do return none
    | .eq =>
      if ← withReducibleAndInstances (isDefEq a b) then
        args := #[a, a, ← mkEqRefl a]
      else
        let some e ← prove a b | return none
        args := #[a, b, e]
    | .cast => pure ()
    | .subsingletonInst => args := #[a, b]
    | _ => return none
    pf := mkAppN pf args
    ty ← instantiateForall ty args
  -- (the right side has its own proofs: proof irrelevance)
  unless ← withReducibleAndInstances (isDefEq ty (← mkEq x y)) do return none
  return some (← mkExpectedTypeHint pf (← mkEq x y))

/-- `x = y` for two applications of one function: argument by argument, those that are not equal
up to reducible unfolding by `prove`. An argument that others depend on may change where those are
proofs or instances (the index of `vs[i]`, whose bound is a proof about it): they follow it, by
the function's congruence theorem (`congrArgsDep`), which is made only for such a change. -/
def congrArgs (x y : Expr) (prove : Expr → Expr → TacticM (Option Expr)) : TacticM (Option Expr) := do
  let s ← saveState
  try
    let (as, bs) := (x.getAppArgs, y.getAppArgs)
    let params := (← getFunInfoNArgs x.getAppFn as.size).paramInfo
    let mut pf ← mkEqRefl x.getAppFn
    for (a, b) in as.zip bs, i in [0:as.size] do
      if ← withReducibleAndInstances (isDefEq a b) then
        pf ← mkCongrFun pf a
      else if params[i]?.all (·.hasFwdDeps) then
        s.restore
        let r ← congrArgsDep x y prove
        if r.isNone then s.restore
        return r
      else
        let some e ← prove a b | s.restore; return none
        pf ← mkCongr pf e
    return some pf
  catch _ => s.restore; return none

/-- A number that the arithmetic solver reads by its operator, not as an atom. -/
def isArithApp (x : Expr) : Bool :=
  x.getAppFn.constName?.any fun c => c ∈ [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv,
    ``HMod.hMod, ``HPow.hPow, ``Neg.neg, ``OfNat.ofNat, ``Nat.cast]

mutual
/-- `x = y` up to arithmetic: equal up to reducible unfolding and proof irrelevance, numbers and
words equal by the arithmetic solver, applications of one function equal argument by argument
(`replicate x.toNat b` and `replicate (n + 1) b` with the fact `x.toNat = n + 1`), a list item by
item, and a caller's definition of a value against another head by its unfolding (`onPayload f
(.ok x)` against `.ok a`, as `proveEqGoal` compares an atom's arguments; not for a number, whose
definition the solver unfolds). -/
partial def congrEq (x y : Expr) (fuel : Nat := 8) (cases := true) : TacticM (Option Expr) := do
  if ← withReducibleAndInstances (isDefEq x y) then return some (← mkEqRefl x)
  if fuel == 0 then return none
  let ty ← whnfR (← inferType x)
  if ty.isConstOf ``Nat || ty.isConstOf ``Int || ty.isAppOfArity ``BitVec 1 then
    let m ← mkFreshExprMVar (← mkEq x y)
    if ← arithCore m.mvarId! (quick := true) (cases := cases) then return some (← instantiateMVars m)
    -- a number that the solver reads as opaque (an item `vs[i]`, `f n`) is an application too
    if isArithApp x then return none
    return ← congrApp x y fuel cases
  if let some e ← congrApp x y fuel cases then return some e
  if sameHead x y then return none
  for (z, w, left) in [(x, y, true), (y, x, false)] do
    let .const c _ := z.getAppFn | continue
    if ← isLibrary c then continue
    let some r ← unfold1Eq? z | continue
    let s ← saveState
    if let some e ← congrEq r.expr w (fuel - 1) cases then
      -- (`z = r` by the unfolding, `r = w` by `e`)
      let hr ← match r.proof? with
        | some h => pure h
        | none => pure (mkExpectedPropHint (← mkEqRefl z) (← mkEq z r.expr))
      let h ← mkEqTrans hr e
      return some (← if left then pure h else mkEqSymm h)
    s.restore
  return none

/-- `x = y` for two applications of one function, equal argument by argument (`congrEq`). Two
applications of different functions are compared at their reducible head normal forms (an
abbreviation `wr c := .write a 32 c.toNat` against `.write a 32 x.toNat`). The solver reads a
conversion between numbers by its argument, so where it has failed on the converted numbers it is
not asked again about the arguments. -/
partial def congrApp (x₀ y₀ : Expr) (fuel : Nat := 8) (cases := true) : TacticM (Option Expr) := do
  if fuel == 0 then return none
  let asWritten := sameHead x₀ y₀
  let (x, y) ← if asWritten then pure (x₀, y₀) else pure (← whnfR x₀, ← whnfR y₀)
  unless asWritten || sameHead x y do return none
  let fx := x.getAppFn
  unless ← isDefEq fx y.getAppFn do return none
  let conversion := fx.constName?.any fun c =>
    c ∈ [``BitVec.ofNat, ``BitVec.ofInt, ``BitVec.toNat, ``BitVec.toInt, ``Int.toNat]
  let some pf ← congrArgs x y fun a b =>
      -- (a list's rest at the same fuel: a list of any length)
      if !conversion then congrEq a b (if isListRest x a then fuel else fuel - 1) cases
      else if isArithApp a then return none
      else congrApp a b (fuel - 1) cases
    | return none
  return some (← if asWritten then pure pf else mkExpectedTypeHint pf (← mkEq x₀ y₀))
end

/-- Close a goal that is not arithmetic by a hypothesis that is not arithmetic either, equal to
it up to arithmetic in the arguments (`I.fits (n + 1) 0` for `I.fits x.toNat 0` with
`x.toNat = n + 1`, `congrEq`), or up to projections of structure values and unfolding in one
Boolean argument, the others equal (`{ names := ns, .. }.names.contains e = true` by
`Option.all domain.names.contains (some e) = true`). -/
def assumptionEq (g : MVarId) (cases := true) : TacticM Bool := g.withContext do
  let t ← instantiateMVars (← g.getType)
  if ← isArithProp t then return false
  let t' ← reduceProjs t
  -- (`d` as a proof of `dt'`, then one of `t'` as a proof of `t`: the projections by their
  -- proofs once used, `reduceProjsEq`)
  let close (d : LocalDecl) (dt dt' : Expr) (k : Expr → MetaM Expr) : MetaM Unit := do
    let hd ← mpResult (← reduceProjsEq dt (reduced := some dt')) d.toExpr
    g.assign (← mprResult t (← reduceProjsEq t (reduced := some t')) (← k hd))
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let dt ← instantiateMVars d.type
    unless headKey dt == headKey t' && dt.getAppNumArgs == t'.getAppNumArgs do continue
    unless ← isProp dt do continue
    if ← isArithProp dt then continue
    let dt' ← reduceProjs dt
    let s ← saveState
    if let some e ← congrEq dt' t' (cases := cases) then
      close d dt dt' (mkEqMP e); return true
    s.restore
    -- unfolding of any definition, the library's too: one function, one differing argument that is a
    -- Boolean test (`congrEq` compares the rest up to arithmetic, unfolding only a caller's
    -- definition)
    if t'.hasExprMVar || !(← withReducible (isDefEq dt'.getAppFn t'.getAppFn)) then
      s.restore; continue
    let pairs := dt'.getAppArgs.zip t'.getAppArgs
    let differ ← pairs.filterM fun (a, b) => return !(← withReducibleAndInstances (isDefEq a b))
    let [(a, b)] := differ.toList | s.restore; continue
    unless (← whnfR (← inferType a)).isConstOf ``Bool do s.restore; continue
    -- (one test of the caller's at two arguments: `congrEq` compared them. Unfolding would evaluate them, as far
    -- as the bytes of a structure read from memory)
    if sameHead a b then
      if let .const c _ := a.getAppFn then unless ← isLibrary c do s.restore; continue
    if (← withBudget probeCaseBudget do return if ← withDefault (isDefEq a b) then some () else none).isSome then
      -- (the Boolean argument's unfolding definitional)
      close d dt dt' (mkExpectedTypeHint · t'); return true
    s.restore
  return false

/-- A goal `match d with …` (on a term, not a variable) where a hypothesis `d = c` names the
constructor application `c`: the goal of `c`'s case. -/
def matchCase? (g : MVarId) : MetaM (Option MVarId) := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let some m ← matchMatcherApp? t | return none
  for d in m.discrs do
    if d.isFVar then continue
    for h in ← getLCtx do
      if h.isImplementationDetail then continue
      let some (_, l, r) := (← instantiateMVars h.type).eq? | continue
      unless l == d do continue
      let .const c _ := r.getAppFn | continue
      let some (.ctorInfo _) := (← getEnv).find? c | continue
      let s ← saveState
      try
        let mot := Expr.lam `x (← inferType d) (← kabstract t d) .default
        -- a dependent `match` (`match h : d with …`) does not abstract over `d`
        unless ← isTypeCorrect mot do s.restore; continue
        let .reduced t' ← reduceMatcher? (mkApp mot r).headBeta | s.restore; continue
        return some (← g.replaceTargetEq t'.headBeta (← mkCongrArg mot h.toExpr))
      catch _ => s.restore
  return none

/-- `t` bounds a term by a closed number: `e ≤ c`, `e < c` (or `c ≥ e`, `c > e`) with `c` without
locals and unknowns, `e` with some (an overflow or address-space bound, `x.toNat + n < 2 ^ 64`,
`p.off.toNat + k ≤ 2 ^ 63`): the goals the facts on demand serve (`OnDemand`, `noteAsk`). -/
def isClosedBound (t : Expr) : Bool :=
  let t := t.consumeMData
  let closed (c : Expr) := !c.hasFVar && !c.hasMVar
  let bound (e c : Expr) := closed c && !closed e
  if t.isAppOfArity ``LE.le 4 || t.isAppOfArity ``LT.lt 4 then bound (t.getArg! 2) (t.getArg! 3)
  else if t.isAppOfArity ``GE.ge 4 || t.isAppOfArity ``GT.gt 4 then bound (t.getArg! 3) (t.getArg! 2)
  else false

/-- The most recent noted bounds kept (`noteAsk`): a long walk whose steps succeed calls no
`addFacts` that would consume them; the stuck step's own bounds are the latest. -/
def maxAsks : Nat := 16

/-- Note a goal that the solver did not prove, if it is a bound by a closed number
(`isClosedBound`): what the step asks of the facts on demand (`asks`, `addFacts`). -/
def noteAsk (t : Expr) : TacticM Unit := do
  unless isClosedBound t && !t.hasExprMVar do return
  (← caches).asks.modify fun a =>
    if a.contains t then a else (if a.size < maxAsks then a else a.eraseIdx! 0).push t

/-- The pure lemmas applied one inside another at most (`pureLemma`; `wpChain`'s depth). -/
def maxPureLemmas : Nat := 3

mutual

/-- The arithmetic solver; a conjunction (also behind a user definition) is split. Returns the
goals it did not prove. `quick`: a probe (no congruence of remainders, no library facts, no
hypotheses up to arithmetic, no pure lemmas); `cases` off: no search through the case facts
(`omegaFacts`). `lemmas`: how many pure lemmas may be applied one inside another (`pureLemma`). -/
partial def arithGoals (g : MVarId) (quick := false) (cases := true) (speculative := false)
    (lemmas : Nat := maxPureLemmas) : TacticM (List MVarId) :=
    g.withContext do
  if ← g.isAssigned then return []
  -- a hypothesis as stated first (an update's `hv : FV.Facts ctx s` that the context has whole:
  -- not split and its parts proved by `omega` over every fact, ledger #53)
  if ← assumptionR g then return []
  let t ← instantiateMVars (← g.getType)
  let t0 ← whnfR t
  -- a registered lemma that concludes the proposition as stated, before its definition is unfolded
  unless quick do
    if ← pureLemma g t0 cases speculative lemmas then return []
  -- (`t` unfolded once, `unfold1Eq?`, then reducibly: the latter definitional)
  let u : Simp.Result ← if t0.isAppOfArity ``And 2 then pure { expr := t0 } else
    match t.getAppFn with
    | .const c _ => if ← isLibrary c then pure { expr := t0 } else
        match ← unfold1Eq? t with
        | some u => retypeResult t u (← whnfR u.expr)
        | none => pure { expr := t0 }
    | _ => pure { expr := t0 }
  let t' := u.expr
  if t'.isAppOfArity ``And 2 then
    let g ← applySimpResultToTarget g t u
    let [g1, g2] ← g.apply (mkConst ``And.intro) | return [g]
    return (← arithGoals g1 quick cases speculative lemmas) ++
      (← arithGoals g2 quick cases speculative lemmas)
  -- an implication (`s.it = none → x0 = none`, a loop invariant's fact): its premise a fact for
  -- its conclusion (a premise the facts refute, `some p = none`, closes it); else the solver on
  -- the implication as stated
  if let .forallE _ dom body _ := t then
    if !body.hasLooseBVars && (← isProp dom) then
      let s ← saveState
      let (_, g') ← g.intro1
      if (← arithGoals g' quick cases speculative lemmas).isEmpty then return []
      s.restore
  -- a user definition (`w.FirstFacts`): its unfolding, a `match` by the case a hypothesis selects,
  -- or a hypothesis of the unfolded form (`w.Cov` destructured earlier)
  if t' != t0 then
    let s ← saveState
    let r ← u.mkEqTrans (← reduceProjsEq t')
    let t'' := r.expr
    let g' ← applySimpResultToTarget g t r
    if let some g'' ← matchCase? g' then return ← arithGoals g'' quick cases speculative lemmas
    if ← assumptionR g' then return []
    -- an unfolding of library form (a result predicate `r = 1 ∨ r = 2 ∨ …`, a negation, an
    -- implication): the solver on it, as the arithmetic normalization does not unfold the user
    -- definition (once: a library head is not unfolded again)
    let libHead ← match t''.getAppFn with
      | .const c _ => isLibrary c
      | _ => pure t''.isArrow
    if libHead then
      if (← arithGoals g' quick cases speculative lemmas).isEmpty then return []
    s.restore
  if !t.hasFVar && !t.hasMVar then
    if ← closeWith g (← `(tactic| decide)) then return []
    -- (a closed fact whose instance the elaborator's reduction does not evaluate, the size of a
    -- structure's encoding `(Enc.encode v).size`: the kernel evaluates it.) The kernel makes
    -- `decide +kernel`'s check of `decide`'s proof `of_decide_eq_true inst rfl` (`kernelDecides?`;
    -- over imported constants in the imports' environment, `importEnvFor?`), and the goal takes the
    -- proof itself, which the kernel checks again with the theorem. Never `decide +kernel`: its
    -- auxiliary lemma is lost where the walk backtracks, while a cached proof still names it
    -- (`arith`), and it would wait for every earlier theorem of the file.
    if let some pf ← observing? (mkDecideProof t) then
      let env := (← importEnvFor? pf).getD (← getEnv)
      if kernelDecides? env (mkApp2 (mkConst ``Decidable.decide) t pf.appFn!.appArg!) == some true then
        g.assign pf; return []
  if let some (ty, x, y) := t.eq? then
    -- an unknown ghost list that the equation fixes (a loop's parameter at its entry,
    -- `?xs = [].reverse ++ xs`): its value in the normal form of lists (`xs`)
    if (← whnfR ty).isAppOfArity ``List 1 then
      for (m, v, flip) in [(x, y, true), (y, x, false)] do
        let .mvar mv := m | continue
        if v.hasExprMVar || (← mv.isAssigned) then continue
        let (ctx, procs) ← arithSimpCtx
        let (r, _) ← fsimp v ctx procs
        if r.expr == v then continue
        unless ← isDefEq m r.expr do continue
        let pf ← r.getProof
        g.assign (← if flip then mkEqSymm pf else pure pf)
        return []
    if ← withReducible (isDefEq x y) then g.assign (← mkEqRefl x); return []
    -- A Boolean test on a value known by a constructor equation in the caller's
    -- context (e.g. `o.isSome = true` from `o = some p`). Rewrite only this
    -- obligation, and only keep the rewrite when the test then computes.
    if ty.isConstOf ``Bool && !t.hasExprMVar then
      let test := if x.isConst then y else x
      if test.isApp then
        let env ← getEnv
        for h in ← getLCtx do
          if h.isImplementationDetail then continue
          let some (_, l, r) := h.type.eq? | continue
          let symm := r == test.appArg!
          unless (symm || l == test.appArg!) &&
              (caseCtorName? env (if symm then l else r)).isSome do continue
          let s ← saveState
          try
            let res ← g.rewrite t h.toExpr symm
            unless res.mvarIds.isEmpty do s.restore; continue
            (← g.replaceTargetEq res.eNew res.eqProof).refl
            return []
          catch _ => s.restore
    -- an equation of values that are not numbers (pointers `p.elem 4 i`, structures): one
    -- function, its arguments equal up to arithmetic
    let ty ← whnfR ty
    unless quick || ty.isConstOf ``Nat || ty.isConstOf ``Int || ty.isAppOfArity ``BitVec 1 do
      let s ← saveState
      if let some e ← congrEq x y (cases := cases) then g.assign e; return []
      s.restore
  -- `x ≤ x` (a carved region that starts where the state's does; a share's fraction `q.val ≤ q.val`
  -- of a rule stated for a part `q' ≤ q` of it): in any type with a reflexive order
  if t.isAppOfArity ``LE.le 4 then
    if ← withReducible (isDefEq (t.getArg! 2) (t.getArg! 3)) then
      if let some pf ← observing? (mkAppM ``Std.le_refl #[t.getArg! 2]) then
        g.assign pf
        return []
  if ← arithCore g quick cases (speculative := speculative) then return []
  -- a word equation between items of an array (`vs[i] = vs[j]`): the solver reads no items
  if let some (ty, x, y) := t.eq? then
    unless quick || isArithApp x || t.hasExprMVar do
      if (← whnfR ty).isAppOfArity ``BitVec 1 then
        if let some e ← congrApp x y (cases := cases) then g.assign e; return []
  unless quick do
    if ← closeWith g (← `(tactic| fsym_fact)) then return []
    if ← assumptionEq g cases then return []
    noteAsk (← instantiateMVars t)
  return [g]

/-- Close the determined goal `g`, `t` up to reducible unfolding, by a **pure lemma** (`@[fsym]` on
a theorem that concludes a proposition `K …`): the newest whose conclusion unifies with `t` and
whose premises hold (`purePremises`). At most `lemmas` of them one inside another. With `fix`, `t`
has unknowns that nothing else determines, and the lemma's conclusion fixes them (`Wrote ?l l [] 0`
by `Wrote l l xs 0`). -/
partial def pureLemma (g : MVarId) (t : Expr) (cases speculative : Bool) (lemmas : Nat)
    (fix := false) : TacticM Bool := g.withContext do
  if lemmas == 0 || (t.hasExprMVar && !fix) then return false
  let some names := (fsymRuleExt.getState (← getEnv)).pures.find? (headKey t) | return false
  for n in names.reverse do
    let s ← saveState
    try
      let r ← mkConstWithFreshMVarLevels n
      let (args, bis, concl) ← forallMetaTelescope (← inferType r)
      if ← withReducibleAndInstances (isDefEq concl t) then
        let mut prems := []
        for a in args, bi in bis do
          if ← a.mvarId!.isAssigned then continue
          let ty ← instantiateMVars (← inferType a)
          if bi.isInstImplicit then a.mvarId!.assign (← synthInstance ty)
          else if ← isProp ty then prems := a.mvarId! :: prems
        if ← purePremises prems.reverse cases speculative (lemmas - 1) then
          let pf ← instantiateMVars (mkAppN r args)
          unless pf.hasExprMVar do
            trace[fsym] "pure lemma: {n}"
            g.assign pf; return true
    catch ex => trace[fsym] "pure lemma {n}: {ex.toMessageData}"
    s.restore
  return false

/-- The premises of a pure lemma: one with unknowns (`ItemsOk ?bs xs`) takes each hypothesis equal
to it up to arithmetic, or to its unfolding (the context at entry has user definitions of
propositions unfolded), the newest first, with backtracking over the others; then the determined
ones by the solver. A premise whose unknowns no hypothesis fixes fails. -/
partial def purePremises (todo : List MVarId) (cases speculative : Bool) (lemmas : Nat) :
    TacticM Bool := do
  let unknown ← todo.filterM fun m => return (← instantiateMVars (← m.getType)).hasExprMVar
  -- (a bound of an unknown, `?m ≤ n`, last: another premise, `Good f ?m`, fixes `?m` first)
  let other? ← unknown.findM? fun m => m.withContext do return !(← isArithProp (← m.getType))
  let some m := other? <|> unknown.head?
    | todo.allM fun m => return (← arithGoals m false cases speculative lemmas).isEmpty
  let rest := todo.filter (· != m)
  m.withContext do
    let t ← instantiateMVars (← m.getType)
    let u? ← match t.getAppFn with
      | .const c _ => if ← isLibrary c then pure none else unfold1Eq? t
      | _ => pure none
    -- the hypothesis `d` as a proof of `t`
    let byHyp? (d : LocalDecl) : TacticM (Option Expr) := do
      let dt ← instantiateMVars d.type
      if headKey dt == headKey t then
        return ← (← congrEq dt t (cases := cases)).mapM (mkEqMP · d.toExpr)
      let some u := u? | return none
      unless ← withReducibleAndInstances (isDefEq dt u.expr) do return none
      return some (← mprResult t u d.toExpr)
    for d in (← propHyps).reverse do
      let s ← saveState
      if let some pf ← byHyp? d then
        m.assign pf
        if ← purePremises rest cases speculative lemmas then return true
      s.restore
    return false

end

def arith (g : MVarId) (quick := false) (cases := true) (speculative := false) : TacticM Bool := g.withContext do
  -- cached per run: a proof where its free variables are in scope; a failure in the same
  -- context (the same last hypothesis)
  let t ← instantiateMVars (← g.getType)
  let lctx ← getLCtx
  let last := (lctx.lastDecl.map (·.fvarId.name)).getD .anonymous
  let posKey := mkApp (mkConst `fsym.arith) t
  let negKey := mkApp4 (mkConst (if speculative then `fsym.arithProbeNo else `fsym.arithNo))
    t (toExpr quick) (toExpr cases) (toExpr last)
  let cacheable := !t.hasMVar
  if cacheable then
    match (← (← caches).probe.get).get? posKey with
    | some (.inl pf) => if !hasFVarOutside lctx pf then g.assign pf; return true
    | _ => pure ()
    if ((← (← caches).probe.get).get? negKey).isSome then return false
  let s ← saveState
  let h0 ← IO.getNumHeartbeats
  let ok := (← arithGoals g quick cases speculative).isEmpty
  trace[fsym.prof] "arith {((← IO.getNumHeartbeats) - h0) / 1000} {ok} {quick}: {t}"
  if ok then
    if cacheable then
      let pf ← instantiateMVars (.mvar g)
      unless pf.hasExprMVar do (← caches).probe.modify (·.insert posKey (.inl pf))
    return true
  s.restore
  if cacheable then (← caches).probe.modify (·.insert negKey (.inr 0))
  return false

/-- `fsym_arith`: the arithmetic solver (`arith`) as a tactic; within a run of `fsym` with the
run's caches, else with its own. -/
elab "fsym_arith" : tactic => do
  let g ← getMainGoal
  let inRun := (← getOptions).get `fsym.run (0 : Nat) != 0
  let ok ← if inRun then arithCore g else withRunCaches do
    discard <| arithSimpCtx
    arith g
  unless ok do throwError "fsym_arith: not proved"
  replaceMainGoal []

/-- Prove `x = y` of assertions by AC of `⋆`. A structural reorder: it runs at a new
metavariable depth, so it never chooses an unknown of `x` or `y` (a rule's witness, a frame). -/
def acEq (x y : Expr) : TacticM Expr := withNewMCtxDepth do
  let ty ← mkEq x y
  if x == y then return ← mkEqRefl x
  let tac ← `(tactic| first
      | ac_rfl
      | (simp only [Zig.Auto.sep_emp_eq', Zig.Auto.emp_sep_eq']; ac_rfl)
      | simp only [Zig.Auto.sep_emp_eq', Zig.Auto.emp_sep_eq'])
  -- the atoms as variables: `ac_rfl` sees `⋆` only (not the `+` of an atom's bounds, whose
  -- `LawfulIdentity` search unfolds the atom's arguments: a region's written bytes, #46)
  -- (an atom of `y` equal to one of `x` up to reducible unfolding is the same variable)
  let mut ats := (atoms x).foldl (fun acc a => if acc.contains a then acc else acc.push a) #[]
  let mut ys : Array (Expr × Nat) := #[]
  for a in atoms y do
    match ← ats.findIdxM? fun b => return a == b || (← withReducibleAndInstances (isDefEq a b)) with
    | some i => ys := ys.push (a, i)
    | none => ys := ys.push (a, ats.size); ats := ats.push a
  let s ← saveState
  try
    let pf ← withLocalDeclsDND (ats.map fun _ => (`a, mkConst ``Zig.FAssn)) fun vs => do
      let x' := x.replace fun a => (ats.idxOf? a).map (vs[·]!)
      let y' := y.replace fun a => (ys.find? (·.1 == a)).map (vs[·.2]!)
      let m ← mkFreshExprMVar (← mkEq x' y')
      unless ← closeWith m.mvarId! tac do throwError "reorder"
      mkLambdaFVars vs (← instantiateMVars m)
    return ← mkExpectedTypeHint (mkAppN pf ats).headBeta ty
  catch ex => trace[fsym] "acEq over atoms: {ex.toMessageData}"; s.restore
  let m ← mkFreshExprMVar ty
  unless ← closeWith m.mvarId! tac do
    throwError "fsym: cannot reorder{indentExpr x}\nto{indentExpr y}"
  instantiateMVars m

/-- `t` is a block equation `p.block = _` (`solveBlock`'s goals). -/
def isBlockEq (t : Expr) : Bool :=
  (t.eq?.map fun (_, l, _) => l.isAppOf ``Zig.Ptr.block).getD false

/-- Prove `t` (a `_.block = _` goal) from the context, possibly assigning a block variable. -/
def solveBlock (t : Expr) : MetaM (Option Expr) := do
  -- `(p.add k).block = p.block`: definitional
  if let some (_, l, r) := t.eq? then
    if !l.hasExprMVar && !r.hasExprMVar && r.isAppOf ``Zig.Ptr.block then
      let s ← saveState
      if ← isDefEq l r then return some (← mkEqRefl l)
      s.restore
    -- the block of a pointer value (`(⟨some b, o⟩ : Ptr).block`, also through `Ptr.add`):
    -- by evaluation
    if !l.hasExprMVar then
      let v ← whnfD l
      if v.isAppOfArity ``Option.some 2 || v.isAppOfArity ``Option.none 1 then
        let s ← saveState
        if ← isDefEq v r then return some (← mkExpectedTypeHint (← mkEqRefl l) (← instantiateMVars t))
        s.restore
  let lctx ← getLCtx
  let hyps := lctx.foldl (fun acc d => if d.isImplementationDetail then acc else acc.push d) #[]
  -- (the context's block equations only: unifying `t` with another fact compares its sides
  -- with `p.block` first, at default transparency, which evaluates them: `Enc.decode` of a
  -- struct's bytes, ledger #55)
  for h in hyps do
    unless isBlockEq (← instantiateMVars h.type) do continue
    let s ← saveState
    if ← isDefEq t h.type then return some h.toExpr
    s.restore
  for h1 in hyps do
    let ty1 ← instantiateMVars h1.type
    let some (_, _, r1) := ty1.eq? | continue
    unless r1.isAppOf ``Zig.Ptr.block do continue
    for h2 in hyps do
      let ty2 ← instantiateMVars h2.type
      let some (_, l2, _) := ty2.eq? | continue
      unless ← withReducible (isDefEq r1 l2) do continue
      let pf ← mkEqTrans h1.toExpr h2.toExpr
      let s ← saveState
      if ← isDefEq t (← inferType pf) then return some pf
      s.restore
  return none

/-- The block of a pointer, from the context (`p.block = some ?b`). -/
def blockOf (p : Expr) : MetaM (Option (Expr × Expr)) := do
  let b ← mkFreshExprMVar (mkConst ``Zig.BlockId)
  let t ← mkEq (← mkAppM ``Zig.Ptr.block #[p]) (← mkAppM ``Option.some #[b])
  let some pf ← solveBlock t | return none
  return some (← instantiateMVars b, pf)

/-- The parts of a `⋆`-tree `P` (`emp` dropped), each with a map from `Within X part` to
`Within X P`. With `unfold`, the parts of a part's unfolding (one definition or `match` at a
time, while it is not a raw predicate `fun r => …`) follow it (`P` as a user states it, not yet
flattened by the walk). -/
partial def withinParts (P : Expr) (unfold := false) : MetaM (Array (Expr × (Expr → MetaM Expr))) := do
  let P := P.consumeMData.headBeta
  if P.isAppOfArity sepN 2 then
    let A := P.appFn!.appArg!
    let B := P.appArg!
    let pa := (← withinParts A unfold).map fun (x, k) =>
      (x, fun h : Expr => do mkAppOptM ``Within.sepL #[none, some A, some B, some (← k h)])
    let pb := (← withinParts B unfold).map fun (x, k) =>
      (x, fun h : Expr => do mkAppOptM ``Within.sepR #[none, some B, some A, some (← k h)])
    return pa ++ pb
  if P.isConstOf empN then return #[]
  let mut out := #[(P, pure)]
  if unfold then
    let r? : Option Simp.Result ← match ← reduceMatcher? P with
      | .reduced e => pure (some { expr := e.headBeta })
      | _ => unfold1Eq? P
    if let some r := r? then
      unless r.expr.consumeMData.isLambda do
        let parts ← withinParts r.expr unfold
        -- (a part of the unfolding is one of `P`: by `unfold1Eq?`'s proof, `Within X P = …`)
        out := out ++ if r.proof?.isNone then parts else parts.map fun (x, k) => (x, fun h => do
          let w ← k h
          let X := (← whnfR (← inferType w)).appFn!.appArg!
          let within := mkApp (mkConst ``Within) X
          mprResult (mkApp within P) (← congrAt (mkApp within) P r) w)
  return out

/-- Proofs of `Within X P`, one for each part of `P` that unifies with `X` (`unifyAtom`). -/
def withinCands (X P : Expr) (unfold := false) : MetaM (Array (MetaM Expr)) := do
  return (← withinParts P unfold).map fun (part, k) => do
    unless ← unifyAtom X part do throwError "fsym: not a part"
    k (← mkAppM ``Within.refl #[part])

/-- A rule's hypothesis `t = u` whose left side is known and whose right side has unknowns (the
block of a pointer, `p.block = some ?b`) fixes the unknowns before its precondition is planned:
local equations with the same left side are tried first, then `solveBlock` computes its block.
Else the planner may take an atom of the same shape about another block (two stack blocks of
one size: the extent of the wrong one, ledger #27). -/
def fixByFacts (args : Array Expr) : MetaM Unit := do
  -- the context's equations, collected once (only when a hypothesis asks for one)
  let mut facts : Option (Array (Expr × Expr × Expr)) := none
  for a in args do
    if ← a.mvarId!.isAssigned then continue
    let ty ← instantiateMVars (← inferType a)
    let some (_, l, r) := ty.eq? | continue
    if l.hasExprMVar || !r.hasExprMVar then continue
    let fs ← match facts with
      | some fs => pure fs
      | none => (← getLCtx).foldlM (init := #[]) fun acc d => do
          if d.isImplementationDetail then return acc
          let t ← instantiateMVars d.type
          let some (_, l', _) := t.eq? | return acc
          return acc.push (l', t, d.toExpr)
    facts := some fs
    for (l', t, h) in fs do
      unless l' == l do continue
      let s ← saveState
      if ← isDefEq ty t then a.mvarId!.assign h; break
      s.restore
    if ← a.mvarId!.isAssigned then continue
    if isBlockEq ty then
      if let some pf ← solveBlock ty then
        a.mvarId!.assign pf

/-! ## Fields of typed values (`EncField`)

The field rules (`FTotalTriple.encField_load`/`_store`, `Typed.lean`) take an `EncField T U o get
set`: the `U` at byte `o` of a `T`. For a struct that decodes its fields one after the other (the
translator's `do pure { f := ← Enc.decodeAt bs o, … }`, `Slice`'s), `encFieldOf?` reads the
fields off the decoding and proves the field's `EncField` with the steps of `AutoRules.lean`
(`result_bind_eq_pure`, `decode_write_*`). A tuple's fields are read off its dictionary
(`Enc.tupleCons`, `Enc.tupleLast`; `tupleFields?`), each an `EncField` by the library's
`EncField.tupleHead`/`tupleTail`/`tupleLast`. A field inside a field is `EncField.comp`. Any other
encoding gives no field (the rules do not apply).

`T` and `U` are taken at the encodings the goal names, not at the registered instances: a tuple
has a dictionary and no instance, and a field may be stored by a dictionary of its own. -/

/-- A field of a struct's decoding: its projection, its type and the encoding it is stored with,
its bytes `[lo, hi)`, whether they are all of the struct's (a struct of one field that decodes the
whole array) and the position of its decoding in the struct's `do` block. -/
structure FieldInfo where
  proj : Name
  ty : Expr
  enc : Expr
  lo : Nat
  hi : Nat
  full : Bool
  pos : Nat
  deriving Inhabited

/-- The value of a closed natural-number term (`(16 : Int).toNat`, `0 + Enc.size Slice`). -/
def natVal? (e : Expr) : MetaM (Option Nat) := do
  let e ← instantiateMVars e
  if e.hasExprMVar || e.hasFVar then return none
  if let some n ← (evalNat e).run then return some n
  let v ← whnfD e
  if let some n := v.rawNatLit? <|> v.nat? then return some n
  -- Closed sizes may use implementations opaque to symbolic unification.
  withoutModifyingState do
    let v ← withTransparency .all (whnf v)
    return v.rawNatLit? <|> v.nat?

/-- An instance of the class `ty` by synthesis, or `none` where it fails. -/
def trySynth? (ty : Expr) : MetaM (Option Expr) :=
  try some <$> synthInstance ty catch _ => pure none

/-! ### A struct's record dictionary written out

The translator registers every struct with fields as `Enc.record` at its fields' `Enc.Parts`
(`ZigLean/Mem/Tuple.lean`, `Air2Lean/Emit.lean`'s `emitEnc`). Its decode and encode are written
out here by the fields' defining equations: the binds of the fields' decodes in declaration order,
ending in the struct of their values (its fields' projections of the tuple reduced), and the list
of the fields' parts. These are the shapes the field rules read (`structFields?`, `encParts?`);
the goals of their steps get the same decode (`normRecordDecodes`), which unifies with
`result_bind_eq_pure` at once (the record's own decode does so only by unfolding at length). A
dictionary of another shape stays as it is. -/

/-- One field of `ps.decode bs k` or `ps.parts t`, `ps` a literal `Enc.Parts` term, unfolded by
its defining equation. -/
def partsStep? (e : Expr) : MetaM (Option Expr) := do
  let e := e.consumeMData.headBeta
  unless e.isAppOfArity ``Zig.Enc.Parts.decode 5 || e.isAppOfArity ``Zig.Enc.Parts.parts 3 do
    return none
  let some e' ← unfold1 e | return none
  -- (the equation's continuation applied to the field: beta-reduced, without annotations)
  Core.betaReduce (← Core.transform e' (pre := fun x =>
    return if let .mdata _ b := x then .visit b else .continue))

/-- A record's decode written out: each field's step unfolded inside the binds, and the final
struct's fields reduced to the bound values. -/
partial def recordBinds (e : Expr) : MetaM Expr := do
  let e := e.consumeMData.headBeta
  if let some e' ← partsStep? e then return ← recordBinds e'
  if e.isAppOfArity ``Bind.bind 6 then
    let .lam n ty body bi := (e.getArg! 5).consumeMData | return e
    let k ← withLocalDecl n bi ty fun a => do mkLambdaFVars #[a] (← recordBinds (body.instantiate1 a))
    return mkAppN e.getAppFn (e.getAppArgs.set! 5 k)
  if e.isAppOfArity ``Pure.pure 4 then
    let v ← whnfR (e.getArg! 3)
    let some c := v.getAppFn.constName? | return e
    unless (← getEnv).isConstructor c do return e
    let v := mkAppN v.getAppFn (← v.getAppArgs.mapM whnfR)
    return mkAppN e.getAppFn (e.getAppArgs.set! 3 v)
  return e

/-- `Enc.decode bs` of `T` (instance `inst`) through its instance: a record's written out
(`recordBinds`), another dictionary's as it is; `none` if the instance does not unfold. -/
def structDecode? (T inst bs : Expr) : MetaM (Option Expr) := do
  let some dec ← unfoldProjInst? (mkApp3 (mkConst ``Zig.Enc.decode) T inst bs) | return none
  recordBinds dec

/-- Each `Enc.decode x` in `e` whose dictionary is a record's (`Enc.record`) written out
(`recordBinds`), definitionally equal; every other term unchanged. -/
def normRecordDecodes (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun x => do
    unless x.isAppOfArity ``Zig.Enc.decode 3 do return .continue
    let some dec ← unfoldProjInst? x | return .continue
    unless dec.consumeMData.headBeta.isAppOf ``Zig.Enc.Parts.decode do return .continue
    return .done (← recordBinds dec))

/-- The goal `g` with its record decodes written out (`normRecordDecodes`). -/
def normRecordGoal (g : MVarId) : MetaM MVarId := do
  g.replaceTargetDefEq (← normRecordDecodes (← instantiateMVars (← g.getType)))

/-- The fields of a struct type `T` from its encoding's decoding (`FieldInfo`, in the order of
the structure's fields), or `none` if the decoding is not one field after the other. The encoding
is `inst?`, or else `T`'s instance. -/
partial def structFields? (T : Expr) (inst? : Option Expr := none) :
    MetaM (Option (Array FieldInfo)) := do
  let T ← instantiateMVars T
  if T.hasExprMVar || T.hasFVar then return none
  let env ← getEnv
  let .const sn _ := (← whnfR T).getAppFn | return none
  unless isStructure env sn do return none
  let some inst ← (if inst?.isSome then pure inst? else trySynth? (mkApp (mkConst ``Zig.Enc) T))
    | return none
  let some N ← natVal? (mkApp2 (mkConst ``Zig.Enc.size) T inst) | return none
  withLocalDeclD `bs (mkApp (mkConst ``Array [levelZero]) (mkConst ``Zig.Byte)) fun bs => do
    let some dec ← structDecode? T inst bs | return none
    go env sn bs N dec #[]
where
  /-- The encoding that the decoding `x` reads a field with, the field's bytes `[lo, hi)`, and
  whether they are all. -/
  readField? (bs : Expr) (N : Nat) (x : Expr) : MetaM (Option (Expr × Nat × Nat × Bool)) := do
    let x := x.consumeMData
    unless x.isAppOfArity ``Zig.Enc.decodeAt 4 || x.isAppOfArity ``Zig.Enc.decode 3 do return none
    let enc := x.getArg! 1
    let some n ← natVal? (mkApp2 (mkConst ``Zig.Enc.size) (x.getArg! 0) enc) | return none
    if x.isAppOf ``Zig.Enc.decodeAt then
      unless x.getArg! 2 == bs do return none
      let some lo ← natVal? (x.getArg! 3) | return none
      return if lo + n ≤ N then some (enc, lo, lo + n, false) else none
    let a := x.getArg! 2
    if a == bs then return if n == N then some (enc, 0, N, true) else none
    if a.isAppOfArity ``Array.extract 4 && a.getArg! 1 == bs then
      let some lo ← natVal? (a.getArg! 2) | return none
      let some hi ← natVal? (a.getArg! 3) | return none
      return if hi == lo + n && hi ≤ N then some (enc, lo, hi, false) else none
    return none
  /-- Walk the decoding: `x >>= fun a => …` reads a field, `pure (mk a₁ … aₙ)` ends. -/
  go (env : Environment) (sn : Name) (bs : Expr) (N : Nat) (e : Expr)
      (acc : Array (Expr × (Expr × Nat × Nat × Bool) × FVarId)) :
      MetaM (Option (Array FieldInfo)) := do
    let e := e.consumeMData.headBeta
    if e.isAppOfArity ``Bind.bind 6 then
      let some r ← readField? bs N (e.getArg! 4) | return none
      let .lam n ty body _ := (e.getArg! 5).consumeMData | return none
      return ← withLocalDeclD n ty fun a =>
        go env sn bs N (body.instantiate1 a) (acc.push (e.getArg! 2, r, a.fvarId!))
    unless e.isAppOfArity ``Pure.pure 4 do return none
    let v ← whnfR (e.getArg! 3)
    let some ctor := v.getAppFn.constName? | return none
    let some (.ctorInfo ci) := env.find? ctor | return none
    unless ci.induct == sn do return none
    let args := v.getAppArgs[ci.numParams:].toArray
    let names := getStructureFields env sn
    unless args.size == acc.size && names.size == acc.size do return none
    let mut out := #[]
    for j in [0:args.size] do
      let some pos := acc.findIdx? fun r => args[j]! == .fvar r.2.2 | return none
      if out.any (·.pos == pos) then return none
      let (ty, (enc, lo, hi, full), _) := acc[pos]!
      let some proj := getProjFnForField? env sn names[j]! | return none
      out := out.push { proj, ty, enc, lo, hi, full, pos }
    return some out

/-- Run tactics one after the other from the goal `g`, each on every goal the ones before left;
`true` if they close it (else the state is restored). Without error recovery, as `closeWith`. -/
def closeSeq (g : MVarId) (tacs : Array Syntax) : TacticM Bool := do
  let s ← saveState
  try
    let mut gs := [g]
    for t in tacs do
      let mut gs' := []
      for g' in gs do gs' := gs' ++ (← withoutRecover <| evalTacticAt t g')
      gs := gs'
    if gs.isEmpty then return true
    s.restore; return false
  catch ex =>
    trace[fsym] "closeSeq: {ex.toMessageData}"
    s.restore; return false

/-- The proposition `EncField T U o get set` at the encodings `iT`, `iU`. -/
def mkEncField (T U iT iU : Expr) (o : Nat) (get set : Expr) : Expr :=
  mkAppN (mkConst ``Zig.EncField) #[T, U, iT, iU, mkNatLit o, get, set]

-- the steps name their hypotheses (`hd`, `hₚ`) and the pattern `rfl` across tactics
set_option hygiene false in
/-- The `EncField` of field `j` of the struct `T` stored by `iT` (fields `fs`): `get`, `set` and
its proof. -/
def encFieldDirect (T iT : Expr) (fs : Array FieldInfo) (j : Nat) :
    TacticM (Option (Expr × Expr × Expr)) := do
  let f := fs[j]!
  let get ← withLocalDeclD `s T fun s => do mkLambdaFVars #[s] (← mkAppM f.proj #[s])
  let set ← withLocalDeclD `s T fun s => withLocalDeclD `v f.ty fun v => do
    let parts ← fs.mapIdxM fun i g => if i == j then pure v else mkAppM g.proj #[s]
    let Tw ← whnfR T
    let .const sn us := Tw.getAppFn | throwError "fsym: not a structure"
    let ctor := getStructureCtor (← getEnv) sn
    mkLambdaFVars #[s, v] (mkAppN (mkAppN (mkConst ctor.name us) Tw.getAppArgs) parts)
  let pf ← mkFreshExprMVar (mkEncField T f.ty iT f.enc f.lo get set)
  -- (not a tactic: elaborated, `EncField.mk` would synthesize `f.enc`, which need not be an instance)
  let some [gFit, gGet, gSet] ← observing? (pf.mvarId!.apply
      (mkAppN (mkConst ``Zig.EncField.mk) #[T, f.ty, iT, f.enc, mkNatLit f.lo, get, set]))
    | return none
  let id (s : String) : Ident := mkIdent (.mkSimple s)
  let (hs, hd, hc, hv) := (id "hs", id "hd", id "hc", id "hv")
  let k := fs.size
  -- the decoding of `s` split into its fields `aₚ` with `hₚ : (decoding of field p) = pure aₚ`
  let split : Array Syntax ← do
    let mut out := #[]
    for p in [0:k] do
      out := out.push (← `(tactic| obtain ⟨$(id s!"a{p}"), $(id s!"h{p}"), $hd⟩ :=
        Zig.result_bind_eq_pure $hd))
    out := out.push (← `(tactic| obtain rfl := Zig.Auto.result_pure_inj $hd))
    pure out
  let hi := id s!"h{f.pos}"
  let getTacs : Array Syntax := #[← `(tactic| intro $(id "bs") $(id "s") $hs $hd)] ++ split ++
    #[← if f.full then `(tactic| exact Zig.Auto.decode_extract_full $hs (by decide) $hi)
      else `(tactic| exact $hi)]
  let mut setTacs : Array Syntax :=
    #[← `(tactic| intro $(id "bs") $(id "cs") $(id "s") $(id "v") $hs $hd $hc $hv)] ++ split
  for p in [0:k] do
    let some g := fs.find? (·.pos == p) | return none
    let step ← if p == f.pos then
        if f.full then `(Zig.Auto.decode_write_full $hs $hc (by decide) $hv)
        else `(Zig.Auto.decode_write_same $hs $hc (by decide) $hv)
      else `(Zig.Auto.decode_write_other $hs $hc (by decide) (by decide) $(id s!"h{p}"))
    setTacs := setTacs.push (← `(tactic| refine Zig.Auto.result_bind_of_pure $step ?_))
  setTacs := setTacs.push (← `(tactic| rfl))
  unless ← closeWith gFit (← `(tactic| decide)) do return none
  let (gGet, gSet) := (← normRecordGoal gGet, ← normRecordGoal gSet)
  unless ← closeSeq gGet getTacs do
    trace[fsym] "field {f.proj}: get not proved"; return none
  unless ← closeSeq gSet setTacs do
    trace[fsym] "field {f.proj}: set not proved"; return none
  let pf ← instantiateMVars pf
  if pf.hasMVar then return none
  return some (get, set, pf)

/-- A view's `get` or `set` as a specification writes it, definitionally equal to `e`: the
representation's functions by `fsym_norm`'s definitional equations, closed numbers evaluated
(`8 * 1`, the index `4 / Enc.size (BitVec 32)` of an array's item). -/
def normView (e : Expr) : MetaM Expr := do
  let e ← Core.betaReduce (← instantiateMVars e)
  let e ← if let some ext ← getSimpExtension? `fsym_norm then
      (·.1) <$> dsimp e (← Simp.mkContext (config := { failIfUnchanged := false })
        (simpTheorems := #[← ext.getTheorems]))
    else pure e
  Meta.transform e (post := fun x => do
    if x.isApp && !x.hasFVar && !x.hasExprMVar && x.nat?.isNone then
      if (← whnfR (← inferType x)).isConstOf ``Nat then
        if let some n ← natVal? x then return .done (mkNatLit n)
    return .continue)

/-- The `EncField T U o get set` at the encodings `iT`, `iU` that the registered view `n` gives, as
`encFieldOf?` returns it. A hypothesis `EncField T' U' o' _ _` of the view is the whole value or
`search T' U' iT' iU' o'`; any other is proved by `decide`. -/
def encView? (T U iT iU : Expr) (o : Nat)
    (search : Expr → Expr → Expr → Expr → Nat → TacticM (Option (Expr × Expr × Expr)))
    (n : Name) : TacticM (Option (Expr × Expr × Expr)) := do
  let lem ← mkConstWithFreshMVarLevels n
  let (args, _, concl) ← forallMetaTelescope (← inferType lem)
  let c := concl.getAppArgs
  unless ← withReducibleAndInstances (isDefEq c[0]! T <&&> isDefEq c[1]! U) do return none
  unless ← isDefEq c[4]! (mkNatLit o) do return none
  -- (an instance first where it stands: the byte order and widths in later hypotheses are its outputs)
  for a in args do
    if ← a.mvarId!.isAssigned then continue
    let ty ← instantiateMVars (← inferType a)
    if (← isClass? ty).isSome then
      let some inst ← trySynth? ty | return none
      unless ← isDefEq a inst do return none
      continue
    unless ← isProp ty do continue
    if ty.isAppOfArity ``Zig.EncField 7 then
      let some pf ← inner ty | return none
      unless ← isDefEq ty (← inferType pf) do return none
      a.mvarId!.assign pf
    else unless ← closeWith a.mvarId! (← `(tactic| decide)) do return none
  -- (the view is of the registered encodings; the goal's may be others)
  unless ← isDefEq c[2]! iT <&&> isDefEq c[3]! iU do return none
  let pf ← instantiateMVars (mkAppN lem args)
  if pf.hasExprMVar then return none
  let c := (← instantiateMVars concl).getAppArgs
  let (get, set) := (← normView c[5]!, ← normView c[6]!)
  return some (get, set, ← mkExpectedTypeHint pf (mkEncField T U iT iU o get set))
where inner (ty : Expr) : TacticM (Option Expr) := do
  let c := ty.getAppArgs
  let some o' ← natVal? c[4]! | return none
  if c[0]! == c[1]! && c[2]! == c[3]! then
    if o' != 0 then return none
    return some (← mkAppOptM ``Zig.EncField.refl #[c[0]!, c[2]!])
  return (← search c[0]! c[1]! c[2]! c[3]! o').map (·.2.2)

/-- The dictionary `e` unfolded to a tuple's (`Enc.tupleCons …` or `Enc.tupleLast …`), or `none`
if it is another encoding. -/
partial def tupleDict? (e : Expr) : MetaM (Option Expr) := do
  let e ← whnfCore e
  if e.isAppOfArity ``Zig.Enc.tupleCons 5 || e.isAppOfArity ``Zig.Enc.tupleLast 5 then return some e
  let some e' ← unfoldDefinition? e | return none
  tupleDict? e'

/-- A field of a tuple's dictionary, first of its level: the field's type, dictionary, offset and
bytes `[lo, hi)`, and its level: the type and dictionary of the fields after it (`tupleCons`), or
the tuple's size and alignment (`tupleLast`). -/
structure TupleField where
  ty : Expr
  enc : Expr
  off : Expr
  lo : Nat
  hi : Nat
  level : (Expr × Expr) ⊕ (Expr × Expr)

instance : Inhabited TupleField := ⟨⟨default, default, default, 0, 0, .inl default⟩⟩

/-- The fields of the tuple dictionary `D` (`tupleDict?`) in declaration order, and the tuple's
size; `none` if an offset or a size is not a number or a field is not inside the tuple. -/
partial def tupleFields? (D : Expr) : MetaM (Option (Array TupleField × Nat)) := do
  let field (ty enc off : Expr) (level : (Expr × Expr) ⊕ (Expr × Expr)) (fs : Array TupleField)
      (N : Nat) : MetaM (Option (Array TupleField × Nat)) := do
    let some lo ← natVal? off | return none
    let some n ← natVal? (mkApp2 (mkConst ``Zig.Enc.size) ty enc) | return none
    unless lo + n ≤ N do return none
    return some (#[{ ty, enc, off, lo, hi := lo + n, level }] ++ fs, N)
  match D.getAppFnArgs with
  | (``Zig.Enc.tupleLast, #[α, size, align, off, enc]) =>
    let some N ← natVal? size | return none
    field α enc off (.inr (size, align)) #[] N
  | (``Zig.Enc.tupleCons, #[α, β, off, enc, rest]) =>
    let some rest ← tupleDict? rest | return none
    let some (fs, N) ← tupleFields? rest | return none
    field α enc off (.inl (β, rest)) fs N
  | _ => return none

/-- The `EncField` of field `j` of a tuple (fields `fs`): the first of its level
(`EncField.tupleHead`, or `EncField.tupleLast`), under the fields before it
(`EncField.tupleTail`); `none` if another field's bytes overlap its own. -/
def tupleFieldDirect (fs : Array TupleField) (j : Nat) : MetaM (Option (Expr × Expr × Expr)) := do
  let f := fs[j]!
  for i in [0:fs.size] do
    let g := fs[i]!
    unless i == j || g.hi ≤ f.lo || f.hi ≤ g.lo do
      trace[fsym] "tuple field {j}: its bytes overlap field {i}'s"; return none
  let nat := mkConst ``Nat
  let size (ty enc : Expr) := mkApp2 (mkConst ``Zig.Enc.size) ty enc
  let le (o n N : Expr) : MetaM Expr := do mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[o, n], N]
  -- a field lies inside its level's bytes
  let fits (g : TupleField) : MetaM Expr := do
    mkDecideProof (← le g.off (size g.ty g.enc)
      (match g.level with | .inl (β, rest) => size β rest | .inr (N, _) => N))
  -- the fields after `j`, from the last: their ranges, and that their decoding reads only them
  let pairTy := mkApp2 (mkConst ``Prod [0, 0]) nat nat
  let mut rs := mkApp (mkConst ``List.nil [0]) pairTy
  let mut reads := default
  for g in fs[j+1:].toArray.reverse do
    let fit ← fits g
    reads := match g.level with
      | .inr (N, align) => mkAppN (mkConst ``Zig.Enc.tupleLast_readsOnly)
          #[g.ty, N, align, g.off, g.enc, fit]
      | .inl (β, rest) => mkAppN (mkConst ``Zig.Enc.tupleCons_readsOnly)
          #[g.ty, β, g.off, rs, g.enc, rest, reads, fit]
    rs := mkApp3 (mkConst ``List.cons [0]) pairTy
      (mkApp4 (mkConst ``Prod.mk [0, 0]) nat nat g.off (size g.ty g.enc)) rs
  -- the field, first of its level
  let fit ← fits f
  let miss ← mkExpectedTypeHint (← mkEqRefl (mkConst ``true))
    (← mkEq (mkApp3 (mkConst ``Zig.rangesMiss) f.off (size f.ty f.enc) rs) (mkConst ``true))
  let mut pf := match f.level with
    | .inr (N, align) => mkAppN (mkConst ``Zig.EncField.tupleLast)
        #[f.ty, N, align, f.off, f.enc, fit]
    | .inl (β, rest) => mkAppN (mkConst ``Zig.EncField.tupleHead)
        #[f.ty, β, f.off, rs, f.enc, rest, reads, fit, miss]
  -- under the fields before it
  for g in fs[:j].toArray.reverse do
    let .inl (β, rest) := g.level | return none
    let e := (← inferType pf).getAppArgs
    let apart ← mkDecideProof (mkOr (← le f.off (size f.ty f.enc) g.off)
      (← le g.off (size g.ty g.enc) f.off))
    pf := mkAppN (mkConst ``Zig.EncField.tupleTail)
      #[g.ty, β, f.ty, g.off, f.off, g.enc, rest, f.enc, e[5]!, e[6]!, pf, ← fits g, apart]
  let e := (← inferType pf).getAppArgs
  let (get, set) := (← Core.betaReduce e[5]!, ← Core.betaReduce e[6]!)
  return some (get, set, ← mkExpectedTypeHint pf (mkEncField e[0]! f.ty e[2]! f.enc f.lo get set))

/-- The `EncField T U o get set` of a value `T` stored by `iT` and a field `U` stored by `iU`:
`get`, `set` (beta-reduced) and its proof; cached per run. A struct's fields are read off its
decoding and a tuple's off its dictionary, through fields of fields. Any other type has the views
that the library registers (`@[fsym]` on an `EncField`, `Mem/EncViews.lean`): the first whose
types and encodings unify with these and whose hypotheses hold (an `EncField` by this search
again, any other by `decide`). -/
partial def encFieldOf? (T U iT iU : Expr) (o : Nat) (fuel : Nat := 8) :
    TacticM (Option (Expr × Expr × Expr)) := do
  -- A value is not a field of itself (a load of the whole value is the `pts` rule's); only a
  -- one-field tuple has its field's type, with another dictionary.
  if T == U then
    unless (← tupleDict? iT).any (·.isAppOf ``Zig.Enc.tupleLast) do return none
  if fuel == 0 then outOfFuel; return none
  cachedSearch (·.fields) (iT, iU, o) go
where
  go : TacticM (Option (Expr × Expr × Expr)) := do
    -- each field's type, encoding and bytes, and its `EncField`
    let (fs, direct) : Array (Expr × Expr × Nat × Nat) ×
        (Nat → TacticM (Option (Expr × Expr × Expr))) ← do
      if let some D ← tupleDict? iT then
        let some (fs, _) ← tupleFields? D
          | do trace[fsym] "fields of the tuple {T}: not at known offsets inside it"; return none
        pure (fs.map fun f => (f.ty, f.enc, f.lo, f.hi), fun j => tupleFieldDirect fs j)
      else
        let some fs ← structFields? T iT
          | do trace[fsym] "fields of {T}: not a struct's decoding"; return ← views
        pure (fs.map fun f => (f.ty, f.enc, f.lo, f.hi), encFieldDirect T iT fs)
    let some j := fs.findIdx? fun (_, _, lo, hi) => lo ≤ o && o < hi | return none
    let (V, iV, lo, _) := fs[j]!
    if o == lo && (← withNewMCtxDepth (isDefEq V U <&&> withReducibleAndInstances (isDefEq iV iU))) then
      return ← direct j
    let some (g₂, s₂, h₂) ← encFieldOf? V U iV iU (o - lo) (fuel - 1) | return none
    -- the outer field through the cache (shared by every field inside it)
    let some (g₁, s₁, h₁) ← encFieldOf? T V iT iV lo fuel | return none
    let pf := mkAppN (mkConst ``Zig.EncField.comp)
      #[T, V, U, iT, iV, iU, mkNatLit lo, mkNatLit (o - lo), g₁, s₁, g₂, s₂, h₁, h₂]
    let a := (← inferType pf).getAppArgs
    let (get, set) := (← Core.betaReduce a[5]!, ← Core.betaReduce a[6]!)
    return some (get, set, ← mkExpectedTypeHint pf (mkEncField T U iT iU o get set))
  /-- The first registered view that gives the field. -/
  views : TacticM (Option (Expr × Expr × Expr)) := do
    for n in fsymEncViewExt.getState (← getEnv) do
      let s ← saveState
      try if let some r ← encView? T U iT iU o (encFieldOf? · · · · · (fuel - 1)) n then return some r
      catch ex => trace[fsym] "view {n} of {T}: {ex.toMessageData}"
      s.restore
    return none

/-- Prove a side goal `EncField T U o get set` (assigning `get` and `set`). -/
def encFieldGoal (t : Expr) : TacticM (Option Expr) := do
  let a := t.getAppArgs
  let some o ← natVal? a[4]! | do trace[fsym] "field offset {a[4]!}: not a number"; return none
  let some (get, set, pf) ← encFieldOf? (← instantiateMVars a[0]!) (← instantiateMVars a[1]!)
      (← instantiateMVars a[2]!) (← instantiateMVars a[3]!) o
    | return none
  unless ← isDefEq a[5]! get <&&> isDefEq a[6]! set <&&> isDefEq (← inferType pf) t do return none
  return some pf

/-- The pointer `o` bytes past `q`, as generated code and specifications write it: `q` itself,
or `p.add k` with the offsets added (`q = p.add c`), so that it unifies with the parts' own. -/
def ptrAt (q : Expr) (o : Nat) : MetaM Expr := do
  if o == 0 then return q
  let q' := q.consumeMData
  if q'.isAppOfArity ``Zig.Ptr.add 2 then
    if let some c ← getIntValue? (q'.getArg! 1) then
      if 0 ≤ c then return mkApp2 (mkConst ``Zig.Ptr.add) (q'.getArg! 0) (toExpr (c + o))
  return mkApp2 (mkConst ``Zig.Ptr.add) q (toExpr (o : Int))

/-- The list literal of a struct's parts and its elements: the list as it is, or a record's
(`ps.parts (toFields v)`) written out by its fields' equations (`partsStep?`), each part's value
reduced to the field (`(toFields v).2.1` to `v.f₁`). -/
partial def partsList? (e : Expr) : MetaM (Option (Expr × List Expr)) := do
  if let some (_, xs) := e.listLit? then return some (e, xs)
  let some xs ← go e | return none
  let elemTy := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Nat)
    (mkApp (mkConst ``Array [0]) (mkConst ``Zig.Byte))
  return some (← mkListLit elemTy xs, xs)
where
  go (e : Expr) : MetaM (Option (List Expr)) := do
    let e := e.consumeMData.headBeta
    if let some e' ← partsStep? e then return ← go e'
    if let some (_, xs) := e.listLit? then return some xs
    unless e.isAppOfArity ``List.cons 3 do return none
    let some rest ← go (e.getArg! 2) | return none
    let x := e.getArg! 1
    unless x.isAppOfArity ``Prod.mk 4 do return none
    let cs := x.getArg! 3
    let cs ← if cs.isAppOfArity ``Zig.Enc.encode 3 then
        pure (mkAppN cs.getAppFn (cs.getAppArgs.set! 2 (← whnfR (cs.getArg! 2))))
      else pure cs
    return some (mkAppN x.getAppFn (x.getAppArgs.set! 3 cs) :: rest)

/-- A struct value's encoding `Enc.fields N [(o, cs), …]`: `N`, the list, and each part's
offset, bytes and element (a record's parts written out, `partsList?`). -/
def encParts? (T w : Expr) : MetaM (Option (Nat × Expr × Array (Nat × Expr × Expr))) := do
  let some inst ← trySynth? (mkApp (mkConst ``Zig.Enc) T)
    | return none
  let some e ← unfoldProjInst? (mkApp3 (mkConst ``Zig.Enc.encode) T inst w) | return none
  let e := e.headBeta.consumeMData
  unless e.isAppOfArity ``Zig.Enc.fields 2 do return none
  let some N ← natVal? (e.getArg! 0) | return none
  let some (lst, xs) ← partsList? (e.getArg! 1) | return none
  let mut out := #[]
  for x in xs do
    unless x.isAppOfArity ``Prod.mk 4 do return none
    let some o ← natVal? (x.getArg! 2) | return none
    out := out.push (o, x.getArg! 3, x)
  return some (N, lst, out)

mutual
/-- `∀ u : U, (Enc.encode u).size = n`: by `LawfulEnc`, or for a struct from its layout. -/
partial def encSize? (U : Expr) (fuel : Nat) : MetaM (Option (Nat × Expr)) := do
  let some n ← natVal? (← mkAppOptM ``Zig.Enc.size #[U, none]) | return none
  withLocalDeclD `u U fun u => do
    let ty ← mkEq (← mkAppM ``Array.size #[← mkAppOptM ``Zig.Enc.encode #[U, none, u]]) (mkNatLit n)
    if (← (try some <$> synthInstance (← mkAppOptM ``LawfulEnc #[U, none])
        catch _ => pure none)).isSome then
      let pf ← mkAppOptM ``LawfulEnc.size_encode #[U, none, none, u]
      return some (n, ← mkLambdaFVars #[u] (← mkExpectedTypeHint pf ty))
    if fuel == 0 then outOfFuel; return none
    let some (N, lst, parts) ← encParts? U u | return none
    unless N == n do return none
    let some (hok, _) ← layoutProof N lst parts (fuel - 1) | return none
    let pf ← mkAppM ``Zig.fields_size #[hok]
    unless ← isDefEq (← inferType pf) ty do return none
    return some (n, ← mkLambdaFVars #[u] (← mkExpectedTypeHint pf ty))

/-- `LayoutOk N (partSizes parts) = true` for the parts of an encoding, with each part's size
and its proof `cs.size = n`. -/
partial def layoutProof (N : Nat) (lst : Expr) (parts : Array (Nat × Expr × Expr)) (fuel : Nat) :
    MetaM (Option (Expr × Array (Nat × Expr))) := do
  let mut sizes := #[]
  for (_, cs, _) in parts do
    unless cs.isAppOfArity ``Zig.Enc.encode 3 do return none
    let some (n, szf) ← encSize? (cs.getArg! 0) fuel | return none
    let sz := (mkApp szf (cs.getArg! 2)).headBeta
    let szT ← mkEq (← mkAppM ``Array.size #[cs]) (mkNatLit n)
    unless ← isDefEq (← inferType sz) szT do return none
    sizes := sizes.push (n, ← mkExpectedTypeHint sz szT)
  let nat := mkConst ``Nat
  let pairTy := mkApp2 (mkConst ``Prod [0, 0]) nat nat
  let consF := mkApp (mkConst ``List.cons [0]) pairTy
  let mut L := mkApp (mkConst ``List.nil [0]) pairTy
  let mut hmap ← mkEqRefl L
  for j' in [0:parts.size] do
    let j := parts.size - 1 - j'
    let mk := mkApp3 (mkConst ``Prod.mk [0, 0]) nat nat (mkNatLit parts[j]!.1)
    hmap ← mkCongr (← mkCongrArg consF (← mkCongrArg mk sizes[j]!.2)) hmap
    L := mkApp2 consF (mkApp mk (mkNatLit sizes[j]!.1)) L
  let hmapT ← mkEq (← mkAppM ``Zig.partSizes #[lst]) L
  unless ← isDefEq (← inferType hmap) hmapT do return none
  let lay := mkApp2 (mkConst ``Zig.LayoutOk) (mkNatLit N) L
  unless ← isDefEq lay (mkConst ``Bool.true) do return none
  let ok ← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true)) (← mkEq lay (mkConst ``Bool.true))
  return some (← mkAppM ``Zig.layoutOk_of_eq #[← mkExpectedTypeHint hmap hmapT, ok], sizes)
end

/-- `(Enc.fields N parts).extract o (o + n) = cs` for the part `j` (offset `o`, bytes `cs` of size
`n`) of an encoding of fields whose layout is `hok` with the parts' `sizes` (`layoutProof`;
`fields_extract_sz`). -/
def partExtract (N : Nat) (parts : Array (Nat × Expr × Expr)) (hok : Expr)
    (sizes : Array (Nat × Expr)) (j : Nat) : MetaM Expr := do
  let elemTy := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Nat)
    (mkApp (mkConst ``Array [0]) (mkConst ``Zig.Byte))
  let (o, cs, x) := parts[j]!
  let pre ← mkListLit elemTy (parts[:j].toArray.map (·.2.2)).toList
  let post ← mkListLit elemTy (parts[j+1:].toArray.map (·.2.2)).toList
  let whole ← mkAppM ``HAppend.hAppend #[pre, ← mkAppM ``List.cons #[x, post]]
  let hokT ← mkEq (mkApp2 (mkConst ``Zig.LayoutOk) (mkNatLit N)
    (← mkAppM ``Zig.partSizes #[whole])) (mkConst ``Bool.true)
  mkAppOptM ``Zig.fields_extract_sz #[mkNatLit N, mkNatLit o, mkNatLit sizes[j]!.1, cs,
    pre, post, ← mkExpectedTypeHint hok hokT, sizes[j]!.2]

/-! ## Packed layouts (`PackedLayout`, ledger #packed-roundtrip)

A packed type's bits read back (`LawfulPacked`, `ZigLean/PackedLayout.lean`): `lawfulPackedOf?`
derives it for the types the translator generates, from their `Packed` instances: an exhaustive
enum by its tags (`EnumTags`: the instance reads the bits through the enum's `ofInt?`), a packed
struct by its layout (`PackedLayout`: each field `Packed.get` of the bits at its offset in the
instance's `ofBits`) with lawful fields, again derived, and a type whose bits are its value (a
non-exhaustive enum) by definition. Each direction of the law is derived on its own
(`LawfulPackedBits`, `LawfulPackedVal`; `LawfulPacked` is both): a packed union has the bits
direction only (`PackedU.bitsOf_intBytes`), a struct has each direction all its fields have
(`PackedLayout.lawfulBits`/`lawfulVal`), and an array or vector has each direction its lanes have
(the generic instances, over the lane's law derived first). Any other type gets none.
`packedRoundTrip` (bits direction) rewrites `Packed.toBits (Packed.ofBits b)` to `b` in the
arithmetic normal form, before the instance is unfolded into the fields' shifted bits that
`omega` cannot read; `packedValRoundTrip`/`packedValidToBits` use the value direction. -/

/-- Run `x` in `MetaM` (a simproc of the arithmetic normal form), without error recovery. -/
def runTacticM {α : Type} (x : TacticM α) : MetaM α :=
  (x { elaborator := .anonymous, recover := false } |>.run' { goals := [] }).run'

/-- `ty` is the law of a packed type or one of its two directions, `C T n inst`
(`lawfulPackedOf?`). -/
def isPackedLaw (ty : Expr) : Bool :=
  ty.getAppNumArgs == 3 &&
    #[``LawfulPacked, ``LawfulPackedBits, ``LawfulPackedVal].contains ty.getAppFn.constName

/-- The operands of `x₀ ||| x₁ ||| …` (`|||` associates to the left). -/
partial def orOperands (e : Expr) : Array Expr :=
  match_expr e with
  | HOr.hOr _ _ _ _ a b => (orOperands a).push b
  | _ => #[e]

-- the steps name their hypotheses across tactics
set_option hygiene false in
/-- An instance of `ty = C T n inst`, `C` the law (`LawfulPacked`) or one of its directions
(`LawfulPackedBits`, `LawfulPackedVal`): synthesized, or derived from `T`'s `Packed` instance
(above); cached per run. -/
partial def lawfulPackedOf? (ty : Expr) (fuel : Nat := 4) : TacticM (Option Expr) := do
  let ty ← instantiateMVars ty
  unless isPackedLaw ty do return none
  -- (an instance in the context first: a generic client's `[LawfulPacked T n]` of a local `T`)
  if let some i ← trySynth? ty then return some i
  if ty.hasExprMVar || ty.hasFVar then return none
  if fuel == 0 then outOfFuel; return none
  cachedSearch (·.lawful) ty do
    let s ← saveState
    -- (no error recovery: a step that does not elaborate fails, logging nothing)
    let r ← withReader ({ · with recover := false }) do
      try
        if cls == ``LawfulPacked then
          if let some e ← enum? then pure (some e)
          else if let some e ← lanes? then pure (some e)
          else if let some e ← struct? then pure (some e)
          else byDefn?
        -- a direction: of the law where the type has both (one derivation, cached, for both
        -- directions), else on its own (a packed union's bits, a struct of such fields)
        else if let some e ← lawfulPackedOf? (mkApp3 (mkConst ``LawfulPacked) T n inst) fuel then
          pure <| some (mkAppN (mkConst (if cls == ``LawfulPackedBits then ``LawfulPacked.bits
            else ``LawfulPacked.val)) #[T, n, inst, e])
        else if let some e ← lanes? then pure (some e)
        else if let some e ← struct? then pure (some e)
        else union?
      catch ex => do
        trace[fsym] "LawfulPacked of {ty.getArg! 0}: {ex.toMessageData}"; pure none
    -- (closed: it is cached for the whole run)
    let r ← match r with
      | some pf => do
        let pf ← instantiateMVars pf
        pure (if pf.hasExprMVar || pf.hasFVar || pf.hasSyntheticSorry then none else some pf)
      | none => pure none
    if r.isNone then s.restore
    return r
where
  cls := ty.getAppFn.constName
  T := ty.getArg! 0
  n := ty.getArg! 1
  inst := ty.getArg! 2
  bits := mkApp (mkConst ``BitVec) n
  /-- A packed union (its bytes): the bits direction, `ofBits` writing the bits as the integer's
  bytes and `toBits` reading them back (`PackedU.bitsOf_intBytes`). -/
  union? : TacticM (Option Expr) := do
    unless cls == ``LawfulPackedBits do return none
    let g ← mkFreshExprSyntheticOpaqueMVar ty
    unless ← closeWith g.mvarId!
        (← `(tactic| exact ⟨fun b _ => Zig.PackedU.bitsOf_intBytes b (by decide)⟩)) do
      return none
    return some g
  /-- An array or vector of lanes (`Vector α k`, `Vec α k`): the generic instance of the
  direction, over the lane's law of it, derived first (an enum's or a struct's is no instance). -/
  lanes? : TacticM (Option Expr) := do
    let T' ← whnfR T
    unless T'.isAppOfArity ``Vector 2 || T'.isAppOfArity ``Zig.Vec 2 do return none
    let α := T'.getArg! 0
    let w ← mkFreshExprMVar (mkConst ``Nat)
    let some iα ← trySynth? (mkApp2 (mkConst ``Packed) α w) | return none
    let some hα ← lawfulPackedOf? (mkApp3 (mkConst cls) α (← instantiateMVars w) iα) (fuel - 1)
      | return none
    -- (the lane's law a local instance)
    withLocalDeclD `h (← inferType hα) fun h => do
      let some i ← trySynth? ty | return none
      return some ((← mkLambdaFVars #[h] i).beta #[hα])
  /-- A fact of every value of a field's type `U` (its bits' validity, its determined bits): by
  definition, or an array's (`lanes`) or a vector's (`vec`) from its lanes', in any depth. -/
  laneFact (lanes vec : Name) (U : Expr) : TacticM Term := do
    let U ← whnfR U
    let of (l : Name) : TacticM Term := do
      `($(mkIdent l) (fun _ => $(← laneFact lanes vec (U.getArg! 0))) _)
    if U.isAppOfArity ``Vector 2 then of lanes
    else if U.isAppOfArity ``Zig.Vec 2 then of vec
    else `(rfl)
  goal (m : Expr) : MetaM MVarId := do
    m.mvarId!.replaceTargetDefEq (← Core.betaReduce (← instantiateMVars (← m.mvarId!.getType)))
  /-- The instance's `ofBits b`, unfolded. -/
  ofBits (b : Expr) : MetaM (Option Expr) := do
    let some ob ← unfoldProjInst? (mkApp4 (mkConst ``Packed.ofBits) T n inst b) | return none
    return some (← whnfR ob.headBeta)
  /-- A type whose bits are its value (a non-exhaustive enum). -/
  byDefn? : TacticM (Option Expr) := do
    let g ← mkFreshExprSyntheticOpaqueMVar (mkApp3 (mkConst ``LawfulPacked) T n inst)
    unless ← closeWith g.mvarId! (← `(tactic| exact ⟨fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩)) do
      return none
    return some g
  /-- An exhaustive enum: `ofBits b = (ofInt? (val signed b)).getD default`. -/
  enum? : TacticM (Option Expr) := do
    let .const tn _ := (← whnfR T).getAppFn | return none
    unless ← isEnumType tn do return none
    let some (sgn, ofInt) ← withLocalDeclD `b bits fun b => do
        let some ob ← ofBits b | return none
        let_expr Option.getD _ o _ := ob | return none
        let_expr Zig.val _ sgn b' := o.appArg! | return none
        unless b' == b && !o.appFn!.containsFVar b.fvarId! do return none
        return some (sgn, o.appFn!)
      | return none
    let .const _ _ := ofInt.getAppFn | return none
    let inh ← synthInstance (mkApp (mkConst ``Inhabited [1]) T)
    let mk := mkAppN (mkConst ``EnumTags.mk) #[T, n, inst, inh, sgn, ofInt]
    let (ms, _, _) ← forallMetaTelescope (← inferType mk)
    unless ms.size == 4 do return none
    unless ← closeWith (← goal ms[0]!) (← `(tactic| exact fun _ => rfl)) do return none
    unless ← closeWith (← goal ms[1]!) (← `(tactic| exact fun _ => rfl)) do return none
    -- each value's tag: a lookup in the tag tree, logarithmic in the number of values
    unless ← closeWith (← goal ms[2]!) (← `(tactic| intro v; cases v <;> rfl)) do return none
    -- a tag read as a value: `ofInt?` is a lookup in a tag tree (`Zig.TagTree.find?`), and
    -- whatever a tree finds has that tag once every node is checked (one evaluation); the tag
    -- function given, `fun w => val signed (toBits w)`
    let tagFn ← withLocalDeclD `w T fun w => do
      mkLambdaFVars #[w] (← mkAppM ``Zig.val #[sgn, ← mkAppOptM ``Packed.toBits
        #[T, n, inst, w]])
    let lem ← Term.exprToSyntax (← mkAppOptM ``Zig.TagTree.find?_tag #[T, tagFn])
    unless ← closeSeq (← goal ms[3]!) #[← `(tactic| intro _ _ h),
        ← `(tactic| refine $lem ?_ h), ← `(tactic| decide)] do return none
    return some (← mkAppM ``EnumTags.lawful #[mkAppN mk ms])
  /-- A packed struct: each field `Packed.get` of the bits at its offset. -/
  struct? : TacticM (Option Expr) := do
    let env ← getEnv
    let .const sn _ := (← whnfR T).getAppFn | return none
    unless isStructure env sn do return none
    let fns := getStructureFields env sn
    let ctor := getStructureCtor env sn
    -- each field's type, width, representation and offset
    let some sh ← withLocalDeclD `b bits fun b => do
        let some ob ← ofBits b | return none
        unless ob.isAppOfArity ctor.name (ctor.numParams + fns.size) do return none
        let mut sh : Array (Expr × Expr × Expr × Nat) := #[]
        for r in ob.getAppArgs[ctor.numParams:] do
          let_expr Packed.get U w _ iU host o := r | return none
          unless host == b do return none
          let some off ← natVal? o | return none
          sh := sh.push (U, w, iU, off)
        return some sh
      | return none
    let pfield := mkConst ``PField
    let fields ← withLocalDeclD `v T fun v => do
      let xs ← (fns.zip sh).mapM fun (f, (U, w, iU, off)) => do
        return mkAppN (mkConst ``PField.mk) #[U, w, iU, mkNatLit off, ← mkProjection v f]
      mkLambdaFVars #[v] (← mkListLit pfield xs.toList)
    let slots ← mkListLit (mkConst ``PSlot) (sh.toList.map fun (U, w, iU, off) =>
      mkAppN (mkConst ``PSlot.mk) #[U, w, iU, mkNatLit off])
    let mk := mkAppN (mkConst ``PackedLayout.mk) #[T, n, inst, fields, slots]
    let (ms, _, _) ← forallMetaTelescope (← inferType mk)
    unless ms.size == 7 do return none
    -- `PAll` of a fact for each field
    let all (xs : Array Term) : TacticM Term := do
      if xs.isEmpty then return ← `(trivial)
      `(⟨$(xs.push (← `(trivial))),*⟩)
    let each ← all (Array.replicate sh.size (← `(rfl)))
    -- each field's validity and determined bits, where every value of its type has them
    let valids ← sh.mapM fun (U, _) =>
      laneFact ``Zig.Packed.valid_lanes_of ``Zig.Packed.valid_vec_of U
    let fulls ← sh.mapM fun (U, _) =>
      laneFact ``Zig.Packed.mask_lanes_of ``Zig.Packed.mask_vec_of U
    -- the fields whose bits the instance's `mask` writes as all ones (in a struct with a float
    -- or packed-union field, the fields without one), in the fields' order
    let noOnes := Array.replicate sh.size false
    let ones ← withLocalDeclD `v T fun v => do
      let some mv ← unfoldProjInst? (mkApp4 (mkConst ``Packed.mask) T n inst v) | return noOnes
      let xs := orOperands mv.headBeta
      unless xs.size == sh.size do return noOnes
      return xs.map fun x => Id.run do
        let_expr HShiftLeft.hShiftLeft _ _ _ _ m _ := x | false
        let_expr BitVec.setWidth _ _ a := m | false
        a.isAppOf ``BitVec.allOnes
    let onesLit : Array Term := ones.map fun b => quote b
    let fullOrMask ← all (← (ones.zip fulls).mapM fun (b, h) =>
      if b then `(Or.inr $h) else `(Or.inl rfl))
    let steps : Array (String × Syntax) := #[
      ("slots", ← `(tactic| exact fun _ => rfl)),
      ("tiles", ← `(tactic| exact rfl)),
      ("toBits", ← `(tactic| exact fun _ => rfl)),
      ("ofBits", ← `(tactic| exact fun _ => $each)),
      -- valid: every field's (no enum field), or the instance's conjunction of the enum
      -- fields', the others' (an array's by its lanes') holding for all bits
      ("valid", ← `(tactic| first
        | exact fun _ => ⟨fun _ => $(← all valids), fun _ => rfl⟩
        | (intro b; simp only [Zig.PAll, Zig.PField.Valid, Zig.Packed.valid, Zig.Packed.validAt,
            Vector.all_eq_true, implies_true, Bool.and_eq_true, and_true, true_and, and_assoc]))),
      -- mask: every bit determined, or the instance's fields' masks at their offsets, all ones
      -- for the fields `ones`
      ("mask", ← `(tactic| first
        | exact fun _ _ => $(← all fulls)
        | exact Zig.PackedLayout.mask_full_of [$onesLit,*] (fun _ => rfl) (fun _ => rfl)
            (fun _ => rfl) (fun _ => $fullOrMask))),
      ("ext", ← `(tactic| (intro v v' h; cases v; cases v'; first | rfl | (simp only
        [List.cons.injEq, Zig.PField.mk.injEq, heq_eq_eq, true_and, and_true] at h; simp only [h]))))]
    for (m, (what, tac)) in ms.zip steps do
      unless ← closeWith (← goal m) tac do
        trace[fsym] "LawfulPacked of {T}: {what} not proved"; return none
    -- the fields' types lawful in the direction asked for
    let (fieldLaw, layoutLaw) :=
      if cls == ``LawfulPackedBits then (``PField.LawfulBits, ``PackedLayout.lawfulBits)
      else if cls == ``LawfulPackedVal then (``PField.LawfulVal, ``PackedLayout.lawfulVal)
      else (``PField.Lawful, ``PackedLayout.lawful)
    let mut ls : Array Expr := #[]
    for (U, w, iU, _) in sh do
      let some l ← lawfulPackedOf? (mkApp3 (mkConst cls) U w iU) (fuel - 1)
        | trace[fsym] "{cls} of {T}: {U} not lawful"; return none
      ls := ls.push l
    let hl? ← withLocalDeclD `v T fun v => do
      let some (_, xs) := (← whnfR (mkApp fields v)).listLit? | return none
      let P := mkConst fieldLaw
      let allT (ys : List Expr) : MetaM Expr := do
        return mkApp3 (mkConst ``PAll) pfield P (← mkListLit pfield ys)
      let mut acc ← mkExpectedTypeHint (mkConst ``True.intro) (← allT [])
      for i' in [0:xs.length] do
        let i := xs.length - 1 - i'
        let tl := xs.drop (i + 1)
        acc ← mkExpectedTypeHint (mkApp4 (mkConst ``And.intro) (mkApp P xs[i]!) (← allT tl) ls[i]! acc)
          (← allT (xs[i]! :: tl))
      return some (← mkLambdaFVars #[v] acc)
    let some hl := hl? | return none
    return some (← mkAppM layoutLaw #[mkAppN mk ms, hl])

open Simp in
/-- A fact `x = y` of the round trip's conditions (the bits' validity, a value's determined bits):
by definition (a type without an exhaustive enum, without a float field), by a hypothesis, or by
the discharger. The unknowns of `x` are not assigned. -/
def packedFact? (x y : Expr) : SimpM (Option Expr) := do
  let t ← mkEq x y
  if ← withNewMCtxDepth (withDefault (isDefEq x y)) then
    return some (← mkExpectedTypeHint (← mkEqRefl y) t)
  if let some d ← (← getLCtx).findDeclM? fun d => do
      return if !d.isImplementationDetail && (← withNewMCtxDepth (isDefEq d.type t)) then
        some d.toExpr else none then
    return some d
  (← getMethods).discharge? t

/-- A type's law of class `cls` (a direction, `LawfulPackedBits`/`LawfulPackedVal`;
`lawfulPackedOf?`), in the arithmetic normal form. -/
def lawfulPackedIn? (cls : Name) (T n inst : Expr) : MetaM (Option Expr) :=
  withDefault <| runTacticM (lawfulPackedOf? (mkApp3 (mkConst cls) T n inst))

open Simp in
/-- Valid bits of a lawful type read back: `Packed.toBits (Packed.ofBits b : T)` is `b`
(`lawfulPackedOf?`), before the instance is unfolded; the bits' validity by `packedFact?`. -/
simproc ↓ [fsym_arith] packedRoundTrip (Packed.toBits (Packed.ofBits _)) := fun e => do
  let_expr Packed.toBits T n inst x := e | return .continue
  let_expr Packed.ofBits T' n' inst' b := x | return .continue
  unless T == T' && n == n' && inst == inst' do return .continue
  let some hl ← lawfulPackedIn? ``LawfulPackedBits T n inst | return .continue
  let some hv ← packedFact? (mkApp4 (mkConst ``Packed.valid) T n inst b) (mkConst ``Bool.true)
    | return .continue
  return .done { expr := b, proof? := some (mkAppN (mkConst ``Packed.toBits_ofBits_of)
    #[T, n, inst, hl, b, hv]) }

open Simp in
/-- For `f (Packed.toBits v)` (`f` = `Packed.ofBits`, `Packed.valid` of the same instance) of a
lawful type with every bit of `v` determined: the arguments `T, n, inst, LawfulPackedVal, v,
mask v = allOnes` of `Packed.ofBits_toBits_of`/`Packed.valid_toBits_of` (the determined bits by
`packedFact?`). -/
def lawfulFullArgs? (e : Expr) : SimpM (Option (Array Expr)) := do
  let #[T, n, inst, x] := e.getAppArgs | return none
  let_expr Packed.toBits T' n' inst' v := x | return none
  unless T == T' && n == n' && inst == inst' do return none
  let some hl ← lawfulPackedIn? ``LawfulPackedVal T n inst | return none
  let some hm ← packedFact? (mkApp4 (mkConst ``Packed.mask) T n inst v)
      (mkApp (mkConst ``BitVec.allOnes) n) | return none
  return some #[T, n, inst, hl, v, hm]

open Simp in
/-- A value of a lawful type with every bit determined read back: `Packed.ofBits (Packed.toBits v)`
is `v` (`lawfulPackedOf?`), before the instance is unfolded (`lawfulFullArgs?`). -/
simproc ↓ [fsym_arith] packedValRoundTrip (Packed.ofBits (Packed.toBits _)) := fun e => do
  unless e.isAppOfArity ``Packed.ofBits 4 do return .continue
  let some a ← lawfulFullArgs? e | return .continue
  return .done { expr := a[4]!, proof? := some (mkAppN (mkConst ``Packed.ofBits_toBits_of) a) }

open Simp in
/-- The bits of a value of a lawful type with every bit determined are valid:
`Packed.valid (Packed.toBits v)` is `true` (`lawfulPackedOf?`, `lawfulFullArgs?`). -/
simproc ↓ [fsym_arith] packedValidToBits (Packed.valid _ (Packed.toBits _)) := fun e => do
  unless e.isAppOfArity ``Packed.valid 4 do return .continue
  let some a ← lawfulFullArgs? e | return .continue
  return .done { expr := mkConst ``Bool.true, proof? := some (mkAppN (mkConst ``Packed.valid_toBits_of) a) }

/-! ## Struct layouts (`StructLayout`, ledger #78, #79)

A struct that decodes its fields one after the other (`structFields?`) has a layout
(`Struct.lean`): its fields in address order with the padding between them, each field at its
type's alignment. `structLayoutOf?` builds it and proves its `get` and `of_pieces` with the steps
of the decoding (`result_bind_eq_pure`, `result_bind_of_pure`), as `encFieldDirect` does.
`lawfulEncOf?` proves a struct's `LawfulEnc` from its layout (`StructLayout.lawfulEnc`) when its
encoding writes each field's encoding at the field's offset (`encParts?`, `fields_extract_sz`)
and each field's type is lawful (an instance, or a struct again). A struct that the translator
registers (`Enc.record`) has its law from its fields' dictionaries without the layout, so also
with a storage-wrapped field (`Enc.record_lawful`). Any other type (a packed struct, a union) gets
no layout, nor does a storage-wrapped field or one of size zero, and the rules that need it do not
apply. -/

-- the steps name their hypotheses across tactics
set_option hygiene false in
/-- The layout of the struct type `T`: the `StructLayout T` term and its pieces in address order
(offset, size, alignment, and the field's index among `structFields?` for a field, none for a
gap); cached per run. -/
def structLayoutOf? (T : Expr) : TacticM (Option (Expr × Array (Nat × Nat × Nat × Option Nat))) := do
  let T ← instantiateMVars T
  if T.hasExprMVar || T.hasFVar then return none
  cachedSearch (·.layouts) T do
    let s ← saveState
    try go catch ex => do
      trace[fsym] "layout of {T}: {ex.toMessageData}"; s.restore; pure none
where go : TacticM (Option (Expr × Array (Nat × Nat × Nat × Option Nat))) := do
  let some fs ← structFields? T | return none
  let inst ← synthInstance (mkApp (mkConst ``Zig.Enc) T)
  let some N ← natVal? (mkApp2 (mkConst ``Zig.Enc.size) T inst) | return none
  -- the fields in address order, the padding between them
  let order := (Array.range fs.size).qsort fun i j => fs[i]!.lo < fs[j]!.lo
  let mut pcs : Array (Nat × Nat × Nat × Option Nat) := #[]
  let mut cur := 0
  for j in order do
    let f := fs[j]!
    if f.lo < cur || f.hi ≤ f.lo then return none
    if cur < f.lo then pcs := pcs.push (cur, f.lo - cur, 1, none)
    let some al ← natVal? (← mkAppOptM ``Zig.Enc.align #[f.ty, none]) | return none
    pcs := pcs.push (f.lo, f.hi - f.lo, al, some j)
    cur := f.hi
  if N < cur then return none
  if cur < N then pcs := pcs.push (cur, N - cur, 1, none)
  let nat := mkConst ``Nat
  let spiece := mkConst ``Zig.SPiece
  let pieces ← withLocalDeclD `v T fun v => do
    let xs ← pcs.mapM fun (o, n, al, j?) => do
      match j? with
      | some j =>
        let f := fs[j]!
        let fi ← synthInstance (mkApp (mkConst ``Zig.Enc) f.ty)
        return mkApp (mkConst ``Zig.SPiece.field) (mkAppN (mkConst ``Zig.SField.mk)
          #[f.ty, fi, mkNatLit o, mkNatLit al, ← mkAppM f.proj #[v]])
      | none => return mkApp2 (mkConst ``Zig.SPiece.gap) (mkNatLit o) (mkNatLit n)
    mkLambdaFVars #[v] (← mkListLit spiece xs.toList)
  let triple (a b c : Nat) : MetaM Expr := do
    mkAppM ``Prod.mk #[mkNatLit a, ← mkAppM ``Prod.mk #[mkNatLit b, mkNatLit c]]
  let shape ← mkListLit (mkApp2 (mkConst ``Prod [0, 0]) nat (mkApp2 (mkConst ``Prod [0, 0]) nat nat))
    (← pcs.toList.mapM fun (o, n, al, _) => triple o n al)
  let mk := mkAppN (mkConst ``Zig.StructLayout.mk) #[T, inst, pieces, shape]
  let (ms, _, _) ← forallMetaTelescope (← inferType mk)
  unless ms.size == 4 do return none
  let (mEq, mTiles, mGet, mOf) := (ms[0]!.mvarId!, ms[1]!.mvarId!, ms[2]!.mvarId!, ms[3]!.mvarId!)
  -- (the goals with the pieces' function applied)
  let goal (m : MVarId) : MetaM MVarId := do
    normRecordGoal (← m.replaceTargetDefEq (← Core.betaReduce (← instantiateMVars (← m.getType))))
  let id (s : String) : Ident := mkIdent (.mkSimple s)
  unless ← closeWith (← goal mEq) (← `(tactic| exact fun _ => rfl)) do return none
  unless ← closeWith (← goal mTiles) (← `(tactic| decide)) do return none
  -- `get`: the decoding split into its fields, each piece's bytes from the field's
  let k := fs.size
  let mut getTacs : Array Syntax := #[← `(tactic| intro $(id "bs") $(id "v") $(id "hs") $(id "hd"))]
  for p in [0:k] do
    getTacs := getTacs.push (← `(tactic| obtain ⟨$(id s!"a{p}"), $(id s!"h{p}"), $(id "hd")⟩ :=
      Zig.result_bind_eq_pure $(id "hd")))
  getTacs := getTacs.push (← `(tactic| obtain rfl := Zig.Auto.result_pure_inj $(id "hd")))
  let mut parts : Array Term := #[]
  for (_, _, _, j?) in pcs do
    parts := parts.push (← match j? with
      | some j =>
        let hi := id s!"h{fs[j]!.pos}"
        if fs[j]!.full then `(Zig.Auto.decode_extract_full $(id "hs") (by decide) $hi)
        else `($hi:ident)
      | none => `(trivial))
  parts := parts.push (← `(trivial))
  getTacs := getTacs.push (← if pcs.isEmpty then `(tactic| trivial)
    else `(tactic| exact ⟨$parts,*⟩))
  unless ← closeSeq (← goal mGet) getTacs do
    trace[fsym] "layout of {T}: get not proved"; return none
  -- `of_pieces`: the struct of the pieces' fields, decoded in the decoding's order
  let mut ofTacs : Array Syntax := #[← `(tactic| intro $(id "bs") $(id "v") $(id "hs") $(id "hd"))]
  for i in [0:pcs.size] do
    ofTacs := ofTacs.push (← `(tactic| obtain ⟨$(id s!"d{i}"), $(id "hd")⟩ := $(id "hd")))
  for p in [0:k] do
    let some i := pcs.findIdx? fun (_, _, _, j?) => j?.any (fs[·]!.pos == p) | return none
    let di := id s!"d{i}"
    let j := (pcs[i]!.2.2.2).get!
    ofTacs := ofTacs.push (← if fs[j]!.full then
        `(tactic| refine Zig.Auto.result_bind_of_pure
          (Zig.decode_of_extract_all $(id "hs") $di) ?_)
      else `(tactic| refine Zig.Auto.result_bind_of_pure $di ?_))
  ofTacs := ofTacs.push (← `(tactic| rfl))
  unless ← closeSeq (← goal mOf) ofTacs do
    trace[fsym] "layout of {T}: of_pieces not proved"; return none
  -- (closed: it is cached for the whole run)
  let L ← instantiateMVars (mkAppN mk ms)
  if L.hasExprMVar || L.hasFVar then return none
  return some (L, pcs)

/-- The `LawfulEnc` of a type `U` stored as an integer (`tagEnc`, of any width, padding, byte order
and alignment cap) at its encoding `inst`, by `LawfulEnc.ofTag`: the integer's encoding and the
bits `toBits v` are read off `inst`'s `encode v := tagEnc.encode (toBits v)`, the decoding's
continuation by `rfl`, and the integer's law is an instance (`lawfulEnc_bitVec`,
`intEncExt_lawfulEnc`) or `intEncOf_lawful`, `intEncExt_lawful`. That the continuation reads each
value's bits back as the value, by the kind of type the translator emits:
* an exhaustive enum (an inductive of constructors without fields): each value's tag, by cases;
* a packed struct (its backing integer): the value direction of its packed law
  (`lawfulPackedOf?`), every bit determined by definition;
* a non-exhaustive enum (a structure of its bits): by definition.
Any other encoding gets none: bits read with another encoding than they are written with, bits
that name another value, a packed struct whose bits may be undetermined (a float's NaN, a union's
padding: `Packed.encodeOf`). -/
def bitsLawfulEnc? (U inst : Expr) : TacticM (Option Expr) := do
  let .const tn _ := (← whnfR U).getAppFn | return none
  let some (tagEnc, toBits) ← withLocalDeclD `v U fun v => do
      let some e ← unfoldProjInst? (mkApp3 (mkConst ``Zig.Enc.encode) U inst v) | return none
      let e := e.headBeta.consumeMData
      unless e.isAppOfArity ``Zig.Enc.encode 3 && !(e.getArg! 1).containsFVar v.fvarId! do
        return none
      unless (← whnfR (e.getArg! 0)).isAppOfArity ``BitVec 1 do return none
      return some (e.getArg! 1, ← mkLambdaFVars #[v] (e.getArg! 2))
    | return none
  let s ← saveState
  let fn ← mkAppOptM ``Zig.LawfulEnc.ofTag #[U, none, tagEnc]
  let (ms, _, _) ← forallMetaTelescope (← inferType fn)
  let #[htag, i, tb, k, hsize, henc, hdec, hk] := ms | return none
  let ok ← isDefEq i inst <&&> isDefEq tb toBits <&&>
    closeWith hdec.mvarId! (← `(tactic| exact fun _ => rfl)) <&&>
    closeWith henc.mvarId! (← `(tactic| exact fun _ => rfl)) <&&>
    closeWith hsize.mvarId! (← `(tactic| exact rfl)) <&&>
    closeWith htag.mvarId! (← `(tactic| first
      | exact inferInstance
      | exact Zig.intEncOf_lawful _ _ _
      | exact Zig.intEncExt_lawful _ _ _ _)) <&&>
    readsBack tn k hk.mvarId!
  let pf ← instantiateMVars (mkAppN fn ms)
  unless ok && !pf.hasExprMVar do
    trace[fsym] "LawfulEnc of {U}: its encoding is not a lawful integer's that names each value"
    s.restore; return none
  return some pf
where
  /-- `∀ v, k (toBits v) = pure v` for the decoding's continuation `k`, by `U`'s kind. -/
  readsBack (tn : Name) (k : Expr) (g : MVarId) : TacticM Bool := do
    -- (each value's `rfl` is a lookup in the tag tree of `ofInt?`, logarithmic in the number of
    -- values)
    if ← isEnumType tn then return ← closeWith g (← `(tactic| (intro v; cases v <;> rfl)))
    let k ← etaExpand (← instantiateMVars k)
    let r := k.bindingBody!.headBeta
    if r.isAppOfArity ``Packed.ofBits? 4 then
      let (T, n, inst) := (r.getArg! 0, r.getArg! 1, r.getArg! 2)
      let some h ← lawfulPackedOf? (mkApp3 (mkConst ``LawfulPackedVal) T n inst) | return false
      let lem ← Term.exprToSyntax (mkAppN (mkConst ``Packed.ofBits?_toBits_of) #[T, n, inst, h])
      return ← closeWith g (← `(tactic| exact fun _ => $lem rfl))
    closeWith g (← `(tactic| exact fun _ => rfl))

/-- The arguments of the dictionary former `c` (of arity `n`: `Enc.record`, `Enc.tagged`) that the
dictionary `inst` is by definition. -/
partial def dictArgs? (c : Name) (n : Nat) (inst : Expr) : MetaM (Option (Array Expr)) := do
  let inst := inst.consumeMData.headBeta
  if inst.isAppOfArity c n then return some inst.getAppArgs
  let some e ← withDefault (unfoldDefinition? inst) | return none
  dictArgs? c n e

/-- The struct type, size, field tuples and parts of a record dictionary. -/
def recordArgs? (inst : Expr) : MetaM (Option (Array Expr)) := dictArgs? ``Zig.Enc.record 7 inst

/-- An instance of `ty = LawfulEnc U inst`: synthesized, for a type stored as an integer (an enum,
a packed struct) from the integer's (`bitsLawfulEnc?`), for a record dictionary from its fields'
dictionaries (`Enc.record_lawful`), whichever they are (up to Zig 0.16 a `bool` field has
`boolEncLoose`, not its type's registered one), or for a struct whose `Enc` is written out from its
layout (`lawfulEncOf?` above); cached per run. -/
partial def lawfulEncOf? (ty : Expr) (fuel : Nat := 4) : TacticM (Option Expr) := do
  let ty ← instantiateMVars ty
  if let some i ← trySynth? ty then return some i
  unless ty.isAppOfArity ``LawfulEnc 2 do return none
  if ty.hasExprMVar || ty.hasFVar then return none
  if fuel == 0 then outOfFuel; return none
  cachedSearch (·.lawful) ty do
    let s ← saveState
    try
      if let some i ← bitsLawfulEnc? (ty.getArg! 0) (ty.getArg! 1) then return some i
      if let some args ← recordArgs? (ty.getArg! 1) then return ← record args
      go (ty.getArg! 0)
    catch ex => do
      trace[fsym] "LawfulEnc of {ty.getArg! 0}: {ex.toMessageData}"; s.restore; pure none
where
  /-- `Enc.record_lawful` at a record's arguments. -/
  record (args : Array Expr) : TacticM (Option Expr) := do
    let some hl ← partsLawful? args[6]! | return none
    let (ms, _, _) ← forallMetaTelescope
      (← inferType (mkAppN (mkConst ``Zig.Enc.record_lawful) (args.push hl)))
    let #[hok, hof] := ms | return none
    unless ← closeWith hok.mvarId! (← `(tactic| decide)) do return none
    unless ← closeWith hof.mvarId! (← `(tactic| exact fun _ => rfl)) do return none
    let pf ← instantiateMVars (mkAppN (mkConst ``Zig.Enc.record_lawful) (args ++ #[hl, hok, hof]))
    if pf.hasExprMVar then return none
    return some pf
  /-- `ps.Lawful` from the law of each field's dictionary. -/
  partsLawful? (ps : Expr) : TacticM (Option Expr) := do
    let ps := ps.consumeMData
    let law (α enc : Expr) : TacticM (Option Expr) := do
      let enc := if enc.isAppOfArity ``inferInstance 2 then enc.appArg! else enc
      lawfulEncOf? (mkApp2 (mkConst ``LawfulEnc) α enc) (fuel - 1)
    let pf? ← match ps.getAppFn.constName?, ps.getAppArgs with
      | some ``Zig.Enc.Parts.last, #[α, _, enc] => law α enc
      | some ``Zig.Enc.Parts.cons, #[α, _, _, enc, rest] => do
        let some h ← law α enc | return none
        let some hs ← partsLawful? rest | return none
        some <$> mkAppM ``And.intro #[h, hs]
      | _, _ => return none
    let some pf := pf? | return none
    return some (← mkExpectedTypeHint pf (← mkAppM ``Zig.Enc.Parts.Lawful #[ps]))
  go (U : Expr) : TacticM (Option Expr) := do
  let some (L, pcs) ← structLayoutOf? U | return none
  let some fs ← structFields? U | return none
  let inst ← synthInstance (mkApp (mkConst ``Zig.Enc) U)
  let encode (v : Expr) := mkApp3 (mkConst ``Zig.Enc.encode) U inst v
  let size := mkApp2 (mkConst ``Zig.Enc.size) U inst
  let some (N, szf) ← encSize? U 4 | return none
  let hsize ← withLocalDeclD `v U fun v => do
    let ty ← mkEq (← mkAppM ``Array.size #[encode v]) size
    let pf := (mkApp szf v).headBeta
    unless ← isDefEq (← inferType pf) ty do throwError "fsym: size"
    mkLambdaFVars #[v] (← mkExpectedTypeHint pf ty)
  let spiece := mkConst ``Zig.SPiece
  let piecesF ← mkAppM ``Zig.StructLayout.pieces #[L]
  let henc ← withLocalDeclD `v U fun v => do
    let bs := encode v
    let some (N', lst, parts) ← encParts? U v | throwError "fsym: not an encoding of fields"
    unless N' == N do throwError "fsym: size"
    let some (hok, sizes) ← layoutProof N lst parts 4 | throwError "fsym: no layout"
    let some (_, xs) := (← reduceProjs (mkApp piecesF v)).listLit? | throwError "fsym: pieces"
    let xs := xs.toArray
    let encd (x : Expr) := mkApp2 (mkConst ``Zig.SPiece.Encd) bs x
    let mut proofs : Array Expr := #[]
    for i in [0:pcs.size] do
      let (o, _, _, j?) := pcs[i]!
      let some j := j? | proofs := proofs.push (← mkExpectedTypeHint (mkConst ``True.intro) (encd xs[i]!)); continue
      let f := fs[j]!
      let some k := parts.findIdx? (·.1 == o) | throwError "fsym: no part at {o}"
      let (_, cs, _) := parts[k]!
      unless cs.isAppOfArity ``Zig.Enc.encode 3 do throwError "fsym: a part not an encoding"
      unless ← isDefEq (cs.getArg! 0) f.ty <&&> isDefEq (cs.getArg! 2) (← mkAppM f.proj #[v]) do
        throwError "fsym: the part at {o} is not the field's"
      let e ← partExtract N parts hok sizes k
      let some hl ← lawfulEncOf? (← mkAppOptM ``LawfulEnc #[f.ty, none]) (fuel - 1)
        | throwError "fsym: {f.ty} not lawful"
      let pf ← mkAppM ``And.intro #[e, hl]
      unless ← isDefEq (← inferType pf) (encd xs[i]!) do throwError "fsym: piece {i}"
      proofs := proofs.push (← mkExpectedTypeHint pf (encd xs[i]!))
    -- `All (SPiece.Encd bs) xs` from the last piece
    let P := mkApp (mkConst ``Zig.SPiece.Encd) bs
    let allT (ys : List Expr) : MetaM Expr := do
      return mkApp3 (mkConst ``Zig.All) spiece P (← mkListLit spiece ys)
    let mut acc ← mkExpectedTypeHint (mkConst ``True.intro) (← allT [])
    for i' in [0:xs.size] do
      let i := xs.size - 1 - i'
      let tl := xs.toList.drop (i + 1)
      acc ← mkExpectedTypeHint (mkApp4 (mkConst ``And.intro) (encd xs[i]!) (← allT tl) proofs[i]! acc)
        (← allT (xs[i]! :: tl))
    let ty := mkApp3 (mkConst ``Zig.All) spiece P (mkApp piecesF v)
    mkLambdaFVars #[v] (← mkExpectedTypeHint acc ty)
  -- (closed: it is cached for the whole run)
  let pf ← instantiateMVars (← mkAppM ``Zig.StructLayout.lawfulEnc #[L, hsize, henc])
  if pf.hasExprMVar || pf.hasFVar then return none
  unless ← isDefEq (← inferType pf) ty do return none
  return some pf

/-! ## Tagged unions (`UnionPayload`, `Decodes`, `Enc.ReadsBack`; `Tagged.lean`, ledger
#layout-types-case, #stored-union-payload)

A side goal about the bytes of a tagged union, `UnionPayload σ U o s ?x` (a payload read; `s` the
value in the state), `Decodes σ bs v` (written tag and payload bytes; `v` the value a
postcondition names) or `Enc.ReadsBack enc d v` (the value `v` read back from its encoding), is
proved by the library law (`UnionPayload.tagged`, `Decodes.tagged_tag_payload`,
`Decodes.tagged_payload_tag`, `Enc.ReadsBack.tagged`) at the value's arm `c y` (`armOf?`: a
constructor with one field; `Enc.ReadsBack.tagged_void` at any other value: a field without a
payload). The law's obligations are closed in order: its conclusion is the goal, which fixes the
payload's dictionary of a read; its instance is the union's, which is `Enc.tagged` (`rfl`, fixing the
layout and the arms); the arm's parts and decoding (`rfl`, fixing the payload's dictionaries of a
value read back); each tag's decoding names its tag (cases over the tag); the constructor is
injective; the offsets (`decide`); the tag's and the payload's `LawfulEnc` (`lawfulEncOf?`). The size
of the bytes written over and a payload's own `Enc.ReadsBack` are side goals of the walk. Any other
value or encoding gives none: the rules do not apply. -/

/-- The arm `(c, y)` of a value `s = c y`: a constructor with one field (a union's payload). -/
def armOf? (s : Expr) : MetaM (Option (Expr × Expr)) := do
  let s ← whnfR (← instantiateMVars s)
  let .const cn _ := s.getAppFn | return none
  let some (.ctorInfo ci) := (← getEnv).find? cn | return none
  unless ci.numFields == 1 && s.getAppNumArgs == ci.numParams + 1 do return none
  return some (s.appFn!, s.appArg!)

/-- Close `∀ xs, l = r` by `rfl`: the unification of the sides, which may fix unknowns of the goal. -/
def closeRfl (g : MVarId) : MetaM Bool := g.withContext do
  forallTelescope (← instantiateMVars (← g.getType)) fun xs t => do
    let some (_, l, r) := t.eq? | return false
    unless ← isDefEq l r do return false
    g.assign (← mkLambdaFVars xs (← mkExpectedTypeHint (← mkEqRefl l) (← instantiateMVars t)))
    return true

/-- The tagged-union law `lem` (`Tagged.lean`) proving the side goal `t` at the arm `c y`, or at the
value `v` without one (`given`: the law's arguments by name): the proof and the goals it leaves
(the size of the bytes written over, the payload read back), or `none`. -/
def taggedLaw? (lem : Name) (given : List (Name × Expr)) (t : Expr) :
    TacticM (Option (Expr × List MVarId)) := do
  let s ← saveState
  let r ← try go catch ex => do trace[fsym] "tagged union law {lem}: {ex.toMessageData}"; pure none
  if r.isNone then s.restore
  return r
where go : TacticM (Option (Expr × List MVarId)) := do
  let f ← mkConstWithFreshMVarLevels lem
  let fty ← inferType f
  let names ← forallTelescopeReducing fty fun xs _ => xs.mapM (·.fvarId!.getUserName)
  let (ms, bis, concl) ← forallMetaTelescopeReducing fty
  let arg (n : Name) : Option Expr := (names.findIdx? (· == n)).map (ms[·]!)
  let some mi := arg `hinst | return none
  for (n, e) in given do
    let some m := arg n | return none
    -- (the type first: a constructor's payload type and union)
    unless ← isDefEq (← inferType m) (← inferType e) <&&> isDefEq m e do return none
  -- a law about a stored value states the dictionaries: the goal's (a payload read at its declared
  -- error set, whose type has another registered one)
  unless t.isAppOfArity ``Zig.Decodes 4 do
    unless ← isDefEq concl t do return none
  -- else the registered instances (the union's, the payload's)
  for i in [0:ms.size] do
    if bis[i]!.isInstImplicit && !(← ms[i]!.mvarId!.isAssigned) then
      let some inst ← trySynth? (← instantiateMVars (← inferType ms[i]!)) | return none
      unless ← isDefEq ms[i]! inst do return none
  let some (_, inst, tagged) := (← instantiateMVars (← inferType mi)).eq? | return none
  unless ← isDefEq inst tagged do
    trace[fsym] "tagged union law: {inst} is not `Enc.tagged`"; return none
  mi.mvarId!.assign (← mkEqRefl inst)
  unless ← isDefEq concl t do
    trace[fsym] "tagged union law {lem}: {← instantiateMVars concl} is not {t}"; return none
  let mut left := []
  for i in [0:ms.size] do
    let m := ms[i]!.mvarId!
    if ← m.isAssigned then continue
    if names[i]! == `hs || names[i]! == `hy then left := m :: left; continue
    let ty ← instantiateMVars (← m.getType)
    -- (the payload's offset and dictionaries: fixed by the obligations about the arms)
    unless ← isProp ty do continue
    let ok ← match names[i]! with
      | `henc | `hparts | `hdec => closeRfl m
      | `hresp => closeWith m (← `(tactic| (intro t bs v h; cases t <;>
          first
          | exact Zig.arm_tag_bind h (fun _ => rfl)
          | exact Zig.arm_tag_pure h rfl
          | exact Zig.arm_tag_throw h)))
      | `hinj => do
        -- (the constructor's injectivity theorem, `C.inj`)
        let some cn := (given.lookup `c).bind (·.getAppFn.constName?) | pure false
        closeWith m (← `(tactic| exact fun _ h => $(mkIdent (cn ++ `inj)) h))
      | `hfit | `htfit | `hapart => closeWith m (← `(tactic| decide))
      | `hlt | `hlu => do
        -- (the tag's dictionary as the `Enc.tagged` argument writes it, `inferInstance`, unfolded)
        let ty' ← if ty.isAppOfArity ``LawfulEnc 2 then
          pure (mkApp2 (mkConst ``LawfulEnc) (ty.getArg! 0) (← whnfR (ty.getArg! 1))) else pure ty
        let some pf ← lawfulEncOf? ty' | pure false
        isDefEq ms[i]! pf
      | _ => pure false
    unless ok do
      trace[fsym] "tagged union law {lem}: {names[i]!} not proved: {ty}"; return none
  if ← ms.anyM fun m => do return !(← isProp (← inferType m)) && !(← m.mvarId!.isAssigned) then
    trace[fsym] "tagged union law {lem}: undetermined"; return none
  let pf ← instantiateMVars (mkAppN f ms)
  if pf.hasSyntheticSorry then return none
  return some (pf, left)

/-- Prove a side goal `UnionPayload σ U o s ?x`, `Decodes σ bs v` or `Enc.ReadsBack enc d v` about a
tagged union's bytes (the payload or the value assigned): the proof and the goals it leaves. -/
def taggedGoal (t : Expr) : TacticM (Option (Expr × List MVarId)) := do
  let t ← instantiateMVars t
  let arm? (v : Expr) : TacticM (Option (List (Name × Expr))) := do
    return (← armOf? v).map fun (c, y) => [(`c, c), (`y, y)]
  if t.isAppOfArity ``Zig.UnionPayload 7 then
    let some a ← arm? (t.getArg! 5) | return none
    taggedLaw? ``Zig.UnionPayload.tagged a t
  else if t.isAppOfArity ``Zig.Enc.ReadsBack 4 then
    let v := t.getArg! 3
    if let some a ← arm? v then taggedLaw? ``Zig.Enc.ReadsBack.tagged a t
    else taggedLaw? ``Zig.Enc.ReadsBack.tagged_void [(`v, v)] t
  else
    let some a ← arm? (t.getArg! 3) | return none
    if let some r ← taggedLaw? ``Zig.Decodes.tagged_tag_payload a t then return some r
    taggedLaw? ``Zig.Decodes.tagged_payload_tag a t

/-- The unassigned instance arguments of a lemma (`LawfulEnc U`, a class of propositions too)
by synthesis, where it succeeds; a struct's `LawfulEnc` from its layout (`lawfulEncOf?`), a packed
type's `LawfulPacked` (`lawfulPackedOf?`). -/
def synthInstArgs (args : Array Expr) : TacticM Unit := do
  for a in args do
    -- (also one unified with an instance that is unknown itself: a wanted atom's, `viewAtoms`)
    unless (← instantiateMVars a).isMVar do continue
    let ty ← instantiateMVars (← inferType a)
    if (← isClass? ty).isSome then
      if ty.isAppOfArity ``LawfulEnc 2 then
        if let some inst ← lawfulEncOf? ty then discard <| isDefEq a inst
      else if isPackedLaw ty then
        if let some inst ← lawfulPackedOf? ty then discard <| isDefEq a inst
      else if let some inst ← trySynth? ty then
        discard <| isDefEq a inst

/-- The instance arguments of a lemma that its unified command determines (no unknowns in their
types) and that have no instance (`Packed Ptr 64` of the packed load rule for a pointer load):
the rule does not apply, before its precondition is planned (ledger #rule-instances-first). -/
def instArgsMissing (args : Array Expr) : TacticM Bool := do
  for a in args do
    if ← a.mvarId!.isAssigned then continue
    let ty ← instantiateMVars (← inferType a)
    if ty.hasExprMVar || ty.isAppOf ``LawfulEnc || isPackedLaw ty then continue
    if (← isClass? ty).isSome then
      match ← trySynth? ty with
      | some inst => unless ← isDefEq a inst do return true
      | none => return true
  return false

/-- The provider kind of a goal `K … P …`: a constant `K` with a lemma `K.of_within`
(`AutoRules.lean` §Providers over the whole precondition). -/
def providerKind? (t : Expr) : MetaM (Option Name) := do
  let .const k _ := t.getAppFn | return none
  return if (← getEnv).contains (k ++ `of_within) then some k else none

/-- The position of a provider goal's assertion `P`: its last argument of type `FAssn` (the
last argument for `AddrOf b A P`, the first for `OwnsPtr P p n`, before the command for
`ThreadLocal P c`). -/
def assnIdx (t : Expr) : MetaM Nat := do
  let args := t.getAppArgs
  let mut i := args.size
  while i > 0 do
    i := i - 1
    if ← withReducible (isDefEq (← inferType args[i]!) (mkConst ``Zig.FAssn)) then return i
  return args.size - 1

/-- The commands among a provider goal's arguments: the positions of the kind's parameters of
type `MemM _`. By the kind's signature, not the argument's own type: a command unfolded through
its monad (`bind`'s instance, a `fun s => …`) has the type of a function. -/
def cmdArgs (t : Expr) : MetaM (Array Nat) := do
  let mut ty ← inferType t.getAppFn
  let mut out := #[]
  for a in t.getAppArgs, i in [0:t.getAppNumArgs] do
    let .forallE _ d b _ ← whnf ty | break
    if (← whnfR d).isAppOf ``StateT then out := out.push i
    ty := b.instantiate1 a
  return out

/-- A provider goal with each command that is not an application of a constant as written (a
`let`, an applied `fun`: a definition unfolded by the provider search) in weak head normal form,
no definition unfolded: the same goal by definition, with the command's head to read
(`cmdHeads`), to unify and to unfold. -/
def normCmds (t : Expr) : MetaM Expr := do
  let t ← instantiateMVars t
  let mut args := t.getAppArgs
  for i in ← cmdArgs t do
    unless args[i]!.getAppFn.isConst do args := args.set! i (← whnfCore args[i]!)
  return mkAppN t.getAppFn args

/-- The heads of a provider goal's commands (`cmdArgs`; the goal from `normCmds`), by position:
the head constant, `.anonymous` for a command without one (a variable applied, a `fun`); an
unknown command has no entry. A provider lemma about another command does not apply
(`providerLemmas`). -/
def cmdHeads (t : Expr) : MetaM (Array (Nat × Name)) := do
  let mut out := #[]
  for i in ← cmdArgs t do
    let hd := (t.getArg! i).getAppFn
    unless hd.isMVar do out := out.push (i, hd.constName?.getD .anonymous)
  return out

/-- The provider lemmas (`@[fsym_provider]`) of the kind `k`, for a goal whose assertion is
argument `ip` and whose commands have the heads `cmds`: those about an atom (the conclusion's
assertion is an application; with its `headKey`), and those about the whole precondition (a
variable). A lemma about a command with a head constant is one for the goals whose command has
that head: it is not unified with another command, nor with one without a head constant (at
default transparency that unfolds the lemma's command). -/
def providerLemmas (k : Name) (ip : Nat) (cmds : Array (Nat × Name)) :
    MetaM (Array (Name × Name) × Array Name) := do
  let mut atomL := #[]
  let mut wholeL := #[]
  for n in fsymProviderExt.getState (← getEnv) do
    let body := (← getConstInfo n).type.getForallBody
    unless body.isAppOf k do continue
    let bargs := body.getAppArgs
    let some a := bargs[ip]? | continue
    -- a command of another head
    if cmds.any (fun (i, c) => match (bargs[i]?.map (·.getAppFn) : Option Expr) with
        | some (Expr.const c' _) => c' != c
        | _ => false) then continue
    if a.isBVar then wholeL := wholeL.push n else atomL := atomL.push (n, headKey a)
  return (atomL, wholeL)

/-- The depth of nested provider goals (a provider whose hypotheses are providers). -/
def providerDepth : Nat := 6

/-- Candidates for a provider goal `t` (a `Within X P`, or a provider kind `K … P`): each assigns
`t`'s unknowns and returns a proof with the goals it leaves (hypotheses of the lemma used). -/
def providerCands (t : Expr) (depth : Nat) : TacticM (Array (TacticM (Expr × List MVarId))) := do
  let t ← instantiateMVars t
  if t.isAppOfArity ``Within 2 then
    return (← withinCands t.appFn!.appArg! t.appArg!).map fun (c : MetaM Expr) => return (← c, [])
  let some k ← providerKind? t | return #[]
  -- (the candidates prove the goal with its commands in normal form: the same goal by definition)
  let t ← normCmds t
  let ip ← assnIdx t
  let targs := t.getAppArgs
  let P := targs[ip]!
  let (atomL, wholeL) ← providerLemmas k ip (← cmdHeads t)
  -- the lemma `n` with its conclusion unified with `concl`, and its hypotheses as goals
  let lemmaGoals (n : Name) (concl : Expr) (atom? : Option Expr := none) :
      TacticM (Expr × List MVarId) := do
    let f ← mkConstWithFreshMVarLevels n
    let (args, _, c) ← forallMetaTelescope (← inferType f)
    -- an atom lemma's atom first, up to instances: a pattern such as a region of `Enc.encode ?v`
    -- does not unfold the encoding against other bytes
    if let some part := atom? then
      unless ← withReducibleAndInstances (isDefEq c.getAppArgs[ip]! part) do
        throwError "fsym: {n} does not apply"
    unless ← isDefEq c concl do throwError "fsym: {n} does not apply"
    synthInstArgs args
    let gs ← args.filterM fun a => do
      if ← a.mvarId!.isAssigned then return false
      isProp (← inferType a)
    return (mkAppN f args, gs.toList.map (·.mvarId!))
  let mut out := #[]
  for (part, k') in ← withinParts P do
    for (n, key) in atomL do
      unless key == .anonymous || key == headKey part do continue
      out := out.push do
        let (h, gs) ← lemmaGoals n (mkAppN t.getAppFn (targs.set! ip part)) part
        let pf ← mkAppM (k ++ `of_within) #[h, ← k' (← mkAppM ``Within.refl #[part])]
        unless ← isDefEq t (← inferType pf) do throwError "fsym: provider mismatch"
        return (pf, gs)
  if depth < providerDepth then
    for n in wholeL do
      out := out.push (lemmaGoals n t)
    -- a command with no locality lemma of its own (a check `if … then pure () else throw …`):
    -- local if its definition, unfolded once, is (`ThreadLocal.ite`, `pure`, `throw`, …)
    if k == ``ThreadLocal then
      let c := targs[ip + 1]!
      let hd := c.getAppFn.constName?
      let own ← (wholeL ++ atomL.map (·.1)).anyM fun n => do
        let body := (← getConstInfo n).type.getForallBody
        return body.getAppArgs[ip + 1]?.bind (·.getAppFn.constName?) == hd
      if hd.isSome && !own then
        if let some r ← unfold1Eq? c then
          out := out.push do
            -- (`unfold1Eq?`'s proof at the command's position)
            let rt ← congrAt (fun z => mkAppN t.getAppFn (targs.set! (ip + 1) z)) c r
            let g ← mkFreshExprSyntheticOpaqueMVar rt.expr
            return (← mprResult t rt g, [g.mvarId!])
  return out

/-- A rule's side goals left that show it does not apply (ledger #42): an instance that is not
synthesized (`LawfulEnc T` of a type without one: no case split proves it), or a goal without
unknowns whose negation the facts prove (a region rule whose extent is past the region's size).
Such a rule is taken only if no other way applies (a store piece by piece, `storeSplitRule?`,
first; after a split on the side condition its negative case is refuted by the split's fact), and
such a candidate of a provider only if every other one is refuted too (`solveSides`). -/
def refutedSide (left : List MVarId) : TacticM Bool :=
  left.anyM fun m => m.withContext do
    let φ ← instantiateMVars (← m.getType)
    if (← isClass? φ).isSome then
      return (← observing? (synthInstance φ)).isNone
    if φ.hasExprMVar || φ.hasSyntheticSorry then return false
    let hn ← mkFreshExprMVar (mkNot φ)
    let s ← saveState
    let restoreArith ← (← caches).saveArith (← (← caches).recBoundary.get).isSome
    try arith hn.mvarId! (quick := true)
    finally
      s.restore
      restoreArith

-- `readsStruct`'s steps name their hypotheses across tactics
set_option hygiene false in
/-- Solve the side goals of a rule, in order; providers backtrack over their candidates, and the
goals a candidate leaves (depth above 0) are solved before the rest: all of them, or the
candidate fails. Returns the arithmetic goals of the rule left unproved, or `none` if a block,
provider or nested goal fails. If no candidate proves them all, the goals left are those of the
first candidate that the facts do not refute (`refutedSide`), else of the first one (ledger
#refuted-provider-candidate-first). A provider's hypotheses (ledger #75: a sequential rule's
locality, `ThreadLocal`, from a provider that needs the rule's own undecided case):
* one with unknowns that a later provider goal of the same lemma fixes (a block's offset before
  the `BlockIs` that finds the block) is solved after that goal, not guessed by arithmetic;
* one that is not proved but is one of the rule's own goals left unproved before it
  (`undecided`: the same proposition, with no unknowns) is that goal; it stays undecided, so the
  walk splits on it (`walk`, "split on the side condition") and each case retries the rule with
  the fact. -/
partial def solveSides (gs : List MVarId) : TacticM (Option (List MVarId)) :=
  go (gs.map (·, 0))
where
  go (gs : List (MVarId × Nat)) (undecided : List MVarId := []) :
      TacticM (Option (List MVarId)) :=
  match gs with
  | [] => return some []
  | (g, depth) :: rest => do
    let go' (gs : List (MVarId × Nat)) := go gs undecided
    if ← g.isAssigned then return ← go' rest
    let t ← instantiateMVars (← g.getType)
    -- a provider under a hypothesis (a branch of `ThreadLocal.ite`): introduced
    if t.isForall then
      if (← forallTelescope t fun _ b => providerKind? b).isSome then
        let (_, g') ← g.intro1
        return ← go' ((g', depth) :: rest)
    if t.isAppOfArity ``Within 2 || (← providerKind? t).isSome then
      let mut partials : Array (Tactic.SavedState × List MVarId) := #[]
      -- a struct's bytes from its fields' (`readsStruct`), after the parts that hold them whole
      let structCand : Array (TacticM (Expr × List MVarId)) :=
        if t.isAppOfArity ``Zig.ReadsAt 4 then #[do
          let some pf ← g.withContext (readsStruct t depth) | throwError "fsym: no fields read"
          return (pf, [])]
        -- (the bytes of a struct that several parts own: joined at a part's start, `ownsJoin`)
        else if t.isAppOfArity ``Zig.OwnsPtr 3 then #[do
          let some pf ← g.withContext (ownsJoin t depth) | throwError "fsym: no parts own it"
          return (pf, [])]
        else #[]
      for cand in (← g.withContext (providerCands t depth)) ++ structCand do
        let s ← saveState
        try
          let (pf, sub) ← g.withContext cand
          g.assign pf
          match ← go' (sub.map (·, depth + 1) ++ rest) with
          | some [] => return some []
          | some left => partials := partials.push (← saveState, left)
          | none => pure ()
        catch ex => trace[fsym] "provider candidate: {ex.toMessageData}"
        s.restore
      -- (only a choice between several costs the probes)
      let open? ← if partials.size < 2 then pure none else partials.findM? fun (s, left) => do
        s.restore
        return !(← refutedSide left)
      let some (s, left) := open? <|> partials[0]? | return none
      s.restore
      return some left
    else if isBlockEq t then
      let some pf ← g.withContext (solveBlock t) | return none
      g.assign pf
      go' rest
    else if t.isAppOfArity ``Zig.EncField 7 then
      let some pf ← g.withContext (encFieldGoal t) | return none
      g.assign pf
      go' rest
    else if t.isAppOfArity ``Zig.UnionPayload 7 || t.isAppOfArity ``Zig.Decodes 4 then
      let some (pf, left) ← g.withContext (taggedGoal t) | return none
      g.assign pf
      go' (left.map (·, depth) ++ rest)
    else if ← g.withContext (readsBackStep g t) then
      go' rest
    else
      -- (a hypothesis with unknowns that a later provider goal of the same lemma fixes: after it)
      if depth > 0 && t.hasExprMVar then
        let ms := (t.collectMVars {}).result
        let sibs := (rest.takeWhile (·.2 == depth)).toArray
        if let some i ← sibs.findIdxM? fun (r, _) => do
            let rt ← instantiateMVars (← r.getType)
            unless rt.hasExprMVar do return false
            unless rt.isAppOfArity ``Within 2 || (← providerKind? rt).isSome do return false
            return (rt.collectMVars {}).result.any ms.contains then
          return ← go' (rest.take (i + 1) ++ (g, depth) :: rest.drop (i + 1))
      -- (an instance is synthesized, never searched by the arithmetic solver)
      let isInst := (← g.withContext (isClass? t)).isSome
      let ok ← if isInst then
          (do
            let some i ← g.withContext (if t.isAppOfArity ``LawfulEnc 2 then
                lawfulEncOf? t else observing? (synthInstance t)) | pure false
            g.assign i; pure true)
        -- A determined rule premise may stay undecided while another rule applies.
        -- Bound only omega's exponential case split here. Keep normalization,
        -- congruence and the full search for committed goals.
        else arith g (speculative := depth == 0 && !t.hasExprMVar)
      if ok then return ← go' rest
      if depth > 0 then
        -- (both without unknowns: the match fixes none of the rule's)
        let some u ← (if t.hasExprMVar then pure none else undecided.findM? fun u => do
            let ut ← instantiateMVars (← u.getType)
            pure !ut.hasExprMVar <&&> withReducibleAndInstances (isDefEq t ut))
          | do trace[fsym] "provider hypothesis failed: {t}"; return none
        g.assign (.mvar u)
        return ← go' rest
      let some left ← go rest (g :: undecided) | return none
      -- a hypothesis whose unknowns a later one fixed (`?x < n` before `?x = e`, ledger
      -- #arith-word-ne-cons-length): once more by the arithmetic, now without them, as a probe
      -- (a goal the facts do not decide, which the walk then splits on, costs no second full run)
      if !isInst && t.hasExprMVar && !(← g.isAssigned) &&
          !(← instantiateMVars (← g.getType)).hasExprMVar then
        if ← arith g (quick := true) then return some left
      return some (g :: left)
  /-- A value read back from its encoding, `Enc.ReadsBack enc d v` (the fields of a struct,
  `Enc.Parts.ReadsBack`; a load from the bytes it was written over, `decode_written`), by the shape
  of the dictionary `d`: a tagged union at its arm (`taggedGoal`), else the pure lemmas
  (`Mem/ReadsBack.lean`), whose premises are side goals here (a payload's `LawfulEnc` from its
  layout, a payload that is a tagged union). A premise of the same kind is about a part of `d`, so
  the search ends without a bound of its own. -/
  readsBackStep (g : MVarId) (t : Expr) : TacticM Bool := do
    let union := t.isAppOfArity ``Zig.Enc.ReadsBack 4
    let written := t.eq?.bind fun (_, l, r) => do
      guard (l.isAppOfArity ``Zig.Enc.decode 3 && r.isAppOfArity ``Pure.pure 4)
      let bs := l.getArg! 2
      guard (bs.isAppOfArity ``Array.extract 4)
      guard ((bs.getArg! 1).isAppOfArity ``Zig.writeBytes 3)
      let .app enc v := ((bs.getArg! 1).getArg! 2).consumeMData | none
      return (l.getArg! 0, l.getArg! 1, (bs.getArg! 1).getArg! 0, enc, v)
    unless union || written.isSome || t.isAppOfArity ``Zig.Enc.Parts.ReadsBack 4 do return false
    if t.hasExprMVar && written.isNone then return false
    let close (cand : TacticM (Option (Expr × List MVarId))) : TacticM Bool := do
      let s ← saveState
      let restoreArith ← (← caches).saveArith
      try
        if let some (pf, left) ← cand then
          if let some [] ← solveSides left then
            let pf ← instantiateMVars pf
            unless pf.hasExprMVar do g.assign pf; return true
      catch ex => trace[fsym] "read back: {ex.toMessageData}"
      s.restore
      restoreArith
      return false
    if let some (T, d, bs, enc, v) := written then
      unless ← isDefEq (← inferType v) T do return false
      return ← close do
        let h ← mkFreshExprSyntheticOpaqueMVar (← mkAppOptM ``Zig.Enc.ReadsBack #[T, enc, d, v])
        let hk ← mkFreshExprSyntheticOpaqueMVar
          (← mkAppM ``LE.le #[← mkAppOptM ``Zig.Enc.size #[T, d], ← mkAppM ``Array.size #[bs]])
        let pf ← mkAppM ``Zig.Enc.ReadsBack.decode_written #[h, hk]
        unless ← isDefEq (← inferType pf) t do return none
        return some (pf, [h.mvarId!, hk.mvarId!])
    if union then
      if (← dictArgs? ``Zig.Enc.tagged 8 (t.getArg! 2)).isSome then
        if ← close (taggedGoal t) then return true
    let some names := (fsymRuleExt.getState (← getEnv)).pures.find? (headKey t) | return false
    for n in names.reverse do
      let lemma? : TacticM (Option (Expr × List MVarId)) := do
        let r ← mkConstWithFreshMVarLevels n
        let (args, _, concl) ← forallMetaTelescope (← inferType r)
        unless ← withReducibleAndInstances (isDefEq concl t) do return none
        synthInstArgs args
        let left ← args.filterM fun a => do
          if ← a.mvarId!.isAssigned then return false
          isProp (← inferType a)
        return some (mkAppN r args, left.toList.map (·.mvarId!))
      if ← close lemma? then return true
    return false
  /-- The bytes of a struct, `ReadsAt q n (fun bs => Enc.decode bs = pure ?v) P` for a struct
  that decodes its fields one after the other (`structFields?`): each field's bytes (a provider
  goal again, so a field is read from the part that owns it, or from its own fields), the
  struct's in bounds from its first field and a bound of the block (`ReadsAt.base`), the fields'
  put in (`ReadsAt.field`), and the struct of the fields' values decoded from them
  (`ReadsAt.mono` with the struct's decoding, `result_bind_of_pure`). -/
  readsStruct (t : Expr) (depth : Nat) : TacticM (Option Expr) := do
    if depth + 1 ≥ providerDepth then return none
    let a := t.getAppArgs
    let (q, n, D, P) := (a[0]!, a[1]!, a[2]!, a[3]!)
    let .lam bn bty body _ := D.consumeMData | return none
    let some (_, lhs, rhs) := body.eq? | return none
    unless lhs.isAppOfArity ``Zig.Enc.decode 3 && rhs.isAppOfArity ``Pure.pure 4 do return none
    let T := lhs.getArg! 0
    let some fs ← structFields? T | return none
    let some N ← natVal? n | return none
    let some i0 := fs.findIdx? (·.lo == 0) | return none
    let Tw ← whnfR T
    let .const sn us := Tw.getAppFn | return none
    let ctor := getStructureCtor (← getEnv) sn
    let decodeIs (U v : Expr) : MetaM Expr := withLocalDeclD bn bty fun bs => do
      mkLambdaFVars #[bs] (← mkEq (← mkAppOptM ``Zig.Enc.decode #[U, none, bs])
        (mkAppN rhs.getAppFn #[rhs.getArg! 0, rhs.getArg! 1, U, v]))
    -- each field's bytes, and a bound of the block
    let mut vs := #[]
    let mut ptrs := #[]
    let mut goals := #[]
    for f in fs do
      let v ← mkFreshExprMVar f.ty
      let qf ← ptrAt q f.lo
      let g ← mkFreshExprMVar (mkAppN (mkConst ``Zig.ReadsAt)
        #[qf, mkNatLit (f.hi - f.lo), ← decodeIs f.ty v, P])
      vs := vs.push v; ptrs := ptrs.push qf; goals := goals.push g
    let some (b, hqb) ← blockOf q | return none
    let K ← mkFreshExprMVar (mkConst ``Nat)
    let gr ← mkFreshExprMVar (← mkAppM ``Zig.Reaches #[b, K, P])
    let qoff ← mkAppM ``Zig.Ptr.off #[q]
    let ga ← mkFreshExprMVar (← mkAppM ``LE.le
      #[← mkAppM ``HAdd.hAdd #[← mkAppM ``Int.toNat #[qoff], n], K])
    let some [] ← go ((goals.toList ++ [gr, ga]).map (·.mvarId!, depth + 1)) | return none
    let mut acc ← mkAppM ``Zig.ReadsAt.base
      #[← instantiateMVars goals[i0]!, hqb, ← instantiateMVars gr, ← instantiateMVars ga]
    for i in [0:fs.size] do
      let f := fs[i]!
      let qb ← mkAppM ``Zig.Ptr.block #[q]
      let qfb ← mkAppM ``Zig.Ptr.block #[ptrs[i]!]
      unless ← isDefEq qfb qb do return none
      let hb ← mkExpectedTypeHint (← mkEqRefl qb) (← mkEq qfb qb)
      let ho ← mkFreshExprMVar (← mkEq (← mkAppM ``Zig.Ptr.off #[ptrs[i]!]) (← mkAppM ``HAdd.hAdd
        #[qoff, ← mkAppOptM ``Nat.cast #[mkConst ``Int, none, mkNatLit f.lo]]))
      unless ← arith ho.mvarId! do return none
      let hk ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit (f.lo + (f.hi - f.lo)), n])
      acc ← mkAppM ``Zig.ReadsAt.field #[acc, ← instantiateMVars goals[i]!, hb,
        ← instantiateMVars ho, hk]
    -- the struct of the fields' values, from the struct's decoding
    let vals ← vs.mapM instantiateMVars
    let v := mkAppN (mkConst ctor.name us) (Tw.getAppArgs ++ vals)
    let Dacc := (← inferType acc).getArg! 2
    let hdT ← withLocalDeclD bn bty fun bs => do
      let hs ← mkEq (← mkAppM ``Array.size #[bs]) n
      mkForallFVars #[bs] (← mkArrow hs (← mkArrow (mkApp Dacc bs).headBeta
        (mkApp (← decodeIs T v) bs).headBeta))
    let hd ← mkFreshExprMVar hdT
    let id (s : String) : Ident := mkIdent (.mkSimple s)
    let mut tacs : Array Syntax := #[← `(tactic| intro $(id "bs") $(id "hs") $(id "h"))]
    for i' in [0:fs.size] do
      let i := fs.size - 1 - i'
      tacs := tacs.push (← `(tactic| obtain ⟨$(id s!"h{i}"), $(id "h")⟩ := $(id "h")))
    for p in [0:fs.size] do
      let some i := fs.findIdx? (·.pos == p) | return none
      let hi := id s!"h{i}"
      tacs := tacs.push (← if fs[i]!.full then
          `(tactic| refine Zig.Auto.result_bind_of_pure
            (Zig.decode_of_extract_all $(id "hs") $hi) ?_)
        else `(tactic| refine Zig.Auto.result_bind_of_pure $hi ?_))
    tacs := tacs.push (← `(tactic| rfl))
    unless ← closeSeq (← normRecordGoal hd.mvarId!) tacs do
      trace[fsym] "bytes of {T}: the decoding of the fields not proved"; return none
    let pf ← mkAppM ``Zig.ReadsAt.mono #[acc, ← instantiateMVars hd]
    unless ← isDefEq t (← inferType pf) do return none
    return some pf
  /-- The bytes of a range that several parts own, `OwnsPtr P q n` (a struct's load or store in a
  thread, `ThreadLocal.load`/`store`): split where a part of `P` starts inside the range (a
  pointer argument of an atom, `q`'s base plus a literal offset), each side a provider goal again
  (a part's own bytes, or split further), joined by `OwnsPtr.join_at`. -/
  ownsJoin (t : Expr) (depth : Nat) : TacticM (Option Expr) := do
    if depth + 1 ≥ providerDepth then return none
    let a := t.getAppArgs
    let (P, q, n) := (a[0]!, a[1]!, a[2]!)
    let some N ← natVal? n | return none
    let base (p : Expr) : MetaM (Expr × Int) := do
      let p ← instantiateMVars p.consumeMData
      if p.isAppOfArity ``Zig.Ptr.add 2 then
        if let some c ← getIntValue? (p.getArg! 1) then return (p.getArg! 0, c)
      return (p, 0)
    let (qb, qc) ← base q
    -- the offsets past `q` where a part starts
    let mut ks : Array Nat := #[]
    for x0 in atoms (← instantiateMVars P) do
      let x0 := if x0.isAppOfArity ``Zig.FAssn.up 1 then x0.appArg! else x0
      for x in x0.getAppArgs do
        unless (← whnfR (← inferType x)).isConstOf ``Zig.Ptr do continue
        let (pb, pc) ← base x
        unless pb == qb do continue
        let d := pc - qc
        if 0 < d && d < N && !ks.contains d.toNat then ks := ks.push d.toNat
    for k in ks.qsort (· < ·) do
      let s ← saveState
      let r ← ptrAt q k
      let g1 ← mkFreshExprMVar (mkApp3 (mkConst ``Zig.OwnsPtr) P q (mkNatLit k))
      let g2 ← mkFreshExprMVar (mkApp3 (mkConst ``Zig.OwnsPtr) P r (mkNatLit (N - k)))
      let qoff ← mkAppM ``Zig.Ptr.off #[q]
      let h0 ← mkFreshExprMVar (← mkAppM ``LE.le #[mkIntLit 0, qoff])
      let ho ← mkFreshExprMVar (← mkEq (← mkAppM ``Zig.Ptr.off #[r]) (← mkAppM ``HAdd.hAdd
        #[qoff, ← mkAppOptM ``Nat.cast #[mkConst ``Int, none, mkNatLit k]]))
      let qblk ← mkAppM ``Zig.Ptr.block #[q]
      let rblk ← mkAppM ``Zig.Ptr.block #[r]
      unless ← isDefEq rblk qblk do s.restore; continue
      let hb ← mkExpectedTypeHint (← mkEqRefl qblk) (← mkEq rblk qblk)
      let some [] ← go ([g1, g2, h0, ho].map (·.mvarId!, depth + 1)) | s.restore; continue
      let pf ← mkAppM ``Zig.OwnsPtr.join_at #[← instantiateMVars h0, ← instantiateMVars g1,
        hb, ← instantiateMVars ho, ← instantiateMVars g2]
      if ← isDefEq t (← inferType pf) then return some pf
      -- Only the closed size needs full conversion, never the symbolic resource.
      let n ← instantiateMVars n
      if n.hasExprMVar || n.hasFVar then s.restore; continue
      let nLit := mkNatLit N
      unless ← withTransparency .all (isDefEq n nLit) do s.restore; continue
      let hn ← mkExpectedTypeHint (← mkEqRefl n) (← mkEq n nLit)
      let eq ← mkCongrArg (mkApp2 (mkConst ``Zig.OwnsPtr) P q) hn
      let pf ← mkEqMPR eq pf
      unless ← isDefEq t (← inferType pf) do s.restore; continue
      return some pf
    return none

/-! ## Preconditions -/

/-- The inductive type `tn` if it has several constructors (a type to split by cases). -/
def caseInduct? (tn : Name) : MetaM (Option InductiveVal) := do
  let some (.inductInfo ii) := (← getEnv).find? tn | return none
  return if ii.ctors.length ≥ 2 then some ii else none

/-- The type `ty` as a recursive inductive type to split by cases, with its arguments: a ghost
list of a list family (not `Nat`, whose constructors are arithmetic). -/
def recCaseType? (ty : Expr) : MetaM (Option (InductiveVal × Array Expr)) := do
  let ty ← whnfD ty
  let .const tn _ := ty.getAppFn | return none
  if tn == ``Nat then return none
  let some ii ← caseInduct? tn | return none
  return if ii.isRec then some (ii, ty.getAppArgs) else none

/-- `e` is an application of a constructor of an inductive type with several constructors other
than `Bool` and `Nat` (an optional, an error union, an enumeration): `Bool` tests go through `if`,
and `Nat` constructors are arithmetic (literals, `n + 1`), which `fsym_arith` reads. -/
def isCaseCtorApp (e : Expr) : MetaM Bool := do
  let .const c _ := e.getAppFn | return false
  let some (.ctorInfo ci) := (← getEnv).find? c | return false
  if ci.induct == ``Bool || ci.induct == ``Nat then return false
  return (← caseInduct? ci.induct).isSome

/-- A value that a field's equation substitutes (`substCtor`): a constructor application of a type
with several constructors (`isCaseCtorApp`), or a closed term of a type that is not arithmetic
(`w.M = GMap.empty`: words and numbers stay facts of the arithmetic solver). -/
def isSubstValue (e : Expr) : MetaM Bool := do
  if ← isCaseCtorApp e then return true
  if e.hasFVar || e.hasMVar || e.isLit then return false
  let .const _ _ := e.getAppFn | return false
  let ty ← whnfR (← inferType e)
  if ty.isConstOf ``Nat || ty.isConstOf ``Int || ty.isConstOf ``Bool || ty.isAppOf ``BitVec || ty.isSort then
    return false
  return !(← isProp ty)

/-- A fact `o.isSome = true`, `¬o.isSome = true`, `o.isSome = false` (or the same of `isNone`):
the lemma that turns it into `o = none` or `∃ a, o = some a`, and `o`. -/
def optTest? (ty : Expr) : Option (Name × Expr) := do
  let (neg, e) := if ty.isAppOfArity ``Not 1 then (true, ty.appArg!) else (false, ty)
  let (_, l, r) ← e.eq?
  let isSome ← if l.isAppOfArity ``Option.isSome 2 then some true
    else if l.isAppOfArity ``Option.isNone 2 then some false else none
  let val ← if r.isConstOf ``Bool.true then some true
    else if r.isConstOf ``Bool.false then some false else none
  let lem ← match isSome, val, neg with
    | true, true, false => some ``opt_isSome_true
    | true, true, true => some ``opt_not_isSome
    | true, false, false => some ``opt_isSome_false
    | false, true, false => some ``opt_isNone_true
    | false, true, true => some ``opt_not_isNone
    | false, false, false => some ``opt_isNone_false
    | _, _, _ => none
  return (lem, l.appArg!)

/-- The Boolean `e` of a fact `e = true`, `e = false` or its negation; `true`: the literal is on the
left (a path's value, `true = e`, of a value that a join made a variable). -/
def boolTest? (ty : Expr) : Option (Expr × Bool) := do
  let isLit (e : Expr) : Bool := e.isConstOf ``Bool.true || e.isConstOf ``Bool.false
  let (t, l, r) ← (if ty.isAppOfArity ``Not 1 then ty.appArg! else ty).eq?
  guard (t.isConstOf ``Bool)
  if isLit r then return (l, false)
  guard (isLit l)
  return (r, true)

/-- A test (`boolTest?`) of a Boolean combination of `decide`s. -/
def isBoolTest (ty : Expr) : Bool :=
  (boolTest? ty).any fun (e, _) => [``Decidable.decide, ``not, ``and, ``or].any e.isAppOf

theorem decide_eq_false_eq {p : Prop} [Decidable p] : (decide p = false) = ¬p :=
  propext decide_eq_false_iff_not

theorem not_not_prop_eq {p : Prop} [Decidable p] : (¬¬p) = p := propext Decidable.not_not

/-- The simp context that turns a Boolean test (`isBoolTest`) into a proposition; once per run. Every
lemma is an equation: `addConst` makes an auxiliary lemma of the environment out of an `↔`, which the
`restore` of a failed attempt drops while the cache keeps the set (ledger #cached-set-lost-lemma). -/
def boolFactCtx : MetaM Simp.Context := do
  if let some c ← (← caches).boolCtx.get then return c
  let mut thms : SimpTheorems := {}
  for n in [``Bool.not_eq_true', ``Bool.not_eq_false', ``Bool.not_eq_true, ``Bool.not_eq_false,
      ``decide_eq_true_eq, ``decide_eq_false_eq, ``Bool.and_eq_true, ``Bool.or_eq_true,
      ``not_not_prop_eq] do
    thms ← thms.addConst n
  let c ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  (← caches).boolCtx.set (some c)
  return c

/-- `k` on each goal of `gs` under the substitutions of that goal's branch (`caches.branchSubsts`,
taken out; a goal without them starts from those at the call); the goals `k` leaves keep the
substitutions they were left with. -/
def eachBranch {α : Type} (gs : List α) (goal : α → MVarId) (k : α → TacticM (List MVarId)) :
    TacticM (List MVarId) := do
  let c ← caches
  let m0 ← c.substs.get
  gs.flatMapM fun a => do
    let m? ← c.branchSubsts.modifyGet fun b => (b.get? (goal a), b.erase (goal a))
    c.substs.set (m?.getD m0)
    let out ← k a
    let m ← c.substs.get
    c.branchSubsts.modify fun b => out.foldl (·.insertIfNew · m) b
    return out

/-- Substitute the local of the equation `h : l = r` (`substEq`) and record the substitution
(`caches.substs`): a caller's term that names an eliminated local takes its value
(`refreshUser`). `none` if `h` substitutes nothing (no local side, a `let`, a dependency). -/
def substRecorded (g : MVarId) (h : FVarId) (l r : Expr) : TacticM (Option MVarId) := do
  let some (fs, g') ← observing? (substEq g h) | return none
  let fs ← g'.withContext do
    let lhs := fs.apply l
    let rhs := fs.apply r
    let lctx ← getLCtx
    if hasFVarOutside lctx lhs || hasFVarOutside lctx rhs || lhs != rhs then return fs
    -- (after `substEq` both sides are the kept term: the equation's value is its `rfl`)
    pure { fs with map := fs.map.insert h (← mkEqRefl lhs) }
  (← caches).substs.modify fun m => fs.map.foldl (fun m k v => m.insert k v) m
  return some g'

/-- The local that a recorded substitution's value `e` renames its local to: a local, or a
replaced hypothesis's new local cast back to the old type (`replaceHyp`'s `Eq.mpr pf h'`). -/
partial def substLocal? (e : Expr) : Option FVarId :=
  match e.consumeMData with
  | .fvar f => some f
  | e => if e.isAppOfArity ``Eq.mpr 4 then substLocal? e.appArg! else none

/-- The local `f` of an earlier context in `g`'s: itself, or the local a substitution
reintroduced it as (a fact reverted by `subst` and introduced again, a hypothesis replaced by
`replaceHyp`, followed through `caches.substs`, as `refreshSubsts` follows a term); `none` if
it is gone. A loop that splits facts one after another uses it (`destructAll`), as splitting one
fact may substitute a local that a later one mentions. -/
def liveFVar? (g : MVarId) (f : FVarId) : MetaM (Option FVarId) := g.withContext do
  let lctx ← getLCtx
  let substs ← (← caches).substs.get
  let mut f := f
  for _ in [0:substs.size + 1] do
    if lctx.contains f then return some f
    let some f' := (substs.get? f).bind substLocal? | return none
    f := f'
  return none

/-- The hypothesis `h` of `g` at the type of the simp result `r` of its type `ty`
(`applySimpResultToLocalDecl`): without a proof definitionally, the same local; with a proof
`pf : ty = ty'` a new local `h'` of the same name at the end of the context (`Eq.mp`), `h` cleared
where nothing depends on it. The substitution of the run then records `h` as `h'` cast back to
`ty` (`Eq.mpr pf h'`, `substLocal?`): a caller's term that names `h` keeps its type
(`refreshSubsts`; `h'` itself would meet it as the one definitional step `ty' =?= ty` that the
proof avoids, ledger `kernel-proj-ctor`), and `liveFVar?`/`wpCurrentHyp?` follow `h` to `h'`.

The other locals stay where they are. `replaceLocalDecl` keeps `h`'s place but introduces every
local after it again, as new locals that unknowns made before (an inferred postcondition, a ghost
witness) cannot mention and that the caches know by their old names; only `h'` is new here, and
the end of the context is its place (`wpForwardEx` takes it as the newest such fact). -/
def replaceHyp (g : MVarId) (h : FVarId) (r : Simp.Result) : MetaM (FVarId × MVarId) :=
  g.withContext do
  let some (h', g') ← applySimpResultToLocalDecl g h r (mayCloseGoal := false) |
    throwError "fsym: replaceHyp closed the goal"
  if let some pf := r.proof? then
    if h' != h then
      let back ← eqCast pf (mkFVar h') (mp := false)
      (← caches).substs.modify (·.insert h back)
  return (h', g')

/-- `reduceProjsEq` on the propositions `hs` of `g`, each changed one replaced (`replaceHyp`):
the goal and the locals of the reduced ones. -/
def reduceProjsHyps (g : MVarId) (hs : Array FVarId) : MetaM (MVarId × Array FVarId) := do
  let mut g := g
  let mut changed := #[]
  for h in hs do
    -- (an unchanged type is still stored instantiated: a caller's rule `hl'` of `have hl' := hl`
    -- has a metavariable as its type, whose `∀` its matching needs)
    let some (r, reduced) ← g.withContext do
        let ty0 ← h.getType
        let ty ← instantiateMVars ty0
        let r ← reduceProjsEq ty
        return if r.expr == ty0 then none else some (r, r.expr != ty)
      | continue
    let (h', g') ← replaceHyp g h r
    g := g'
    if reduced then changed := changed.push h'
  return (g, changed)

/-- The local that `e` is, or is a component of (`x`, `x.1`, `x.2.exit`). -/
partial def componentLocal? (e : Expr) : MetaM (Option FVarId) := do
  match e.consumeMData with
  | .fvar x => return if ← x.isLetVar then none else some x
  | .proj _ _ s => componentLocal? s
  | e =>
    let some (info, s) ← structProjApp? e | return none
    if e.getAppNumArgs == info.numParams + 1 then componentLocal? s else return none

/-- **The local that a `match` in `e` waits for** (a loop's exit post `match r.1 with …`): the
constructor that the `match` needs next is that of the local or of a component of it
(`componentLocal?`), also inside a tuple of discriminants. Read off where the `match` is stuck, so the
cases of the local always bring it further. A `match` on another term, on an unknown or on a literal
(`| 0#8 => …`, a test) waits for none. -/
def matchLocal? (e : Expr) : MetaM (Option FVarId) := do
  let env ← getEnv
  unless (e.find? fun x => x.isConst && isMatcherCore env x.constName!).isSome do return none
  for x in subterms e do
    let some info := x.getAppFn.constName?.bind (getMatcherInfoCore? env) | continue
    -- (its arms may name bound variables)
    if x.getAppArgs[:info.numParams + 1 + info.numDiscrs].any (·.hasLooseBVars) then continue
    let .stuck y ← withReducible (reduceMatcher? x) | continue
    let .const c _ := y.getAppFn | continue
    let major? ← match env.find? c with
      | some (.recInfo r) => pure (some r.getMajorIdx)
      | _ => pure ((← getCasesInfo? c).map (·.discrPos))
    let some major := major?.bind (y.getAppArgs[·]?) | continue
    if let some f ← componentLocal? (← whnfR major) then return some f
  return none

mutual
/-- A fact `t = C …` of a term `t` that is not a variable (a field of the locals, of a witness)
and a constructor application: `t` is replaced by `C …` in the goal and in the other facts,
which are split again, so a `match` on `t` (in the precondition, in a fact) reduces. `none` if
there is nothing to do or the goal does not abstract over `t`. -/
partial def substCtor (g : MVarId) (h : FVarId) (l r : Expr) : TacticM (Option MVarId) := g.withContext do
  let (t, symm) ← if (← isSubstValue r) && !(← isSubstValue l) then pure (l, false)
    else if (← isSubstValue l) && !(← isSubstValue r) then pure (r, true)
    else return none
  -- a field of the locals or of a witness, or an item read `c[i]` (a split's generalized
  -- discriminant, whose items' facts `itemFacts` added); no other library term (`p.block = some b`
  -- is a block fact)
  if let .const c _ := t.getAppFn then
    if !isItemRead t && (← isLibrary c) then return none
  let has (e : Expr) : MetaM Bool := do return ((← instantiateMVars e).find? (· == t)).isSome
  let mut fs := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || d.fvarId == h then continue
    if (← isProp d.type) && (← has d.type) then fs := fs.push d.fvarId
  if fs.isEmpty && !(← has (← g.getType)) then return none
  let s ← saveState
  try
    let (rev, g1) ← g.revert fs (preserveOrder := true)
    let res ← g1.rewrite (← g1.getType) (mkFVar h) symm
    let g2 ← g1.replaceTargetEq res.eNew res.eqProof
    let (xs, g3) ← g2.introNP rev.size
    return some (← destructAll g3 xs)
  catch ex =>
    trace[fsym] "substCtor {t}: {ex.toMessageData}"
    s.restore; return none

/-- A fact `x.1 = C …` about a component of a local pair `x` (a callee's result `r.1 = .br18`,
which `substCtor` does not substitute: `Prod.fst` is the library's): `x` by its components
(`cases`), the projections of the new pair reduced in the facts, which are split again (the
component's equation is then a local's, substituted), so a `match x.1` reduces. -/
partial def etaProj (g : MVarId) (l r : Expr) : TacticM (Option MVarId) := g.withContext do
  let local? (e : Expr) : MetaM (Option FVarId) := do
    let e := e.consumeMData
    let s? ← match e with
      | .proj _ _ s => pure (some s)
      | _ => do
        let .const c _ := e.getAppFn | return none
        let some info ← getProjectionFnInfo? c | return none
        if info.fromClass then return none
        pure (e.getAppArgs[info.numParams]?)
    let some (.fvar x) := s? | return none
    -- (a pair: a generated body's result; a user structure's field goes through `substCtor`,
    -- and the library's other structures keep their facts, `p.block = some b`)
    let ty ← whnfR (← instantiateMVars (← x.getType))
    unless ty.isAppOfArity ``Prod 2 do return none
    return some x
  let x? ← if ← isSubstValue r then local? l else if ← isSubstValue l then local? r else pure none
  let some x := x? | return none
  let s ← saveState
  try
    let gs ← g.cases x
    let some sg := gs[0]? | return none
    (← caches).substs.modify fun m => sg.subst.map.foldl (fun m k v => m.insert k v) m
    let (g, changed) ← reduceProjsHyps sg.mvarId (← sg.mvarId.withContext getPropHyps)
    return some (← destructAll g changed)
  catch ex =>
    trace[fsym] "etaProj: {ex.toMessageData}"
    s.restore; return none

/-- A test `(match x with …) = b` of a local `x` that one constructor of `x` alone passes (an error
union's tag, `!match r with | .error _ => true | .ok _ => false`): `x` is that constructor, and the facts
are split again. -/
partial def onlyCase (g : MVarId) (h : FVarId) (ty : Expr) : TacticM (Option MVarId) := g.withContext do
  let some (e, false) := boolTest? ty | return none
  if (← matchMatcherApp? e).isNone then return none
  let some x ← matchLocal? e | return none
  let old ← getLCtx
  let s ← saveState
  try
    let mut left := #[]
    let branches ← g.cases x
    for b in branches, i in [1:branches.size + 1] do
      let s ← saveState
      let h := b.subst.apply (mkFVar h)
      let refuted ← b.mvarId.withContext do
        let ty ← instantiateMVars (← inferType h)
        let some (e, _) := boolTest? ty | return false
        let v ← whnfR e
        let ty := ty.replace fun e' => if e' == e then some v else none
        let (_, g) ← (← b.mvarId.assert `h ty h).intro1
        refute g
      -- (no constructor passes: the last one stays, whose facts the walk refutes)
      unless refuted && (i < branches.size || !left.isEmpty) do
        s.restore
        left := left.push b
    let #[b] := left | s.restore; return none
    (← caches).substs.modify fun m => b.subst.map.foldl (fun m k v => m.insert k v) m
    let fs := (← b.mvarId.withContext getPropHyps).filter (!old.contains ·)
    return some (← destructAll b.mvarId fs)
  catch ex =>
    trace[fsym] "onlyCase: {ex.toMessageData}"
    s.restore; return none

/-- Split, unfold and substitute a fact in the context. -/
partial def destruct (g : MVarId) (h : FVarId) : TacticM MVarId := g.withContext do
  let ty ← whnfR (← instantiateMVars (← h.getType))
  if ty.isAppOfArity ``And 2 || ty.isAppOfArity ``Exists 2 then
    let isAnd := ty.isAppOfArity ``And 2
    let gs ← g.cases h
    let some sg := gs[0]? | return g
    let fs := sg.fields
    -- (the left conjunct's substitution may reintroduce the right one: `destructAll`)
    if isAnd then return ← destructAll sg.mvarId #[fs[0]!.fvarId!, fs[1]!.fvarId!]
    return ← destruct sg.mvarId fs[1]!.fvarId!
  if ty.isConstOf ``True then return ← g.clear h
  if let some (_, true) := boolTest? ty then
    let (neg, eq) := if ty.isAppOfArity ``Not 1 then (true, ty.appArg!) else (false, ty)
    let some (_, l, r) := eq.eq? | return g
    let pf ← mkPropExt (← mkAppOptM ``eq_comm #[none, l, r])
    let pf ← if neg then mkCongrArg (mkConst ``Not) pf else pure pf
    let eq' ← mkEq r l
    let ty' := if neg then mkNot eq' else eq'
    let (h', g') ← replaceHyp g h { expr := ty', proof? := some pf }
    return ← destruct g' h'
  -- a Boolean test (`(!decide (b = b' ∧ x = y)) = false`, of a pointer `==`): as a proposition
  if isBoolTest ty then
    let (r, _) ← fsimp ty (← boolFactCtx)
    if r.expr != ty && !r.expr.isFalse then
      if let some (h', g') ← applySimpResultToLocalDecl g h r false then
        return ← destruct g' h'
  if let some g' ← onlyCase g h ty then return g'
  -- a test of an optional that is not a constructor: its constructor equation (`opt_*`), next
  -- to the test
  if let some (lem, o) := optTest? ty then
    unless ← isCaseCtorApp o do
      let pf ← mkAppM lem #[mkFVar h]
      let pty ← inferType pf
      -- (once: a reintroduced fact is split again, `destructAll`; a known one falls through)
      unless ← (← getLCtx).anyM fun d => return d.type == pty do
        let (h', g') ← (← g.assert `hopt pty pf).intro1
        return ← destruct g' h'
  if let some (_, l, r) := ty.eq? then
    -- one constructor of a type with several on both sides (a callee's `some v` against a
    -- hypothesis's `some w` after the callee's `m k` was substituted): the fields' equations
    -- (`injection`), each split again, so that `v = w` is substituted (ledger
    -- #ctor-eq-injection)
    if l.getAppFn == r.getAppFn && (← isCaseCtorApp l) then
      let s ← saveState
      try
        if let .subgoal g' hs _ ← injection g h then return ← destructAll g' hs
      catch ex => trace[fsym] "injection: {ex.toMessageData}"
      s.restore
    if l.isFVar || r.isFVar then
      -- (a local that becomes a constructor: the facts that match on it, a loop's exit post by
      -- its exit, reduce and are split again, as after `substCtor`; a Boolean one that becomes a
      -- term: the facts that test it)
      let (x, v) := if l.isFVar then (l, r) else (r, l)
      let ctor ← isCaseCtorApp v
      let fs ← (← getPropHyps).filterM fun d => do
        let ty := (← instantiateMVars (← d.getType)).consumeMData
        if d == h then return false
        unless ctor do return (boolTest? ty).any (·.1 == x)
        let some m ← matchMatcherApp? ty | return false
        return m.discrs.any (·.containsFVar x.fvarId!)
      if let some g' ← substRecorded g h l r then return ← destructAll g' fs
    if let some g' ← substCtor g h l r then return g'
    if let some g' ← etaProj g l r then return g'
    return g
  -- a fact of a user structure (`NodeFacts N A sz`): its fields next to it (the fact stays, as
  -- the hypothesis of a lemma), each once. A field's split may substitute a local that the fact
  -- mentions, which reintroduces the fact as a new local: the next field is a projection of that
  -- one (`liveFVar?`)
  if let .const c _ := ty.getAppFn then
    let env ← getEnv
    if isStructure env c && (← isProp ty) && !(← isLibrary c) && (← isClass? ty).isNone then
      let mut g := g
      for fn in getStructureFields env c do
        let some h ← liveFVar? g h | return g
        let pf ← g.withContext (mkProjection (mkFVar h) fn)
        let fty ← instantiateMVars (← g.withContext (inferType pf))
        if ← g.withContext ((← getLCtx).anyM fun d => return d.type == fty) then continue
        let (h', g') ← (← g.assert fn fty pf).intro1
        g ← destruct g' h'
      return g
  -- a user definition of a fact
  if let .const c _ := ty.getAppFn then
    unless ← isLibrary c do
      if let some r ← unfold1Eq? ty then
        let (h, g') ← replaceHyp g h r
        let ty'' ← whnfR r.expr
        if ty''.isAppOfArity ``And 2 || ty''.isAppOfArity ``Exists 2 then return ← destruct g' h
        return g'
  return g

/-- `destruct` the facts `hs` one after another: a fact that splitting an earlier one
reintroduced (a substitution reverts the facts that mention its local) is split as the new
local (`liveFVar?`). -/
partial def destructAll (g : MVarId) (hs : Array FVarId) : TacticM MVarId := do
  let mut g := g
  for h in hs do
    if let some h ← liveFVar? g h then g ← destruct g h
  return g
end

/-- The pointer that `p` is derived from by `Ptr.add`/`elem`/`elemSub`/`elemOf`/`elemSubOf`/
`elemSigned`/`elemSubSigned` (same block, `block_add`). -/
partial def ptrBase (p : Expr) : Expr :=
  let p := p.consumeMData
  if p.isAppOfArity ``Zig.Ptr.add 2 || p.isAppOfArity ``Zig.Ptr.elem 3 || p.isAppOfArity ``Zig.Ptr.elemSub 3 ||
      p.isAppOfArity `Zig.Ptr.elemOf 4 || p.isAppOfArity `Zig.Ptr.elemSubOf 4 ||
      p.isAppOfArity `Zig.Ptr.elemSigned 4 || p.isAppOfArity `Zig.Ptr.elemSubSigned 4 then
    ptrBase (p.getArg! 0) else p

/-- The pointer that `p` is a literal number of bytes away from (`Ptr.add`, and `Ptr.elem`/`elemOf` at a
literal item size and index), and that number. -/
partial def ptrLitOff (p : Expr) : Expr × Int :=
  let p := p.consumeMData
  let item? (size v w : Expr) : Option Int := do
    return ((← natLit? size) * (← natLit? (mkApp2 (mkConst ``BitVec.toNat) w v)) : Nat)
  let k? : Option Int :=
    if p.isAppOfArity ``Zig.Ptr.add 2 then
      let k := p.appArg!.consumeMData
      k.int? <|> (if k.isAppOfArity ``Nat.cast 3 then Int.ofNat <$> natLit? k.appArg! else none)
    else if p.isAppOfArity ``Zig.Ptr.elem 3 then item? (p.getArg! 1) (p.getArg! 2) (mkRawNatLit 64)
    else if p.isAppOfArity ``Zig.Ptr.elemOf 4 then item? (p.getArg! 1) (p.getArg! 3) (p.getArg! 2)
    else none
  match k? with
  | some k => let (q, j) := ptrLitOff (p.getArg! 0); (q, j + k)
  | none => (p, 0)

/-- The facts leave the block of the pointer local `p` open, and say nothing that ties it to the pointer
`q`: apart from its offset (`p.off`), `p` occurs only in facts `p.block = some b` for a block variable `b`,
and the other pointers that the facts put in the block `b` are open in the same way. Then no fact proves
`p.block = q.block`. -/
def openBlock (p q : Expr) : MetaM Bool := do
  let isVar (e : Expr) : MetaM Bool := do
    let .fvar x := e | return false
    return !(← x.isLetVar)
  unless ← isVar p do return false
  let mut facts := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || isJoinHyp d.type then continue
    let t ← instantiateMVars d.type
    facts := facts.push (if let some v := d.value? then mkApp t v else t)
  let offset? (e : Expr) : Option Expr :=
    if e.isAppOfArity ``Zig.Ptr.off 1 && (ptrBase e.appArg!).isFVar then some (mkConst ``Int) else none
  let mut same := #[p]
  let mut i := 0
  while i < same.size do
    let x := same[i]!
    i := i + 1
    if q.containsFVar x.fvarId! then return false
    for t in facts do
      unless t.containsFVar x.fvarId! && (t.replace offset?).containsFVar x.fvarId! do continue
      let some (_, l, r) := t.eq? | return false
      unless l.isAppOfArity ``Zig.Ptr.block 1 && r.isAppOfArity ``Option.some 2 do return false
      for y in #[ptrBase l.appArg!, r.appArg!.consumeMData] do
        unless ← isVar y do return false
        unless same.contains y do same := same.push y
  return true

/-- The pointers `x` and `y` are not equal, or no fact proves that they are, as their terms show: two
literal distances from one pointer, or a block that the facts leave open (`openBlock`). -/
def ptrsApart (x y : Expr) : MetaM Bool := do
  if x.hasExprMVar || y.hasExprMVar then return false
  let ((p, i), (q, j)) := (ptrLitOff x, ptrLitOff y)
  if p == q then return i != j
  let (p, q) := (ptrBase p, ptrBase q)
  if p == q then return false
  openBlock p q <||> openBlock q p

/-- The atoms `a` and `b` of one head are not provably equal: their pointers are apart (`ptrsApart`). The
planner passes over such an atom of the state before it matches the other arguments. -/
partial def atomsApart (a b : Expr) : MetaM Bool := do
  if a.isAppOfArity ``Zig.FAssn.up 1 && b.isAppOfArity ``Zig.FAssn.up 1 then
    return ← atomsApart a.appArg! b.appArg!
  unless a.getAppFn == b.getAppFn && a.getAppNumArgs == b.getAppNumArgs do return false
  (a.getAppArgs.zip b.getAppArgs).anyM fun (x, y) => do
    if x == y || x.hasExprMVar then return false
    unless (← whnfR (← inferType y)).isConstOf ``Zig.Ptr do return false
    ptrsApart x y

/-- A local declared at `BlockId` (`Nat` behind an `abbrev`: the declared type tells a block
from a number). -/
def isBlockVar (b : Expr) : MetaM Bool := do
  let some d := (← getLCtx).find? b.fvarId! | return false
  return d.type.consumeMData.isConstOf ``Zig.BlockId

/-- One block variable per block: from `x.block = some b₁` and `y.block = some b₂` with
`x.block = y.block` (definitionally, also through `Ptr.add`/`Ptr.elem`, or by a fact), `b₂` is
replaced by `b₁`. A block variable `b` (one with a fact `_.block = some b`, or declared at
`BlockId`: the walk's start reduces a fact `(gbuf n).ptr.block = some b` of a global's pointer to
`some 0 = some b`; a number stays a fact of the arithmetic solver, `isSubstValue`) equal to a
value is that value, `b` replaced by `k`:
* from `some k = some b`, in either orientation;
* from `x.block = some b` where `x.block`, or the other side of a fact `x.block = y.block` or
  `x.block = some k`, is `some k` by reducible evaluation (a global's pointer `⟨some 0, 0⟩`, also
  behind an `abbrev`; not default transparency, which would evaluate the facts, ledger #55).

Every substitution is recorded for caller terms (`substRecorded`); an equation whose variable
cannot be substituted is skipped. -/
partial def unifyBlocks (g : MVarId) : TacticM MVarId := g.withContext do
  let hyps := (← getLCtx).foldl (fun acc d => if d.isImplementationDetail then acc else acc.push d) #[]
  -- `some k` of a value `k`: a term that is not a local (a number, a new block's index
  -- `m.blocks.size`, ledger #wp-part-split)
  let isVal (e : Expr) := e.isAppOfArity ``Option.some 2 && !e.appArg!.isFVar && !e.appArg!.hasMVar
  -- `b` of `some b`, a local
  let someVar? (e : Expr) : Option Expr :=
    if e.isAppOfArity ``Option.some 2 && e.appArg!.isFVar then some e.appArg! else none
  -- `b` replaced by `k` from `e : some k = some b`, recorded; `none` (the state kept) if `b`
  -- cannot be substituted
  let substSome (e k b : Expr) : TacticM (Option MVarId) := do
    let s ← saveState
    let (h, g') ← (← g.assert `hblk (← mkEq k b) (← mkAppM ``Option.some.inj #[e])).intro1
    let some g' ← substRecorded g' h k b
      | trace[fsym] "unifyBlocks: cannot substitute {b} by {k}"; s.restore; return none
    return some g'
  -- `x.block` and `y.block` of one block: reducibly equal, or of one base (`Ptr.add`, …: the
  -- kernel unfolds them, `block_add`)
  let sameBlock (x y : Expr) : MetaM Bool := do
    if ← withNewMCtxDepth (withReducible (isDefEq x y)) then return true
    return x.isAppOfArity ``Zig.Ptr.block 1 && y.isAppOfArity ``Zig.Ptr.block 1 &&
      ptrBase x.appArg! == ptrBase y.appArg!
  let mut someEqs := #[]
  -- the facts `x.block = y.block` and `x.block = some k`: proof, `x.block`, other side
  let mut links : Array (Expr × Expr × Expr) := #[]
  -- `some k = some b` of a value `k` (either orientation, the proof turned): proof, `some k`, `b`
  let mut optEqs : Array (Expr × Expr × Expr) := #[]
  for d in hyps do
    let ty ← instantiateMVars d.type
    let some (_, l, r) := ty.eq? | continue
    if isVal l then if let some b := someVar? r then optEqs := optEqs.push (d.toExpr, l, b)
    if isVal r then
      if let some b := someVar? l then optEqs := optEqs.push (← mkEqSymm d.toExpr, r, b)
    unless l.isAppOfArity ``Zig.Ptr.block 1 do continue
    if let some b := someVar? r then someEqs := someEqs.push (d, l, b)
    else if r.isAppOfArity ``Zig.Ptr.block 1 || isVal r then links := links.push (d.toExpr, l, r)
  -- first one variable per block (its value then substitutes them all)
  for i in [0:someEqs.size] do
    for j in [i+1:someEqs.size] do
      let (d1, l1, b1) := someEqs[i]!
      let (d2, l2, b2) := someEqs[j]!
      if b1 == b2 then continue
      -- `l1 = l2`
      let link? : Option Expr ← do
        if ← sameBlock l1 l2 then
          pure (some (← mkExpectedTypeHint (← mkEqRefl l1) (← mkEq l1 l2)))
        else
          let mut found := none
          for (e, a, b) in links do
            if (← sameBlock a l1) && (← sameBlock b l2) then found := some e; break
            if (← sameBlock a l2) && (← sameBlock b l1) then found := some (← mkEqSymm e); break
          pure found
      let some link := link? | continue
      -- `some b1 = some b2`
      let e ← mkEqTrans (← mkEqTrans (← mkEqSymm d1.toExpr) link) d2.toExpr
      if let some g ← substSome e b1 b2 then return ← unifyBlocks g
  for (e, v, b) in optEqs do
    if someEqs.any (·.2.2 == b) || (← isBlockVar b) then
      if let some g ← substSome e v.appArg! b then return ← unifyBlocks g
  for (d, l, b) in someEqs do
    -- `l`, or the other side `x` of a link, with its proof of `x = l`
    let mut alts : Array (Expr × Expr) := #[(l, ← mkEqRefl l)]
    for (e, x, y) in links do
      if ← sameBlock x l then alts := alts.push (y, ← mkEqSymm e)
      else if ← sameBlock y l then alts := alts.push (x, e)
    for (x, link) in alts do
      let v ← if x.isAppOfArity ``Zig.Ptr.block 1 then
          whnfR (mkApp (mkConst ``Zig.Ptr.block) (ptrBase x.appArg!)) else pure x
      unless isVal v do continue
      -- (`pf : x = some b` read as `v = some b`: checked, the kernel would reject it late)
      unless ← withNewMCtxDepth (isDefEq x v) do continue
      let e ← mkExpectedTypeHint (← mkEqTrans link d.toExpr)
        (← mkEq v (← mkAppM ``Option.some #[b]))
      if let some g ← substSome e v.appArg! b then return ← unifyBlocks g
  return g

/-- The continuation of opening an existential `FAssn.ex F` of a precondition: a fresh goal
`∀ x, goal (F x)` (`x` named after `F`'s binder) and that name. -/
def exCont (F : Expr) (goal : Expr → MetaM Expr) : MetaM (Expr × Name) := do
  let β := (← whnfD (← inferType F)).bindingDomain!
  let n := match F.consumeMData with | .lam n .. => n | _ => `x
  let kTy ← withLocalDeclD n β fun x => do mkForallFVars #[x] (← goal (mkApp F x).headBeta)
  return (← mkFreshExprSyntheticOpaqueMVar kTy, n)

/-- `if c then X else Y` of assertions where the facts decide `c`: `(X or Y, proof of the
equation)`. An undecided condition is retried only once there are more facts. -/
def decideIte (a : Expr) (quick := true) : TacticM (Option (Expr × Expr)) := do
  let args := a.getAppArgs
  let (c, inst, x, y) := (args[1]!, args[2]!, args[3]!, args[4]!)
  -- a condition on an unknown (an existential of a postcondition, `?cap.toNat = 0`) is not
  -- decided by a fact of the context, which would fix the unknown (ledger #44): the atoms that
  -- determine it come first (`closeEntail`, branch by branch)
  if (← instantiateMVars c).hasExprMVar then return none
  let n ← ctxStamp (← propHyps).size
  let key := mkApp (mkConst `fsym.ite) c
  if let some (.inr m) := (← (← caches).probe.get).get? key then
    if n == m then return none
  let hp ← mkFreshExprMVar c
  if ← arith hp.mvarId! quick then
    return some (← mkAppOptM ``ite_pos_eq #[c, inst, ← instantiateMVars hp, x, y], x)
  let hn ← mkFreshExprMVar (mkNot c)
  if ← arith hn.mvarId! quick then
    return some (← mkAppOptM ``ite_neg_eq #[c, inst, ← instantiateMVars hn, x, y], y)
  (← caches).probe.modify (·.insert key (.inr n))
  return none

/-- Normalize the precondition: unfold, flatten, move facts and existentials into the context. -/
partial def normPre (g : MVarId) (fuel : Nat := 64) : TacticM MVarId := g.withContext do
  if fuel == 0 then return g
  let (g, L, α, P, c, Q) ← view g
  let rP ← unfoldReduceEq P
  let Pu := rP.expr
  let ats := atoms Pu
  -- an assertion-level `if` whose condition the facts decide: take its branch
  for a in ats do
    unless a.isAppOfArity ``ite 5 do continue
    let some (pf, br) ← decideIte a | continue
    let f ← withLocalDeclD `x (mkConst ``Zig.FAssn) fun x => do
      mkLambdaFVars #[x] (Pu.replace fun y => if y == a then some x else none)
    let P' := (mkApp f br).headBeta
    let e ← mkCongrArg f pf
    let e ← mkExpectedTypeHint ((← mkEqTrans? rP.proof? e).getD e) (← mkEq P P')
    let g2 ← mkFreshExprSyntheticOpaqueMVar (mkT L α P' c Q)
    g.assign (← mkAppOptM (L.nm ``pre_eq) #[L.L, α, P, P', Q, c, e, g2])
    return ← normPre g2.mvarId! (fuel - 1)
  let isFact (a : Expr) := a.isAppOfArity liftN 1 || a.isAppOfArity exN 2
  let facts := ats.filter isFact
  let others := ats.filter (! isFact ·)
  let P2 := if facts.isEmpty then sepOf others else mkSep facts[0]! (sepOf (facts.eraseIdx! 0 ++ others))
  if P2 == P then
    if facts.isEmpty then return ← unifyBlocks g
  -- `P` to `Pu` by unfolding (definitional), `Pu` to `P2` by AC
  let g ← if P2 == P then pure g else do
    let e ← acEq Pu P2
    let e := (← mkEqTrans? rP.proof? e).getD e
    let g2 ← mkFreshExprSyntheticOpaqueMVar (mkT L α P2 c Q)
    let pf ← mkAppOptM (L.nm ``pre_eq) #[L.L, none, P, P2, Q, c, ← mkExpectedTypeHint e (← mkEq P P2), g2]
    g.assign pf
    pure g2.mvarId!
  if facts.isEmpty then return ← unifyBlocks g
  -- the first fact or existential into the context (`lift_sep`, `ex_sep`), built from the parts
  -- of the goal: no elaboration against the goal, which would reduce its program
  let a := facts[0]!
  let R := sepOf (facts.eraseIdx! 0 ++ others)
  if a.isAppOfArity liftN 1 then
    let k ← mkFreshExprSyntheticOpaqueMVar (← mkArrow a.appArg! (mkT L α R c Q))
    g.assign (← mkAppM (L.nm ``lift_sep) #[L.L, k])
    -- (an inaccessible name: the caller's `h` stays the caller's)
    let (h, g') ← k.mvarId!.intro1
    normPre (← destruct g' h) (fuel - 1)
  else
    let (k, n) ← exCont a.appArg! fun Fx => pure (mkT L α (mkSep Fx R) c Q)
    g.assign (← mkAppM (L.nm ``ex_sep) #[L.L, k])
    let (_, g') ← k.mvarId!.intro n
    normPre g' (fuel - 1)

/-! ## Programs -/

/-- `(f, c)` of the condition `(f == c) = true` of pointers (a generated indirect call's test). -/
def ptrBeq? (cond : Expr) : Option (Expr × Expr) := do
  let cond := cond.consumeMData
  guard (cond.isAppOfArity ``Eq 3 && (cond.getArg! 2).isConstOf ``Bool.true)
  let b := cond.getArg! 1
  guard (b.isAppOfArity ``BEq.beq 4 && (b.getArg! 0).isConstOf ``Zig.Ptr)
  return (b.getArg! 2, b.getArg! 3)

/-- Simp methods that normalize only the **head** of a program, so that a step costs the same on
a large generated body as on a small one. At `x >>= f` only `x` is simplified and the node is
rewritten (`bind_assoc`, `pure_bind`, `ite_bind`, …); the continuation `f` is left as it is (it is
normalized once it is the head: `pure_bind` makes it the head of the result, which simp visits).
`fold?` (concurrent bodies): a generated indirect call `if f == c₁ then x₁ else …` is folded into
`callIndirect` (`callIndirect_fold_one`/`ext`/`cons`) at its `if`, before simp rewrites its tests.
`marks`: a join point of the program is marked for `joinWalk` (a walk that has no joins copies it). -/
def lazyMethods (procs : Simp.SimprocsArray) (fold? : Option Simp.Context)
    (blockedMembers : Array Name := #[]) (marks := false) : Simp.Methods :=
  let m := fsymMethods procs
  let mFold := fsymMethods #[]
  /- The node `r₀.expr` rewritten at its root (`post`), else done. -/
  let finish (r₀ : Simp.Result) : Simp.SimpM Simp.Step := do
    match ← m.post r₀.expr with
    | .done r => return .done (← r₀.mkEqTrans r)
    | .visit r | .continue (some r) =>
      if r.expr == r₀.expr then return .done r₀ else return .visit (← r₀.mkEqTrans r)
    | .continue none => return .done r₀
  { m with pre := fun e => do
      -- Even an explicit caller unfold equation cannot inline a recognized group call.
      if blockedMembers.contains (e.getAppFn.constName?.getD .anonymous) then
        return .done { expr := e }
      -- (the end of a path: the walk takes the continuation, `joinWalk`)
      if e.isAppOf ``atJoin then return .done { expr := e }
      -- a join point of the program, `have k := f; …`: marked, not copied into the branches
      if let (true, .letE _ ty f b _) := (marks, e) then
        if ty.isForall && (← inferType ty).isSort && !(← isProp ty) then
          let u ← getDecLevel ty
          let e' := (b.instantiate1 (mkApp3 (mkConst ``atJoin [u]) ty (mkRawNatLit 0) f)).headBeta
          return .visit { expr := e', proof? := some (← mkExpectedTypeHint (← mkEqRefl e') (← mkEq e e')) }
      let isIte := e.isAppOfArity ``ite 5
      unless isIte || e.isAppOfArity ``Bind.bind 6 do return ← m.pre e
      if isIte then
        if let some fold := fold? then
          if (ptrBeq? (e.getArg! 1)).isSome then
            let (r, _) ← Simp.main e fold (methods := mFold)
            if r.expr != e then return .visit r
      match ← m.pre e with
      | .continue none => pure ()
      | s => return s
      let args := e.getAppArgs
      if isIte then
        -- only the condition: the walk takes a branch, normalized at the next step
        let rc ← Simp.simp args[1]!
        if rc.expr == args[1]! then return ← finish { expr := e }
        try
          -- The original decision is an ordinary implicit in ite_cond_congr; condition
          -- equality alone cannot infer it. Keep both branches untouched.
          let pf ← mkAppOptM ``ite_cond_congr
            #[args[0]!, args[1]!, rc.expr, args[2]!, none,
              args[3]!, args[4]!, ← rc.getProof]
          finish { expr := (← inferType pf).appArg!, proof? := some pf }
        catch _ => return .done { expr := e }
      else
        -- only the command: the continuation is normalized once it is the head
        let rx ← Simp.simp args[4]!
        finish (← Simp.mkCongrFun (← Simp.mkCongrArg (mkAppN e.getAppFn args[:4]) rx) args[5]!) }

/-- Apply the recorded substitutions to an expression, with the same bound used for caller
terms. Matching data uses only this refresh, never caller-term binder abstraction. -/
def refreshSubsts (e : Expr) : MetaM Expr := do
  unless e.hasFVar do return e
  let lctx ← getLCtx
  let substs ← (← caches).substs.get
  let mut e := e
  for _ in [0:16] do
    let e' := e.replace fun x => match x with
      | .fvar f => if lctx.contains f then none else substs.get? f
      | _ => none
    if e' == e then break
    e := e'
  return e

/-- A caller's term (`fsym [t]`) in the current step's context. A local of the context it was
elaborated in that the walk replaced (a substitution reintroduces the hypotheses after the
variable it eliminates, with new locals) is the current local of the same name and type, else a
binder of the term: an argument that unification or a side goal supplies, as for an implicit
argument. -/
def refreshUser (e : Expr) : MetaM Expr := do
  unless e.hasFVar do return e
  let lctx ← getLCtx
  let orig ← (← caches).userCtx.get
  let e ← refreshSubsts e
  -- the replaced locals of the term and of their types, in their original order
  let mut stale : Array FVarId := #[]
  let mut todo := (collectFVars {} e).fvarIds.toList
  while !todo.isEmpty do
    let fv := todo.head!
    todo := todo.tail!
    if lctx.contains fv || stale.contains fv then continue
    let some d := orig.find? fv | return e
    stale := stale.push fv
    todo := todo ++ (collectFVars {} (← refreshSubsts d.type)).fvarIds.toList
  if stale.isEmpty then return e
  let decls := (stale.filterMap orig.find?).qsort (·.index < ·.index)
  let mut src : Array Expr := #[]
  let mut tgt : Array Expr := #[]
  let mut binders : Array (Name × Expr × Expr) := #[]
  for d in decls do
    let ty := (← refreshSubsts d.type).replaceFVars src tgt
    let same? ← if hasFVarOutside lctx ty then pure none else
      lctx.findDeclRevM? fun d' => do
        if d'.isImplementationDetail || d'.userName != d.userName then return none
        let ok ← try withNewMCtxDepth (isDefEq d'.type ty) catch _ => pure false
        return if ok then some d'.toExpr else none
    match same? with
    | some x => src := src.push d.toExpr; tgt := tgt.push x
    | none => binders := binders.push (d.userName, ty, d.toExpr)
  let xs := binders.map (·.2.2)
  let mut body := (e.replaceFVars src tgt).abstract xs
  for i' in [0:binders.size] do
    let i := binders.size - 1 - i'
    let (n, ty, _) := binders[i]!
    body := .lam n (ty.abstract (xs.extract 0 i)) body .default
  return body

/-- A current-context view of prepared caller simp proofs. The stored context stays in its
original scope, so a restored or sibling branch never inherits another branch's locals. -/
private def refreshExtraCtx (ctx : Simp.Context) : MetaM Simp.Context := do
  let lctx ← getLCtx
  let stale (thms : SimpTheorems) (thm : SimpTheorem) : Bool :=
    match thm.origin with
    | .stx .. => !thms.erased.contains thm.origin && hasFVarOutside lctx thm.proof
    | _ => false
  unless ctx.simpTheorems.any (fun thms =>
      thms.pre.containsValueP (stale thms) || thms.post.containsValueP (stale thms)) do
    return ctx
  let refresh (thms : SimpTheorems) : MetaM SimpTheorems := do
    let collect (changed : Array (SimpTheorem × Expr)) (thm : SimpTheorem) := do
      unless stale thms thm do return changed
      let proof ← refreshUser thm.proof
      -- (a proof that still names a local out of scope stays as it was: rebuilding it would
      -- throw for every simp step here, the old entry only fails where its key matches)
      return if proof == thm.proof || hasFVarOutside lctx proof then changed
        else changed.push (thm, proof)
    let changed ← thms.pre.foldValuesM collect #[]
    let changed ← thms.post.foldValuesM collect changed
    if changed.isEmpty then return thms
    -- Erasure applies to an entire origin, which can own several independent entries.
    -- Remove just the changed proofs physically, preserving every sibling and erased origin.
    let keep (ts : Array SimpTheorem) := ts.filter fun thm =>
      match thm.origin with
      | .stx .. => !changed.any fun (old, _) =>
          thm.origin == old.origin && thm.post == old.post && thm.proof == old.proof
      | _ => true
    let mut thms := { thms with pre := thms.pre.mapArrays keep, post := thms.post.mapArrays keep }
    for (old, proof) in changed do
      let fresh ← mkSimpTheoremFromExpr old.origin old.levelParams proof
        (post := old.post) (prio := old.priority)
      for thm in fresh do
        thms := thms.addSimpTheorem { thm with
          origin := old.origin
          rfl := thm.rfl && old.rfl
          backwardRfl := thm.backwardRfl && old.backwardRfl }
    return thms
  return ctx.setSimpTheorems (← ctx.simpTheorems.mapM refresh)

/-- The caller's simp terms (`fsym [t]` that are not rules) added to `thms`. -/
def addExtra (thms : SimpTheorems) (extra : Array Syntax) : TacticM SimpTheorems := do
  let mut thms := thms
  for x in extra do
    if let some n := (if x.isIdent then some x.getId else none) then
      if let some n ← (try some <$> realizeGlobalConstNoOverloadWithInfo (mkIdent n) catch _ => pure none) then
        -- a definition is unfolded (its equations), a theorem rewrites
        thms ← if ← isProp (← getConstInfo n).type then thms.addConst n else thms.addDeclToUnfold n
        continue
    let (levelParams, e) ← Term.withoutModifyingElabMetaStateWithInfo <| Term.withSynthesizeLight <| withRef x do
      let e ← Term.elabTerm x none
      Term.synthesizeSyntheticMVars (postpone := .no) (ignoreStuckTC := true)
      let e ← instantiateMVars e
      let e := e.eta
      if e.hasMVar then
        let r ← abstractMVars e
        return (r.paramNames, r.expr)
      else
        return (#[], e)
    thms ← thms.add (.stx (← mkFreshId) x) levelParams e
  return thms

/-- Every rewrite carries its proof, also a definitional one (`StateT.run_bind`, a `rfl`
theorem): simp leaves a definitional step to the kernel at a join of its proof (`Eq.trans`),
where it unfolds `StateT.run`/`bind` against the step's continuation, the rest of the program;
on arena `resize` (a `match` on a label after `pure`) that check ran out of 10 GB. -/
def noRflThms (thms : SimpTheorems) : SimpTheorems :=
  let noRfl (ts : Array SimpTheorem) := ts.map ({ · with rfl := false })
  { thms with pre := thms.pre.mapArrays noRfl, post := thms.post.mapArrays noRfl }

/-- The program normal form: `fsym_norm` and the caller's simp terms, with Lean's simprocs. -/
private def progCtxBase (extra : Array Syntax) : TacticM (Simp.Context × Simp.SimprocsArray) := do
  if let some cp ← (← caches).prog.get then return cp
  let some ext ← getSimpExtension? `fsym_norm | throwError "fsym: no fsym_norm"
  let thms := noRflThms (← addExtra (← ext.getTheorems) extra)
  let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  -- Lean's simprocs, without the word complement of a literal: its value would make the
  -- program equal to the folded one only by a deep unfolding in the kernel
  let mut procs : Simp.SimprocsArray := #[(← Simp.getSimprocs).erase ``BitVec.reduceNot]
  if let some pe ← Simp.getSimprocExtension? `fsym_norm then procs := procs.push (← pe.getSimprocs)
  (← caches).prog.set (some (ctx, procs))
  return (ctx, procs)

/-- The prepared program context with caller proofs transported to the current step. -/
def progCtx (extra : Array Syntax) : TacticM (Simp.Context × Simp.SimprocsArray) := do
  let (ctx, procs) ← progCtxBase extra
  return (← refreshExtraCtx ctx, procs)

/-- Simplify the head of the program (`lazyMethods`) with `fsym_norm` and the caller's lemmas. -/
def simpProg (g : MVarId) (extra : Array Syntax) : TacticM MVarId := g.withContext do
  let (g, L, α, P, c, Q) ← view g
  let (ctx, procs) ← progCtx extra
  let foldCtx : MetaM Simp.Context := do
    if let some f ← (← caches).fold.get then return f
    let thms ← ({} : SimpTheorems).addConst ``Zig.callIndirect_fold_one
    let thms ← thms.addConst ``Zig.callIndirect_fold_ext
    let thms ← thms.addConst ``Zig.callIndirect_fold_cons
    let f ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
    (← caches).fold.set (some f); return f
  let fold? ← if L.conc then some <$> foldCtx else pure none
  let blockedMembers := ((← (← caches).recBoundary.get).map (·.members)).getD #[]
  let (r, _) ← Simp.main c ctx (methods := lazyMethods procs fold? blockedMembers (marks := true))
  if r.expr == c then return g
  let newT := mkT L α P r.expr Q
  match r.proof? with
  | none => g.replaceTargetDefEq newT
  | some pf =>
    let f ← withLocalDeclD `c (← inferType c) fun x => mkLambdaFVars #[x] (mkT L α P x Q)
    g.replaceTargetEq newT (← mkCongrArg f pf)

/-- The program `x >>= f` with the head of `f`'s body simplified as `simpProg` simplifies a
program's head (under the bound variable): a bind rule about `x` and the command after it
(`tryBindRule`) sees that command. `none` if nothing changes. -/
def simpCont (g : MVarId) (extra : Array Syntax) : TacticM (Option MVarId) := g.withContext do
  let (g, L, α, P, c, Q) ← view g
  unless c.isAppOfArity ``Bind.bind 6 do return none
  let .lam n ty b bi := (c.getArg! 5).consumeMData | return none
  let (ctx, procs) ← progCtx extra
  let blockedMembers := ((← (← caches).recBoundary.get).map (·.members)).getD #[]
  let some (f', eq?) ← withLocalDecl n bi ty fun a => do
      let body := b.instantiate1 a
      let (r, _) ← Simp.main body ctx (methods := lazyMethods procs none blockedMembers (marks := true))
      if r.expr == body then return none
      let f' ← mkLambdaFVars #[a] r.expr
      return some (f', ← r.proof?.mapM fun pf => do mkFunExt (← mkLambdaFVars #[a] pf))
    | return none
  let c' := mkAppN c.getAppFn (c.getAppArgs.set! 5 f')
  let newT := mkT L α P c' Q
  match eq? with
  | none => some <$> g.replaceTargetDefEq newT
  | some e =>
    let mot ← withLocalDeclD `f (← inferType f') fun h => do
      mkLambdaFVars #[h] (mkT L α P (mkAppN c.getAppFn (c.getAppArgs.set! 5 h)) Q)
    some <$> g.replaceTargetEq newT (← mkCongrArg mot e)

/-- Inline a command: a vtable projection, a generated function, a pure generated helper; the
step `unfold1Eq?`'s (a projection with a proof). -/
partial def unfoldCmd (x : Expr) : MetaM (Option Simp.Result) := do
  let x := x.consumeMData.headBeta
  if x.isAppOfArity ``StateT.lift 5 || x.isAppOfArity ``ConcM.liftMem 3 then
    let some r ← unfoldCmd x.appArg! | return none
    return some (← Simp.mkCongrArg x.appFn! r)
  -- a generated program over locals run from a state (a loop's body, `StateT.run (B xs) s`); a
  -- `match` there is split, not unfolded (`casesWalk`)
  if x.isAppOfArity ``StateT.run 5 then
    let p := (x.getArg! 3).consumeMData.headBeta
    if let .const c _ := p.getAppFn then
      if ← isMatcher c then return none
    let some r ← unfoldCmd p | return none
    return some (← congrAt (fun z => mkAppN x.getAppFn (x.getAppArgs.set! 3 z)) p r)
  let .const c _ := x.getAppFn | return none
  if (← getProjectionFnInfo? c).isSome then return ← unfold1Eq? x
  if ← isLibrary c then return none
  unfold1Eq? x

/-- Compiler membership of the command at this position, through the same lift wrappers as
ordinary inlining. Never search a bind, branch body, or a command argument for a member. -/
partial def recMember? (x : Expr) : MetaM (Option (Name × Array Name)) := do
  let x := x.consumeMData.headBeta
  if x.isAppOfArity ``StateT.lift 5 || x.isAppOfArity ``ConcM.liftMem 3 then
    return ← recMember? x.appArg!
  let .const n _ := x.getAppFn | return none
  let some info := Lean.Elab.PartialFixpoint.eqnInfoExt.find? (← getEnv) n | return none
  unless info.declNames.contains n && !info.declNames.isEmpty &&
      info.fixpointType.size == info.declNames.size &&
      info.fixpointType.all (fun k => k matches .partialFixpoint) do return none
  return some (n, info.declNames)

/-- One constructor-decided conditional view. Only its condition is simplified, with core
reflexivity/discrimination; no caller/program equations, local facts, goal walk or run cache.
The selected branch is returned with its equality proof and is never simplified here. -/
def recConditionalView? (x : Expr) : MetaM (Option Simp.Result) := do
  unless x.isAppOfArity ``ite 5 || x.isAppOfArity ``dite 5 do return none
  if (x.getArg! 1).hasExprMVar then return none
  let original := (x.collectMVars {}).result
  withNewMCtxDepth do
    let thms ← ({} : SimpTheorems).addConst ``eq_self
    let ctx ← Simp.mkContext
      (config := { contextual := false, autoUnfold := false, arith := false })
      (simpTheorems := #[thms])
    let m := fsymMethods #[]
    let methods : Simp.Methods := { m with
      pre := fun e => do
        if (← recMember? e).isSome then return .done { expr := e }
        m.pre e
      post := fun e => do
        match ← _root_.reduceCtorEq e with
        | .continue none => m.post e
        | step => return step
      discharge? := fun _ => return none }
    let (step, _) ← Simp.SimpM.run ctx {} methods do
      if x.isAppOfArity ``ite 5 then _root_.reduceIte x else _root_.reduceDIte x
    let result? := match step with
      | .done r | .visit r | .continue (some r) => some r
      | .continue none => none
    let some r := result? | return none
    let expr ← instantiateMVars r.expr
    let proof ← instantiateMVars (← r.getProof' x)
    if ((expr.collectMVars {}).result ++ (proof.collectMVars {}).result).any
        (fun m => !original.contains m) then return none
    return some { expr, proof? := some proof }

/-- Expose aliases/lifts and constructor-decided dispatch while retaining every nondefinitional
equality. Actual members and ordinary program nodes are boundaries, never unfolded here. -/
partial def recCommandView (x : Expr) : MetaM Simp.Result := do
  let x := x.consumeMData.headBeta
  if (← recMember? x).isSome then return { expr := x }
  if x.isAppOfArity ``StateT.lift 5 || x.isAppOfArity ``ConcM.liftMem 3 then
    let r ← recCommandView x.appArg!
    let proof ← mkCongrArg x.appFn! (← r.getProof' x.appArg!)
    return { expr := mkApp x.appFn! r.expr, proof? := some proof }
  if x.isAppOfArity ``Bind.bind 6 then return { expr := x }
  if (← matchMatcherApp? x).isSome then
    let .reduced y ← reduceMatcher? x | return { expr := x }
    if y == x then return { expr := x }
    return ← recCommandView y
  if let some r ← recConditionalView? x then
    return ← r.mkEqTrans (← recCommandView r.expr)
  let some ry ← unfoldCmd x | return { expr := x }
  if ry.expr == x then return { expr := x }
  ry.mkEqTrans (← recCommandView ry.expr)

/-- Inspection only. Every actual goal/contract rewrite uses recCommandView's retained proof. -/
def recCommandHead (x : Expr) : MetaM Expr := do
  reduceCtorProjs (← recCommandView x).expr

/-- An unknown initial conditional is deliberately unsupported; do not turn it into ordinary
walking after discovering contracts through its constructor-specialized branches. -/
partial def recUnknownConditional (x : Expr) : Bool :=
  if x.isAppOfArity ``StateT.lift 5 || x.isAppOfArity ``ConcM.liftMem 3 then
    recUnknownConditional x.appArg!
  else if x.isAppOfArity ``StateT.run 5 then recUnknownConditional (x.getArg! 3)
  else x.isAppOfArity ``ite 5 || x.isAppOfArity ``dite 5

/-- Instantiate exactly the registered equation at the command's root. Unlike an expression-
change test, this also consumes `f a = f a`. Its proof is transported by `rewriteCmd` later. -/
partial def recEntryEquation? (x : Expr) (members : Array Name) :
    MetaM (Option (Expr × Expr)) := do
  let r ← recCommandView x
  let head := r.expr
  let found ← if head.isAppOfArity ``StateT.lift 5 || head.isAppOfArity ``ConcM.liftMem 3 then do
      let some (y, e) ← recEntryEquation? head.appArg! members | return none
      pure (some (mkApp head.appFn! y, ← mkCongrArg head.appFn! e))
    else if head.isAppOfArity ``StateT.run 5 then do
      let p := head.getArg! 3
      let some (y, e) ← recEntryEquation? p members | return none
      let r ← congrAt (fun z => mkAppN head.getAppFn (head.getAppArgs.set! 3 z)) p
        { expr := y, proof? := some e }
      pure (some (r.expr, ← r.getProof' head))
    else do
      let .const n _ := head.getAppFn | return none
      unless members.contains n do return none
      let some eqn ← getUnfoldEqnFor? n | return none
      let pf ← mkConstWithFreshMVarLevels eqn
      let (args, _, ty) ← forallMetaTelescope (← inferType pf)
      unless ty.isAppOfArity ``Eq 3 do return none
      unless ← withReducible (isDefEq (ty.getArg! 1) head) do return none
      let pf ← instantiateMVars (mkAppN pf args)
      let rhs ← instantiateMVars (ty.getArg! 2)
      if pf.hasExprMVar || rhs.hasExprMVar then return none
      pure (some (rhs, pf))
  let some (body, eq) := found | return none
  return some (body, ← mkEqTrans (← r.getProof' x) eq)

/-- **The step of a registered loop whose body is a member of a recursive group** (a
`partial_fixpoint`, which `unfoldCmd` leaves): the body `(B xs).run s`, once, by its unfold
equation. Only the body whose step this path has entered (`loopBody`): a call of the group in it,
`B` again included, needs a contract. -/
def groupBody? (x : Expr) : TacticM (Option Simp.Result) := do
  let some B ← (← caches).loopBody.get | return none
  if (← recMember? (mkConst B)).isNone then return none
  let some (y, e) ← recEntryEquation? x #[B] | return none
  return some { expr := y, proof? := some e }

def isThrow (c : Expr) : Bool :=
  c.isAppOf ``MonadExcept.throw || c.isAppOf ``MonadExceptOf.throw || c.isAppOf ``throwThe

/-! ## Returns -/

/-- `∀ r, X' r → X r` for the simp result `X'` of `X` (`imp_eq` of its proof; without one,
of `rfl`: definitionally). -/
def impOfResult (X : Expr) (r : Simp.Result) : MetaM Expr := do
  match r.proof? with
  | some pf => mkAppM ``imp_eq #[← mkEqSymm pf]
  | none => return mkApp3 (mkConst ``imp_eq) r.expr X (← rflResult.rflProof r.expr X)

/-- `p : ∀ r, A r → X' r` as `∀ r, A r → X r`, for the simp result `X'` of `X`. -/
def impToOrig (p X : Expr) (r : Simp.Result) : MetaM Expr := do
  if r.expr == X then return p
  mkAppM ``imp_trans #[p, ← impOfResult X r]

/-- `p : ∀ r, X r → B r` as `∀ r, X' r → B r`, for the simp result `X'` of `X`. -/
def impFromResult (X : Expr) (r : Simp.Result) (p : Expr) : MetaM Expr := do
  if r.expr == X then return p
  mkAppM ``imp_trans #[← impOfResult X r, p]

/-- `Q` with its existentials opened by fresh witnesses: `(Qi, pf : ∀ r, Qi r → Q r)`. -/
partial def instQ (e : Expr) (fuel : Nat := 64) : TacticM (Expr × Expr) := do
  let e := e.consumeMData.headBeta
  let refl := fun e => mkAppOptM ``imp_refl #[e]
  if fuel == 0 then return (e, ← refl e)
  if e.isAppOfArity sepN 2 then
    let (a, pa) ← instQ e.appFn!.appArg! (fuel - 1)
    let (b, pb) ← instQ e.appArg! (fuel - 1)
    return (mkSep a b, ← mkAppM ``imp_sep #[pa, pb])
  if e.isAppOfArity exN 2 then
    let F := e.appArg!
    let w ← mkFreshExprMVar (← whnfD (← inferType F)).bindingDomain!
    let (b, pb) ← instQ (mkApp F w).headBeta (fuel - 1)
    return (b, ← mkAppOptM ``imp_ex #[b, none, F, w, pb])
  if e.isAppOfArity liftN 1 then return (e, ← refl e)
  if e.isAppOfArity ``ite 5 then
    let some (pf, br) ← decideIte e false | return (e, ← refl e)
    let (b, pb) ← instQ br (fuel - 1)
    return (b, ← impToOrig pb e { expr := br, proof? := some pf })
  -- (an atom that a caller's update produces: the update's, ledger #43)
  if let .const c _ := e.getAppFn then
    let cs ← caches
    if !(← cs.updUnfold.get) && (← cs.updHeads.get).contains c then return (e, ← refl e)
  let r ← unfoldAtom e
  if r.expr == e then return (e, ← refl e)
  let (b, pb) ← instQ r.expr (fuel - 1)
  -- (`r.expr` is `e` unfolded: by `unfoldAtom`'s proof, else definitionally)
  return (b, ← impToOrig pb e r)

/-- The nesting bound of the planner's constructor folds (`closeEntail`): a repetition folds one
node into a list, a loop's entry an empty list next to it. -/
def maxCtorFolds : Nat := 2

/-- The arguments of a recursive type (a list; `recCaseType?`) that the atom `a` is stuck on,
among those `keep` picks (a variable to split, `ghostSplit?`; an unknown to fold,
`stuckUnknown?`): `a` does not unfold, its definition being by cases on them (`lseg X cur none
zs`); never an `@[fsym_atom]`, a fact or an existential. `a` is unfolded only when an argument
is picked. -/
def stuckRecArgs (a : Expr) (keep : Expr → MetaM Bool) : MetaM (Array Expr) := do
  let .const c _ := a.getAppFn | return #[]
  if isFsymAtom (← getEnv) c || a.isAppOf liftN || a.isAppOf exN then return #[]
  let ds ← a.getAppArgs.filterM fun d => do
    unless ← keep d do return false
    return (← recCaseType? (← inferType d)).isSome
  if ds.isEmpty || (← unfoldAtom a).expr != a then return #[]
  return ds

/-- The variables of a recursive type (a list) that the atom `a` is stuck on (`stuckRecArgs`): an
argument itself (`lseg X cur none zs`), or one in it (`Chain (ns.map f) cur`, a list that evaluates
by the cases of `ns`). -/
def stuckRecVars (a : Expr) : MetaM (Array Expr) := do
  let mut out := #[]
  for d in ← stuckRecArgs a (pure ·.hasFVar) do
    for f in (Lean.collectFVars {} d).fvarIds do
      let f := mkFVar f
      if !out.contains f && (← recCaseType? (← inferType f)).isSome then out := out.push f
  return out

/-- The unfolded assertion `e` is `False` by its constructors: a fact `False`, or an equation of
two different constructors (`none = some p`), also under its existentials. -/
partial def clashAssn (e : Expr) : MetaM Bool := do
  (atoms e).anyM fun a => do
    if a.isAppOfArity liftN 1 then return ← clashFact a.appArg!
    unless a.isAppOfArity exN 2 do return false
    let F := a.appArg!
    withLocalDeclD `x (← whnfD (← inferType F)).bindingDomain! fun x =>
      clashAssn (mkApp F x).headBeta
where
  clashFact (φ : Expr) : MetaM Bool := do
    let φ ← whnfR φ
    if φ.isConstOf ``False then return true
    if φ.isAppOfArity ``And 2 then
      return (← clashFact (φ.getArg! 0)) || (← clashFact (φ.getArg! 1))
    let some (_, l, r) := φ.eq? | return false
    let (l, r) := (← whnfR l, ← whnfR r)
    return (← isCaseCtorApp l) && (← isCaseCtorApp r) && l.getAppFn != r.getAppFn

/-- An unknown `?m` of a recursive type (a list; not `Nat`, which is arithmetic) that an atom of
`Q` is stuck on (its definition is by cases on it: `lseg X hd tl ?m` does not unfold), with the
atom and its type's constructors and parameters: the planner's constructor fold (`closeEntail`). -/
def stuckUnknown? (Q : Expr) : MetaM (Option (MVarId × Expr × List Name × Array Expr)) := do
  for a in atoms (← instantiateMVars Q) do
    let ds ← stuckRecArgs a fun d => do
      let .mvar m := d | return false
      return !(← m.isAssigned)
    let some d := ds[0]? | continue
    let some (ii, args) ← recCaseType? (← inferType d) | continue
    return some (d.mvarId!, a, ii.ctors, args.extract 0 ii.numParams)
  return none

/-! ## Updates into a postcondition: the planner -/

/-- Screen local equations for syntactic cycles. Recheck every right side because a
new rule can create a redex inside an old term (`x = f y`, `f z = x`, then `y = z`).
`Expr.replace` shares repeated subterms. Conservatively decline competing rewrites
of the same term and chains that do not stabilize within the traversal budget. -/
def cyclicRewrite (rules : Array (Expr × Expr)) : Bool := Id.run do
  let mut rewrites : Std.HashMap Expr Expr := {}
  for (l, r) in rules do
    if let some prev := rewrites.get? l then
      if prev != r then return true
    rewrites := rewrites.insert l r
  for (l, r) in rules do
    let mut e := r
    for i in [:rules.size + 1] do
      -- (no redex, so not `l` either: the common case)
      if (e.find? rewrites.contains).isNone then break
      if (e.find? (· == l)).isSome then return true
      -- Simplify inner redexes first, as simp does. A rule for `f y` must not
      -- mask the redex `f z` created when `y` simplifies to `z`.
      let next := e.replace fun x => do
        let value ← rewrites.get? x
        guard (x.find? (fun y => y != x && rewrites.contains y)).isNone
        return value
      if next == e then break
      if i == rules.size then return true
      e := next
  return false

/-- Local equations are facts even when unsafe as forward rewrites. Keep the first
direction in context order and skip an equation that would close a syntactic cycle.
Once per run for the same equations: each fact of a stop is normalized with them. -/
private def localRewrites (hs : Array FVarId) : MetaM SimpTheorems := do
  let key ← hs.mapM fun h => return (h, ← instantiateMVars (← h.getType))
  let ref := (← caches).rewrites
  if let some thms := (← ref.get).find? key then return thms
  let mut thms : SimpTheorems := {}
  let eqs := key.map fun (_, ty) => ty.eq?.map fun (_, lhs, rhs) => (lhs, rhs)
  -- The common acyclic context needs only one pass over the equations.
  let screen := cyclicRewrite (eqs.filterMap id)
  let mut rules := #[]
  for h in hs, eq in eqs do
    if screen then
      if let some rule := eq then
        let next := rules.push rule
        if cyclicRewrite next then continue
        rules := next
    thms ← thms.add (.fvar h) #[] (mkFVar h)
  ref.modify (·.insert key thms)
  return thms

/-- The pointer equality fallback after arithmetic normalization. -/
private def closePtrField (g : MVarId) : TacticM Bool := do
  let gs ← withoutRecover <| evalTacticAt (← `(tactic| simp only [fsym_arith] at *)) g
  for sg in gs do
    let closed ← sg.withContext do
      let thms ← simpOnlyBuiltins.foldlM (·.addConst ·) (← localRewrites (← getPropHyps))
      let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
      return (← simpTarget sg ctx).1.isNone
    unless closed do return false
  return true

/-- An equation of the solver's simp set (`fsym_arith`) rewrites the head of `e` (its key's root,
`DiscrTree.getMatch`). -/
def headKeyed (e : Expr) : MetaM Bool := do
  let .const c _ := e.getAppFn | return false
  if (← getEnv).isConstructor c then return false
  (← arithSimpCtx).1.simpTheorems.anyM fun thms => do
    let ts := (← thms.pre.getMatch e) ++ (← thms.post.getMatch e)
    return ts.any fun (t : SimpTheorem) => match t.keys[0]? with
      | some (DiscrTree.Key.const c' _) => c' == c
      | _ => false

/-- The value `e` in its normal form in the solver's simp set, if that differs: only a head that an
equation of the set rewrites (`headKeyed`: the planner's match runs on every pair of atoms of a
head, and a simp run on a head no equation names is wasted), and not a number, which is the
solver's, unless it is an item of a collection (`#v[a, b][i]`, in normal form `[a, b][i]`, ledger
#literal-vector-item-atoms). `keyed := false`: of any head. The unknowns of `e` stay as they are (a new
metavariable depth: simp never assigns them). -/
def headNorm? (e : Expr) (keyed := true) : MetaM (Option Simp.Result) := do
  if keyed then unless ← headKeyed e do return none
  let ty ← whnfR (← inferType e)
  if ty.isSort || !isItemRead e &&
      (ty.isConstOf ``Nat || ty.isConstOf ``Int || ty.isAppOfArity ``BitVec 1) then return none
  let s ← saveState
  try
    let (ctx, procs) ← arithSimpCtx
    let r ← withNewMCtxDepth do
      let r := (← fsimp e ctx procs).1
      return { r with expr := ← instantiateMVars r.expr, proof? := ← r.proof?.mapM instantiateMVars }
    if r.expr == e then return none
    return some r
  catch _ => s.restore; return none

/-- Prove `x = y`: pointers by block and offset, numbers by arithmetic, applications of one
function by congruence (one level at a time), different functions at their reducible head normal
forms, lists in the normal form of lists, else item by item on it (`normal`: `x` and `y` are parts
of that form). -/
partial def proveEqGoal (g : MVarId) (depth : Nat := 2) (fuel : Nat := 12) (normal := false) :
    TacticM Bool := g.withContext do
  if fuel == 0 then return false
  let t ← instantiateMVars (← g.getType)
  let some (ty, x, y) := t.eq? | return false
  if ← withReducibleAndInstances (isDefEq x y) then
    g.assign (← mkEqRefl x); return true
  -- (most pointers of a state: told apart by their terms, before the facts are searched)
  if (← whnfR ty).isConstOf ``Zig.Ptr then
    if ← ptrsApart x y then return false
  -- an equation of the context, either way round
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some (_, l, r) := (← instantiateMVars d.type).eq? | continue
    if (← withReducible (isDefEq l x)) && (← withReducible (isDefEq r y)) then
      g.assign d.toExpr; return true
    if (← withReducible (isDefEq l y)) && (← withReducible (isDefEq r x)) then
      g.assign (← mkEqSymm d.toExpr); return true
  -- an equation under an arithmetic premise of the context
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.isArrow do continue
    let some (_, l, r) := ty.bindingBody!.eq? | continue
    let flip ← if (← withReducible (isDefEq l x)) && (← withReducible (isDefEq r y)) then pure false
      else if (← withReducible (isDefEq l y)) && (← withReducible (isDefEq r x)) then pure true
      else continue
    let hφ ← mkFreshExprMVar ty.bindingDomain!
    trace[fsym] "eq: premise {ty.bindingDomain!}"
    unless ← arith hφ.mvarId! (quick := true) do continue
    trace[fsym] "eq: premise proved"
    let e := mkApp d.toExpr (← instantiateMVars hφ)
    g.assign (← if flip then mkEqSymm e else pure e); return true
  -- through an equation `l = y` of the context: `x = l` (of a type without arithmetic)
  if depth > 0 then
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let some (_, l, r) := (← instantiateMVars d.type).eq? | continue
      for (l, r, flip) in [(l, r, false), (r, l, true)] do
        unless ← withReducible (isDefEq r y) do continue
        if l == x then continue
        let s ← saveState
        let m ← mkFreshExprMVar (← mkEq x l)
        if ← proveEqGoal m.mvarId! (depth - 1) (fuel - 1) then
          let e ← if flip then mkEqSymm d.toExpr else pure d.toExpr
          g.assign (← mkEqTrans (← instantiateMVars m) e); return true
        s.restore
  let ty ← whnfR ty
  if ty.isConstOf ``Zig.Ptr then
    -- (offsets that the facts tell apart: not equal, without the tactic's `simp … at *` over
    -- the whole context, a join's probe of every pair of regions of a block, ledger #60)
    let ne ← mkAppM ``Ne #[← mkAppM ``Zig.Ptr.off #[x], ← mkAppM ``Zig.Ptr.off #[y]]
    let s ← saveState
    if !(← instantiateMVars ne).hasMVar && (← arith (← mkFreshExprMVar ne).mvarId! (quick := true)) then
      s.restore; return false
    -- (the blocks and the offsets equal; the solver as a probe: an equation of two offsets in
    -- blocks of unknown addresses, which the case facts do not decide, ledger #probe-case-budget)
    try
      for sg in ← g.apply (mkConst ``Zig.Auto.ptr_ext') do
        if ← closeWith sg (← `(tactic| rfl)) then continue
        if ← arithCore sg (budget := true) then continue
        unless ← closePtrField sg do
          s.restore; return false
      return true
    catch _ => s.restore; return false
  if ty.isConstOf ``Nat || ty.isConstOf ``Int then return ← arith g (quick := true)
  if ty.isAppOfArity ``BitVec 1 then
    if ← closeWith g (← `(tactic| (apply BitVec.eq_of_toNat_eq; fsym_arith))) then return true
  -- a ghost list (a list family's items, `(ys.reverse ++ []).reverse` against `ys`): equal in the
  -- normal form of lists (`List.append_nil`, `List.reverse_cons`, … are `fsym_arith`); and bytes
  -- (an undefined memset's `memsetBytes n none` against `Array.replicate … .undef`)
  if ty.isAppOfArity ``Array 1 then
    if ← closeWith g (← `(tactic| simp only [fsym_arith])) then return true
  if ty.isAppOfArity ``List 1 && !normal then
    let s ← saveState
    let gs? ← observing? <| withoutRecover <| evalTacticAt (← `(tactic| simp only [fsym_arith])) g
    match gs? with
    | some [] => return true
    | some [g'] =>
      -- (the items equal up to arithmetic only, `tr ++ [w x, e]` from the state's
      -- `tr ++ [w x] ++ [e]` against `tr ++ [w c, e]`: the two sides in one shape)
      if (← instantiateMVars (← g'.getType)) != t then
        if ← proveEqGoal g' depth (fuel - 1) (normal := true) then return true
    | _ => pure ()
    s.restore
  let (fx, fy) := (x.getAppFn, y.getAppFn)
  -- (a constant's applications, or a local function's: a caller's `tok : Ptr → … → FAssn`)
  unless (fx.isConst || fx.isFVar) && fx == fy && x.getAppNumArgs == y.getAppNumArgs do
    -- a reducible head (an abbreviation of an event, `wr c` against `.write a 32 x.toNat`)
    let (x', y') := (← whnfR x, ← whnfR y)
    if (x' != x || y' != y) && sameHead x' y' then
      let s ← saveState
      let g' ← g.replaceTargetDefEq (← mkEq x' y')
      if ← proveEqGoal g' depth (fuel - 1) normal then return true
      s.restore
    -- a user definition of a value (a struct value `hdr ptr len cap`) against its fields
    for (z, z₂, left) in [(x, y, true), (y, x, false)] do
      let .const c _ := z.getAppFn | continue
      if ← isLibrary c then continue
      let some rz ← unfold1Eq? z | continue
      let s ← saveState
      -- (`x = y` with `z` unfolded: `Eq` applied to the result, `unfold1Eq?`'s proof carried)
      let eqF := t.appFn!.appFn!
      let r ← congrAt (fun w => if left then mkApp2 eqF w z₂ else mkApp2 eqF z₂ w) z rz
      let g' ← applySimpResultToTarget g t r
      if ← proveEqGoal g' depth (fuel - 1) then return true
      s.restore
    return ← viaHeadNorm g x y depth fuel
  -- argument by argument (not `congr 1`, whose closing `rfl` unfolds at default transparency:
  -- `(writeBytes bs o w).size =?= bs.size` evaluated the bytes, 400k heartbeats a return, #46)
  let some pf ← congrArgs x y fun a b => do
      let m ← mkFreshExprMVar (← mkEq a b)
      -- (a list's rest at the same fuel: a list of any length)
      let rest := isListRest x a
      if ← proveEqGoal m.mvarId! depth (if rest then fuel else fuel - 1) normal then
        return some (← instantiateMVars m)
      -- (the rest of a list, item by item: its items were tried by evaluation)
      if rest && b.isAppOfArity ``List.cons 3 && a.isAppOfArity ``List.cons 3 then return none
      -- a value that is not a number (a list `[x, y].set 0 y` against `[y, y]`): equal by
      -- evaluation, as `congr 1`'s `rfl` did (numbers are the solver's: their unfolding is
      -- what cost, #46)
      let ty ← whnfR (← inferType a)
      if ty.isConstOf ``Nat || ty.isConstOf ``Int || ty.isAppOfArity ``BitVec 1 then return none
      unless ← withDefault (isDefEq a b) do return none
      return some (← mkEqRefl a)
    | return ← viaHeadNorm g x y depth fuel
  g.assign pf
  return true
where
  /-- `x = y` by the normal forms of the two values (`headNorm?`): the items `#v[a, b][i]` and
  `[a, b][i]`, whose collections have two types. -/
  viaHeadNorm (g : MVarId) (x y : Expr) (depth fuel : Nat) : TacticM Bool := do
    -- (lists and bytes: compared in that form already)
    let ty ← whnfR (← inferType x)
    if ty.isAppOfArity ``List 1 || ty.isAppOfArity ``Array 1 then return false
    let (rx?, ry?) := (← headNorm? x, ← headNorm? y)
    if rx?.isNone && ry?.isNone then return false
    let t ← instantiateMVars (← g.getType)
    let r ← Simp.mkCongr (← Simp.mkCongrArg t.appFn!.appFn! (rx?.getD { expr := x }))
      (ry?.getD { expr := y })
    let s ← saveState
    if ← proveEqGoal (← applySimpResultToTarget g t r) depth (fuel - 1) then return true
    s.restore; return false

def proveEq (x y : Expr) : TacticM (Option Expr) := do
  if x == y then return some (← mkEqRefl x)
  let m ← mkFreshExprMVar (← mkEq x y)
  let s ← saveState
  if ← proveEqGoal m.mvarId! then return some (← instantiateMVars m)
  s.restore; return none

/-- A constructor of the pattern `q` (with metavariables) against a value `p` that is not one (an
existential's list `[?w₀, ?w₁]` against the state's `([w₀, w₁].set 0 x).set (1#64).toNat y`, a
store's post): `p`'s head normal form with `q`'s constructor at its head, evaluated within a
budget (an evaluation that does not stop early, of bytes or a decoding, fails); not a number: the
solver's (ledger #atom-args-normal-form). -/
def ctorHnf? (q p : Expr) : MetaM (Option Expr) := do
  let .const c _ := q.getAppFn | return none
  unless q.hasExprMVar && (← getEnv).isConstructor c do return none
  let ty ← whnfR (← inferType p)
  if ty.isConstOf ``Nat || ty.isConstOf ``Int || ty.isAppOfArity ``BitVec 1 then return none
  let some p' ← withBudget probeCaseBudget (some <$> whnfD p) | return none
  return if p'.getAppFn.isConstOf c && p'.getAppNumArgs == q.getAppNumArgs then some p' else none

/-- A closed form with unknowns (an invariant's array `arrMove ?w x₀ d x₀` at its loop's entry,
ledger #p09-closed-form-entry): its normal form (`headNorm?`; there the closed form's entry
equation `arrMove_self`), if that has no unknown of its own; the caller proves the match it gives
(`proveEq` normalizes the same way). -/
def closedFormNorm? (q : Expr) : MetaM (Option Expr) := do
  unless q.hasExprMVar do return none
  let s ← saveState
  let some r ← headNorm? q | return none
  let ms ← getMVars q
  if !(← getMVars r.expr).all ms.contains then s.restore; return none
  return some r.expr

/-- Unify a pattern atom `q` (with metavariables) with `p` argument by argument; a
`BitVec.ofNat w ?m` against a value `v` takes `?m := v.toNat`; a closed form with unknowns is
read in its normal form (`closedFormNorm?`). Arguments that still differ must be provably equal
(checked by the caller). -/
partial def matchArgs (q p : Expr) : MetaM Bool := do
  let q ← instantiateMVars q
  if q.isAppOfArity ``BitVec.ofNat 2 && q.appArg!.isMVar && !p.isAppOfArity ``BitVec.ofNat 2 then
    let v ← mkAppM ``BitVec.toNat #[p]
    return ← isDefEq q.appArg! v
  if ← withReducibleAndInstances (isDefEq q p) then return true
  -- (a constant's application, or a local function's: a caller's `tok : Ptr → … → FAssn`)
  if (q.getAppFn.isConst || q.getAppFn.isFVar) && q.getAppFn == p.getAppFn &&
      q.getAppNumArgs == p.getAppNumArgs then
    let s ← saveState
    if ← (q.getAppArgs.zip p.getAppArgs).allM fun (x, y) => matchArgs x y then return true
    s.restore
    -- (one head at two types, the items `#v[a, b][i]` and `[a, b][i]`: by their normal forms)
    unless ← headKeyed q do return false
  -- a constructor of the pattern against the value's head normal form (`ctorHnf?`); the caller
  -- proves the match (`proveEq`)
  if let some p' ← ctorHnf? q p then return ← matchArgs q p'
  if let some q' ← closedFormNorm? q then return ← matchArgs q' p
  if q.hasExprMVar && isItemRead q then
    if let some p' ← headNorm? p then return ← matchArgs q p'.expr
  -- (an unknown list next to items that the normal form takes away: `?xs ++ ys.take 0`, the items at a loop's
  -- entry, is `?xs`)
  if q.hasExprMVar && q.isAppOfArity ``HAppend.hAppend 6 && (q.getArg! 2).isAppOfArity ``List 1 then
    if let some q' ← headNorm? q (keyed := false) then return ← matchArgs q'.expr p
  return !q.hasExprMVar && !(← inferType q).isSort

/-- The planner's state: the atoms of the resource and `EUpd P₀ (sepOf ats)`. -/
structure St where
  ats : Array Expr
  pf : Expr

def St.init (P : Expr) : TacticM St := do
  let ats := atoms P
  return { ats, pf := ← mkAppM ``atom_eq #[← acEq P (sepOf ats)] }

/-- Replace the atoms at `idx` by `outs` (nonempty) by `h : EUpd (sepOf consumed) (sepOf outs)`. -/
def St.step (st : St) (idx : Array Nat) (outs : Array Expr) (h : Expr) : TacticM St := do
  let X := sepOf (idx.map (st.ats[·]!))
  let rest := ((List.range st.ats.size).filter (! idx.contains ·)).toArray.map (st.ats[·]!)
  let newAts := outs ++ rest
  let cur := sepOf st.ats
  let loc ← if rest.isEmpty then
      mkAppM ``eupd_ac #[h, ← acEq cur X, ← acEq (sepOf outs) (sepOf newAts)]
    else
      let R := sepOf rest
      mkAppM ``eupd_frame_ac #[h, ← acEq cur (mkSep X R), ← acEq (mkSep (sepOf outs) R) (sepOf newAts)]
  return { ats := newAts, pf := ← mkAppM ``EUpd.trans #[st.pf, loc] }

def proveArith (ty : Expr) (quick := false) (cases := true) : TacticM (Option Expr) := do
  let m ← mkFreshExprMVar ty
  if ← arith m.mvarId! quick cases then return some (← instantiateMVars m)
  trace[fsym] "arith failed: {ty}"
  return none

/-! ### Range laws (`@[fsym_plan]`)

A range law `X … lo m … ⋆ X … m hi … = X … lo hi …` (`RangeLaw`, e.g. `bclaim_split`) lets the
planner treat the atoms of `X` like regions without bytes: an atom of the postcondition is carved
out of a state atom that covers it (the law twice, backwards), adjacent state atoms are joined
first when none covers it (the law forwards). The law's hypotheses are bounds, proved by the
arithmetic solver. -/

/-- `x` with its range bounds replaced by `lo` and `hi`. -/
def RangeLaw.withBounds (law : RangeLaw) (x lo hi : Expr) : Expr :=
  mkAppN x.getAppFn ((x.getAppArgs.set! law.lo lo).set! law.hi hi)

/-- `x` is an atom of the law's head with the law's arity. -/
def RangeLaw.args? (law : RangeLaw) (x : Expr) : Option (Array Expr) :=
  if x.isAppOf law.head && law.lo < x.getAppNumArgs && law.hi < x.getAppNumArgs then
    some x.getAppArgs else none

/-- A planner's law `decl` instantiated: its statement's sides are unified by `unify` (the left
side, the right side), and the hypotheses left are proved by the arithmetic solver. -/
def instLaw (decl : Name) (unify : Expr → Expr → TacticM Bool) : TacticM (Option Expr) := do
  let lem ← mkConstWithFreshMVarLevels decl
  let (args, _, ty) ← forallMetaTelescopeReducing (← inferType lem)
  let some (_, l, r) := ty.eq? | return none
  unless ← unify l r do return none
  for x in args do
    if (← x.mvarId!.isAssigned) then continue
    let xty ← instantiateMVars (← inferType x)
    unless ← isProp xty do return none
    let some h ← proveArith xty (quick := true) | return none
    x.mvarId!.assign h
  let h ← instantiateMVars (mkAppN lem args)
  if h.hasExprMVar then return none
  return some h

/-- The law's instance `X lo m ⋆ X m hi = X lo hi` with `X lo hi` unified with `whole` and the
split point `m`; the hypotheses are proved by the arithmetic solver. -/
def RangeLaw.inst (law : RangeLaw) (whole m : Expr) : TacticM (Option Expr) :=
  instLaw law.decl fun lhs c =>
    withReducible (isDefEq c whole) <&&>
      withReducible (isDefEq lhs.appFn!.appArg!.getAppArgs[law.hi]! m)

/-- The atom `q` (bounds `qlo`, `qhi`) carved out of an unreserved state atom that covers it:
`X lo hi` becomes `X lo qlo ⋆ X qlo qhi ⋆ X qhi hi`. -/
def carveRange (law : RangeLaw) (st : St) (q : Expr) (reserved : Array Expr) :
    TacticM (Option (St × Expr)) := do
  let some qa := law.args? q | return none
  let (qlo, qhi) := (qa[law.lo]!, qa[law.hi]!)
  for i in [0:st.ats.size] do
    let x := st.ats[i]!
    if reserved.contains x then continue
    let some xa := law.args? x | continue
    let s0 ← saveState
    try
      unless ← withReducible (isDefEq (law.withBounds x qlo qhi) q) do throwError "other arguments"
      let some _ ← proveArith (← mkAppM ``LE.le #[qlo, qhi]) (quick := true) | throwError "range"
      let some h1 ← law.inst x qlo | throwError "split at {qlo}"
      let rest := law.withBounds x qlo xa[law.hi]!
      let some h2 ← law.inst rest qhi | throwError "split at {qhi}"
      let st ← st.step #[i] #[law.withBounds x xa[law.lo]! qlo, rest] (← mkAppM ``atom_eq #[← mkEqSymm h1])
      let mid := law.withBounds x qlo qhi
      let st ← st.step #[1] #[mid, law.withBounds x qhi xa[law.hi]!] (← mkAppM ``atom_eq #[← mkEqSymm h2])
      return some (st, mid)
    catch ex =>
      trace[fsym] "range carve ({law.decl}): {ex.toMessageData}"
      s0.restore
  return none

/-- Join two unreserved adjacent state atoms of the law's head (the second from the first's end). -/
def joinRanges (law : RangeLaw) (st : St) (reserved : Array Expr) : TacticM (Option St) := do
  for i in [0:st.ats.size] do
    let x := st.ats[i]!
    if reserved.contains x then continue
    let some xa := law.args? x | continue
    for j in [0:st.ats.size] do
      let y := st.ats[j]!
      if i == j || reserved.contains y then continue
      let some ya := law.args? y | continue
      unless law.withBounds x ya[law.lo]! ya[law.hi]! == y do continue
      let s0 ← saveState
      try
        let m := xa[law.hi]!
        let some e ← proveArith (← mkEq ya[law.lo]! m) (quick := true) | throwError "adjacent"
        -- `y` restated from `x`'s end
        let y' := law.withBounds x m ya[law.hi]!
        let motive ← withLocalDeclD `z (← inferType m) fun z =>
          mkLambdaFVars #[z] (law.withBounds x z ya[law.hi]!)
        let st1 ← st.step #[j] #[y'] (← mkAppM ``atom_eq #[← mkCongrArg motive e])
        let some h ← law.inst (law.withBounds x xa[law.lo]! ya[law.hi]!) m | throwError "join"
        return some (← st1.step #[if i < j then i + 1 else i, 0] #[law.withBounds x xa[law.lo]! ya[law.hi]!]
          (← mkAppM ``atom_eq #[h]))
      catch ex =>
        trace[fsym] "range join ({law.decl}): {ex.toMessageData}"
        s0.restore
  return none

/-- **The range planner**: each determined atom of the postcondition whose head has a range law
is carved out of a state atom that covers it, joining adjacent state atoms when none covers it. -/
def planRanges (st : St) (qats : Array Expr) : TacticM St := do
  let laws := rangeLaws (← getEnv)
  if laws.isEmpty then return st
  let mut st := st
  let mut reserved : Array Expr := #[]
  for a in qats do
    let a ← instantiateMVars a
    let some law := laws.find? (a.isAppOf ·.head) | continue
    if a.hasExprMVar || (law.args? a).isNone then continue
    if st.ats.any (fun x => x == a && !reserved.contains x) then reserved := reserved.push a; continue
    let mut done := false
    for _ in [0:16] do
      if let some (st', x) ← carveRange law st a reserved then
        st := st'; reserved := reserved.push x; done := true; break
      let some st' ← joinRanges law st reserved | break
      st := st'
    unless done do trace[fsym] "ranges: no atom of the state covers {a}"
  return st

/-! ### Sum laws (`@[fsym_plan]`)

A sum law `X … (a + b) … = X … a … ⋆ X … b …` (`SumLaw`: `credits_add`, `spent_add`) lets the
planner count the atoms of `X`: for an atom `X n` of the postcondition that the state does not hold
as stated, the state's atoms of `X` (with the same other arguments) are joined into one `X c` (the
law backwards), and `X n` is split off it (the law forwards), `X c ⟶ X n ⋆ X r`. The rest `r` is
`c` without the addends of `n` when they are among `c`'s (numerals as one sum), else `c - n` when
the arithmetic solver proves `n ≤ c`. So a call's credits come out of the credits held, and the
receipts of several calls are one sum. Where the state holds no atom of `X`, an atom `X n` with `n = 0`
is nothing by the head's zero (`X 0 = emp`, `spent_zero`): the receipts at the entry of a loop, whose
invariant counts them. An unknown in a count is first the number that a fact of the postcondition gives it
(`assignCounts`). -/

/-- `x` with its count replaced by `n`. -/
def SumLaw.withCount (law : SumLaw) (x n : Expr) : Expr :=
  mkAppN x.getAppFn (x.getAppArgs.set! law.arg n)

/-- The count of `x`, an atom of the law's head. -/
def SumLaw.count? (law : SumLaw) (x : Expr) : Option Expr :=
  if x.isAppOf law.head && law.arg < x.getAppNumArgs then some (x.getArg! law.arg) else none

/-- The law's instance `X (a + b) = X a ⋆ X b` for the atom `x`'s other arguments, with its left
side; the hypotheses are proved by the arithmetic solver. -/
def SumLaw.inst (law : SumLaw) (x a b : Expr) : TacticM (Option (Expr × Expr)) := do
  let parts := mkSep (law.withCount x a) (law.withCount x b)
  let some h ← instLaw law.decl fun l r => withReducible (isDefEq (if law.symm then l else r) parts)
    | return none
  let h ← if law.symm then mkEqSymm h else pure h
  let some (_, whole, _) := (← instantiateMVars (← inferType h)).eq? | return none
  return some (whole, h)

/-- The addends of a sum of natural numbers: its terms that are no numerals, and the sum of its
numerals. -/
partial def natAddends (e : Expr) : Array Expr × Nat :=
  match e.nat? with
  | some k => (#[], k)
  | none =>
    if e.isAppOfArity ``HAdd.hAdd 6 then
      let (xs, k) := natAddends (e.getArg! 4)
      let (ys, l) := natAddends (e.getArg! 5)
      (xs ++ ys, k + l)
    else (#[e], 0)

/-- `c - n` by the addends, when those of `n` are among those of `c`: `(a + f x + 3) - (f x + 1)`
is `a + 2`. -/
def natRest? (c n : Expr) : Option Expr := Id.run do
  let (cs, k) := natAddends c
  let (ns, l) := natAddends n
  if l > k then return none
  let mut rest := cs
  for a in ns do
    let some i := rest.idxOf? a | return none
    rest := rest.eraseIdx! i
  if k > l || rest.isEmpty then rest := rest.push (mkNatLit (k - l))
  return some (rest[1:].foldl mkNatAdd rest[0]!)

/-- The state atom at `i`, an atom `X c` of the law's head, restated at the equal count `n`
(`e : c = n`): the new atom is the state's first. -/
def St.recount (st : St) (law : SumLaw) (i : Nat) (n e : Expr) : TacticM St := do
  let x := st.ats[i]!
  let motive ← withLocalDeclD `z (mkConst ``Nat) fun z => mkLambdaFVars #[z] (law.withCount x z)
  st.step #[i] #[law.withCount x n] (← mkAppM ``atom_eq #[← mkCongrArg motive e])

/-- `X n` split off the state atom `X c` at `i`: `X n` is then the state's first atom, before the
rest `X r` (none when `c = n`). -/
def splitCount (law : SumLaw) (st : St) (i : Nat) (n : Expr) : TacticM (Option St) := do
  let x := st.ats[i]!
  let some c := law.count? x | return none
  let c ← instantiateMVars c
  let equal (quick : Bool) : TacticM (Option St) := do
    let some e ← proveArith (← mkEq c n) (quick := quick) | return none
    return some (← st.recount law i n e)
  -- (`e : c = n + r`)
  let split (r e : Expr) : TacticM (Option St) := do
    let some (whole, h) ← law.inst x n r | return none
    let some sum := law.count? whole | return none
    unless ← withReducible (isDefEq sum (mkNatAdd n r)) do return none
    let st ← st.recount law i sum (← mkExpectedTypeHint e (← mkEq c sum))
    return some (← st.step #[0] #[law.withCount x n, law.withCount x r] (← mkAppM ``atom_eq #[h]))
  -- the rest by the addends, else by the facts: a quick proof, then the whole solver (a count that a function
  -- of the items gives, at the next item: `atomCongr`)
  if let some r := natRest? c n then
    if r.nat? == some 0 then return ← equal true
    let some e ← proveArith (← mkEq c (mkNatAdd n r)) (quick := true) | return none
    return ← split r e
  let least (le : Expr) : TacticM (Option St) := do
    split (mkNatSub c n) (← mkEqSymm (← mkAppM ``Nat.add_sub_of_le #[le]))
  if let some st ← equal true then return some st
  if let some le ← proveArith (mkNatLE n c) (quick := true) then return ← least le
  -- `n ≤ c` first: a count that is too small costs one search
  let some le ← proveArith (mkNatLE n c) (quick := false) | return none
  if let some st ← equal false then return some st
  least le

/-- The state with the atom `a`, `X n`, where the head has a zero and the solver proves `n = 0`. -/
def zeroCount (law : SumLaw) (st : St) (a n : Expr) : TacticM St := do
  let some zero := zeroLaw? (← getEnv) law.head | throwError "the state holds none"
  let some e ← proveArith (← mkEq n (mkNatLit 0)) (quick := true) | throwError "the state holds none"
  let some h ← instLaw zero fun l _ => withReducible (isDefEq l (law.withCount a (mkNatLit 0)))
    | throwError "{zero} is not about {a}"
  let motive ← withLocalDeclD `z (mkConst ``Nat) fun z => mkLambdaFVars #[z] (law.withCount a z)
  let e ← mkEqTrans (← mkCongrArg motive e) h
  let cur := sepOf st.ats
  let ats := #[a] ++ st.ats
  let loc ← mkAppM ``eupd_ac #[← mkAppOptM ``zero_intro #[none, cur, e], ← mkEqRefl cur, ← acEq (mkSep a cur) (sepOf ats)]
  return { ats, pf := ← mkAppM ``EUpd.trans #[st.pf, loc] }

/-- The state's atoms of the law's head with the other arguments of `a` that no atom of `taken`
takes (one each). -/
def freeCounts (law : SumLaw) (st : St) (taken : Array Expr) (a : Expr) : Array Nat := Id.run do
  let mut left := taken
  let mut out := #[]
  for i in [0:st.ats.size] do
    let x := st.ats[i]!
    if let some j := left.idxOf? x then left := left.eraseIdx! j
    else if (law.count? x).isSome && law.withCount x (a.getArg! law.arg) == a then out := out.push i
  return out

/-- The free atoms (`freeCounts`) joined into one (the law backwards). -/
def joinCounts (law : SumLaw) (st : St) (taken : Array Expr) (a : Expr) : TacticM St := do
  let mut st := st
  let mut fr := freeCounts law st taken a
  while fr.size > 1 do
    let (x, y) := (st.ats[fr[0]!]!, st.ats[fr[1]!]!)
    let (some cx, some cy) := (law.count? x, law.count? y) | throwError "join"
    let some (whole, h) ← law.inst x cx cy | throwError "join of {x} and {y}"
    st ← st.step #[fr[0]!, fr[1]!] #[whole] (← mkAppM ``atom_eq #[← mkEqSymm h])
    fr := freeCounts law st taken a
  return st

/-- The conjuncts of a fact, through user definitions. -/
partial def conjuncts (φ : Expr) (fuel : Nat := 16) : MetaM (Array Expr) := do
  if fuel == 0 then return #[φ]
  let φ ← instantiateMVars φ
  let w ← whnfR φ
  if w.isAppOfArity ``And 2 then
    return (← conjuncts w.appFn!.appArg! (fuel - 1)) ++ (← conjuncts w.appArg! (fuel - 1))
  if let .const c _ := φ.getAppFn then
    unless ← isLibrary c do
      if let some u ← unfold1 φ then return ← conjuncts u (fuel - 1)
  return #[φ]

/-- Assign each unknown number that a fact of the postcondition `qats` gives (`⟪?n = e⟫`, the runs left of a
counted loop): a count that names it (`credits (R - (?n + 1))`) is then determined. -/
def assignCounts (qats : Array Expr) : MetaM Unit := do
  for a in qats do
    unless a.isAppOfArity liftN 1 do continue
    for φ in ← conjuncts a.appArg! do
      let some (ty, l, r) := φ.eq? | continue
      unless ty.isConstOf ``Nat do continue
      for (x, e) in [(l, r), (r, l)] do
        let (x, e) := (← instantiateMVars x, ← instantiateMVars e)
        if x.isMVar && !e.hasExprMVar then discard <| isDefEq x e

/-- **The sum planner**: each determined atom of the postcondition whose head has a sum law, and
that the state does not hold as stated, is split off the join of the state's atoms of that head
(with its other arguments) that no such atom takes. -/
def planSums (st : St) (qats : Array Expr) : TacticM St := do
  let laws := sumLaws (← getEnv)
  -- the determined atoms of the postcondition whose head has a sum law (mostly none)
  let counts := qats.filter fun a => laws.any (a.isAppOf ·.head)
  if ← counts.anyM fun a => return (← instantiateMVars a).hasExprMVar then assignCounts qats
  let qats ← counts.filterMapM fun a => do
    let a ← instantiateMVars a
    return if a.hasExprMVar then none else some a
  if qats.isEmpty then return st
  let mut st := st
  for law in laws do
    -- the state's atoms that the postcondition's atoms take, one each; `wants`: those it lacks
    let mut taken : Array Expr := #[]
    let mut wants : Array Expr := #[]
    for a in qats do
      if (law.count? a).isNone then continue
      if taken.count a < st.ats.count a then taken := taken.push a else wants := wants.push a
    for a in wants do
      let some n := law.count? a | continue
      let st0 := st
      let s0 ← saveState
      try
        st ← joinCounts law st taken a
        match (freeCounts law st taken a)[0]? with
        | some i =>
          let some st' ← splitCount law st i n | throwError "{st.ats[i]!} does not hold it"
          st := st'
        | none => st ← zeroCount law st a n
        taken := taken.push a
      catch ex =>
        trace[fsym] "sums ({law.decl}): {a}: {ex.toMessageData}"
        st := st0
        s0.restore
  return st

def regionArgs? (e : Expr) : Option (Array Expr) :=
  if e.isAppOfArity ``Zig.FAssn.up 1 && e.appArg!.isAppOfArity ``Zig.regionIn 6 then
    some e.appArg!.getAppArgs else none

/-- An explicitly undetermined assertion, also when substitution applied its unknown to locals.
The existing frame unifier still decides whether its exact leftover can be assigned. -/
def isAssnHole (e : Expr) : Bool := e.getAppFn.isMVar

def shareArgs? (e : Expr) : Option (Array Expr) :=
  if e.isAppOfArity ``Zig.bshare 4 then some e.getAppArgs else none

/-- The authority over a block's extent: `bauth b S K q`, or `bext b S K` (`q = Frac.one`). -/
def authArgs? (e : Expr) : Option (Array Expr) :=
  if e.isAppOfArity ``Zig.bauth 4 then some e.getAppArgs
  else if e.isAppOfArity ``Zig.bext 3 then some (e.getAppArgs.push (mkConst ``Zig.Frac.one))
  else none

/-- An atom that the planner's own passes place, not unification: a fact, a region, a share, an
authority, a frame. -/
def isPlannedKind (e : Expr) : Bool :=
  e.isAppOfArity liftN 1 || (regionArgs? e).isSome || (shareArgs? e).isSome ||
    (authArgs? e).isSome || isAssnHole e

def mkAuth (b S K q : Expr) : Expr := mkAppN (mkConst ``Zig.bauth) #[b, S, K, q]

/-- The state's authority over block `b`, as a `bauth` atom (a `bext` is restated). -/
def St.auth (st : St) (b : Expr) : TacticM (Option (St × Nat × Array Expr)) := do
  for i in [0:st.ats.size] do
    let some x := authArgs? st.ats[i]! | continue
    unless ← isDefEq x[0]! b do continue
    if st.ats[i]!.isAppOfArity ``Zig.bauth 4 then return some (st, i, x)
    let y := mkAuth x[0]! x[1]! x[2]! x[3]!
    let e ← mkExpectedTypeHint (← mkEqRefl y) (← mkEq st.ats[i]! y)
    let st ← st.step #[i] #[y] (← mkAppM ``atom_eq #[e])
    return some (st, 0, x)
  return none

/-- An authority atom at index `i` restated with the fraction `q'` (`e : q = q'`). -/
def St.authEq (st : St) (i : Nat) (x : Array Expr) (q' e : Expr) : TacticM St := do
  let y := mkAuth x[0]! x[1]! x[2]! q'
  let h ← mkAppOptM ``auth_eq #[x[0]!, x[1]!, x[2]!, x[3]!, q', e]
  st.step #[i] #[y] (← mkAppM ``atom_eq #[h])

/-- A share `q` (bound `k`, untagged) out of the authority over its block: the authority's
fraction is `x + q` syntactically or by an equation of the context; an undetermined `q` takes
half of it. -/
def lendShare (st : St) (q : Array Expr) : TacticM (Option St) := do
  let s0 ← saveState
  try
    unless ← isDefEq q[3]! (← mkAppOptM ``Option.none #[← mkAppM ``Prod #[mkConst ``Nat, mkConst ``Nat]]) do
      throwError "tagged"
    let some (st, i, x) ← st.auth q[0]! | throwError "no authority"
    trace[fsym] "lend: authority {x}"
    let g := x[3]!
    let qf ← instantiateMVars q[1]!
    -- a fraction equal to `qf` whose positivity may be a fact
    let mut alt : Option (Expr × Expr) := none
    -- `g = rest + qf`
    -- (an undetermined fraction, or half of the authority's: the other half stays, #49)
    let half? ← if qf.isMVar then pure true
      else if qf.isAppOfArity ``Zig.Frac.half 1 then withReducible (isDefEq qf.appArg! g)
      else pure false
    let (st, rest, alt') ← if half? then do
        let h := mkAppN (mkConst ``Zig.Frac.half) #[g]
        if qf.isMVar then qf.mvarId!.assign h
        let e ← mkEqSymm (← mkAppM ``Zig.Frac.half_add_half #[g])
        pure (← st.authEq i x (← mkAppM ``Zig.Frac.add #[h, h]) e, h, none)
      else if ← (pure (g.isAppOfArity ``Zig.Frac.add 2) <&&> isDefEq g.appArg! qf) then
        pure (st, g.appFn!.appArg!, none)
      else do
        -- `x + q₀ = g` in the context, with `q₀ = qf`
        let mut found := none
        for d in ← getLCtx do
          if d.isImplementationDetail || found.isSome then continue
          let some (_, l, r) := (← instantiateMVars d.type).eq? | continue
          for (sum, other, flip) in [(l, r, true), (r, l, false)] do
            if found.isSome then continue
            unless sum.isAppOfArity ``Zig.Frac.add 2 do continue
            unless ← withReducible (isDefEq other g) do continue
            trace[fsym] "lend: decompose {sum} = {other}"
            let some e₀ ← proveEq sum.appArg! qf | continue
            trace[fsym] "lend: decomposed"
            -- `g = x + q₀ = x + qf`
            let e1 ← if flip then mkEqSymm d.toExpr else pure d.toExpr
            let xr := sum.appFn!.appArg!
            let e ← mkEqTrans e1 (← mkCongrArg (mkApp (mkConst ``Zig.Frac.add) xr) e₀)
            found := some (← mkAppM ``Zig.Frac.add #[xr, qf], e, (sum.appArg!, e₀))
        let some (sum, e, a) := found | throwError "no decomposition"
        pure (← st.authEq i x sum e, sum.appFn!.appArg!, some a)
    trace[fsym] "lend: rest {rest}"
    let some (st, i, x) ← st.auth q[0]! | throwError "lost"
    let k ← instantiateMVars q[2]!
    let some hk ← proveArith (← mkAppM ``LE.le #[k, x[1]!]) | throwError "bound"
    let hq ← mkFreshExprMVar (← mkAppM ``LT.lt #[← mkAppOptM ``OfNat.ofNat #[mkConst ``Rat, mkNatLit 0, none],
      ← mkAppM ``Zig.Frac.val #[qf]])
    alt := alt'
    unless ← closeWith hq.mvarId! (← `(tactic| fsym_fact)) do
      let some (q₀, e₀) := alt | throwError "positive"
      let h0 ← mkFreshExprMVar (← mkAppM ``LT.lt #[← mkAppOptM ``OfNat.ofNat #[mkConst ``Rat, mkNatLit 0, none],
        ← mkAppM ``Zig.Frac.val #[q₀]])
      unless ← closeWith h0.mvarId! (← `(tactic| fsym_fact)) do throwError "positive"
      hq.mvarId!.assign (← mkAppM ``frac_pos_of_eq #[e₀, ← instantiateMVars h0])
    let h ← mkAppOptM ``auth_lend #[x[0]!, k, x[1]!, x[2]!, rest, qf, hk, ← instantiateMVars hq]
    let sh := mkAppN (mkConst ``Zig.bshare) #[x[0]!, qf, k, q[3]!]
    return some (← st.step #[i] #[mkAuth x[0]! x[1]! x[2]! rest, sh] h)
  catch ex =>
    trace[fsym] "lend: {ex.toMessageData}"
    s0.restore; return none

def mkRegion (p A S K a bs : Expr) : MetaM Expr := do
  return mkApp (mkConst ``Zig.FAssn.up) (← mkAppM ``Zig.regionIn #[p, A, S, K, a, bs])

def offNat (p : Expr) : MetaM Expr := do mkAppM ``Int.toNat #[← mkAppM ``Zig.Ptr.off #[p]]

/-- `x = y` of byte arrays: `Array` lemmas, then sizes and indices by arithmetic. -/
def proveBytes (x y : Expr) : TacticM (Option Expr) := do
  let m ← mkFreshExprMVar (← mkEq x y)
  if ← closeWith m.mvarId! (← `(tactic| (simp only [Array.extract_append, Array.extract_extract,
      Array.extract_size, Array.append_empty, Array.extract_zero, Array.size_append, Array.size_extract,
      Nat.zero_add, Nat.sub_zero, Nat.sub_self, Nat.min_def] <;> first | rfl | (congr 1 <;> fsym_arith) | (simp <;> fsym_arith)))) then
    return some (← instantiateMVars m)
  return none

/-- `fun bs => up (regionIn p A S K a bs)` for the region `r`. -/
def mkLambdaFVarsBytes (_x : Expr) (r : Array Expr) : MetaM Expr := do
  withLocalDeclD `bs (← inferType r[5]!) fun v => do mkLambdaFVars #[v] (← mkRegion r[0]! r[1]! r[2]! r[3]! r[4]! v)

/-- The offset of the pointer `p` in the arithmetic's normal form: its literal part, and the other terms of the
sum. -/
partial def offsetTerms (p : Expr) : MetaM (Int × List Expr) := do
  let (ctx, procs) ← arithSimpCtx
  let (r, _) ← fsimp (← mkAppM ``Zig.Ptr.off #[p]) ctx procs
  return go r.expr (0, [])
where
  go (e : Expr) (acc : Int × List Expr) : Int × List Expr :=
    if e.isAppOfArity ``HAdd.hAdd 6 then go e.appArg! (go (e.getArg! 4) acc)
    else match e.int? with
      | some c => (acc.1 + c, acc.2)
      | none => (acc.1, e :: acc.2)

/-- The atoms of the state in the order in which `carve` tries them for a part that starts at `qp`: the regions
whose start is a part of `qp`'s offset, the longest first (`p + 24` before `p + 16` for `p + 24 + i`), then the
others. Only an order: that a region which starts before `qp` ends before it too is a question that fails, after
a search through every fact. -/
def carveOrder (ats : Array Expr) (qp : Expr) : MetaM (Array Nat) := do
  let (lit, terms) ← offsetTerms qp
  let mut near : Array (Nat × Int × Nat) := #[]
  let mut others := #[]
  for i in [0:ats.size] do
    let some r := regionArgs? ats[i]! | continue
    let (l, ts) ← offsetTerms r[0]!
    if (ts.foldl (fun rest? t => rest?.bind fun rest => if rest.contains t then some (rest.erase t) else none)
        (some terms)).isSome && l ≤ lit then
      near := near.push (ts.length, l, i)
    else others := others.push i
  -- (the state's order between equals)
  let before := fun (n, l, i) (m, k, j) => m < n || (n == m && (k < l || (l == k && i < j)))
  return (near.qsort before).map (·.2.2) ++ others

/-- Carve the region atom `q` of the postcondition (bytes possibly unknown; `n?` its size from a
fact) out of a region of the state: split at its start (with its alignment) and at its end.
With `whole` (`n?` is a size a rule demands, matching data only) the end is never split off: the
demand selects a state region (or adjacent ones joined) of exactly that size, and a larger region
stays whole for a rule that takes a part of it (`memcpyRegions` before `memcpyRegionsAll`). -/
def carve (st : St) (q : Array Expr) (n? : Option Expr) (claimed : Array Expr := #[])
    (whole : Bool := false) : TacticM (Option (St × Expr)) := do
  let (qp, qA, qS, qK, qa, qbs) := (q[0]!, q[1]!, q[2]!, q[3]!, q[4]!, q[5]!)
  let some (qb, _) ← blockOf qp | return none
  for i in ← carveOrder st.ats qp do
    if claimed.contains st.ats[i]! then continue
    let some r := regionArgs? st.ats[i]! | continue
    let s0 ← saveState
    let (p, A, S, K, a, bs) := (r[0]!, r[1]!, r[2]!, r[3]!, r[4]!, r[5]!)
    try
      let some (b, _) ← blockOf p | throwError "block"
      unless ← withReducible (isDefEq b qb) do throwError "block"
      unless ← withReducible (isDefEq qA A) do throwError "address"
      let mut st := st
      let mut i := i
      let mut r := r
      -- the size label and the kind up to its normal form are labels (`EUpd.relabel`)
      unless ← (withReducible (isDefEq qS S) <&&> withReducible (isDefEq qK K)) do
        let S' ← instantiateMVars qS
        let K' ← instantiateMVars qK
        if S'.hasExprMVar || K'.hasExprMVar then throwError "labels"
        let nK' ← mkAppM ``Zig.BlockKind.norm #[K']
        let nK ← mkAppM ``Zig.BlockKind.norm #[K]
        -- (else of a known constructor, normalized: `.mapped lo` whatever its start `lo`)
        let some hK ← do
            if let some h ← proveEq nK' nK then pure (some h)
            else proveEq (← whnfD nK') (← whnfD nK)
          | throwError "kinds"
        let h ← mkAppOptM ``EUpd.relabel #[p, A, S, S', K, K', a, bs, hK]
        st ← st.step #[i] #[← mkRegion p A S' K' a bs] h
        i := 0
        r := #[p, A, S', K', a, bs]
      let (S, K) := (r[2]!, r[3]!)
      let po ← mkAppM ``Zig.Ptr.off #[p]
      let qo ← mkAppM ``Zig.Ptr.off #[qp]
      let size ← mkAppM ``Array.size #[bs]
      let some _ ← proveArith (← mkAppM ``LE.le #[po, qo]) | throwError "lo"
      let hiT ← mkAppM ``LE.le #[qo, ← mkAppM ``HAdd.hAdd #[po,
        ← mkAppOptM ``Nat.cast #[mkConst ``Int, mkConst ``instNatCastInt, size]]]
      let some _ ← proveArith hiT | throwError "hi {hiT}"
      let mut j := i
      let mut cur := r
      -- the start
      let zero ← proveArith (← mkEq qo po) (quick := true)
      if zero.isNone then
        -- an undetermined alignment of a part that starts inside: any (`1`)
        if (← instantiateMVars qa).isMVar then discard <| isDefEq qa (mkNatLit 1)
        let k ← mkAppM ``HSub.hSub #[← offNat qp, ← offNat p]
        let some hk ← proveArith (← mkAppM ``LE.le #[k, size]) | throwError "k"
        let some ha ← proveArith (← mkEq (← mkAppM ``HMod.hMod #[← mkAppM ``HAdd.hAdd #[
          ← mkAppM ``HAdd.hAdd #[A, ← offNat p], k], qa]) (mkNatLit 0)) | throwError "align"
        let h ← mkAppOptM ``up_region_split #[p, A, S, K, a, qa, bs, k, hk, ha]
        let p2 ← mkAppM ``Zig.Ptr.add #[p, ← mkAppOptM ``Nat.cast #[mkConst ``Int, mkConst ``instNatCastInt, k]]
        let bs1 ← mkAppM ``Array.extract #[bs, mkNatLit 0, k]
        let bs2 ← mkAppM ``Array.extract #[bs, k, size]
        st ← st.step #[i] #[← mkRegion p A S K a bs1, ← mkRegion p2 A S K qa bs2] h
        j := 1
        cur := #[p2, A, S, K, qa, bs2]
      -- the end
      let n? ← match n? with
        | some n => pure (some n)
        | none => do
          let qbs ← instantiateMVars qbs
          if qbs.hasExprMVar then pure none else pure (some (← mkAppM ``Array.size #[qbs]))
      if let some n := n? then
        let sz ← mkAppM ``Array.size #[cur[5]!]
        -- the bytes past `n` split off, unless they are none (`n = sz` by the quick solver, else
        -- `sz ≤ n` by the full one: no empty rest). (Sizes, without the case facts: the
        -- disjointness of other regions does not bound them, and a failed search through those
        -- facts is exponential: a node of `n` bytes against its 24 header bytes in a state of
        -- three blocks, ledger #carve-size-probes.)
        let hk? ← if (← proveArith (← mkEq n sz) (quick := true) (cases := false)).isSome then
            pure none else do
          let some hk ← proveArith (← mkAppM ``LE.le #[n, sz]) (cases := false) | throwError "n"
          pure (if (← proveArith (← mkAppM ``LE.le #[sz, n]) (cases := false)).isSome then none
            else some hk)
        if let some hk := hk? then
          if whole then throwError "n (a demanded size does not split a region)"
          let some ha ← proveArith (← mkEq (← mkAppM ``HMod.hMod #[← mkAppM ``HAdd.hAdd #[
            ← mkAppM ``HAdd.hAdd #[cur[1]!, ← offNat cur[0]!], n], mkNatLit 1]) (mkNatLit 0))
            | throwError "align1"
          let h ← mkAppOptM ``up_region_split #[cur[0]!, cur[1]!, cur[2]!, cur[3]!, cur[4]!,
            mkNatLit 1, cur[5]!, n, hk, ha]
          let c1 ← mkAppM ``Array.extract #[cur[5]!, mkNatLit 0, n]
          let p3 ← mkAppM ``Zig.Ptr.add #[cur[0]!, ← mkAppOptM ``Nat.cast #[mkConst ``Int, mkConst ``instNatCastInt, n]]
          let c2 ← mkAppM ``Array.extract #[cur[5]!, n, sz]
          st ← st.step #[j] #[← mkRegion cur[0]! cur[1]! cur[2]! cur[3]! cur[4]! c1,
            ← mkRegion p3 cur[1]! cur[2]! cur[3]! (mkNatLit 1) c2] h
          j := 0
          cur := cur.set! 5 c1
      -- alignment
      unless ← isDefEq qa cur[4]! do
        let h ← if let some hd ← proveArith (← mkAppM ``Dvd.dvd #[qa, cur[4]!]) then
            mkAppOptM ``up_region_weaken #[cur[0]!, cur[1]!, cur[2]!, cur[3]!, cur[4]!, qa, cur[5]!, hd]
          else
            -- the address itself a multiple of `qa` (a symbolic power of two above the label)
            let some ha ← proveArith (← mkEq (← mkAppM ``HMod.hMod #[← mkAppM ``HAdd.hAdd #[cur[1]!,
              ← offNat cur[0]!], qa]) (mkNatLit 0)) | throwError "dvd"
            mkAppOptM ``up_region_realign #[cur[0]!, cur[1]!, cur[2]!, cur[3]!, cur[4]!, qa, cur[5]!, ha]
        st ← st.step #[j] #[← mkRegion cur[0]! cur[1]! cur[2]! cur[3]! qa cur[5]!] h
        j := 0
        cur := cur.set! 4 qa
      -- the bytes
      let qbs ← instantiateMVars qbs
      if qbs.hasExprMVar then
        unless ← isDefEq qbs cur[5]! do throwError "bytes"
      else if !(← withReducible (isDefEq qbs cur[5]!)) then
        -- known bytes: equal to the carved ones (`Array` lemmas, sizes by arithmetic)
        -- (else the final match proves them equal, argument by argument)
        if let some e ← proveBytes cur[5]! qbs then
          let x := st.ats[j]!
          let y ← mkRegion cur[0]! cur[1]! cur[2]! cur[3]! cur[4]! qbs
          let ex ← mkCongrArg (← mkLambdaFVarsBytes x cur) e
          st ← st.step #[j] #[y] (← mkAppM ``atom_eq #[ex])
          j := 0
      return some (st, st.ats[j]!)
    catch ex =>
      trace[fsym] "carve: {ex.toMessageData}"
      s0.restore
  return none

/-- The region atom `q` of the postcondition, of unknown bytes, whose size `n` is `0`, made beside
a region of its address, size label and kind (`up_region_empty`): the padding of an allocation that
needs none (ledger #66). -/
def makeEmpty (st : St) (q : Array Expr) (n : Expr) : TacticM (Option (St × Expr)) := do
  -- (a size or label that the plan has not determined is not decided here)
  let q ← q.mapM fun x => instantiateMVars x
  let n ← instantiateMVars n
  if !q[5]!.isMVar || n.hasExprMVar || q[:4].any (·.hasExprMVar) then return none
  if (← proveArith (← mkEq n (mkNatLit 0)) (quick := true) (cases := false)).isNone then return none
  let some (b, hb) ← blockOf q[0]! | return none
  for i in [0:st.ats.size] do
    let some r := regionArgs? st.ats[i]! | continue
    let s0 ← saveState
    try
      unless ← withReducible (isDefEq q[1]! r[1]! <&&> isDefEq q[2]! r[2]! <&&> isDefEq q[3]! r[3]!) do
        throwError "labels"
      if q[4]!.isMVar then discard <| isDefEq q[4]! (mkNatLit 1)
      let some h0 ← proveArith (← mkAppM ``LE.le #[mkIntLit 0, ← mkAppM ``Zig.Ptr.off #[q[0]!]]) | throwError "offset"
      let some ha ← proveArith (← mkEq (← mkAppM ``HMod.hMod #[← mkAppM ``HAdd.hAdd #[r[1]!,
        ← offNat q[0]!], q[4]!]) (mkNatLit 0)) | throwError "align"
      let h ← mkAppOptM ``up_region_empty #[r[0]!, r[1]!, r[2]!, r[3]!, r[4]!, q[4]!, r[5]!, q[0]!, b, hb, h0, ha]
      let empty ← mkAppOptM ``Array.empty #[(← inferType q[5]!).appArg!]
      let x ← mkRegion q[0]! r[1]! r[2]! r[3]! q[4]! empty
      unless ← isDefEq q[5]! empty do throwError "bytes"
      return some (← st.step #[i] #[x, st.ats[i]!] h, x)
    catch ex =>
      trace[fsym] "empty region: {ex.toMessageData}"
      s0.restore
  return none

/-- Join two adjacent regions of the state (the second at the end of the first), except those a
postcondition region has claimed. -/
def joinOnce (st : St) (claimed : Array Expr) : TacticM (Option St) := do
  -- the blocks of the regions' pointers, once
  let blocks ← st.ats.mapM fun a => do
    let some r := regionArgs? a | return none
    return (← blockOf r[0]!).map (·.1)
  for i in [0:st.ats.size] do
    if claimed.contains st.ats[i]! then continue
    let some r1 := regionArgs? st.ats[i]! | continue
    for j in [0:st.ats.size] do
      if i == j || claimed.contains st.ats[j]! then continue
      let some r2 := regionArgs? st.ats[j]! | continue
      let s0 ← saveState
      try
        unless ← withReducible (isDefEq r1[1]! r2[1]!) do throwError "address"
        -- (regions of different known blocks are not adjacent: no pointer equation to try, which
        -- costs a solver run per pair in a large state, ledger #60)
        if let (some b1, some b2) := (blocks[i]!, blocks[j]!) then
          unless ← withReducible (isDefEq b1 b2) do throwError "block"
        let pe ← mkAppM ``Zig.Ptr.add #[r1[0]!, ← mkAppOptM ``Nat.cast #[mkConst ``Int, mkConst ``instNatCastInt,
          ← mkAppM ``Array.size #[r1[5]!]]]
        let some _ ← proveEq r2[0]! pe | throwError "adjacent"
        -- the second's size label and kind as the first's (`EUpd.relabel`, kinds of one normal form)
        let mut st := st
        let mut i := i
        let mut j := j
        let mut r2 := r2
        unless ← (withReducible (isDefEq r1[2]! r2[2]!) <&&> withReducible (isDefEq r1[3]! r2[3]!)) do
          let some hK ← proveEq (← mkAppM ``Zig.BlockKind.norm #[r1[3]!]) (← mkAppM ``Zig.BlockKind.norm #[r2[3]!])
            | throwError "kinds"
          let h ← mkAppOptM ``EUpd.relabel #[r2[0]!, r2[1]!, r2[2]!, r1[2]!, r2[3]!, r1[3]!, r2[4]!, r2[5]!, hK]
          r2 := #[r2[0]!, r2[1]!, r1[2]!, r1[3]!, r2[4]!, r2[5]!]
          st ← st.step #[j] #[← mkRegion r2[0]! r2[1]! r2[2]! r2[3]! r2[4]! r2[5]!] h
          -- (the relabelled region is now first)
          i := if i < j then i + 1 else i
          j := 0
        let r2' ← mkRegion pe r2[1]! r2[2]! r2[3]! r2[4]! r2[5]!
        let some e' ← proveEq st.ats[j]! r2' | throwError "eq"
        st ← st.step #[j] #[r2'] (← mkAppM ``atom_eq #[e'])
        -- now `r2'` is at 0 and `r1` one further unless it was after `r2`
        let i' := if i < j then i + 1 else i
        let h ← mkAppOptM ``up_region_join #[r1[0]!, r1[1]!, r1[2]!, r1[3]!, r1[4]!, r2[4]!, r1[5]!, r2[5]!]
        let joined ← mkRegion r1[0]! r1[1]! r1[2]! r1[3]! r1[4]! (← mkAppM ``HAppend.hAppend #[r1[5]!, r2[5]!])
        return some (← st.step #[i', 0] #[joined] h)
      catch ex =>
        trace[fsym] "join: {ex.toMessageData}"
        s0.restore
  return none

/-- Shares: join those of one block, split for the postcondition's shares of that block,
weaken to their bounds. -/
def planShares (st : St) (qshares0 : Array (Array Expr)) : TacticM St := do
  let mut st := st
  -- a share of a block of which the state has no share: lent by the block's authority
  for q in qshares0 do
    let q ← q.mapM instantiateMVars
    -- (a share of an unknown block is matched below, by its fraction and tag)
    if q[0]!.hasExprMVar then continue
    let mut has := false
    for x in st.ats do
      if let some y := shareArgs? x then
        if ← withReducible (isDefEq y[0]! q[0]!) then has := true; break
    unless has do
      if let some st' ← lendShare st q then st := st'
  -- a postcondition share with a determined fraction: the state's share of that fraction,
  -- raised to the bound (`share_raise` with another share of the block) if it is too low
  let mut reserved : Array Expr := #[]
  let mut fixed : Array (Array Expr) := #[]
  let mut rest : Array (Array Expr) := #[]
  for q in qshares0 do
    let q ← q.mapM instantiateMVars
    if q[1]!.hasExprMVar then rest := rest.push q; continue
    let some i := st.ats.findIdx? fun x => !reserved.contains x && (shareArgs? x).any fun a =>
        a[0]! == q[0]! && a[1]! == q[1]! && a[3]! == q[3]! | rest := rest.push q; continue
    let x := (shareArgs? st.ats[i]!).get!
    let qk := q[2]!
    if qk.hasExprMVar || (← proveArith (← mkAppM ``LE.le #[qk, x[2]!]) (quick := true)).isSome then
      reserved := reserved.push st.ats[i]!; fixed := fixed.push q; continue
    -- raise with another share of the block whose bound suffices
    let mut done := false
    for j in [0:st.ats.size] do
      if j == i || reserved.contains st.ats[j]! then continue
      let some y := shareArgs? st.ats[j]! | continue
      unless y[0]! == x[0]! && y[3]! == x[3]! do continue
      unless (← proveArith (← mkAppM ``LE.le #[qk, y[2]!]) (quick := true)).isSome do continue
      let h ← mkAppOptM ``share_raise #[x[0]!, x[1]!, x[2]!, x[3]!, y[1]!, y[2]!]
      let K ← mkAppM ``Max.max #[x[2]!, y[2]!]
      let o1 := mkAppN (mkConst ``Zig.bshare) #[x[0]!, x[1]!, K, x[3]!]
      let o2 := mkAppN (mkConst ``Zig.bshare) #[x[0]!, y[1]!, K, x[3]!]
      st ← st.step #[i, j] #[o1, o2] h
      reserved := reserved.push o1; fixed := fixed.push q; done := true
      break
    -- raise with the block's authority (up to the block's size)
    unless done do
      let s0 ← saveState
      try
        let some (st', ia, xa) ← st.auth x[0]! | throwError "no authority"
        let some hk ← proveArith (← mkAppM ``LE.le #[qk, xa[1]!]) (quick := true) | throwError "size"
        let some ish := st'.ats.findIdx? (· == st.ats[i]!) | throwError "lost"
        let h ← mkAppOptM ``auth_raise #[x[0]!, x[2]!, qk, xa[1]!, xa[2]!, xa[3]!, x[1]!, hk]
        let o := mkAppN (mkConst ``Zig.bshare) #[x[0]!, x[1]!, qk, x[3]!]
        st ← st'.step #[ia, ish] #[st'.ats[ia]!, o] h
        reserved := reserved.push o; fixed := fixed.push q; done := true
      catch ex =>
        trace[fsym] "raise: {ex.toMessageData}"
        s0.restore
    unless done do rest := rest.push q
  let qshares := fixed ++ rest
  -- join
  let mut again := true
  while again do
    again := false
    let ss := (List.range st.ats.size).filterMap fun i =>
      if reserved.contains st.ats[i]! then none else (shareArgs? st.ats[i]!).map (i, ·)
    for (i, x) in ss do
      for (j, y) in ss do
        if i < j && x[0]! == y[0]! && x[3]! == y[3]! then
          let h ← mkAppOptM ``share_join #[x[0]!, x[1]!, x[2]!, x[3]!, y[1]!, y[2]!]
          let out := mkAppN (mkConst ``Zig.bshare) #[x[0]!, ← mkAppM ``Frac.add #[x[1]!, y[1]!],
            ← mkAppM ``Max.max #[x[2]!, y[2]!], x[3]!]
          st ← st.step #[i, j] #[out] h
          again := true
          break
      if again then break
  -- split, per block and tag (shares of one block with different tags, e.g. an allocator's
  -- own share and its grants' shares, never join, so each is split for its own wanted shares)
  let blocks := (st.ats.filterMap fun x =>
    if reserved.contains x then none else (shareArgs? x).map fun a => (a[0]!, a[3]!)).foldl
    (fun acc b => if acc.contains b then acc else acc.push b) #[]
  for (blk, tag) in blocks do
    let mut want := 0
    for q in rest do
      let s0 ← saveState
      if (← isDefEq q[0]! blk) && (← isDefEq q[3]! tag) then want := want + 1
      s0.restore
    let some i0 := st.ats.findIdx? fun x =>
        !reserved.contains x && (shareArgs? x).any fun a => a[0]! == blk && a[3]! == tag
      | continue
    let mut xa := (shareArgs? st.ats[i0]!).get!
    let mut idx := i0
    let mut have_ := 1
    while have_ < want do
      let h ← mkAppOptM ``share_halves #[xa[0]!, xa[1]!, xa[2]!, xa[3]!]
      let hf ← mkAppM ``Frac.half #[xa[1]!]
      let out := mkAppN (mkConst ``Zig.bshare) #[xa[0]!, hf, xa[2]!, xa[3]!]
      st ← st.step #[idx] #[out, out] h
      idx := 0
      xa := xa.set! 1 hf
      have_ := have_ + 1
  -- assign fractions and weaken bounds
  let mut used : Array Nat := #[]
  for q in qshares do
    for i in [0:st.ats.size] do
      if used.contains i then continue
      let some x := shareArgs? st.ats[i]! | continue
      let s0 ← saveState
      if (← isDefEq q[0]! x[0]!) && (← isDefEq q[3]! x[3]!) && (← isDefEq q[1]! x[1]!) then
        let qk ← instantiateMVars q[2]!
        -- (bounds up to reducible unfolding, else by arithmetic below: unfolding a bound
        -- `p.off.toNat + (writeBytes bs o w).size` evaluates the bytes, #46)
        if ← withReducibleAndInstances (isDefEq qk x[2]!) then used := used.push i; break
        if let some hle ← proveArith (← mkAppM ``LE.le #[qk, x[2]!]) then
          let h ← mkAppOptM ``share_weaken #[x[0]!, x[1]!, x[2]!, qk, x[3]!, hle]
          st ← st.step #[i] #[mkAppN (mkConst ``Zig.bshare) #[x[0]!, x[1]!, qk, x[3]!]] h
          used := used.map (fun k => if k < i then k + 1 else k) |>.push 0
          break
        -- above the share's bound: raised with the block's authority
        if let some (st', ia, xa) ← st.auth x[0]! then
          if let some hk ← proveArith (← mkAppM ``LE.le #[qk, xa[1]!]) then
            if st'.ats.size == st.ats.size then
              let ish := i
              let h ← mkAppOptM ``auth_raise #[x[0]!, x[2]!, qk, xa[1]!, xa[2]!, xa[3]!, x[1]!, hk]
              let o := mkAppN (mkConst ``Zig.bshare) #[x[0]!, x[1]!, qk, x[3]!]
              let st2 ← st'.step #[ia, ish] #[st'.ats[ia]!, o] h
              -- the authority is at 0, the share at 1; earlier indices move by the step
              let map (k : Nat) : Nat := if k == ia || k == ish then k else
                k + 2 - (if k > ia then 1 else 0) - (if k > ish then 1 else 0)
              used := (used.map fun k => map k) |>.push 1
              st := st2
              break
      s0.restore
  return st

/-- The size of `bs` from a postcondition fact, or the required size supplied as matching data
by a rule. Required sizes never enter the arithmetic context as facts. -/
def sizeFact? (facts : Array Expr) (bs : Expr)
    (sizes : Array (Expr × Expr) := #[]) : MetaM (Option Expr) := do
  let mut n? := none
  for f in facts do
    for φ in ← conjuncts f.appArg! do
      if let some (_, l, r) := φ.eq? then
        if l.isAppOfArity ``Array.size 2 then
          if (← instantiateMVars l.appArg!) == bs then n? := some r
  if n?.isNone then
    let lctx ← getLCtx
    for (cs, n) in sizes do
      let cs ← instantiateMVars (← refreshSubsts (← instantiateMVars cs))
      if cs != bs || hasFVarOutside lctx cs then continue
      let n ← instantiateMVars (← refreshSubsts (← instantiateMVars n))
      if hasFVarOutside lctx n then continue
      -- An unresolved demand must not defer the tokens that determine it.
      if n.hasExprMVar then continue
      n? := some n
  return n?

/-- A rule's region bytes and demanded sizes, as matching data only. The original equality
premises remain independent rule side goals; no proposition or proof is added to the context. -/
def ruleRegionSizes (P : Expr) (args : Array Expr) : MetaM (Array (Expr × Expr)) := do
  let bytes := (atoms P).filterMap fun a => (regionArgs? a).map (·[5]!)
  if bytes.isEmpty then return #[]
  let mut out := #[]
  for a in args do
    if ← a.mvarId!.isAssigned then continue
    let t ← instantiateMVars (← inferType a)
    let some (_, l, r) := t.eq? | continue
    for (l, r) in [(l, r), (r, l)] do
      unless l.isAppOfArity ``Array.size 2 && bytes.contains l.appArg! do continue
      out := out.push (l.appArg!, r)
      break
  return out

/-- Reject a determined candidate only when the bounded solver refutes its demanded size in
the actual local context. An inconclusive probe retains the ordinary rule side obligation. -/
def regionSizesMeet (sizes : Array (Expr × Expr)) : TacticM Bool := do
  let lctx ← getLCtx
  for (bs, n) in sizes do
    let bs ← instantiateMVars (← refreshSubsts (← instantiateMVars bs))
    let n ← instantiateMVars (← refreshSubsts (← instantiateMVars n))
    if hasFVarOutside lctx bs || hasFVarOutside lctx n then continue
    let size ← instantiateMVars (← mkAppM ``Array.size #[bs])
    if size.hasExprMVar || n.hasExprMVar then continue
    let s ← saveState
    let wrong ← proveArith (mkNot (← mkEq size n)) (quick := true) (cases := false)
    s.restore
    if wrong.isSome then return false
  return true

/-- The unknowns of the bytes of the postcondition's regions that have a size fact. -/
def sizedRegionBytes (qats : Array Expr) (sizes : Array (Expr × Expr) := #[]) : MetaM (Array MVarId) := do
  let facts := qats.filter (·.isAppOfArity liftN 1)
  let mut out := #[]
  for a in qats do
    let some q := regionArgs? (← instantiateMVars a) | continue
    let bs ← instantiateMVars q[5]!
    if bs.hasExprMVar && (← sizeFact? facts bs sizes).isSome then
      out := out ++ (bs.collectMVars {}).result
  return out

/-- A measure: `xs.size`, `l.length`. -/
def isMeasure (e : Expr) : Bool :=
  e.isAppOfArity ``Array.size 2 || e.isAppOfArity ``List.length 2

/-- `e` with each measure of an unknown (`?bs.size`, `?l.length`, `(?bs ++ t).size`) replaced by
a fresh variable, and the pairs (measure, variable). Unification takes an application argument
by argument, so `?bs.size =?= old.size` would assign `?bs := old`; but a measure is not
injective, and a grant's token `tok p ?bs.size` (or its ledger fragment
`gfrag γ e i (p, ?bs.size, …)`) names only the size of the bytes its region holds now. The
planner unifies abstracted atoms: a measure takes its value from the state, never its unknown
(`measuredSize?` reads the size the region planner carves the unknown bytes at), and the final
match checks the measure up to arithmetic. The measures are `isMeasure`'s; another head still
unifies argument by argument (only a solver could tell which heads are injective). -/
def abstractMeasures (e : Expr) : MetaM (Expr × Array (Expr × Expr)) := do
  let e ← instantiateMVars e
  unless e.hasExprMVar && (e.find? fun x => isMeasure x && x.appArg!.hasExprMVar).isSome do
    return (e, #[])
  let lctx ← getLCtx
  let insts ← getLocalInstances
  let ms ← IO.mkRef (#[] : Array (Expr × Expr))
  let e' ← Meta.transform e (pre := fun x => do
    unless isMeasure x && x.appArg!.hasExprMVar do return .continue
    -- (not a measure of a bound variable)
    if hasFVarOutside lctx x then return .continue
    -- (in the outer context: under a binder, a variable of the inner one would depend on it)
    let n ← mkFreshExprMVarAt lctx insts (← inferType x)
    ms.modify (·.push (x, n))
    return .done n)
  return (e', ← ms.get)

/-- The size of the unknown bytes `bs` of a postcondition region that another atom names: an
atom (not a fact, a region, a share, an authority or a frame) with the measure `bs.size`
somewhere in it (an argument, a field of one, under arithmetic) that unifies with a state atom
of its head with its measures abstracted (`abstractMeasures`): the value the measure takes.
Assignments are not kept. -/
def measuredSize? (qats sats : Array Expr) (bs : Expr) : MetaM (Option Expr) := do
  let sizeOf (x : Expr) := x.isAppOfArity ``Array.size 2 && x.appArg! == bs
  for a in qats do
    let a ← instantiateMVars a
    if isPlannedKind a || (a.find? sizeOf).isNone then continue
    let (a', ms) ← abstractMeasures a
    let some (_, n) := ms.find? (sizeOf ·.1) | continue
    for x in sats do
      unless headKey x == headKey a && x.getAppNumArgs == a.getAppNumArgs do continue
      let size? ← withoutModifyingState do
        unless ← withReducible (isDefEq a' x) do return none
        let n ← instantiateMVars n
        return if n.hasExprMVar then none else some n
      if size?.isSome then return size?
  return none

/-- `r` added to the atoms the planner did not find, unless it is one of them. -/
def pushWanted (ws : Array AbstractMVarsResult) (r : AbstractMVarsResult) : Array AbstractMVarsResult :=
  if ws.any (·.expr == r.expr) then ws else ws.push r

/-- Note the original failed atom with the current demand's requested knowledge, retaining
its multiplicity. The prefix is matching data, not an asserted fact or a proof of knowledge. -/
def noteWanted (a : Expr) (requested : Array Expr := #[]) : MetaM Unit := do
  let a ← instantiateMVars a
  let requested ← requested.mapM instantiateMVars
  let mut knowledge := requested.filter (·.isAppOfArity ``Zig.known 2)
  -- The original failed target remains on the right, so do not count it twice.
  if a.isAppOfArity ``Zig.known 2 then knowledge := knowledge.erase a
  let demand := if knowledge.isEmpty then a else mkSep (sepOf knowledge) a
  let r ← abstractMVars demand
  (← caches).wanted.modify (pushWanted · r)
  (← caches).planNotes.modify (·.map (·.push r))

/-- The plan `x` of a rule's precondition, with the atoms it missed (`noteWanted`) while a
report is collected (`Report.active`; else none are kept). The notes are this plan's own: an
inner plan's (a rule probed inside it) stay the inner one's, and the outer plan's notes resume
after it. -/
def withPlanNotes {α : Type} (x : TacticM α) : TacticM (α × Array AbstractMVarsResult) := do
  unless ← Report.active do return (← x, #[])
  let ref := (← caches).planNotes
  let before ← ref.get
  ref.set (some #[])
  try
    let r ← x
    return (r, (← ref.get).getD #[])
  finally
    ref.set before

/-- A rule whose precondition had no plan, kept for the step's report (P09-E3): only while a
report is collected (`Report.active`), only with an atom it missed, and once (a retry of the
rule that misses the same atoms adds no row). -/
def notePlan (rule : Expr) (missed : Array AbstractMVarsResult) : TacticM Unit := do
  unless !missed.isEmpty && (← Report.active) do return
  let p ← Report.plan (← instantiateMVars rule) missed
  (← caches).plans.modify fun ps => if ps.contains p then ps else ps.push p

/-- The current raw-byte/region source of one requested address, with its guarded update.
Each probe restores the arithmetic refs before leaving; only a successful proof keeps its Lean
environment and witness assignments. Rejected probes restore Lean state, including before a
real exception is rethrown. -/
def knownSource? (ats : Array Expr) (a : Expr) : TacticM (Option (Nat × Expr × Expr)) := do
  for i in [0:ats.size] do
    let atom := ats[i]!
    let raw := atom.isAppOfArity ``Zig.FAssn.up 1 &&
      atom.appArg!.isAppOfArity ``Zig.bytesAt 5
    let some r := regionArgs? atom <|> (if raw then
      let xs := atom.appArg!.getAppArgs
      some #[xs[0]!, xs[1]!, xs[2]!, xs[3]!, mkNatLit 1, xs[4]!]
      else none) | continue
    let s ← saveState
    let restoreArith ← (← caches).saveArith
    let result ← try
      tryCatchRuntimeEx (do
        let some (b, hb) ← blockOf r[0]! | pure none
        if !(← withReducible (isDefEq b (a.getArg! 0)) <&&>
            withReducible (isDefEq r[1]! (a.getArg! 1))) then pure none
        else
          let some hpos ← proveArith (← mkAppM ``LT.lt #[mkNatLit 0,
              ← mkAppM ``Array.size #[r[5]!]]) (quick := true) | pure none
          let h ← if raw then
            mkAppOptM ``Zig.known_of_bytesAt #[r[0]!, r[1]!, r[2]!, r[3]!, r[5]!, b, hb, hpos]
            else
            mkAppOptM ``known_of_region #[b, r[0]!, r[1]!, r[2]!, r[4]!, r[3]!, r[5]!, hb, hpos]
          pure (some (i, atom, h)))
        fun ex => do s.restore; throw ex
    finally restoreArith
    if result.isSome then return result
    s.restore
  return none

/-! ## Inferred posts (P09-E2) -/

/-- The strongest post `fun ys => ∃ xs, ⟪φs⟫ ⋆ (⟪y₁ = a₁⟫ ⋆ … ⋆ (⟪yₙ = aₙ⟫ ⋆ P))` of the state
`P` at the arguments `as` (the result last), with the walk's locals (those of the context not in
`outer` nor in `keep`: the data `xs` existentially, the facts `φs` as facts, in their order), and
the proof of `EUpd P (post as)` with the locals as witnesses. Throws if a local cannot be
abstracted (a sort above `Type`, a fact whose proof the state names). -/
def strongestPost (outer : LocalContext) (keep : Array FVarId) (P : Expr) (as : Array Expr) :
    MetaM (Expr × Expr) := do
  let locals := (← getLCtx).foldl (init := #[]) fun acc d =>
    if d.isImplementationDetail || outer.contains d.fvarId || keep.contains d.fvarId ||
      d.type.isAppOfArity ``JoinRest 1 then acc
    else acc.push d
  -- the bodies of the post at the arguments `ys`, outermost first (the last is
  -- `⟪y₁ = a₁⟫ ⋆ … ⋆ P`)
  let bodies (ys : Array Expr) : MetaM (Array Expr) := do
    let mut b := P
    for (y, a) in (ys.zip as).reverse do
      b := mkSep (mkApp (mkConst liftN) (← mkEq y a)) b
    let mut out := #[b]
    for d in locals.reverse do
      if ← isProp d.type then
        if b.containsFVar d.fvarId then throwError "the state names the fact {d.userName}"
        b := mkSep (mkApp (mkConst liftN) d.type) b
      else
        unless (← whnfD (← inferType d.type)) == mkSort Level.one do
          throwError "{d.userName} is not of a type in `Type`"
        b := mkApp2 (mkConst exN) d.type (← mkLambdaFVars #[d.toExpr] b)
      out := out.push b
    return out.reverse
  -- the post, and the body of each local's `∃` at the arguments `as` (abstracted at fresh
  -- `ys` first: an argument may be one of the locals, whose binder must not capture it)
  let decls ← as.mapIdxM fun i a => return (Name.mkSimple s!"y{i}", fun _ => inferType a)
  let (post, Fs) ← withLocalDeclsD decls fun ys => do
    let bs ← bodies ys
    -- (a fact's entry is unused: a fact is a conjunct of the post, not a binder)
    let Fs ← locals.mapIdxM fun i d => do
      if ← isProp d.type then return mkConst ``True
      return (← mkLambdaFVars #[d.toExpr] bs[i + 1]!).replaceFVars ys as
    return (← mkLambdaFVars ys bs[0]!, Fs)
  -- `∀ r, P r → post as r`: the locals as witnesses, the facts by their hypotheses
  let mut pf ← mkAppOptM ``imp_refl #[P]
  for a in as.reverse do
    pf ← mkAppM ``imp_lift #[← mkEqRefl a, pf]
  for i' in [0:locals.size] do
    let i := locals.size - 1 - i'
    let d := locals[i]!
    pf ← if ← isProp d.type then mkAppM ``imp_lift #[d.toExpr, pf]
      else mkAppOptM ``imp_ex #[P, d.type, Fs[i]!, d.toExpr, pf]
  return (post, ← mkAppM ``EUpd.of_imp #[pf])

/-- The join `∃ b : Bool, if b = true then A else B` of two assertions (the posts of two
branches, `joinPosts`; of two returns into an unknown exit post, `finishExits`). -/
def joinAssn (A B : Expr) : Expr :=
  mkApp2 (mkConst exN) (mkConst ``Bool) <| .lam `b (mkConst ``Bool)
    (mkApp5 (mkConst ``ite [1]) (mkConst ``Zig.FAssn)
      (mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) (.bvar 0) (mkConst ``Bool.true))
      (mkApp2 (mkConst ``instDecidableEqBool) (.bvar 0) (mkConst ``Bool.true)) A B) .default

/-- The branch of an assertion's `if` (nested: in the branch taken) whose condition is decided:
by the evaluation of its instance (`isTrue`/`isFalse`: a loop step's post `if again r.1 = true
then … else …` at an exit with a constructor label), by a hypothesis (after a split on it), else
by the facts (`decideIte`); with the proof of the equation where it is not definitional. The
term itself if no condition is decided. -/
partial def decidePost (e : Expr) : TacticM (Expr × Option Expr) := do
  let e := e.headBeta
  unless e.isAppOfArity ``ite 5 do return (e, none)
  let (c, inst, x, y) := (e.getArg! 1, e.getArg! 2, e.getArg! 3, e.getArg! 4)
  let i ← withTransparency .default (whnf inst)
  if i.isAppOfArity ``Decidable.isTrue 2 then return ← decidePost x
  if i.isAppOfArity ``Decidable.isFalse 2 then return ← decidePost y
  let byHyp ← if let some d ← findLocalDeclWithType? c then
      pure (some (← mkAppOptM ``ite_pos_eq #[c, inst, mkFVar d, x, y], x))
    else if let some d ← findLocalDeclWithType? (mkNot c) then
      pure (some (← mkAppOptM ``ite_neg_eq #[c, inst, mkFVar d, x, y], y))
    else pure none
  let some (pf, br) ← (if byHyp.isSome then pure byHyp else decideIte e false) | return (e, none)
  let (b, p?) ← decidePost br
  return (b, ← mkEqTrans? pf p?)

/-- The unassigned unknowns of the posts that the walk infers (`inferPosts`): each post's own,
or those it is assigned through (a step's continuation post, an unknown applied to the
variables that a substitution reverted: `?Q := ?Q' b`). -/
def exitPosts : TacticM (Array MVarId) := do
  (← (← caches).inferPosts.get).foldlM (init := #[]) fun acc m => do
    return acc ++ (← getMVars (mkMVar m))

/-- `e` names an unassigned unknown post that the walk infers (`exitPosts`). -/
def hasExitPost (e : Expr) : TacticM Bool := do
  let e ← instantiateMVars e
  unless e.hasExprMVar do return false
  let us ← exitPosts
  return (e.find? fun x => x.isMVar && us.contains x.mvarId!).isSome

/-- **A return into an unknown post applied to computed arguments** (P09-E2): the update
`g : EUpd P (?E as)`, `?E` an unknown post that the walk infers (`exitPosts`: a loop's exit post
that the engine created, the goal's), `as` the exit's arguments (`(label, s)`). The
return's strongest post over `?E`'s context (`strongestPost`: the walk's locals existential,
its facts as facts, the arguments by equations) is noted and the update left for the join of
all returns into `?E` (`finishExits`, when `?E`'s walk ends). `false` (nothing changed) if the
strongest post cannot be stated. -/
def noteExit (g E : MVarId) (P w : Expr) : TacticM Bool := g.withContext do
  let lctx := (← E.getDecl).lctx
  try
    let (sp, pf) ← strongestPost lctx #[] P w.getAppArgs
    if hasFVarOutside lctx sp then
      throwError "the post names a local outside its context"
    (← caches).exits.modify (·.push { post := E, proof := g, sp, pf, P, args := w.getAppArgs })
    return true
  catch ex =>
    trace[fsym] "exit post inference: {ex.toMessageData}"
    return false

/-- Note the undecided condition `c` of an assertion-level `if` that the planner splits for
`EUpd P Q` when `Q` has a frame to infer (an assertion unknown: a rule's precondition `P₀ ⋆ ?R`):
the frame is one term for both cases, so the split fails unless they leave the same atoms. The
walk splits the goal on a noted condition when no rule applies (`caches.splits`, `walkCore`). -/
def noteSplit (Q c : Expr) : TacticM Unit := do
  let c ← instantiateMVars c
  if c.hasExprMVar || c.hasLooseBVars then return
  unless (atoms (← instantiateMVars Q)).any isAssnHole do return
  (← caches).splits.modify fun cs => if cs.contains c then cs else cs.push c

/-- Note the local `x` that a `match` of the state or of a rule's precondition waits for (`matchLocal?`)
where the plan has unknowns: when no rule applies, the walk splits on it (`caches.splits`). -/
def noteLocal (x : FVarId) : TacticM Unit := do
  (← caches).splits.modify fun cs => if cs.contains (.fvar x) then cs else cs.push (.fvar x)

/-- An unknown of a structure type that no local has (a bundle of the lemma's variables, such
as `v : FV` of a precondition `v.L`) becomes its constructor applied to fresh unknowns, so that
its projections (`v.N`) unify field by field. An unknown of a type that a local has unifies with
it through its projections (`?s.ptr` with `s.ptr`) and stays. -/
def etaStructArgs (args : Array Expr) : MetaM Unit := do
  let env ← getEnv
  for a in args do
    if ← a.mvarId!.isAssigned then continue
    let ty ← whnfD (← inferType a)
    let .const n us := ty.getAppFn | continue
    unless isStructure env n do continue
    if (← isClass? ty).isSome || (← isProp ty) then continue
    if ← (← getLCtx).anyM fun d => do
        return !d.isImplementationDetail && (← withNewMCtxDepth (isDefEq (← whnfD d.type) ty)) then
      continue
    let ctor := mkAppN (mkConst (getStructureCtor env n).name us) ty.getAppArgs
    let (fs, _, _) ← forallMetaTelescope (← inferType ctor)
    discard <| isDefEq a (mkAppN ctor fs)

/-- The unknowns of `e` that it names whole, not only by a field (`?v` of `?v :: ?vs`, not of `?v.N`). -/
partial def wholeUnknowns (env : Environment) (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  match e with
  | .mvar _ => if acc.contains e then acc else acc.push e
  | .app .. =>
    let field? := e.getAppFn.constName?.bind env.getProjectionFnInfo?
    e.getAppArgs.foldl (init := (acc, 0)) (fun (acc, i) x =>
      (if x.isMVar && field?.any (·.numParams == i) then acc else wholeUnknowns env x acc, i + 1)) |>.1
  | .lam _ t b _ | .forallE _ t b _ => wholeUnknowns env b (wholeUnknowns env t acc)
  | .mdata _ x => wholeUnknowns env x acc
  | _ => acc

/-- **A fact that lists the values of a variable** of the side conditions `φs` (ledger
#stored-union-payload): a disjunction, or a definition that is one (a contract's result `FileWrote …
r`: canceled, a count, an error), each of whose cases gives the variable's value (`r = …`, under
`∃` and `∧`). A side condition about that value (`Enc.ReadsBack` of a stored error union) is
decided in each case, where `r` alone decides nothing; so is a `match` on it (`valueCases`). The fact and its
disjunction. -/
def casesFact? (φs : List Expr) : MetaM (Option (FVarId × Expr)) := do
  -- (a value with constructors to match on; a number's cases are the arithmetic's)
  let vs ← (φs.foldl (init := {}) fun s φ => collectFVars s φ).fvarIds.filterM fun v => do
    let .const tn _ := (← whnfR (← inferType (.fvar v))).getAppFn | return false
    return (← caseInduct? tn).any (!·.isRec)
  if vs.isEmpty then return none
  -- every case of `t` gives the value of `v`
  let rec gives (v : FVarId) (t : Expr) (fuel : Nat) : MetaM Bool := do
    let fuel + 1 := fuel | return false
    let t ← whnfR t
    if t.isAppOfArity ``Or 2 then return (← gives v (t.getArg! 0) fuel) && (← gives v (t.getArg! 1) fuel)
    if t.isAppOfArity ``And 2 then return (← gives v (t.getArg! 0) fuel) || (← gives v (t.getArg! 1) fuel)
    if t.isAppOfArity ``Exists 2 then
      return ← lambdaTelescope (t.getArg! 1) fun _ b => gives v b fuel
    let some (_, l, r) := t.eq? | return false
    return (l == .fvar v && !r.isFVar) || (r == .fvar v && !l.isFVar)
  for d in (← propHyps).reverse do
    let ty ← instantiateMVars d.type
    unless vs.any (ty.containsFVar ·) do continue
    let t ← whnfR ty
    let t ← if t.isAppOfArity ``Or 2 then pure t else
      match ← withDefault (unfoldDefinition? t) with
      | some t' => whnfR t'
      | none => continue
    unless t.isAppOfArity ``Or 2 do continue
    if ← vs.anyM fun v => return ty.containsFVar v && (← gives v t 16) then return some (d.fvarId, t)
  return none

/-- What a split on the local `x` splits: the fact that lists its values (`casesFact?`: a loop's exits, each
with its tests and the value it returns), or `x` itself. -/
def valueCases (g : MVarId) (x : FVarId) : MetaM (MVarId × FVarId) := g.withContext do
  match ← casesFact? [mkFVar x] with
  | some (h, ty) => return (← g.replaceLocalDeclDefEq h ty, h)
  | none => return (g, x)

/-- Close `EUpd P Q`: open `Q`'s existentials, plan regions and shares, match the remaining
atoms (up to provable equations of their arguments), drop `up` atoms into `Junk`, prove `Q`'s
facts by arithmetic. Unproved facts are left as goals; on failure the update goal is left. -/
partial def closeEntail (g : MVarId) (sizes : Array (Expr × Expr) := #[]) : TacticM (List MVarId) := g.withContext do
  -- an assertion-level `if` of the state: take the branch the facts decide, else split
  let t ← instantiateMVars (← g.getType)
  let P := t.appFn!.appArg!
  let Q := t.appArg!
  if let some a := (atoms P).find? (·.isAppOfArity ``ite 5) then
    let swap (pf br : Expr) : TacticM (List MVarId) := do
      let f ← withLocalDeclD `x (mkConst ``Zig.FAssn) fun x => do
        mkLambdaFVars #[x] (P.replace fun y => if y == a then some x else none)
      -- the branch's atoms unfolded, also under its existentials (`unfoldLeavesEx`): its facts open,
      -- and a definition under an `∃` (`pclaim`) stands as the postcondition's atoms do (`instQ`)
      let rb ← unfoldLeavesEx br
      let P' := (mkApp f rb.expr).headBeta
      let pf := (← mkEqTrans? pf rb.proof?).getD pf
      let e ← mkExpectedTypeHint (← mkCongrArg f pf) (← mkEq P P')
      let g2 ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``EUpd #[P', Q])
      g.assign (← mkAppM ``EUpd.trans #[← mkAppM ``atom_eq #[e], g2])
      closeEntail g2.mvarId! sizes
    if let some (pf, br) ← decideIte a false then return ← swap pf br
    trace[fsym] "state if: split on {a.getArg! 1}"
    noteSplit Q (a.getArg! 1)
    let (sp, sn) ← g.byCases (a.getArg! 1) `hc
    let gp ← sp.mvarId.withContext (closeEntail sp.mvarId sizes)
    let gn ← sn.mvarId.withContext (closeEntail sn.mvarId sizes)
    return gp ++ gn
  -- facts and existentials of the state go into the context
  let ats := atoms P
  if let some i := ats.findIdx? fun a => a.isAppOfArity liftN 1 || a.isAppOfArity exN 2 then
    let a := ats[i]!
    let R := sepOf (ats.eraseIdx! i)
    let e ← acEq P (mkSep a R)
    if a.isAppOfArity liftN 1 then
      let φ := a.appArg!
      let k ← mkFreshExprSyntheticOpaqueMVar (← mkArrow φ (← mkAppM ``EUpd #[R, Q]))
      g.assign (← mkAppM ``eupd_pre_eq #[e, ← mkAppM ``eupd_lift_pre #[k]])
      let (h, g2) ← k.mvarId!.intro `h
      -- (an arm `⟪False⟫` of the state: no case)
      if φ.isFalse then
        g2.withContext do g2.assign (← mkFalseElim (← g2.getType) (mkFVar h))
        return []
      let g2 ← destruct g2 h
      -- a block fact of a state atom opened late (a claim in a decided `if`) names a known block
      let g2 ← unifyBlocks g2
      return ← g2.withContext (closeEntail g2 sizes)
    else
      let F := a.appArg!
      let (k, n) ← exCont F fun Fx => mkAppM ``EUpd #[mkSep Fx R, Q]
      g.assign (← mkAppM ``eupd_pre_eq #[e, ← mkAppOptM ``eupd_ex_pre #[none, F, R, Q, k]])
      let (_, g2) ← k.mvarId!.intro n
      return ← g2.withContext (closeEntail g2 sizes)
  -- a postcondition with a loop's unknown exit post (P09-E2, a step's `if again r.1 = true
  -- then … else ?E r`): its decided conditions taken (`decidePost`); a return into the unknown
  -- noted for the join (`noteExit`), never unified; an undecided condition split below; the
  -- unknown anywhere else, or a return whose strongest post cannot be stated: left
  if ← hasExitPost Q then
    let (w, eq?) ← decidePost Q
    if w != Q then
      let g2 ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``EUpd #[P, w])
      let pf ← match eq? with
        | none => pure g2
        | some e => do
          let f ← withLocalDeclD `x (mkConst ``Zig.FAssn) fun x => do
            mkLambdaFVars #[x] (← mkAppM ``EUpd #[P, x])
          mkEqMPR (← mkCongrArg f e) g2
      g.assign (← mkExpectedTypeHint pf t)
      return ← closeEntail g2.mvarId! sizes
    if let .mvar E := w.getAppFn then
      if (← exitPosts).contains E then
        return if ← noteExit g E P w then [] else [g]
    unless w.isAppOfArity ``ite 5 && !(← instantiateMVars (w.getArg! 1)).hasExprMVar do
      trace[fsym] "an unknown exit post outside a return's post: {w}"
      return [g]
  -- an assertion-level `if` of the postcondition that the facts do not decide: split on it
  let s0 ← saveState
  let (Qi, _) ← instQ (← reduceProjs Q)
  let undecided := (atoms Qi).find? (·.isAppOfArity ``ite 5)
  s0.restore
  if let some a := undecided then
    let c := a.getArg! 1
    let known ← (← getLCtx).anyM fun d => do
      let t ← instantiateMVars d.type
      return t == c || t == mkNot c
    if known then trace[fsym] "postcondition if undecided with its condition known: {c}"
    -- a condition on an existential of the postcondition (`if bs.size = 0 then … else …` of an
    -- `∃ bs`): each branch, with its condition as a fact that the planner proves once it has
    -- instantiated the existential (`imp_ite_pos`/`_neg`)
    if c.hasExprMVar then
      -- a branch that closes it, else the first that leaves only facts other than its condition
      let mut part? : Option (Tactic.SavedState × List MVarId) := none
      for pos in [true, false] do
        let s1 ← saveState
        try
          let rQ ← reduceProjsEq Q
          let (Qi, pQ) ← instQ rQ.expr
          let pQ ← impToOrig pQ Q rQ
          let some a := (atoms Qi).find? (·.isAppOfArity ``ite 5) | throwError "no if"
          let args := a.getAppArgs
          let (c, inst, t, e) := (args[1]!, args[2]!, args[3]!, args[4]!)
          let cond := if pos then c else mkNot c
          let br := mkSep (mkApp (mkConst liftN) cond) (if pos then t else e)
          let R := sepOf ((atoms Qi).erase a)
          let hbr ← mkAppOptM (if pos then ``imp_ite_pos else ``imp_ite_neg) #[t, e, c, inst]
          let h1 ← mkAppM ``imp_sep #[hbr, ← mkAppOptM ``imp_refl #[R]]
          let h2 ← mkAppM ``imp_eq #[← acEq (mkSep a R) Qi]
          let pf ← mkAppM ``imp_trans #[← mkAppM ``imp_trans #[h1, h2], pQ]
          let g2 ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``EUpd #[P, mkSep br R])
          g.assign (← mkAppM ``EUpd.trans #[g2, ← mkAppM ``EUpd.of_imp #[pf]])
          trace[fsym] "postcondition if on an existential: the {if pos then "then" else "else"} branch"
          let left ← closeEntail g2.mvarId! sizes
          let condI ← instantiateMVars cond
          if ← left.anyM fun m => m.withContext do
              let ty ← instantiateMVars (← m.getType)
              if ty.isAppOfArity ``EUpd 2 then return true
              withNewMCtxDepth <| withReducible <| isDefEq ty condI then
            throwError "branch not closed"
          if left.isEmpty then return []
          if part?.isNone then part? := some (← saveState, left)
        catch ex =>
          trace[fsym] "postcondition if: {ex.toMessageData}"
        s1.restore
      if let some (s2, left) := part? then s2.restore; return left
    if !c.hasExprMVar && !known then
      trace[fsym] "postcondition if: split on {c}"
      noteSplit Q c
      let (sp, sn) ← g.byCases c `hc
      let gp ← sp.mvarId.withContext (closeEntail sp.mvarId sizes)
      let gn ← sn.mvarId.withContext (closeEntail sn.mvarId sizes)
      return gp ++ gn
  let h0 ← IO.getNumHeartbeats
  let cs ← caches
  let restoreArith ← cs.saveArith
  -- (the atoms and rules that a plan missed)
  let saveMissed : TacticM (TacticM Unit) := do
    let wanted ← cs.wanted.get
    let notes ← cs.planNotes.get
    return do cs.wanted.set wanted; cs.planNotes.set notes
  let missed0 ← saveMissed
  let left ← closeEntail' g sizes false
  trace[fsym.prof] "entail {((← IO.getNumHeartbeats) - h0) / 1000}"
  if left.isEmpty then return []
  -- a `match` of the state or the postcondition that waits for a local (ledger
  -- #match-on-pair-component): split on the local, unless there is an unknown, whose one value cannot
  -- serve all cases (a frame): the local is noted for the walk, as an `if`'s condition is (`noteSplit`)
  let s1 ← saveState
  s0.restore
  -- (the postcondition opened, as the plan had it)
  let x? ← matchLocal? (mkSep P (← instQ (← reduceProjs Q)).1)
  s1.restore
  let some x := x? | return left
  if t.hasExprMVar || (← cs.deferMatch.get) then
    noteLocal x
    return left
  let unplanned ← left.anyM isUnplanned
  let restore1 ← cs.saveWalk
  let missed1 ← saveMissed
  s0.restore; restoreArith
  let split? ← try some <$> splitLocal g x catch ex =>
    trace[fsym] "split on {mkFVar x}: {ex.toMessageData}"
    pure none
  -- (kept only where it gets further: every case has a plan, and no fact is left unless the whole
  -- goal had no plan)
  if let some left' := split? then
    if left'.isEmpty || unplanned then
      -- (what the failed plans missed is dropped: it may name a case's locals)
      missed0
      return left'
  s1.restore; restore1; missed1
  return left
where
  isUnplanned (m : MVarId) : TacticM Bool := return (← instantiateMVars (← m.getType)).isAppOfArity ``EUpd 2
  /-- The update goal in each case of the local `x` (`valueCases`): the hypotheses split again (as `casesThen`), a
  contradictory case closed, the state in the walk's form (`normPre`). Throws at the first case without
  a plan, so that a failing split costs one. -/
  splitLocal (g : MVarId) (x : FVarId) : TacticM (List MVarId) := do
    trace[fsym] "split on {mkFVar x}, which a `match` waits for"
    let cs ← caches
    let m0 ← cs.substs.get
    let (g, d) ← valueCases g x
    let branches ← g.cases d
    for b in branches do
      cs.branchSubsts.modify (·.insert b.mvarId (b.subst.map.foldl (fun m k v => m.insert k v) m0))
    let left ← eachBranch branches.toList (·.mvarId) fun b => do
      let g ← destructAll b.mvarId (← b.mvarId.withContext getPropHyps)
      if ← refute g then return []
      g.withContext do
        let t ← instantiateMVars (← g.getType)
        let P := t.appFn!.appArg!
        let r ← reduceCtorProjsEq P
        let r ← r.mkEqTrans (← unfoldLeavesEx r.expr)
        let r ← r.mkEqTrans (← reduceProjsEq r.expr)
        let g' ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``EUpd #[r.expr, t.appArg!])
        g.assign (← mkAppM ``eupd_pre_eq #[← mkExpectedTypeHint (← r.getProof' P) (← mkEq P r.expr), g'])
        let left ← (← closeEntail g'.mvarId!).filterM fun m => return !(← refute m)
        if ← left.anyM isUnplanned then throwError "a case without a plan"
        return left
    cs.substs.set m0
    return left
  closeEntail' (g : MVarId) (sizes : Array (Expr × Expr)) (retry : Bool) : TacticM (List MVarId) := g.withContext do
  let s ← saveState
  let restoreArith ← (← caches).saveArith
  try
    let t ← instantiateMVars (← g.getType)
    let P := t.appFn!.appArg!
    let Q := t.appArg!
    -- (the projections reduced with proofs, `reduceProjsEq`: `pQ` proves the stated `Q`)
    let rQ ← reduceProjsEq Q
    let (Qi0, pQ0) ← instQ rQ.expr
    let rQi ← reduceProjsEq Qi0
    let mut Qi := rQi.expr
    let mut pQ ← impFromResult Qi0 rQi (← impToOrig pQ0 Q rQ)
    let mut st ← St.init P
    -- (the state's atoms name the items of literal collections as the postcondition's do)
    if hasLiteralItem P then
      let sel (x : Expr) : MetaM Bool := return (literalItem? x).isSome
      let rP ← projsEq P (← reduceProjsBy sel P) sel
      let h ← match rP.proof? with
        | some h => pure h
        | none => rflResult.rflProof P rP.expr
      let st' ← St.init rP.expr
      st := { st' with pf := ← mkAppM ``EUpd.trans #[← mkAppM ``EUpd.of_imp #[← mkAppM ``imp_eq #[h]], st'.pf] }
    let laws := rangeLaws (← getEnv)
    let planned (a : Expr) : Bool := laws.any (a.isAppOf ·.head)
    -- pre-assign by the atoms that unify outright; an atom that unfolds once its witnesses are
    -- assigned (a `match` on an existential) is opened again. The unknown bytes of a region with
    -- a size fact are the region planner's (`carve`, from the state's current bytes): an atom that
    -- mentions them (a token `I.tok p bs.size …` of the allocation) waits for the final match,
    -- where it matches up to arithmetic. A measure of an unknown (`?bs.size`) does not fix the
    -- unknown (`abstractMeasures`): the region planner carves the bytes at that size.
    -- (`true`: an atom with unknowns was pre-assigned while a later untaken atom of the state has
    -- a head it could unify with, `unifyAtom`; without one, the retry's unique pass takes the
    -- same atoms and the retry repeats this attempt)
    let preassign (st : St) (qats : Array Expr) : TacticM Bool := do
      let deferred ← sizedRegionBytes qats sizes
      let skip (a : Expr) : MetaM Bool := do
        let a ← instantiateMVars a
        if isPlannedKind a || a.isAppOfArity ``Zig.known 2 || planned a then return true
        return (a.collectMVars {}).result.any (deferred.contains ·)
      -- each state atom pre-assigns one atom of the postcondition (two atoms of one head with
      -- unknown arguments, `fee ?u ⋆ fee ?v`, take two atoms of the state)
      let mut taken := Array.replicate st.ats.size false
      -- (the most determined atoms first: `apts ?q 0` before `apts ?p ?v`, which would take any
      -- word of the state, whatever the order of its atoms)
      -- (an atom that names only fields of an unknown record, `?v.N`, after one that names the record:
      -- by a field alone `?v` is a local with that field, not the record a step built from it)
      let env ← getEnv
      let qis ← qats.mapM fun a => instantiateMVars a
      let whole := qis.foldl (fun ms a => wholeUnknowns env a ms) #[]
      let ranked := qis.mapIdx fun i a =>
        let ms := (a.collectMVars {}).result
        let own := wholeUnknowns env a
        let byField := ms.any fun m => whole.contains (.mvar m) && !own.contains (.mvar m)
        (qats[i]!, if byField then ms.size + 1000 else ms.size)
      -- A short pattern can be the least constrained one: R ?xs may match either
      -- list, while P ?xs ?p has just one match once another atom fixes ?p.
      -- Only on retry, give unique matches one pass before the ambiguous ones.
      -- Keep the original order first: arithmetic can justify a non-definitional
      -- alternative to a unique direct match, and pure facts can depend on it.
      let mut pending := (ranked.insertionSort (·.2 < ·.2)).map Prod.fst
      let mut alternative := false
      for unique in (if retry then [true, false] else [false]) do
        let mut later := #[]
        for pat in pending do
          if ← skip pat then continue
          let before ← if unique then some <$> saveState else pure none
          let (a, _) ← abstractMeasures pat
          for i in [0:st.ats.size] do
            if taken[i]! then continue
            let s' ← saveState
            unless ← unifyAtom a st.ats[i]! do s'.restore; continue
            if !retry && !alternative && a.hasExprMVar &&
                (List.range' (i + 1) (st.ats.size - i - 1)).any (fun j =>
                  !taken[j]! && headsMeet a st.ats[j]!) then
              alternative := true
            if let some start := before.filter (fun _ => a.hasExprMVar && i + 1 < st.ats.size) then
              let matched ← saveState
              s'.restore
              let mut ambiguous := false
              for j in [i + 1:st.ats.size] do
                if taken[j]! then continue
                ambiguous ← unifyAtom a st.ats[j]!
                s'.restore
                if ambiguous then break
              if ambiguous then
                start.restore
                later := later.push pat
                break
              matched.restore
            taken := taken.set! i true
            break
        if later.isEmpty then break
        pending := later
      for a in qats do
        if ← skip a then continue
        if (← instantiateMVars a).hasExprMVar then
          let (a, _) ← abstractMeasures a
          for i in [0:st.ats.size] do
            let x := st.ats[i]!
            if taken[i]! || headKey a != headKey x then continue
            if ← atomsApart a x then continue
            let s' ← saveState
            if ← matchArgs a x then
              if (← proveEq x (← instantiateMVars a)).isSome then taken := taken.set! i true; break
            s'.restore
      -- an atom that waits for the bytes, of a head the state has once: its other arguments
      -- from that atom (a token's labels, which the carved region then takes, `EUpd.relabel`)
      for a in qats do
        let a ← instantiateMVars a
        unless a.hasExprMVar && (a.collectMVars {}).result.any (deferred.contains ·) do continue
        if isPlannedKind a || planned a then continue
        let xs := st.ats.filter (headKey · == headKey a)
        let #[x] := xs | continue
        unless a.getAppFn == x.getAppFn && a.getAppNumArgs == x.getAppNumArgs do continue
        let (a, _) ← abstractMeasures a
        let s' ← saveState
        let ok ← (a.getAppArgs.zip x.getAppArgs).allM fun (u, v) => do
          if (u.collectMVars {}).result.any (deferred.contains ·) then return true
          withReducible (isDefEq u v)
        unless ok do s'.restore
      return alternative
    let mut alternatives := false
    for _ in [0:3] do
      let qats := atoms Qi
      -- block facts first (of known pointers: an unknown pointer is the atoms', not the first
      -- of the context in that block); again once the atoms determined pointers
      let blockFacts (φs : Array Expr) : TacticM (Array Expr) := do
        let mut later := #[]
        for φ in φs do
          let φ ← instantiateMVars φ
          if φ.appFn!.appArg!.hasExprMVar then later := later.push φ
          else discard <| solveBlock φ
        return later
      let mut φs := #[]
      for f in qats.filter (·.isAppOfArity liftN 1) do
        φs := φs ++ (← conjuncts (← instantiateMVars f.appArg!)).filter isBlockEq
      let later ← blockFacts φs
      if ← preassign st qats then alternatives := true
      discard <| blockFacts later
      let Qi1 ← instantiateMVars Qi
      let (Qi2, pQ2) ← instQ Qi1
      let rQi2 ← reduceProjsEq Qi2
      if rQi2.expr == Qi1 then break
      pQ ← mkAppM ``imp_trans #[← impFromResult Qi2 rQi2 pQ2, pQ]
      Qi := rQi2.expr
    -- a constructor fold (ledger #list-walk-step): an atom of `Q` stuck on an unknown of a
    -- recursive type that the atoms did not assign (`lseg X (some p) none ?ys`, the list a
    -- repetition folds a node into, or the empty prefix at a loop's entry) is tried at each
    -- constructor (`?ys := []`, `?ys := ?z :: ?zs`), each with the whole plan; the first that
    -- closes the update is kept. At most `maxCtorFolds` nested. Where none closes it and exactly one
    -- has a plan, that one's unproved facts are what the return lacks (`FoldFacts`).
    let depth := (← caches).foldDepth
    if (← depth.get) < maxCtorFolds then
      if let some (m, a, ctors, params) ← stuckUnknown? Qi then
        let mut planned : Array (Tactic.SavedState × IO Unit × List MVarId) := #[]
        for ctor in ctors do
          let s1 ← saveState
          let restore1 ← (← caches).saveArith
          let left? ← try
              let c ← mkAppOptM ctor (params.map some)
              let (fs, _, _) ← forallMetaTelescope (← inferType c)
              -- Folding a list of records exposes projections of the head. Let separate
              -- atoms determine those fields just as for a caller's update lemma.
              etaStructArgs fs
              unless ← isDefEq (.mvar m) (mkAppN c fs) do throwError "fold"
              let g2 ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``EUpd #[P, ← instantiateMVars Qi])
              g.assign (← mkAppM ``EUpd.trans #[g2, ← mkAppM ``EUpd.of_imp #[pQ]])
              trace[fsym] "constructor fold: {mkMVar m} := {← instantiateMVars (mkMVar m)}"
              -- (the folded atom unfolds even where a caller's update produces its head)
              let unfold := (← caches).updUnfold
              let unfold₀ ← unfold.get
              depth.modify (· + 1)
              unfold.set true
              let left ← try closeEntail g2.mvarId! sizes
                finally depth.modify (· - 1); unfold.set unfold₀
              -- (no plan, or the atom is `False` at this constructor: `[]` for a segment from `some p`)
              pure <| if (← left.anyM isUnplanned) ||
                  !left.isEmpty && (← clashAssn (← unfoldAtom (← instantiateMVars a)).expr) then none
                else some left
            catch _ => pure none
          if let some left := left? then
            if left.isEmpty then return []
            planned := planned.push (← saveState, ← (← caches).saveArith, left)
          s1.restore; restore1
        if let #[(s2, restore2, left)] := planned then
          let mode := (← caches).foldFacts
          if (← mode.get) == .keep then
            s2.restore; restore2
            return left
          mode.set .seen
    let qats := atoms Qi
    -- Preserve requested address knowledge before typed views hide byte metadata. Commit only
    -- an actual addition, so ordinary planning can retry without losing it at a later mismatch.
    let beforeKnowledge := st.ats.size
    let mut knowUsed : Array Nat := #[]
    for a in qats do
      let a ← instantiateMVars a
      unless a.isAppOfArity ``Zig.known 2 do continue
      -- Fix a fresh address for a determined block before speculative existing knowledge can
      -- cover it. An unknown block keeps ordinary matching; do not guess it from another region.
      let unresolved := (a.getArg! 1).hasExprMVar && !(a.getArg! 0).hasExprMVar
      let source? ← if unresolved then knownSource? st.ats a else pure none
      let mut have_ := none
      for i in [0:st.ats.size] do
        if knowUsed.contains i || !st.ats[i]!.isAppOfArity ``Zig.known 2 then continue
        let s' ← saveState
        let ok ← unifyAtom a st.ats[i]!
        s'.restore
        if ok then have_ := some i; break
      if let some i := have_ then knowUsed := knowUsed.push i; continue
      let some (i, atom, h) ← if unresolved then pure source? else knownSource? st.ats a | continue
      st ← st.step #[i] #[atom, ← instantiateMVars a] h
      knowUsed := (knowUsed.map fun k => if k < i then k + 2 else k + 1) |>.push 1
    if st.ats.size > beforeKnowledge then
      let next ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``EUpd #[sepOf st.ats, Q])
      g.assign (← mkAppM ``EUpd.trans #[st.pf, next])
      return ← closeEntail next.mvarId! sizes
    let facts := qats.filter (·.isAppOfArity liftN 1)
    -- the labels of an authority (its block's size and kind) from the state's
    for a in qats do
      let a ← instantiateMVars a
      let some qx := authArgs? a | continue
      for x in st.ats do
        let some y := authArgs? x | continue
        let s' ← saveState
        if ← (withReducible (isDefEq qx[0]! y[0]!) <&&> withReducible (isDefEq qx[1]! y[1]!) <&&>
            withReducible (isDefEq qx[2]! y[2]!)) then break
        s'.restore
    -- regions: exact matches first; then carve (joining adjacent regions for a region of
    -- unknown size, which extends as far as the state's bytes go, or when no region holds it)
    let mut exact : Array Nat := #[]
    let mut claimed : Array Expr := #[]
    -- the wanted regions with an exact match (equal up to instances: `N.add ↑24`, `N.add 24`)
    let mut matched : Array Expr := #[]
    -- the sizes other atoms name (`measuredSize?`), by the unknown bytes
    let mut measured : Array (Expr × Expr) := #[]
    for a in qats do
      let some q := regionArgs? (← instantiateMVars a) | continue
      -- a region with a size fact, or whose size another atom names (`measuredSize?`), is
      -- carved (its bytes may change)
      let qbs ← instantiateMVars q[5]!
      if qbs.hasExprMVar then
        if (← sizeFact? facts qbs sizes).isSome then continue
        if let some n ← measuredSize? qats st.ats qbs then
          measured := measured.push (qbs, n); continue
      for i in [0:st.ats.size] do
        if (regionArgs? st.ats[i]!).isNone || exact.contains i then continue
        let s' ← saveState
        if ← withReducibleAndInstances (isDefEq a st.ats[i]!) then
          exact := exact.push i; claimed := claimed.push st.ats[i]!; matched := matched.push a; break
        s'.restore
    for a in qats do
      if matched.contains a then continue
      let some q := regionArgs? (← instantiateMVars a) | continue
      if (← st.ats.anyM fun x => return x == (← instantiateMVars a)) then continue
      -- a size fact `q.bs.size = n`, a size a rule demands (`carve`'s `whole`), or the size that
      -- another atom names
      let qbs ← instantiateMVars q[5]!
      let fact? ← sizeFact? facts qbs
      let demand? ← if fact?.isSome then pure none else sizeFact? #[] qbs sizes
      let whole := demand?.isSome
      let n? ← match fact? <|> demand? with
        | some n => pure (some n)
        | none =>
          if !qbs.hasExprMVar then pure none
          else if let some (_, n) := measured.find? (·.1 == qbs) then pure (some n)
          else measuredSize? qats st.ats qbs
      let mut done := false
      if n?.isNone && (← instantiateMVars q[5]!).hasExprMVar then
        repeat
          let some st' ← joinOnce st claimed | break
          st := st'
      if let some (st', x) ← carve st q n? claimed whole then
        st := st'; claimed := claimed.push x; done := true
      while !done do
        let some st' ← joinOnce st claimed | break
        st := st'
        if let some (st', x) ← carve st q n? claimed whole then
          st := st'; claimed := claimed.push x; done := true
      if let (false, some n) := (done, n?) then
        if let some (st', x) ← makeEmpty st q n then
          st := st'; claimed := claimed.push x; done := true
      unless done do
        noteWanted a qats
        throwError "fsym: no region of the state holds{indentExpr a}"
    trace[fsym] "plan: regions done"
    -- shares
    let qsh ← qats.filterMapM fun a => do return shareArgs? (← instantiateMVars a)
    st ← planShares st qsh
    trace[fsym] "plan: shares done"
    -- range laws (`@[fsym_plan]`)
    st ← planRanges st qats
    st ← planSums st qats
    -- authorities with a determined fraction: the block's untagged shares go back
    for a in qats do
      let a ← instantiateMVars a
      let some qx := authArgs? a | continue
      if qx[3]!.hasExprMVar then continue
      let s1 ← saveState
      let some (st1, i, x) ← st.auth qx[0]! | continue
      let mut st2 := st1
      let mut idx := i
      let mut cur := x
      let mut ok ← proveEq cur[3]! qx[3]!
      while ok.isNone do
        let some j := st2.ats.findIdx? fun y => (shareArgs? y).any fun z =>
            z[0]! == cur[0]! && z[3]!.isAppOfArity ``Option.none 1
          | break
        let z := (shareArgs? st2.ats[j]!).get!
        let h ← mkAppOptM ``auth_unlend #[cur[0]!, z[2]!, cur[1]!, cur[2]!, cur[3]!, z[1]!]
        let g' ← mkAppM ``Zig.Frac.add #[cur[3]!, z[1]!]
        st2 ← st2.step #[idx, j] #[mkAuth cur[0]! cur[1]! cur[2]! g'] h
        idx := 0
        cur := cur.set! 3 g'
        ok ← proveEq g' qx[3]!
      let some e := ok | s1.restore; continue
      st2 ← st2.authEq idx cur qx[3]! e
      -- in the postcondition's form (`bext` is the fraction one)
      unless ← isDefEq st2.ats[0]! a do s1.restore; continue
      let a ← instantiateMVars a
      st2 ← st2.step #[0] #[a] (← mkAppM ``atom_eq #[← mkExpectedTypeHint (← mkEqRefl a)
        (← mkEq st2.ats[0]! a)])
      st := st2
    trace[fsym] "plan: authorities done"
    -- The first frame takes what is left. Keep every occurrence and its original head:
    -- another independent frame can be empty, but a shared head cannot duplicate the rest.
    let holes := (← qats.mapM instantiateMVars).filter isAssnHole
    -- (`?Open f ?l'`, an unknown family at a known object and an unknown state, next to a frame of
    -- another head: it is no frame, which would leave `?l'` undetermined, but one atom)
    let (families, frames) := holes.partition fun a =>
      let xs := a.getAppArgs
      xs.any (·.hasExprMVar) && xs.any (! ·.hasExprMVar) &&
        holes.any fun b => !b.isApp && b != a.getAppFn
    let frames := frames.map fun a => (a, a.getAppFn.mvarId!)
    -- final match
    let spat := (← qats.mapM instantiateMVars).filter fun a => !a.isAppOfArity liftN 1 && !isAssnHole a
    let junkQ := spat.any (·.isConstOf ``Zig.Junk)
    let spat := spat.filter (! ·.isConstOf ``Zig.Junk)
    let mut used : Array Nat := #[]
    for a in spat do
      let a ← instantiateMVars a
      let mut found := false
      for i in [0:st.ats.size] do
        if used.contains i then continue
        let s' ← saveState
        if ← unifyAtom a st.ats[i]! then
          used := used.push i; found := true; break
        s'.restore
      unless found do
        for i in [0:st.ats.size] do
          if used.contains i then continue
          if headKey a != headKey st.ats[i]! then continue
          if ← atomsApart a st.ats[i]! then continue
          let s' ← saveState
          if ← matchArgs a st.ats[i]! then
            let a' ← instantiateMVars a
            if let some e ← proveEq st.ats[i]! a' then
              st ← st.step #[i] #[a'] (← mkAppM ``atom_eq #[e])
              used := used.map (fun k => if k < i then k + 1 else k) |>.push 0
              found := true; break
          s'.restore
      unless found do
        if !retry && alternatives && Qi0.hasExprMVar then
          s.restore
          restoreArith
          return ← closeEntail' g sizes true
        noteWanted a qats
        throwError "fsym: the state has no atom for{indentExpr a}"
    for a in families do
      let a ← instantiateMVars a
      let mut found := false
      for i in [0:st.ats.size] do
        if used.contains i then continue
        let s' ← saveState
        if ← unifyFamily a st.ats[i]! then
          used := used.push i; found := true; break
        s'.restore
      unless found do throwError "fsym: the state has no atom of the family{indentExpr a}"
    -- atoms left over that a drop lemma forgets (`@[fsym_drop]`: knowledge, claims)
    if frames.isEmpty then
      let drops := fsymDropExt.getState (← getEnv)
      let mut i := 0
      while i < st.ats.size do
        if used.contains i then i := i + 1; continue
        let x := st.ats[i]!
        let rest := st.ats.eraseIdx! i
        let known ← getMVars (sepOf rest)
        let mut h? := none
        for dn in drops do
          let s' ← saveState
          let lem ← mkConstWithFreshMVarLevels dn
          let (args, _, ty) ← forallMetaTelescope (← inferType lem)
          if ← isDefEq ty (← mkAppM ``EUpd #[mkSep x (sepOf rest), sepOf rest]) then
            -- (an unknown of the atoms that stay, a bound that a fact of the postcondition finds,
            -- is checked with them at the end, ledger #drop-after-equation-match; one of the
            -- dropped atom alone is not)
            let h ← instantiateMVars (mkAppN lem args)
            if (← getMVars h).all known.contains then h? := some h; break
          s'.restore
        let some h := h? | i := i + 1; continue
        let e ← acEq (sepOf st.ats) (mkSep x (sepOf rest))
        st := { ats := rest, pf := ← mkAppM ``EUpd.trans #[st.pf, ← mkAppM ``eupd_pre_eq #[e, h]] }
        used := used.map fun k => if k > i then k - 1 else k
    let pats := st.ats
    let P := sepOf pats
    let mut L := ((List.range pats.size).filter (! used.contains ·)).toArray.map (pats[·]!)
    let mut M := used.map (pats[·]!)
    if !frames.isEmpty then
      let sFrame ← saveState
      let restoreArith ← (← caches).saveArith
      try
        -- A source unknown is not a fresh frame. Compatibility with an already assigned or
        -- shared head is read-only, so an alias cannot force the source remainder to empty.
        let fixed := (P.collectMVars {}).result ++
          ((← instantiateMVars P).collectMVars {}).result
        let mut seen : Array MVarId := #[]
        for i in [0:frames.size] do
          let (fr, head) := frames[i]!
          let wanted := if i == 0 then sepOf L else mkConst empN
          let readOnly := seen.contains head || fixed.contains head || (← head.isAssigned)
          let ok ← if readOnly then
              withNewMCtxDepth (isDefEq (← instantiateMVars fr) wanted)
            else do
              let lam ← forallBoundedTelescope (← head.getType) (some fr.getAppNumArgs) fun xs _ =>
                mkLambdaFVars xs wanted
              -- (a rest that names an argument out of the head's scope, `?Q v` with `pts p 8 v`
              -- at a return: the pattern abstracts the argument, as before)
              if ← isDefEq (mkMVar head) lam then pure true else isDefEq fr wanted
          unless ok do throwError "fsym: cannot assign the explicit frame{indentExpr fr}"
          seen := seen.push head
      catch ex =>
        sFrame.restore; restoreArith; throw ex
      M := M ++ L
      L := #[]
    unless L.isEmpty || junkQ do throwError "fsym: atoms left over{indentExpr (sepOf L)}"
    -- (planning chose the witnesses; the final AC proofs, `acEq`, choose none)
    let (S, core) ← if junkQ then do
        let J := mkConst ``Zig.Junk
        let rec toJunk (xs : List Expr) : MetaM Expr := do
          match xs with
          | [] => mkAppM ``imp_junk_emp #[]
          | [x] =>
            if x.isConstOf ``Zig.Junk then mkAppOptM ``imp_refl #[J]
            else if x.isAppOfArity ``Zig.FAssn.up 1 then mkAppOptM ``imp_junk_one #[x.appArg!]
            else throwError "fsym: cannot drop{indentExpr x}"
          | x :: rest =>
            let pr ← toJunk rest
            if x.isConstOf ``Zig.Junk then mkAppM ``imp_junk_junk #[pr]
            else if x.isAppOfArity ``Zig.FAssn.up 1 then
              mkAppOptM ``imp_junk_up #[sepOf rest.toArray, x.appArg!, pr]
            else throwError "fsym: cannot drop{indentExpr x}"
        let pj ← toJunk L.toList
        let Lx := sepOf L
        if M.isEmpty then
          pure (J, ← mkAppM ``imp_trans #[← mkAppM ``imp_eq #[← acEq P Lx], pj])
        else
          let rec frame (ms : List Expr) : MetaM Expr := do
            match ms with
            | [] => pure pj
            | m :: rest => mkAppM ``imp_sep #[← mkAppOptM ``imp_refl #[m], ← frame rest]
          pure (sepOf (M.push J), ← mkAppM ``imp_trans #[← mkAppM ``imp_eq #[← acEq P (sepOf (M.push Lx))],
            ← frame M.toList])
      else do
        let S := sepOf M
        pure (S, ← mkAppM ``imp_eq #[← acEq P S])
    trace[fsym] "plan: matched"
    let mut left := []
    let mut body := core
    let mut T := S
    for f in facts.reverse do
      let φ ← instantiateMVars f.appArg!
      let hφ ← mkFreshExprMVar φ
      left := (← arithGoals hφ.mvarId!) ++ left
      body ← mkAppM ``imp_lift #[hφ, body]
      T := mkSep f T
    -- (a fact that was tried before a later one fixed its unknowns, `s'.ok = true → …` before
    -- `r = s'`, once more: a goal's declared type keeps the unknowns it was tried with. A fact
    -- that alone has an unknown, the state at a loop's entry that only the invariant's relation
    -- names, fixes it by the pure lemma that proves it.)
    left ← left.flatMapM fun m => m.withContext do
      let ty ← m.getType
      if !ty.hasExprMVar then return [m]
      let ty ← instantiateMVars ty
      if !ty.hasExprMVar then return ← arithGoals m
      return if ← pureLemma m (← whnfR ty) true false maxPureLemmas (fix := true) then [] else [m]
    let T' ← instantiateMVars T
    let Qf ← instantiateMVars Qi
    let eT ← acEq T' Qf
    let pf ← mkAppM ``imp_trans #[← mkAppM ``imp_trans #[body, ← mkAppM ``imp_eq #[eT]], pQ]
    let pf ← instantiateMVars pf
    if pf.hasExprMVar then
      -- (the unknowns of the planned state and the target)
      let mentioned := (T'.collectMVars (Qf.collectMVars {})).result
      for m in ← getMVars pf do
        unless left.contains m do
          if ← isProp (← m.getType) then continue
          -- a witness that neither the planned state nor the target mentions, only the proof of
          -- an `if` the facts decided (a rule's released bytes `relBytes … tl` of a growth, where
          -- `tl` is in the refuted branch): any value serves, as the rule holds for every one
          unless mentioned.contains m do
            if let some d ← observing? (mkDefault (← m.getType)) then
              trace[fsym] "plan: witness ?{m.name} not used: {d}"
              m.assign d
              continue
          throwError "fsym: undetermined witness ?{m.name}"
    g.assign (← mkAppM ``EUpd.trans #[st.pf, ← mkAppM ``EUpd.of_imp #[pf]])
    return left
  catch ex =>
    trace[fsym] "entailment: {ex.toMessageData}"
    s.restore
    restoreArith
    return [g]

/-! ## Facts of atoms -/

/-- The atoms a facts lemma is about: `X` or the pair `X₁ ⋆ X₂` of `AtomFacts X φ`/`MemFacts X φ`. -/
def factSubjects (X : Expr) : Array Expr :=
  if X.isAppOfArity sepN 2 then #[X.appFn!.appArg!, X.appArg!] else #[X]

/-- The facts lemmas (`@[fsym_facts]`) about the atoms `as` (one atom, or an ordered pair):
`(lemma, proof of AtomFacts X φ or MemFacts X φ for X the atom or `as[0] ⋆ as[1]`, φ, memory
fact)`. A lemma's premises are instances, blocks of pointers (from the context) and arithmetic
(the solver's probe). With `demand`, the lemmas whose fact is on demand (`OnDemand φ`, with `φ`
as their fact), else the others. -/
def atomFacts (as : Array Expr) (demand := false) : TacticM (Array (Name × Expr × Expr × Bool)) := do
  -- the lemmas by the heads of their atoms, once per run
  let keyed ← match ← (← caches).factLemmas.get with
    | some k => pure k
    | none => do
      let k ← (fsymFactsExt.getState (← getEnv)).filterMapM fun n => withNewMCtxDepth do
        let (_, _, concl) ← forallMetaTelescope (← inferType (← mkConstWithFreshMVarLevels n))
        return if concl.isAppOfArity ``AtomFacts 2 || concl.isAppOfArity ``MemFacts 2 then
          some ((factSubjects (concl.getArg! 0)).map headKey, n,
            (concl.getArg! 1).isAppOfArity ``OnDemand 1) else none
      (← caches).factLemmas.set (some k)
      pure k
  let keys := as.map headKey
  let lemmas := keyed.filterMap fun (key, n, onDemand) =>
    if key == keys && onDemand == demand then some n else none
  if lemmas.isEmpty then return #[]
  let X := if as.size == 2 then mkSep as[0]! as[1]! else as[0]!
  -- (the facts on demand cached apart from the others)
  let cacheKey := if demand then mkApp (mkConst ``OnDemand) X else X
  let lctx ← getLCtx
  -- (a lemma's fact found before, still valid here: not probed again; a lemma that failed is,
  -- its premises may hold now)
  let cached := ((← (← caches).atomFacts.get).get? cacheKey).getD #[] |>.filter fun (_, pf, _, _) =>
    !hasFVarOutside lctx pf
  let mut out := #[]
  for n in lemmas do
    if let some e := cached.find? (·.1 == n) then out := out.push e; continue
    let s ← saveState
    let f ← mkConstWithFreshMVarLevels n
    let (args, _, concl) ← forallMetaTelescope (← inferType f)
    unless ← withReducibleAndInstances (isDefEq (concl.getArg! 0) X) do s.restore; continue
    -- instances, blocks of pointers from the context (`p.block = some b`), arithmetic
    -- (the first premise that fails drops the lemma: no arithmetic after a failed block)
    let mut ok := true
    for x in args do
      unless ← x.mvarId!.isAssigned do
        let ty ← instantiateMVars (← inferType x)
        if (← isClass? ty).isSome then
          if let some i ← trySynth? ty then
            discard <| isDefEq x i
        else if isBlockEq ty then
          match ← solveBlock ty with
          | some pf => discard <| isDefEq x pf
          | none => ok := false; break
        else if !ty.hasExprMVar && (← isProp ty) then
          unless ← arith x.mvarId! (quick := true) do ok := false; break
    unless ok do s.restore; continue
    let mut pf ← instantiateMVars (mkAppN f args)
    let mut φ ← instantiateMVars (concl.getArg! 1)
    if demand then
      φ := φ.appArg!
      pf ← mkExpectedTypeHint pf (mkApp2 concl.appFn!.appFn! X φ)
    s.restore
    unless pf.hasMVar || φ.hasMVar do out := out.push (n, pf, φ, concl.isAppOfArity ``MemFacts 2)
  unless out.isEmpty do (← caches).atomFacts.modify (·.insert cacheKey out)
  return out

/-- The context has the fact `ψ`: a block `∃ b, p.block = some b` (`blockOf`), or a hypothesis;
or it is an equation of equal terms (two regions with the same labels). -/
def knownFact (ψ : Expr) : MetaM Bool := do
  let s ← saveState
  let r ← do
    if let some (_, l, r) := ψ.eq? then
      if ← withReducible (isDefEq l r) then return true
    if ψ.isAppOfArity ``Exists 2 then
      if let .lam _ _ body _ := ψ.appArg! then
        if let some (_, l, _) := body.eq? then
          if l.isAppOfArity ``Zig.Ptr.block 1 && !l.appArg!.hasLooseBVars then
            return (← blockOf l.appArg!).isSome
    (← getLCtx).anyM fun d => do
      if d.isImplementationDetail then return false
      withReducibleAndInstances (isDefEq d.type ψ)
  s.restore
  return r

/-- The atoms (`arithAtoms`, `omega`'s variables) of the `fsym_arith` normal form of `e` (an
offset `(p.add k).off` as `p.off + k`). -/
def normAtoms (e : Expr) : TacticM (Array Expr) := do
  let (ctx, procs) ← arithSimpCtx
  let (r, _) ← fsimp (← numAliases (← instantiateMVars e)) ctx procs
  return (arithAtoms r.expr).toArray

/-- The atoms of the normal forms of the noted bounds `asks` (`noteAsk`) whose locals are in
scope: what a fact on demand must share one of (`memFactsOf`). -/
def askAtoms (asks : Array Expr) : TacticM (Std.HashSet Expr) := do
  let lctx ← getLCtx
  asks.foldlM (init := {}) fun ks t => do
    if hasFVarOutside lctx t then return ks
    return (← normAtoms t).foldl (·.insert ·) ks

/-- The facts of `P`'s atoms (`pairs = some false`), ordered pairs of atoms (`some true`) or
both (`none`) that the context does not have, as `(φ₁ ∧ …, MemFacts P (φ₁ ∧ …))` (a symmetric
lemma's fact once per unordered pair). With `asks`, the facts on demand (`OnDemand`) whose normal
form shares an atom with them (`normAtoms`). -/
def memFactsOf (P : Expr) (pairs : Option Bool) (asks : Option (Std.HashSet Expr) := none) :
    TacticM (Option (Expr × Expr)) := do
  let ats := atoms P
  let n := ats.size
  let singles := (List.range n).map (#[·])
  let pairIdx := (List.range n).flatMap fun i => ((List.range n).filter (· != i)).map (#[i, ·])
  let subjects := match pairs with
    | some false => singles
    | some true => pairIdx
    | none => singles ++ pairIdx
  -- each fact as `MemFacts P φ`, then their conjunction
  let mut acc : Option (Expr × Expr) := none
  let mut seen := #[]
  let mut done : Array (Name × Expr × Expr) := #[]
  for idx in subjects do
    let as := idx.map (ats[·]!)
    let X := if as.size == 2 then mkSep as[0]! as[1]! else as[0]!
    for (lem, hX, φ, mem) in ← atomFacts as (demand := asks.isSome) do
      if seen.contains φ then continue
      if as.size == 2 && done.contains (lem, as[1]!, as[0]!) then continue
      if ← (← conjuncts φ).allM (fun ψ => knownFact ψ) then continue
      if let some ks := asks then
        unless (← normAtoms φ).any ks.contains do continue
      seen := seen.push φ
      if as.size == 2 then done := done.push (lem, as[0]!, as[1]!)
      let R := sepOf (((List.range n).filter (! idx.contains ·)).toArray.map (ats[·]!))
      let h ← if mem then mkAppOptM ``Zig.MemFacts.sepL #[X, R, φ, hX]
        else mkAppOptM ``AtomFacts.mem #[X, R, φ, hX]
      -- (`P` is `X ⋆ R` up to the order of its atoms)
      let h ← mkAppM ``MemFacts.of_eq #[← acEq P (mkSep X R), h]
      acc := some <| ← match acc with
        | none => pure (φ, h)
        | some (ψ, hψ) => do pure (← mkAppM ``And #[ψ, φ], ← mkAppM ``MemFacts.and #[hψ, h])
  return acc

/-- The fact `φ` of the goal's precondition `P` in the context (`hP : MemFacts P φ`). -/
def addMemFact (g : MVarId) (φ hP : Expr) : TacticM MVarId := g.withContext do
  let (g, L, α, P, c, Q) ← view g
  let PE := mkSep P (mkConst empN)
  let g2 ← mkFreshExprSyntheticOpaqueMVar (mkT L α PE c Q)
  g.assign (← mkAppOptM (L.nm ``pre_eq) #[L.L, none, P, PE, Q, c, ← acEq P PE, g2])
  let k ← mkFreshExprSyntheticOpaqueMVar (← mkArrow φ (mkT L α PE c Q))
  g2.mvarId!.assign (← mkAppM' (← mkAppOptM (L.nm ``pre_mfact) #[L.L]) #[hP, k])
  let (h, g3) ← k.mvarId!.intro `hf
  let g3 ← destruct g3 h
  g3.withContext (unifyBlocks g3)

/-- Add the facts of the precondition's atoms and ordered pairs of atoms (`@[fsym_facts]`: the
block, offset and alignment of an owned pointer; a token's grant in its authority's map; two
owned regions apart) that the context lacks, when the walk needs more facts (a rule's side goal,
an undecided `if`, a reachable panic, a return). `none` if there was none to add. The facts of
single atoms first (the blocks and offsets that pair lemmas' premises need), then those of
pairs, each round as one fact `φ₁ ∧ …` of the whole precondition (`memFactsOf`; a restart per
fact probed every pair anew: quartic in the atoms of a large state, ledger #60). With all of
those in the context, the facts on demand (`OnDemand`: an owned region's end) that the bounds
the arithmetic failed on since the last call ask for (`asks`, `noteAsk`; those whose locals are
in scope): each sharing an atom of its normal form with one of them. -/
def addFacts (g : MVarId) : TacticM (Option MVarId) := do
  let asks ← (← caches).asks.modifyGet (·, #[])
  let round (g : MVarId) (pairs : Option Bool) (asks : Option (Std.HashSet Expr) := none) :
      TacticM (Option MVarId) := g.withContext do
    let (g, _, _, P, _, _) ← view g
    let some (φ, hP) ← memFactsOf P pairs asks | return none
    trace[fsym] "facts: {φ}"
    return some (← addMemFact g φ hP)
  match ← round g (some false) with
  | some g1 => return some ((← round g1 (some true)).getD g1)
  | none =>
    if let some g2 ← round g (some true) then return some g2
    if asks.isEmpty then return none
    let ks ← g.withContext (askAtoms asks)
    if ks.isEmpty then return none
    round g none ks

/-- The facts of a state's atoms and ordered pairs (`@[fsym_facts]`, as `addFacts`) that the
context does not have, as an update that keeps the state: `(⟪φ₁⟫ ⋆ … ⋆ P, EUpd P …)`, or
`none` (an entailment's state, `fsym_entail`: facts that a postcondition needs, such as a bound of
owned bytes). With them, the facts on demand that the bounds noted so far ask for (`askAtoms`;
the notes stay for the walk's `addFacts`). -/
def stateFacts (P : Expr) : TacticM (Option (Expr × Expr)) := do
  let base ← memFactsOf P none
  let ks ← askAtoms (← (← caches).asks.get)
  let demand ← if ks.isEmpty then pure none else memFactsOf P none ks
  let (φ, h) ← match base, demand with
    | some (φ₁, h₁), some (φ₂, h₂) =>
      pure (← mkAppM ``And #[φ₁, φ₂], ← mkAppM ``MemFacts.and #[h₁, h₂])
    | some b, none | none, some b => pure b
    | none, none => return none
  return some (mkSep (mkApp (mkConst liftN) φ) P, ← mkAppM ``Zig.MemFacts.eupd #[h])

/-! ## Facts of items at their reads

A hypothesis about every item of an array or a list, `∀ x ∈ c, p x` (`c` an `Array`, its
`toList` or a `List`) or `∀ i (h : i < c.size), p c[i]` (`List`: `c.length`), is instantiated
at each read `c[i]'h` of the current command, with the read's own bound `h`: `p c[i]`. Where
neither those nor the atoms' facts give the step what it needs, at the reads that the context's facts are
about: the step may be about an item without naming it (`total + x` for `x` the widened item, a sum under a
test of the item). Only reads that the walk met, so the facts grow with them, not with the hypotheses'
instances. A hypothesis over another collection, over a part of `c` (`c.take k`)
or with another bound (`i < k`) is not instantiated. Regression:
`tests/roadmap/sep-auto/SepAuto/ItemFacts.lean`. -/

/-- The reads `c[i]'h` of `e` (`GetElem.getElem` without bound variables) of an `Array` or a
`List`. -/
def itemReads (e : Expr) : MetaM (Array Expr) := do
  (subterms e).filterM fun t => do
    unless isItemRead t do return false
    let c := (← whnfR (t.getArg! 0)).getAppFn
    return c.isConstOf ``Array || c.isConstOf ``List

/-- The instance of the per-item hypothesis `hq : ty` at the read `r = c[i]'h` with the proofs
`mems` of `r ∈ c` (and `r ∈ c.toList`), or `none`: the membership form at `r` and a proof whose
type its premise is, else the index form at `i` and `h` whose instance mentions `r`. -/
def itemInstance (hq ty r : Expr) (mems : Array Expr) : MetaM (Option Expr) := do
  let .forallE _ A (.forallE _ B body _) _ := ty | return none
  let s ← saveState
  if ← isDefEq A (← inferType r) then
    for m in mems do
      if ← withReducible (isDefEq (B.instantiate1 r) (← inferType m)) then
        return some (mkApp2 hq r m)
  s.restore
  let (i, h) := (r.getArg! 6, r.getArg! 7)
  if ← isDefEq A (← inferType i) then
    if ← withReducible (isDefEq (B.instantiate1 i) (← inferType h)) then
      let about (t : Expr) := t.isAppOfArity ``GetElem.getElem 8 && t.getArg! 5 == r.getArg! 5 &&
        t.getArg! 6 == i
      if ((body.instantiate #[h, i]).find? about).isSome then return some (mkApp2 hq i h)
  s.restore
  return none

/-- Add the facts of the items that `e` reads (`itemReads`) from the per-item hypotheses of the
context (`itemInstance`) that the context lacks; `none` if there is none to add. Without `e`, at the
reads of the context's facts; of a fact that is itself such an instance only at the read that it is the
instance at: an instance may read a further item (`xs[xs[i]]`, items that are indices), whose instance reads
the next one, without end. Each stays as
stated, not split (`destruct` would unfold a user predicate, `p xs[i]` to its `match`, which
`knownFact` does not recognize: the walk would add it again at every retry); a split of the
item reintroduces it, and `destruct` then reduces it at the case's constructor. -/
def itemFacts (g : MVarId) (e? : Option Expr) : TacticM (Option MVarId) := g.withContext do
  let mut reads ← (e?.toArray).flatMapM fun e => do itemReads (← instantiateMVars e)
  if reads.isEmpty && e?.isSome then return none
  let mut hyps := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let .forallE _ _ (.forallE _ B _ _) _ := ty | continue
    unless B.isAppOfArity ``Membership.mem 5 || B.isAppOfArity ``LT.lt 4 do continue
    if ← isProp ty then hyps := hyps.push (d.toExpr, ty)
  if hyps.isEmpty then return none
  -- the instances at the read `r`, with their types
  let instances (r : Expr) : TacticM (Array (Expr × Expr)) := do
    let mems ← [``Array.getElem_mem, ``Array.getElem_mem_toList, ``List.getElem_mem].toArray.filterMapM
      fun lem => observing? (mkAppM lem #[r.getArg! 7])
    hyps.filterMapM fun (hq, ty) => do
      let some pf ← itemInstance hq ty r mems | return none
      return some (pf, ← instantiateMVars (← inferType pf))
  if e?.isNone then
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      unless ← isProp ty do continue
      let rs ← itemReads ty
      let own ← rs.filterM fun r => return (← instances r).any (·.2 == ty)
      for r in if own.isEmpty then rs else own do unless reads.contains r do reads := reads.push r
  let mut facts := #[]
  for r in reads do
    for (pf, fty) in ← instances r do
      if facts.any (·.2 == fty) || (← knownFact fty) then continue
      facts := facts.push (pf, fty)
  if facts.isEmpty then return none
  trace[fsym] "item facts: {facts.map (·.2)}"
  let mut g := g
  for (pf, fty) in facts do
    let (_, g') ← (← g.assert `hi fty pf).intro1P
    g := g'
  return some g

/-! ## Rules -/

/-- The command of `x` that sequential rules are about: `c` of a `ConcM.liftMem c`. -/
def memCmd? (x : Expr) : Option Expr :=
  if x.isAppOfArity ``ConcM.liftMem 3 then some x.appArg! else none

/-- Unfold the command `cmd` of a `CTriple` rule until its head is that of the program's command
`x` (a table call `t.call f a` or `(CVTable.dispatch t fns).alloc …` is an indirect call). -/
partial def unfoldToHead (cmd x : Expr) (fuel : Nat := 6) : MetaM Expr := do
  -- a contract about a function `fun a => extCall …` applied to the call's arguments
  let cmd := cmd.headBeta
  if fuel == 0 || headKey cmd == headKey x then return cmd
  match ← unfold1 cmd with
  | some c' => unfoldToHead c' x (fuel - 1)
  | none => return cmd

/-- The unknown `a` of a tuple type `α × β` as the pair of two fresh unknowns, each again a pair
where its type is a tuple (the right-nested argument tuple of a call, `Ptr × Slice × BitVec 64`).
A tuple is the pair of its projections (structure eta), so every value of `a` is one of the pair:
the expansion loses no instance. `false` if `a` is not an unassigned unknown of a tuple type. -/
partial def etaTuple (a : Expr) : MetaM Bool := do
  let .mvar m := a | return false
  if ← m.isAssigned then return false
  let ty ← whnfD (← instantiateMVars (← inferType a))
  unless ty.isAppOfArity ``Prod 2 do return false
  let x ← mkFreshExprMVar ty.appFn!.appArg!
  let y ← mkFreshExprMVar ty.appArg!
  unless ← isDefEq a (← mkAppM ``Prod.mk #[x, y]) do return false
  discard <| etaTuple x
  discard <| etaTuple y
  return true

/-- A rule's unknowns among `args` of a tuple type that its command `cmd` mentions, as tuples of
unknowns (`etaTuple`): an interface contract `∀ a, CTriple (P a) (g a) (Q a)` (`FnSpec`) whose
function reads its argument tuple by projections (`fun a => extCall (Ext.call0 f a.1 a.2.1 a.2.2)`)
then unifies with a call's arguments component by component; `?a.1 =?= w` does not assign `?a`.
`true` if one was expanded. -/
def etaTupleArgs (args : Array Expr) (cmd : Expr) : MetaM Bool := do
  let ms := ((← instantiateMVars cmd).collectMVars {}).result
  args.foldlM (init := false) fun done a => do
    unless a.isMVar && ms.contains a.mvarId! do return done
    return (← etaTuple a) || done

/-- Run `x`; a heartbeat or recursion limit hit inside it (a runtime exception, which no `catch`
of the walk sees) is reported with `what` (the rule and the command it was trying) and rethrown:
the limit ends the run, at the step that hit it. -/
def reportLimit {α : Type} (what : MessageData) (x : TacticM α) : TacticM α :=
  tryCatchRuntimeEx x fun ex => do
    if ex.isRuntime then
      logError m!"fsym: {if ex.isMaxHeartbeat then "heartbeat" else "recursion depth"} limit in {what}"
    throw ex

/-- A sum of products: each monomial, its factors in a fixed order, with its literal factor. -/
abbrev Poly := Array (Array Expr × Nat)

/-- `k` times the monomial `m`, added. -/
def Poly.add (p : Poly) (m : Array Expr) (k : Nat) : Poly :=
  if k == 0 then p else match p.findIdx? (·.1 == m) with
  | some i => p.modify i fun (m, n) => (m, n + k)
  | none => p.push (m, k)

/-- What `p` has more of than `q`, monomial by monomial. -/
def Poly.minus (p q : Poly) : Poly := p.filterMap fun (m, k) =>
  let n := (q.find? (·.1 == m)).elim 0 (·.2)
  if n < k then some (m, k - n) else none

def Poly.toExpr (p : Poly) : MetaM Expr := do
  let mut e := mkNatLit ((p.find? (·.1.isEmpty)).elim 0 (·.2))
  for (m, k) in p do
    let some x := m[0]? | continue
    let x ← m[1:].foldlM (init := x) fun a b => mkAppM ``HMul.hMul #[a, b]
    let x ← if k == 1 then pure x else mkAppM ``HMul.hMul #[mkNatLit k, x]
    e ← if e.nat? == some 0 then pure x else mkAppM ``HAdd.hAdd #[x, e]
  return e

/-- The natural number `e` as a sum of products; a term that is neither is a factor. -/
partial def Poly.of (e : Expr) : MetaM Poly := do
  let e := e.consumeMData
  if let some n ← evalNat e then return Poly.add #[] #[] n
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) =>
    return (← Poly.of b).foldl (fun p (m, k) => p.add m k) (← Poly.of a)
  | (``HMul.hMul, #[_, _, _, _, a, b]) =>
    let (p, q) := (← Poly.of a, ← Poly.of b)
    return p.foldl (init := #[]) fun r (m, k) => q.foldl (init := r) fun r (m', k') =>
      r.add ((m ++ m').qsort Expr.quickLt) (k * k')
  | (``Nat.succ, #[a]) => return (← Poly.of a).add #[] 1
  | _ => return #[(#[e], 1)]

/-- The sums `a = b` of products are equal: by `omega`, else with the products distributed and the factors
of each ordered. The factors are variables there, which come before the literals in that order, so each
product is linear in the product of its variables (`d * m * 3`). -/
def provePolyEq (a b : Expr) : MetaM (Option Expr) := do
  let ty ← mkEq a b
  if let some h ← omegaRaw #[] ty then return some h
  let atoms := ((← Poly.of a) ++ (← Poly.of b)).foldl (init := #[]) fun xs (m, _) =>
    m.foldl (init := xs) fun xs x => if xs.contains x then xs else xs.push x
  let rewrite (names : List Name) (inv : Bool) (e : Expr) : MetaM Simp.Result := do
    let thms ← names.foldlM (init := ({} : SimpTheorems)) fun thms n => thms.addConst n (inv := inv)
    return (← simp e (← Simp.mkContext (simpTheorems := #[thms])
      (congrTheorems := ← getSimpCongrTheorems))).1
  withLocalDeclsDND (atoms.map fun _ => (`x, mkConst ``Nat)) fun xs => do
    let ty := ty.replace fun e => (atoms.idxOf? e).map (xs[·]!)
    let r ← rewrite [``Nat.mul_add, ``Nat.add_mul, ``Nat.mul_assoc, ``Nat.mul_comm, ``Nat.mul_left_comm]
      false ty
    let r ← r.mkEqTrans (← rewrite [``Nat.mul_assoc] true r.expr)
    let h? ← if r.expr.isTrue then pure (some (mkConst ``True.intro)) else omegaRaw #[] r.expr
    h?.mapM fun h => return (← instantiateMVars (← r.mkEqMPR h)).replaceFVars xs atoms

/-- The unknown `u` (or `u x y`, after its context's locals `x`, `y` were reverted, and perhaps replaced by
terms) in a deadline whose length the walk determines (a loop body's, `CTriple.deadline_loop_measure`): at
least `lack` and an unknown rest. `false` if `lack` names a local that `u` may not (a stop count that is
not the same for every run of the body). -/
def openDeadline (u lack : Expr) : MetaM Bool := do
  let .mvar m := u.getAppFn | return false
  if ← m.isAssigned then return false
  let xs := u.getAppArgs
  let decl ← m.getDecl
  let rest ← withLCtx decl.lctx decl.localInstances do mkFreshExprMVar decl.type
  forallBoundedTelescope decl.type xs.size fun zs _ => do
    let lack := lack.replace fun e => if e.isFVar then (xs.idxOf? e).bind (zs[·]?) else none
    m.checkedAssign (← mkLambdaFVars zs (← mkAppM ``HAdd.hAdd #[lack, mkAppN rest zs]))

/-- The stops `d₁` of a deadline `d` that a command takes, the rest `d₂`, and `d₁ + d₂ = d`. Both are
read as sums of products, so a caller's `5 * d` pays for five calls of a callee with the deadline `d`,
and `d * (n + 1)` for a loop of `n + 1` of them; a deadline that ends in an unknown grows by what it
lacks (`openDeadline`); else `d₁ ≤ d` by the facts, and the rest is `d - d₁`. -/
partial def splitDeadline (d₁ d : Expr) : TacticM (Option (Expr × Expr)) := do
  let (d₁, d) := (← instantiateMVars d₁, ← instantiateMVars d)
  if let (some a, some b) := (← (evalNat d₁).run, ← (evalNat d).run) then
    if a ≤ b then return some (mkNatLit (b - a), ← mkEqRefl d) else return none
  let (p₁, p) := (← Poly.of d₁, ← Poly.of d)
  let lack := p₁.minus p
  if lack.isEmpty then
    let rest ← (p.minus p₁).toExpr
    let some hd ← provePolyEq (← mkAppM ``HAdd.hAdd #[d₁, rest]) d | return none
    return some (rest, hd)
  if let some (#[u], _) := p.find? fun (m, k) => m.size == 1 && k == 1 && m[0]!.getAppFn.isMVar then
    unless ← openDeadline u (← lack.toExpr) do return none
    return ← splitDeadline d₁ d
  let h ← mkFreshExprMVar (← mkAppM ``LE.le #[d₁, d])
  unless ← arith h.mvarId! (quick := true) do return none
  return some (← mkAppM ``HSub.hSub #[d, d₁],
    ← mkAppM ``Nat.add_sub_cancel' #[← instantiateMVars h])

/-- The tag of the goal `d₁ + ?rest = d` of a loop in a goal with the deadline `d`: the walk of the body
determines the stops of one run, an unknown of `d₁`, so the split comes after it (`settleDeadline`). -/
def deadlineTag : Name := `fsym.deadline

/-- The split `d₁ + ?rest = d` of the deadline at a loop, its body walked: an unknown rest of the body's
deadline is not needed, and the measure is written out. `false`: `d` does not pay for the loop. -/
def settleDeadline (h : MVarId) : TacticM Bool := h.withContext do
  let isMeas env c := match c with
    | .str B "meas" => (loopInvOf env B).2.1 == some c
    | _ => false
  let (some (_, l, d)) := (← instantiateMVars (← h.getType)).eq? | return false
  let (``HAdd.hAdd, #[_, _, _, _, d₁, rest]) := l.getAppFnArgs | return false
  for m in ← getMVars d₁ do
    let ty ← instantiateMVars (← m.getType)
    let zero ← forallTelescope ty fun xs _ => mkLambdaFVars xs (mkNatLit 0)
    unless ← m.checkedAssign zero do return false
  let env ← getEnv
  let d₁' ← reduceProjs (← Core.betaReduce (← deltaExpand (← instantiateMVars d₁) (isMeas env)))
  -- (a measure of literal locals at the entry: `(3#64).toNat`, `n - 0`)
  let thms ← ({} : SimpTheorems).addConst ``Nat.sub_zero
  let (v, _) ← simp d₁' (← Simp.mkContext (simpTheorems := #[thms])
    (congrTheorems := ← getSimpCongrTheorems)) (simprocs := #[← Simp.getSimprocs])
  let some (r, pf) ← splitDeadline v.expr d | return false
  unless ← rest.mvarId!.checkedAssign r do return false
  let add ← withLocalDeclD `z (mkConst ``Nat) fun z => do
    mkLambdaFVars #[z] (← mkAppM ``HAdd.hAdd #[z, r])
  let pf ← mkEqTrans (← mkCongrArg add (← v.getProof)) pf
  h.assign (← mkExpectedTypeHint pf (← instantiateMVars (← h.getType)))
  return true

/-- A stop of a call that one thread answers itself. -/
def isStop (x : Expr) : Bool := x.isAppOfArity ``ConcM.sync 2 || x.isAppOfArity ``ConcM.yield 1

/-- Try a rule on the command `x` of `x >>= f`. Returns the continuation goal and side goals.
A sequential rule is total (`FTotalTriple`, every backend) or partial (`FTriple`, the partial
backends); in the concurrent backend it executes a `ConcM.liftMem c` command (about `c`), and a
`CTriple` rule a concurrent command. `unrefuted`: no rule with a refuted side goal is wanted
(`refutedSide`), so it fails before its other side goals are solved. -/
def tryRule (g : MVarId) (rule : Expr) (x f : Expr) (keepPre := false) (recCmd := false)
    (unrefuted := false) :
    TacticM (Option (MVarId × List MVarId)) :=
  g.withContext do
  let active := (← (← caches).recBoundary.get).isSome
  let s ← saveState
  -- (every failed rule attempt restores the arithmetic caches too, as the planner's)
  let restoreArith ← (← caches).saveArith
  let rollback : TacticM Unit := do s.restore; restoreArith
  try
    let (g, L, α, P, _, Q) ← view g
    let (args, _, concl) ← forallMetaTelescope (← inferType rule)
    let concl ← whnfR concl
    let some (kind, cmd) := ruleConcl? concl | do
      trace[fsym] "rule {rule}: not a triple {concl}"; rollback; return none
    -- a rule about a callee with a deadline of its own, in a goal with one; a rule about any
    -- other concurrent command than a stop says nothing about its termination (an entry of a table
    -- with deadlines, `CVTable.deadline`, reduces to one)
    let cmd' ← if L.dl.isSome then whnfR cmd else pure cmd
    let (cmd, own?) := if cmd'.isAppOfArity ``ConcM.deadline 4
      then (cmd'.getArg! 3, some (cmd'.getArg! 2)) else (cmd, none)
    if own?.isSome != (L.dl.isSome && kind == ``CTriple && !isStop x) then rollback; return none
    let rawCmd := cmd
    let cmdView ← if recCmd then recCommandView cmd else pure ({ expr := cmd } : Simp.Result)
    let cmd ← if recCmd then reduceCtorProjs cmdView.expr else pure cmd
    let ca := concl.getAppArgs
    -- The three trailing arguments are always the precondition, command and postcondition.
    let (β, P₀, Q₀) := (ca[ca.size - 4]!, ca[ca.size - 3]!, ca.back!)
    let mut kind := kind
    if let some logic := ruleLogic? concl then
      -- Specialize the rule's logic, never infer an unknown goal logic from a rule.
      if L.conc || L.thr || L.L.hasExprMVar then rollback; return none
      if L.err then
        -- (in an error goal: its total instance, a total rule, `FErrTriple.ofTotal`)
        unless ← isDefEq logic (mkConst ``FLogic.total) do rollback; return none
        kind := ``FTotalTriple
      else unless ← isDefEq logic L.L do rollback; return none
    -- an error rule (a command that throws) only in an error goal, with its error predicate
    if kind == ``FErrTriple then
      unless L.err do rollback; return none
      unless ← isDefEq ca[0]! L.L do rollback; return none
    -- the command the rule is about, and whether the rule applies in this backend: a thread's
    -- rule only in a thread logic or a call (`CTriple`, whose `MemM` steps are a thread's;
    -- sequential logics read theirs from the sequential rules), a sequential rule there with
    -- the locality of its command (`ofSeq`)
    let target? : Option Expr :=
      if kind == ``CTriple then (if L.conc && (memCmd? x).isNone then some x else none)
      else if isThreadKind kind && !(L.thr || L.conc) then none
      else if L.dl.isSome && (kind == ``FTriple || kind == ``FTTriple) then none
      else if L.conc then memCmd? x
      else if (kind == ``FTriple || kind == ``FTTriple) && !L.part then none
      else some x
    let some tx := target? | rollback; return none
    -- a sequential rule in a thread: its command must be local to the thread that owns the
    -- rule's precondition (`ThreadLocal`, solved last by the locality providers, once `P₀` is
    -- known); a command that no provider is about gets no plan
    let local? := if (L.thr || L.conc) && kind != ``CTriple && !isThreadKind kind then
      some (mkAppN (mkConst ``ThreadLocal) #[β, P₀, tx]) else none
    if let some t := local? then
      let t ← normCmds t
      let (atomL, wholeL) ← providerLemmas ``ThreadLocal (← assnIdx t) (← cmdHeads t)
      -- (or its definition, unfolded by the provider search: `providerCands`)
      if atomL.isEmpty && wholeL.isEmpty && (← unfold1 t.appArg!).isNone then rollback; return none
    let local? ← local?.mapM (mkFreshExprMVar ·)
    if kind == ``CTriple then
      -- the projections of an interface's tables and argument tuples (`(env e).alloc f (c, n, …)`)
      -- and the table's arms (`Table.callOr`'s `t.map …`) reduced first, so that a literal
      -- argument unifies as written, not in its unfolded form
      let cmd ← reduceProjs (← unfoldToHead (← instantiateMVars cmd) tx)
      let cmd ← reduceProjs (← expandMapLits cmd)
      unless headKey cmd == headKey tx do rollback; return none
      -- (an interface contract's argument tuple `a` of `g a`, which the command reads by its
      -- projections, `Ext.call0 f a.1 a.2.1 a.2.2`: the tuple of unknowns, `etaTupleArgs`)
      -- (an oracle's pick argument by argument, `unifyKeyed`: where the pointers differ, `N` against
      -- `?p.add ?k`, `isDefEq` would unfold the count of the op's choices on both sides)
      let pick := tx.isAppOfArity ``ConcM.sync 2 && (tx.getArg! 1).isAppOf ``SyncOp.pick
      let unify (cmd : Expr) := if pick then unifyKeyed cmd tx else isDefEq cmd tx
      unless ← unify cmd <||> (etaTupleArgs args cmd <&&> do unify (← instantiateMVars cmd)) do
        trace[fsym] "rule {rule}: command{indentExpr cmd}\ndoes not unify with{indentExpr tx}"
        rollback; return none
    else
      unless ← unifyKeyed cmd tx do rollback; return none
    trace[fsym] "rule {rule}: command unified"
    fixByFacts args
    if ← instArgsMissing args then
      trace[fsym] "rule {rule}: no instance"; rollback; return none
    let P₀i ← normNatLits (← instantiateMVars P₀)
    let sizes ← ruleRegionSizes P₀i args
    let whole := P₀i.isMVar
    let mut R := mkConst empN
    -- `EUpd P (P₀ ⋆ R)` by the planner, when the rule's precondition is not literally there
    let mut planned : Option Expr := none
    let mut preLeft : List MVarId := []
    if whole then
      unless ← isDefEq P₀ P do rollback; return none
    else
      -- frame inference: each atom of the rule's precondition is an atom of `P`
      let ats := atoms P
      let mut used := Array.replicate ats.size false
      let mut literal := true
      let sLit ← saveState
      let restoreLiteralArith ← (← caches).saveArith active
      for a in atoms P₀i do
        let mut found := false
        for i in [0:ats.size] do
          unless used[i]! do
            let s' ← saveState
            let restoreAtomArith ← (← caches).saveArith active
            if ← unifyAtom a ats[i]! then
              used := used.set! i true; found := true; break
            s'.restore; restoreAtomArith
        unless found do literal := false; break
      if literal && !(← regionSizesMeet sizes) then literal := false
      if literal then
        let mut rest := #[]
        for i in [0:ats.size] do
          unless used[i]! do rest := rest.push ats[i]!
        R := sepOf rest
      else
        sLit.restore; restoreLiteralArith
        let fr ← mkFreshExprMVar (mkConst ``Zig.FAssn)
        let hE ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``EUpd #[P, mkSep P₀i fr])
        let (left, missed) ← withPlanNotes (closeEntail hE.mvarId! sizes)
        unless left.isEmpty do
          -- Only a committed, fully determined frame may retain pure obligations. A missing
          -- resource plan stays the original call; no entailment/data unknown is invented.
          let determined ← if keepPre && (← hE.mvarId!.isAssigned) then do
              let fr ← instantiateMVars fr
              pure (!fr.hasExprMVar && (← left.allM fun m => m.withContext do
                let t ← instantiateMVars (← m.getType)
                pure (!t.hasExprMVar && !t.isAppOfArity ``EUpd 2) <&&> isProp t))
            else pure false
          unless determined do
            trace[fsym] "rule {rule}: no plan for its precondition"
            rollback; notePlan rule missed; return none
          -- (determined only by the rest of the plan, e.g. an existential's witness that a later
          -- atom fixed: proved by arithmetic now, if the facts show them; a quick probe, since
          -- the rule may still be rolled back)
          preLeft ← left.filterM fun m => return !(← arith m (quick := true))
        R ← instantiateMVars fr
        planned := some (← instantiateMVars hE)
    synthInstArgs args
    let sides := (← args.filterM fun a => do
      if ← a.mvarId!.isAssigned then return false
      isProp (← inferType a)).toList.map (·.mvarId!) ++ (local?.map (·.mvarId!)).toList
    -- (an instance only by `solveSides`: a `LawfulEnc` may come from its layout)
    if unrefuted then
      if ← refutedSide (← sides.filterM fun m => return (← isClass? (← m.getType)).isNone) then
        trace[fsym] "rule {rule}: refuted {← sides.mapM fun g => do instantiateMVars (← g.getType)}"
        rollback; return none
    let some ruleLeft ← solveSides sides | do
      trace[fsym] "rule {rule}: side goals failed {← sides.mapM fun g => do instantiateMVars (← g.getType)}"
      rollback; return none
    let left := preLeft ++ ruleLeft
    -- every argument must be determined (a proof by a provider too)
    for a in args do
      let a ← instantiateMVars a
      if a.hasExprMVar && !(left.any fun m => a == .mvar m) then
        unless (← isProp (← inferType a)) && (a.collectMVars {}).result.all (left.contains ·) do
          trace[fsym] "rule {rule}: undetermined {a}"
          rollback; return none
    let mut r ← instantiateMVars (mkAppN rule args)
    if recCmd then
      -- A conditional family view may be propositionally equal, not definitionally equal.
      -- Transport the instantiated contract's command, retaining its original result/P/Q.
      let rawCmd ← instantiateMVars rawCmd
      let concl ← instantiateMVars concl
      let index := ca.size - 2
      let motive ← withLocalDeclD `command (← inferType rawCmd) fun z =>
        mkLambdaFVars #[z] (mkAppN concl.getAppFn (concl.getAppArgs.set! index z))
      let eq ← instantiateMVars (← cmdView.getProof' rawCmd)
      r ← mkEqMP (← mkCongrArg motive eq) r
    let Q₀ ← normNatLits (← instantiateMVars Q₀)
    let P₀ ← normNatLits (← instantiateMVars P₀)
    -- the rule in the backend's kind: `FTotalTriple` (sequential, total), `FTriple` (`P.step`,
    -- `C.step`), `CTriple` (`C.stepC`) or `FErrTriple` (`Er.stepE`)
    if L.conc && L.dl.isNone && kind == ``FTotalTriple then
      r ← mkAppM ``FTotalTriple.toPartial #[r]; kind := ``FTriple
    -- the sequential rule of a local command as a thread's rule (`ofSeq`)
    if let some hl := local? then
      let (ofSeq, k') := if kind == ``FTriple then (``FTTriple.ofSeq, ``FTTriple)
        else (``FTTotalTriple.ofSeq, ``FTTotalTriple)
      r ← mkAppM ofSeq #[r, ← instantiateMVars hl]; kind := k'
    -- a call (`CTriple`) is partial correctness: its steps are partial thread rules
    if L.conc && L.dl.isNone && kind == ``FTTotalTriple then
      r ← mkAppM ``FTTotalTriple.toPartial #[r]; kind := ``FTTriple
    let (stepN, stepAllN) :=
      if L.dl.isSome then
        (if kind == ``CTriple then (``D.stepC, ``D.stepAllC) else (``D.step, ``D.stepAll))
      else if kind == ``CTriple then (``C.stepC, ``C.stepAllC)
      else if L.conc then (``C.step, ``C.stepAll)
      else if L.thr then
        (if kind == ``FTTriple then (``Th.P.step, ``Th.P.stepAll) else (``Th.step, ``Th.stepAll))
      else if L.err then
        (if kind == ``FErrTriple then (``Er.stepE, ``Er.stepAllE) else (``Er.step, ``Er.stepAll))
      else if kind == ``FTriple then (``P.step, ``P.stepAll)
      else (``step, ``stepAll)
    -- the stops that a concurrent command takes of the deadline
    let mut Lk := L
    let mut dArgs : Array (Option Expr) := #[]
    let mut split : Option MVarId := none
    if let some (tgt, d) := L.dl then
      if kind == ``CTriple then
        let d₁ ← own?.getDM (pure (mkNatLit 1))
        let split? ← if !(← instantiateMVars d₁).hasExprMVar then splitDeadline d₁ d else do
          -- (a loop: the walk of its body determines the stops of one run)
          let d₂ ← mkFreshExprMVar (mkConst ``Nat)
          let hd ← mkFreshExprSyntheticOpaqueMVar
            (← mkEq (← mkAppM ``HAdd.hAdd #[d₁, d₂]) d) deadlineTag
          split := some hd.mvarId!
          pure (some (d₂, hd))
        let some (d₂, hd) := split? | do
          trace[fsym] "rule {rule}: the deadline {d} does not pay for {d₁} stops"; rollback; return none
        Lk := .deadline tgt d₂
        let d₁ ← instantiateMVars d₁
        let hd ← mkExpectedTypeHint hd
          (← mkEq (← mkAppM ``HAdd.hAdd #[d₁, Lk.stops]) L.stops)
        dArgs := #[some d₁, some Lk.stops, some hd]
        if own?.isNone then
          r ← if x.isAppOfArity ``ConcM.yield 1 then mkAppOptM ``D.of_yield #[tgt, none, none, r]
            else mkAppOptM ``D.of_stop #[tgt, x.appArg!, none, none, r]
    let kTy ← withLocalDeclD `v β fun v => do
      let pre := if whole then mkApp Q₀ v |>.headBeta else mkSep (mkApp Q₀ v |>.headBeta) R
      mkForallFVars #[v] (mkT Lk α pre (mkApp f v).headBeta Q)
    let k ← mkFreshExprSyntheticOpaqueMVar kTy
    if kind == ``FLogic.T then
      -- The contract is already in this logic. It need not prove total correctness.
      let mut post := Q₀
      if !whole then
        post ← withLocalDeclD `v β fun v => mkLambdaFVars #[v] (mkSep (mkApp Q₀ v).headBeta R)
        r ← mkAppOptM ``FLogic.frame #[L.L, β, P₀, R, tx, Q₀, r]
        if let some hE := planned then
          r ← mkAppOptM ``pre_eupd #[L.L, β, P, mkSep P₀ R, post, tx, hE, r]
        else
          r ← mkAppOptM ``pre_eq #[L.L, β, P, mkSep P₀ R, post, tx, ← acEq P (mkSep P₀ R), r]
      g.assign (← mkAppOptM ``FLogic.bind #[L.L, β, α, P, tx, post, Q, f, r, k])
    else if let some hE := planned then
      let Q₀R ← withLocalDeclD `v β fun v => do mkLambdaFVars #[v] (mkSep (mkApp Q₀ v).headBeta R)
      let fr ← if kind == ``CTriple || kind == ``FErrTriple then
          mkAppOptM (kind ++ `frame) #[none, none, P₀, R, Q₀, if L.dl.isSome then none else tx, r]
        else mkAppOptM (kind ++ `frame) #[none, P₀, R, Q₀, tx, r]
      let r' ← mkAppM (kind ++ `eupd) #[hE, fr]
      g.assign (← mkAppOptM stepAllN (#[some L.L, β, α, P, Q, tx, f, Q₀R] ++ dArgs ++ #[some r', some k]))
    else if whole then
      g.assign (← mkAppOptM stepAllN (#[some L.L, β, α, P, Q, tx, f, Q₀] ++ dArgs ++ #[some r, some k]))
    else
      let e ← acEq P (mkSep P₀ R)
      let g2 ← mkFreshExprSyntheticOpaqueMVar (mkT L α (mkSep P₀ R) (← mkAppM ``Bind.bind #[x, f]) Q)
      g.assign (← mkAppOptM (L.nm ``pre_eq) #[L.L, α, P, mkSep P₀ R, Q, none, e, g2])
      g2.mvarId!.assign (← mkAppOptM stepN (#[some L.L, β, α, P₀, R, Q, tx, f, Q₀] ++ dArgs ++ #[some r, some k]))
    let n := match f.consumeMData with | .lam n .. => n | _ => `v
    let (_, k') ← k.mvarId!.intro n
    Report.record g left "side_condition_not_proved" "rule_premise" (some x) (some rule)
    return some (k', left ++ split.toList)
  catch ex =>
    trace[fsym] "rule {rule} failed: {ex.toMessageData}"
    rollback; return none

/-- Try a **bind rule** (a `CTriple` rule about a command and the rest of the program, such as
an oracle's pick with its op, `CTriple.weakCasPtr_bind`) on the goal's whole program `c`: its
program unifies with `c` and its post with the goal's `Q`; its premises that are triples (about
the rest of the program, one per resumption) are the goals the walk goes on with, as the
continuation of an ordinary rule. A bind rule states its frame (a variable `R` of its
precondition, threaded into those premises): it takes the atoms of `P` its other atoms do not
(after an update planned for them, `closeEntail`). Returns the premise goals and the rule's side
goals that are left. -/
def tryBindRule (g : MVarId) (rule : Expr) : TacticM (Option (List MVarId × List MVarId)) :=
  g.withContext do
  let s ← saveState
  try
    let (g, L, α, P, c, Q) ← view g
    unless L.conc && L.dl.isNone do s.restore; return none
    let (args, _, concl) ← forallMetaTelescope (← inferType rule)
    let concl ← whnfR concl
    let some (kind, cmd) := ruleConcl? concl | s.restore; return none
    unless kind == ``CTriple && cmd.isAppOfArity ``Bind.bind 6 do
      trace[fsym] "bind rule {rule}: not a bind rule"; s.restore; return none
    let ca := concl.getAppArgs
    let (P₀, Q₀) := (ca[2]!, ca[4]!)
    unless (← isDefEq cmd c) && (← isDefEq Q₀ Q) do
      trace[fsym] "bind rule {rule}: program{indentExpr cmd}\ndoes not unify with{indentExpr c}"
      s.restore; return none
    -- the premises about the rest of the program (judgments) are not side goals
    let prems ← args.filterM fun a => do
      let t ← instantiateMVars (← inferType a)
      -- (its binders as written: reducing would unfold the judgment itself)
      forallTelescope t fun _ b => return (ruleConcl? b).isSome
    -- frame inference with the rule's frame variable
    let P₀i ← normNatLits (← instantiateMVars P₀)
    let sizes ← ruleRegionSizes P₀i args
    let (frames, own) := (atoms P₀i).partition (·.isMVar)
    let [fr] := frames.toList | do
      trace[fsym] "bind rule {rule}: no frame variable in {P₀i}"; s.restore; return none
    let ats := atoms P
    let mut used := Array.replicate ats.size false
    let mut literal := true
    let sLit ← saveState
    for a in own do
      let mut found := false
      for i in [0:ats.size] do
        unless used[i]! do
          let s' ← saveState
          if ← unifyAtom a ats[i]! then used := used.set! i true; found := true; break
          s'.restore
      unless found do literal := false; break
    if literal && !(← regionSizesMeet sizes) then literal := false
    let mut planned : Option Expr := none
    if literal then
      let mut rest := #[]
      for i in [0:ats.size] do
        unless used[i]! do rest := rest.push ats[i]!
      unless ← isDefEq fr (sepOf rest) do s.restore; return none
    else
      sLit.restore
      let hE ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``EUpd #[P, ← instantiateMVars P₀])
      let (left, missed) ← withPlanNotes (closeEntail hE.mvarId! sizes)
      unless left.isEmpty do
        trace[fsym] "bind rule {rule}: no plan for its precondition"; s.restore
        notePlan rule missed; return none
      planned := some (← instantiateMVars hE)
    synthInstArgs args
    let sides := (← args.filterM fun a => do
      if (← a.mvarId!.isAssigned) || prems.contains a then return false
      isProp (← inferType a)).toList.map (·.mvarId!)
    let some left ← solveSides sides | do
      trace[fsym] "bind rule {rule}: side goals failed"; s.restore; return none
    for a in args do
      if prems.contains a then continue
      let a ← instantiateMVars a
      if a.hasExprMVar && !(left.any fun m => a == .mvar m) then
        unless (← isProp (← inferType a)) && (a.collectMVars {}).result.all (left.contains ·) do
          trace[fsym] "bind rule {rule}: undetermined {a}"; s.restore; return none
    let r ← instantiateMVars (mkAppN rule args)
    let P₀ ← instantiateMVars P₀
    let pf ← match planned with
      | some hE => mkAppM ``CTriple.eupd #[hE, r]
      | none => mkAppOptM (L.nm ``pre_eq) #[L.L, α, P, P₀, Q, none, ← acEq P P₀, r]
    g.assign pf
    -- each premise a goal of the walk (its hypotheses introduced)
    let goals ← prems.toList.mapM fun a => do
      let (_, m) ← a.mvarId!.intros
      pure m
    Report.record g left "side_condition_not_proved" "rule_premise" (some c) (some rule)
    return some (goals, left)
  catch ex =>
    trace[fsym] "bind rule {rule} failed: {ex.toMessageData}"
    s.restore; return none

/-! ## Updates of the caller -/

/-- An update lemma `∀ …, EUpd P Q` (an argument of `fsym [u]`, a planner step at returns). A
local hypothesis that a substitution replaced is none (its rule no longer applies either). -/
private def updType? (e : Expr) : MetaM (Option Expr) := do
  try
    let ty ← instantiateMVars (← inferType e)
    return if ty.getForallBody.isAppOfArity ``EUpd 2 then some ty else none
  catch _ => return none

def isUpd (e : Expr) : MetaM Bool := do
  return (← updType? e).isSome

/-! ## Views of atoms (`@[fsym_view]`)

A view lemma `EUpd X Y` shows the atom `X` as `Y`: an atomic word as a region of plain bytes
(`apts_view`), a region as owned bytes with its facts (`regionIn_view`), owned bytes with those
facts as a region again (`regionIn_fold`). When a step finds no rule because the planner did not
find an atom (`noteWanted`: a rule's precondition, a return's postcondition), the state atoms of
that atom's block whose view provides its head are viewed (`viewStep`) and the step is tried again
on the new state: its facts and existentials open, its regions join with their neighbours, and
the planner carves the atom out of them. -/

/-- The block of an atom's first pointer argument (through `up`), if known. -/
def atomBlock? (a : Expr) : TacticM (Option Expr) := do
  let a ← instantiateMVars a
  let a := if a.isAppOfArity ``Zig.FAssn.up 1 then a.appArg! else a
  for x in a.getAppArgs do
    if x.hasLooseBVars then continue
    unless (← whnfR (← inferType x)).isConstOf ``Zig.Ptr do continue
    if x.hasExprMVar then return none
    return (← blockOf x).map (·.1)
  return none

/-- The `pts` of an atom `up (pts q a v)`: `(T, q, a, v)`. -/
def ptsArgs? (x : Expr) : MetaM (Option (Expr × Expr × Expr × Expr)) := do
  let x ← instantiateMVars x
  unless x.isAppOfArity ``Zig.FAssn.up 1 do return none
  let a := x.appArg!.consumeMData
  unless a.isAppOfArity ``Zig.pts 5 do return none
  return some (a.getArg! 0, a.getArg! 2, a.getArg! 3, a.getArg! 4)

/-- The unknown alignment of a `pts` atom of a view (the wanted atom fixed none): its type's
(`Enc.align`). -/
def defaultAligns (Y : Expr) : MetaM Unit := do
  for y in atoms (← instantiateMVars Y) do
    let some (T, _, al, _) ← ptsArgs? y | continue
    unless al.isMVar do continue
    if let some n ← natVal? (← mkAppOptM ``Zig.Enc.align #[T, none]) then
      discard <| isDefEq al (mkNatLit n)

/-- `X = Y` for a struct's pieces (`piecesF`) and the atoms that a specification writes for them:
by definition, else with the pieces' pointers added up (`pieceAt_eq`, `Ptr.add_add`). -/
def piecesEq (X Y : Expr) : TacticM (Option Expr) := do
  if ← isDefEq X Y then return some (← mkExpectedTypeHint (← mkEqRefl Y) (← mkEq X Y))
  let e ← mkFreshExprMVar (← mkEq X Y)
  unless ← closeWith e.mvarId! (← `(tactic| simp only [Zig.piecesF, Zig.SPiece.atom,
      Zig.SPiece.assn, Zig.pieceAt_eq, Zig.Ptr.add_add, Int.cast_ofNat_Int, Int.reduceAdd,
      Int.natCast_zero, Zig.Ptr.add_zero])) do return none
  return some (← instantiateMVars e)

/-- The atom of a struct's piece (`structLayoutOf?`: offset, size, alignment, field) at `q` as a
specification writes it: the field's `pts` of the value `val j` (field `j` of `fs`), or the gap's
bytes. -/
def pieceAtom (q : Expr) (fs : Array FieldInfo) (val : Nat → MetaM Expr) :
    Nat × Nat × Nat × Option Nat → MetaM Expr
  | (o, n, al, j?) => do
    let qo ← ptrAt q o
    let inner ← match j? with
      | some j => do mkAppOptM ``Zig.pts #[fs[j]!.ty, none, qo, mkNatLit al, ← val j]
      | none => mkAppM ``Zig.padBytes #[qo, mkNatLit n]
    mkAppM ``Zig.FAssn.up #[inner]

/-- `StructLayout.split` (`split`) or `StructLayout.join` for the layout `L`, its update's
`X` (split) or `Y` (join) unified with `e`, its decided hypothesis (the alignment) proved: the
proof and its `X` and `Y`. -/
def layoutUpd (lem : Name) (L : Expr) (split : Bool) (e : Expr) :
    TacticM (Option (Expr × Expr × Expr)) := do
  let c ← mkConstWithFreshMVarLevels lem
  let (args, _, concl) ← forallMetaTelescope (← inferType c)
  for a in args do
    if (← whnfR (← inferType a)).isAppOf ``Zig.StructLayout then
      unless ← isDefEq a L do return none
  unless ← isDefEq (if split then concl.appFn!.appArg! else concl.appArg!) e do return none
  let hal := args.back!.mvarId!
  unless ← closeWith hal (← `(tactic| decide)) do return none
  let h ← instantiateMVars (mkAppN c args)
  if h.hasExprMVar then return none
  let concl ← instantiateMVars concl
  return some (h, concl.appFn!.appArg!, concl.appArg!)

/-- A struct's atom `x = up (pts p a v)` split into its pieces (`StructLayout.split`, ledger #79):
`(Y, EUpd x Y)`, `Y` each field's `pts` at its offset and its type's alignment (`a` gives it), each
gap's bytes (`padBytes`); `none` if the type has no layout (`structLayoutOf?`). -/
def splitView? (x : Expr) : TacticM (Option (Expr × Expr)) := do
  let some (T, p, _, v) ← ptsArgs? x | return none
  let some (L, pcs) ← structLayoutOf? T | return none
  let some fs ← structFields? T | return none
  let some (h, _, Y') ← layoutUpd ``Zig.StructLayout.split L true (← instantiateMVars x)
    | return none
  let ys ← pcs.mapM fun pc => pieceAtom p fs (fun j => do reduceProjs (← mkAppM fs[j]!.proj #[v])) pc
  let Y := sepOf ys
  let some e ← piecesEq Y' Y | do trace[fsym] "split of {T}: pieces {Y'} not {Y}"; return none
  return some (Y, ← mkAppM ``EUpd.trans #[h, ← mkAppM ``atom_eq #[e]])

/-- A wanted struct atom `w = up (pts q a v)` joined from the state's atoms `ats` of its pieces
(`StructLayout.join`, ledger #79): the indices of the pieces' atoms, the struct's atom (of the
fields' values, at `a` or else its type's alignment) and `EUpd (pieces) (struct)`; `none` if
the type has no layout or a piece is not in the state. -/
def joinView? (ats : Array Expr) (w : Expr) : TacticM (Option (Array Nat × Expr × Expr)) := do
  let some (T, q, al, _) ← ptsArgs? w | return none
  if q.hasExprMVar then return none
  let some (L, pcs) ← structLayoutOf? T | return none
  let some fs ← structFields? T | return none
  let some a ← (do if let some a ← natVal? al then pure (some a) else
      natVal? (← mkAppOptM ``Zig.Enc.align #[T, none])) | return none
  -- (the unknowns that a piece's unification assigned are restored if a piece is missing)
  let s ← saveState
  let some r ← go T q L pcs fs a | s.restore; return none
  return some r
where go (T q L : Expr) (pcs : Array (Nat × Nat × Nat × Option Nat)) (fs : Array FieldInfo)
    (a : Nat) : TacticM (Option (Array Nat × Expr × Expr)) := do
  -- each piece's atom in the state, the fields' values from them
  let mut idx := #[]
  let mut ys := #[]
  let mut vals : Array Expr := #[]
  for f in fs do vals := vals.push (← mkFreshExprMVar f.ty)
  for pc in pcs do
    let pat ← pieceAtom q fs (fun j => pure vals[j]!) pc
    let mut found := none
    for i in [0:ats.size] do
      if idx.contains i then continue
      let s ← saveState
      if ← unifyAtom pat ats[i]! then found := some i; break
      s.restore
    let some i := found | return none
    idx := idx.push i
    ys := ys.push ats[i]!
  let Tw ← whnfR T
  let .const sn us := Tw.getAppFn | return none
  let ctor := getStructureCtor (← getEnv) sn
  let v := mkAppN (mkConst ctor.name us) (Tw.getAppArgs ++ (← vals.mapM instantiateMVars))
  if v.hasExprMVar then return none
  let Y ← mkAppM ``Zig.FAssn.up #[← mkAppOptM ``Zig.pts #[T, none, q, mkNatLit a, v]]
  let some (h, X', _) ← layoutUpd ``Zig.StructLayout.join L false Y | return none
  let some e ← piecesEq (sepOf ys) X' | do
    trace[fsym] "join of {T}: pieces {X'} not {sepOf ys}"; return none
  return some (idx, Y, ← mkAppM ``EUpd.trans #[← mkAppM ``atom_eq #[e], h])

/-- The head of a typed atom `up (pts …)` (`headKey`). -/
def ptsKey : Name := `lift ++ ``Zig.pts

/-- The heads of the atoms that state bytes and no value. -/
def rawKeys : List Name := [`lift ++ ``Zig.regionIn, `lift ++ ``Zig.bytesAt]

/-- The registered view `lem` at `args`, which its atoms' unification left partly unassigned: the
instances by synthesis, every hypothesis solved, nothing undetermined; an error otherwise. -/
def closeView (lem : Expr) (args : Array Expr) : TacticM Expr := do
  synthInstArgs args
  let sides ← args.filterM fun a => do
    if ← a.mvarId!.isAssigned then return false
    isProp (← inferType a)
  let some [] ← solveSides (sides.toList.map (·.mvarId!)) | throwError "hypotheses"
  let h ← instantiateMVars (mkAppN lem args)
  if h.hasExprMVar then throwError "undetermined"
  return h

/-- A wanted typed atom `w = up (pts q a v)` joined from the state's atoms `ats` by a registered
join (`@[fsym_view]`, `EUpd (X₁ ⋆ X₂) (up (pts q a _))`: an error union from its payload's cell and
the rest, `errPayload_join`), as `joinView?` joins a struct: the atoms' indices, the joined atom
(its value from the pieces, not `v`) and the update; `none` if a piece is not in the state. Wanted
bytes at `q` (`rawKeys`; `free`'s whole block) are joined too: the pieces give the type. -/
def joinLemma? (ats : Array Expr) (w : Expr) : TacticM (Option (Array Nat × Expr × Expr)) := do
  let some (T?, q, al?) ← (do
      if let some (T, q, al, _) ← ptsArgs? w then
        return if T.hasExprMVar then none else some (some T, q, some al)
      unless rawKeys.contains (headKey w) do return none
      let some q := w.appArg!.consumeMData.getAppArgs[0]? | return none
      return some (none, q, none)) | return none
  if q.hasExprMVar then return none
  for n in fsymViewExt.getState (← getEnv) do
    unless ((← getConstInfo n).type.getForallBody.getArg! 0).isAppOfArity sepN 2 do continue
    let s ← saveState
    try
      let lem ← mkConstWithFreshMVarLevels n
      let (args, _, concl) ← forallMetaTelescope (← inferType lem)
      let (X, Y) := (concl.appFn!.appArg!, concl.appArg!)
      let some (T', q', al', _) ← ptsArgs? Y | throwError "another join"
      unless ← withReducibleAndInstances (T?.elim (pure true) (isDefEq T' ·) <&&> isDefEq q' q) do
        throwError "another join"
      if let some al := al? then
        unless al.hasExprMVar || (← isDefEq al' al) do throwError "another alignment"
      let mut idx : Array Nat := #[]
      for x in atoms (← instantiateMVars X) do
        let mut found := none
        for i in [0:ats.size] do
          if idx.contains i then continue
          let s ← saveState
          if ← unifyAtom x ats[i]! then found := some i; break
          s.restore
        let some i := found | throwError "no atom for the piece {x}"
        idx := idx.push i
      let h ← closeView lem args
      return some (idx, ← instantiateMVars Y, h)
    catch ex => trace[fsym] "join {n} for {w}: {ex.toMessageData}"
    s.restore
  return none

/-- The typed atoms `x` and `w` hold values of different types: `x` is seen as something else for
`w` (a part of it, `splitFor` or a registered view). -/
def otherType (x w : Expr) : TacticM Bool := do
  let some (T, _, _, _) ← ptsArgs? x | return false
  let some (U, _, _, _) ← ptsArgs? w | return false
  return !U.hasExprMVar && !(← withNewMCtxDepth (withReducible (isDefEq T U)))

/-- A struct's atom `x` is split (`splitView?`) for the wanted atom `w` of a value of another type
(a field's): `x`'s type has a layout. -/
def splitFor (x w : Expr) : TacticM Bool := do
  let some (T, _, _, _) ← ptsArgs? x | return false
  return (← otherType x w) && (← structLayoutOf? T).isSome

/-- A combined demand records requested knowledge on the left and the original failed atom
on the right. Keep that target opaque, even when it contains several atoms. Other requests keep
their entire old expression; knowledge is never itself removed from the final target. -/
def viewDemand (request : Expr) : Expr × Array Expr :=
  if request.isAppOfArity sepN 2 then
    let knowledge := atoms request.appFn!.appArg!
    if !knowledge.isEmpty && knowledge.all (·.isAppOfArity ``Zig.known 2) then
      (request.appArg!, knowledge)
    else (request, #[])
  else (request, #[])

/-- Retain a combined demand's knowledge only from the source selected by a successful view.
Existing knowledge covers one requested occurrence each; new occurrences use the planner's
guarded extraction. Every heap atom, gap and framed occurrence stays intact. -/
def viewKnowledge (ats : Array Expr) (x Y h : Expr)
    (knowledge : Array Expr) : TacticM (Expr × Expr) := do
  if knowledge.isEmpty then return (Y, h)
  let known := ats.filter (·.isAppOfArity ``Zig.known 2)
  let mut used : Array Nat := #[]
  let mut viewSt? : Option St := none
  for a in knowledge do
    let a ← instantiateMVars a
    let unresolved := (a.getArg! 1).hasExprMVar && !(a.getArg! 0).hasExprMVar
    let source? ← if unresolved then knownSource? #[x] a else pure none
    let mut have_ := none
    for i in [0:known.size] do
      if used.contains i then continue
      let s ← saveState
      let ok ← unifyAtom a known[i]!
      s.restore
      if ok then have_ := some i; break
    if let some i := have_ then used := used.push i; continue
    let some (_, atom, hK) ← if unresolved then pure source? else knownSource? #[x] a
      | continue
    let viewSt ← match viewSt? with | some st => pure st | none => St.init x
    viewSt? := some (← viewSt.step #[0] #[atom, ← instantiateMVars a] hK)
  let some viewSt := viewSt? | return (Y, h)
  let viewSt ← viewSt.step #[0] #[Y] h
  return (sepOf viewSt.ats, viewSt.pf)

/-- A wanted typed atom `w = up (pts q a' v)` whose value the state's atoms `ats` own at `q` with
another alignment `a`: `EUpd.pts_align_le` if `a' ∣ a`; else a second typed atom of the block, at an
alignment that is a multiple of `a'` and a multiple of `a'` bytes away, gives it
(`EUpd.pts_align_of`). A struct's field is owned at its type's alignment (`ptsFields`), while an
access of an `extern` struct's field uses the alignment that the struct and the offset give. The
atoms' indices, what replaces them and the update. -/
def alignView? (ats : Array Expr) (w : Expr) :
    TacticM (Option (Array Nat × Array Expr × Expr)) := do
  let some (T, q, al, _) ← ptsArgs? w | return none
  if T.hasExprMVar || q.hasExprMVar then return none
  let some a' ← natVal? al | return none
  for h : i in [0:ats.size] do
    let some (U, p, b, _) ← ptsArgs? ats[i] | continue
    unless ← withNewMCtxDepth <| withReducible <| isDefEq U T do continue
    unless ← withNewMCtxDepth (withReducible (isDefEq p q)) <||> return (← proveEq p q).isSome do
      continue
    if (← natVal? b) == some a' then return none
    let x := ats[i].appArg!.consumeMData
    let Y ← mkAppM ``Zig.FAssn.up #[mkAppN x.getAppFn ((x.getAppArgs.set! 2 q).set! 3 al)]
    let s ← saveState
    let update (lem : Name) (X Y : Expr) : TacticM (Option Expr) := do
      let c := mkConst lem
      let (args, _, concl) ← forallMetaTelescope (← inferType c)
      unless ← isDefEq concl (← mkAppM ``EUpd #[X, Y]) do return none
      for m in args do
        if ← m.mvarId!.isAssigned then continue
        let ty ← instantiateMVars (← inferType m)
        unless ← isProp ty do return none
        if let some (_, y, z) := ty.eq? then
          let some h ← proveEq y z | return none
          unless ← isDefEq m h do return none
        else unless ← closeWith m.mvarId! (← `(tactic| decide)) <||> arith m.mvarId! do return none
      return some (← instantiateMVars (mkAppN c args))
    if let some h ← update ``EUpd.pts_align_le ats[i] Y then return some (#[i], #[Y], h)
    s.restore
    for h : j in [0:ats.size] do
      if i == j then continue
      let some (_, _, c, _) ← ptsArgs? ats[j] | continue
      unless (← natVal? c).any (· % a' == 0) do continue
      if let some h ← update ``EUpd.pts_align_of (mkSep ats[i] ats[j]) (mkSep Y ats[j]) then
        return some (#[i, j], #[Y, ats[j]], h)
      s.restore
    return none
  return none

/-- The goal is an update `EUpd P Q` (the planner left it). -/
def isUpdGoal (m : MVarId) : TacticM Bool := isUpd (.mvar m)

mutual

/-- A hypothesis `∀ …, EUpd P Q` of a view proved by the planner, with the views and the facts of
`P`'s atoms (`entailRetry`), as `fsym_entail` proves it: `false` if anything is left. The unknowns
of `Q` that the planner found (a frame `?X p`) stay assigned. -/
partial def closeUpdSide (m : MVarId) : TacticM Bool := do
  let ref := (← caches).wanted
  let saved ← ref.get
  try
    let (_, m) ← m.intros
    m.withContext do
      let t ← instantiateMVars (← m.getType)
      let rP ← unfoldReduceEq t.appFn!.appArg!
      let rt ← Simp.mkCongrFun (← Simp.mkCongrArg t.appFn!.appFn! rP) t.appArg!
      let m ← applySimpResultToTarget m t rt
      let s ← saveState
      ref.set #[]
      if (← closeEntail m).isEmpty then return true
      s.restore
      return (← entailRetry m 3).any (·.isEmpty)
  finally ref.set saved

/-- A wanted atom `w` of a predicate family seen from a state atom of the same family over other
parameters (a list over the nodes that a specification names, for the list over the nodes that a
loop's invariant names): a registered view `EUpd X Y` whose `X` and `Y` have `w`'s head
(`listSeg_mono`), its hypotheses `∀ …, EUpd _ _` by the planner (`closeUpdSide`). The atom's index,
the atom seen and the update. -/
partial def congrView? (ats : Array Expr) (w : Expr) : TacticM (Option (Nat × Expr × Expr)) := do
  let k := headKey w
  for n in fsymViewExt.getState (← getEnv) do
    let body := (← getConstInfo n).type.getForallBody
    unless headKey (body.getArg! 0) == k && headKey (body.getArg! 1) == k do continue
    for h : i in [0:ats.size] do
      unless headKey ats[i] == k do continue
      let s ← saveState
      try
        let lem ← mkConstWithFreshMVarLevels n
        let (args, _, concl) ← forallMetaTelescope (← inferType lem)
        unless ← isDefEq concl.appArg! w <&&> isDefEq concl.appFn!.appArg! ats[i] do
          throwError "another atom"
        for a in args do
          if ← a.mvarId!.isAssigned then continue
          unless (← inferType a).getForallBody.isAppOfArity ``EUpd 2 do continue
          unless ← closeUpdSide a.mvarId! do throwError "hypothesis {← inferType a}"
        let h ← closeView lem args
        let Y ← instantiateMVars concl.appArg!
        if Y == ats[i] then throwError "the same atom"
        return some (i, Y, h)
      catch ex => trace[fsym] "view {n} of {ats[i]} for {w}: {ex.toMessageData}"
      s.restore
  return none

/-- View the state atoms that provide an atom the planner did not find (`wanted`, from
`noteWanted`): an atom `x` of the head of a view lemma `EUpd X Y` whose `Y` has an atom of the
wanted head, in the wanted atom's block; `Y`'s atoms of that head unify with the wanted one where
they can (a fold's alignment; else the type's, `defaultAligns`), the lemma's hypotheses are side
goals that must all be proved. A view with an atom that unifies with the wanted one goes before a
view that only has its head (a slice as a whole array before its two parts at some index,
`offered_arr`, `offered_arr_split`). A struct is a view of its fields' atoms and they of it (ledger
#79): a wanted struct atom is joined from its pieces' atoms (`joinView?`), and a struct atom of
the wanted atom's block is split into its pieces for a wanted atom of another type
(`splitFor`). A typed atom that is no struct's has the registered views (`errPayload_split`: the
payload of an error union), and a registered join gives it back (`joinLemma?`).
`(P', EUpd P P')` for the viewed state `P'`, or `none` if no atom was viewed. For a step's
precondition (`viewStep`) and an entailment's state (`fsym_entail`: bytes as the region a
postcondition names, ledger #48).

A wanted atom that names a value comes before one of raw bytes, whichever rule asked first: the
view as bytes keeps the value only as a fact about them, and the atom that names it is then gone. -/
partial def viewAtoms (P : Expr) (wanted : Array AbstractMVarsResult) : TacticM (Option (Expr × Expr)) := do
  let lemmas := fsymViewExt.getState (← getEnv)
  if lemmas.isEmpty || wanted.isEmpty then return none
  let s ← saveState
  let mut st ← St.init P
  let mut viewed : Array Expr := #[]
  -- (a request of a branch that the planner split off can name a local of that branch)
  let lctx ← getLCtx
  let (raw, valued) := (wanted.filter (!hasFVarOutside lctx ·.expr)).partition fun wa =>
    rawKeys.contains (headKey (viewDemand wa.expr.getLambdaBody).1)
  for wa in valued ++ raw do
    let (_, _, request) ← openAbstractMVarsResult wa
    let (w, knowledge) := viewDemand request
    let k := headKey w
    if k == .anonymous || k == `fvar then continue
    -- the wanted atom of a family over other parameters, or a typed value at another alignment
    if k != ptsKey then
      if let some (i, Y, h) ← congrView? st.ats w then
        trace[fsym] "view: {Y}"
        st ← st.step #[i] #[Y] h
        viewed := viewed.push Y
        continue
    else if let some (idx, outs, h) ← alignView? st.ats w then
      trace[fsym] "view: alignment {outs}"
      st ← st.step idx outs h
      viewed := viewed ++ outs
      continue
    -- (an atom of an unknown block names no atoms to view: a one-way view would lose others)
    let some wb ← atomBlock? w | continue
    -- a wanted struct joined from its pieces' atoms (ledger #79), or by a registered join (also for
    -- the bytes of a value in pieces: the typed value first, viewed as bytes at the retry)
    if k == ptsKey || rawKeys.contains k then
      let join? ← match ← joinView? st.ats w with
        | some r => pure (some r)
        | none => joinLemma? st.ats w
      if let some (idx, Y, h) := join? then
        trace[fsym] "view: join {Y}"
        st ← st.step idx #[Y] h
        viewed := viewed.push Y
        continue
    let mut i := 0
    while i < st.ats.size do
      let x := st.ats[i]!
      -- (an atom of the wanted head only if it holds another type: a struct's, split for a field
      -- of it, or one with a registered view, `errPayload_split`)
      let typed := !viewed.contains x && headKey x == k && k == ptsKey
      let split ← if typed then splitFor x w else pure false
      let other ← if typed && !split then otherType x w else pure split
      let skip ← if viewed.contains x || (headKey x == k && !other) then pure true
        else match ← atomBlock? x with
          | some xb => pure !(← withReducible (isDefEq xb wb))
          | none => pure true
      if skip then i := i + 1; continue
      -- a struct's atom split into its pieces for a wanted field's (ledger #79)
      if split then
        if let some (Y, h) ← splitView? x then
          trace[fsym] "view: split {x}"
          st ← st.step #[i] #[Y] h
          viewed := viewed.push Y
        i := i + 1; continue
      -- the first view with an atom that is the wanted one; else the first with an atom of its head
      let mut y? : Option (Expr × Expr) := none
      let mut byHead? : Option (Expr × Expr × Tactic.SavedState) := none
      for n in lemmas do
        let s' ← saveState
        try
          let lem ← mkConstWithFreshMVarLevels n
          let (args, _, concl) ← forallMetaTelescope (← inferType lem)
          let (X, Y) := (concl.appFn!.appArg!, concl.appArg!)
          unless headKey X == headKey x && (Y.find? (headKey · == k)).isSome do
            throwError "another view"
          unless ← withReducibleAndInstances (isDefEq X x) do throwError "another atom"
          let mut exact := false
          for y in atoms Y do
            if headKey y == k then
              let s2 ← saveState
              if ← isDefEq y w then exact := true else s2.restore
          unless exact || byHead?.isNone do throwError "another atom of the wanted head"
          defaultAligns Y
          let h ← closeView lem args
          let r := (← instantiateMVars Y, h)
          if exact then
            trace[fsym] "view {n}: {x}"
            y? := some r
            break
          trace[fsym] "view {n} (by the head): {x}"
          byHead? := some (r.1, r.2, ← saveState)
          s'.restore
        catch ex =>
          trace[fsym] "view {n} of {x}: {ex.toMessageData}"
          s'.restore
      if y?.isNone then
        if let some (Y, h, s2) := byHead? then
          s2.restore
          y? := some (Y, h)
      let some (Y, h) := y? | i := i + 1; continue
      -- (requested knowledge that cannot be derived keeps the view without it, like the
      -- planner's other failed probes; `viewKnowledge` itself only extends `Y`)
      let sv ← saveState
      let (Y, h) ← try viewKnowledge st.ats x Y h knowledge
        catch ex =>
          trace[fsym] "view knowledge of {x}: {ex.toMessageData}"
          sv.restore; pure (Y, h)
      -- (the view is now first, the atoms before `i` one further: the next is still at `i + 1`)
      st ← st.step #[i] #[Y] h
      viewed := viewed.push Y
      i := i + 1
  if viewed.isEmpty then s.restore; return none
  return some (sepOf st.ats, st.pf)

/-- `fsym_entail` again on an update goal `EUpd P Q` the planner left: `P` with the views of its
atoms that provide what the planner did not find (owned bytes as the region the postcondition
names, ledger #48) and the facts of its atoms (a bound of owned bytes, the labels of two regions
of one block), then the planner; up to `n` rounds on the update goal it leaves (a view opens
atoms whose facts the next round adds, ledger #58). `none` if nothing was viewed or added. -/
partial def entailRetry (m : MVarId) (n : Nat) : TacticM (Option (List MVarId)) := m.withContext do
  if n == 0 then return none
  let t ← instantiateMVars (← m.getType)
  let mut P := t.appFn!.appArg!
  let mut pf? : Option Expr := none
  if let some (P', h) ← viewAtoms P (← (← caches).wanted.get) then P := P'; pf? := some h
  if let some (P', h) ← stateFacts P then
    P := P'
    pf? := some (← match pf? with | some h0 => mkAppM ``EUpd.trans #[h0, h] | none => pure h)
  let some pf := pf? | return none
  let g2 ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``EUpd #[P, t.appArg!])
  m.assign (← mkAppM ``EUpd.trans #[pf, g2])
  (← caches).wanted.set #[]
  let left ← closeEntail g2.mvarId!
  return some (← left.flatMapM fun r => do
    if (← instantiateMVars (← r.getType)).isAppOfArity ``EUpd 2 then
      return (← entailRetry r (n - 1)).getD [r] else return [r])

end

/-- The goal with the state's atoms viewed (`viewAtoms`), or `none`. -/
def viewStep (g : MVarId) (wanted : Array AbstractMVarsResult) : TacticM (Option MVarId) :=
  g.withContext do
  let (g, L, α, P, c, Q) ← view g
  let some (P', pf) ← viewAtoms P wanted | return none
  let g' ← mkFreshExprSyntheticOpaqueMVar (mkT L α P' c Q)
  g.assign (← mkAppOptM (L.nm ``pre_eupd) #[L.L, none, P, P', Q, c, pf, g'])
  return some g'.mvarId!

/-- The actual state of a view retry. Resource and request multiplicities are retained; fact
proof identities and duplicate hypotheses are irrelevant, while a new proposition is progress. -/
def viewRetryState (P : Expr) (wanted : Array AbstractMVarsResult) : MetaM ViewRetryState := do
  let (fs, ff) ← normFacts
  let fs := if let some f := ff then fs.push f else fs
  let types ← fs.mapM fun f => do instantiateMVars (← inferType f)
  let P ← instantiateMVars P
  return {
    resources := (atoms P).toList
    requests := (wanted.map (·.expr)).toList
    facts := types.toList.eraseDups
  }

/-! ## The caller's updates at a return (`fsym [u]`) -/

/-- Prefer updates producing the return's assertion with compatible constructor arguments.
An argument can be constrained by a premise (`r = true`), as in a conditional operation's
success and failure rules. This is only an ordering hint: the planner may use views, frames
or facts to reach the postcondition even when the heads differ. -/
private def directUpdate (ty Qv : Expr) : MetaM Bool := do
  let post := ty.getForallBody.appArg!
  unless post.getAppFn == Qv.getAppFn && post.getAppNumArgs == Qv.getAppNumArgs do return false
  let env ← getEnv
  let targets := Qv.getAppArgs.map (caseCtorName? env)
  unless targets.any Option.isSome do return true
  forallTelescope ty fun args concl => do
    for arg in concl.appArg!.getAppArgs, target in targets do
      let some ctor := target | continue
      let clashes (x : Expr) := (caseCtorName? env x).any (· != ctor)
      if clashes arg then return false
      unless arg.isFVar do continue
      for h in args do
        let some (_, l, r) := (← inferType h).eq? | continue
        if (l == arg && clashes r) || (r == arg && clashes l) then return false
    return true

/-- Close an update goal `EUpd P P₀` that plans a half of an update (its precondition out of the state,
or the return's postcondition out of its own): the planner, and where it leaves one update goal, the
state's atoms viewed as the atoms it did not find (`noteWanted`, with the unknowns the plan determined;
`viewAtoms`: an atomic op's `apts` as the `wpts` the update names, `apts_wpts_view`), then the planner
again, as a step does (`viewStep`; ledger #update-plan-views). The goals left. -/
def closeViewed (g : MVarId) : TacticM (List MVarId) := do
  -- (the atoms this plan misses, not those of the step's other plans)
  let c ← caches
  let before ← c.wanted.get
  c.wanted.set #[]
  -- (the step's atoms back, with this plan's, also when the plan throws)
  let restore : TacticM (Array AbstractMVarsResult) := do
    let w ← c.wanted.get
    c.wanted.set (w.foldl pushWanted before)
    return w
  let left ← try closeEntail g catch ex => do discard restore; throw ex
  let wanted ← restore
  let [m] ← left.filterM fun m => isUpd (.mvar m) | return left
  m.withContext do
    let t ← instantiateMVars (← m.getType)
    -- (only this invocation's last failed demand: viewDemand keeps its original target intact
    -- and uses only its own requested knowledge. Other branches' targets must not select views.)
    let some w := wanted.back? | return left
    let some (P', h) ← viewAtoms t.appFn!.appArg! #[w] | return left
    let g2 ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``EUpd #[P', t.appArg!])
    m.assign (← mkAppM ``EUpd.trans #[h, g2])
    return left.filter (· != m) ++ (← closeEntail g2.mvarId!)

/-- The plan of `EUpd P Q` by `plan`, which left an update goal although a constructor fold had left only
facts (`FoldFacts`), once more from the state `s` with that fold kept: its facts are the goals left. -/
def planFoldFacts (s : Tactic.SavedState) (plan : TacticM (List MVarId)) : TacticM (List MVarId) := do
  s.restore
  let mode := (← caches).foldFacts
  mode.set .keep
  try plan finally mode.set .close

/-- `closeViewed` leaves no goal. -/
def closePre (g : MVarId) : TacticM Bool := return (← closeViewed g).isEmpty

/-- The registered updates (`@[fsym_upd]`) whose precondition's atoms are in the state `P`. -/
def registeredUpds (P : Expr) : MetaM (Array GhostUpd) := do
  return (fsymUpdExt.getState (← getEnv)).filter (GhostUpd.names ·.pre P)

/-- Unify each of `pats` with the one atom of `ats` that it unifies with. One that unifies with
several is tried again once another has fixed unknowns: a grant's region, one of two in a
postcondition, is told by the pointer that the grant's token names. -/
partial def unifyUnique (pats ats : Array Expr) : MetaM Unit := do
  let mut several := #[]
  for a in pats do
    let mut found : Option Expr := none
    let mut unique := true
    for x in ats do
      let s ← saveState
      if ← unifyAtom (← instantiateMVars a) x then
        if found.isSome then unique := false
        found := some x
      s.restore
    let some x := found | continue
    if unique then discard <| unifyAtom (← instantiateMVars a) x
    else several := several.push a
  if several.size < pats.size then unifyUnique several ats

/-- The atoms `ats` as the registered views (`@[fsym_view]`, of one atom as one atom) show them under
one of the `heads`: the `wpts` of an atomic op's `apts`. For reading unknowns only: a view's
hypotheses are not asked. -/
def viewedAs (heads : Array Name) (ats : Array Expr) : MetaM (Array Expr) := do
  let mut out := #[]
  for n in fsymViewExt.getState (← getEnv) do
    let concl := (← getConstInfo n).type.getForallBody
    unless heads.contains (headKey concl.appArg!) do continue
    let k := headKey concl.appFn!.appArg!
    for x in ats do
      unless headKey x == k do continue
      let (_, _, concl) ← forallMetaTelescope (← inferType (← mkConstWithFreshMVarLevels n))
      if ← unifyAtom concl.appFn!.appArg! x then
        let y ← instantiateMVars concl.appArg!
        unless y.hasExprMVar do out := out.push y
  return out

/-- **The unknowns `args` of a registered update `EUpd P₀ Q₀`, read off the return** into `Qv`
from the state `P`, before its precondition is planned. A caller's update names its variables by
its own arguments; a registered one has only its statement, and what the step chose (a grant's
address and length, the new index of a bump region) is in the return's postcondition and in the
memory the program wrote:

* `P₀`'s atoms that key the update (`GhostUpd.pre`: `@[fsym_atom]`) are the state's;
* the return's postcondition is opened (`instQ`): its atoms of a head that `Q₀` does not produce
  are the state's, also as a view shows them (the struct's words: `hdr ?i` gives the new index
  `?i`, which an atomic op left as an `apts`); an atom by cases on an unknown that they fix
  (`NodeLayout.Used … ?u`, the struct's list head) is opened then, too;
* `Q₀`'s atoms are the return's, the size of unknown bytes read from its size fact, on both sides
  (a grant's token gives the pointer, which tells its region from the node's others).

Only a value without unknowns is taken. It is a proposal: the update's hypotheses and both plans
check it. -/
def readReturn (key : GhostUpd) (args : Array Expr) (P₀ Q₀ P Qv : Expr) : TacticM Unit := do
  let ats := atoms P
  -- (`P₀` in the state's form: an atom by cases on a variable stays a `match` there)
  unifyUnique ((atoms (← unfoldReduceEq P₀).expr).filter fun a =>
    key.pre.any fun alts => (a.find? fun x => alts.any x.isConstOf).isSome) ats
  let s ← saveState
  let (Q₀i, _) ← instQ (← reduceProjs (← instantiateMVars Q₀))
  let isAtom (a : Expr) := !a.isAppOfArity liftN 1 && headKey a != .anonymous
  -- (`Q₀`'s bytes with a size fact: their size in another atom, a grant's token, is not the return's
  -- as written, so it is any there)
  let facts₀ := (atoms Q₀i).filter (·.isAppOfArity liftN 1)
  let us ← ((atoms Q₀i).filter isAtom).mapM fun a => Meta.transform a (pre := fun e => do
    unless e.isAppOfArity ``Array.size 2 && e.appArg!.isMVar do return .continue
    if (← sizeFact? facts₀ e.appArg!).isNone then return .continue
    return .done (← mkFreshExprMVar (mkConst ``Nat)))
  let mut open' := atoms (← instQ (← reduceProjs Qv)).1
  let mut facts : Array Expr := #[]
  let mut qs : Array Expr := #[]
  let mut more := true
  while more do
    -- the return's bytes with a size fact `⟪?bs'.size = n⟫`: `?bs'.size` in another atom (a grant's
    -- token) is `n`, and their region is the planner's to carve, not the state's region as it is
    facts := open'.filter (·.isAppOfArity liftN 1)
    qs ← (open'.filter isAtom).mapM fun a => Meta.transform a (pre := fun e => do
      unless e.isAppOfArity ``Array.size 2 && e.appArg!.isMVar do return .continue
      return match ← sizeFact? facts e.appArg! with
        | some n => .done n
        | none => .continue)
    let kept ← qs.filterM fun a => do
      if us.any (headKey · == headKey a) then return false
      let some q := regionArgs? a | return true
      return (← sizeFact? facts q[5]!).isNone
    -- (`Q₀`'s atoms first: the record a key names, whole, before a word of the state names a field of it)
    unifyUnique us qs
    unifyUnique kept (ats ++ (← viewedAs (kept.map headKey) ats))
    -- the atoms that the unknowns just fixed open
    more := false
    let mut next := #[]
    for a in open' do
      let a' ← instantiateMVars a
      let b ← if a' == a || a.isAppOfArity liftN 1 then pure a' else (·.1) <$> instQ a'
      more := more || b != a'
      next := next ++ atoms b
    open' := next
  unifyUnique us (← qs.mapM fun a => instantiateMVars a)
  -- a size that only `Q₀`'s fact about its bytes names is the return's for the same bytes
  for a in us do
    let some q := regionArgs? a | continue
    let bs ← instantiateMVars q[5]!
    let some n₀ ← sizeFact? facts₀ bs | continue
    if (← instantiateMVars n₀).hasExprMVar then
      if let some n ← sizeFact? facts bs then discard <| isDefEq n₀ n
  let vals ← args.mapM fun a => do
    let v ← instantiateMVars a
    return if v.hasExprMVar then none else some v
  trace[fsym] "update {key.decl}: read off the return {vals}"
  s.restore
  for a in args, v? in vals do
    let some v := v? | continue
    if (← instantiateMVars a).hasExprMVar then discard <| isDefEq a v

/-- Apply the update `u : EUpd P₀ Q₀` at a return of `v` into `Q v` (the caller's, or a registered
one, whose unknowns are read off the return first, `readReturn`): plan
`EUpd P (P₀ ⋆ R)` (the frame `R`; `P₀`'s unknowns from the state, its hypotheses as side goals;
`closePre`), then `EUpd (Q₀ ⋆ R) (Q v)`. Returns the proof of `EUpd P (Q v)` with the goals left,
or `none` if the update does not apply. `asks?` is set to the hypotheses left, once the precondition has
a plan. -/
def tryUpd (g : MVarId) (c u P Qv : Expr) (registered : Option GhostUpd := none)
    (asks? : Option (IO.Ref (Array Expr)) := none) : TacticM (Option (Expr × List MVarId)) := do
  let s ← saveState
  try
    let (args, _, concl) ← forallMetaTelescope (← inferType u)
    let concl ← whnfR concl
    unless concl.isAppOfArity ``EUpd 2 do s.restore; return none
    etaStructArgs args
    if let some key := registered then readReturn key args concl.appFn!.appArg! concl.appArg! P Qv
    -- the precondition unfolded, so that the plan's proof does not mention unknowns that only
    -- the update's hypotheses determine (fields of an expanded structure)
    let rP₀ ← unfoldReduceEq (← instantiateMVars concl.appFn!.appArg!)
    let P₀ := rP₀.expr
    let fr ← mkFreshExprMVar (mkConst ``Zig.FAssn)
    let hE ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``EUpd #[P, mkSep P₀ fr])
    unless ← closePre hE.mvarId! do
      trace[fsym] "update {u}: no plan for its precondition"
      s.restore; return none
    -- an unknown of the postcondition that the precondition leaves (the result `r` of
    -- `rresizePost … r`, which a hypothesis `r = true` constrains) is the return's: unified with
    -- `Qv` (same head, reducible) before the hypotheses, which would otherwise take any fact of
    -- their shape (`?r = true` from `Rat.blt 0 φ.val = true`)
    let Q₀ ← reduceCtorProjs (← instantiateMVars concl.appArg!)
    if Q₀.hasExprMVar && Q₀.getAppFn.isConst && Q₀.getAppFn == Qv.getAppFn then
      let s1 ← saveState
      unless ← withReducible (isDefEq Q₀ Qv) do s1.restore
    -- the hypotheses, with the projections of expanded structures reduced
    let sides ← (← args.filterM fun a => do
      if ← a.mvarId!.isAssigned then return false
      isProp (← inferType a)).toList.mapM fun a => do
        let t ← instantiateMVars (← inferType a)
        applySimpResultToTarget a.mvarId! t (← reduceProjsEq t)
    let some left ← solveSides sides | do
      trace[fsym] "update {u}: side goals failed {← sides.mapM fun g => do instantiateMVars (← g.getType)}"
      s.restore; return none
    -- (what the facts do not prove, for the caller: also where the postcondition is not reached)
    if let some ref := asks? then ref.set (← left.toArray.mapM fun m => do instantiateMVars (← m.getType))
    for a in args do
      let a ← instantiateMVars a
      if a.hasExprMVar && !(← isProp (← inferType a)) then
        trace[fsym] "update {u}: undetermined {a}; left {← left.mapM fun g => do instantiateMVars (← g.getType)}"
        s.restore; return none
    let R ← instantiateMVars fr
    -- (the postcondition with the projections of expanded structures reduced: an update whose
    -- postcondition names a field `v.A'` of its bundle `v` meets the return's)
    let rQ₀ ← reduceCtorProjsEq (← instantiateMVars concl.appArg!)
    let Q₀R := mkSep rQ₀.expr R
    -- (`EUpd (P₀ ⋆ R) (Q₀ ⋆ R)` of the update's framed: its sides by the reductions' proofs)
    let rE ← Simp.mkCongr (← Simp.mkCongrArg (mkConst ``EUpd) (← sepResult rP₀ { expr := R }))
      (← sepResult rQ₀ { expr := R })
    let h ← mkExpectedTypeHint (← mpResult rE (← mkAppOptM ``EUpd.frame
        #[none, none, R, ← instantiateMVars (mkAppN u args)]))
      (← mkAppM ``EUpd #[mkSep (← instantiateMVars P₀) R, Q₀R])
    -- the update's postcondition is the return's (up to the order and `emp`), else the planner
    let (h2, left2) ← try pure (← mkAppM ``atom_eq #[← acEq Q₀R Qv], [])
      catch _ => do
        let plan (X : Expr) : TacticM (Expr × List MVarId) := do
          let m ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``EUpd #[X, Qv])
          return (m, ← closeViewed m.mvarId!)
        let s1 ← saveState
        let (m, left) ← plan Q₀R
        let isOpen (m : MVarId) : TacticM Bool := isUpd (.mvar m)
        if !(← left.anyM isOpen) then pure (m, left) else
          -- (the definitions of `Q₀` unfolded, as the state's are (`normPre`) and the
          -- postcondition's (`instQ`): `allocPost`, `epFee`, a user's; ledger #65)
          let rU ← unfoldLeavesEx Q₀R
          if rU.expr == Q₀R then pure (m, left) else
            let s2 ← saveState
            s1.restore
            let (m', left') ← plan rU.expr
            if ← left'.anyM isOpen then s2.restore; pure (m, left) else
              let e ← mkExpectedTypeHint (← rU.getProof' Q₀R) (← mkEq Q₀R rU.expr)
              pure (← mkAppM ``EUpd.trans #[← mkAppM ``atom_eq #[e], m'], left')
    -- (the planner leaves an update goal, possibly per case of a split, where it fails)
    if ← left2.anyM fun m => return (← instantiateMVars (← m.getType)).isAppOfArity ``EUpd 2 then
      trace[fsym] "update {u}: postcondition not reached"
      s.restore; return none
    let pf ← mkAppM ``EUpd.trans #[← instantiateMVars hE, ← mkAppM ``EUpd.trans #[h, h2]]
    Report.record g left "side_condition_not_proved" "update_premise" (some c) (some u)
    Report.record g left2 "postcondition_not_proved" "postcondition" (some c) (some u)
    return some (pf, left ++ left2)
  catch ex =>
    trace[fsym] "update {u} failed: {ex.toMessageData}"
    s.restore; return none

/-- Is `r` a `WP` rule for any memory step, or any lifted result step? Such wildcard rules
are tried after specific commands and apply only completely (`wpRule`). -/
def wpGenericRule (r : Expr) : MetaM Bool := withNewMCtxDepth do
  let (_, _, concl) ← forallMetaTelescope (← inferType r)
  let some a := wpArgs? (← instantiateMVars concl) | return false
  let x := (← instantiateMVars a[5]!).consumeMData
  unless x.isAppOf ``Zig.ConcM.liftMem do return false
  let c := x.appArg!.consumeMData
  return c.getAppFn.isMVar ||
    (c.isAppOfArity ``StateT.lift 5 && c.appArg!.consumeMData.getAppFn.isMVar)

/-- The local family supplied by a total-group step: one invocation and its binary decrease
premise. Recognition is structural; it neither guesses an IH name nor trusts a proof origin. -/
def recFamily (rule : Expr) : MetaM Bool := do
  forallTelescope (← inferType rule) fun args concl => do
    unless args.size == 2 do return false
    if (← isProp (← inferType args[0]!)) || !(← isProp (← inferType args[1]!)) then return false
    let some (kind, _) := ruleConcl? (← whnfR concl) | return false
    unless kind == ``FTotalTriple || kind == ``FTTotalTriple do return false
    let rel ← instantiateMVars (← inferType args[1]!)
    let rs := rel.getAppArgs
    unless rs.size ≥ 2 do return false
    let b := args[0]!.fvarId!
    return rs[rs.size - 2]!.containsFVar b &&
      !rs[rs.size - 1]!.containsFVar b

/-- Specialize only a nonrecursive invocation tag/tuple, preserving its fields as binders so
`tryRule` must determine them. Recursive data types (notably Nat) are never enumerated. -/
partial def recFamilyVariants (rule : Expr) : MetaM (Array Expr) := do
  let variants := #[rule]
  let split? ← forallTelescope (← inferType rule) fun args concl => do
    let some (_, cmd) := ruleConcl? (← whnfR concl) | return none
    let cmd ← recCommandHead cmd
    let member := (← recMember? cmd).isSome
    for i in [:args.size] do
      let a := args[i]!
      let ty ← whnfD (← inferType a)
      if (← isProp ty) || (← isClass? ty).isSome then continue
      let .const n _ := ty.getAppFn | continue
      let some (.inductInfo info) := (← getEnv).find? n | continue
      unless cmd.containsFVar a.fvarId! do
        -- An ignored empty structure has one possible value, not a data/frame choice.
        let [ctor] := info.ctors | continue
        unless (← getConstInfoCtor ctor).numFields == 0 do continue
      -- A visible member can still need tuple fields to determine its argument and frame.
      -- Split those structures, but do not enumerate finite choices in its arguments.
      if info.isRec || (member && info.ctors.length != 1) then continue
      return some i
    return none
  let some i := split? | return variants
  let specialized ← forallBoundedTelescope (← inferType rule) (some i) fun front rest => do
    let .forallE _ ty _ _ := rest | return #[]
    let ty ← whnfD ty
    let .const n us := ty.getAppFn | return #[]
    let some (.inductInfo info) := (← getEnv).find? n | return #[]
    let mut out := #[]
    for ctor in info.ctors do
      let ctor := mkAppN (mkConst ctor us) ty.getAppArgs[:info.numParams]
      let v? ← forallTelescope (← inferType ctor) fun fields result => do
        unless ← withNewMCtxDepth (withReducible (isDefEq result ty)) do return none
        let app := mkApp (mkAppN rule front) (mkAppN ctor fields)
        return some (← mkLambdaFVars (front ++ fields) app)
      if let some v := v? then out := out ++ (← recFamilyVariants v)
    return out
  return variants ++ specialized

/-- Full compiler membership, including members for which this family supplies no contract. -/
def recFamilyMembers (variants : Array Expr) : MetaM (Array Name) := do
  let mut members := #[]
  for v in variants do
    let found ← forallTelescope (← inferType v) fun _ concl => do
      let some (_, c) := ruleConcl? (← whnfR concl) | return #[]
      return ((← recMember? (← recCommandHead c)).map Prod.snd).getD #[]
    for n in found do unless members.contains n do members := members.push n
  return members

/-- Recognize the root contract without changing the goal or keeping speculative unknowns.
Matching fixes the invocation; the relation must then compare that invocation's own measure.
The actual proof of strict decrease is intentionally not requested at this entry position. -/
def recRoot? (g : MVarId) : TacticM (Option RecBoundary) := g.withContext do
  if (wpArgs? (← instantiateMVars (← g.getType))).isSome then return none
  let saved ← saveState
  let restoreRootArith ← (← caches).saveArith
  try
    let (g, L, α, P, c, Q) ← view g
    -- (no recursive group in an error goal: its walk stops at the call, fail closed)
    if L.conc || L.part || L.err then return none
    let kind := if L.thr then ``FTTotalTriple else ``FTotalTriple
    let c ← recCommandHead c
    let target := mkAppN (mkConst kind) #[← whnfD α, P, c, Q]
    for d in ← getLCtx do
      if d.isImplementationDetail || !(← recFamily d.toExpr) then continue
      let variants ← recFamilyVariants d.toExpr
      let members ← recFamilyMembers variants
      if members.isEmpty then continue
      for v in variants do
        let branch ← saveState
        let restoreBranchArith ← (← caches).saveArith
        let rollback : TacticM Unit := do branch.restore; restoreBranchArith
        let (args, _, concl) ← forallMetaTelescope (← inferType v)
        let some (k, cmd) := ruleConcl? (← whnfR concl) | rollback; continue
        unless k == kind do rollback; continue
        let cmd ← recCommandHead cmd
        unless ← unifyKeyed cmd c do rollback; continue
        let ca := (← instantiateMVars concl).getAppArgs
        let concl := mkAppN (mkConst kind)
          #[← whnfD ca[0]!, ca[1]!, ← instantiateMVars cmd, ca[3]!]
        if ← withReducibleAndInstances (isDefEq concl target) then
          let applied ← instantiateMVars (mkAppN v args).headBeta
          let invocation := applied.getAppArgs[0]!
          unless invocation.hasExprMVar do
            let rel ← instantiateMVars (← inferType args.back!)
            let rs := rel.getAppArgs
            -- The invocation is fixed; only its measure computation may unfold here.
            if rs.size ≥ 2 &&
                (← withDefault (isDefEq rs[rs.size - 2]! rs[rs.size - 1]!)) then
              return some { members, invocation }
        rollback
    return none
  catch ex =>
    -- (a goal or a local hypothesis this recognition cannot read: the ordinary walk)
    trace[fsym] "recursive root: {ex.toMessageData}"
    return none
  finally
    saved.restore
    restoreRootArith

/-- A pending entry can cross only a dispatch on the invocation itself or its projections,
not an ordinary caller's prefix or a runtime branch that happens to precede a group call. -/
partial def recInvocationProjection (x invocation : Expr) : MetaM Bool := do
  let x := x.consumeMData
  if x == invocation then return true
  -- A prior invocation case split has replaced the anchor by its constructor application.
  if let .const n _ := invocation.getAppFn then
    if (← getEnv).isConstructor n then
      if ← invocation.getAppArgs.anyM (recInvocationProjection x ·) then return true
  match x with
  | .proj _ _ v => recInvocationProjection v invocation
  | _ =>
    let .const n _ := x.getAppFn | return false
    unless (← getProjectionFnInfo? n).isSome && x.getAppNumArgs > 0 do return false
    recInvocationProjection x.appArg! invocation

partial def recDispatch? (c invocation : Expr) : MetaM (Option Expr) := do
  let c ← recCommandHead c
  if c.isAppOfArity ``StateT.lift 5 || c.isAppOfArity ``ConcM.liftMem 3 then
    return ← recDispatch? c.appArg! invocation
  let c := if c.isAppOfArity ``StateT.run 5 then c.getArg! 3 else c
  let some m ← matchMatcherApp? c | return none
  for d in m.discrs do
    unless ← recInvocationProjection d invocation do continue
    let ty ← whnfD (← inferType d)
    let .const n _ := ty.getAppFn | continue
    let some (.inductInfo info) := (← getEnv).find? n | continue
    unless info.isRec do return some d
  return none

/-- Current local contracts for an active member, collected for the ordinary selector/planner.
Complete total contracts precede smaller-call families; neither is a separate rule registry. -/
def recLocalRules (members : Array Name) : MetaM (Array (Expr × Bool)) := do
  let about (r : Expr) : MetaM Bool := do
    forallTelescope (← inferType r) fun _ concl => do
      let some (kind, c) := ruleConcl? (← whnfR concl) | return false
      unless kind == ``FTotalTriple || kind == ``FTTotalTriple do return false
      return ((← recMember? (← recCommandHead c)).map (fun p => members.contains p.1)).getD false
  let mut complete := #[]
  let mut families := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if ← recFamily d.toExpr then
      for v in ← recFamilyVariants d.toExpr do
        if ← about v then families := families.push (v, true)
    else if ← about d.toExpr then
      complete := complete.push (d.toExpr, false)
  return complete ++ families

/-- The registered rules and the caller's. -/
def rules (user : Array Expr) (x : Expr) (wp := false) (recCmd := false)
    (callers : Option (IO.Ref Nat) := none) : MetaM (Array Expr) := do
  -- the registered rules by the head of their command, once per run
  let keyed ← match ← (← caches).rules.get with
    | some k => pure k
    | none => do
      let mut k := #[]
      for n in (fsymRuleExt.getState (← getEnv)).steps.reverse do
        let key ← withNewMCtxDepth do
          let (_, _, concl) ← forallMetaTelescope (← inferType (← mkConstWithFreshMVarLevels n))
          let concl ← whnfR concl
          -- a `CTriple` rule's command may unfold to the program's (`unfoldToHead`): any key
          pure (match ruleConcl? concl with
            | some (k, c) => if k == ``CTriple then .anonymous else headKey c
            | none => match wpArgs? concl with
              | some a => wpKey a[5]!
              | none => .anonymous)
        k := k.push (key, n)
      (← caches).rules.set (some k)
      pure k
  let cmd := (memCmd? x).getD x
  let kx := if wp then wpKey x else headKey cmd
  let accepts := fun key =>
    key == kx || key == .anonymous || kx == .anonymous || key == `fvar || kx == `fvar ||
      key == `wp.fvar || kx == `wp.fvar || key == `wp || kx == `wp
  let mut out ← (← user.mapM refreshUser).filterM fun u => return !(← isUpd u)
  -- (a caller's `WP` rule for every `MemM` step, `wpGenericRule`: after the others)
  let mut generic := #[]
  if wp then
    let all := out
    out := #[]
    for u in all do
      if ← wpGenericRule u then generic := generic.push u else out := out.push u
  -- (the caller's rules first: how many, for the walk's complete try of them, `wpWalk`)
  if let some n := callers then n.set out.size
  for (key, n) in keyed do
    -- a `WP` rule only in a `WP` walk, by the head of its command
    if (`wp).isPrefixOf key != wp then continue
    -- Keep the ordinary raw-key cache and order. A protected member also accepts a complete
    -- rule through its safe command view; tryRule retains the equality used by that view.
    let selected ← if accepts key then pure true
      else if recCmd && !wp then withNewMCtxDepth do
        let (_, _, concl) ← forallMetaTelescope (← inferType (← mkConstWithFreshMVarLevels n))
        let some (kind, c) := ruleConcl? (← whnfR concl) | return false
        unless kind == ``FTotalTriple || kind == ``FTTotalTriple do return false
        return accepts (headKey (← recCommandHead c))
      else pure false
    if selected then
      out := out.push (← mkConstWithFreshMVarLevels n)
  if wp then return out ++ generic
  -- a load, last: from the bytes the precondition reads (`load_reads`: a struct whose fields
  -- are owned apart, a region that holds a value's encoding)
  if cmd.isAppOfArity ``Zig.load 4 then out := out.push (mkConst ``Zig.FTotalTriple.load_reads)
  return out

/-! ## Stores over parts

A store of a struct whose bytes several parts own (a region and atomic words, one atom per
field) is executed piece by piece (`FTotalTriple.storeBytes_parts`): its encoding
(`Enc.fields N [(o, Enc.encode x), …]`, as the translator writes a struct's `Enc`) is cut at its
fields (`fields_extract`), each field stored as a typed value by the rules of the part that owns
it (a field that is a struct again by its own pieces), the padding between them as bytes. -/

/-- A rule for the store `x` of a struct whose bytes several parts own, about the whole
precondition `P`: `FTotalTriple P x (fun _ => P')`, with `P'` what the pieces' rules leave
(`FTotalTriple.storeBytes_parts`). `none` if the struct's encoding is not cut into its fields or
a piece has no rule. -/
partial def storeSplitRule? (P x : Expr) (user : Array Expr) (fuel : Nat) :
    TacticM (Option Expr) := do
  unless x.isAppOfArity ``Zig.store 5 do return none
  let a := x.getAppArgs
  let (T, inst, al, q, w) := (a[0]!, a[1]!, a[2]!, a[3]!, a[4]!)
  let some (N, lst, parts) ← encParts? T w | do
    trace[fsym] "store of {T}: its encoding is not one of fields"; return none
  let some (hok, sizes) ← layoutProof N lst parts 4 | do
    trace[fsym] "store of {T}: no layout of its fields"; return none
  let s ← saveState
  try
    let bs := mkApp3 (mkConst ``Zig.Enc.encode) T inst w
    let hsize ← mkAppM ``Zig.fields_size #[hok]
    let hsizeT ← mkEq (← mkAppM ``Array.size #[bs]) (mkNatLit N)
    unless ← isDefEq (← inferType hsize) hsizeT do return none
    -- the pieces in address order: the parts (bytes `cs`, value `x`), the padding between them
    let order := (Array.range parts.size).qsort fun i j => parts[i]!.1 < parts[j]!.1
    let mut pieces : Array (Nat × Nat × Expr × Expr × Option Expr) := #[]
    let mut cur := 0
    for j in order do
      let (o, cs, _) := parts[j]!
      let n := sizes[j]!.1
      if o < cur then return none
      if cur < o then
        let gap ← mkAppM ``Array.extract #[bs, mkNatLit cur, mkNatLit o]
        pieces := pieces.push (cur, o, gap, ← mkEqRefl gap, none)
      let e ← partExtract N parts hok sizes j
      let eT ← mkEq (← mkAppM ``Array.extract #[bs, mkNatLit o, mkNatLit (o + n)]) cs
      unless ← isDefEq (← inferType e) eT do return none
      pieces := pieces.push (o, o + n, cs, ← mkExpectedTypeHint e eT, some (cs.getArg! 2))
      cur := o + n
    if N < cur then return none
    if cur < N then
      let gap ← mkAppM ``Array.extract #[bs, mkNatLit cur, mkNatLit N]
      pieces := pieces.push (cur, N, gap, ← mkEqRefl gap, none)
    -- `Parts q bs 0 pieces` and the pieces' program, from the last piece
    let pieceTy := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Zig.Ptr)
      (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Nat) (mkApp (mkConst ``Array [0]) (mkConst ``Zig.Byte)))
    let unit := mkConst ``Unit
    let mut ps := mkApp (mkConst ``List.nil [0]) pieceTy
    let mut hp ← mkAppOptM ``Zig.Parts.nil_intro #[q, bs, mkNatLit N, ← mkEqSymm hsize]
    let mut prog ← mkAppOptM ``Pure.pure #[mkConst ``Zig.MemM, none, unit, mkConst ``Unit.unit]
    for k' in [0:pieces.size] do
      let k := pieces.size - 1 - k'
      let (i, j, cs, e, val?) := pieces[k]!
      let p ← ptrAt q i
      let qb ← mkAppM ``Zig.Ptr.block #[q]
      let pb ← mkAppM ``Zig.Ptr.block #[p]
      unless ← isDefEq pb qb do return none
      let hb ← mkExpectedTypeHint (← mkEqRefl qb) (← mkEq pb qb)
      let ho ← mkFreshExprMVar (← mkEq (← mkAppM ``Zig.Ptr.off #[p]) (← mkAppM ``HAdd.hAdd
        #[← mkAppM ``Zig.Ptr.off #[q], ← mkAppOptM ``Nat.cast #[mkConst ``Int, none, mkNatLit i]]))
      unless ← arith ho.mvarId! do return none
      let hij ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit i, mkNatLit j])
      hp ← mkAppOptM ``Zig.Parts.cons_intro #[q, p, bs, cs, mkNatLit i, mkNatLit j, ps, hb,
        ← instantiateMVars ho, hij, e, hp]
      ps ← mkAppM ``List.cons #[← mkAppM ``Prod.mk #[p, ← mkAppM ``Prod.mk #[mkNatLit j, cs]], ps]
      let alk := if k == 0 then al else mkNatLit 1
      let cmd ← match val? with
        | some v => mkAppOptM ``Zig.store #[none, none, alk, p, v]
        | none => mkAppOptM ``Zig.storeBytes #[p, alk, cs, mkConst ``Zig.AccessKind.write]
      prog ← mkAppM ``Bind.bind #[cmd, ← withLocalDeclD `u unit fun u => mkLambdaFVars #[u] prog]
    let progT ← mkAppM ``Zig.storeParts #[al, ps]
    unless ← isDefEq prog progT do
      trace[fsym] "store of {T}: the pieces' program"; s.restore; return none
    -- the pieces, each by a rule (a struct's again by its pieces), on the whole precondition
    let lctx ← getLCtx
    let Q ← mkFreshExprMVar (← mkArrow unit (mkConst ``Zig.FAssn))
    let B : Bk := { conc := false, L := mkConst ``FLogic.total }
    let gm ← mkFreshExprSyntheticOpaqueMVar (mkT B unit P prog Q)
    let mut g := gm.mvarId!
    for _ in [0:pieces.size + 1] do
      let (g', _, _, Pc, c, _) ← view g
      g := g'
      if c.isAppOfArity ``Pure.pure 4 then
        let Pc ← instantiateMVars Pc
        if hasFVarOutside lctx Pc then s.restore; return none
        unless ← isDefEq Q (← withLocalDeclD `u unit fun u => mkLambdaFVars #[u] Pc) do
          s.restore; return none
        let hE ← withLocalDeclD `r (mkConst ``Zig.Res) fun r => do
          withLocalDeclD `h (mkApp Pc r) fun h => mkLambdaFVars #[r, h] h
        g.assign (← mkAppOptM ``Zig.Auto.ret #[B.L, none, Pc, Q, mkConst ``Unit.unit,
          ← mkAppM ``EUpd.of_imp #[hE]])
        break
      unless c.isAppOfArity ``Bind.bind 6 do s.restore; return none
      let (xc, fc) := (c.getArg! 4, c.getArg! 5)
      let mut next? : Option MVarId := none
      for r in ← rules user xc do
        let s1 ← saveState
        if let some (k, left) ← tryRule g r xc fc then
          if left.isEmpty then next? := some k; break
        s1.restore
      if next?.isNone && fuel > 0 then
        let s1 ← saveState
        if let some r ← storeSplitRule? Pc xc user (fuel - 1) then
          if let some (k, []) ← tryRule g r xc fc then next? := some k
        if next?.isNone then s1.restore
      let some k := next? | do
        trace[fsym] "store of {T}: no rule for the piece {xc}"; s.restore; return none
      g := k
    let pf ← instantiateMVars gm
    if pf.hasExprMVar then s.restore; return none
    let rule ← mkAppM ``Zig.FTotalTriple.storeBytes_parts
      #[hp, ← mkExpectedTypeHint pf (← mkAppM ``FTotalTriple #[P, progT, ← instantiateMVars Q])]
    return some (← mkExpectedTypeHint rule (← mkAppM ``FTotalTriple #[P, x, ← instantiateMVars Q]))
  catch ex =>
    trace[fsym] "store by pieces failed: {ex.toMessageData}"
    s.restore; return none

/-! ## The walk -/


/-- Rewrite the command `x` of the program `c` (`x >>= f` or `x`) to its simp result `r`: by its
proof, else definitionally. -/
def rewriteCmd (g : MVarId) (L : Bk) (α P Q c x : Expr) (r : Simp.Result) : MetaM MVarId := do
  let atCmd := c.isAppOfArity ``Bind.bind 6 && c.getArg! 4 == x
  let rt ← congrAt (fun z => mkT L α P (if atCmd then mkAppN c.getAppFn (c.getAppArgs.set! 4 z)
    else z) Q) x r
  applySimpResultToTarget g (mkT L α P c Q) rt

/-- The pointer of an atom that owns consecutive bytes, and their number: a region's bytes, or a
typed value's size. -/
def ownedExtent? (a : Expr) : MetaM (Option (Expr × Expr)) := do
  if let some r := regionArgs? a then return some (r[0]!, ← mkAppM ``Array.size #[r[5]!])
  unless a.isAppOfArity ``Zig.FAssn.up 1 && a.appArg!.isAppOfArity ``Zig.pts 5 do return none
  let v := a.appArg!
  let some n ← natVal? (mkApp2 (mkConst ``Zig.Enc.size) (v.getArg! 0) (v.getArg! 1)) | return none
  return some (v.getArg! 2, mkNatLit n)

/-- **A literal pointer of a command, rebased.** A literal pointer argument of the command `x`
that the state `P` does not name (generated code's address of a global's item or field, evaluated:
`⟨some 0, 15⟩`) restated from the state's region or typed value that holds it as
`p.add (q.off - p.off)` (`ptr_eq_add_off_sub`; the state's atoms are disjoint, so at most one holds
it): the rules and providers about a pointer derived from an atom's apply to it (`regionStoreAdd`,
`ReadsAt.regionIn`, the field rules `encField_load`/`_store`). The command so restated and
`x = x'`, or none. -/
def rebaseLitPtr? (P x : Expr) : TacticM (Option (Expr × Expr)) := do
  let ptr := mkConst ``Zig.Ptr
  unless x.getAppArgs.any (·.isAppOfArity ``Zig.Ptr.mk 2) do return none
  let ats := atoms P
  -- (the pointers the atoms name: `pts q …`, `up (regionIn q …)`)
  let named := ats.flatMap fun a =>
    (if a.isAppOfArity ``Zig.FAssn.up 1 then a.appArg! else a).getAppArgs
  -- (the pointer arguments of the command that are closed literals `⟨b, o⟩` no atom names, not
  -- ones derived by `Ptr.add` from an atom's: a rebased pointer is never rebased again)
  let lits := x.getAppArgs.filter fun q =>
    q.isAppOfArity ``Zig.Ptr.mk 2 && !q.hasFVar && !q.hasMVar && !named.contains q
  if lits.isEmpty then return none
  -- (the owned bytes with a known block, once)
  let extents ← ats.filterMapM fun a => do
    let some (p, n) ← ownedExtent? a | return none
    if p.hasExprMVar then return none
    return (← blockOf p).map ((p, n), ·)
  if extents.isEmpty then return none
  for q in lits do
    let s ← saveState
    try
      let some (bq, hq) ← blockOf q | s.restore; continue
      for ((p, n), b, hp) in extents do
        unless ← withReducible (isDefEq b bq) do continue
        let po ← mkAppM ``Zig.Ptr.off #[p]
        let qo ← mkAppM ``Zig.Ptr.off #[q]
        let size ← mkAppOptM ``Nat.cast #[mkConst ``Int, mkConst ``instNatCastInt, n]
        unless (← proveArith (← mkAppM ``LE.le #[po, qo])).isSome &&
            (← proveArith (← mkAppM ``LT.lt #[qo, ← mkAppM ``HAdd.hAdd #[po, size]])).isSome do
          continue
        -- (at the region's pointer `p` itself: its block fact may be its base's, `p.add k`'s)
        let hqp ← mkExpectedTypeHint (← mkEqTrans hq (← mkEqSymm hp))
          (← mkEq (← mkAppM ``Zig.Ptr.block #[q]) (← mkAppM ``Zig.Ptr.block #[p]))
        let e ← mkAppOptM ``Zig.Auto.ptr_eq_add_off_sub #[q, p, hqp]
        -- the offset in the arithmetic's normal form (`3` for `⟨some 0, 15⟩.off - (bp.add 12).off`)
        let (ctx, procs) ← arithSimpCtx
        let (rk, _) ← fsimp (← mkAppM ``HSub.hSub #[qo, po]) ctx procs
        let e ← match rk.proof? with
          | some pk => mkEqTrans e (← mkCongrArg (mkApp (mkConst ``Zig.Ptr.add) p) pk)
          | none => pure e
        let q' := mkApp2 (mkConst ``Zig.Ptr.add) p rk.expr
        let e ← mkExpectedTypeHint e (← mkEq q q')
        -- (the pointer as an argument of the command, not inside its other arguments' proofs)
        let xa := mkAppN x.getAppFn (x.getAppArgs.map fun a => if a == q then .bvar 0 else a)
        let mot := Expr.lam `z ptr xa .default
        unless ← isTypeCorrect mot do continue
        let x' := xa.instantiate1 q'
        if x' == x then continue
        return some (x', ← mkCongrArg mot e)
      s.restore
    catch ex =>
      trace[fsym] "rebase of {q}: {ex.toMessageData}"
      s.restore
  return none

/-- A postcondition that the walk infers: an unknown, or an unknown applied to distinct locals
(`?Q x h` after a substitution reverted `x` and `h`). -/
def isUnknownPost (Q : Expr) : MetaM Bool := do
  let Q ← instantiateMVars Q
  let .mvar m := Q.getAppFn | return false
  if ← m.isAssigned then return false
  let args := Q.getAppArgs
  return args.all (·.isFVar) && (args.map (·.fvarId!)).toList.eraseDups.length == args.size

/-- **Post inference.** A return of `v` in the state `P` where the postcondition is the unknown
`Q` (a `MemM` segment of a `WP` walk, whose post the walk computes): `Q` becomes the strongest
post `fun r => ∃ xs, ⟪φs⟫ ⋆ (⟪r = v⟫ ⋆ P)`, with the locals that the walk introduced (the data
`xs` existentially, the facts `φs` as facts, in their order), and the update `EUpd P (Q v)` is
proved with the locals as witnesses. `none` if a local cannot be abstracted (a sort above
`Type`, a fact whose proof the state names) or the post would name a local of the walk that is
not in `Q`'s context (a substitution replaced it). -/
def inferPost (Q P v : Expr) : TacticM (Option Expr) := do
  let Q ← instantiateMVars Q
  -- (an unknown applied to locals, `?Q x h`: a substitution of the walk reverted them; they are
  -- the unknown's, not the walk's)
  let outer := (← Q.getAppFn.mvarId!.getDecl).lctx
  let args := Q.getAppArgs.filterMap fun a => if a.isFVar then some a.fvarId! else none
  let s ← saveState
  try
    let (post, h) ← strongestPost outer args P #[v]
    unless ← isDefEq Q post do throwError "the post names a local outside its context"
    return some (← mkExpectedTypeHint h (← mkAppM ``EUpd #[P, mkApp Q v]))
  catch ex =>
    trace[fsym] "post inference: {ex.toMessageData}"
    s.restore; return none

/-- **The join of the returns into unknown exit posts** (P09-E2, `noteExit`) whose walk ended:
the notes of the unknowns `only` (all, if `none`) whose update the proof `root` still needs
(a note of a branch that backtracking abandoned is dropped). With `infer`, each unknown `?E`
becomes the join of its returns' strongest posts, `fun ys => ∃ b, if b then sp₁ ys else …` (one
return: its post), and each return's update injects its post into the join (`upd_join_l`,
`upd_join_r`). Returns the residuals: without `infer` (the walk of `?E`'s returns stopped
early: `?E` stays unknown), every note's update; else the updates of the notes whose unknown was
otherwise determined meanwhile, and those of an unknown whose join does not fit one of its
returns (left unknown). -/
def finishExits (root : Expr) (only : Option MVarId := none) (infer := true) :
    TacticM (List MVarId) := do
  let notes ← (← caches).exits.get
  if notes.isEmpty then return []
  let live ← getMVars root
  let mut keep := #[]
  let mut groups : Array (MVarId × Array ExitNote) := #[]
  let mut left := []
  for n in notes do
    if only.any (· != n.post) then keep := keep.push n; continue
    unless live.contains n.proof do continue
    if !infer then
      Report.record n.proof [n.proof] "exit_post_not_inferred" "postcondition"
      left := left ++ [n.proof]; continue
    if ← n.post.isAssigned then
      Report.record n.proof [n.proof] "postcondition_not_proved" "postcondition"
      left := left ++ [n.proof]; continue
    groups := match groups.findIdx? (·.1 == n.post) with
      | some i => groups.modify i fun (e, ns) => (e, ns.push n)
      | none => groups.push (n.post, #[n])
  (← caches).exits.set keep
  for (E, ns) in groups do
    let decl ← E.getDecl
    -- the join at the arguments `as`: `sp₁ as`, …, nested to the right
    let joinAt (as : Array Expr) : Expr :=
      let ps := ns.map fun n => n.sp.beta as
      ps.pop.foldr joinAssn ps.back!
    let J ← withLCtx decl.lctx decl.localInstances do
      forallTelescope (← instantiateMVars decl.type) fun ys _ => mkLambdaFVars ys (joinAt ys)
    -- each return's update into its part of the join, checked against `EUpd P (J as)` before
    -- `?E` is assigned
    let pfs ← ns.mapIdxM fun i n => n.proof.withContext do
      let ps := ns.map fun m => m.sp.beta n.args
      -- the tail of the join from `j`
      let tail (j : Nat) : Expr := (ps.extract j ps.size).pop.foldr joinAssn ps.back!
      let mut pf := n.pf
      if i + 1 < ns.size then
        pf ← mkAppOptM ``upd_join_l #[n.P, ps[i]!, tail (i + 1), pf]
      for j' in [0:i] do
        let j := i - 1 - j'
        pf ← mkAppOptM ``upd_join_r #[n.P, ps[j]!, tail (j + 1), pf]
      let want ← mkAppM ``EUpd #[n.P, J.beta n.args]
      return if ← withNewMCtxDepth (isDefEq (← inferType pf) want) then some pf else none
    if pfs.any (·.isNone) then
      trace[fsym] "the join of the inferred exit posts does not fit a return: {J}"
      for n in ns do
        Report.record n.proof [n.proof] "exit_post_not_inferred" "postcondition"
      left := left ++ (ns.map (·.proof)).toList
      continue
    E.assign J
    for (n, pf) in ns.zip pfs do
      if let some pf := pf then n.proof.assign pf
  return left

/-- **The post of one step.** The return `pure v` right after a rule's step, whose state is the
rule's post `Q₀ v` with its frame `R`, where the postcondition `Q` is an unknown (a program of
one command: a `MemM` segment of a `WP` walk, the thread triple `(by fsym)` that a term-mode
bridge takes, `WP.liftMem_fowned`): `Q` becomes `fun v => Q₀ v ⋆ R` (without an `emp` part) as the
state stands, before `normPre` opens it. So the post of a step is its rule's post, whichever
rule gave it (a sequential rule through `ofSeq` in a thread): no hand-written thread copy of a
rule is needed for its post's shape. `false` (and `inferPost` at the return) if the state names a
local of the walk other than `v`. -/
def stepPost (g : MVarId) : TacticM Bool := g.withContext do
  let s ← saveState
  let r ← observing? do
    -- (`view` restates the goal: undone unless the post is set)
    let (g, L, _, P, c, Q) ← view g
    unless c.isAppOfArity ``Pure.pure 4 do failure
    let v := c.appArg!
    let .mvar q ← instantiateMVars Q | failure
    if (← q.isAssigned) || !v.isFVar then failure
    let outer := (← q.getDecl).lctx
    if outer.contains v.fvarId! then failure
    let P ← instantiateMVars P
    if P.hasExprMVar then failure
    unless (Lean.collectFVars {} P).fvarIds.all fun f => f == v.fvarId! || outer.contains f do
      failure
    let (P', imp) ← if P.isAppOfArity sepN 2 && P.appArg!.isConstOf empN then
        pure (P.appFn!.appArg!, ← mkAppOptM ``imp_sep_emp #[P.appFn!.appArg!])
      else if P.isAppOfArity sepN 2 && P.appFn!.appArg!.isConstOf empN then
        pure (P.appArg!, ← mkAppOptM ``imp_emp_sep #[P.appArg!])
      else pure (P, ← mkAppOptM ``imp_refl #[P])
    unless ← isDefEq (mkMVar q) (← mkLambdaFVars #[v] P') do failure
    g.assign (← mkAppOptM (L.nm ``ret) #[L.L, none, P, mkMVar q, v, ← mkAppM ``EUpd.of_imp #[imp]])
  if r.isNone then s.restore
  return r.isSome

/-- **Branches of a walk whose post it infers** (`isUnknownPost`: a `MemM` segment of a `WP`
walk), split into the goals `gs` (an `if`, the cases of a variable, a side condition): the post
becomes the join of one unknown per branch, `fun v => ∃ b : Bool, if b then Q₁ v else …`
(right-nested), and each branch's goal is about its own unknown (`join_l`, `join_r`), which its
returns infer. So branches that end in different states have one post; the next segment's walk
splits on `b` (a state `if`, `wpSplit`). The goals unchanged if the post is known. -/
def joinPosts (Q : Expr) (gs : List MVarId) : TacticM (List MVarId) := do
  if gs.length < 2 || !(← isUnknownPost Q) then return gs
  let Q ← instantiateMVars Q
  let decl ← Q.getAppFn.mvarId!.getDecl
  let ty ← instantiateMVars (← inferType Q)
  let .forallE _ β _ _ := ty | return gs
  if hasFVarOutside decl.lctx ty then return gs
  let s ← saveState
  -- one unknown per branch, where the post's unknown is
  let qs ← gs.mapM fun _ => mkFreshExprMVarAt decl.lctx decl.localInstances ty
  let join (A B : Expr) : MetaM Expr := withLocalDeclD `v β fun v => do
    mkLambdaFVars #[v] (joinAssn (mkApp A v) (mkApp B v))
  let rev := qs.reverse
  let mut J := rev.head!
  for q in rev.tail! do J ← join q J
  unless ← isDefEq Q J do s.restore; return gs
  -- branch `i` of `k`: `join_r` `i` times, then `join_l` (not for the last)
  let k := gs.length
  let mut out := []
  for (g, i) in gs.zipIdx do
    let mut g := g
    for j in [0:Nat.min (i + 1) (k - 1)] do
      let (g0, L, _, _, _, _) ← g.withContext (view g)
      let lem := L.nm (if j < i then ``Zig.Auto.join_r else ``Zig.Auto.join_l)
      let [g'] ← g0.apply (← mkConstWithFreshMVarLevels lem) | s.restore; return gs
      g := g'
    out := out ++ [g]
  return out

/-- **A ghost argument to split at a branch** (a list walk's cursor test, ledger
#list-walk-step): a variable `d` of a recursive type (a list; not `Nat`, which is arithmetic) that
is an argument of a state atom that does not unfold because its definition is by cases on `d`
(`lseg X cur none zs` at the test `cur.isSome`), and whose cases decide the branch's condition:
in each case the atom unfolds, its facts and existentials go into the context (`normPre`), and
the facts then prove the condition or its negation, or are contradictory. Only a probe: the
state is restored, and the caller splits `d` (`casesWalk`). -/
def ghostSplit? (g : MVarId) (P : Expr) : TacticM (Option Expr) := g.withContext do
  let mut seen : Array FVarId := #[]
  for a in atoms (← instantiateMVars P) do
    for d in ← stuckRecVars a do
      let f := d.fvarId!
      if seen.contains f then continue
      seen := seen.push f
      let ok ← decidesBranch f
      trace[fsym] "ghost split of {d} in {a}: {if ok then "decides" else "does not decide"} the branch"
      if ok then return some d
  return none
where
  /-- Each case of `f` decides the condition of the goal's branch. -/
  decidesBranch (f : FVarId) : TacticM Bool := do
    let s ← saveState
    let restoreArith ← (← caches).saveArith (← (← caches).recBoundary.get).isSome
    try
      let branches ← g.cases f
      branches.allM fun b => do
        let g' ← normPre b.mvarId
        g'.withContext do
          let refuted ← (← getLCtx).anyM fun d => do
            return !d.isImplementationDetail && (← instantiateMVars d.type).consumeMData.isFalse
          if refuted then return true
          -- (the program normalized: a condition that the case's constructor decides,
          -- `(some p).isSome = true`, takes its branch, and the `if` is gone)
          let g' ← simpProg g' #[]
          g'.withContext do
          let (_, _, _, _, c', _) ← view g'
          let c' := c'.consumeMData
          unless c'.isAppOfArity ``ite 5 do return true
          let cond := c'.getArg! 1
          let hp ← mkFreshExprMVar cond
          if ← arith hp.mvarId! (quick := true) then return true
          let hn ← mkFreshExprMVar (mkNot cond)
          arith hn.mvarId! (quick := true)
    catch _ => return false
    finally
      s.restore
      restoreArith

/-- **A ghost argument whose case the state fixes** (ledger #chain-case-unfold): a variable `d` of a
recursive type (a list) that a state atom is stuck on (`stuckRecVars`), where the atom's other
arguments leave one constructor of `d`: at every other one the atom unfolds to `False`
(`clashAssn`). A list predicate whose cursor the program has tested is one: `Chain ns none` has
`ns = []`, `Chain ns (some p)` has `ns = nd :: ns'`, and the split unfolds the list to the node at
the cursor and the rest, which stays folded. The walk splits `d` (`casesWalk`) only where it would
stop with the folded atom (a command without a rule, a return that does not close: `fixedCase`), so
a rest that the invariant names again is never unfolded; the split adds no case, as the walk of
every other constructor ends at `False`. -/
def forcedSplit? (P : Expr) : MetaM (Option Expr) := do
  for a in atoms (← instantiateMVars P) do
    for d in ← stuckRecVars a do
      if ← forced a d then
        trace[fsym] "ghost split of {d} in {a}: one case is left"
        return some d
  return none
where
  /-- `a` unfolds at every constructor of `d`, to `False` at all but at most one (`d` of a type
  without indices: each constructor has `d`'s type). -/
  forced (a d : Expr) : MetaM Bool := do
    let some (ii, args) ← recCaseType? (← inferType d) | return false
    unless ii.numIndices == 0 do return false
    let params := (args.extract 0 ii.numParams).map some
    let mut live := 0
    for ctor in ii.ctors do
      let c ← mkAppOptM ctor params
      let clash? ← forallTelescope (← inferType c) fun fs _ => do
        let a' := a.replaceFVar d (mkAppN c fs)
        let r := (← unfoldAtom a').expr
        if r == a' then return none
        return some (← clashAssn r)
      let some clash := clash? | return false
      unless clash do live := live + 1
    return live ≤ 1

/-- **A fact that a folded list implies** (ledger #undef-ptr-null-test): a proof of
`MemFacts P φ` from one atom of `P` that shares a variable with `φ` and is stuck on a list whose
case the state fixes (`forcedSplit?.forced`). The cursor `p` of `Chain ns (some p)` has an address,
because the node at it is owned. The list is split in this proof only: every case is refuted, or
the facts of its atoms prove `φ`. The walk goes on with the list folded, as its invariants name
it. -/
def caseFact? (P φ : Expr) : TacticM (Option Expr) := do
  let P ← instantiateMVars P
  let vars := (Lean.collectFVars {} φ).fvarSet
  let ats := atoms P
  -- `ats[i]!`: a proof of `i < ats.size` would be a theorem about the opaque `atoms` (the audit
  -- lets no theorem reach the engine's `partial def`s).
  for i in [0:ats.size] do
    let a := ats[i]!
    unless a.hasAnyFVar vars.contains do continue
    for d in ← stuckRecVars a do
      unless ← forcedSplit?.forced a d do continue
      let some pf ← ofCases a d | continue
      trace[fsym] "fact of {a} by the cases of {d}: {φ}"
      let R := sepOf (ats.eraseIdx! i)
      let pf ← mkAppOptM ``Zig.MemFacts.sepL #[a, R, φ, pf]
      return some (← mkAppM ``MemFacts.of_eq #[← acEq P (mkSep a R), pf])
  return none
where
  /-- `MemFacts a φ` by the cases of `d`: the triple of a program that does nothing, so that each
  case is the walk's precondition (`normPre`, `addFacts`). -/
  ofCases (a d : Expr) : TacticM (Option Expr) := do
    let s ← saveState
    let restoreArith ← (← caches).saveArith (← (← caches).recBoundary.get).isSome
    let asks ← (← caches).asks.get
    try
      let unit := mkConst ``Unit
      let Q := mkLambda `v .default unit (mkLambda `r .default (mkConst ``Zig.Res) φ)
      let done ← mkAppOptM ``Pure.pure #[mkConst ``Zig.MemM, none, unit, mkConst ``Unit.unit]
      let m ← mkFreshExprSyntheticOpaqueMVar (mkAppN (mkConst ``FTriple) #[unit, a, done, Q])
      for b in ← m.mvarId!.cases d.fvarId! do
        let g ← normPre b.mvarId
        let refuted? ← g.withContext do (← getLCtx).findDeclM? fun h => do
          let isFalse := !h.isImplementationDetail &&
            (← instantiateMVars h.type).consumeMData.isFalse
          return if isFalse then some h.toExpr else none
        if let some h := refuted? then
          g.withContext do g.assign (← mkFalseElim (← g.getType) h)
          continue
        let g := (← addFacts g).getD g
        let ok ← g.withContext do
          let (g, L, _, P, _, Q) ← view g
          let .lam _ _ (.lam _ _ φ _) _ := Q.consumeMData | return false
          let h ← mkFreshExprMVar φ
          unless ← arith h.mvarId! (quick := true) do return false
          g.assign (← mkAppOptM ``fact_ret #[L.L, P, φ, h])
          return true
        unless ok do s.restore; return none
      return some (← mkAppM ``MemFacts.of_triple #[← instantiateMVars m])
    catch _ => s.restore; return none
    finally
      restoreArith
      (← caches).asks.set asks

/-- The backend's loop rule (`Core/Loop`, `Thread/ThreadLoop`, `Conc`): partial correctness without a
measure in a partial logic, else with one. The rule with a measure of a sequential program is stated for every
`FLogic`, so a proof over a variable `L : FLogic` has it as total correctness does. `none` in a thread logic that is not
one of the constants. `ghost`: an invariant with a ghost measure
(`B.inv … s n`), by `loop_ghost_ex` in a logic with a measure. In the credit mode: the backend's counted
loop rule (`ZigLean/Sep/Core/Cost.lean`, named here without importing it: a proof that counts
steps imports it), which the sequential logics and `CTriple` have. An error goal
(`FErrTriple`) has no loop rule yet: its walk stops at a loop (fail closed). -/
def loopRuleOf (L : Bk) (ghost := false) (mode : LoopMode := .plain) (lifted := false) :
    Option Name :=
  if L.err then none
  -- (a pure function's loop under `StateT.lift`: the sequential backends' rules for it, `Core/Loop`
  -- and `Thread/ThreadLoop`; it has no steps to count, so it has no credit mode, `registeredLoop?`)
  else if lifted then
    if L.conc then none
    else if L.thr then
      if L.L.isConstOf ``TLogic.total then
        some (if ghost then ``FTTotalTriple.liftLoop_ghost_ex else ``FTTotalTriple.liftLoop_measure)
      else if L.L.isConstOf ``TLogic.partial then some ``FTTriple.liftLoop
      else none
    else if L.part then some ``FTriple.liftLoop
    else some (if ghost then ``FLogic.liftLoop_ghost_ex else ``FLogic.liftLoop_measure)
  else if mode == .credits then
    if L.dl.isSome then some `Zig.CTriple.deadline_loop_exact
    else if L.conc then some `Zig.CTriple.loop_exact
    else if L.thr then none
    else some `Zig.FLogic.loop_exact
  else if L.dl.isSome then
    some (if ghost then ``CTriple.deadline_loop else ``CTriple.deadline_loop_measure)
  else if L.conc then some ``CTriple.loop
  else if L.thr then
    if L.L.isConstOf ``TLogic.total then
      some (if ghost then ``FTTotalTriple.loop_ghost_ex else ``FTTotalTriple.loop_measure)
    else if L.L.isConstOf ``TLogic.partial then some ``FTTriple.loop
    else none
  else if L.part then some ``FTriple.loop
  else some (if ghost then ``FLogic.loop_ghost_ex else ``FLogic.loop_measure)

/-- A loop command `(Zig.loop (B xs) again).run s₀` with a registered invariant (`@[fsym_inv]`):
the loop, its body's definition `B` and `B`'s registered `inv`, `meas` and `post`. -/
structure RegLoop where
  loop : Expr
  body : Name
  inv : Name
  meas? : Option Name
  post? : Option Name
  /-- `B.inv … s n`: the locals followed by a ghost measure `n : Nat` (no `B.meas`). -/
  ghost : Bool
  /-- The walk's mode at the loop, whose registrations these are (`loopModeOf`). -/
  mode : LoopMode := .plain
  /-- The run `(Zig.loop (B xs) again).run s₀` (the command itself, or what it lifts). -/
  run : Expr
  /-- A pure function's loop (`B : Zig.M σ ε`) lifted into memory:
  `StateT.lift ((Zig.loop (B xs) again).run s₀)`. -/
  lifted : Bool := false

/-- **The mode of a walk at a loop**, read off the state `P` there: the credit mode if `P` holds
credits (`credits n`) and no plain mode (`plain`, `unmetered`), else the plain mode. This is what
decides a step (`Zig.tick`): with the plain mode it needs no credit (`tick_plain`), and without it
only a credit pays it (`tick_credit`). -/
def loopModeOf (P : Expr) : LoopMode :=
  let as := atoms P
  let has (c : Name) (n : Nat) := as.any (·.isAppOfArity c n)
  if has ``Zig.credits 1 && !has ``Zig.plain 0 && !has ``Zig.unmetered 0 then .credits
  else .plain

/-- The command `(Zig.loop (B xs) again).run s₀` with a registered invariant (`@[fsym_inv]`) of
the mode of the state `P` (`loopModeOf`). A walk in the credit mode at a loop that registers only
its plain-mode invariant is an error (fail closed: the plain-mode invariant holds the plain mode,
which a counted walk does not have, and no other reading of it is taken).

Also a pure function's loop lifted into memory, `StateT.lift ((Zig.loop (B xs) again).run s₀)`
with `B : Zig.M σ ε` (`lifted`): its registrations are the plain mode's in every walk, as a pure
function takes no steps that a walk counts (`Zig.tick` is a memory command); the credits of the
state are the loop's frame. -/
def registeredLoop? (x P : Expr) : MetaM (Option RegLoop) := do
  let x := x.consumeMData
  let lifted := x.isAppOfArity ``StateT.lift 5
  let x := if lifted then x.appArg!.consumeMData else x
  unless x.isAppOfArity ``StateT.run 5 do return none
  let l := (x.getArg! 3).consumeMData
  unless l.isAppOfArity ``Zig.loop 7 do return none
  -- (lifted: a loop of `Zig.M`, whose monad is `Result`)
  if lifted then
    unless ← isDefEq (x.getArg! 1) (mkConst ``Zig.Result) do return none
  let some B := (l.getArg! 5).consumeMData.getAppFn.constName? | return none
  let (plainRegs, creditRegs) := (loopInvOf (← getEnv) B, loopInvOf (← getEnv) B .credits)
  if plainRegs.1.isNone && creditRegs.1.isNone then return none
  let mode := if lifted then .plain else loopModeOf P
  let (some inv, meas?, post?) := if mode == .credits then creditRegs else plainRegs | do
    if mode == .credits then
      if let some plainInv := plainRegs.1 then
        throwError "fsym: the state at the loop of `{B}` holds credits and no plain mode (a walk \
          that counts its steps), and `{B}` registers only its plain-mode invariant `{plainInv}` \
          (`@[fsym_inv]`). Register its credit-mode invariant `{LoopMode.credits.name B "inv"}` \
          (with its exact count as last parameter) and exit post \
          `{LoopMode.credits.name B "post"}`, or pass the loop's rule to `fsym`.{indentExpr x}"
    return none
  -- (the registration's test, `checkLoopInv`)
  let σ ← inferType (x.getArg! 4)
  let ghost ← forallTelescope (← inferType (mkConst inv)) fun ys _ => isGhostInv ys (some σ)
  return some { loop := l, body := B, inv, meas?, post?, ghost, mode, run := x, lifted }

/-- **A loop with a registered invariant** (`@[fsym_inv]`, P09-E4): the command
`(Zig.loop (B xs) again).run s₀` of `x >>= f` by the backend's loop rule (`loopRuleOf`) with the
invariant `B.inv`, the measure `B.meas` (total correctness) and the exit post `B.post` (without
one: an unknown, the strongest post at the step's exits, P09-E2), applied as a rule (`tryRule`: its precondition
planned, the frame inferred). Their parameters before the locals are matched by name with
`B.inv`'s: `B.inv`'s first ones are the body's arguments `xs`, one named `s0` is the locals at
loop entry `s₀`, and the others are unknowns that the plan of the precondition assigns. `lem` is
`loopRuleOf L`.
* `.ok (k, step, left, exit?)`: the continuation, the goal of the body's step (`∀ s, …`, which
  the caller walks), the side goals left and the unknown exit post (no `B.post`), which the
  step's walk infers (`finishExits`) before the continuation's;
* `.error why`: the invariant does not hold at the entry (no plan, or an unknown that the
  plan leaves; nothing changed).

A registration that does not fit the loop (no measure in a total logic, a parameter of `B.meas`
that `B.inv` does not have) is an error. -/
def loopInvRule? (g : MVarId) (L : Bk) (lem : Name) (R : RegLoop) (x f : Expr) :
    TacticM (Except MessageData (MVarId × MVarId × List MVarId × Option MVarId)) := g.withContext do
  let { loop := l, body := B, inv := invN, meas? := measN?, post? := postN?, ghost, mode, run, .. } := R
  let (body, s₀) := ((l.getArg! 5).consumeMData, run.getArg! 4)
  let fail {α} (why : MessageData) : TacticM α :=
    throwError "fsym: the loop invariant of `{B}` (`@[fsym_inv]`): {why}"
  -- The credit mode: the counted loop rule `loop_exact` takes the invariant over the locals and
  -- its exact count (`B.credits.inv … s n`: both the rule's, so no `∃ n` and no measure) and
  -- the exit post, and adds the credits `credits (n + 1)` and the receipts itself.
  let counted := mode == .credits
  if counted then
    unless ghost do fail m!"`{invN}` does not end in its exact count (`… s n`)"
    unless (← getEnv).contains lem do
      fail m!"the counted loop rule `{lem}` is not imported (`ZigLean.Sep.Core.Cost`)"
  let total := !L.part
  -- (a ghost measure is the invariant's last parameter: the rule has no `μ`)
  let measured := total && !ghost
  let s ← saveState
  let restoreArith ← (← caches).saveArith
  let rollback : TacticM Unit := do s.restore; restoreArith
  try
    if ghost && measN?.isSome then
      fail m!"`{invN}` has a ghost measure and `{B}.meas` is registered too"
    let xs := body.getAppArgs
    let σ ← inferType s₀
    -- `B.inv`'s parameters: the body's arguments, the locals at entry `s0` and the unknowns
    -- (then the locals, and the ghost measure)
    let invTy ← inferType (mkConst invN)
    let k := if ghost then 2 else 1
    let all := invTy.getForallBinderNames.toArray
    let names := all.extract 0 (all.size - k)
    let ms := (← forallMetaTelescope invTy).1
    let pre := ms.extract 0 (ms.size - k)
    unless xs.size ≤ pre.size do fail m!"`{invN}` does not take the body's {xs.size} arguments"
    for h : i in [0:pre.size] do
      if i < xs.size then
        unless ← isDefEq pre[i] xs[i]! do
          fail m!"`{invN}`'s parameter {names[i]!} is not the body's argument{indentExpr xs[i]!}"
      else if names[i]! == loopEntryParam then
        unless ← isDefEq pre[i] s₀ do
          fail m!"`{invN}`'s parameter {loopEntryParam} is not of the loop's locals{indentExpr s₀}"
    -- `B.meas`, `B.post` at `B.inv`'s parameters of the same names (and types)
    let atParams (c : Name) : TacticM Expr := do
      let args ← ((← inferType (mkConst c)).getForallBinderNames.toArray.pop).mapM fun y => do
        let some i := names.idxOf? y | fail m!"`{c}`'s parameter {y} is not one of `{invN}`'s"
        return pre[i]!
      try mkAppM' (mkConst c) args
      catch _ => fail m!"`{c}`'s parameters do not have the types of `{invN}`'s of the same names"
    let I := mkAppN (mkConst invN) pre
    -- (a ghost measure in a partial logic: the invariant at some measure, `∃ n, B.inv … s n`)
    let I ← if ghost && !total && !counted then
        withLocalDeclD `s σ fun sv => do
          mkLambdaFVars #[sv] (mkApp2 (mkConst exN) (mkConst ``Nat) (mkApp I sv))
      else pure I
    -- (without a registered exit post: an unknown, the strongest post of the step's exits that
    -- its walk infers, P09-E2)
    let post ← match postN? with
      | some p => atParams p
      | none => do
        -- (the counted rule's step states the exit under its count, `floopExact`: its post is
        -- registered, not inferred)
        if counted then
          fail m!"no exit post `{mode.name B "post"}` is registered for the credit mode"
        let E ← mkFreshExprMVar (← mkArrow (← mkAppM ``Prod #[l.getArg! 4, σ]) (mkConst ``Zig.FAssn))
        (← caches).inferPosts.modify (·.push E.mvarId!)
        pure E
    -- the rule `lem I μ post ?step s₀`: the loop rules' last parameters are `I`, `μ` (total only,
    -- not with a ghost measure: `loop_ghost_ex`), `post`, `step` and `s`; those of the counted
    -- rules (`loop_exact`) and of the rules for a deadline (which take a ghost measure as their last
    -- parameter, as it is in the deadline) are found by their names `inv`, `μ`, `post`, `step`, `s`
    let lemC ← mkConstWithFreshMVarLevels lem
    let lemTy ← inferType lemC
    let (lms, _, concl) ← forallMetaTelescope lemTy
    let n := lms.size
    let named (y : Name) : TacticM Nat := do
      -- (the binders of `lemTy` and `lms`: an index of one is one of the other)
      let some i := lemTy.getForallBinderNames.toArray.idxOf? y | fail m!"`{lem}` has no parameter {y}"
      return i
    let (iInv, iPost, iStep, iS) ← if counted || L.dl.isSome then
        pure (← named `inv, ← named `post, ← named `step, ← named `s)
      else pure (n - 4 - measured.toNat, n - 3, n - 2, n - 1)
    let mut data : Array (Expr × Nat) := #[(I, iInv), (post, iPost), (s₀, iS)]
    -- (a rule of every logic, `FLogic.…`: at the goal's, before the step's type is read)
    if lem.getPrefix == ``FLogic then data := data.push (L.L, ← named `L)
    if measured then
      let some measN := measN? | fail m!"no measure `{B}.meas` for total correctness"
      data := data.push (← atParams measN, ← if L.dl.isSome then named `μ else pure (n - 4))
    for (e, i) in data do
      unless ← isDefEq lms[i]! e do fail m!"`{lem}` does not take{indentExpr e}"
    let some (_, cmd) := ruleConcl? (← whnfR concl) | fail m!"`{lem}` is not a loop rule"
    let cmd := if L.dl.isSome && cmd.isAppOfArity ``ConcM.deadline 4 then cmd.getArg! 3 else cmd
    unless ← isDefEq cmd x do fail m!"`{lem}`'s command does not unify with{indentExpr x}"
    let step ← mkFreshExprSyntheticOpaqueMVar (← instantiateMVars (← inferType lms[iStep]!))
    lms[iStep]!.mvarId!.assign step
    let some (k, left) ← tryRule g (← instantiateMVars (mkAppN lemC lms)) x f (keepPre := true) | do
      rollback; return .error m!"`{invN}` has no plan in the state at the loop's entry"
    for h : i in [0:pre.size] do
      if (← instantiateMVars pre[i]).hasExprMVar then
        rollback
        return .error m!"the plan at the loop's entry does not determine `{invN}`'s \
          parameter {names[i]!}"
    -- (a ghost measure that is in the deadline: the invariant's last parameter)
    if ghost && L.dl.isSome then
      if (← instantiateMVars lms.back!).hasExprMVar then
        rollback
        return .error m!"the plan at the loop's entry does not determine the measure of `{invN}`"
    return .ok (k, step.mvarId!, left, if postN?.isNone then some post.mvarId! else none)
  catch ex => rollback; throw ex

/-! ## Joins of paths (ledger #join-state-from-paths)

At `x >>= f` with several paths through `x` (an `if`, a `match`), `f` is walked once. The walk of `x`
runs with `f` marked (`atJoin n f`); a path that reaches the marked continuation waits (`JoinPath`).
When all have ended, paths whose remaining programs and atoms agree up to the values in them (`Join`)
get one goal: the values that differ become variables `ys`, a fact that every path proves is a
hypothesis, and what each path knows is a case of `Paths (D₁ ∨ D₂ ∨ …)`, so nothing is lost. The
hypothesis `JoinRest` of the paths states that goal; each path closes by it with its own values.

A path that does not agree with another (another atom, another exit, a pointer of its own for an owned
address) is walked on alone, from the goal it stopped at: the walk without the join. -/

/-- A constant that can split the walk of the program that names it: a conditional, a `match`, a loop,
an indirect call, a function of the program. -/
def isBranchConst (env : Environment) (c : Name) : Bool :=
  [``ite, ``dite, ``Option.elim, ``Zig.loop, ``Zig.callIndirect].contains c || isMatcherCore env c ||
    (!isLibraryConst env c && match env.find? c with
      | some (.defnInfo i) | some (.opaqueInfo i) =>
        match i.type.getForallBody.getAppFn with
        | .const h _ => [``StateT, ``MemM, ``MM, ``CM, ``ConcM, ``Zig.Result, ``Zig.M].contains h
        | _ => false
      | _ => false)

/-- The place of the program in a wrapper of programs (`StateT.run x s`, `StateT.lift x`,
`ConcM.liftMem x`), none in a bind. -/
def progArg? (e : Expr) : Option Nat :=
  if e.isAppOfArity ``StateT.run 5 then some 3 else if e.isAppOfArity ``StateT.lift 5 then some 4
  else if e.isAppOfArity ``ConcM.liftMem 3 then some 2 else none

/-- Whether the program `e` (or a function to one) can split the walk before it reaches the end of an
enclosing join (`atJoin n`, `n ≠ 0`): `some true`; `some false`: that end comes first; `none`: neither. -/
partial def splitsWalk (env : Environment) (e : Expr) : Option Bool :=
  match e.consumeMData with
  | .lam _ _ b _ => splitsWalk env b
  | e =>
    if e.isAppOf ``atJoin && e.getAppNumArgs ≥ 3 then
      if (e.getArg! 1).rawNatLit? == some 0 then splitsWalk env (e.getArg! 2) else some false
    else if e.isAppOfArity ``Bind.bind 6 then
      match splitsWalk env (e.getArg! 4) with
      | none => splitsWalk env (e.getArg! 5)
      | r => r
    else if let some i := progArg? e then splitsWalk env (e.getArg! i)
    -- (a call of a program that is a variable)
    else if e.getAppFn.isFVar then some true
    else if (e.findExt? fun
        | .const c _ => if isBranchConst env c then .found else .done
        | s => if s.isAppOf ``atJoin then .done else .visit).isSome then some true
    else if (e.find? (·.isConstOf ``atJoin)).isSome then some false else none

/-- The mark (`atJoin`) at the head of the program `c`: its number, its function, and the program
without it. -/
partial def headMark? (c : Expr) : Option (Nat × Expr × Expr) := do
  let c := c.consumeMData
  if c.isAppOf ``atJoin then
    guard (c.getAppNumArgs ≥ 4)
    let f := c.getArg! 2
    return (← (c.getArg! 1).rawNatLit?, f, (mkAppRange f 3 c.getAppNumArgs c.getAppArgs).headBeta)
  let i ← if c.isAppOfArity ``Bind.bind 6 then some 4 else progArg? c
  let (n, f, x) ← headMark? (c.getArg! i)
  return (n, f, mkAppN c.getAppFn (c.getAppArgs.set! i x))

/-- The result that the program `c` gives to the function of its mark (`atJoin n f v …`), and the locals that a
`StateT.run` around the mark runs on. -/
partial def markValue? (c : Expr) (locals : Option Expr := none) : Option (Expr × Option Expr) :=
  let c := c.consumeMData
  if c.isAppOf ``atJoin then if c.getAppNumArgs ≥ 4 then some (c.getArg! 3, locals) else none
  else if c.isAppOfArity ``Bind.bind 6 then markValue? (c.getArg! 4) locals
  else (progArg? c).bind fun i =>
    markValue? (c.getArg! i) (if c.isAppOfArity ``StateT.run 5 then some (c.getArg! 4) else locals)

/-- **The registered state at the label** of a path's result `v`, `(E.br xs, s)` or `E.br xs` with the locals `s`
(`@[fsym_inv]`, `E.br.at`), with its last arguments `xs` and `s`. -/
def labelState? (v : Expr) (locals : Option Expr) : MetaM (Option (Name × Array Expr)) := do
  let v ← whnfR v
  let (l, s) ← if v.isAppOfArity ``Prod.mk 4 then pure (← whnfR (v.getArg! 2), v.getArg! 3) else
    let some s := locals | return none
    pure (v, s)
  let .const br _ := l.getAppFn | return none
  return (labelStateOf (← getEnv) br).map (·, l.getAppArgs.push s)

theorem eupd_same {P : FAssn} : EUpd P P := EUpd.of_imp fun _ h => h

/-- The goal `T P c Q` with the command `atLabel` before `c`, which waits at the mark `n`, and the rules of `atLabel`
for the state `S` with the last arguments `vs`: `∀ ghosts, T (S ghosts vs) atLabel (fun _ => S ghosts vs)`. First the one
where each ghost that has the name and the type of a local variable is that variable: a fact alone (`s.i ≤ n`) does not
determine `n`, and any other value would lose what the context knows of it. -/
def showState (g : MVarId) (n : Nat) (S : Name) (vs : Array Expr) : MetaM (MVarId × Array Expr) := g.withContext do
  let (g, L, α, P, c, Q) ← view g
  let M := (← inferType c).appFn!
  let x ← mkAppOptM ``atLabel #[M, none]
  let unit := mkConst ``PUnit [1]
  let c' ← mkAppM ``Bind.bind #[x, .lam `_u unit
    (mkApp4 (mkConst ``atJoin [← getDecLevel (← mkArrow unit (← inferType c))]) (← mkArrow unit (← inferType c))
      (mkRawNatLit n) (.lam `_u unit c .default) (.bvar 0)) .default]
  let eq ← mkAppOptM ``atLabel_bind #[M, none, none, α, mkRawNatLit n, c]
  let rules ← forallTelescope (← inferType (mkConst S)) fun ys _ => do
    let ghosts := ys.extract 0 (ys.size - vs.size)
    let rule (named : Array Expr) : MetaM Expr := do
      -- (the types of the last arguments may name ghosts)
      let st := mkAppN (mkConst S) (named ++ vs)
      let post : Expr := .lam `_u unit st .default
      let pf ← mkAppOptM (L.nm ``ret) #[L.L, none, st, post, mkConst ``PUnit.unit unit.constLevels!,
        ← mkAppOptM ``eupd_same #[st]]
      mkLambdaFVars (named.filter ghosts.contains) (← mkExpectedTypeHint pf (mkT L unit st x post))
    let mut named := #[]
    for y in ghosts do
      let d ← y.fvarId!.getDecl
      let ty := d.type.replaceFVars (ghosts.extract 0 named.size) named
      let local? ← (← g.getDecl).lctx.findFromUserName? d.userName |>.filterM fun l => do
        if l.isImplementationDetail then return false
        withReducible (isDefEq l.type ty)
      -- (a ghost whose type names a pinned one is not stated apart)
      named := named.push ((local?.map (·.toExpr)).getD y)
    if named == ghosts || (← named.anyM fun y => return ghosts.contains y && (← y.fvarId!.getType).hasAnyFVar fun f =>
        ghosts.any (·.fvarId! == f) && !named.any (·.fvarId! == f)) then return #[← rule ghosts]
    return #[← rule named, ← rule ghosts]
  return (← rewriteCmd g L α P Q c c { expr := c', proof? := some (← mkEqSymm eq) }, rules)

/-- The unopened join points of the program `e` (`atJoin 0 f`), outside other marks. -/
def joinPoints (e : Expr) : Array Expr := Id.run do
  let mut out := #[]
  let mut e := e
  for _ in [0:4] do
    -- (`findExt?` tests an application once, with all its arguments)
    let some k := e.findExt? (fun s =>
        if s.isAppOf ``atJoin && s.getAppNumArgs ≥ 3 then
          if (s.getArg! 1).rawNatLit? == some 0 && !(s.getArg! 2).hasLooseBVars then .found else .done
        else .visit) | break
    let k := mkAppRange k.getAppFn 0 3 k.getAppArgs
    out := out.push k
    e := e.replace fun s => if s == k then some (mkConst ``True) else none
  return out

/-- Whether `f` is the rest of a program at labels, its argument an exit (with the locals), of which one has a
registered state (`labelStateOf`). -/
def hasLabelState (env : Environment) (f : Expr) : Bool := Id.run do
  let .lam _ ty _ _ := f.consumeMData | return false
  let ty := if ty.isAppOfArity ``Prod 2 then ty.appFn!.appArg! else ty
  let some (.inductInfo i) := ty.constName?.bind env.find? | return false
  return i.ctors.any fun c => (labelStateOf env c).isSome

/-- The functions `f` of the binds `x >>= f` around the first command of the program `e`, the outermost
first, each with `e` for a new one in its place. A rest `g` that has a registered state (`hasLabelState`) is one of them also
in `x >>= fun a => y a >>= g`, where `bind_assoc` put it. -/
partial def progConts (env : Environment) (e : Expr) : Array (Expr × (Expr → Expr)) :=
  let set (i : Nat) (x : Expr) := mkAppN e.getAppFn (e.getAppArgs.set! i x)
  let sub (i : Nat) := (progConts env (e.getArg! i)).map fun (f, m) => (f, fun f' => set i (m f'))
  if e.isAppOfArity ``Bind.bind 6 then
    let under := match e.getArg! 5 with
      | .lam n ty b bi => (progConts env b).filterMap fun (f, m) =>
        if f.hasLooseBVars || !hasLabelState env f then none else some (f, fun f' => set 5 (.lam n ty (m f') bi))
      | _ => #[]
    under ++ #[(e.getArg! 5, set 5)] ++ sub 4
  else if let some i := progArg? e then sub i else #[]

/-- The rests of the program after the command that `c` splits on, the innermost first: a join point that the
program names in each branch of an `if` (in a `match`), then the `f` of each `x >>= f` around the command, also
where the branches of an `if` carry it (`ite_bind`); each with `c` for a new mark of it. -/
def joinConts (env : Environment) (c : Expr) : Array (Expr × (Expr → Expr)) :=
  let conts := if c.isAppOfArity ``ite 5 then
      let both := (progConts env (c.getArg! 3)).zip (progConts env (c.getArg! 4))
      let set (t e : Expr) := mkAppN c.getAppFn ((c.getAppArgs.set! 3 t).set! 4 e)
      (both.takeWhile fun ((f, _), (g, _)) => f == g).map fun ((f, m), (_, m')) => (f, fun f' => set (m f') (m' f'))
    else progConts env c
  let points := if c.isAppOfArity ``ite 5 then
      let t := joinPoints (c.getArg! 3)
      (joinPoints (c.getArg! 4)).filter t.contains
    else joinPoints c
  match points[0]? with
  | some k =>
    -- (a bind that names the join point goes on to it: it is the same rest)
    #[(k.appArg!, fun f => c.replace fun s => if s == k then some f else none)] ++
      conts.reverse.filter fun (f, _) => (f.find? (· == k)).isNone
  | none => conts.reverse

/-- The goal `g` without marks, without the hypotheses of the joins and with its deadline written out:
a goal the walk leaves. -/
def unmarkGoal (g : MVarId) : MetaM MVarId := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let t' := dlineRead (unmark t)
  let mut g ← if t' == t then pure g else g.replaceTargetDefEq t'
  for d in (← getLCtx).decls.toArray.reverse do
    if let some d := d then
      if d.type.isAppOfArity ``JoinRest 1 then g ← g.tryClear d.fvarId
  return g

/-- The paths that still wait. One of an attempt that was undone is gone with it; the walk after that
attempt gives its goal's name to another goal (the names are part of the restored state), which has
another type or came to wait itself. -/
def JoinPath.live (paths : Array JoinPath) : MetaM (Array JoinPath) := do
  let mut out : Array JoinPath := #[]
  for p in paths.reverse do
    if out.any (·.goal == p.goal) then continue
    let some d := (← getMCtx).findDecl? p.goal | continue
    if d.type == p.type && !(← p.goal.isAssigned) then out := out.push p
  return out.reverse

/-- One path of a join in the language of the context where the paths begin. -/
structure PathView where
  path : JoinPath
  /-- The values of the outer data locals in the path, as they stand there. -/
  vals : Array Expr
  /-- The hypothesis `JoinRest`. -/
  rest : FVarId
  /-- The path's own locals (data and facts), their types converted (`conv`). -/
  locals : Array LocalDecl
  /-- The outer hypotheses `Paths` that the path still has. -/
  has : Array FVarId
  /-- The outer context with the path's own locals. -/
  lctx : LocalContext
  insts : LocalInstances
  /-- The locals that rename an outer local, and that local. -/
  from' : Array Expr
  to : Array Expr
  B : Bk
  α : Expr
  /-- The precondition as the goal has it, and its atoms, the program and the post converted. -/
  P : Expr
  ats : Array Expr
  c : Expr
  Q : Expr
  deriving Inhabited

/-- A term of the path in the outer language. -/
def PathView.conv (v : PathView) (e : Expr) : Expr := e.replaceFVars v.from' v.to

/-- The hypothesis `JoinRest` of the join `Φ` in the goal's context, with the values it gives the outer
data locals. -/
def joinRest? (Φ : MVarId) : MetaM (Option (FVarId × Array Expr)) := do
  for d in ← getLCtx do
    if d.type.isAppOfArity ``JoinRest 1 then
      let φ ← instantiateMVars d.type.appArg!
      if φ.getAppFn == mkMVar Φ then return some (d.fvarId, φ.getAppArgs)
  return none

/-- The path as a view, `none` if a local of its own is a definition (`let`). -/
def pathView? (Φ : MVarId) (outer : LocalContext) (xs : Array Expr) (p : JoinPath) :
    MetaM (Option PathView) := p.goal.withContext do
  let (goal, B, α, P, c, Q) ← view p.goal
  let p := { p with goal }
  let some (rest, vals) ← joinRest? Φ | return none
  let mut from' := #[]
  let mut to := #[]
  for (x, v) in xs.zip vals do
    if v.isFVar && !outer.contains v.fvarId! && !from'.contains v then
      from' := from'.push v; to := to.push x
  let mut lctx := outer
  let mut locals := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || outer.contains d.fvarId || from'.contains d.toExpr ||
      d.type.isAppOfArity ``JoinRest 1 then continue
    if d.isLet then return none
    let ty := (← instantiateMVars d.type).replaceFVars from' to
    let d := LocalDecl.cdecl d.index d.fvarId d.userName ty d.binderInfo d.kind
    locals := locals.push d
    lctx := lctx.mkLocalDecl d.fvarId d.userName ty d.binderInfo d.kind
  let conv (e : Expr) : MetaM Expr := return (← instantiateMVars e).replaceFVars from' to
  let has := (← getLCtx).decls.toArray.reduceOption.filterMap fun d =>
    if d.type.isAppOfArity ``Paths 1 && outer.contains d.fvarId then some d.fvarId else none
  return some { path := p, vals, rest, locals, has, lctx, insts := ← getLocalInstances, from', to,
                B, α, P, ats := atoms (← conv P), c := ← conv c, Q := ← conv Q }

/-- The facts of the outer context that the path has, with its values of the data locals `xs`, and for
each the path's own hypothesis. -/
def PathView.ownFacts (v : PathView) (outer : LocalContext) (xs : Array Expr) :
    MetaM (Array Expr × Array Expr) := v.path.goal.withContext do
  let mut hs := #[]
  let mut pfs := #[]
  for d in outer do
    if d.isImplementationDetail || xs.contains d.toExpr then continue
    let ty := (← instantiateMVars d.type).replaceFVars (xs ++ hs) (v.vals ++ pfs)
    if let some h ← (← getLCtx).findDeclM? fun h => do
        return if (← instantiateMVars h.type) == ty then some h.toExpr else none then
      hs := hs.push d.toExpr; pfs := pfs.push h
  return (hs, pfs)

/-- A variable of the joined state: a term that differs between the paths. -/
structure JoinVar where
  decl : LocalDecl
  /-- Its value in each path (outer language). -/
  vals : Array Expr
  isProof : Bool

/-- The joined goal under construction. -/
structure JoinSt where
  lctx : LocalContext
  vars : Array JoinVar := #[]
  memo : Std.HashMap (Array Expr) Expr := {}

/-- The search for the common form of terms of several paths (`joinTerm`); it fails by `throw`. -/
abbrev JoinM := StateRefT JoinSt MetaM

/-- A term of the paths' data: not a function, a program, an assertion or a type. -/
def isDataType (ty : Expr) : MetaM Bool := do
  let w ← whnfD ty
  return !w.isForall && !w.isSort

/-- A constructor application (not a number's). -/
def isDataCtorApp (t : Expr) : MetaM Bool := do
  let .const c _ := t.getAppFn | return false
  let some (.ctorInfo i) := (← getEnv).find? c | return false
  return i.induct != ``Nat && i.induct != ``Int && i.induct != ``BitVec && i.induct != ``Fin

/-- `x`, or `none` with the state as before. -/
def attempt (x : JoinM Expr) : JoinM (Option Expr) := do
  let s ← get
  try return some (← x) catch _ => set s; return none

/-- The type of a term of a path. -/
def typeIn (v : PathView) (t : Expr) : MetaM Expr :=
  withLCtx v.lctx v.insts do instantiateMVars (← inferType t)

mutual
/-- The **common form** of the terms `ts` of the paths `vs` (one each): equal terms are themselves;
the values of an outer local are that local; terms of one shape are joined part by part; other data
become a variable (`new`: may a new one be made). Data below a function that is not a constructor
become a variable as a whole. -/
partial def joinTerm (vs : Array PathView) (outer : LocalContext) (ts : Array Expr) (new := true) :
    JoinM Expr := do
  let t := ts[0]!
  let outerFact (e : Expr) : MetaM Bool := do
    if !e.hasFVar then return false
    let fs := (Lean.collectFVars {} e).fvarIds
    fs.anyM fun f => do
      let some d := outer.find? f | return false
      withLCtx outer vs[0]!.insts (isProp d.type)
  let equal := ts.all (· == t)
  -- (paths that split after a common part share its locals, which the joined state does not have)
  if equal && !hasFVarOutside outer t then
    unless ← outerFact t do return t
  if let some y := (← get).memo.get? ts then return y
  -- (one value written in two ways: `1` and `1#64`)
  if ts.all (fun u => !u.hasFVar && !u.hasLooseBVars) then
    let same : MetaM Bool := withNewMCtxDepth <| withReducibleAndInstances <| ts.allM fun u => isDefEq t u
    if ← same then return t
  if ts.all (!·.hasLooseBVars) then
    let ty ← typeIn vs[0]! t
    if ← withLCtx vs[0]!.lctx vs[0]!.insts (isProp ty) then return ← joinVar vs outer ts true new
    if equal && !t.isFVar then return ← joinArgs vs outer ts new
    if ← withLCtx vs[0]!.lctx vs[0]!.insts (isDataType ty) then
      if ts.all (·.isApp) then
        if ← isDataCtorApp t then
          if let some r ← attempt (joinArgs vs outer ts new) then return r
        -- (terms that differ only in values that already have a variable)
        else if let some r ← attempt (joinArgs vs outer ts false) then return r
      return ← joinVar vs outer ts false new
  joinArgs vs outer ts new

/-- A new variable for the terms `ts`. -/
partial def joinVar (vs : Array PathView) (outer : LocalContext) (ts : Array Expr) (isProof new : Bool) :
    JoinM Expr := do
  unless new || isProof || ts.all (· == ts[0]!) do throwError "a new variable"
  let tys ← (vs.zip ts).mapM fun (v, t) => typeIn v t
  let ty ← if isProof then joinTerm vs outer tys new else
    if tys.all (· == tys[0]!) then pure tys[0]! else throwError "the types of {ts} differ"
  if hasFVarOutside (← get).lctx ty then throwError "the type {ty} is a path's own"
  let name := match ts[0]! with
    | .fvar f => (vs[0]!.lctx.find? f).elim `a (·.userName)
    | _ => if isProof then `h else `a
  let fvarId ← mkFreshFVarId
  let decl := LocalDecl.cdecl 0 fvarId name ty .default .default
  modify fun s => { lctx := s.lctx.mkLocalDecl fvarId name ty, vars := s.vars.push { decl, vals := ts, isProof },
                    memo := s.memo.insert ts (mkFVar fvarId) }
  return mkFVar fvarId

/-- Terms of one shape, part by part. -/
partial def joinArgs (vs : Array PathView) (outer : LocalContext) (ts : Array Expr) (new : Bool) :
    JoinM Expr := do
  let sub (f : Expr → Option Expr) : JoinM Expr := do
    let some us := ts.mapM f | throwError "shapes differ"
    joinTerm vs outer us new
  match ts[0]! with
  | .app .. =>
    let n := ts[0]!.getAppNumArgs
    unless ts.all (·.getAppNumArgs == n) do throwError "shapes differ"
    let fn := ts[0]!.getAppFn
    let fn ← if ts.all (·.getAppFn == fn) then pure fn
      else if ts.any (·.getAppFn.isConst) then throwError "heads differ"
      else joinArgs vs outer (ts.map (·.getAppFn)) new
    let mut r := fn
    for i in [0:n] do r := mkApp r (← sub fun t => some (t.getArg! i))
    return r
  | .lam n _ _ bi =>
    let ty ← sub fun | .lam _ ty _ _ => some ty | _ => none
    return .lam n ty (← sub fun | .lam _ _ b _ => some b | _ => none) bi
  | .forallE n _ _ bi =>
    let ty ← sub fun | .forallE _ ty _ _ => some ty | _ => none
    return .forallE n ty (← sub fun | .forallE _ _ b _ => some b | _ => none) bi
  | .letE n _ _ _ nd =>
    let ty ← sub fun | .letE _ ty _ _ _ => some ty | _ => none
    let v ← sub fun | .letE _ _ v _ _ => some v | _ => none
    return .letE n ty v (← sub fun | .letE _ _ _ b _ => some b | _ => none) nd
  | .proj s i _ => return .proj s i (← sub fun | .proj _ j b => if i == j then some b else none | _ => none)
  | .mdata d _ => return .mdata d (← sub fun | .mdata _ b => some b | _ => none)
  | t => if ts.all (· == t) then return t else throwError "{ts} differ"
end

/-- The assertion under `up`, for the comparison of two atoms' heads and arguments. -/
def atomCore (a : Expr) : Expr :=
  let a := a.consumeMData
  if a.isAppOfArity ``Zig.FAssn.up 1 then a.appArg!.consumeMData.headBeta else a

/-- The address of an atom: its first argument that is a pointer or a block number. -/
def atomKey? (lctx : LocalContext) (insts : LocalInstances) (a : Expr) : MetaM (Option Expr) :=
  withLCtx lctx insts do
    let a := atomCore a
    -- (by the declared types of the atom's parameters)
    let mut ty ← inferType a.getAppFn
    for x in a.getAppArgs do
      let .forallE _ d b _ := ty | return none
      if d.isConstOf ``Zig.Ptr || d.isConstOf ``Zig.BlockId then return some x
      ty := b
    return none

/-- The atoms of `w` in the order of `v`'s, each with the one it is joined with: of the same head and
address, with the most equal arguments. `none` if an atom of either has no partner. -/
def matchAtoms (outer : LocalContext) (v w : PathView) : MetaM (Option (Array Expr)) := do
  unless v.ats.size == w.ats.size do
    noPartner (v.ats.filter (!w.ats.contains ·)) (w.ats.filter (!v.ats.contains ·))
    return none
  let mut left := w.ats
  let mut out := #[]
  for a in v.ats do
    if let some i := left.idxOf? a then
      out := out.push a; left := left.eraseIdx! i; continue
    out := out.push default
  for i in [0:v.ats.size] do
    if out[i]! != default then continue
    let a := v.ats[i]!
    let ca := atomCore a
    let ka ← atomKey? v.lctx v.insts a
    let mut best : Option (Nat × Nat) := none
    for j in [0:left.size] do
      let cb := atomCore left[j]!
      unless ca.getAppFn == cb.getAppFn && ca.getAppNumArgs == cb.getAppNumArgs do continue
      unless (a.isAppOfArity ``Zig.FAssn.up 1) == (left[j]!.isAppOfArity ``Zig.FAssn.up 1) do continue
      let ok := match ka, ← atomKey? w.lctx w.insts left[j]! with
        -- (one variable for two addresses only where each path made its own memory)
        | some x, some y => x == y || (hasFVarOutside outer x && hasFVarOutside outer y)
        | none, none => true
        | _, _ => false
      unless ok do continue
      let eqs := (ca.getAppArgs.zip cb.getAppArgs).foldl (fun n (x, y) => if x == y then n + 1 else n) 0
      if best.all (·.2 < eqs) then best := some (j, eqs)
    let some (j, _) := best |
      noPartner #[a] left
      return none
    out := out.set! i left[j]!
    left := left.eraseIdx! j
  return some out
where
  /-- The trace of atoms `as` of `v` and `bs` of `w` that keep the paths apart. -/
  noPartner (as bs : Array Expr) : MetaM Unit := do
    unless ← isTracingEnabledFor `fsym.join do return
    let as ← withLCtx v.lctx v.insts <| addMessageContext m!"{as}"
    let bs ← withLCtx w.lctx w.insts <| addMessageContext m!"{bs}"
    trace[fsym.join] "join: atoms without a partner:{indentD as}\nand:{indentD bs}"

/-- `∃ x, body` over the local `d` of the context. -/
def mkExistsLocal (d : LocalDecl) (body : Expr) : MetaM Expr := do
  return mkApp2 (mkConst ``Exists [← getLevel d.type]) d.type (← mkLambdaFVars #[d.toExpr] body)

/-- The proof of a case `∃ xs, x₁ = a₁ ∧ …` of `Paths` by the path's own locals `ws` (its data and
facts) and `rfl`. -/
partial def provePathCase (ty : Expr) (ws : List Expr) : MetaM Expr := do
  let ty := ty.headBeta
  if ty.isAppOfArity ``Exists 2 then
    let w :: ws := ws | throwError "no witness"
    let p := ty.appArg!
    return mkApp4 (mkConst ``Exists.intro ty.getAppFn.constLevels!) (ty.getArg! 0) p w
      (← provePathCase (p.beta #[w]) ws)
  if ty.isAppOfArity ``And 2 then
    let (a, b) := (ty.appFn!.appArg!, ty.appArg!)
    return mkApp4 (mkConst ``And.intro) a b (← provePathCase a ws) (← provePathCase b ws)
  if ty.isAppOfArity ``Eq 3 then return ← mkEqRefl (ty.getArg! 1)
  if ty.isConstOf ``True then return mkConst ``True.intro
  throwError "a case of the paths{indentExpr ty}"

/-- The values of the outer locals `xs` that the paths replaced (a split's variable), by the local. -/
def joinMemo (xs : Array Expr) (vs : Array PathView) : Std.HashMap (Array Expr) Expr :=
  xs.zipIdx.foldl (init := {}) fun memo (x, i) =>
    let ts := vs.map fun v => v.conv v.vals[i]!
    if ts.all (· == ts[0]!) then memo else memo.insert ts x

/-- The variables whose values are one term of the other variables in every path (the size of an array
that differs), each with that term, and taken out of the joined state: the state then says how the values
depend on each other, and a rule that needs it applies without the cases of the paths. The term of one
may name a later one, never an earlier. -/
def joinDerived (vs : Array PathView) (outer : LocalContext) : JoinM (Array (Expr × Expr)) := do
  let mut out := #[]
  for y in (← get).vars do
    let f := y.decl.fvarId
    if y.isProof || !y.vals.all (·.isApp) then continue
    let s ← get
    if s.vars.any (·.decl.type.containsFVar f) then continue
    set { s with lctx := s.lctx.erase f, vars := s.vars.filter (·.decl.fvarId != f), memo := s.memo.erase y.vals }
    match ← attempt (joinArgs vs outer y.vals false) with
    | some t => out := out.push (y.decl.toExpr, t)
    | none => set s
  return out

/-- How many facts of the paths a join tries to prove for the other paths by arithmetic. -/
def maxJoinProbes : Nat := 12

/-- The joined goal of several paths, over the outer locals. -/
structure JoinGoal where
  stmt : Expr
  /-- The statement with the outer facts that its proofs use as arguments, so that it holds at each
  path's values of the outer data; how many they are. -/
  general : Expr
  used : Nat
  /-- The outer hypotheses `Paths` whose cases every path opened: what the paths know says it again. -/
  opened : Array FVarId
  /-- A path has an arithmetic fact about a value of its own that became a variable, and the joined state has not. -/
  forgets : Bool
  /-- Its leading `∀`: the variables, the common facts, what the paths know. -/
  binders : Nat
  /-- For each path: the arguments of the statement, the joined precondition at them, and the proof
  that it is the path's (AC). -/
  paths : Array (PathView × Array Expr × Expr × Expr)

/-- `k`, a proof of the statement with the outer facts, as one of `general` (they differ in proofs only). -/
def JoinGoal.generalize (J : JoinGoal) (k : Expr) : Expr :=
  go J.used J.general
where
  go : Nat → Expr → Expr
    | n + 1, .forallE x ty b bi => .lam x ty (go n b) bi
    | _, _ => k

/-- **The common state of the paths `vs`** (`joinTerm` on their atoms, programs and posts). `none`
if they have none. The proofs of the facts of one path in the others are the arithmetic solver's;
the rest is by construction, and each path's goal is compared with what the statement gives it. `stated`: the paths
have shown the registered state at their label, which says all that is known. -/
def joinGoal? (outer : LocalContext) (insts : LocalInstances) (xs : Array Expr) (vs : Array PathView)
    (stated := false) : TacticM (Option JoinGoal) := do
  let s ← saveState
  try
    let v0 := vs[0]!
    let mut rows := #[v0.ats]
    for v in vs[1:] do
      let some ats ← matchAtoms outer v0 v | return none
      rows := rows.push ats
    -- the outer locals that a path replaced (a split's variable)
    let xvals := vs.map fun v => v.vals.map v.conv
    let memo := joinMemo xs vs
    let body : JoinM (Array Expr × Expr × Expr) := do
      -- (the atoms first: their values name the variables)
      let ats ← (Array.range v0.ats.size).mapM fun i => joinArgs vs outer (rows.map (·[i]!)) true
      let c ← joinTerm vs outer (vs.map (·.c))
      let Q ← joinTerm vs outer (vs.map (·.Q))
      return (ats, c, Q)
    let (((ats, c, Q), derived), st) ← (return (← body, ← joinDerived vs outer) : JoinM _).run { lctx := outer, memo }
    let written (e : Expr) : Expr := derived.foldl (fun e (y, t) => e.replaceFVar y t) e
    let (ats, c, Q) := (ats.map written, written c, written Q)
    let target := mkT v0.B v0.α (sepOf ats) c Q
    if hasFVarOutside st.lctx target then throwError "a local of one path is left in{indentExpr target}"
    let ys := st.vars.map (·.decl.toExpr)
    -- the values of the variables in each path, in the path's own language
    -- (a proof there from an outer fact is one from the path's own)
    let ownFacts ← vs.mapM (·.ownFacts outer xs)
    let own (i : Nat) (e : Expr) : Expr :=
      let (hs, pfs) := ownFacts[i]!
      e.replaceFVars (xs ++ hs) (vs[i]!.vals ++ pfs)
    let yvals := vs.mapIdx fun i _ => st.vars.map fun y => own i y.vals[i]!
    let atPath (i : Nat) (e : Expr) : Expr := own i (e.replaceFVars ys (st.vars.map (·.vals[i]!)))
    -- the facts of one path that hold in all: its own, and those of the context about a value that became
    -- a variable; by a hypothesis of the same statement, or by arithmetic
    let mut facts : Array (Expr × Array Expr) := #[]
    let mut tried : Array Expr := #[]
    let probes ← IO.mkRef 0
    for (v, i) in if stated then #[] else vs.zipIdx do
      let sub := st.vars.filterMap fun y => if y.isProof then none else some (y.vals[i]!, y.decl.toExpr)
      let about (e : Expr) (sub : Array (Expr × Expr)) := e.replace fun e => (sub.find? (·.1 == e)).map (·.2)
      let mut cands := #[]
      for d in v.locals do
        if isJoinHyp d.type then continue
        if ← withLCtx v.lctx v.insts (isProp d.type) then cands := cands.push (about d.type sub)
      let locals := sub.filter (·.1.isFVar)
      for d in outer do
        if d.isImplementationDetail || isJoinHyp d.type || !locals.any (d.type.containsFVar ·.1.fvarId!) then continue
        if ← withLCtx outer insts (isProp d.type) then cands := cands.push (about d.type locals)
      for ψ in cands do
        if hasFVarOutside st.lctx ψ || tried.contains ψ || outer.any (·.type == ψ) then continue
        tried := tried.push ψ
        let mut pfs := #[]
        for (w, j) in vs.zipIdx do
          let ψj := atPath j ψ
          let some pf ← w.path.goal.withContext do
              if let some h := (← getLCtx).findDecl? fun h => if h.type == ψj then some h.toExpr else none then
                return some h
              unless ← isArithProp ψj do return none
              if (← probes.get) ≥ maxJoinProbes then return none
              probes.modify (· + 1)
              let m ← mkFreshExprMVar ψj
              if ← arith m.mvarId! (quick := true) then return some (← instantiateMVars m) else return none
            | break
          pfs := pfs.push pf
        if pfs.size == vs.size then facts := facts.push (ψ, pfs)
    let mut forgets := false
    for (v, i) in if stated then #[] else vs.zipIdx do
      let named := st.vars.foldl (init := {}) fun s y => if y.isProof then s else Lean.collectFVars s y.vals[i]!
      let own := named.fvarIds.filter fun f => v.locals.any (·.fvarId == f)
      -- (by its type: a path may have one fact twice)
      let kept := v.locals.filter fun d => facts.any (·.2[i]! == d.toExpr)
      for d in v.locals do
        if own.any (d.type.containsFVar ·) && !kept.any (·.type == d.type) then
          if ← withLCtx v.lctx v.insts (isArithProp d.type) then forgets := true
    -- what each path knows
    let mut cases := #[]
    let mut wits := #[]
    let mut trivial := true
    let mut void := false
    for (v, i) in vs.zipIdx do
      let lctx := st.vars.foldl (fun l y => l.mkLocalDecl y.decl.fvarId y.decl.userName y.decl.type) v.lctx
      let (D, ws, n, eqs) ← withLCtx lctx v.insts do
        let mut eqs := #[]
        for y in st.vars do unless y.isProof do eqs := eqs.push (← mkEq y.decl.toExpr y.vals[i]!)
        for (x, a) in xs.zip xvals[i]! do unless x == a do eqs := eqs.push (← mkEq x a)
        let mut b := if eqs.isEmpty then mkConst ``True else eqs.pop.foldr mkAnd eqs.back!
        let mut ws := []
        let mut n := 0
        for d in v.locals.reverse do
          if ← isProp d.type then
            if outer.any fun o => o.type == d.type then continue
            n := n + 1
          else unless b.containsFVar d.fvarId do continue
          b ← mkExistsLocal d b
          ws := d.toExpr :: ws
        return (b, ws, n, eqs.size)
      if hasFVarOutside st.lctx D then throwError "a local of one path is left in{indentExpr D}"
      if n + eqs == 0 then void := true
      if n > 1 || eqs > 0 then trivial := false
      cases := cases.push D
      wits := wits.push ws
    let known? := if stated || void || trivial then none else
      some (mkApp (mkConst ``Paths) (cases.pop.foldr (mkApp2 (mkConst ``Or) · ·) cases.back!))
    -- the statement, and each path's instance of it
    let mut stmt := target
    if let some k := known? then stmt := .forallE `hpaths k stmt .default
    for (ψ, _) in facts.reverse do stmt := .forallE `h ψ stmt .default
    stmt ← withLCtx st.lctx insts (mkForallFVars ys stmt)
    -- the outer facts that proofs in the statement use: each path states it at its own values of `xs`, so
    -- it takes them there as arguments
    let mut named := Lean.collectFVars {} stmt
    let mut used := #[]
    for d in outer.decls.toArray.reverse.reduceOption do
      if d.isImplementationDetail || xs.contains d.toExpr || !named.fvarSet.contains d.fvarId then continue
      used := used.push d.toExpr
      named := Lean.collectFVars named (← instantiateMVars d.type)
    used := used.reverse
    let general ← withLCtx outer insts (mkForallFVars used stmt)
    let mut paths := #[]
    for (v, i) in vs.zipIdx do
      let some r ← v.path.goal.withContext do
          let mut args := used.map (own i) ++ yvals[i]! ++ facts.map (·.2[i]!)
          if args.any (hasFVarOutside (← getLCtx)) then
            throwError "path {i} does not have a fact that a proof in the statement uses"
          let mut ty ← instantiateForall (general.replaceFVars xs v.vals) args
          if known?.isSome then
            let .forallE _ dom b _ := ty | return none
            let h ← proveCase dom.appArg! i (vs.size - 1) wits[i]!
            args := args.push (mkApp2 (mkConst ``Paths.mk) dom.appArg! h)
            ty := b.instantiate1 args.back!
          let P' := ty.getArg! 2
          let want ← instantiateMVars (← v.path.goal.getType)
          unless ← withReducibleAndInstances (withNewMCtxDepth (isDefEq ty
              (mkAppN want.getAppFn (want.getAppArgs.set! 2 P')))) do
            throwError "the goal of path {i} is not an instance of{indentExpr stmt}"
          return some (v, args, P', ← acEq v.P P')
        | throwError "the statement has no premise for what the paths know"
      paths := paths.push r
    let opened := if known?.isNone then #[] else outer.decls.toArray.reduceOption.filterMap fun d =>
      if d.type.isAppOfArity ``Paths 1 && paths.all fun (v, _) =>
          !v.has.contains d.fvarId && v.locals.all (·.type != d.type)
        then some d.fvarId else none
    return some { stmt, general, used := used.size, opened, forgets, paths, binders := ys.size + facts.size + (if known?.isSome then 1 else 0) }
  catch ex =>
    s.restore
    trace[fsym.join] "join: {ex.toMessageData}"
    return none
where
  /-- The case `i` of the `k + 1` cases of a disjunction nested to the right. -/
  proveCase (φ : Expr) (i k : Nat) (ws : List Expr) : MetaM Expr := do
    let (a, b) := (φ.appFn!.appArg!, φ.appArg!)
    match i, k with
    | _, 0 => provePathCase φ ws
    | 0, _ => mkApp3 (mkConst ``Or.inl) a b <$> provePathCase a ws
    | i + 1, k + 1 => mkApp3 (mkConst ``Or.inr) a b <$> proveCase b i k ws

/-- Two paths have one program and one post up to values, in one logic and with one type of results. -/
def sameRest (outer : LocalContext) (xs : Array Expr) (v w : PathView) : MetaM Bool := do
  unless v.B == w.B && v.α == w.α do return false
  let same : JoinM Unit := do
    discard <| joinTerm #[v, w] outer #[v.c, w.c]
    discard <| joinTerm #[v, w] outer #[v.Q, w.Q]
  try discard <| same.run { lctx := outer, memo := joinMemo xs #[v, w] }; return true
  catch ex => trace[fsym.join] "join: the programs of two paths differ: {ex.toMessageData}"; return false

/-- The paths in groups that may join: the same program and post up to values, atoms that match
(`matchAtoms`), the same place in a recursive group. The paths of one group are in their order. -/
def joinGroups (outer : LocalContext) (xs : Array Expr) (vs : Array PathView) : MetaM (Array (Array PathView)) := do
  let mut groups : Array (Array PathView) := #[]
  for v in vs do
    let mut found := none
    for (g, i) in groups.zipIdx do
      let w := g[0]!
      unless w.path.boundary.map (fun b => (b.members, b.entered)) ==
        v.path.boundary.map (fun b => (b.members, b.entered)) do continue
      if (← matchAtoms outer w v).isNone then continue
      if ← sameRest outer xs w v then found := some i; break
    groups := match found with
      | some i => groups.modify i (·.push v)
      | none => groups.push #[v]
  return groups

/-- The atom `a` with a new unknown for each value that a function gives of the unknowns `us` (the size of an
array), and those values with their unknowns: the planner reads a size off another atom only where it stands alone. -/
partial def nameValues (us : Array Expr) (a : Expr) (named : Array (Expr × Expr)) : MetaM (Expr × Array (Expr × Expr)) := do
  let mut named := named
  let mut args := a.getAppArgs
  for x in args, i in [0:args.size] do
    unless (x.findMVar? fun m => us.contains (.mvar m)).isSome && !x.isMVar do continue
    let ty ← instantiateMVars (← inferType x)
    -- (an address, a function and an assertion stay as they are)
    if ty.isConstOf ``Zig.Ptr || ty.isConstOf ``Zig.BlockId then continue
    if ← pure (a.isAppOfArity ``Zig.FAssn.up 1) <||> isDataCtorApp x then
      let (x', named') ← nameValues us x named
      args := args.set! i x'; named := named'
      continue
    unless ← isDataType ty do continue
    if let some (_, n) := named.find? (·.1 == x) then args := args.set! i n; continue
    let n ← mkFreshExprMVar ty
    args := args.set! i n; named := named.push (x, n)
  return (mkAppN a.getAppFn args, named)

/-- **The path `p` in the form of the state `P₀` where the paths begin**: a path that opened an atom, or that a
call left with a region in pieces, has no atom for another path's, but it often still owns what `P₀` says at
values of its own (a node of another size). The data locals of the atoms that changed become unknowns, not
the addresses nor the locals `fixed`, and the planner proves the update from the path's state, as it does for
a rule's precondition. `none` where it leaves a goal. -/
def refold? (Φ : MVarId) (outer : LocalContext) (insts : LocalInstances) (xs : Array Expr) (P₀ : Expr)
    (fixed : Array Expr) (p : JoinPath) : TacticM (Option JoinPath) := p.goal.withContext do
  let (goal, B, α, P, c, Q) ← view p.goal
  let some (_, vals) ← joinRest? Φ | return none
  let ats := atoms (← instantiateMVars P)
  let changed := (atoms P₀).filter fun a => !ats.contains (a.replaceFVars xs vals)
  if changed.isEmpty then return some p
  -- (a proof that the state names is about the values as they were)
  for f in (Lean.collectFVars {} P₀).fvarIds do
    -- (the path's context may not have the local: a split replaced it)
    if ← withLCtx outer insts do isProp (← f.getType) then
      trace[fsym.join] "refold: the state where the paths begin names a proof"
      return none
  let mut us := vals
  let mut open' := #[]
  for (x, i) in xs.zipIdx do
    if fixed.contains x || !changed.any (·.containsFVar x.fvarId!) then continue
    let ty ← withLCtx outer insts (inferType x)
    if ty.isConstOf ``Zig.Ptr || ty.isConstOf ``Zig.BlockId then continue
    unless ← withLCtx outer insts (isDataType ty) do continue
    let u ← mkFreshExprMVar ((← instantiateMVars ty).replaceFVars xs us)
    us := us.set! i u
    open' := open'.push u
  if open'.isEmpty then
    trace[fsym.join] "refold: no value of the state where the paths begin is free"
    return none
  let P' := P₀.replaceFVars xs us
  let mut named := #[]
  let mut ats' := #[]
  for a in atoms P' do
    let (a', named') ← nameValues open' a named
    ats' := ats'.push a'; named := named'
  let fact (v n : Expr) : MetaM Expr := return mkApp (mkConst ``Zig.FAssn.lift) (← mkEq v n)
  let mut want := sepOf ats'
  for (v, n) in named.reverse do want := mkSep (← fact v n) want
  -- (`F n` for `F v`, one value after the other)
  let mut steps := #[]
  let mut rest := want
  for (v, n) in named do
    rest := rest.appArg!
    let F ← withLocalDeclD `n (← inferType n) fun y => do
      mkLambdaFVars #[y] (rest.replace fun e => if e == n then some y else none)
    steps := steps.push (v, n, F)
    rest := F.beta #[v]
  let h ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``EUpd #[P, want])
  let left ← closeViewed h.mvarId!
  let P' ← instantiateMVars P'
  unless left.isEmpty && !P'.hasExprMVar do
    trace[fsym.join] "a path without the form of the start: {← left.mapM fun m => do instantiateMVars (← m.getType)}"
    return none
  let mut pf ← instantiateMVars h
  for (v, n, F) in steps do
    pf ← mkAppOptM ``eupd_at #[none, none, ← instantiateMVars v, ← instantiateMVars n, ← instantiateMVars F, pf]
  -- (the state's order of its atoms)
  let e ← acEq (← instantiateMVars rest) P'
  let ty := mkT B α P' c Q
  let g ← mkFreshExprSyntheticOpaqueMVar ty
  let upd ← mkAppM ``EUpd.trans #[pf, ← mkAppM ``atom_eq #[e]]
  goal.assign (← mkAppOptM (B.nm ``pre_eupd) #[B.L, none, P, P', Q, c, upd, g])
  return some { p with goal := g.mvarId!, type := ty }

/-- The paths `ps` in groups that may join (`joinGroups`), those without a partner in the form of the state
where the paths begin (`refold?`) if that joins more of them. The first path that has no such form ends the
attempt: a plan that fails costs as much as a step, and the paths of one command often fail alike. -/
def refoldGroups (Φ : MVarId) (outer : LocalContext) (insts : LocalInstances) (xs : Array Expr) (P₀ : Expr)
    (ps : Array JoinPath) : TacticM (Array (Array PathView)) := do
  let views (ps : Array JoinPath) : TacticM (Array PathView) := ps.filterMapM fun p => pathView? Φ outer xs p
  let vs ← views ps
  unless vs.size == ps.size do return #[]
  let groups ← joinGroups outer xs vs
  -- (one program and one post up to values, but other atoms)
  let mut apart := #[]
  for (g, i) in groups.zipIdx do
    if ← groups.zipIdx.anyM fun (h, j) => if i == j then pure false else sameRest outer xs g[0]! h[0]! then apart := apart.push i
  if apart.isEmpty then return groups
  -- the locals that give an address (a node, whose first field is its pointer): as they are first, then as unknowns
  let keys : Array Expr ← (atoms P₀).filterMapM fun a => atomKey? outer insts a
  let named := xs.filter fun x => keys.any (·.containsFVar x.fvarId!)
  let s ← saveState
  let cs ← caches
  let restore ← cs.saveWalk
  let plans ← cs.plans.get
  let splits ← cs.splits.get
  let wanted ← cs.wanted.get
  let mut failed := false
  let mut ps' := #[]
  for (g, i) in groups.zipIdx do
    for v in g do
      let p := v.path
      if failed || !apart.contains i then ps' := ps'.push p; continue
      let mut p' := p
      failed := true
      for fixed in if named.isEmpty then #[#[]] else #[named, #[]] do
        let s1 ← saveState
        -- (each path was left with substitutions of its own)
        cs.substs.set p.substs
        if let some q ← (try refold? Φ outer insts xs P₀ fixed p catch ex => do
            trace[fsym.join] "refold: {ex.toMessageData}"; pure none) then
          p' := q; failed := false; break
        -- (with the caches: they may hold proofs of the attempt that is undone)
        s1.restore; restore
      ps' := ps'.push p'
  restore; cs.plans.set plans; cs.splits.set splits; cs.wanted.set wanted
  let vs' ← views ps'
  if vs'.size == ps.size then
    let groups' ← joinGroups outer xs vs'
    if groups'.size < groups.size then
      trace[fsym.join] "paths in the form of the start: {groups.size} groups, now {groups'.size}"
      return groups'
  s.restore; restore
  return groups

/-- The goal `g` in each case of what joined paths know, the hypothesis `h : Paths …`, split into the
facts; the cases that the context refutes are closed. -/
partial def openPaths (g : MVarId) (h : FVarId) : TacticM (List MVarId) := do
  let #[s] ← g.cases h | throwError "fsym: Paths"
  let rec go (g : MVarId) (h : FVarId) : TacticM (List MVarId) := g.withContext do
    if (← instantiateMVars (← h.getType)).isAppOfArity ``Or 2 then
      let #[a, b] ← g.cases h | throwError "fsym: Paths"
      return (← go a.mvarId a.fields[0]!.fvarId!) ++ (← go b.mvarId b.fields[0]!.fvarId!)
    let substs ← (← caches).substs.get
    let g ← destruct g h
    if ← refute g then return []
    (← caches).branchSubsts.modify (·.insert g (← (← caches).substs.get))
    (← caches).substs.set substs
    return [g]
  go s.mvarId s.fields[0]!.fvarId!

/-- The hypotheses on what joined paths know, the newest first; with `near`, those that share a
variable with it. -/
def pathHyps (near : Option Expr := none) : MetaM (Array FVarId) := do
  let mut out := #[]
  for d in (← getLCtx).decls.toArray.reverse do
    let some d := d | continue
    unless d.type.isAppOfArity ``Paths 1 do continue
    if let some e := near then
      let fs := (Lean.collectFVars {} e).fvarIds
      let ty ← instantiateMVars d.type
      unless e.isConstOf ``False || fs.any (ty.containsFVar ·) do continue
    out := out.push d.fvarId
  return out

/-- The goal `g` of a branch, whose fact may refute cases of the hypotheses `hs` on what joined paths
know (`pathHyps` before the split): where one case is left, its facts are the goal's. `none` if none is
left (the branch cannot happen). -/
def prunePaths (g : MVarId) (hs : Array FVarId) : TacticM (Option MVarId) := do
  let cs ← caches
  let mut g := g
  for h in hs do
    let some h ← liveFVar? g h | continue
    let s ← saveState
    let substs ← cs.substs.get
    match ← openPaths g h with
    | [] => return none
    | [g'] =>
      cs.substs.set (((← cs.branchSubsts.get).get? g').getD substs)
      g := g'
    | _ => s.restore; cs.substs.set substs
  return some g

/-- `openPaths`, with what each case decides of the other hypotheses `Paths` (`prunePaths`): the step
is tried once with all of it, not once per hypothesis that has one case left. -/
def openPathsPruned (g : MVarId) (h : FVarId) : TacticM (List MVarId) := do
  let cs ← caches
  let substs ← cs.substs.get
  let gs ← openPaths g h
  let mut out := []
  for g in gs do
    cs.substs.set (((← cs.branchSubsts.get).get? g).getD substs)
    if let some g ← prunePaths g (← g.withContext pathHyps) then
      cs.branchSubsts.modify (·.insert g (← cs.substs.get))
      out := out.concat g
  cs.substs.set substs
  return out

/-- **A side goal by the cases of what the joined paths know**: proved in each case of the hypotheses
`Paths` that name its variables, by the facts. The hypotheses are opened one inside another, the newest
first (at most `depth`): a case has the facts of all of them, so none is tried alone. The solver runs in
full (`quick`: as a probe) only where no hypothesis is left, on the way there as a probe: a full run that
fails costs more than the proofs of the cases. The walk is not split. -/
partial def byPaths (m : MVarId) (quick := false) (depth : Nat := 4) : TacticM Bool := do
  if (← m.withContext do pathHyps (some (← instantiateMVars (← m.getType)))).isEmpty then return false
  let s ← saveState
  let cs ← caches
  let substs ← cs.substs.get
  -- (without the rests of the joins, `JoinRest ?φ`: `?φ` is stated once the paths have ended, with the terms
  -- of the walk, which may name this goal's proof (the bound of a read `xs[i]'h`). A case split carries the
  -- hypotheses into the proof: it would contain itself)
  let rests := (← m.getDecl).lctx.decls.toArray.filterMap fun d? =>
    d?.bind fun d => if d.type.isAppOfArity ``JoinRest 1 then some d.fvarId else none
  let ok ← try go (← m.tryClearMany rests) depth
    catch ex => trace[fsym.join] "paths: {ex.toMessageData}"; pure false
  cs.substs.set substs
  unless ok do s.restore
  return ok
where
  go (m : MVarId) (depth : Nat) : TacticM Bool := m.withContext do
    let t ← instantiateMVars (← m.getType)
    if t.hasExprMVar then return false
    let hs ← if depth == 0 then pure #[] else pathHyps (some t)
    let some h := hs[0]? | return ← arith m (quick := quick)
    (← openPaths m h).allM fun m => do
      if ← arith m (quick := true) then return true
      go m (depth - 1)

/-- The goal `m` that `byPaths` proved, as a fact and its proof. -/
def pathFact? (m : MVarId) : MetaM (Option (Expr × Expr)) := do
  let (φ, pf) := (← instantiateMVars (← m.getType), ← instantiateMVars (.mvar m))
  return if φ.hasExprMVar || pf.hasExprMVar then none else some (φ, pf)

/-- A disequality `¬x = y` or `x ≠ y` of terms, not of truth values: `omega` splits on it (`diseq?`). -/
def isDisequality (φ : Expr) : Bool :=
  match if φ.isAppOfArity ``Not 1 then φ.appArg!.eq? else φ.ne? with
  | some (T, _, _) => !T.isConstOf ``Bool
  | none => false

/-- Those of `facts` that `g` gains as hypotheses (`assertFacts`): not one it has, none if one names other locals.
Not a disequality either: every later search would split on it. A `switch` decides one for each case that is not
taken, so a chain of `n` tests of one value would carry up to `n` of them, each paid again by every test after it. -/
def newFacts (g : MVarId) (facts : Array (Expr × Expr)) : MetaM (Array (Expr × Expr)) := g.withContext do
  if facts.isEmpty then return #[]
  let lctx ← getLCtx
  if facts.any fun (φ, pf) => hasFVarOutside lctx φ || hasFVarOutside lctx pf then return #[]
  let mut seen : Std.HashSet Expr := {}
  for d in lctx do seen := seen.insert (← instantiateMVars d.type)
  let mut out := #[]
  for (φ, pf) in facts do
    unless seen.contains φ || isDisequality φ do
      seen := seen.insert φ
      out := out.push (φ, pf)
  return out

/-- `g` with `facts` (`newFacts`) as hypotheses. A fact that the walk proved by the cases of joined paths (`byPaths`)
is stated once: its proof has the cases in it, and the terms after it would repeat it (the bound in each read
`xs[m]'h`, in every fact about that item), while the next steps ask for it again (`m < xs.length` after `m < n`). -/
def assertFacts (g : MVarId) (facts : Array (Expr × Expr)) : MetaM MVarId :=
  facts.foldlM (init := g) fun g (φ, pf) => return (← (← g.assert `hpath φ pf).intro1P).2

mutual
/-- An indirect call `callIndirect f ((p, y) :: arms) d` that no rule covers: `y` if the facts
show `f = p`, else both cases (`C.callIndirect_pos`/`_neg`); no arm left is the last arm `d`:
`throw .illegal` (closed: must be unreachable) or the environment's call (open, by its
contract). -/
partial def indirectWalk (g : MVarId) (L : Bk) (α P c Q x : Expr) (user : Array Expr)
    (extra : Array Syntax) (fuel : Nat) : TacticM (List MVarId) := g.withContext do
  let a := x.getAppArgs
  let (β, fp, arms, d) := (a[0]!, a[2]!, a[3]!, a[4]!)
  -- (`x` rewritten by `e : x = x'`)
  let byEq (g : MVarId) (e : Expr) (x'? : Option Expr := none) : MetaM MVarId := do
    let x' ← match x'? with
      | some x' => pure x'
      | none => (·.appArg!) <$> inferType e
    rewriteCmd g L α P Q c x { expr := x', proof? := some e }
  if arms.isAppOfArity ``List.nil 1 then
    let e ← mkAppOptM ``C.callIndirect_nil #[L.tgt, β, fp, d]
    return ← walk (← byEq g e) user extra (fuel - 1)
  unless arms.isAppOfArity ``List.cons 3 do
    return ← Report.leave g [g] "indirect_targets_not_literal" "program" (some x)
  let hd := arms.getArg! 1
  let rest := arms.getArg! 2
  let (p, y) := (hd.getArg! 2, hd.getArg! 3)
  if let some h ← proveEq fp p then
    let e ← mkAppOptM ``C.callIndirect_pos #[L.tgt, β, fp, p, y, d, rest, h]
    return ← walk (← byEq g e y) user extra (fuel - 1)
  let eqT ← mkEq fp p
  -- `f ≠ p` (a pointer literal of another function, or by the facts)
  let hn ← mkFreshExprMVar (mkNot eqT)
  if ← arith hn.mvarId! (quick := true) <||> closeWith hn.mvarId! (← `(tactic| decide)) then
    let e ← mkAppOptM ``C.callIndirect_neg #[L.tgt, β, fp, p, y, d, rest, ← instantiateMVars hn]
    return ← walk (← byEq g e) user extra (fuel - 1)
  let (sp, sn) ← g.byCases eqT `hf
  let gp ← sp.mvarId.withContext do
    let e ← mkAppOptM ``C.callIndirect_pos #[L.tgt, β, fp, p, y, d, rest, Expr.fvar sp.fvarId]
    byEq sp.mvarId e y
  let gn ← sn.mvarId.withContext do
    let e ← mkAppOptM ``C.callIndirect_neg #[L.tgt, β, fp, p, y, d, rest, Expr.fvar sn.fvarId]
    byEq sn.mvarId e
  let [gp, gn] ← joinPosts Q [gp, gn] | throwError "fsym: join"
  let gp ← destruct gp sp.fvarId
  return (← walk gp user extra (fuel - 1)) ++ (← walk gn user extra (fuel - 1))

/-- Split on a variable of an inductive type and walk each case. -/
partial def casesWalk (g : MVarId) (d : Expr) (user : Array Expr := #[]) (extra : Array Syntax := #[])
    (fuel : Nat := 0) : TacticM (List MVarId) := do
  let (g, _, _, _, _, Q) ← g.withContext (view g)
  casesThen g d (walk · user extra (fuel - 1)) (join := some Q)

/-- `casesWalk` for a split that is kept only where it closes the goal: after the first case that leaves
goals the other cases are not walked. -/
partial def closingCases (g : MVarId) (d : Expr) (user : Array Expr) (extra : Array Syntax) (fuel : Nat) :
    TacticM (List MVarId) := do
  let (g, _, _, _, _, Q) ← g.withContext (view g)
  let closing ← IO.mkRef true
  casesThen g d (join := some Q) fun g => do
    unless ← closing.get do return [g]
    let left ← walk g user extra (fuel - 1)
    closing.set left.isEmpty
    return left

/-- Split on a variable of an inductive type, re-split the facts about it, and go on with
`next` in each case (`join`: the post of a walk, joined over the cases if it infers it,
`joinPosts`). -/
partial def casesThen (g : MVarId) (d : Expr) (next : MVarId → TacticM (List MVarId))
    (join : Option Expr := none) : TacticM (List MVarId) := do
  let known ← g.withContext (pathHyps (some d))
  let branches ← g.cases d.fvarId!
  let gs := (branches.map (·.mvarId)).toList
  let gs ← match join with
    | some Q => joinPosts Q gs
    | none => pure gs
  let mut out := []
  let ref := (← caches).recBoundary
  let previous ← ref.get
  let restoreArith ← (← caches).saveArith previous.isSome
  for (branch, g0) in branches.toList.zip gs do
    restoreArith
    ref.set (previous.map fun b => { b with invocation := branch.subst.apply b.invocation })
    try
      let mut g' := g0
      for decl in (← g'.withContext getLCtx) do
        unless decl.isImplementationDetail do
          if let some f ← liveFVar? g' decl.fvarId then
            g' ← destruct g' f <|> pure g'
      if let some k ← prunePaths g' (known.filterMap fun h => (branch.subst.get h).fvarId?) then
        out := out ++ (← next k)
    finally
      ref.set previous
      restoreArith
  return out

/-- **The walk of a command with several paths, whose rest is walked once** (§Joins of paths). `split`
walks the paths of the goal it is given, `g` with the continuation marked. The paths that reach the
mark are joined by groups (`joinGroups`, `joinGoal?`); one that joins no other goes on alone. No join
where the rest does not split again: walking it per path costs less than the join. The outermost rest that
splits is marked first, then the ones inside it: paths that leave blocks in blocks at several places end
apart in the inner one and still join at the outer end, unless they know more of their values than the joined
state would (`JoinGoal.forgets`). -/
partial def joinWalk (g : MVarId) (user : Array Expr) (extra : Array Syntax)
    (split : MVarId → TacticM (List MVarId)) : TacticM (List MVarId) := g.withContext do
  let (g, B, α, P, c, Q) ← view g
  let env ← getEnv
  -- (a rest that is marked, and what is around it, wait for a join in progress)
  let conts := (joinConts env c).takeWhile (!·.1.isAppOf ``atJoin)
  if ← pure conts.isEmpty <||> isUnknownPost Q then return ← split g
  let ends := (conts.map fun (f, _) => splitsWalk env f).takeWhile (· != some false)
  let some i := (List.range ends.size).reverse.find? (ends[·]! == some true) | return ← split g
  let (f, mark) := conts[i]!
  let cs ← caches
  -- the outer data locals, whose values each path keeps in its `JoinRest`
  let mut xs := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if d.isLet then return ← split g
    unless ← isProp d.type do xs := xs.push d.toExpr
  let ty ← mkForallFVars xs (mkSort .zero)
  if ty.hasFVar then return ← split g
  let Φ ← mkFreshExprMVarAt {} #[] ty .syntheticOpaque `join
  let id ← cs.joinCount.modifyGet fun n => (n, n + 1)
  let ty ← inferType f
  let f' := mkApp3 (mkConst ``atJoin [← getDecLevel ty]) ty (mkRawNatLit id) f
  let g ← g.replaceTargetDefEq (mkT B α P (mark f') Q)
  let outer ← getLCtx
  let insts ← getLocalInstances
  let common ← mkFreshExprSyntheticOpaqueMVar (mkApp (mkConst ``JoinRest) (mkAppN (.mvar Φ.mvarId!) xs))
  let (_, g) ← (← g.assert `hrest (← common.mvarId!.getType) common).intro1P
  let depth := (← cs.joins.get).size
  let substs ← cs.substs.get
  let shown ← cs.joinCount.modifyGet fun n => (n, n + 1)
  cs.joins.modify (·.push { id, shown })
  let (left, paths) ← try
      let left ← if i == 0 then split g else joinWalk g user extra split
      pure (left, ((← cs.joins.get)[depth]?.map (·.paths)).getD #[])
    -- (only this frame: a path may have come to wait at a join around this one)
    finally cs.joins.modify (·.extract 0 depth)
  let paths ← JoinPath.live paths
  let left ← left.mapM fun g => do unmarkGoal g
  -- the joined goals, each a conjunct of what `JoinRest` holds
  let mut todo : Array (MVarId × JoinPath) := #[]
  let mut stmts : Array (Expr × Expr) := #[]
  let mut joined : Array (JoinGoal × Nat) := #[]
  let groups ← if paths.size < 2 && !paths.any (·.stated) then pure #[] else refoldGroups Φ.mvarId! outer insts xs P paths
  -- a path that goes on alone: this join states nothing for it
  let alone (p : JoinPath) : TacticM (MVarId × JoinPath) := p.goal.withContext do
    let some (rest, _) ← joinRest? Φ.mvarId! | return (p.goal, p)
    return (← p.goal.tryClear rest, p)
  for group in groups do
    let stated := group.all (·.path.stated)
    if stated || group.size ≥ 2 then
      if stated || splitsWalk (← getEnv) group[0]!.c == some true then
        let J? ← joinGoal? outer insts xs group stated
        if i > 0 && J?.any (·.forgets) then
          trace[fsym.join] "join {id}: {group.size} paths know more of their values than their common state"
        else if let some J := J? then
          let k ← withLCtx outer insts (mkFreshExprSyntheticOpaqueMVar J.stmt)
          let (_, k') ← k.mvarId!.introNP J.binders
          let k' ← k'.tryClearMany J.opened
          trace[fsym.join] "join {id}: {group.size} paths of {paths.size} at {(← IO.getNumHeartbeats) / 1000}{indentD (← ppGoal k')}"
          joined := joined.push (J, stmts.size)
          stmts := stmts.push (J.general, J.generalize k)
          let p := group[0]!.path
          todo := todo.push (k', { p with substs, fuel := group.foldl (init := p.fuel) fun n v => Nat.min n v.path.fuel })
          continue
        else trace[fsym.join] "join {id}: {group.size} paths have no common state"
    for v in group do todo := todo.push (← alone v.path)
  if groups.isEmpty then todo ← paths.mapM alone
  if paths.size ≥ 2 then
    trace[fsym.join] "join {id}: {paths.size} paths, walks: {todo.size}"
  -- `Φ xs := S₁ ∧ … ∧ True`, and its proof
  let tru := mkConst ``True
  let φ := stmts.foldr (fun (S, _) r => mkAnd S r) tru
  Φ.mvarId!.assign (← withLCtx outer insts (mkLambdaFVars xs φ))
  let (_, pf) := stmts.foldr (fun (S, k) (r, h) =>
    (mkAnd S r, mkApp4 (mkConst ``And.intro) S r k h)) (tru, mkConst ``True.intro)
  common.mvarId!.assign (mkApp2 (mkConst ``JoinRest.mk) φ pf)
  for (J, n) in joined do
    for (v, args, P', e) in J.paths do
      v.path.goal.withContext do
        let own (e : Expr) := e.replaceFVars xs v.vals
        let mut ψ := own φ
        let mut h := mkApp2 (mkConst ``JoinRest.out) ψ (.fvar v.rest)
        for _ in [0:n] do
          h := mkApp3 (mkConst ``And.right) (ψ.appFn!.appArg!) ψ.appArg! h
          ψ := ψ.appArg!
        h := mkApp3 (mkConst ``And.left) (ψ.appFn!.appArg!) ψ.appArg! h
        let (_, B, α, P, c, Q) ← view v.path.goal
        v.path.goal.assign (← mkAppOptM (B.nm ``pre_eq) #[B.L, α, P, P', Q, c, e, mkAppN h args])
  let ref := cs.recBoundary
  let boundary ← ref.get
  let mut out := left
  for (g, p) in todo do
    cs.substs.set p.substs
    ref.set p.boundary
    let gs ← try walk g user extra p.fuel finally ref.set boundary
    let m ← cs.substs.get
    cs.branchSubsts.modify fun b => gs.foldl (·.insertIfNew · m) b
    out := out ++ gs
  return out

/-- The join whose mark for the paths that have shown their state (`JoinFrame.shown`) is at the head of `g`'s program. -/
partial def waitsAt (g : MVarId) : TacticM (Option Nat) := do
  let joins ← (← caches).joins.get
  if joins.isEmpty then return none
  g.withContext do
  let (_, _, _, _, c, _) ← view g
  return (headMark? c).bind fun (id, _, _) => joins.findIdx? (·.shown == id)

/-- The walk of a goal: its steps (`walkCore`) one after the other, until a step gives no next one. A loop,
so that the native stack does not grow with the length of the program: only a split nests a walk. -/
partial def walk (g : MVarId) (user : Array Expr) (extra : Array Syntax) (fuel : Nat) :
    TacticM (List MVarId) := do
  let ref := (← caches).recBoundary
  let previous ← ref.get
  let bodyRef := (← caches).loopBody
  let previousBody ← bodyRef.get
  let restoreArith ← (← caches).saveArith previous.isSome
  let onward ← IO.mkRef (some (g, fuel))
  let mut left := []
  try
    repeat
      let some (g, fuel) ← onward.swap none | break
      left := left ++ (← walkCore g user extra fuel onward)
    return left
  finally
    ref.set previous
    bodyRef.set previousBody
    restoreArith

/-- One step inside the current traversal path: the goals it leaves, and in `onward` the goal that the path
goes on with, if any, with its fuel (`stepBudget` where the step made the program shorter). The wrapper
above restores the entry position for a sibling branch and restores the recursive phase after a
speculative retry. -/
partial def walkCore (g : MVarId) (user : Array Expr) (extra : Array Syntax) (fuel : Nat)
    (onward : IO.Ref (Option (MVarId × Nat))) : TacticM (List MVarId) := do
  if fuel == 0 then
    Report.stopMessage m!"fsym: out of fuel (step budget exhausted); goal left open"
    return ← Report.leave g [g] "fuel_exhausted" "program"
  trace[fsym] "walk {fuel} at {(← IO.getNumHeartbeats) / 1000}"
  -- a path that has shown the state at its label waits with that state unopened (`joinWalk`)
  if let some i := (← waitsAt g) then
    let (g, L, α, P, c, Q) ← view g
    let some (_, _, c) := headMark? c | throwError "fsym: label"
    let g ← g.replaceTargetDefEq (mkT L α P c Q)
    let cs ← caches
    let path := { goal := g, type := ← g.getType, fuel, substs := ← cs.substs.get, boundary := ← cs.recBoundary.get, stated := true }
    cs.joins.modify (·.modify i fun F => { F with paths := F.paths.push path })
    return []
  -- the path goes on with `g`, the last thing a step does (`ran`: the program is shorter)
  let goOn (g : MVarId) (left : List MVarId := []) (fuel := fuel - 1) : TacticM (List MVarId) := do
    onward.set (some (g, fuel)); return left
  let ran (g : MVarId) (left : List MVarId := []) := goOn g left stepBudget
  if ← stepPost g then return []
  let h0 ← IO.getNumHeartbeats
  let g ← normPre g
  -- an unreachable case: a fact `False` (a precondition's `match` that reduced to `⟪False⟫`
  -- after a split)
  if let some d ← g.withContext do (← getLCtx).findDeclM? fun d => do
      return if !d.isImplementationDetail && (← instantiateMVars d.type).consumeMData.isFalse then
        some d else none then
    g.withContext do g.assign (← mkFalseElim (← g.getType) d.toExpr)
    return []
  let h1 ← IO.getNumHeartbeats
  trace[fsym] "pre done {← g.getType}"
  let g ← simpProg g extra
  trace[fsym.prof] "pre {(h1-h0)/1000} prog {((← IO.getNumHeartbeats)-h1)/1000}"
  trace[fsym] "prog done {(← g.getType)}"
  g.withContext do
  let (g, L, α, P, c, Q) ← view g
  let c := c.consumeMData
  -- the end of a path of a join (`joinWalk`): the path waits for the others at the rest of the
  -- program, unless that only returns or ends a path of the join around it
  let c₀ := c
  if let some (id, _, c) := headMark? c then
    let g ← g.replaceTargetDefEq (mkT L α P c Q)
    let cs ← caches
    let some i := (← cs.joins.get).findIdx? (·.id == id) | return ← walk g user extra (fuel - 1)
    -- (the program as it is: one that the path's values simplified would differ from the other paths')
    if let some (v, s) := markValue? c₀ then
      if let some (S, vs) ← labelState? v s then
        let some F := (← cs.joins.get)[i]? | throwError "fsym: label"
        let (g, rules) ← showState g F.shown S vs
        return ← walk g (rules ++ user) extra (fuel - 1)
    let g ← simpProg g extra
    let (g, _, _, _, r, _) ← view g
    if r.isAppOfArity ``Pure.pure 4 || isThrow r || (headMark? r).isSome then
      return ← walk g user extra (fuel - 1)
    let path := { goal := g, type := ← g.getType, fuel, substs := ← cs.substs.get, boundary := ← cs.recBoundary.get }
    cs.joins.modify (·.modify i fun F => { F with paths := F.paths.push path })
    return []
  -- the branch is unreachable: the goal by `of_false`, whose `False` `close` proves
  let ofFalse (close : MVarId → TacticM Bool) : TacticM Bool := do
    let s ← saveState
    let some (some g') ← observing? (do applyOne? g (← mkAppOptM (L.nm ``of_false) #[L.L]))
      | do s.restore; return false
    if ← close g' then return true
    s.restore; return false
  -- a branch whose context is contradictory (a call's outcome `⟪xs.length < C⟫` under a
  -- hypothesis `¬ xs.length < C`) is unreachable, wherever the walk stops on it: the context
  -- refuted reducibly, else by the arithmetic solver's probe; only a stop pays for it (ledger
  -- #branch-end-hyp-contradiction)
  let unreachable : TacticM Bool := ofFalse fun g' => do
    if ← refute g' then return true
    arith g' (quick := true) <||> byPaths g'
  -- the walk stops at `g` (`Report.leave`, with its message), unless the branch is unreachable
  let stop (reason condition : String) (program : Option Expr) (plans : Array Report.Plan)
      (msg : Option MessageData) : TacticM (List MVarId) := do
    if ← unreachable then return []
    if let some m := msg then Report.stopMessage m
    let g ← unmarkGoal g
    Report.leave g [g] reason condition program (plans := plans)
  if let some boundary ← (← caches).recBoundary.get then
    unless boundary.entered do
      if let some (member, _) ← recMember? (← recCommandHead c) then
        if boundary.members.contains member then
          let some (body, eq) ← recEntryEquation? c boundary.members
            | return ← stop "no_rule" "program" (some c) #[] none
          (← caches).recBoundary.set (some { boundary with entered := true })
          return ← walk (← rewriteCmd g L α P Q c c { expr := body, proof? := some eq }) user
            extra (fuel - 1)
      if recUnknownConditional (← recCommandHead c) then
        -- Constructor-specialized contracts do not license an unreviewed initial ite walk.
        return ← stop "no_rule" "program" (some c) #[] none
      let invocation ← refreshSubsts boundary.invocation
      let lctx ← getLCtx
      unless hasFVarOutside lctx invocation do
        if let some discr ← recDispatch? c invocation then
          -- Split the invocation's tag with the existing dependent cases machinery before
          -- the administrative bind conversion can hide this initial dispatch.
          if discr.isFVar then return ← casesWalk g discr user extra fuel
          if invocation.isFVar then return ← casesWalk g invocation user extra fuel
          if let some (xs, g') ← observing?
              (g.generalize #[{ expr := discr, xName? := `tag, hName? := `htag }]) then
            return ← casesWalk g' (.fvar xs[0]!) user extra fuel
      -- An ordinary prefix is not the entry of a nested group occurrence.
      (← caches).recBoundary.set none
  -- the step again with more facts of the atoms (`addFacts`), if there are any
  let moreFacts : TacticM (Option (List MVarId)) := do
    -- (the items the current command reads first: `itemFacts`)
    let cmd := if c.isAppOfArity ``Bind.bind 6 then c.getArg! 4
      else if c.isAppOfArity ``ite 5 then c.getArg! 1 else c
    if let some g' ← itemFacts g cmd then return some (← walk g' user extra (fuel - 1))
    if let some g' ← addFacts g then return some (← walk g' user extra (fuel - 1))
    (← itemFacts g none).mapM (walk · user extra (fuel - 1))
  -- the step again with the case of a ghost list that the state fixes (`forcedSplit?`): when
  -- neither facts nor views of the folded atoms give the step what it needs
  let fixedCase : TacticM (Option (List MVarId)) := do
    (← forcedSplit? P).mapM (casesWalk g · user extra fuel)
  -- (no case of the joined paths got past the step: `perPath`)
  let casesStuck ← IO.mkRef false
  -- the step again with the views of the atoms that provide what the planner did not find
  -- (`viewStep`); kept only if the walk gets past the step (not stuck at the same program, nor
  -- at the same return)
  -- (its command taken by a rule, not unfolded: the view was for a rule's precondition)
  let viewed (wanted : Array AbstractMVarsResult) : TacticM (Option (List MVarId)) := do
    let s ← saveState
    let restoreArith ← (← caches).saveArith (← (← caches).recBoundary.get).isSome
    -- (the step's failed plans: a view's walk reports its own)
    let plans ← (← caches).plans.get
    let rollback : TacticM Unit := do s.restore; restoreArith; (← caches).plans.set plans
    try
      let some g' ← viewStep g wanted | rollback; return none
      let ref := (← caches).viewProg
      let prev ← ref.get
      let path := match prev with
        | some (c', path) => if c' == c then path else #[]
        | none => #[]
      let state ← viewRetryState P wanted
      if path.any (fun seen => state.same seen) then
        trace[fsym] "view retry: repeated resource/request/fact state"
        rollback
        return none
      ref.set (some (c, path.push state))
      -- (each case of the joined paths tried its views already: `perPath`)
      let casesRef := (← caches).casesProg
      let prevCases ← casesRef.get
      if ← casesStuck.get then casesRef.set (some (unmark c))
      let gs ← try walk g' user extra (fuel - 1) finally ref.set prev; casesRef.set prevCases
      let stuck ← gs.anyM fun m => do
        let t := (← instantiateMVars (← m.getType)).consumeMData
        if c.isAppOfArity ``Pure.pure 4 && t.isAppOfArity ``EUpd 2 then return true
        let some (_, _, _, _, c', _) ← observing? (view m) | return false
        return c' == c
      if stuck then rollback; return none
      return some gs
    catch ex => rollback; throw ex
  -- the step again in each case of what joined paths know, the newest first (`Paths`), where the
  -- joined state is not enough for it; only if a case gets past the step, its command taken by a rule
  -- (as for a view: `viewProg`). The cases join again after the command.
  let perPath : TacticM (Option (List MVarId)) := do
    let some h := (← pathHyps)[0]? | return none
    let cs ← caches
    if (← cs.casesProg.get) == some (unmark c) then return none
    let s ← saveState
    let restore ← cs.saveWalk
    let plans ← cs.plans.get
    let wanted ← cs.wanted.get
    let stuckAll ← IO.mkRef false
    -- (at a return nothing follows: the first case that stays open leaves the claim open, as in `closingCases`)
    let closing := c.isAppOfArity ``Pure.pure 4
    let gs ← joinWalk g user extra fun g => do
      let gs ← openPathsPruned g h
      trace[fsym.join] "the step in {gs.length} cases of the joined paths:{indentExpr (← view g).2.2.2.2.1}"
      let stuck ← IO.mkRef (#[] : Array MVarId)
      let r ← eachBranch gs id fun g => do
        if gs.length ≤ 1 then return ← walk g user extra (fuel - 1)
        if closing && !(← stuck.get).isEmpty then return [g]
        let (g, _, _, _, c, _) ← g.withContext (view g)
        let s ← saveState
        let restore ← cs.saveWalk
        let ref := cs.viewProg
        let prev ← ref.get
        ref.set (some (c, #[]))
        let r ← try walk g user extra (fuel - 1) finally ref.set prev
        let same ← r.anyM fun m => do
          let t := (← instantiateMVars (← m.getType)).consumeMData
          if t.isAppOfArity ``EUpd 2 then return c.isAppOfArity ``Pure.pure 4
          let some (_, _, _, _, c', _) ← observing? (view m) | return false
          return unmark c' == unmark c
        unless same do return r
        s.restore; restore
        stuck.modify (·.push g)
        return [g]
      let stuck ← stuck.get
      if gs.length > 1 && (stuck.size == gs.length || (closing && !stuck.isEmpty)) then
        stuckAll.set true; return r
      -- (a case that is stuck is walked for good only once another one got past the step)
      eachBranch r id fun g => if stuck.contains g then walk g user extra (fuel - 1) else return [g]
    unless ← stuckAll.get do return some gs
    casesStuck.set true
    s.restore; restore
    cs.plans.set plans
    cs.wanted.set wanted
    return none
  (← caches).wanted.set #[]
  (← caches).splits.set #[]
  (← caches).plans.set #[]
  -- split the goal on `cond` and walk both cases (with the condition, or its negation, as a fact);
  -- `closing`: the split is kept only if it closes the goal, so the first open case ends it
  let splitWalk (g : MVarId) (cond : Expr) (closing := false) : TacticM (List MVarId) :=
      joinWalk g user extra fun g => do
    let (sp, sn) ← g.byCases cond `hc
    let [gp, gn] ← joinPosts Q [sp.mvarId, sn.mvarId] | throwError "fsym: join"
    let lp ← walk (← destruct gp sp.fvarId) user extra (fuel - 1)
    if closing && !lp.isEmpty then return lp
    return lp ++ (← walk (← destruct gn sn.fvarId) user extra (fuel - 1))
  -- a condition that can be split on: closed and in the goal's context
  let splittable (cond : Expr) : TacticM Bool := g.withContext do
    let cond ← instantiateMVars cond
    if cond.hasExprMVar || cond.hasLooseBVars then return false
    let lctx ← getLCtx
    return !hasFVarOutside lctx cond
  -- … that neither it nor its negation is proved by the facts (a quick probe)
  let undecided (cond : Expr) : TacticM Bool := g.withContext do
    unless ← splittable cond do return false
    let hp ← mkFreshExprMVar cond
    if ← arith hp.mvarId! (quick := true) then return false
    let hn ← mkFreshExprMVar (mkNot cond)
    return !(← arith hn.mvarId! (quick := true))
  -- the condition of an assertion-level `if` of the state that the facts do not decide
  -- (`decideIte`'s cached probe): each case has its own atoms and facts
  let stateIf? : TacticM (Option Expr) := g.withContext do
    for a in atoms P do
      if a.isAppOfArity ``ite 5 then
        if (← splittable (a.getArg! 1)) && (← decideIte a).isNone then return some (a.getArg! 1)
    return none
  -- the first local noted for a `match` (`noteLocal`) of this context
  let notedLocal? (splits : Array Expr) : TacticM (Option Expr) := g.withContext do
    let lctx ← getLCtx
    splits.findM? fun x => do
      -- (a case that a plan split off notes its own locals: no type of one that is not in scope)
      unless x.isFVar && lctx.contains x.fvarId! do return false
      return !(← inferType x).isProp
  -- a returned value `v` of a non-recursive inductive type with several constructors that is not
  -- a constructor and that the postcondition depends on: split by cases (a local, `valueCases`), or
  -- generalized with its equation `hr : v = r` first (a term), as a program's `match` on a term
  let splitValue (v : Expr) : TacticM (Option (List MVarId)) := g.withContext do
    let v ← instantiateMVars v
    if v.hasExprMVar || v.hasLooseBVars then return none
    if let some n := v.getAppFn.constName? then
      if (← getEnv).find? n matches some (.ctorInfo _) then return none
    let ty ← inferType v
    let .const tn _ := (← whnfD ty).getAppFn | return none
    let some ii ← caseInduct? tn | return none
    if ii.isRec || ii.numIndices != 0 then return none
    unless ← withLocalDeclD `r ty fun r => return (mkApp Q r).headBeta.containsFVar r.fvarId! do
      return none
    if ← hasExitPost (mkApp Q v).headBeta then return none
    trace[fsym] "return: split the value {v}"
    if v.isFVar then
      let (g, d) ← valueCases g v.fvarId!
      return some (← closingCases g (.fvar d) user extra fuel)
    let some (xs, g') ← observing? (g.generalize #[{ expr := v, xName? := `r, hName? := `hr }])
      | return none
    return some (← closingCases g' (.fvar xs[0]!) user extra fuel)
  -- return
  if c.isAppOfArity ``Pure.pure 4 then
    let v := c.appArg!
    -- a postcondition to infer (a `MemM` segment of a `WP` walk): the state
    if ← isUnknownPost Q then
      if let some h ← inferPost Q P v then
        g.assign (← mkAppOptM (L.nm ``ret) #[L.L, none, P, Q, v, h])
        return []
    -- (a return into a loop's unknown exit post: noted by the entailment, `noteExit`)
    let Qv := (mkApp Q v).headBeta
    -- the caller's updates are planned against the state's atoms as they are: an assertion-level
    -- `if` of the state that the facts do not decide is split on first, so that each case tries
    -- the updates with its own atoms (the entailment alone splits it inside, ledger #64)
    if (atoms P).any (·.isAppOfArity ``ite 5) then
      if (← user.anyM fun u => do isUpd (← refreshUser u)) ||
          (← registeredUpds P).any (!·.pre.isEmpty) then
        if let some cond ← stateIf? then
          trace[fsym] "return: split on the state's condition {cond}"
          return ← splitWalk g cond
    let s ← saveState
    -- the return `g` closed by the registered update `u` alone (`asks?`: `tryUpd`)
    let closeByUpd (g : MVarId) (u : GhostUpd) (asks? : Option (IO.Ref (Array Expr))) : TacticM Bool :=
        g.withContext do
      let (g, L, _, P, c, Q) ← view g
      let v := c.consumeMData.appArg!
      let e ← mkConstWithFreshMVarLevels u.decl
      let some (pf, []) ← reportLimit m!"the update {u.decl} at a return"
        (tryUpd g c e P (mkApp Q v).headBeta (registered := some u) (asks? := asks?)) | return false
      trace[fsym] "return: closed by the update {u.decl}"
      g.assign (← mkAppOptM (L.nm ``ret) #[L.L, none, P, Q, v, pf])
      return true
    let entail : TacticM (List MVarId) := do
      let h ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``EUpd #[P, Qv])
      g.assign (← mkAppOptM (L.nm ``ret) #[L.L, none, P, Q, v, h])
      let mut left ← closeEntail h.mvarId!
      -- Keep a committed planner update when its descendant needs ordinary views/facts.
      -- An unchanged failed entailment retains the existing return fallback order.
      let descendantUpd (m : MVarId) : TacticM Bool := do
        if m == h.mvarId! then return false
        -- A quantified update-valued pure fact is a side goal, not an update to retry.
        return (← instantiateMVars (← m.getType)).isAppOfArity ``EUpd 2
      if (← h.mvarId!.isAssigned) && (← left.anyM descendantUpd) then
        let afterEntail ← saveState
        let wanted ← (← caches).wanted.get
        let retried ← left.flatMapM fun m => do
          if ← descendantUpd m then
            return (← entailRetry m 3).getD [m]
          return [m]
        if ← retried.anyM descendantUpd then
          afterEntail.restore
          (← caches).wanted.set wanted
        else left := retried
      left ← left.filterM fun m => do
        return (← isUpdGoal m) || !(← byPaths m)
      Report.leave g left "postcondition_not_proved" "postcondition" (some c)
        (some (mkConst (L.nm ``ret)))
    let folds := (← caches).foldFacts
    folds.set .close
    let defer := (← caches).deferMatch
    defer.set true
    let left ← try entail finally defer.set false
    if left.isEmpty then return []
    -- (a `match` waits for a local, of this goal or of a case that the plan split off: then the last
    -- attempt below, which splits in the plan)
    let waits := (← (← caches).splits.get).any (·.isFVar)
    -- (a retry of a return, with views or in a case of joined paths, leaves the update: that is how the
    -- caller sees that the retry did not help; the return itself then has its last attempt)
    let foldsLeft (left : List MVarId) : TacticM Bool := return (← folds.get) == .seen &&
      (← left.anyM isUpdGoal) && !(← (← caches).viewProg.get).any (·.1.isAppOfArity ``Pure.pure 4)
    let foldFacts ← foldsLeft left
    let s1 ← saveState
    -- Rank against the original return, before any assignments by the failed entailment.
    -- Keep caller order within each bucket and across buckets for partial results.
    s.restore
    let mut updates := #[]
    for u in user do
      let u ← refreshUser u
      let some ty ← updType? u | continue
      updates := updates.push (u, ty)
    let mut direct := #[]
    let mut deferred := #[]
    for (u, ty) in updates, i in [:updates.size] do
      if updates.size == 1 || (← directUpdate ty Qv) then
        direct := direct.push (i, u)
      else deferred := deferred.push (i, u)
    let mut part? : Option (Tactic.SavedState × List MVarId) := none
    let mut first := user.size
    let mut attempted : Nat := 0
    let mut rejected : Nat := 0
    -- If no update closes, viewAtoms tries one-way views in demand order. Buffer
    -- each plan's misses so ranking cannot change which view gets the atom first.
    let demands := (← caches).wanted
    let initial ← demands.get
    let mut misses := Array.replicate updates.size (#[] : Array AbstractMVarsResult)
    for (i, u) in direct ++ deferred do
      s.restore
      attempted := attempted + 1
      demands.set #[]
      let result ← reportLimit m!"the update {u} at a return" (tryUpd g c u P Qv)
      misses := misses.set! i (← demands.get)
      demands.set initial
      let some (pf, left) := result | do
        rejected := rejected + 1
        continue
      g.assign (← mkAppOptM (L.nm ``ret) #[L.L, none, P, Q, v, pf])
      if left.isEmpty then
        trace[fsym.prof] "updates {attempted}/{updates.size} attempted, {rejected} rejected, closed"
        return []
      trace[fsym] "update {u}: goals left {← left.mapM fun g => do instantiateMVars (← g.getType)}"
      if i < first then
        part? := some (← saveState, left)
        first := i
    if attempted > 0 then
      trace[fsym.prof] "updates {attempted}/{updates.size} attempted, {rejected} rejected, open"
    let wanted := misses.foldl (fun ws more => more.foldl pushWanted ws) initial
    demands.set wanted
    s.restore
    -- the library's updates (`@[fsym_upd]`) whose atoms the state and the postcondition name;
    -- one is used only where it closes the return, so a partial result stays the caller's
    let regs ← registeredUpds P
    -- (the hypotheses that the facts do not decide, of each update whose precondition has a plan)
    let mut asked : Array (GhostUpd × Expr) := #[]
    unless regs.isEmpty do
      let (Qi, _) ← instQ (← reduceProjs Qv)
      s.restore
      for u in regs do
        unless GhostUpd.names u.post Qi do continue
        let ref ← IO.mkRef #[]
        if ← closeByUpd g u (some ref) then return []
        s.restore
        let asks ← ref.get
        if !asks.isEmpty && (← asks.allM splittable) then asked := asked.push (u, mkAndN asks.toList)
      demands.set wanted
    -- Each update is planned against the whole postcondition, and with its hypotheses to prove. So where
    -- one closes only some cases of an undecided `if` of the postcondition, or only the case in which its
    -- hypotheses hold, the return is split and the updates are tried again in each case (ledger
    -- #update-before-post-if); kept only if every case closes. A case has one condition fewer. (The
    -- cases of a local that a `match` waits for: `noted?`, below.)
    let caseSplit : TacticM Bool := do
      if (updates.isEmpty && regs.isEmpty) || (← isUnknownPost Q) || (← hasExitPost Qv) then return false
      s.restore
      let cs ← caches
      let restore ← cs.saveWalk
      let plans ← cs.plans.get
      let wanted ← cs.wanted.get
      let failed : TacticM Bool := do
        trace[fsym] "return: the split leaves goals; not split"
        s.restore; restore
        cs.plans.set plans
        cs.wanted.set wanted
        return false
      let Qi ← instantiateMVars (← instQ (← reduceProjs Qv)).1
      s.restore
      let conds := (atoms Qi).filterMap fun a =>
        if a.isAppOfArity ``ite 5 then some (a.getArg! 1) else none
      -- the postcondition's own cases first: no plan reaches it before they are told apart
      if let some cond ← conds.findM? undecided then
        trace[fsym] "return: split on the postcondition's condition {cond}"
        if (← splitWalk g cond (closing := true)).isEmpty then return true
        return ← failed
      -- else the hypotheses of an update that closes the return where they hold; the other case is a
      -- return of its own
      for (u, cond) in asked do
        unless ← undecided cond do continue
        trace[fsym] "return: split on the hypotheses {cond} of the update {u.decl}"
        let (sp, sn) ← g.byCases cond `hc
        if ← closeByUpd (← destruct sp.mvarId sp.fvarId) u none then
          if (← walk (← destruct sn.mvarId sn.fvarId) user extra (fuel - 1)).isEmpty then return true
          return ← failed
        discard failed
      return false
    -- (before the value's split, the extra facts and the views: a refuted branch costs no walk)
    if ← unreachable then return []
    -- a returned value of an enumeration (a `Bool` expression `n ≤ len`, not a constructor) that
    -- the postcondition matches on: split it, each case a return of a constructor (ledger
    -- #return-bool-split), as a `match` of the program on a term. Kept only if it closes the
    -- return: a post that merely mentions the value (`⟪v = f a⟫`) leaves its cases weaker than
    -- the unsplit goal (`true = …` with `hr : f a = true`), so that goal is left as it is
    if let some r ← splitValue v then
      if r.isEmpty then return r
      trace[fsym] "return: the value's split leaves goals; not split"
      s.restore
    let noted? ← notedLocal? (← (← caches).splits.get)
    -- more facts (of the atoms) may close it, or views of its atoms
    if let some r ← moreFacts then return r
    if let some r ← perPath then return r
    if part?.isNone then
      if let some r ← viewed wanted then return r
    -- a `match` of the state that an update's plan met waits for a local: each case with its own atoms
    -- (after the facts and views: the `match` may be of an atom that they need not split, and each case
    -- repeats them)
    if let some x := noted? then
      let r ← closingCases g x user extra fuel
      if r.isEmpty then return r
      s.restore
    if let some r ← fixedCase then return r
    if ← caseSplit then return []
    if let some (s2, left) := part? then s2.restore; return left
    -- no update applies here: the caller's atoms unfolded as any other
    let unfold := (← caches).updUnfold
    if !(← (← caches).updHeads.get).isEmpty && !(← unfold.get) then
      s.restore
      unfold.set true
      let left' ← try entail finally unfold.set false
      if left'.isEmpty then return []
    -- (the first attempt again, now by the cases of the local that its `match` waits for; what a
    -- constructor fold leaves, `FoldFacts`)
    if waits || noted?.isSome then
      s.restore
      folds.set .close
      let left ← entail
      return ← if ← foldsLeft left then planFoldFacts s entail else pure left
    if foldFacts then return ← planFoldFacts s entail
    s1.restore
    return left
  -- panic: the branch must be unreachable, unless it is an error the goal allows (`FErrTriple E`:
  -- `Er.throw` with `E e`, by evaluation or by the facts)
  if isThrow c then
    if L.err then
      let s ← saveState
      let e := c.appArg!
      let h ← mkFreshExprSyntheticOpaqueMVar (mkApp L.L e).headBeta
      let pf ← mkAppOptM ``Er.throw #[L.L, α, P, Q, e, h]
      let close := closeWith h.mvarId! (← `(tactic| first | rfl | decide)) <||> arith h.mvarId!
      if (← isDefEq (← inferType pf) (← g.getType)) && (← close) then
        g.assign pf
        return []
      s.restore
    if ← ofFalse fun g' => do
        if ← closeWith g' (← `(tactic| contradiction)) then return true
        arithCore g' <||> byPaths g' then
      return []
    if let some r ← moreFacts then return r
    trace[fsym] "reachable panic"
    return ← Report.leave g [g] "panic_not_refuted" "reachability" (some c)
  -- branches
  if c.isAppOfArity ``ite 5 then
    let a := c.getAppArgs
    let (cond, inst, t, e) := (a[1]!, a[2]!, a[3]!, a[4]!)
    let branch (g : MVarId) (h : Expr) (pos : Bool) : TacticM MVarId := do
      -- (the branches as the goal has them: marked in a join, `joinWalk`)
      let (g, _, _, _, c, _) ← view g
      let (t, e) := (c.getArg! 3, c.getArg! 4)
      let eq ← mkAppOptM (if pos then ``if_pos else ``if_neg) #[cond, inst, h, none, t, e]
      let f ← withLocalDeclD `c (← inferType c) fun x => mkLambdaFVars #[x] (mkT L α P x Q)
      g.replaceTargetEq (mkT L α P (if pos then t else e) Q) (← mkCongrArg f eq)
    let hp ← mkFreshExprMVar cond
    if ← arith hp.mvarId! (quick := true) then
      return ← ran (← branch g (← instantiateMVars hp) true)
    let hn ← mkFreshExprMVar (mkNot cond)
    if ← arith hn.mvarId! (quick := true) then
      return ← ran (← branch g (← instantiateMVars hn) false)
    if let some r ← moreFacts then return r
    -- (decided in every case of what joined paths know)
    unless (← pathHyps (some cond)).isEmpty do
      for pos in [true, false] do
        let h ← mkFreshExprMVar (if pos then cond else mkNot cond)
        if ← byPaths h.mvarId! (quick := true) then
          let facts ← newFacts g (← pathFact? h.mvarId!).toArray
          unless facts.isEmpty do return ← walk (← assertFacts g facts) user extra (fuel - 1)
          return ← ran (← branch g (← instantiateMVars h) pos)
    -- a condition that matches on a variable (an error union's tag): split the variable
    let mut found : Option Expr := none
    let cond' ← instantiateMVars cond
    for sub in subterms cond' do
      if let some m ← matchMatcherApp? sub (alsoCasesOn := true) then
        if let some d := m.discrs.find? (·.isFVar) then found := some d; break
    -- a variable of an enumeration-like type (`Option`, `Except`, …) of the condition that the
    -- state matches on too (`match h with …` of an invariant): its cases decide both
    if found.isNone then
      let Pi ← instantiateMVars P
      for d in (Lean.collectFVars {} cond').fvarIds do
        unless Pi.containsFVar d do continue
        let .const tn _ := (← whnfD (← d.getType)).getAppFn | continue
        let some ii ← caseInduct? tn | continue
        unless ii.isRec do found := some (.fvar d); break
    -- a ghost argument of a recursive type (a list) of a state atom whose cases decide the
    -- condition (a list walk's cursor test: `ghostSplit?`)
    if found.isNone then
      found ← ghostSplit? g P
    trace[fsym] "branch on {cond'}: split variable {found}"
    if let some d := found then
      return ← joinWalk g user extra (casesWalk · d user extra fuel)
    return ← joinWalk g user extra fun g => do
      let known ← g.withContext (pathHyps (some cond))
      let next (g : MVarId) (h : FVarId) : TacticM (List MVarId) := do
        let some g ← prunePaths (← destruct g h) known | return []
        walk g user extra stepBudget
      let (sp, sn) ← g.byCases cond `hc
      let gp ← sp.mvarId.withContext (branch sp.mvarId (.fvar sp.fvarId) true)
      let gn ← sn.mvarId.withContext (branch sn.mvarId (.fvar sn.fvarId) false)
      let [gp, gn] ← joinPosts Q [gp, gn] | throwError "fsym: join"
      -- (one branch after the other: the substitutions of a branch's fact are recorded for the
      -- caller's terms of that branch's walk, `refreshUser`)
      let lp ← next gp sp.fvarId
      return lp ++ (← next gn sn.fvarId)
  -- cases on a variable; a term (a field of the locals) is generalized first, with its equation
  -- (`substCtor` then replaces it in the facts, also those of the items it reads: `itemFacts`)
  let splitTerm (d : Expr) : TacticM (Option (List MVarId)) := do
    if d.isFVar then return some (← joinWalk g user extra (casesWalk · d user extra fuel))
    if !d.hasLooseBVars && !(← isCaseCtorApp d) then
      if let .const tn _ := (← whnfD (← inferType d)).getAppFn then
        if let some ii ← caseInduct? tn then
          unless ii.isRec do
            let s ← saveState
            let g ← (·.getD g) <$> itemFacts g d
            -- a goal that does not abstract over `d` (a dependent match): no split
            let ok ← IO.mkRef true
            let r ← joinWalk g user extra fun g => do
              let some (xs, g') ← observing?
                  (g.generalize #[{ expr := d, xName? := `o, hName? := `ho }]) | ok.set false; return []
              casesWalk g' (.fvar xs[0]!) user extra fuel
            if ← ok.get then return some r
            s.restore
    return none
  -- (a user function of a read item, a union's `tag`: the item first, whose cases decide it and
  -- its facts, `itemFacts`)
  let splitDiscr (d : Expr) : TacticM (Option (List MVarId)) := do
    if let .const f _ := d.getAppFn then
      unless isItemRead d || (← isLibrary f) do
        if let some r := d.getAppArgs.find? isItemRead then
          if let some res ← splitTerm r then return some res
    splitTerm d
  let discr? : Option Expr ←
    if c.isAppOfArity ``Option.elim 5 then pure (some c.getAppArgs[2]!)
    else match ← matchMatcherApp? c with
      | some m => pure (m.discrs.find? (·.isFVar) <|> m.discrs[0]?)
      | none =>
        -- a `match` on a loop's exit run from that loop's final locals at the head of the
        -- program (its continuation after a registered exit post:
        -- `StateT.run (match x.fst with …) x.snd >>= f`); a body's `match` on another term is
        -- left to the caller's rules about it (`SepAuto/Walk.lean`, `match_rule`)
        let x := if c.isAppOfArity ``Bind.bind 6 then c.getAppArgs[4]! else c
        if x.isAppOfArity ``StateT.run 5 && (x.getArg! 4).isAppOfArity ``Prod.snd 3 then
          let pair := (x.getArg! 4).appArg!
          match ← matchMatcherApp? (x.getArg! 3) with
          | some m =>
            pure (m.discrs.find? fun d => d.isAppOfArity ``Prod.fst 3 && d.appArg! == pair)
          | none => pure none
        else pure none
  if let some d := discr? then
    if let some r ← splitDiscr d then return r
  -- a command
  let (x, f) ← if c.isAppOfArity ``Bind.bind 6 then pure (c.getAppArgs[4]!, c.getAppArgs[5]!)
    else do
      -- (applied, not elaborated: the post may be an unknown, `inferPost`)
      let bindPure ← if L.dl.isSome then mkAppOptM ``D.bind_pure #[L.L]
        else mkConstWithFreshMVarLevels (L.nm ``bind_pure)
      let some g' ← applyOne? g bindPure | throwError "fsym"
      return ← goOn g'
  let protectedMembers : Option (Array Name) ← do
    match ← (← caches).recBoundary.get with
    | some boundary =>
      if !boundary.entered then pure none
      else
        match ← recMember? (← recCommandHead x) with
        | some (member, _) =>
          pure (if boundary.members.contains member then some boundary.members else none)
        | none => pure none
    | none => pure none
  let protectedCall := protectedMembers.isSome
  if protectedCall then
    -- Ordinary registered keys and every contract planner see the same actual command.
    -- Retain conditional equality proofs instead of treating their view as definitional.
    let r0 ← recCommandView x
    -- (the projections with proofs, `reduceCtorProjsEq`)
    let r ← r0.mkEqTrans (← reduceCtorProjsEq r0.expr)
    if r.expr != x then
      -- (an explicit `rfl` step without a proof, as before the projections had proofs)
      return ← walk (← rewriteCmd g L α P Q c x { r with proof? := some (← r.getProof' x) })
        user extra (fuel - 1)
  -- an atomic op's oracle choice: a pick rule (the options at an owned word), else every choice
  if L.conc && x.isAppOfArity ``ConcM.sync 2 && (x.getArg! 1).isAppOf ``SyncOp.pick then
    -- (only the rules about a pick of the same count function: no unfolding of other counts)
    let countHead := fun (e : Expr) => (e.find? (·.isAppOf ``SyncOp.pick)).map (·.appArg!.getAppFn)
    let picks ← (← rules user x).filterM fun r => return countHead (← inferType r) == countHead x
    -- a bind rule first (the pick with its op: the outcomes the pick's resumption allows, its
    -- premises the walk of each resumption), then a rule about the pick alone
    let s0 ← saveState
    let gb ← (·.getD g) <$> simpCont g extra
    for r in picks do
      let s ← saveState
      if let some (gs, left) ← tryBindRule gb r then
        if left.isEmpty then
          let mut out := []
          for k in gs do out := out ++ (← walk k user extra stepBudget)
          return out
        trace[fsym] "bind rule {r}: side goals left {← left.mapM fun g => do instantiateMVars (← g.getType)}"
      s.restore
    s0.restore
    for r in picks do
      let s ← saveState
      if let some (k, []) ← tryRule g r x f then return ← ran k
      s.restore
    if L.dl.isSome then
      if let some (k, []) ← tryRule g (mkConst ``D.pick_any) x f then return ← ran k
      return ← stop "no_rule" "program" (some x) #[]
        (some m!"fsym: no stop of the deadline is left for the command{indentExpr x}")
    let [g'] ← evalTacticAt (← `(tactic| refine Zig.Auto.C.pick _ fun _ => ?_)) g | throwError "fsym: pick"
    return ← ran g'
  -- a literal pointer that the state does not name: from the atom that holds it, before any
  -- rule (a rule about a store at its own pointer, `regionStoreEnc0`, would otherwise carve a
  -- region at the literal out of the state's, which the post cannot join back)
  if let some (x', e) ← rebaseLitPtr? P x then
    trace[fsym] "rebased a literal pointer:{indentExpr x'}"
    return ← goOn (← rewriteCmd g L α P Q c x { expr := x', proof? := some e })
  let h2 ← IO.getNumHeartbeats
  -- the first rule whose side goals are all proved; else the first that applies
  let active := (← (← caches).recBoundary.get).isSome
  let mut partial? : Option (Tactic.SavedState × IO Unit × MVarId × List MVarId) := none
  let mut refuted? : Option (Tactic.SavedState × IO Unit × MVarId × List MVarId) := none
  let ordinary := (← rules user x (recCmd := protectedCall)).map (·, false)
  let candidates : Array (Expr × Bool) ← match protectedMembers with
    | some members => pure (ordinary ++ (← recLocalRules members))
    | none => pure ordinary
  for (r, keepPre) in candidates do
    let h3 ← IO.getNumHeartbeats
    let s ← saveState
    let restoreArith ← (← caches).saveArith active
    let res ← try
        reportLimit m!"the rule {r} on the command{indentExpr x}"
          (tryRule g r x f (keepPre := keepPre) (recCmd := protectedCall) (unrefuted := refuted?.isSome))
      catch ex => s.restore; restoreArith; throw ex
    let d := ((← IO.getNumHeartbeats) - h3) / 1000
    if d > 300 then trace[fsym.prof] "try {d} {r} {res.isSome}"
    if let some (k, left) := res then
      let all := left
      let left ← left.filterM fun m => return !(← byPaths m)
      if left.isEmpty then
        -- (the rule again with what the cases proved as facts)
        let facts ← newFacts g (← all.toArray.filterMapM (pathFact? ·))
        unless facts.isEmpty do
          s.restore
          restoreArith
          return ← walk (← assertFacts g facts) user extra (fuel - 1)
        trace[fsym.prof] "rule {((← IO.getNumHeartbeats)-h2)/1000} {r}"
        return ← ran k
      trace[fsym] "rule {r}: side goals left {← left.mapM fun g => do instantiateMVars (← g.getType)}"
      if partial?.isNone || refuted?.isNone then
        -- (a rule whose side goal is refuted is the last choice: `refutedSide`)
        if ← refutedSide left then
          if refuted?.isNone then
            refuted? := some (← saveState, ← (← caches).saveArith active, k, left)
        else if partial?.isNone then
          partial? := some (← saveState, ← (← caches).saveArith active, k, left)
      s.restore
      restoreArith
  if protectedCall then
    -- The ordinary selector/planner above also considers complete registered/explicit/local
    -- contracts. Only its inlining/side-case fallback changes for a protected member.
    if partial?.isNone then partial? := refuted?
    if let some r ← moreFacts then return r
    if let some (s, restoreArith, k, left) := partial? then
      s.restore
      restoreArith
      return ← ran k left
    if let some r ← viewed (← (← caches).wanted.get) then return r
    return ← stop "no_rule" "program" (some x) (← (← caches).plans.get) none
  -- a body's `match` on a variable as the command (`StateT.run (match x with …) s`: a callee's
  -- result, `.error`/`.ok`, ledger #20/#35; lifted, a pure callee's body on its argument or a
  -- field of its locals; `StateT.lift (match x with …)`, a pure callee's own `match`): split the
  -- variable, a term generalized first (after a rule about the `match`)
  let runCmd := if x.isAppOfArity ``StateT.lift 5 then x.appArg!.consumeMData else x
  let matchCmd? := if runCmd.isAppOfArity ``StateT.run 5 then some (runCmd.getArg! 3).consumeMData
    else if x.isAppOfArity ``StateT.lift 5 then some runCmd else none
  if let some mc := matchCmd? then
    if let some m ← matchMatcherApp? mc then
      if let some d := m.discrs.find? (·.isFVar) <|> m.discrs[0]? then
        if let some r ← splitDiscr d then return r
  -- a store of a struct whose bytes several parts own: piece by piece (`storeSplitRule?`); with
  -- all its side goals proved also before a split on another rule's undecided side condition (a
  -- rule that applies beats a split: a region's store rule applies to a struct with a `LawfulEnc`
  -- whose extent the facts do not decide, while its fields' parts own the bytes)
  let s ← saveState
  let restoreSplitArith ← (← caches).saveArith active
  if let some rule ← storeSplitRule? P ((memCmd? x).getD x) user 3 then
    if let some (k, left) ← tryRule g rule x f then
      if partial?.isNone || left.isEmpty then
        return ← ran k left
  s.restore
  restoreSplitArith
  -- (the conditions the rules' plans met undecided with a frame to infer, `noteSplit`)
  let splits ← (← caches).splits.get
  let partialRule := partial?.isSome
  -- (a refuted rule only for a command that cannot be inlined either)
  -- (the step of a loop whose body is a member of a recursive group: opened once, `groupBody?`)
  let group? ← if partial?.isNone then groupBody? x else pure none
  let unfold? ← if partial?.isSome then pure none else if group?.isSome then pure group? else unfoldCmd x
  -- (nor where a view or a case of the joined paths tries the command, which must get past it: the refuted
  -- goal is not provable there, and would be left once per case)
  let probing := ((← (← caches).viewProg.get).map Prod.fst) == some c
  if partial?.isNone && unfold?.isNone && !probing then partial? := refuted?
  let wanted ← (← caches).wanted.get
  -- more facts (of the atoms) for the rules' side goals
  -- (a rule whose command unified but whose precondition the planner did not find: with more
  -- facts, then with views, before the command is unfolded; a refuted rule: with more facts, which
  -- may give a provider goal another candidate, ledger #refuted-provider-candidate-first)
  let unfolded? := if partial?.isSome || probing then none else unfold?
  if partial?.isSome || refuted?.isSome || unfolded?.isNone || !wanted.isEmpty then
    if let some r ← moreFacts then return r
    if let some r ← perPath then return r
  -- a loop that no rule applies to (with all facts: `moreFacts` retried the rules; a refuted rule
  -- does not count): its registered invariant (`@[fsym_inv]`), after the views that a rule's
  -- precondition wanted; the body's step and the rest walked as branches. An invariant with no
  -- plan at the entry: after the views of what its plan wanted, reported.
  -- (a proof over a variable thread logic has no loop rule: the loop stays a residual)
  -- The registrations are those of the walk's mode at the loop (`loopModeOf`: the credit mode
  -- when the state holds credits and no plain mode). A credit-mode walk never takes a plain-mode
  -- invariant, and a logic without a counted loop rule is an error there, not a residual.
  let loop? ← if partialRule then pure none else registeredLoop? x P
  let lem? := loop?.bind fun R => loopRuleOf L R.ghost R.mode R.lifted
  if let some R := loop? then
    if R.mode == .credits && lem?.isNone then
      throwError "fsym: the loop of `{R.body}` is walked in the credit mode (the state holds \
        credits and no plain mode), and this logic has no counted loop rule (`loop_exact`: \
        `FLogic`, `CTriple`){indentExpr x}"
  if let (some R, some lem) := (loop?, lem?) then
    if !wanted.isEmpty then
      if let some r ← viewed wanted then return r
    match ← reportLimit m!"the registered invariant of the loop{indentExpr x}"
        (loopInvRule? g L lem R x f) with
    | .ok (k, step, left, exit?) =>
      -- (the step: `∀ s`, `∀ s n` with a ghost measure in a total logic or with the exact count
      -- of the credit mode)
      let (_, step) ← step.introN
        (if R.mode == .credits || (R.ghost && !L.part) then 2 else 1) [`s, `n]
      -- An unknown exit post: the join of the step's exits, before the continuation's walk,
      -- only if the step's walk closed every path (each exit it reaches is noted). A step that
      -- stopped, or a join that does not fit, leaves it unknown and stops the continuation. A
      -- step whose every path closed without an exit (the loop never exits): `⟪False⟫`.
      let stepLeft ← IO.mkRef ([] : List MVarId)
      let walkStep (h : MVarId) : TacticM (List MVarId) := do
        let ref := (← caches).loopBody
        let previous ← ref.get
        ref.set (some R.body)
        try walk h user extra (fuel - 1) finally ref.set previous
      -- (a deadline: the walk of the body determines its stops, which the rest does not have)
      let (splits, left) ← left.partitionM fun h => return (← h.getTag) == deadlineTag
      let settled (h : MVarId) (rest : TacticM (List MVarId)) : TacticM (List MVarId) := do
        if ← splits.allM settleDeadline then return ← rest
        Report.stopMessage m!"fsym: the deadline does not pay for the loop, or the stops of one run of \
          its body are not one number for all runs{indentExpr x}"
        let h ← unmarkGoal h
        return splits ++ (← Report.leave g [h] "deadline_missed" "rule_continuation" (some x))
      return left ++ (← eachBranch [step, k] id fun h => do
        let some E := exit? |
          if h == step then walkStep h else settled h (walk h user extra stepBudget)
        if h == step then
          let gs ← walkStep h
          stepLeft.set gs
          return gs
        let stopped := !(← stepLeft.get).isEmpty
        let early ← finishExits (mkMVar step) (only := E) (infer := !stopped)
        if stopped || (!(← E.isAssigned) && !early.isEmpty) then
          Report.stopMessage m!"fsym: the exit post of the loop is not inferred (its step's \
            walk {if stopped then "stopped" else "has exits whose join does not fit"}){indentExpr x}"
          return early ++ (← Report.leave g [k] "exit_post_not_inferred" "rule_continuation" (some x))
        unless ← E.isAssigned do
          E.assign (← withLCtx (← E.getDecl).lctx (← E.getDecl).localInstances do
            let ty ← instantiateMVars (← E.getType)
            let .forallE _ β _ _ := ty | throwError "fsym: exit post type {ty}"
            withLocalDeclD `r β fun r => mkLambdaFVars #[r] (mkApp (mkConst liftN) (mkConst ``False)))
        Report.notePost E "loop_exit" (some x)
        return early ++ (← settled h (walk h user extra stepBudget)))
    | .error why =>
      let wantedInv ← (← caches).wanted.get
      if wantedInv.size != wanted.size then
        if let some r ← viewed wantedInv then return r
      return ← stop "invariant_not_established" "loop_entry" (some x) (← (← caches).plans.get)
        (some m!"fsym: {why}{indentExpr x}\nwith the precondition{indentExpr P}")
  -- a precondition with an assertion-level `if` that the facts do not decide (the refined
  -- `resize`'s `relBytes … n len …`, or the state's): its plan cannot take both cases with one
  -- frame, so the goal is split on the condition and each case plans the decided precondition
  -- (ledger #61): when no rule applies, or only one whose side goal is refuted, before the
  -- command is inlined
  -- (a `match` may be of an atom that the rule does not want: the views of what it wants first, as
  -- the split walks the rest of the program once per case)
  unless partialRule do
    if let some x ← notedLocal? splits then
      if let some r ← viewed wanted then return r
      trace[fsym] "split on {x}, which a `match` waits for"
      return ← joinWalk g user extra (casesWalk · x user extra fuel)
    for cond in splits do
      if ← undecided cond then
        trace[fsym] "split on a condition of a rule's precondition {cond}"
        return ← splitWalk g cond
  -- only a rule whose side goal is refuted applies: the views first, which may give another rule its
  -- atoms (a value stored over a stack slot with any contents, `slotAt`, next to the block's
  -- authority: the zero-size store's rule finds its atoms, the region's rule needs the view)
  if partial?.isSome && !partialRule then
    if let some r ← viewed wanted then return r
  -- a rule's side goal that the facts do not decide, with an assertion-level `if` of the state
  -- that they do not decide either: the `if` first, as each case has its own atoms and their
  -- facts may decide the side goal (`resize`'s `end_index -= len - n`: its bound follows from the
  -- released bytes' claim, in the case `n < len` of their `if`)
  if partial?.isSome then
    if let some cond ← stateIf? then
      trace[fsym] "side goal left: split on the state's condition {cond}"
      return ← splitWalk g cond
  -- a side condition that the facts do not decide: split on it (the rules' cases)
  if let some (s, restoreChoiceArith, _, left) := partial? then
    let s1 ← saveState
    let restoreInspectArith ← (← caches).saveArith active
    s.restore
    restoreChoiceArith
    let φs ← left.mapM fun m => do instantiateMVars (← m.getType)
    s1.restore
    restoreInspectArith
    -- (a fact that lists the values of a variable of the condition first: `casesFact?`)
    if let some (h, ty) ← casesFact? φs then
      trace[fsym] "split on the values of a variable of the side conditions {φs}: {ty}"
      return ← casesWalk (← g.replaceLocalDeclDefEq h ty) (.fvar h) user extra fuel
    -- (never an instance: it is synthesized or not, `refutedSide`)
    if let some φ ← φs.findM? fun φ => return !φ.hasExprMVar && !φ.hasSyntheticSorry &&
        (← isClass? φ).isNone then
      let hn ← mkFreshExprMVar (mkNot φ)
      unless ← arith hn.mvarId! (quick := true) do
        -- (a folded list may imply it: no split, and the list stays folded)
        if let some h ← caseFact? P φ then
          return ← walk (← addMemFact g φ h) user extra (fuel - 1)
        trace[fsym] "split on the side condition {φ}"
        return ← joinWalk g user extra fun g => do
          let (sp, sn) ← g.byCases φ `hc
          let [gp, gn] ← joinPosts Q [sp.mvarId, sn.mvarId] | throwError "fsym: join"
          return (← walk gp user extra (fuel - 1)) ++ (← walk gn user extra (fuel - 1))
    s.restore
    restoreChoiceArith
    let some (_, _, k, left) := partial? | return [g]
    return ← ran k left
  trace[fsym.prof] "norule {((← IO.getNumHeartbeats)-h2)/1000}"
  -- views of the atoms that provide what a rule's precondition wanted
  if let some r ← viewed wanted then return r
  -- an indirect call that no rule covers: the arm that the function pointer selects
  if L.conc && x.isAppOfArity ``Zig.callIndirect 5 then
    return ← indirectWalk g L α P c Q x user extra fuel
  if let some r := unfolded? then
    if group?.isSome then (← caches).loopBody.set none
    return ← goOn (← rewriteCmd g L α P Q c x r)
  if let some r ← fixedCase then return r
  -- (a contract without a deadline, or with one that the goal's does not pay for, is no rule here)
  let deadline := L.dl.elim m!"" fun (_, d) => m!"\nand the deadline{indentExpr d}"
  return ← stop "no_rule" "program" (some x) (← (← caches).plans.get)
    (some m!"fsym: no rule for the command{indentExpr x}\nwith the precondition{indentExpr P}{deadline}")

end

/-! ## The `WP` backend: a thread's run in a protocol

A goal `P.WP t x Q G m n` has no assertion: the state of the walk is the context (the
protocol's invariant `P.inv (upd G t g) m`, the thread's part `FOwned own rO m` and what
it owns, the facts of the memory). The walk is `walk`'s: the program in normal form
(`fsym_norm` and the steps of a concurrent body, `CNorm`), results, `if`s and `match`es split
or decided by the facts, and each command by a rule (the caller's, then the `@[fsym]` rules
whose conclusion is a `WP` of the command). A rule's hypotheses are of three kinds:
* **continuations** (they name the rule's post `Q`, which is the goal's: the rest of the
  program after the command): their binders are introduced (a product by its components, a
  fact split: `∧`, `∃`, `∨` by cases, equations substituted), an `∃` gets a witness that its
  side goals fix by unification, and the walk goes on; a rule with a fixed post goes through
  `WP.mono`, with its post as the hypothesis of the continuation;
* **segments**: a thread triple `FTTriple Pa x ?Qa` of a `MemM` step, walked by the thread
  backend with its precondition from the context and its postcondition inferred
  (`inferPost`);
* **side goals**, by assumption (up to reducible unfolding, fixing unknowns), arithmetic and
  providers (`solveSides`), after the caller's simp terms, `upd_self` and the memory's
  equations of the context (`m'.threads = m.threads`) rewrote them; automatic arguments
  (`autoParam`) by their own tactic. The side goals from the first one about a segment's post
  on come after the segment (`FLock.Fits.wp_hold`'s `hR`, `hg'`, `hU`); an assertion at a
  resource is proved from a hypothesis with its atoms (`assnByHyp`); the caller's lemmas prove
  side goals backwards (`wpChain`) and give arithmetic facts forwards (`wpForward`).
A rule for every `MemM` step (`wpGenericRule`) is tried after the others and applies only
completely. -/

/-- The caller's simp terms whose pattern (an equation's left side) names a word literal
`(0 : BitVec 32)`, stated with the literal as the walk's normal form writes it, `0#32` (Lean's
simprocs rewrite the program's; a simp term's own literal keeps its instance form, which does not
match): added next to the terms themselves (`addExtra`). Not for a literal on the right side only
(`r.toNat = 1 → r = 1`): the two forms would rewrite each other. -/
def addLiteralForms (thms : SimpTheorems) (extra : Array Syntax) : TacticM SimpTheorems := do
  let word (e : Expr) : Option Expr := do
    guard (e.isAppOfArity ``OfNat.ofNat 3 && (e.getArg! 0).isAppOfArity ``BitVec 1)
    let .lit (.natVal n) := e.getArg! 1 | none
    return mkApp2 (mkConst ``BitVec.ofNat) (e.getArg! 0).appArg! (mkNatLit n)
  let mut thms := thms
  for x in extra do
    -- (a definition has no statement; elaborating one would demand its instances)
    if x.isIdent then
      if let some n ← (try some <$> realizeGlobalConstNoOverload x catch _ => pure none) then
        unless ← isProp (← getConstInfo n).type do continue
    let r ← Term.withoutModifyingElabMetaStateWithInfo <| Term.withSynthesizeLight <| withRef x do
      let e ← Term.elabTerm x none
      Term.synthesizeSyntheticMVars (postpone := .no) (ignoreStuckTC := true)
      abstractMVars (← instantiateMVars e).eta
    let ty ← instantiateMVars (← inferType r.expr)
    let concl := ty.getForallBody.consumeMData
    let pattern := match concl.eq? with
      | some (_, l, _) => l
      | none => concl
    unless (← isProp ty) && (pattern.find? fun e => (word e).isSome).isSome do continue
    thms ← thms.add (.stx (← mkFreshId) x) r.paramNames (← mkExpectedTypeHint r.expr (ty.replace word))
  return thms

/-- The simp context of a concurrent body: the program normal form, without the unfoldings of
concurrent commands (`atomicRmwAsC` as an oracle pick and a `MemM` op is the solo reading of
the `CTriple` backend; in a `WP` walk such a command is a stop that a rule of the protocol
takes), and with the steps of `CM` (`CNorm`). -/
private def wpCtxBase (extra : Array Syntax) : TacticM (Simp.Context × Simp.SimprocsArray) := do
  if let some cp ← (← caches).wpProg.get then return cp
  let (ctx, procs) ← progCtxBase extra
  let isConc (n : Name) : MetaM Bool := do
    let some ci := (← getEnv).find? n | return false
    forallTelescope ci.type fun _ r => return r.isAppOf ``Zig.CM || r.isAppOf ``Zig.ConcM
  let mut arr := #[]
  for thms in ctx.simpTheorems do
    let mut thms := thms
    for n in thms.toUnfold.toList do
      if ← isConc n then thms := thms.eraseCore (.decl n)
    arr := arr.push thms
  let mut thms : SimpTheorems := {}
  for n in [``Zig.CNorm.run_ite, ``Zig.CNorm.run_throw, ``Zig.CNorm.throw_bind,
      ``Zig.CNorm.run_get, ``Zig.CNorm.run_modify, ``Zig.CNorm.run_pickC, ``Zig.CNorm.pick_assoc,
      ``Zig.CNorm.liftMem_pure, ``Zig.CNorm.liftMem_lift_pure, ``Zig.CNorm.liftMem_lift_throw] do
    thms ← thms.addConst n
  thms ← addLiteralForms thms extra
  let ctx' ← Simp.mkContext (simpTheorems := arr.push (noRflThms thms))
    (congrTheorems := ← getSimpCongrTheorems)
  (← caches).wpProg.set (some (ctx', procs))
  return (ctx', procs)

/-- The prepared concurrent context with caller proofs transported to the current step. -/
def wpCtx (extra : Array Syntax) : TacticM (Simp.Context × Simp.SimprocsArray) := do
  let (ctx, procs) ← wpCtxBase extra
  return (← refreshExtraCtx ctx, procs)

/-- The simp context of a stop's hypotheses and side goals: the caller's simp terms, the ghost
values of a thread (`upd_self`, `upd_upd`), the facts and witnesses of an assertion that holds
of a resource (a segment's post: `ex_apply`, `sep_lift`). -/
private def wpHypCtxBase (extra : Array Syntax) : TacticM Simp.Context := do
  if let some c ← (← caches).wpHyp.get then return c
  let mut thms ← addLiteralForms (← addExtra {} extra) extra
  for n in [``Zig.Conc.upd_self, ``Zig.Conc.upd_ne, ``Zig.Conc.Proto.upd_upd, ``Zig.Conc.upd_snd,
      ``Zig.Conc.upd_snd_apply, ``ex_apply,
      ``Zig.sep_lift, ``Zig.sep_ex,
      -- the block of a new allocation (`some m.blocks.size = some b` at the start memory)
      ``Option.some.injEq, ``Array.size_empty,
      -- what an allocation keeps, where a fact names the memory after it
      ``afterAlloc_blocks_size, ``afterAlloc_threads, ``afterAlloc_current, ``afterAlloc_clocks,
      ``afterAlloc_footprint, ``afterAlloc_atomics, ``afterAlloc_waiters, ``afterAlloc_woken,
      ``afterAlloc_groups,
      -- Boolean tests of generated code as propositions, and the logic left after them
      ``bne_iff_ne, ``beq_iff_eq, ``ne_eq, ``eq_self_iff_true, ``Bool.false_eq_true,
      ``ite_true, ``ite_false, ``and_true, ``true_and, ``and_false, ``false_and, ``or_false,
      ``false_or, ``not_false_eq_true, ``not_true_eq_false,
      -- a `repeat` loop's test (`loop body id`: the post `if id r.1 …` of `WP.loop`)
      ``id_eq] do
    thms ← thms.addConst n
  -- (before its arguments: a field equation, `m.atomics = #[]`, would rewrite the memory's literal
  -- so that it is no `{ m with current := t }` any more)
  thms ← thms.addConst ``Zig.Conc.Proto.curBytes_current (post := false)
  let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  (← caches).wpHyp.set (some ctx)
  return ctx

/-- The prepared hypothesis context with caller proofs transported to the current step. -/
def wpHypCtx (extra : Array Syntax) : TacticM Simp.Context := do
  refreshExtraCtx (← wpHypCtxBase extra)

/-- The goal `P.WP t x' Q G m n` from the arguments `a` of `P.WP t x Q G m n` and the simp result
`x'` of `x`: by its proof, else definitionally. -/
def wpRewrite (g : MVarId) (a : Array Expr) (r : Simp.Result) : MetaM MVarId := do
  applySimpResultToTarget g (mkAppN (mkConst wpN) a)
    (← congrAt (fun z => mkAppN (mkConst wpN) (a.set! 5 z)) a[5]! r)

/-- The program of a `WP` goal in normal form (lazily: its first command). -/
def wpSimp (g : MVarId) (extra : Array Syntax) : TacticM MVarId := g.withContext do
  let some a := wpArgs? (← instantiateMVars (← g.getType)) | return g
  let (ctx, procs) ← wpCtx extra
  let (r, _) ← Simp.main a[5]! ctx (methods := lazyMethods procs none)
  if r.expr == a[5]! then return g
  wpRewrite g a r

/-- The equations of the context that relate a field of a local to another term
(`m'.threads = m.threads`, `m'.current = t`: what a step keeps of the memory), and the Boolean
facts (`(G 1).2.mid = false`: the case of a ghost value's flag). -/
def fieldEqs (skip? : Option FVarId := none) : MetaM (Array Expr) := do
  let skipType? ← skip?.mapM fun f => do
    let ty ← f.getType
    instantiateMVars ty
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || skip? == some d.fvarId then continue
    let ty ← instantiateMVars d.type
    let some (_, l, r) := ty.eq? | continue
    if skipType? == some ty then continue
    if (r.isConstOf ``Bool.true || r.isConstOf ``Bool.false) && !l.hasExprMVar &&
        !(l.isConstOf ``Bool.true || l.isConstOf ``Bool.false) then
      out := out.push d.toExpr; continue
    let .const c _ := l.getAppFn | continue
    let .app _ obj := l | continue
    unless (← getProjectionFnInfo? c).isSome && obj.isFVar do continue
    out := out.push d.toExpr
  return out

/-- A stop's facts and side goals use the same current context equations. A fact being
normalized excludes its equation type, including duplicate proofs, so it cannot erase itself. -/
def wpFactCtx (extra : Array Syntax) (skip? : Option FVarId := none) : TacticM Simp.Context := do
  let ctx ← wpHypCtx extra
  let eqs ← localRewrites ((← fieldEqs skip?).map (·.fvarId!))
  Simp.mkContext (simpTheorems := ctx.simpTheorems.push eqs)
    (congrTheorems := ← getSimpCongrTheorems)

/-- An equation whose sides agree by the context's field equations alone (`fieldEqs`:
`m'.threads.size = m.threads.size` after a step that keeps `threads`, asked at each raw step): tried
before the arithmetic, which would read every fact of the context first. -/
def byFieldEqs (g : MVarId) : MetaM Bool := g.withContext do
  let t ← instantiateMVars (← g.getType)
  unless t.isAppOfArity ``Eq 3 do return false
  let eqs ← fieldEqs
  if eqs.isEmpty then return false
  let ctx ← Simp.mkContext (simpTheorems := #[← localRewrites (eqs.map (·.fvarId!))])
    (congrTheorems := ← getSimpCongrTheorems)
  let (r, _) ← fsimp t ctx
  let some (_, a, b) := r.expr.eq? | return false
  unless a == b do return false
  (← applySimpResultToTarget g t r).refl
  return true

/-- The forms of a side goal that a hypothesis may have: as stated, and with the projections of
structure values reduced (as the context at entry, `evalFsym`; a stop's hypothesis keeps its
folded form, `proto.inv G m`). -/
def goalForms (g : MVarId) : MetaM (Array Expr) := do
  let t0 ← instantiateMVars (← g.getType)
  let t ← reduceProjs t0
  return if t == t0 then #[t0] else #[t0, t]

/-- `t` is the type of the hypothesis `d` up to reducible unfolding (state kept on success). A
stop's hypothesis that is a field of the protocol (`(proto w).inv G m`) also as its value
(`Inv G m`, the premise of a caller's lemma). -/
def hypIs (ts : Array Expr) (d : LocalDecl) : MetaM Bool := do
  let fits (ty : Expr) : MetaM Bool := ts.anyM fun t => do
    let s ← saveState
    if ← withReducibleAndInstances (isDefEq t ty) then return true
    s.restore
    return false
  if ← fits d.type then return true
  let ty ← instantiateMVars d.type
  unless (← structProjApp? ty).isSome do return false
  let ty' ← reduceProjs ty
  if ty' == ty then return false else fits ty'

/-- `g` by a hypothesis, up to reducible unfolding (unknowns of `g` may be fixed). -/
def wpAssumption (g : MVarId) : MetaM Bool := g.withContext do
  let ts ← goalForms g
  let ds := (← getLCtx).foldl (init := #[]) fun acc d => if d.isImplementationDetail then acc else acc.push d
  for d in ds.reverse do
    if ← hypIs ts d then
      g.assign d.toExpr; return true
  return false

/-- `g` by a hypothesis of the same predicate whose arguments are equal up to unfolding, each
compared on its own (a ghost value `gOut 0` and its value `(⟨.out, rnil, rnil⟩, .work 0)` that a
protocol's `init` fixed; an unknown of `g` takes the hypothesis's value); the predicate itself is
not unfolded. Not for the logic's connectives and comparisons (the arithmetic's). -/
def wpAssumptionArgs (g : MVarId) : MetaM Bool := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let .const c _ := t.getAppFn | return false
  if [``Eq, ``Ne, ``HEq, ``Iff, ``And, ``Or, ``Not, ``LE.le, ``LT.lt, ``Exists].contains c then
    return false
  let args := t.getAppArgs
  -- (the newest first: an unknown takes the current state's value)
  for d in (← propHyps).reverse do
    let ty ← instantiateMVars d.type
    unless ty.getAppFn.isConstOf c && ty.getAppNumArgs == args.size do continue
    let s ← saveState
    if ← (args.zip ty.getAppArgs).allM fun (a, b) =>
        if a.hasExprMVar then isDefEq a b else withNewMCtxDepth (isDefEq a b) then
      g.assign (← mkExpectedTypeHint d.toExpr (← instantiateMVars t))
      return true
    s.restore
  return false

/-- An automatic argument (`(h : T := by tac)`): its tactic. -/
def runAutoParam (g : MVarId) : TacticM Bool := do
  let ty ← g.getType
  let some (.const decl _) := ty.getAutoParamTactic? | return false
  let .ok stx := Lean.Elab.evalSyntaxConstant (← getEnv) (← getOptions) decl | return false
  let g ← g.replaceTargetDefEq ty.appFn!.appArg!
  closeWith g stx

/-- A thread triple (a `MemM` segment of a run). -/
def isSegment (t : Expr) : Bool :=
  t.isAppOfArity ``FTTriple 4 || t.isAppOfArity ``FTTotalTriple 4

/-- Does `e` mention a `WP`? -/
def hasWP (e : Expr) : Bool := (e.find? (·.isConstOf wpN)).isSome

/-- Does `e` mention a step's run (`(x.run m).run = …`: a hypothesis kept as it is)? -/
def hasRun (e : Expr) : Bool :=
  (e.find? fun e => e.isAppOf ``StateT.run || e.isAppOf ``ExceptT.run).isSome

/-- Is `e` a step's error outcome, `(x.run m).run = some (.error e)`? -/
def isErrRun (e : Expr) : Bool :=
  match e.consumeMData.eq? with
  | some (_, l, r) =>
    l.consumeMData.isAppOf ``ExceptT.run && r.consumeMData.isAppOfArity ``Option.some 2 &&
      r.consumeMData.appArg!.consumeMData.isAppOf ``Except.error
  | none => false

/-- Is `e` the outcome of a memory step, `(x.run m).run = _`? -/
def isStepRun (e : Expr) : Bool :=
  match e.consumeMData.eq? with
  | some (_, l, _) =>
    let l := l.consumeMData
    l.isAppOf ``ExceptT.run && l.appArg!.consumeMData.isAppOf ``StateT.run
  | none => false

/-- A connective that a hypothesis is split at: `∧`, `∃`, `∨`. -/
def isCompound (t : Expr) : Bool :=
  t.isAppOfArity ``And 2 || t.isAppOfArity ``Exists 2 || t.isAppOfArity ``Or 2

/-- A caller's lemma's proposition `p` (a run lemma's run premise, a chain lemma's conclusion) is
the walk's `h`: up to reducible unfolding, the instances' too (`(1 : BitVec 32)` is `1#32`), else
argument by argument, a closed value (of an inductive type other than the memory) by unfolding: a
protocol's pointer `dPtr` and the walk's `⟨some 0, 0⟩`. A command or predicate itself is not
unfolded: a lemma of one step is no lemma of another. The unknowns of a failed match are the
caller's to restore. -/
partial def matchNormal (p h : Expr) : MetaM Bool := do
  let p := (← instantiateMVars p).consumeMData
  let h := (← instantiateMVars h).consumeMData
  if ← withReducibleAndInstances (isDefEq p h) then return true
  -- (under a binder, the body of an `∃`)
  if let (.lam n t b bi, .lam _ t' b' _) := (p, h) then
    unless ← withReducibleAndInstances (isDefEq t t') do return false
    return ← withLocalDecl n bi t fun x => matchNormal (b.instantiate1 x) (b'.instantiate1 x)
  if let .const c _ := p.getAppFn then
    if p.isApp && h.getAppFn.isConstOf c && p.getAppNumArgs == h.getAppNumArgs then
      if ← (p.getAppArgs.zip h.getAppArgs).allM fun (a, b) => matchNormal a b then return true
  if [p, h].any fun e => e.hasExprMVar || e.hasFVar || e.hasLooseBVars then return false
  let .const T _ := (← whnfR (← inferType p)).getAppFn | return false
  unless T != ``Zig.Mem && (← getEnv).find? T matches some (.inductInfo _) do return false
  isDefEq p h

/-- An assertion at a resource, `X r` (a segment's post at the holder's resource, a lock's
resource `L.R G r`): `(X, r)`. -/
def assnAt? (t : Expr) : MetaM (Option (Expr × Expr)) := do
  let t := t.consumeMData
  unless t.isApp do return none
  unless (← whnfR (← inferType t.appArg!)).isConstOf ``Zig.Res do return none
  return some (t.appFn!, t.appArg!)

/-- `X r` by a hypothesis `Y r` whose assertion has the atoms of `X`, each once: equal up to
reducible unfolding, else an atom of the same head with provably equal arguments (`proveEq`: a
stored value that the facts give, `a + 1` for `BitVec.ofNat 32 (k + 1)`); `Y`'s atoms rewritten
by those equations, then reordered (`acEq`). An atom of `X` with unknowns (a premise of a
caller's lemma, `bytesAt cPtr ?A S K ?bs` of a protocol's start) first uses existing matches
across the whole context. Only then may a second pass infer unknowns with `matchArgs` and
check remaining equalities with `proveEq`. Each source occurrence has its own equality;
rewriting one never rewrites another occurrence of the same expression. The
resource may be an unknown too, and `Y`'s atoms are unfolded as `X`'s (`bext` is `bauth … one`). -/
def assnByHyp (g : MVarId) (X r : Expr) : TacticM Bool := g.withContext do
  -- The existing cached simp context may create auxiliaries: prepare it before rollback.
  discard <| arithSimpCtx
  -- One target and checked equality per source occurrence, in source order.
  let pair (mixed : Bool) (xs ys : Array Expr) : TacticM (Option (Array (Expr × Expr))) := do
    unless ys.size == xs.size do return none
    let mut rest := Array.range ys.size
    let mut out : Array (Option (Expr × Expr)) := ys.map fun _ => none
    for a in xs do
      let a ← instantiateMVars a
      if let some i ← rest.findIdxM? fun j => return a == ys[j]! ||
          (← withNewMCtxDepth (withReducibleAndInstances (isDefEq a ys[j]!))) then
        let j := rest[i]!
        let b := ys[j]!
        let pf ← mkExpectedTypeHint (← mkEqRefl b) (← mkEq b a)
        out := out.set! j (some (a, pf))
        rest := rest.eraseIdx! i
        continue
      let mut found := false
      for i in [0:rest.size] do
        let j := rest[i]!
        let b := ys[j]!
        unless b.getAppFn == a.getAppFn do continue
        -- (an exception reaches the per-hypothesis restore below)
        let s ← saveState
        let restoreArith ← (← caches).saveArith
        if a.hasExprMVar then
          if ← isDefEq a b then
            let a' ← instantiateMVars a
            let pf ← mkExpectedTypeHint (← mkEqRefl b) (← mkEq b a')
            out := out.set! j (some (a', pf))
            rest := rest.eraseIdx! i; found := true; break
        else if let some pf ← proveEq b a then
          out := out.set! j (some (a, pf))
          rest := rest.eraseIdx! i; found := true; break
        s.restore
        restoreArith
      if mixed && !found && a.hasExprMVar then
        for i in [0:rest.size] do
          let j := rest[i]!
          let b := ys[j]!
          unless b.getAppFn == a.getAppFn do continue
          let s ← saveState
          let restoreArith ← (← caches).saveArith
          if ← matchArgs a b then
            let a' ← instantiateMVars a
            if let some pf ← proveEq b a' then
              out := out.set! j (some (a', pf))
              rest := rest.eraseIdx! i; found := true; break
          s.restore
          restoreArith
      unless found do return none
    return out.mapM (m := Option) id
  -- (each hypothesis's assertion, unfolded once for both passes)
  let mut hyps := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some (Y0, r') ← assnAt? (← instantiateMVars d.type) | continue
    let some (rU, Y) ← observing? do
        let rU : Simp.Result ← if X.hasExprMVar then unfoldLeaves Y0 else pure { expr := Y0 }
        return (rU, ← if X.hasExprMVar then reduceProjs rU.expr else pure rU.expr)
      | continue
    hyps := hyps.push (d, r', rU, Y)
  for mixed in (if X.hasExprMVar then [false, true] else [false]) do
    for (d, r', rU, Y) in hyps do
      let s ← saveState
      let restoreArith ← (← caches).saveArith
      try
        unless r' == r || (r.hasExprMVar && (← isDefEq r r')) do throwError "resource"
        let U := rU.expr
        let ys := atoms Y
        let some paired ← pair mixed (atoms X) ys | throwError "atoms"
        let X ← instantiateMVars X
        let targets ← paired.mapM fun entry => instantiateMVars entry.1
        let proofs ← paired.mapM fun entry => instantiateMVars entry.2
        let byAtoms ← if proofs.isEmpty then mkEqRefl (mkConst empN) else do
          let mut e := proofs.back!
          for i in (List.range (proofs.size - 1)).reverse do
            e ← mkCongr (← mkCongrArg (mkConst sepN) proofs[i]!) e
          pure e
        let e ← mkEqTrans (← acEq Y (sepOf ys)) byAtoms
        let e ← mkEqTrans e (← acEq (sepOf targets) X)
        -- (`Y0` unfolded, its projections reduced: with proofs, `unfoldLeaves`,
        -- `reduceProjsEq`)
        let rY ← rU.mkEqTrans (← reduceProjsEq U (reduced := some Y))
        g.assign (← mkEqMP (← mkCongrFun e r') (← mpResult (← Simp.mkCongrFun rY r') d.toExpr))
        return true
      catch _ => s.restore; restoreArith
  return false

/-- A hypothesis `h` of a stop normalized: caller simp terms and ghost values' lemmas, then
data components (`(gH x r).2` after `upd_snd`). Context equations are used after forwarding
the original fact. `keepOriginal` also keeps its compound's original leaf evidence. The fact's
local, the goal, and whether the simp terms changed the fact (a reduction of its projections
alone does not). -/
def wpNorm (g : MVarId) (h : FVarId) (extra : Array Syntax) (fields := false)
    (keepOriginal := false) :
    TacticM (Option (FVarId × MVarId × Bool)) :=
  g.withContext do
  let ty ← instantiateMVars (← h.getType)
  let ctx ← if fields then wpFactCtx extra (some h) else wpHypCtx extra
  let (r, _) ← fsimp ty ctx (simprocs := #[← Simp.getSimprocs])
  let changed := r.expr != ty || r.expr.isFalse
  let (g, h) ← if !changed then pure (g, h) else
    if keepOriginal && !r.expr.isFalse then
      let known := (← getLCtx).foldl (init := none) fun acc d =>
        if !d.isImplementationDetail && d.type == r.expr then some d.fvarId else acc
      if let some h' := known then pure (g, h') else
        -- Normalize before adding a copy: its own equation stays excluded from the context.
        let some (pf, ty') ← Lean.Meta.applySimpResult g (mkFVar h) ty r true | return none
        let (h', g') ← (← g.assert (← h.getUserName) ty' pf).intro1P
        pure (g', h')
    else
      let some (h', g') ← applySimpResultToLocalDecl g h r true | return none
      pure (g', h')
  g.withContext do
  let ty ← instantiateMVars (← h.getType)
  let r ← reduceProjsEq ty (data := true) (eta := true)
  if r.expr == ty then return some (h, g, changed)
  let (h, g) ← replaceHyp g h r
  return some (h, g, changed)

/-- (A conjunction with) a comparison of numbers (`Nat`, `Int`, `BitVec`). -/
partial def isArithFact (c : Expr) : MetaM Bool := do
  let c ← whnfR c
  if c.isAppOfArity ``And 2 then return (← isArithFact c.appFn!.appArg!) || (← isArithFact c.appArg!)
  for (n, k) in [(``Eq, 3), (``LE.le, 4), (``LT.lt, 4), (``Ne, 3)] do
    if c.isAppOfArity n k then
      let t ← whnfR (c.getArg! 0)
      return t.isConstOf ``Nat || t.isConstOf ``Int || t.isAppOfArity ``BitVec 1
  return false

/-- A caller's lemma that gives facts to the arithmetic (`wpForward`): it has a premise, and its
conclusion is an arithmetic fact (`isArithFact`). -/
def isForwardRule (ty : Expr) : MetaM Bool := withNewMCtxDepth do
  let (args, _, concl) ← forallMetaTelescope ty
  unless ← args.anyM (fun a => do isProp (← inferType a)) do return false
  isArithFact (← instantiateMVars concl)

/-- A run lemma (`wpRunFacts`): a premise is a step's run (`hasRun`). -/
def isRunRule (ty : Expr) : MetaM Bool := withNewMCtxDepth do
  let (args, _, _) ← forallMetaTelescope ty
  args.anyM fun a => return hasRun (← instantiateMVars (← inferType a))

/-- The hypothesis `h` as the premise of a lemma with the arguments `args` that it is: the first
proposition, or (`run`) the first premise with a run that matches it (`matchNormal`; another
premise may name a run too, a decode `(intOfBytes …).run = …`). -/
def assignPremise (args : Array Expr) (h : FVarId) (run : Bool) : MetaM Bool := do
  let hty ← instantiateMVars (← h.getType)
  for a in args do
    let ty ← instantiateMVars (← inferType a)
    unless ← if run then pure (hasRun ty) else isProp ty do continue
    let s ← saveState
    if ← if run then matchNormal ty hty else withReducible (isDefEq ty hty) then
      a.mvarId!.assign (mkFVar h)
      return true
    s.restore
    unless run do return false
  return false

/-- The proof `u args` of a lemma whose premises are proved, if its conclusion is determined and
not a hypothesis yet; an exception otherwise. -/
def forwarded (u : Expr) (args : Array Expr) : MetaM Expr := do
  let pf ← instantiateMVars (mkAppN u args)
  if pf.hasExprMVar then throwError "undetermined"
  let ty ← instantiateMVars (← inferType pf)
  if ← (← getLCtx).anyM fun d => return d.type == ty then throwError "known"
  return pf

/-- The lemma `u` with the hypothesis `h` as its premise (`assignPremise`), its other premises
hypotheses (`wpAssumption`): the proof (`forwarded`; the state restored if there is none). -/
def forwardAt? (u : Expr) (h : FVarId) (run := false) : MetaM (Option Expr) := do
  let s ← saveState
  try
    let (args, _, _) ← forallMetaTelescope (← inferType u)
    unless ← assignPremise args h run do throwError "premise"
    for a in args do
      if ← a.mvarId!.isAssigned then continue
      unless ← isProp (← inferType a) do continue
      unless ← wpAssumption a.mvarId! do throwError "premise"
    return some (← forwarded u args)
  catch _ => s.restore; return none

/-- A forwarded equality may replace the hypothesis it came from. Follow the existing
substitution map before reading that local again. A recorded non-local proof was consumed by
substitution; an unexplained missing local remains an error. -/
def wpCurrentHyp? (h : FVarId) : MetaM (Option FVarId) := do
  let lctx ← getLCtx
  if lctx.contains h then return some h
  let e := (← refreshSubsts (mkFVar h)).consumeMData
  if hasFVarOutside lctx e then
    throwError "unresolved WP hypothesis after substitution"
  if let some f := substLocal? e then return some f
  unless ← isProof e do throwError "substituted WP hypothesis is not a proof"
  return none

/-- **Forward facts** (`forward`): each caller's lemma whose first premise is the new hypothesis
`h` of a `WP` walk (a protocol's `Shape X m` at a stop), whose other premises are hypotheses, and
whose conclusion is then determined: that conclusion as a new hypothesis, split (`destruct`). -/
def wpForward (g : MVarId) (h : FVarId) : TacticM (Option MVarId) := do
  let lemmas ← (← caches).forward.get
  if lemmas.isEmpty then return some g
  let mut g := g
  for u in lemmas do
    let some h ← g.withContext (wpCurrentHyp? h) | return some g
    let s ← saveState
    -- (`some none`: a fact that closes the goal, `False` after `wpNorm`)
    let g' : Option (Option MVarId) ← g.withContext do
      try
        let some pf ← forwardAt? (← refreshUser u) h | throwError "premise"
        let ty ← inferType pf
        trace[fsym] "forward: {ty}"
        let (h', g') ← (← g.assert `hf ty pf).intro1P
        -- (normalized as the hypothesis it comes from: `wpNorm`)
        let some (h', g', _) ← wpNorm g' h' #[] | return some none
        return some (some (← destruct g' h'))
      catch _ => pure none
    match g' with
    | some (some g') => g := g'
    | some none => return none
    | none => s.restore
  return some g

/-- The conclusion of a caller's lemma that closes side goals of a `WP` walk (`wpChain`): a
proposition other than an equation, a negation or a constant (those are simp terms). -/
def isChainConcl (concl : Expr) : MetaM Bool := do
  unless ← isProp concl do return false
  let c := concl.consumeMData
  return !(c.isAppOf ``Eq || c.isAppOf ``Iff || c.isAppOf ``HEq || c.isAppOf ``Ne ||
    c.isAppOf ``Not || c.isConstOf ``True || c.isConstOf ``False || c.getAppFn.isMVar)

/-- A caller's lemma that concludes an equation and closes side goals (`wpChain`): every one in a
sequential walk; in a `WP` walk one with a premise that is no equation (the bytes of a word from
the protocol's invariant, `Inv G m → curBytes m b o 4 = Enc.encode s`), which the simp terms'
discharger does not prove. The others only rewrite (simp terms). -/
def isChainEq (sequential : Bool) (ty : Expr) : MetaM Bool := withNewMCtxDepth do
  let (args, _, concl) ← forallMetaTelescope ty
  unless (← instantiateMVars concl).consumeMData.isAppOfArity ``Eq 3 do return false
  if sequential then return true
  args.anyM fun a => do
    let t ← instantiateMVars (← inferType a)
    return (← isProp t) && !t.consumeMData.isAppOfArity ``Eq 3

/-- A caller's closed Boolean fact `b = true` or `b = false` (no binders, no unknowns), such as a
lock's word `hP.wordAt hi : m.wordAt p = true`: a hypothesis of the walk (`evalFsym`), where a
rule's guard (an autoParam's `assumption`) finds it, besides a simp term. -/
def isBoolFact (ty : Expr) : MetaM Bool := do
  let ty ← instantiateMVars ty
  if ty.hasExprMVar then return false
  let some (α, _, r) := ty.consumeMData.eq? | return false
  return α.isConstOf ``Bool && (r.isConstOf ``Bool.true || r.isConstOf ``Bool.false)

/-- Filter a current local function by its final conclusion's stable head before allocating
its argument unknowns. A bound predicate is not a wildcard; a current free predicate stays
eligible. The caller still unifies the entire conclusion, including every argument. -/
def wpLocalHead (ty goal : Expr) : MetaM Bool := do
  let lctx ← getLCtx
  let stable (e : Expr) := match e with
    | .const _ _ => true
    | .fvar f => lctx.contains f
    | _ => false
  unless stable goal do return false
  forallTelescope ty fun _ concl => do
    let head := (← whnfR (← instantiateMVars concl)).consumeMData.getAppFn
    unless stable head do return false
    withReducible (isDefEq head goal)

/-- A fact `h` of a stop normalized with the context equations (`wpNorm`, `fields`), its original
evidence kept, and a changed result forwarded (`wpForward`). `none` if the goal closed; else
whether the fact changed, its current local (`none`: consumed by substitution), the goal. -/
def wpNormFields (g : MVarId) (h : FVarId) (extra : Array Syntax) :
    TacticM (Option (Bool × Option FVarId × MVarId)) := do
  let some (h', g, changed) ← wpNorm g h extra (fields := true) (keepOriginal := true)
    | return none
  let some g ← if changed then wpForward g h' else pure (some g) | return none
  return some (changed, ← g.withContext (wpCurrentHyp? h'), g)

/-- `l = r` fixes its unknowns by unification alone: a side is an unknown, or both sides are the
same constructor whose arguments again fix theirs (`(?x, ?y) = (a, b)`). A side that is a
definition whose value is a constructor's application (a ghost value `gJoin ?rp`, defined as
`(⟨.out, rp, rnil⟩, .joins)`) is compared by that value: the constructor's arguments are then what
fix the unknowns. Never through another function, which need not be injective: `f ?v = f a` would
commit `?v := a` where a later fact (`?v = b` with `f a = f b`) fixes another value. -/
partial def eqFixesUnknowns (l r : Expr) : MetaM Bool := do
  if l.isMVar || r.isMVar || !(l.hasExprMVar || r.hasExprMVar) then return true
  let isCtor (e : Expr) : MetaM Bool := do
    let .const c _ := e.getAppFn | return false
    return (← getEnv).find? c matches some (.ctorInfo _)
  -- (a definition's value, once: definitions without recursion unfold to a term without them).
  -- Only a value that keeps every unknown of the application: an argument the value drops
  -- (`def gK (r q) := (⟨.out, r, rnil⟩, .joins)`, `gK ?r ?q`) is not fixed by the equation,
  -- though unifying the applications would commit it.
  let byValue (e : Expr) : MetaM Expr := do
    if ← isCtor e then return e
    let some e' ← delta? e | return e
    let e' := e'.headBeta
    unless ← isCtor e' do return e
    let kept ← getMVars e'
    return if (← getMVars e).all kept.contains then e' else e
  let l ← byValue l
  let r ← byValue r
  let .const c _ := l.getAppFn | return false
  unless r.getAppFn.isConstOf c && l.getAppNumArgs == r.getAppNumArgs do return false
  unless ← isCtor l do return false
  l.getAppArgs.zip r.getAppArgs |>.allM fun (a, b) => eqFixesUnknowns a b

/-- A proposition `if c then a else b` from its two cases (`wpGoal`). -/
theorem ite_of_cases {c : Prop} [Decidable c] {a b : Prop} (ha : c → a) (hb : ¬c → b) :
    if c then a else b := by
  split
  · next h => exact ha h
  · next h => exact hb h

mutual

/-- Split a hypothesis of a stop: `∧`, `∃` (a product witness by its components), `∨` by cases;
the rest by `destruct` (equations substituted, user definitions unfolded). The equation of a
step's run (`(x.run m).run = …`) stays. -/
partial def wpSplit (g : MVarId) (h : FVarId) (keep := false) : TacticM (List MVarId) :=
  g.withContext do
  let some h ← wpCurrentHyp? h | return [g]
  let ty0 ← instantiateMVars (← h.getType)
  let ty ← whnfR ty0
  if hasRun ty && !isCompound ty then
    -- (a step's run inside a fact gives its facts as one that a rule introduces, `wpHyp`)
    return ← if !keep && isStepRun ty then wpRunFacts g h #[] else pure [g]
  -- (`keep`: a hypothesis of the context or of a stop, a protocol's invariant `P.inv G m`: the
  -- parts of a copy, the fact stays whole, the hypothesis of the protocol's lemmas)
  if keep then
    -- (a protocol's invariant `proto.inv G m`: the projection of its structure value, as the
    -- hypotheses at entry, `evalFsym`)
    let r? : Option Simp.Result ←
      if ty.isAppOfArity ``And 2 || ty.isAppOfArity ``Exists 2 then pure (some { expr := ty })
      else if let .const c _ := ty0.getAppFn then
        (if (← isLibrary c) && (← getProjectionFnInfo? c).isNone then pure none else unfold1Eq? ty0)
      else pure none
    if let some r := r? then
      let w ← whnfR r.expr
      if w.isAppOfArity ``And 2 || w.isAppOfArity ``Exists 2 then
        let (h', g') ← (← g.assert `hu r.expr (← mpResult r (mkFVar h))).intro1
        return ← g'.withContext (wpSplit g' h')
  if ty.isAppOfArity ``Or 2 then
    let gs ← g.cases h
    return ← eachBranch gs.toList (·.mvarId) fun sg => wpSplit sg.mvarId sg.fields[0]!.fvarId!
  -- an assertion's `if` at a resource (the join of a segment's branches, `joinPosts`): by cases
  -- on its condition, the hypothesis the branch's assertion
  if ty.getAppFn.isConstOf ``ite && ty.getAppNumArgs ≥ 5 then
    let a := ty.getAppArgs
    let (c, inst, x, y) := (a[1]!, a[2]!, a[3]!, a[4]!)
    let (sp, sn) ← g.byCases c `hb
    return ← eachBranch [(sp, true), (sn, false)] (·.1.mvarId) fun (sg, pos) => do
      let g' ← sg.mvarId.withContext do
        let mut eq ← mkAppOptM (if pos then ``if_pos else ``if_neg) #[c, inst, some (.fvar sg.fvarId), none, x, y]
        for r in a.extract 5 a.size do eq ← mkCongrFun eq r
        let tyNew := mkAppN (if pos then x else y) (a.extract 5 a.size) |>.headBeta
        let res ← sg.mvarId.replaceLocalDecl h tyNew eq
        pure (res.mvarId, res.fvarId)
      wpHyp g'.1 g'.2 #[]
  if ty.isAppOfArity ``And 2 then
    let gs ← g.cases h
    let some sg := gs[0]? | return []
    let f1 := sg.fields[1]!.fvarId!
    return ← eachBranch (← wpSplit sg.mvarId sg.fields[0]!.fvarId!) id fun g' => do
      -- (a substitution of the first part renames the second: `liveFVar?`)
      let some f ← liveFVar? g' f1 | pure [g']
      wpSplit g' f
  if ty.isAppOfArity ``Exists 2 then
    let gs ← g.cases h
    let some sg := gs[0]? | return []
    return ← wpSplit sg.mvarId sg.fields[1]!.fvarId!
  -- an assertion at a resource with a fact or an existential inside (a segment's post `Q₀ a ⋆ F`
  -- of the step's rule): the fact first (`acEq`), then split by `sep_lift`/`sep_ex`
  if let some (Y, r) ← assnAt? ty0 then
    let ats := atoms Y
    let isFact (a : Expr) := a.isAppOfArity liftN 1 || a.isAppOfArity exN 2
    if let some i := ats.findIdx? isFact then
      let Y' := mkSep ats[i]! (sepOf (ats.eraseIdx! i))
      unless Y.consumeMData.isAppOfArity sepN 2 && isFact Y.consumeMData.appFn!.appArg! do
        let e ← acEq Y Y'
        let res ← g.replaceLocalDecl h (mkApp Y' r) (← mkCongrFun e r)
        return ← wpHyp res.mvarId res.fvarId #[]
  -- a fact of a user structure (a protocol's `U G rX m`): it stays, its fields next to it
  -- (`destruct`), each normalized as a stop's hypothesis (the ghost values of a field's `Shape`:
  -- `wpNorm`)
  if let .const c _ := ty.getAppFn then
    let env ← getEnv
    if isStructure env c && !(← isLibrary c) && (← isClass? ty).isNone then
      -- the fields first, then each normalized and split (a split may substitute a local and
      -- rename the others: followed by `substs`)
      let mut g := g
      let mut fs := #[]
      for fn in getStructureFields env c do
        let some (f, g') ← g.withContext do
            let pf ← mkProjection (mkFVar h) fn
            let fty ← instantiateMVars (← inferType pf)
            if ← (← getLCtx).anyM fun d => return d.type == fty then return none
            some <$> (← g.assert fn fty pf).intro1
          | continue
        g := g'
        fs := fs.push f
      for f0 in fs do
        let some f ← liveFVar? g f0 | continue
        let some (fn, g', _) ← wpNorm g f #[] | return []
        let some g' ← wpForward g' fn | return []
        match ← g'.withContext (wpCurrentHyp? fn) with
        | none => g := g'
        | some fn =>
          let some (_, fn?, g') ← wpNormFields g' fn #[] | return []
          let some fn := fn? | do
            g := g'
            continue
          -- (the field stays folded, a premise of the protocol's lemmas: its copy is split)
          let (f', g'') ← g'.withContext do
            (← g'.assert (← fn.getUserName) (← instantiateMVars (← fn.getType)) (mkFVar fn)).intro1
          g ← destruct g'' f'
      return [g]
  let some g ← wpForward g h | return []
  let some h ← g.withContext (wpCurrentHyp? h) | return [g]
  let some (_, h?, g) ← wpNormFields g h #[] | return []
  let some h := h? | return [g]
  let normalized ← g.withContext do whnfR (← instantiateMVars (← h.getType))
  let compound ← g.withContext do
    if normalized.isAppOfArity ``And 2 || normalized.isAppOfArity ``Exists 2 ||
        normalized.isAppOfArity ``Or 2 ||
        (normalized.getAppFn.isConstOf ``ite && normalized.getAppNumArgs ≥ 5) then return true
    let .const c _ := normalized.getAppFn | return false
    return isStructure (← getEnv) c && !(← isLibrary c) && (← isClass? normalized).isNone
  if normalized != ty && compound then return ← wpSplit g h (keep := true)
  return [← destruct g h]

/-- The run lemma `u` at a step's outcome `h` (`assignPremise`): its other premises side goals of
the walk (`wpSides`: the invariant's facts in the context, the caller's lemmas), not only
hypotheses as in `forwardAt?`; the proof (`forwarded`; the state restored if there is none). With
`tests`, only a lemma whose other premises are tests `b = true` or `b = false` (`isBoolFact`: a
pointer that is not `undefined`, `ptrProject_runFacts`). -/
partial def forwardSides? (u : Expr) (h : FVarId) (extra : Array Syntax) (tests := false) :
    TacticM (Option Expr) := do
  let s ← saveState
  let restoreArith ← (← caches).saveArith
  try
    let (args, _, _) ← forallMetaTelescope (← inferType u)
    unless ← assignPremise args h true do throwError "premise"
    let mut prems := #[]
    for a in args do
      if ← a.mvarId!.isAssigned then continue
      let ty ← instantiateMVars (← a.mvarId!.getType)
      unless ← isProp ty do continue
      -- (the run of another step, an earlier store: a hypothesis or the lemma is not about `h`)
      if isStepRun ty then
        unless ← wpAssumption a.mvarId! do throwError "premise"
      else
        if tests then unless ← isBoolFact ty do throwError "premise"
        prems := prems.push a
    if prems.isEmpty then throwError "no side goals"
    unless (← wpSides (prems.map (·.mvarId!)).toList true (2 * prems.size) #[] extra stepBudget) ==
        some [] do
      throwError "premises"
    return some (← forwarded u args)
  catch _ => s.restore; restoreArith; return none

/-- **The facts of a step's run** `h : (x.run m).run = some (.ok (a, m'))` (it stays): each run
lemma (`@[fsym_run]`, the caller's `fsym [l]`) whose run premise is `h`, whose other premises are
hypotheses and whose conclusion is then determined and new; the conclusions, as one hypothesis
(`wpHyp`: normalized and split; an equation of a local substituted, `q = ⟨some m.blocks.size, 0⟩`
of an allocation, `c = 1` of a spawn). The other premises of a caller's lemma are side goals too
(`forwardSides?`: the invariant at `{ m with current := u }` by the caller's frame lemma), and at
an error outcome `h : (x.run m).run = some (.error e)` (an error premise, `WP.liftMem_native`)
those of every lemma (`Decodes` of a load from the invariant's bytes). Of a library lemma at a value,
the premises that are tests are side goals (`forwardSides?`). -/
partial def wpRunFacts (g : MVarId) (h : FVarId) (extra : Array Syntax) : TacticM (List MVarId) :=
  g.withContext do
  let lib ← (fsymRunExt.getState (← getEnv)).mapM fun n => (mkConstWithFreshMVarLevels n : MetaM _)
  let caller ← (← (← caches).runFwd.get).mapM fun u => (refreshUser u : MetaM _)
  let errRun := isErrRun (← instantiateMVars (← h.getType))
  let mut pfs : Array Expr := #[]
  for (u, sides) in lib.map (·, errRun) ++ caller.map (·, true) do
    let pf? ← forwardAt? u h (run := true)
    let pf? ← if pf?.isNone then forwardSides? u h extra (tests := !sides) else pure pf?
    let some pf := pf? | continue
    let ty ← inferType pf
    if ← pfs.anyM fun p => return (← inferType p) == ty then continue
    trace[fsym] "run fact: {ty}"
    pfs := pfs.push pf
  let some last := pfs.back? | return [g]
  let pf ← pfs.pop.foldrM (init := last) fun p acc => mkAppM ``And.intro #[p, acc]
  let (h', g') ← (← g.assert `hrun (← inferType pf) pf).intro1P
  wpHyp g' h' extra

/-- **Existential facts forwards** (`forwardEx`), before a stop of the walk: each caller's lemma
with an `∃` conclusion, on the newest hypothesis that is its first premise (the thread's part at
the current memory, not a stale one) if it was not tried on it, whose other premises the walk
proves (side goals, `wpSides`), and whose conclusion is new (a protocol's start
`∃ rM, rM.Plain ∧ P.inv … m` from the thread's part after its last store): the conclusion as a
new hypothesis, split (its witness a local that the caller's later terms take,
`fsym [loop_body _ _]`). `none` if no lemma applies. -/
partial def wpForwardEx (g : MVarId) (extra : Array Syntax) : TacticM (Option (List MVarId)) :=
  g.withContext do
  let c ← caches
  let lemmas ← c.forwardEx.get
  if lemmas.isEmpty then return none
  for h : k in [0:lemmas.size] do
    let u ← refreshUser lemmas[k]
    let s ← saveState
    -- the newest hypothesis that is the first premise
    let some (d, args, i) ← (do
        let (args, _, _) ← forallMetaTelescope (← inferType u)
        let some i ← args.findIdxM? fun a => do isProp (← inferType a) | return none
        let pty ← inferType args[i]!
        for d in (← propHyps).reverse do
          let s' ← saveState
          if ← withReducible (isDefEq pty (← instantiateMVars d.type)) then
            return some (d, args, i)
          s'.restore
        return none : TacticM _)
      | s.restore; continue
    if (← c.fwdTried.get).contains (k, d.fvarId) then s.restore; continue
    c.fwdTried.modify (·.insert (k, d.fvarId))
    let h0 ← IO.getNumHeartbeats
    let pf? ← try
          args[i]!.mvarId!.assign d.toExpr
          let prems ← args.filterM fun a => do
            return !(← a.mvarId!.isAssigned) && (← isProp (← a.mvarId!.getType))
          -- the assertions at a resource first (they fix the unknowns of the others: the bytes
          -- the thread owns), each by a hypothesis
          let mut rest := #[]
          for p in prems do
            let p := p.mvarId!
            if (← assnAt? (← instantiateMVars (← p.getType))).isSome then
              unless (← wpGoal p #[] extra stepBudget).isEmpty do throwError "assertion"
            else rest := rest.push p
          unless (← wpSides rest.toList true (2 * rest.size) #[] extra stepBudget) == some [] do
            throwError "premises"
          let pf ← instantiateMVars (mkAppN u args)
          if pf.hasExprMVar then throwError "undetermined"
          let ty ← instantiateMVars (← inferType pf)
          if ← (← getLCtx).anyM fun d => return d.type == ty then throwError "known"
          pure (some pf)
        catch _ => pure none
    trace[fsym.prof] "forward ∃ {pf?.isSome} {((← IO.getNumHeartbeats) - h0) / 1000}"
    if let some pf := pf? then
      trace[fsym] "forward ∃: {← inferType pf}"
      let (hn, g') ← (← g.assert `hfwd (← inferType pf) pf).intro1P
      return some (← wpHyp g' hn extra)
    s.restore
  return none

/-- A new hypothesis of a stop: normalized by the caller's simp terms and the ghost values'
lemmas (`upd_self`), then split; a step's run gives its facts (`wpRunFacts`). -/
partial def wpHyp (g : MVarId) (h : FVarId) (extra : Array Syntax) : TacticM (List MVarId) :=
  g.withContext do
  let ty ← instantiateMVars (← h.getType)
  if hasRun ty then
    -- (a fact that names a run among others, a decode `(intOfBytes …).run = …`: split)
    if isCompound (← whnfR ty) then return ← wpSplit g h
    if isStepRun ty || !ty.isAppOfArity ``Eq 3 then return ← wpRunFacts g h extra
    -- (a pure step's run, `WP.liftMem_liftR`: the caller's simp terms may give it, `square_run`,
    -- its value then an equation, its error `False`)
    let some (h, g, _) ← wpNorm g h extra | return []
    if hasRun (← g.withContext do instantiateMVars (← h.getType)) then
      return ← wpRunFacts g h extra
    return ← wpSplit g h
  let some (h, g, _) ← wpNorm g h extra | return []
  let some g ← wpForward g h | return []
  let some h ← g.withContext (wpCurrentHyp? h) | return [g]
  let original := h
  let some (changed, h?, g) ← wpNormFields g h extra | return []
  let equation? ← match h?, changed with
    | some h, true => g.withContext do
      return if (← instantiateMVars (← h.getType)).eq?.isSome then some h else none
    | _, _ => pure none
  -- A retained whole equation can erase a leaf via fieldEqs. Preserve its substitution,
  -- proof-locally through raw branches, without a second compound decomposition.
  let g ← match equation? with
    | none => pure g
    | some h => g.withContext do
      g.assert `hnormalized (← h.getType) (mkFVar h)
  let gs ← match ← g.withContext (wpCurrentHyp? original) with
    | none => pure [g]
    | some original => wpSplit g original (keep := true)
  if equation?.isNone then return gs
  eachBranch gs id fun g => do
    let (h, g) ← g.intro1P
    return [← destruct g h]

/-- A proposition of a run: introduced (a hypothesis split), an `∃` with an unknown witness, an
`∧` part by part (the part without a run first: it may fix a witness), a `WP` walked, else an
atom (`wpAtom`). The goals left. -/
partial def wpGoal (g : MVarId) (user : Array Expr) (extra : Array Syntax) (fuel : Nat)
    (noCases := false) :
    TacticM (List MVarId) := g.withContext do
  if ← g.isAssigned then return []
  let t0 ← instantiateMVars (← g.getType)
  let t ← whnfR t0
  if (wpArgs? t).isSome then
    if noCases then
      if ← wpAssumption g then return []
      return [g]
    let g ← if t == t0 then pure g else g.replaceTargetDefEq t
    return ← wpWalk g user extra fuel
  if let .forallE _ ty _ _ := t then
    let g ← if t == t0 then pure g else g.replaceTargetDefEq t
    let (h, g) ← g.intro1P
    if noCases then return ← wpGoal g user extra fuel noCases
    let tyi ← whnfR (← instantiateMVars ty)
    if tyi.isAppOfArity ``Prod 2 then
      let gs ← g.cases h
      return ← gs.toList.flatMapM (wpGoal ·.mvarId user extra fuel noCases)
    if ← isProp ty then
      return ← eachBranch (← wpHyp g h extra) id (wpGoal · user extra fuel noCases)
    return ← wpGoal g user extra fuel noCases
  if t.isAppOfArity ``Exists 2 then
    -- (an unreachable case needs no witness)
    if ← refute g then return []
    -- (the whole `∃` by a lemma that concludes one, whose premises fix its witness: the messages
    -- of a location decode by the caller's fact of the invariant)
    if !hasWP t then
      if ← wpChain g user extra fuel noCases then return []
    let (β, p) := (t.getArg! 0, t.getArg! 1)
    let w ← mkFreshExprMVar β
    let g' ← mkFreshExprSyntheticOpaqueMVar (mkApp p w).headBeta
    g.assign (← mkAppOptM ``Exists.intro #[β, p, w, g'])
    let left ← wpGoal g'.mvarId! user extra fuel noCases
    -- a witness that the proof does not need (a case closed by a contradiction): any
    if !(← w.mvarId!.isAssigned) &&
        !(← left.anyM fun m => return ((← m.getType).find? (· == w)).isSome) then
      -- In `∃ g, (∃ i, g = some i) ∧ next g`, the inner proof is closed but
      -- its witness now occurs in the outer metavariable. Let the continuation
      -- determine it before choosing any default.
      if t.hasExprMVar && (← getMVars t).contains w.mvarId! then
        (← caches).wpWitnesses.modify (·.insert w.mvarId!)
      else if let some d ← (try some <$> mkDefault β catch _ => pure none) then
        w.mvarId!.assign d
    return left
  if t.isAppOfArity ``And 2 then
    let a ← mkFreshExprSyntheticOpaqueMVar (t.getArg! 0)
    let b ← mkFreshExprSyntheticOpaqueMVar (t.getArg! 1)
    g.assign (← mkAppM ``And.intro #[a, b])
    let (x, y) := if hasWP (t.getArg! 0) then (b, a) else (a, b)
    let tx ← instantiateMVars (← x.mvarId!.getType)
    let unknowns := tx.hasExprMVar
    let s0 ← saveState
    let walk0 ← (← caches).saveWalk
    let lx ← wpGoal x.mvarId! user extra fuel noCases
    let ly ← wpGoal y.mvarId! user extra fuel noCases
    -- (a first part left with unknowns that the second part fixed: again, `L.ph (g' ?r) = .holds`
    -- before `L.part (g' ?r) = L.part (G t)`)
    let lx ← if unknowns && !lx.isEmpty then eachBranch lx id (wpGoal · user extra fuel noCases)
      else pure lx
    let left := lx ++ ly
    -- (a first part with unknowns that a fact fixed wrongly, left with goals: the second part
    -- first, if that leaves fewer goals and none with an unknown; `proto.fin ?g` took a fact of
    -- another thread's ghost value, `proto.inv (upd G' t ?g) m'` gives the thread's own. Not
    -- for a part with a walk, which is walked once.)
    if !unknowns || left.isEmpty then return left
    let ty ← y.mvarId!.getType
    if hasWP (← instantiateMVars ty) then return left
    -- Even a solved first part can have fixed a shared witness too eagerly. In
    -- `∃ k, k = 2 ∧ I k`, a fact `I n` can supply `n` with `n = 2` by arithmetic.
    -- Retry only if the two parts shared an unknown before the first attempt.
    if lx.isEmpty then
      let ms := (tx.collectMVars {}).result
      unless (ty.collectMVars {}).result.any ms.contains do return left
    let sA ← saveState
    let walkA ← (← caches).saveWalk
    s0.restore
    walk0
    let other? ← try
        let ly ← wpGoal y.mvarId! user extra fuel noCases
        let lx ← wpGoal x.mvarId! user extra fuel noCases
        let l := ly ++ lx
        if l.length < left.length &&
            !(← l.anyM fun m => return (← instantiateMVars (← m.getType)).hasExprMVar) then
          pure (some l)
        else pure none
      catch _ => pure none
    if let some l := other? then return l
    sA.restore
    walkA
    return left
  if t.isConstOf ``True then g.assign (mkConst ``True.intro); return []
  -- a proposition by cases (`if b then P.inv G₁ m' ∧ … else …` of a stop's result, `WP.futexWaitC`):
  -- each case with its condition as a hypothesis (the whole proposition a hypothesis: that one)
  if t.isAppOfArity ``ite 5 && (← isProp t) then
    if ← wpAssumption g then return []
    let (c, inst, a, b) := (t.getArg! 1, t.getArg! 2, t.getArg! 3, t.getArg! 4)
    let ha ← mkFreshExprSyntheticOpaqueMVar (← mkArrow c a)
    let hb ← mkFreshExprSyntheticOpaqueMVar (← mkArrow (mkNot c) b)
    g.assign (mkAppN (mkConst ``ite_of_cases) #[c, inst, a, b, ha, hb])
    return (← wpGoal ha.mvarId! user extra fuel noCases) ++
      (← wpGoal hb.mvarId! user extra fuel noCases)
  -- a disjunction (a post over branches that end in different states): a side that is proved
  -- whole, else the solver on the disjunction
  if t.isAppOfArity ``Or 2 then
    for (i, side) in [(0, ``Or.inl), (1, ``Or.inr)] do
      let s ← saveState
      let restoreArith ← (← caches).saveArith noCases
      let a ← mkFreshExprSyntheticOpaqueMVar (t.getArg! i)
      try
        if (← wpGoal a.mvarId! user extra fuel noCases).isEmpty then
          g.assign (← mkAppOptM side #[t.getArg! 0, t.getArg! 1, a]); return []
      catch ex =>
        s.restore; restoreArith; throw ex
      s.restore
      restoreArith
  wpAtom g user extra fuel noCases

/-- An atomic proposition: by a hypothesis, arithmetic and providers; else rewritten by the
caller's simp terms, the ghost values' lemmas and the memory's equations and tried again; else
a user definition unfolded. -/
partial def wpAtom (g : MVarId) (user : Array Expr) (extra : Array Syntax) (fuel : Nat)
    (noCases := false) :
    TacticM (List MVarId) := g.withContext do
  if ← wpAssumption g then return []
  if ← wpAssumptionArgs g then return []
  let t ← instantiateMVars (← g.getType)
  -- An equation can fix an unknown endpoint or constructor fields (`eqFixesUnknowns`): before a
  -- lemma that concludes an equation, whose sides would fix the unknown to another value.
  if let some (_, l, r) := t.eq? then
    if (l.hasExprMVar || r.hasExprMVar) && (← eqFixesUnknowns l r) then
      let s ← saveState
      try
        if ← isDefEq l r then
          g.assign (← mkEqRefl l)
          return []
      catch _ => pure ()
      s.restore
  if ← wpChain g user extra fuel noCases then return []
  if t.isFalse then
    if ← refute g then return []
  -- Local function premises stay on the pure no-case path: no provider/program search,
  -- hypothesis splitting or forward saturation. Ordinary callers keep their existing path.
  if noCases then
    if ← arith g (cases := false) then return []
    return [g]
  if !t.hasExprMVar then
    if ← byFieldEqs g then return []
    let s ← saveState
    if let some [] ← solveSides [g] then return []
    -- (a partial solution assigned `g`: undone, the next tries need it open)
    s.restore
  -- an assertion at a resource (a lock's resource after a holder's step, `L.R G r`): unfolded as
  -- a precondition is (`normPre`: its atoms, projections of structure values), then by a
  -- hypothesis with the same atoms (a segment's post); the simp terms below normalize the
  -- ghost values in its atoms (`upd_snd`)
  if let some (X, r) ← assnAt? t then
    let rX ← unfoldReduceEq X
    if rX.expr != X then
      return ← wpGoal (← applySimpResultToTarget g t (← Simp.mkCongrFun rX r)) user extra fuel noCases
    if ← assnByHyp g X r then return []
  -- an update of the thread's part (a spawn's split `EUpd P (?A ⋆ B)`, `B` the child's part): the
  -- planner, as at a call's precondition (`tryRule`); what the plan leaves is the unknown
  -- (ledger #wp-part-split)
  if t.isAppOfArity ``EUpd 2 && !t.appFn!.appArg!.hasExprMVar then
    let s ← saveState
    let restoreArith ← (← caches).saveArith noCases
    try
      let rQ ← unfoldReduceEq t.appArg!
      let g' ← if rQ.expr == t.appArg! then pure g else
        applySimpResultToTarget g t (← Simp.mkCongrArg t.appFn! rQ)
      if ← closePre g' then return []
    catch ex => trace[fsym] "update of the part: {ex.toMessageData}"
    s.restore; restoreArith
  let ctx ← wpFactCtx extra
  let s ← saveState
  try
    let (r, _) ← fsimp t ctx (simprocs := #[← Simp.getSimprocs])
    if r.expr != t then
      if r.expr.isTrue then
        g.assign (← mkOfEqTrue (← r.getProof)); return []
      let g' ← applySimpResultToTarget g t r
      -- (as a hypothesis, `wpNorm`: the data components of ghost values, eta-reduced)
      let t' ← instantiateMVars (← g'.getType)
      let r ← reduceProjsEq t' (data := true) (eta := true)
      return ← wpGoal (← applySimpResultToTarget g' t' r) user extra fuel noCases
  catch _ => s.restore
  if let .const c _ := t.getAppFn then
    unless ← isLibrary c do
      if let some r ← unfold1Eq? t then
        return ← wpGoal (← applySimpResultToTarget g t r) user extra fuel noCases
    -- a field of a structure value that no lemma proves (a protocol's `P.init tgt ?g`): its
    -- value, whose equations fix the unknowns
    if (← getProjectionFnInfo? c).isSome then
      let r ← reduceProjsEq t
      if r.expr != t then return ← wpGoal (← applySimpResultToTarget g t r) user extra fuel noCases
  return [g]

/-- An atom, or an `∃` as a whole, by a caller's lemma (for an `∃` one of those that conclude an
`∃`, `forwardEx`) whose conclusion is it in normal form (`matchNormal`), then a current local
function whose conclusion unifies with it in full (reducibly). Local premises use the same bounded
chain with no case search. -/
partial def wpChain (g : MVarId) (user : Array Expr) (extra : Array Syntax) (fuel : Nat)
    (noCases := false) (callerOnly := false) :
    TacticM Bool := g.withContext do
  let c ← caches
  let depth ← c.chainDepth.get
  if depth ≥ 3 then return false
  let t ← instantiateMVars (← g.getType)
  let lemmas ← if (← whnfR t).isAppOfArity ``Exists 2 then c.forwardEx.get else c.chain.get
  for local_ in [false, true] do
    if local_ && callerOnly then break
    let head ← if local_ then do
        pure (← whnfR t).consumeMData.getAppFn
      else pure t
    if local_ && !(head.isConst ||
        (head.isFVar && (← getLCtx).contains head.fvarId!)) then continue
    -- Existing caller lemmas keep priority without paying for a local-context scan.
    let candidates ← if local_ then do
        let locals ← (← propHyps).filterM fun d => do
          return (← whnfR (← instantiateMVars d.type)).isForall
        pure (locals.map (·.toExpr))
      else pure lemmas
    for raw in candidates do
      let s ← saveState
      let restoreArith ← c.saveArith (local_ || noCases)
      let u? ← try
          pure (some (← if local_ then pure raw else refreshUser raw))
        catch ex =>
          trace[fsym] "chain {raw}: {ex.toMessageData}"
          pure none
      let some u := u? | s.restore; restoreArith; continue
      let pf? ← try
          let ty ← inferType u
          if local_ && !(← wpLocalHead ty head) then throwError "conclusion head"
          let (args, _, concl) ← forallMetaTelescope ty
          unless ← (if local_ then withReducible (isDefEq concl t) else matchNormal concl t) do
            throwError "conclusion"
          c.chainDepth.set (depth + 1)
          try
            -- (as a rule's side goals: a premise with unknowns takes each hypothesis that fits)
            let prems ← args.filterM fun a => do
              return !(← a.mvarId!.isAssigned) && (← isProp (← a.mvarId!.getType))
            let prems := prems.map (·.mvarId!)
            unless (← wpSides prems.toList true (2 * prems.size) user extra fuel
                (noCases || local_)) == some [] do
              throwError "premises {← prems.mapM fun p => do instantiateMVars (← p.getType)}"
          finally c.chainDepth.set depth
          let pf ← instantiateMVars (mkAppN u args)
          if pf.hasExprMVar then throwError "undetermined"
          pure (some pf)
        catch ex =>
          trace[fsym] "chain {u}: {ex.toMessageData}"
          pure none
      if let some pf := pf? then
        trace[fsym] "chain: {u}"
        try
          g.assign pf; return true
        catch ex =>
          s.restore; restoreArith; throw ex
      s.restore
      restoreArith
  return false

/-- The side goals of a rule, with their unknowns (a ghost value at a stop, a segment's
precondition): a determined goal is solved (`strict`: completely); a goal with unknowns takes
each hypothesis that unifies with it (and the rest must follow), or waits for the others to fix
its unknowns (`budget` waits in all), or goes to the solver. `none` if no choice works. -/
partial def wpSides (todo : List MVarId) (strict : Bool) (budget : Nat) (user : Array Expr)
    (extra : Array Syntax) (fuel : Nat) (noCases := false) : TacticM (Option (List MVarId)) := do
  match todo with
  | [] => return some []
  | sg :: rest =>
    if ← sg.isAssigned then return ← wpSides rest strict budget user extra fuel noCases
    let ts ← sg.withContext (goalForms sg)
    let solve : TacticM (Option (List MVarId)) := do
      let l ← wpGoal sg user extra fuel noCases
      if strict && !l.isEmpty then
        trace[fsym] "side goal left: {← l.mapM fun m => do instantiateMVars (← m.getType)}"
        return none
      if ← l.anyM fun m => return (← instantiateMVars (← m.getType)).hasExprMVar then return none
      return (← wpSides rest strict budget user extra fuel noCases).map (l ++ ·)
    if !ts[0]!.hasExprMVar then return ← solve
    let hyps ← sg.withContext do
      let lctx ← getLCtx
      return lctx.foldl (init := (#[] : Array LocalDecl)) fun acc d =>
        if d.isImplementationDetail then acc else acc.push d
    for d in hyps do
      let s ← saveState
      let restoreArith ← (← caches).saveArith noCases
      try
        if ← sg.withContext (hypIs ts d) then
          sg.assign d.toExpr
          if let some l ← wpSides rest strict budget user extra fuel noCases then return some l
      catch ex =>
        s.restore; restoreArith; throw ex
      s.restore
      restoreArith
    -- (waits only for a goal that has one of its unknowns: no other goal can fix the rest, so
    -- it is solved now, as it would be after the waits)
    if budget > 0 && !rest.isEmpty then
      let ms := (ts[0]!.collectMVars {}).result
      if ← rest.anyM fun r => do
          return ((← instantiateMVars (← r.getType)).collectMVars {}).result.any ms.contains then
        return ← wpSides (rest ++ [sg]) strict (budget - 1) user extra fuel noCases
    let s ← saveState
    let restoreArith ← (← caches).saveArith noCases
    let r ← try solve catch ex =>
      s.restore; restoreArith; throw ex
    if r.isNone then
      s.restore
      restoreArith
    return r

/-- A rule `r` on the command `x` of the goal `g` (arguments `a`): `none` if it does not apply,
else the goals left. `complete` (a ref): only with all its side goals proved; the ref is then set
when the rule failed only at its side goals, so it may still apply with goals left after every
other rule was tried (`wpWalk`). -/
partial def wpRule (g : MVarId) (a : Array Expr) (r x : Expr) (user : Array Expr)
    (extra : Array Syntax) (fuel : Nat) (complete : Option (IO.Ref Bool) := none) :
    TacticM (Option (List MVarId)) := g.withContext do
  let s ← saveState
  let restoreWalk ← (← caches).saveWalk
  let h0 ← IO.getNumHeartbeats
  let generic ← wpGenericRule r
  -- (the complete try: a failure of the side goals or segments only, marked)
  let incomplete (msg : String) : TacticM Unit := do
    if let some failed := complete then
      failed.set true
      throwError m!"{msg}"
  let prep ← try
      let (args, _, concl) ← forallMetaTelescope (← inferType r)
      let some ca := wpArgs? (← instantiateMVars concl) | throwError "not a WP rule"
      -- (a projection of a structure value: `impl.lock p io` of a contract, the program's
      -- function)
      let cmd ← reduceProjs (← instantiateMVars ca[5]!)
      -- (a determined command of another head: another program, not unfolded to compare; a
      -- reducible head is compared unfolded, as `unifyKeyed` would)
      let (kc, kx) := (wpKey (← whnfR cmd), wpKey (← whnfR x))
      if !cmd.hasExprMVar && kc != kx && kc != `wp && kx != `wp then throwError "command"
      unless ← unifyKeyed cmd x (anyGround := true) do
        throwError "command"
      trace[fsym] "WP rule {r}: command unified"
      for i in [2, 4, 7, 8, 9] do
        unless ← isDefEq ca[i]! a[i]! do throwError "argument {i} of the WP: {ca[i]!} vs {a[i]!}"
      -- the rule's post an unknown (also one that a caller's term abstracted over its
      -- hypotheses, `?Q hg hok hi`): the goal's
      let Qr ← instantiateMVars ca[6]!
      let qh := Qr.getAppFn
      let qid? ← if qh.isMVar then
          (do if ← qh.mvarId!.isAssigned then pure none else pure (some qh.mvarId!)) else pure none
      if let some q := qid? then
        let lam ← forallBoundedTelescope (← q.getType) (some Qr.getAppNumArgs) fun xs _ =>
          mkLambdaFVars xs a[6]!
        unless ← isDefEq qh lam do throwError "post"
      synthInstArgs args
      let mut sides := #[]
      let mut autos := #[]
      let mut segs := #[]
      let mut conts := #[]
      for arg in args do
        if ← arg.mvarId!.isAssigned then continue
        let ty ← arg.mvarId!.getType
        if ty.isAppOfArity ``autoParam 2 then autos := autos.push arg.mvarId!; continue
        unless ← isProp ty do continue
        if let some q := qid? then
          if (ty.find? (· == .mvar q)).isSome then
            -- (a premise that is a run again only restates the command: no shorter program)
            let fuel := if (wpArgs? ty.getForallBody).isSome then fuel else stepBudget
            conts := conts.push (arg.mvarId!, fuel); continue
        if isSegment (← instantiateMVars ty).consumeMData then segs := segs.push arg.mvarId!; continue
        sides := sides.push arg.mvarId!
      -- the side goals from the first one about a segment's post on (`∀ a r, Qa a r → …`: what
      -- the step's result gives), in the rule's order, come after the segment, whose walk
      -- infers the post (so a rule states its cheap checks of the post, `hR` of
      -- `FLock.Fits.wp_hold`, before the protocol's obligations, `hU`)
      let mut posts : Array MVarId := #[]
      for sg in segs do
        if let .mvar q := (← instantiateMVars (← sg.getType)).getArg! 3 |>.getAppFn then
          posts := posts.push q
      let mut before := #[]
      let mut after := #[]
      for sg in sides do
        let ty ← instantiateMVars (← sg.getType)
        if !after.isEmpty || (ty.find? fun e => e.isMVar && posts.contains e.mvarId!).isSome then
          after := after.push sg
        else before := before.push sg
      trace[fsym] "WP rule {r}: post {Qr}, {before.size} side goals, {segs.size} segments, {after.size} goals after them, {conts.size} continuations"
      -- side goals (they fix the unknowns of the segments' preconditions and of witnesses):
      -- all proved if a choice of the unknowns does it, else the first choice that leaves
      -- goals of the caller
      let solveAll (gs : Array MVarId) : TacticM (List MVarId) := do
        let s1 ← saveState
        let budget := 2 * gs.size
        match ← wpSides gs.toList true budget user extra fuel with
        | some l => pure l
        | none =>
          s1.restore
          -- (a rule for every step applies only completely: the next rule may fit the step)
          if generic then throwError "side goals not proved"
          -- (a first try of every rule: only completely, ledger wp-rule-first-match)
          incomplete "side goals not proved completely"
          let some l ← wpSides gs.toList false budget user extra fuel
            | throwError "side goals not proved {← gs.mapM fun m => do instantiateMVars (← m.getType)}"
          pure l
      let mut left ← solveAll before
      for ap in autos do
        unless (← ap.isAssigned) || (← runAutoParam ap) do throwError "automatic argument"
      -- the `MemM` segments: the thread backend, the post inferred
      for sg in segs do
        let ty ← instantiateMVars (← sg.getType)
        if (ty.getArg! 1).hasExprMVar then throwError "the precondition of the segment is unknown"
        trace[fsym] "WP rule {r}: segment{indentExpr ty}"
        let l ← walk sg user extra fuel
        if generic && !l.isEmpty then throwError "segment not walked"
        unless l.isEmpty do incomplete "segment not walked completely"
        left := left ++ l
      left := left ++ (← solveAll after)
      -- A goal's existing witness can be fixed by the continuation, e.g.
      -- a child resource in the ghost map. Never propagate a rule's own holes.
      for arg in args do
        let ai ← instantiateMVars arg
        if ai.hasExprMVar && !(← isProp (← inferType arg)) then
          let pending ← (← caches).wpWitnesses.get
          -- The WP arguments were instantiated before this rule ran. A nested
          -- side proof may have added its own pending witnesses in the interim.
          unless (ai.collectMVars {}).result.all fun id =>
              pending.contains id && a.any fun x =>
                x.hasExprMVar && (x.find? (· == mkMVar id)).isSome do
            throwError "undetermined {ai}"
      Report.record g left "side_condition_not_proved" "rule_premise" (some x) (some r)
      pure (some (← instantiateMVars (mkAppN r args), qid?.isSome, Qr, conts, left))
    catch ex =>
      trace[fsym] "WP rule {r}: {ex.toMessageData}"
      pure none
  trace[fsym.prof] "WP rule {prep.isSome} {((← IO.getNumHeartbeats) - h0) / 1000}: {r}"
  let some (pf, direct, Qr, conts, left) := prep | s.restore; restoreWalk; return none
  trace[fsym] "WP rule {r} applies"
  if direct then
    g.assign pf
    let goals ← conts.toList.flatMapM fun (k, fuel) => wpGoal k user extra fuel
    Report.record g goals "postcondition_not_proved" "rule_continuation" (some x) (some r)
    return some (left ++ goals)
  -- a fixed post: into the goal's (`WP.mono`)
  let Qr ← instantiateMVars Qr
  let (tG, tM) := (← inferType a[7]!, ← inferType a[8]!)
  let hTy ← withLocalDeclD `r a[3]! fun v => do
    withLocalDeclD `G tG fun G' => withLocalDeclD `m tM fun m' =>
      withLocalDeclD `d (mkConst ``Nat) fun d => do
        mkForallFVars #[v, G', m', d]
          (← mkArrow (mkApp4 Qr v G' m' d).headBeta (mkApp4 a[6]! v G' m' d).headBeta)
  let hm ← mkFreshExprSyntheticOpaqueMVar hTy
  g.assign (← mkAppM ``Zig.Conc.Proto.WP.mono #[hm, pf])
  let goals ← wpGoal hm.mvarId! user extra stepBudget
  Report.record g goals "postcondition_not_proved" "postcondition" (some x) (some r)
  return some (left ++ goals)

/-- The walk of a `WP` goal. -/
partial def wpWalk (g : MVarId) (user : Array Expr) (extra : Array Syntax) (fuel : Nat) :
    TacticM (List MVarId) := do
  if fuel == 0 then
    Report.stopMessage m!"fsym: out of fuel (step budget exhausted); goal left open"
    return ← Report.leave g [g] "fuel_exhausted" "program"
  let g ← wpSimp g extra
  g.withContext do
  let t ← instantiateMVars (← g.getType)
  let some a := wpArgs? t | wpGoal g user extra (fuel - 1)
  let x := a[5]!.consumeMData.headBeta
  trace[fsym] "WP walk {fuel}: {x}"
  let next (g : MVarId) := wpGoal g user extra (fuel - 1)
  -- a result, a map, a bind: the structural rules
  for (test, lem) in [(x.isAppOfArity ``Pure.pure 4, ``Zig.Conc.Proto.WP.pure'),
      (x.isAppOfArity ``Functor.map 6, ``Zig.Conc.Proto.WP.map),
      (x.isAppOfArity ``Bind.bind 6, ``Zig.Conc.Proto.WP.bind)] do
    if test then
      let goals ← (← g.apply (← mkConstWithFreshMVarLevels lem)).flatMapM next
      return ← Report.leave g goals "postcondition_not_proved" "postcondition" (some x) (some (mkConst lem))
  -- a panic: the branch must be unreachable
  if isThrow x then
    let s ← saveState
    let g' ← g.exfalso
    if ← refute g' <||> arithCore g' then return []
    -- (the goal stays the panic's, not the `False` that `exfalso` assigned it to)
    s.restore
    trace[fsym] "reachable panic"
    return ← Report.leave g [g] "panic_not_refuted" "reachability" (some x)
  -- an `if`: decided by the facts, else both branches
  if x.isAppOfArity ``ite 5 then
    let xa := x.getAppArgs
    let (cond, inst, tb, eb) := (xa[1]!, xa[2]!, xa[3]!, xa[4]!)
    let branch (g : MVarId) (h : Expr) (pos : Bool) : TacticM MVarId := do
      let eq ← mkAppOptM (if pos then ``if_pos else ``if_neg) #[cond, inst, h, none, tb, eb]
      wpRewrite g a { expr := if pos then tb else eb, proof? := some eq }
    -- decided by arithmetic, or by the context (a Boolean test of a stop's case: `r ≠ unl`)
    let decide? (φ : Expr) : TacticM (Option Expr) := do
      let h ← mkFreshExprMVar φ
      if ← arith h.mvarId! (quick := true) then return some (← instantiateMVars h)
      let s ← saveState
      let h ← mkFreshExprSyntheticOpaqueMVar φ
      if (← wpGoal h.mvarId! user extra 0).isEmpty then return some (← instantiateMVars h)
      s.restore; return none
    if let some hp ← decide? cond then
      return ← wpWalk (← branch g hp true) user extra stepBudget
    if let some hn ← decide? (mkNot cond) then
      return ← wpWalk (← branch g hn false) user extra stepBudget
    let (sp, sn) ← g.byCases cond `hc
    let gp ← sp.mvarId.withContext (branch sp.mvarId (.fvar sp.fvarId) true)
    let gn ← sn.mvarId.withContext (branch sn.mvarId (.fvar sn.fvarId) false)
    -- (one branch after the other: the substitutions of a branch's fact are recorded for the
    -- caller's terms of that branch's walk, `refreshUser`)
    let lp ← wpWalk (← destruct gp sp.fvarId) user extra stepBudget
    return lp ++ (← wpWalk (← destruct gn sn.fvarId) user extra stepBudget)
  -- a `match` (also of a step of a concurrent body, `(match … : CM σ α).run s`): split
  let inner := if x.isAppOfArity ``StateT.run 5 then x.getArg! 3 else x
  if let some mt ← matchMatcherApp? inner then
    let some d := mt.discrs.find? (·.isFVar) <|> mt.discrs[0]? |
      return ← Report.leave g [g] "match_without_discriminant" "program" (some x)
    if d.isFVar then return ← casesThen g d (wpWalk · user extra (fuel - 1))
    if !d.hasLooseBVars && !(← isCaseCtorApp d) then
      if let some (xs, g') ← observing? (g.generalize #[{ expr := d, xName? := `o, hName? := `ho }]) then
        return ← casesThen g' (.fvar xs[0]!) (wpWalk · user extra (fuel - 1))
  -- a stop (not a memory step): first the caller's existential facts that the context gives now
  -- (a protocol's start, before the spawn)
  if !x.isAppOf ``ConcM.liftMem then
    if let some gs ← wpForwardEx g extra then
      return ← eachBranch gs id (wpWalk · user extra (fuel - 1))
  -- the caller's rules: each only completely (its side goals proved, its segments walked), then
  -- the ones that failed only there, in order, with goals left (a rule told from another one for
  -- the command by its closed premises, ledger wp-rule-first-match); then the registered ones
  let apply (r : Expr) (complete : Option (IO.Ref Bool)) :=
    reportLimit m!"the WP rule {r} on the command{indentExpr x}"
      (wpRule g a r x user extra (fuel - 1) complete)
  -- the normal forms of this context's facts, once for the rules of a memory step (each asks for
  -- the thread's place, `t < m.threads.size`): a rule that fails drops what its attempt cached
  if x.isAppOf ``Zig.ConcM.liftMem then discard <| observing? (normFacts : MetaM _)
  let callers ← IO.mkRef 0
  let rs ← rules user x (wp := true) (callers := some callers)
  let nCaller ← callers.get
  let mut partials : Array Expr := #[]
  for r in rs[:nCaller] do
    let failed ← IO.mkRef false
    if let some left ← apply r (some failed) then return left
    if ← failed.get then partials := partials.push r
  for r in partials ++ rs[nCaller:] do
    if let some left ← apply r none then return left
  -- a generated function: inlined
  if let .const c _ := inner.getAppFn then
    unless ← isLibrary c do
      if let some r ← unfold1Eq? inner then
        let r ← if x.isAppOfArity ``StateT.run 5 then
            congrAt (fun z => mkAppN x.getAppFn (x.getAppArgs.set! 3 z)) inner r
          else pure r
        return ← wpWalk (← wpRewrite g a r) user extra (fuel - 1)
  Report.stopMessage m!"fsym: no WP rule for the command{indentExpr x}"
  return ← Report.leave g [g] "no_rule" "program" (some x)

end

/-- `fsym` on a `WP` goal: the hypotheses split, then the walk. -/
def wpEntry (g : MVarId) (user : Array Expr) (extra : Array Syntax) : TacticM (List MVarId) := do
  -- the simp contexts first, outside every backtracking point: building one elaborates the
  -- caller's terms (auxiliary lemmas in the environment, which a restore would drop while the
  -- run's cache keeps the context)
  discard <| g.withContext (wpCtx extra)
  discard <| g.withContext (wpHypCtx extra)
  let mut gs := [g]
  for d in ← g.withContext getLCtx do
    if d.isImplementationDetail then continue
    unless ← g.withContext (isProp d.type) do continue
    -- (a substitution of an earlier fact renames a later one: `liveFVar?`, as `destructAll`)
    gs ← eachBranch gs id fun g => do
      let some h ← liveFVar? g d.fvarId | pure [g]
      wpSplit g h (keep := true)
  eachBranch gs id fun g => do wpWalk (← fieldValues g) user extra stepBudget

where
  /-- A field of a local that a substitution put in place of an eliminated local
  (`hc : m.current = u` replaced `u`), whose value a later fact fixes (`m.current = 1`, a case of
  `hu : u = 1 ∨ u = 2`), is that value in the goal and the other hypotheses, as the local's
  equation would have substituted it with the facts in the other order (ledger
  wp-entry-renamed-hyp). Other fields keep their facts as equations (`m.threads = #[…]`). -/
  fieldValues (g : MVarId) : TacticM MVarId := g.withContext do
    let renamed := (← (← caches).substs.get).fold (init := #[]) fun acc _ v => acc.push v
    let mut g := g
    for e in ← fieldEqs do
      let some (_, l, r) := (← instantiateMVars (← inferType e)).eq? | continue
      let .const c _ := l.getAppFn | continue
      unless (← getProjectionFnInfo? c).isSome && l.appArg!.isFVar do continue
      if r.hasFVar || r.hasMVar then continue
      unless ← renamed.anyM fun v => return (← instantiateMVars v).consumeMData == l do continue
      -- (`rw`, every occurrence: `Simp.main` leaves the arguments of a `WP` goal as they are)
      let hs ← g.withContext do (← getLCtx).foldlM (init := #[]) fun acc d => do
        if d.isImplementationDetail || d.fvarId == e.fvarId! then return acc
        unless ← isProp d.type do return acc
        return if ((← instantiateMVars d.type).find? (· == l)).isSome then acc.push d.fvarId else acc
      for h0 in hs do
        let some h ← liveFVar? g h0 | continue
        let some res ← observing? (g.withContext do g.rewrite (← instantiateMVars (← h.getType)) e)
          | continue
        g := (← replaceHyp g h { expr := res.eNew, proof? := some res.eqProof }).2
      let t ← instantiateMVars (← g.getType)
      let some res ← observing? (g.withContext (g.rewrite t e)) | continue
      g ← g.replaceTargetEq res.eNew res.eqProof
    return g

/-- `fsym_entail`: close a goal `EUpd P Q` (a frame-preserving update into an assertion) with
the planner of `fsym`; facts of `Q` it cannot prove are left as goals. A goal `Within X P` (`X`
is one of the separated parts of `P`, through definitions of `P` that unfold to `⋆`) is closed by
finding `X`. -/
elab "fsym_entail" : tactic => do
  let g ← getMainGoal
  let t ← whnfR (← instantiateMVars (← g.getType))
  if t.isAppOfArity ``Within 2 then
    for c in ← withinCands t.appFn!.appArg! t.appArg! (unfold := true) do
      let s ← saveState
      try
        let pf ← c
        if ← isDefEq (← g.getType) (← inferType pf) then
          g.assign pf; replaceMainGoal []; return
      catch _ => pure ()
      s.restore
    throwError "fsym_entail: {t.appFn!.appArg!} is not a part of{indentExpr t.appArg!}"
  -- the state's user definitions unfolded (as a walk's precondition, `normPre`; ledger #43), also under
  -- its existentials, which `normPre` opens one by one
  let (g, t) ← if t.isAppOfArity ``EUpd 2 then g.withContext do
      let rP ← unfoldLeavesEx t.appFn!.appArg!
      if rP.expr == t.appFn!.appArg! then pure (g, t) else
        let rt ← Simp.mkCongrFun (← Simp.mkCongrArg t.appFn!.appFn! rP) t.appArg!
        pure (← applySimpResultToTarget g t rt, rt.expr)
    else pure (g, t)
  withRunCaches do
    discard <| arithSimpCtx
    let s ← saveState
    (← caches).wanted.set #[]
    let left ← closeEntail g
    if left.isEmpty then replaceMainGoal []; return
    let foldFacts := (← (← caches).foldFacts.get) == .seen
    -- the views and the facts of the state's atoms (`entailRetry`): taken if it closes more
    let s1 ← saveState
    if ← left.anyM isUpdGoal then
      -- (in the context of the update goals the planner left: the facts of the state, such as
      -- the blocks of its pointers, which the views need, are known there)
      let left2 ← left.flatMapM fun m => do
        if ← isUpdGoal m then return (← entailRetry m 3).getD [m] else return [m]
      unless ← left2.anyM isUpdGoal do replaceMainGoal left2; return
      if foldFacts then replaceMainGoal (← planFoldFacts s (closeEntail g)); return
    else if t.isAppOfArity ``EUpd 2 then
      -- facts left: once more from the start with the facts of the state's atoms
      s.restore
      if let some left2 ← entailRetry g 1 then
        if left2.length < left.length && !(← left2.anyM isUpdGoal) then replaceMainGoal left2; return
    s1.restore
    replaceMainGoal left

/-- The shared entry for `fsym` and other front ends. Arguments are already elaborated; their
original context may be supplied when elaboration preceded the introduction of goal binders.
Like `fsym`, this leaves unproved obligations open and checks for orphaned proof unknowns. -/
def run (g : MVarId) (user : Array Expr := #[]) (extra : Array Syntax := #[])
    (userCtx : Option LocalContext := none) (chain forward runFwd forwardEx : Array Expr := #[]) :
    TacticM (List MVarId) := g.withContext do
  let userCtx := userCtx.getD (← getLCtx)
  -- a goal `∀ s, CTriple …` (a loop body for `CTriple.loop`): its binders are introduced
  let (_, g) ← g.intros
  withRunCaches do
    discard <| arithSimpCtx
    -- hypotheses about projections of structure values (`(finv ctx B).fits n k`) are reduced
    -- (new locals: the caller's terms follow them through the run's substitutions)
    let (g, _) ← reduceProjsHyps g (← g.withContext getPropHyps)
    -- facts of user structures (`NodeFacts N A sz`): their fields next to them (`destruct`)
    let g ← g.withContext do
      let mut g := g
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        let .const c _ := (← whnfR (← instantiateMVars d.type)).getAppFn | continue
        unless isStructure (← getEnv) c && (← isProp d.type) && !(← isLibrary c) do continue
        if (← isClass? d.type).isSome then continue
        let some f ← liveFVar? g d.fvarId | continue
        g ← destruct g f
      pure g
    (← caches).userCtx.set userCtx
    (← caches).chain.set chain
    (← caches).forward.set forward
    (← caches).runFwd.set runFwd
    (← caches).forwardEx.set forwardEx
    (← caches).recBoundary.set (← recRoot? g)
    -- the user definitions that the caller's updates produce (`own CI γ e ctx` of `own_empty`)
    for u in user do
      unless ← isUpd u do continue
      let heads ← withNewMCtxDepth do
        let (_, _, concl) ← forallMetaTelescope (← instantiateMVars (← inferType u))
        let concl ← instantiateMVars concl
        unless concl.isAppOfArity ``EUpd 2 do throwError "fsym: caller update has no EUpd conclusion after instantiation"
        (atoms concl.appArg!).filterMapM fun a => do
          let .const c _ := a.getAppFn | return none
          if ← isLibrary c then return none
          return some c
      (← caches).updHeads.modify (· ++ heads)
    -- the goal's unknown postcondition, which the walk infers (P09-E2), for a report: the
    -- judgment's postcondition argument (`?Q`, `?Q x h`), not an unknown of its precondition
    if let some Q := postArg? (← instantiateMVars (← g.getType)) then
      if let .mvar m := Q.getAppFn then
        let ty ← instantiateMVars (← m.getType)
        if (← m.getKind).isNatural &&
            (← forallTelescope ty fun _ b => return b.isConstOf ``Zig.FAssn) then
          (← caches).inferPosts.modify (·.push m)
          Report.notePost m "return"
    let h0 ← IO.getNumHeartbeats
    let protocol := (wpArgs? (← instantiateMVars (← g.getType))).isSome
    let gs ← if protocol then wpEntry g user extra
      else walk g user extra stepBudget
    -- the returns into unknown exit posts that no loop's continuation joined
    let gs := gs ++ (← finishExits (mkMVar g))
    -- Only the successful proof's still-open witnesses, in their original
    -- contexts. A discarded branch or a residual goal never supplies a value.
    if protocol && gs.isEmpty then
      let pending ← (← caches).wpWitnesses.get
      unless pending.isEmpty do
        for w in ← getMVarsNoDelayed (mkMVar g) do
          if pending.contains w then
            w.withContext do
              if let some d ← observing? (mkDefault (← w.getType)) then w.assign d
    -- Closing a remaining pure obligation is all or nothing. Do not assign a walk's
    -- outstanding witnesses, start a new program walk or search for a local rule.
    let gs ← if protocol || chain.isEmpty then pure gs else
      gs.filterM fun m => m.withContext do
        if ← m.isAssigned then return false
        let t ← instantiateMVars (← m.getType)
        if t.hasExprMVar || !(t.isAppOfArity ``Eq 3 || (← isArithProp t)) then return true
        return !(← wpChain m user extra stepBudget (noCases := true) (callerOnly := true))
    trace[fsym.total] "heartbeats {((← IO.getNumHeartbeats) - h0) / 1000}"
    -- (an unknown of the proof that no goal left names: an engine fault, shown before the
    -- kernel rejects the proof)
    -- (an unknown that a goal left names, a loop's exit post that was not inferred, is the goal's)
    let pf ← instantiateMVars (mkMVar g)
    if pf.hasExprMVar then
      let named ← gs.foldlM (init := #[]) fun acc m => return acc ++ (← getMVars (← m.getType))
      let us ← (← getMVars pf).filterM fun u =>
        return !gs.contains u && !named.contains u && !(← u.isDelayedAssigned)
      unless us.isEmpty do
        logError m!"fsym: the proof has unknowns {← us.mapM fun u => do instantiateMVars (← u.getType)}"
    else
      -- (the whole proof in place of the walk's nested assignments, which the end of the declaration would
      -- put together a second time)
      g.assign pf
    return gs

/-- The same entry with residual attribution as data; it emits no report message. -/
def runReport (g : MVarId) (user : Array Expr := #[]) (extra : Array Syntax := #[])
    (userCtx : Option LocalContext := none) (chain forward runFwd forwardEx : Array Expr := #[]) :
    TacticM (List MVarId × Report.Result) :=
  Report.collect (run g user extra userCtx chain forward runFwd forwardEx)

/-- `fsym`, `fsym [r, …]`: symbolic execution of the goal's program. The `rᵢ` are step rules
(triples, tried before the library's), updates `EUpd P Q` (at a return the planner does not
close: `P` planned out of the state, `Q` into the postcondition; `tryUpd`) or simp lemmas for the
program. -/
syntax (name := fsymTac) "fsym" (" [" term,* "]")? : tactic

@[tactic fsymTac] def evalFsym : Tactic := fun stx => withMainContext do
  -- `(" [" term,* "]")?`: the optional node holds the three parts (none if absent)
  let args : Array Syntax := if stx[1].getNumArgs == 3 then stx[1][1].getSepArgs else #[]
  -- the caller's terms in the goal's context (its local `have`s), which `refreshUser` relates
  -- to the context of each later step
  let userCtx ← getLCtx
  let sequential := (wpArgs? (← instantiateMVars (← getMainTarget)).getForallBody).isNone
  let mut user := #[]
  let mut extra := #[]
  let mut chain := #[]
  let mut forward := #[]
  let mut runFwd := #[]
  let mut forwardEx := #[]
  let mut facts := #[]
  for a in args do
    -- an update lemma by name keeps its implicit arguments (fresh at each return)
    let c? ← if a.isIdent && ((← getLCtx).findFromUserName? a.getId).isNone then
        try some <$> mkConstWithFreshMVarLevels (← realizeGlobalConstNoOverload a) catch _ => pure none
      else pure none
    if let some c := c? then
      if ← isUpd c then user := user.push c; continue
      -- a rule by name: the constant (elaborating it would run its automatic arguments, `hnone`
      -- of `WP.callRC`, before the step fixes their unknowns)
      if ← withNewMCtxDepth do
          let (_, _, concl) ← forallMetaTelescope (← inferType c)
          return (ruleConcl? (← whnfR concl)).isSome || (wpArgs? concl).isSome then
        user := user.push c; continue
      -- Definitions unfold by name through addExtra; elaborating a polymorphic definition
      -- here would demand its instances before any command fixes their arguments.
      if let .defnInfo info ← getConstInfo c.constName! then
        unless ← isProp info.type do
          extra := extra.push a
          continue
    -- the term's unknowns (implicit arguments) become its leading binders, so that each use
    -- instantiates them afresh in the context of that step (where the walk's witnesses live)
    let e ← instantiateMVars (← elabTerm a none)
    let e ← if e.hasExprMVar then pure (← abstractMVars e (levels := false)).expr else pure e
    let ty ← instantiateMVars (← inferType e)
    -- not `forallMetaTelescopeReducing`: a `CTriple` unfolds to a `∀`
    let (_, _, concl) ← forallMetaTelescope ty
    if (ruleConcl? (← whnfR concl)).isSome || (wpArgs? concl).isSome || (← isUpd e) then
      user := user.push e
    else if ← isRunRule ty then
      runFwd := runFwd.push e
    else
      extra := extra.push a
      if (← instantiateMVars concl).consumeMData.isAppOfArity ``Exists 2 then
        forwardEx := forwardEx.push e
      else if (← isChainEq sequential ty) || (← isChainConcl concl) then
        chain := chain.push e
      if ← isForwardRule ty then forward := forward.push e
      if ← isBoolFact ty then facts := facts.push e
  -- a closed Boolean fact of the caller (`hP.wordAt hi : m.wordAt p = true`) is a hypothesis of
  -- the walk, where a guard's `assumption` finds it (an OS rule's autoParam `hword`)
  let mut g ← getMainGoal
  for pf in facts do
    let ty ← instantiateMVars (← inferType pf)
    unless ← g.withContext ((← getLCtx).anyM fun d => return !d.isImplementationDetail && d.type == ty) do
      g := (← (← g.assert `hf ty pf).intro1P).2
  replaceMainGoal [g]
  let gs ← if fsym.report.get (← getOptions) then do
      let (gs, report) ← runReport g user extra (some userCtx) chain forward runFwd forwardEx
      logInfo (Report.line report)
      pure gs
    else run g user extra (some userCtx) chain forward runFwd forwardEx
  replaceMainGoal gs

end Zig.Auto
