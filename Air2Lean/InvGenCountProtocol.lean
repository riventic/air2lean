import Air2Lean.InvGenCount
import Air2Lean.InvGenFollow

/-!
# The counted statement in a protocol (P09, docs/invariant-synthesis.md)

The counted statement (`Air2Lean/InvGenCount.lean`) for a function whose statement is a run in a protocol: `P.WP t (F …) Q G m d`,
a definition `params → Prop` (`--contract`). The loop counts a local up to a bound, and what `i` iterations did is what
the function promises for the bound `i`. The postcondition says where the thread is too (`P.inv (upd G' t place) m'`), with
what it owns there, so no step of the protocol has to give the place (`Air2Lean/InvGenProtocol.lean`):

* the invariant is the postcondition at the value that the function returns at the exit of the loop's test, with the count in
  the place of the bound. A conjunct that a hypothesis of the statement has word for word stays as it is;
* a bound on the stops left (`d' ≤ d`) is left out: the loop's rule gives it at the exits
  (`Zig.Conc.Proto.WP.loop_within`), whose post is the goal's own, so there is no exit post;
* every repeat passes a stop, so there is no measure.

What makes it an invariant are the laws of the statement's relations, as for the counted statement of a triple. The generator does
not walk the step, as for the other loops over a protocol: the calls' premises are the arguments of the module's proof.
-/

open Lean Meta

namespace Air2Lean.InvGen

namespace Count

open Offer (norm)
open Protocol (stepOf? placeOf? conjuncts conjunct binder)

/-- The invariant of the loop `body` with the exit test `again`, which the function that the statement `rule` is about runs;
`none`: the loop counts nothing. -/
def defineIn (ns body again rule : Name) : MetaM (Option LoopOut) := do
  let name := relName ns body
  Option.join <$> withStatement (says := (stepOf? · |>.isSome)) rule fun ps qs concl => do
  let some (cmd, Q) := stepOf? concl | throwError "a statement `{rule}` that is no run in a protocol"
  let vars := ps ++ qs
  withLoop ns body again vars (← norm cmd) fun L => do
  let props ← vars.filterM fun v => do isProp (← inferType v)
  let vars := vars.filter (!props.contains ·)
  let { n, iN, nN, sub, mapped, .. } ← L.atCount vars props
  let given ← props.mapM inferType
  lambdaTelescope (← atExit (← norm Q) L.last.2 L.last.1 L.s) fun state post => do
  let #[G', m', d'] := state | throwError "a statement `{rule}` whose post is not a function of the value and the state"
  conjuncts post #[] #[] fun facts exs => do
  -- (the loop's rule bounds the stops left)
  let facts := facts.filter fun f =>
    !(f.isAppOfArity ``LE.le 4 && f.getArg! 2 == d' && f.getArg! 3 == concl.getArg! 9)
  if facts.any (·.containsFVar d'.fvarId!) then
    throwError "the postcondition of `{rule}` says more of the stops left than that they are no more than at the start"
  unless facts.any fun f => (placeOf? f).any fun (_, _, _, m) => m == m' do
    throwError "the postcondition of `{rule}` does not say where the thread is"
  let counted := facts.map fun f => if given.contains f then f else sub f
  if counted == facts then
    throwError "the postcondition of `{rule}` does not depend on the number of iterations `{← Offer.show' ns n}`"
  -- the statement's variables over the loop's parameters; the ones that the invariant names, with the ones of their types
  let inBody (e : Expr) : Expr := e.replaceFVars (mapped.map (·.1)) (mapped.map (·.2))
  let facts := #[← mkAppM ``LE.le #[iN, nN]] ++ counted |>.map inBody
  let params := L.xs ++ vars.filter fun v => !mapped.any (·.1 == v)
  let mut used := #[]
  for x in params.reverse do
    let names (e : Expr) : Bool := (inBody e).containsFVar x.fvarId!
    if facts.any names || (← (used ++ exs).anyM fun y => return names (← inferType y)) then used := used.push x
  used := used.reverse
  -- (the definition's own variables are `s`, `G` and `m`)
  let mut lctx := ((← getLCtx).setUserName G'.fvarId! `G).setUserName m'.fvarId! `m
  let mut taken := #[`s, `G, `m]
  for x in params ++ exs do
    if used.contains x || exs.contains x then
      let mut n := (lctx.get! x.fvarId!).userName.eraseMacroScopes
      while taken.contains n do n := n.appendAfter "'"
      taken := taken.push n
      lctx := lctx.setUserName x.fvarId! n
    else lctx := lctx.setUserName x.fvarId! `_
  withLCtx lctx (← getLocalInstances) do
  let text (e : Expr) : MetaM String := Offer.show' ns (inBody e)
  let binders ← used.mapM (binder · text)
  let quantified ← exs.mapM fun x => return s!"∃ {← x.fvarId!.getUserName} : {← text (← inferType x)}, "
  let (inner, outer) := facts.partition fun f => exs.any fun x => f.containsFVar x.fvarId!
  let conj (fs : Array Expr) : MetaM (List String) := return (← fs.mapM (conjunct text)).toList
  let last := String.join quantified.toList ++ " ∧\n    ".intercalate (← conj inner)
  let out := s!"/-- The invariant of `{name}`, a loop that counts `{L.index}`: the postcondition of `{relName ns rule}`\n\
    for as many iterations as are done. -/\n\
    def {name}.inv {String.join binders.toList}(s : {← text L.σ}) (G : {← text (← inferType G')}) \
    (m : Zig.Mem) (_ : Nat) : Prop :=\n  \
    {" ∧\n  ".intercalate ((← conj outer) ++ (if inner.isEmpty then [] else [last]))}\n"
  Protocol.elaborate ns out
  return {
    family := "count", text := out, pruned := #[], imports := #[]
    credits := Json.mkObj [("none", "a concurrent loop: its run in a protocol counts the stops left, not credits")]
    unwalked? := some "the step is the module's proof: the premises of the body's calls are its arguments" }

end Count

/-- The counted statement in a protocol (`Air2Lean/InvGenCountProtocol.lean`): a loop that counts, run by a function whose
statement is a run in a protocol. -/
def countProtocolFamily : Family := fun ns body again contracts => do
  let some (rule, _) ← Retry.statementOf? body contracts fun e => (Protocol.stepOf? e).map (·.1) | return none
  Count.defineIn ns body again rule

end Air2Lean.InvGen
