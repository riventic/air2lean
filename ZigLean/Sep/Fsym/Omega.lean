import Lean.Elab.Tactic.Omega

/-!
# `omega` within the heartbeat limit (`ZigLean/Sep/Fsym/Omega.lean`)

Lean's `omega` never checks the heartbeat limit while it eliminates variables: `Problem.fourierMotzkin`
builds every product of a lower with an upper bound in one pure loop, and `Problem.elimination` goes from
one variable to the next without a check. Where the products multiply, neither `maxHeartbeats` nor a
probe's budget ends the call: an undecided remainder `(A + off + i) % 2 = 0` among 80 facts ran 6.3M
heartbeats in a budget of 5000, and the invariant generator did not end (ledger #omega-unbounded).

`boundedOmega` is the same procedure on the same data (`Lean.Elab.Tactic.Omega`: the facts' translation,
the choice of the variable, the certificates), with the check in the loops. It also stops at the first
contradiction of a step, where Lean's builds the products that are left.
-/

namespace Zig.Auto

open Lean Meta Elab.Tactic.Omega

/-- `Problem.solveEqualities` with the heartbeat limit. -/
partial def solveEqualities (p : Problem) : OmegaM Problem := do
  unless p.possible do return p
  let some (c, m) := p.selectEquality | return p
  checkSystem "omega"
  solveEqualities (← p.solveEquality c m)

/-- `Problem.elimination` (`Problem.fourierMotzkin` for one variable after another) with the heartbeat
limit, checked for each lower bound. -/
partial def eliminate (p : Problem) : OmegaM Problem := do
  let p ← solveEqualities p
  if !p.possible || p.isEmpty then return p
  let data ← Problem.fourierMotzkinSelect p.fourierMotzkinData
  let mut r : Problem := { assumptions := p.assumptions, eliminations := p.eliminations }
  for f in data.irrelevant do r := r.insertConstraint f
  for (f, b) in data.lowerBounds do
    checkSystem "omega"
    for (g, a) in data.upperBounds do
      r := r.addConstraint (Fact.combo a f (-b) g).tidy
      unless r.possible do return r
  eliminate r

/-- `omegaImpl` and `splitDisjunction` over `eliminate`: a proof of `False` from the facts of `m`, by
cases on its disjunctions where the linear facts have no contradiction. -/
partial def refuteByOmega (m : MetaProblem) : OmegaM Expr := do
  let (m, _) ← m.processFacts
  guard m.facts.isEmpty
  if let some pf := (← eliminate m.problem).proveFalse? then return ← instantiateMVars (← pf)
  split m
where
  split (m : MetaProblem) : OmegaM Expr := do
    let h :: rest := m.disjunctions | throwError "omega found no contradiction"
    checkSystem "omega"
    let ty ← whnfD (← inferType h)
    let_expr Or a b := ty | throwError "omega: no disjunction{indentExpr ty}"
    -- a case that gives no new fact is no use: the next disjunction
    let left? ← withoutModifyingState do withLocalDeclD `h₁ a fun h₁ => do
      let (m, n) ← { m with facts := [h₁], disjunctions := rest }.processFacts
      if n == 0 then return none
      return some (← mkLambdaFVars #[h₁] (← refuteByOmega m))
    let some left := left? | split { m with disjunctions := rest }
    withLocalDeclD `h₂ b fun h₂ => do
      let right ← refuteByOmega { m with facts := [h₂], disjunctions := rest }
      return mkApp6 (mkConst ``Or.elim) a b (mkConst ``False) h left (← mkLambdaFVars #[h₂] right)

/-- `Lean.Elab.Tactic.Omega.omega` within the heartbeat limit: assigns the goal `g : False` a proof from
`facts`. -/
def boundedOmega (facts : List Expr) (g : MVarId) : MetaM Unit := g.withContext do
  g.assign (← OmegaM.run (refuteByOmega { facts }) {})

end Zig.Auto
