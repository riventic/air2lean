import Lean.Elab.Tactic.Omega

/-!
# `omega` within the heartbeat limit (`ZigLean/Sep/Fsym/Omega.lean`)

`boundedOmega` is the procedure of Lean's `omega` on the same data and with the same certificates
(`Lean.Elab.Tactic.Omega`: the linear combination of a term, a problem's constraints, the choice of the
variable to eliminate), with two differences:

* **A hard equality is cheap.** An equality without a coefficient `±1` (as `x % 8 = 0` and others on the
  same names give) is solved by a new variable, whose atom contains the list of all the atoms before it.
  Lean's `omega` looks that atom up like any other: `Meta.canon` hashes it as a tree (its cache keeps no
  application), and the atom after `n` others of its kind has more than `2 ^ n` nodes as a tree. The
  invariant generator did not end on such a question. The atom is new by construction, so `solveHard`
  numbers it without the lookup.
* **The heartbeat limit holds.** Lean's `omega` has no check of its own, neither while it solves equalities
  nor while it eliminates variables, where the products of lower and upper bounds multiply: with
  `maxHeartbeats 5000`, 84 inequalities over nine names passed 9 GB. Here each equality and each lower bound
  checks it. The elimination also stops at the first contradiction, where Lean's builds the products that are
  left.

Ledger #omega-hard-equality-lookup says when this file goes.
-/

namespace Zig.Auto

open Lean Meta Elab.Tactic.Omega Lean.Omega

/-- `Problem.dealWithHardEquality` without the lookup of the new atom. -/
def solveHard (p : Problem) (c : Coeffs) : OmegaM Problem := do
  let some ⟨_, ⟨some r, some r'⟩, j⟩ := p.constraints[c]? | return p
  let m := c.minNatAbs + 1
  -- the value of the new variable, from the atoms so far
  let x := mkApp3 (.const ``bmod_div_term []) (toExpr m) (toExpr c) (← atomsCoeffs)
  let i := (← getThe Elab.Tactic.Omega.State).atoms.size
  modifyThe Elab.Tactic.Omega.State fun s => { s with atoms := s.atoms.insert x i }
  if hr : r' = r then
    return p.addConstraint { coeffs := _, constraint := _, justification := (hr ▸ j).bmod m r i }
  else throwError "omega: a constraint that is no equality"

/-- `Problem.solveEqualities` over `solveHard`, with the heartbeat limit. -/
partial def solveEqualities (p : Problem) : OmegaM Problem := do
  unless p.possible do return p
  let some (c, m) := p.selectEquality | return p
  checkSystem "omega"
  solveEqualities (← if m = 1 then pure (p.solveEasyEquality c) else solveHard p c)

/-- The lemma that restates a relation over `Nat`, `Int` or `Fin` (`α`), one step nearer to `a = 0` or
`0 ≤ a` over `Int`. -/
def restatement (rel α : Name) : Option Name :=
  match rel, α with
  | ``Eq, ``Nat => ``Int.ofNat_congr
  | ``Eq, ``Int => ``Int.sub_eq_zero_of_eq
  | ``Eq, ``Fin => ``Fin.val_congr
  | ``LE.le, ``Nat => ``Int.ofNat_le_of_le
  | ``LE.le, ``Int => ``Int.sub_nonneg_of_le
  | ``LE.le, ``Fin => ``Fin.val_le_of_le
  | ``LT.lt, ``Nat => ``Int.ofNat_lt_of_lt
  | ``LT.lt, ``Int => ``Int.add_one_le_of_lt
  | ``LT.lt, ``Fin => ``Fin.val_add_one_le_of_lt
  | ``GT.gt, ``Nat => ``Nat.lt_of_gt
  | ``GT.gt, ``Int => ``Int.lt_of_gt
  | ``GT.gt, ``Fin => ``Fin.val_add_one_le_of_gt
  | ``GE.ge, ``Nat => ``Nat.le_of_ge
  | ``GE.ge, ``Int => ``Int.le_of_ge
  | ``GE.ge, ``Fin => ``Fin.val_le_of_ge
  | ``Ne, ``Nat => ``Nat.lt_or_gt_of_ne
  | ``Ne, ``Int => ``Int.lt_or_gt_of_ne
  | ``Dvd.dvd, ``Nat => ``Nat.mod_eq_zero_of_dvd
  | ``Dvd.dvd, ``Int => ``Int.emod_eq_zero_of_dvd
  | _, _ => none

/-- `MetaProblem.addFact` over `solveEqualities`: the problem `p` with the fact `h`, and the number of
facts that this adds. -/
partial def addFact (p : MetaProblem) (h : Expr) : OmegaM (MetaProblem × Nat) := do
  unless p.problem.possible do return (p, 0)
  let t ← instantiateMVars (← whnfR (← inferType h))
  let decidable (φ : Expr) : Expr := .app (.const ``Classical.propDecidable []) φ
  if let .forallE _ x y _ := t then
    unless t.isArrow && (← isProp x) && (← isProp y) do return (p, 0)
    return ← addFact p (mkApp4 (.const ``Decidable.not_or_of_imp []) x y (decidable x) h)
  match_expr t with
  | Not φ =>
    let some h' ← MetaProblem.pushNot h φ | return (p, 0)
    addFact p h'
  | And a b =>
    let (p, n) ← addFact p (mkApp3 (.const ``And.left []) a b h)
    let (p, m) ← addFact p (mkApp3 (.const ``And.right []) a b h)
    return (p, n + m)
  | Or _ _ => return ({ p with disjunctions := p.disjunctions.insert h }, 1)
  | Iff a b => addFact p (mkApp4 (.const ``Decidable.and_or_not_and_not_of_iff []) a b (decidable b) h)
  | Exists α φ => addFact p (mkApp3 (.const ``Exists.choose_spec [← getLevel α]) α φ h)
  | Subtype α φ => addFact p (mkApp3 (.const ``Subtype.property [← getLevel α]) α φ h)
  | Prod.Lex _ _ _ _ _ _ => addFact p (← mkAppM ``Prod.of_lex #[h])
  | _ =>
    let args := t.getAppArgs
    let some α := args[0]? | return (p, 0)
    let some lem := restatement t.getAppFn.constName α.getAppFn.constName | return (p, 0)
    let (x, y) := (args[args.size - 2]!, args.back!)
    if lem == ``Int.sub_eq_zero_of_eq && y.int? == some 0 then
      return (← addLinear p x fun pr lc prf =>
        pr.addEquality lc.const lc.coeffs (some do mkEqTrans (← mkEqSymm (← prf)) h), 1)
    if lem == ``Int.sub_nonneg_of_le then
      if x.int? == some 0 then
        return (← addLinear p y fun pr lc prf =>
          pr.addInequality lc.const lc.coeffs (some do mkAppM ``le_of_le_of_eq #[h, ← prf]), 1)
      return ← addFact p (mkApp3 (.const lem []) y x h)
    addFact p (mkAppN (.const lem []) (α.getAppArgs ++ #[x, y, h]))
where
  /-- The constraint `add` on the linear combination of `e`, with the facts about its new atoms. -/
  addLinear (p : MetaProblem) (e : Expr)
      (add : Problem → LinearCombo → OmegaM Expr → Problem) : OmegaM MetaProblem := do
    let (lc, prf, facts) ← asLinearCombo e
    return { p with
      facts := facts.filter (!p.processedFacts.contains ·) ++ p.facts
      problem := ← solveEqualities (add p.problem lc prf) }

/-- `MetaProblem.processFacts` over `addFact`. -/
partial def processFacts (p : MetaProblem) (n := 0) : OmegaM (MetaProblem × Nat) := do
  let h :: facts := p.facts | return (p, n)
  if p.processedFacts.contains h then return ← processFacts { p with facts } n
  let (p, k) ← addFact { p with facts, processedFacts := p.processedFacts.insert h } h
  processFacts p (n + k)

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
  let (m, _) ← processFacts m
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
      let (m, n) ← processFacts { m with facts := [h₁], disjunctions := rest }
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
