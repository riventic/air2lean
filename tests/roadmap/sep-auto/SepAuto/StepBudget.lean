import ZigLean.Sep.Fsym.AutoAll

/-!
# `fsym`: the step budget (`docs/proof-automation.md`, "Debugging and budget")

`stepBudget` counts the steps that do not make the program shorter. A command that a rule runs and an
`if` that is replaced by a branch start it anew, so the length of a program is no limit (ledger
#fsym-step-budget): the programs here have more commands and branches than the budget has steps. A walk
that goes on without either still stops, with its goal and the reason `fuel_exhausted`.
-/

namespace SepAuto.StepBudget

open Lean Meta Elab Tactic Zig Zig.FAssn Zig.Auto

/-! ## Long programs -/

/-- `n` stores in a row, each behind a call. -/
def stores (p : Ptr) : Nat → MemM Unit
  | 0 => pure ()
  | n + 1 => do
    Zig.store 4 p (BitVec.ofNat 32 n)
    stores p n

set_option maxHeartbeats 300000 in
theorem long_stores (p : Ptr) (x : BitVec 32) :
    FTotalTriple (up (pts p 4 x)) (stores p (stepBudget + 50)) (fun _ => up (pts p 4 (0 : BitVec 32))) := by
  fsym

/-- `n` decided branches in a row, with no command between them. -/
def branches (x : BitVec 32) : Nat → MemM (BitVec 32)
  | 0 => pure x
  | n + 1 => if x.toNat < 10 then branches x n else pure 0

theorem long_branches (x : BitVec 32) (h : x.toNat < 5) :
    FTotalTriple emp (branches x (stepBudget + 50)) (fun r => ⟪r = x⟫) := by
  fsym

/-- `n` concurrent steps in a row. -/
def steps {Tgt : Type} (p : Ptr) : Nat → ConcM Tgt Unit
  | 0 => pure ()
  | n + 1 => do
    ConcM.liftMem (Zig.store 4 p (BitVec.ofNat 32 n))
    steps p n

set_option maxHeartbeats 450000 in
theorem long_steps {Tgt : Type} (p : Ptr) (x : BitVec 32) :
    CTriple (Tgt := Tgt) (up (pts p 4 x)) (steps p (stepBudget + 50)) (fun _ => up (pts p 4 (0 : BitVec 32))) := by
  fsym

/-! ## Walks without progress -/

/-- `n` calls in a row that do nothing. -/
def calls : Nat → MemM Unit
  | 0 => pure ()
  | n + 1 => calls n

theorem few_calls : FTotalTriple emp (calls 40) (fun _ => emp) := by
  fsym

/-- The walk of `ty` stops with one goal, for want of steps. -/
private def exhausted (ty : Expr) (user : Array Expr := #[]) : TacticM Unit := do
  let g ← mkFreshExprSyntheticOpaqueMVar ty
  let (gs, report) ← runReport g.mvarId! user
  unless gs.length == 1 && report.residuals.size == 1 &&
      report.residuals.all (·.origin.reason == "fuel_exhausted") do
    throwError "expected a stop for want of steps: {Report.line report}"

example : True := by
  run_tac do
    exhausted (← elabTerm (← `(FTotalTriple emp (calls (stepBudget + 50)) (fun _ => emp))) none)
  trivial

set_option linter.unusedVariables false in
/-- A rule of a protocol's run that only restates its command. -/
example {Tgt γ : Type} (P : Zig.Conc.Proto Tgt γ) (t : ThreadId) (G : ThreadId → γ) (m : Mem) (n : Nat)
    (c : ConcM Tgt Unit)
    (h : ∀ Q : Unit → (ThreadId → γ) → Mem → Nat → Prop, P.WP t c Q G m n → P.WP t c Q G m n) : True := by
  run_tac do
    exhausted (← elabTerm (← `($(mkIdent `P).WP $(mkIdent `t) $(mkIdent `c) (fun _ _ _ _ => True)
      $(mkIdent `G) $(mkIdent `m) $(mkIdent `n))) none) #[(← getLocalDeclFromUserName `h).toExpr]
  trivial

end SepAuto.StepBudget
