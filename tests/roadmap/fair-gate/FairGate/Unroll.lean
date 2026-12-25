import FairGate.Alone
import Proofs.Sync.Gate

/-!
# The kernel computes the first turns of `gatePair`, for every large fuel

`Zig.loop` is a `partial_fixpoint`, which the kernel does not unfold. `unroll u` unfolds its first
`u` iterations; `loop_eq_unroll` puts it into the programs of a goal. The goal is then closed by
`Eq.refl`, which the kernel checks with the fuel `k + 60` for a free `k`.
-/

namespace Zig.FairGate
open Zig Zig.Conc Zig.Sched Sync

/-- `loop`, its first `u` iterations unfolded, so that the kernel computes them. -/
def unroll {m : Type → Type} [Monad m] [∀ α, Lean.Order.CCPO (m α)] [Lean.Order.MonoBind m]
    {ε : Type} : Nat → m ε → (ε → Bool) → m ε
  | 0, body, again => loop body again
  | u + 1, body, again => do
    let e ← body
    if again e then unroll u body again else pure e

theorem loop_eq_unroll {m : Type → Type} [Monad m] [∀ α, Lean.Order.CCPO (m α)]
    [Lean.Order.MonoBind m] {ε : Type} (u : Nat) (body : m ε) (again : ε → Bool) :
    loop body again = unroll u body again := by
  induction u with
  | zero => rfl
  | succ u ih => rw [loop.eq_1, ih]; rfl

/-- Close `l = r` by `Eq.refl r`, which only the kernel checks. -/
def kernelRefl : Lean.Elab.Tactic.TacticM Unit := do
  let g ← Lean.Elab.Tactic.getMainGoal
  let t := (← Lean.instantiateMVars (← g.getType)).consumeMData
  let some (α, _, r) := t.eq? | throwError "not an equation{Lean.indentExpr t}"
  g.assign (Lean.mkApp2 (Lean.mkConst ``Eq.refl [← Lean.Meta.getLevel α]) α r)

abbrev env : Env := ⟨.any, .available⟩
abbrev m0 : Mem := mem0 .fresh

end Zig.FairGate
