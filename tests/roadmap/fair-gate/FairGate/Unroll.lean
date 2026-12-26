import ZigLean.Conc.Alone
import Proofs.Sync.Gate

/-!
# The kernel computes the first turns of `gatePair`, for every large fuel

`loop_eq_unroll` (ZigLean/Loop.lean) unfolds the first iterations of the loops in the programs of a
goal. The goal is then closed by `Eq.refl`, which the kernel checks with the fuel `k + 60` for a free
`k`.
-/

namespace Zig.FairGate
open Zig Zig.Conc Zig.Sched Sync

/-- Close `l = r` by `Eq.refl r`, which only the kernel checks. -/
def kernelRefl : Lean.Elab.Tactic.TacticM Unit := do
  let g ← Lean.Elab.Tactic.getMainGoal
  let t := (← Lean.instantiateMVars (← g.getType)).consumeMData
  let some (α, _, r) := t.eq? | throwError "not an equation{Lean.indentExpr t}"
  g.assign (Lean.mkApp2 (Lean.mkConst ``Eq.refl [← Lean.Meta.getLevel α]) α r)

abbrev env : Env := ⟨.any, .available⟩
abbrev m0 : Mem := mem0 .fresh

end Zig.FairGate
