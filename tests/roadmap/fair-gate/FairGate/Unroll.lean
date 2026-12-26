import ZigLean.Conc.Alone
import Proofs.Sync.Gate

/-!
# The kernel computes the first turns of a client, for every large fuel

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

/-- The thread of a tree that stops, and the memory of the stop. -/
def stopOf {β : Type} : {n : Nat} → CoN Tgt (β × Mem) n → TS Tgt β × Option Mem
  | _, .sync op m k => (.paused ⟨_, op, k⟩, some m)
  | _, .leaf _ => (.done, none)

/-- The memory before the last tick of the thread that stopped. -/
def untick (m : Mem) : Mem := { m with ticks := m.ticks - 1 }

end Zig.FairGate
