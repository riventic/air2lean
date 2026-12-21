import Proofs.Basic.Inv
import ZigLean.Sep.Full.AutoAll

/-!
# A generated invariant of a pure function's loop rejects a mutated body

`air2lean-invgen` generated the invariant, measure and exit post of `Basic.sum.loop7`, the loop of
the pure function `sum` of `examples/basic/basic.zig` (`Proofs/Basic/Inv.lean`, a fold over the
items; `Proofs/Basic/Proofs.lean` proves `sum_total` with it by `fsym`). The generator is
untrusted: only the walk of the loop's step accepts its output. Here the same three definitions
are registered for two copies of the loop body:

* `same.loop7`, the generated body unchanged: `fsym` walks the lifted loop (the control);
* `off.loop7`, a mutated body that adds each item plus one: the walk of the step leaves goals,
  which are inspected, never admitted.
-/

namespace PureLoops
open Zig Zig.Full Zig.Full.FAssn Zig.Full.Auto Basic

/-- The body of `Basic.sum.loop7`, unchanged. -/
def same.loop7 (p0 : Array (BitVec 32)) (i5 : BitVec 64) : Zig.M sumLocals sumExit :=
  sum.loop7 p0 i5

/-- The body of `Basic.sum.loop7` with `total += xs[i] + 1`. -/
def off.loop7 (p0 : Array (BitVec 32)) (i5 : BitVec 64) : Zig.M sumLocals sumExit := do
  let i8 ← pure ((← get).local3)
  match ← ((do
    let i10 ← pure (i8)
    let i11 ← pure (i5)
    let i12 ← pure (Zig.lt false i10 i11)
    if i12 then (do
      let i14 ← Zig.call (Zig.index p0 i8)
      let i15 ← pure ((← get).total)
      let i16 ← Zig.intCast false false 64 i14 (safe := false)
      let i17 ← Zig.add false i15 (i16 + 1)
      modify (fun s => { s with total := i17 })
      pure .br9)
    else (do
      pure .br6)) : Zig.M sumLocals sumExit) with
  | .br9 => (do
    let i21 ← Zig.add false i8 (1 : BitVec 64) (safe := false)
    modify (fun s => { s with local3 := i21 })
    pure .rep7)
  | e => pure e

@[fsym_inv] def same.loop7.inv (p0 : Array (BitVec 32)) (i5 : BitVec 64) (s0 s : sumLocals) : FAssn :=
  sum.loop7.inv p0 i5 s0 s
@[fsym_inv] def same.loop7.meas (p0 : Array (BitVec 32)) (i5 : BitVec 64) (s : sumLocals) : Nat :=
  sum.loop7.meas p0 i5 s
@[fsym_inv] def same.loop7.post (p0 : Array (BitVec 32)) (i5 : BitVec 64) (s0 : sumLocals)
    (r : sumExit × sumLocals) : FAssn :=
  sum.loop7.post p0 i5 s0 r

@[fsym_inv] def off.loop7.inv (p0 : Array (BitVec 32)) (i5 : BitVec 64) (s0 s : sumLocals) : FAssn :=
  sum.loop7.inv p0 i5 s0 s
@[fsym_inv] def off.loop7.meas (p0 : Array (BitVec 32)) (i5 : BitVec 64) (s : sumLocals) : Nat :=
  sum.loop7.meas p0 i5 s
@[fsym_inv] def off.loop7.post (p0 : Array (BitVec 32)) (i5 : BitVec 64) (s0 : sumLocals)
    (r : sumExit × sumLocals) : FAssn :=
  sum.loop7.post p0 i5 s0 r

/-- **The control**: the unchanged body walks by the generated definitions. -/
theorem same_total (xs : Array (BitVec 32)) (hs : xs.size < 2 ^ 64)
    (hsum : (xs.toList.map BitVec.toNat).sum < 2 ^ 64) :
    FTotalTriple emp
      (StateT.lift ((Zig.loop (same.loop7 xs (Zig.len xs)) sum.again7).run { total := 0, local3 := 0 }) :
        MemM (sumExit × sumLocals))
      (fun r => ⟪r.1 = .br6 ∧ r.2.total.toNat = (xs.toList.map BitVec.toNat).sum⟫) := by
  fsym

section
open Lean Meta Elab Tactic Zig.Full.Auto.Report
set_option hygiene false

set_option linter.unusedVariables false in
/-- **The mutated body is rejected**: the lifted loop rule applies (the generated invariant holds
at the entry) and the walk leaves goals, all in the step (whose postcondition names the
measure). -/
example (xs : Array (BitVec 32)) (hs : xs.size < 2 ^ 64)
    (hsum : (xs.toList.map BitVec.toNat).sum < 2 ^ 64) : True := by
  run_tac withMainContext do
    let ty ← elabTerm (← `(FTotalTriple emp
      (StateT.lift ((Zig.loop (off.loop7 xs (Zig.len xs)) sum.again7).run { total := 0, local3 := 0 }) :
        MemM (sumExit × sumLocals))
      (fun r => ⟪r.1 = .br6 ∧ r.2.total.toNat = (xs.toList.map BitVec.toNat).sum⟫))) none
    let g ← mkFreshExprSyntheticOpaqueMVar ty
    let (gs, report) ← runReport g.mvarId!
    let inStep (r : Residual) := (r.origin.source.text.splitOn "off.loop7.meas").length > 1
    unless !gs.isEmpty && report.residuals.all inStep do
      throwError "off.loop7: the mutated loop was not rejected by the walk of its step: {line report}"
  trivial

end

end PureLoops
