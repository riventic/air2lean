import ZigLean.Sep.Fsym.AutoAll
import Proofs.Basic.Gen
import Proofs.Slices.Gen
import Proofs.Pointers.Gen

/-!
# The AIR instruction of a residual goal (P08, ledger #residual-air-site)

`set_option fsym.report true in fsym` names the command each residual goal stopped at by its
generated binder (`origin.air`: `inst`, `binder`, `locals`), or says why it cannot (`reason`).
Part 1 runs every rewrite of the program normal form that rebinds a continuation on a small
program: the generated name survives it or the site is null, never another ID. Part 2 stops
walks of committed translations. Each walk stops (its unsolved goals are dropped); the reports
it prints are checked by `test_residual_sites.py`, which maps them to their AIR instructions and
Zig lines (`expected.txt`). docs/counterexamples.md §Residual goals.
-/

namespace ResidualSites

open Zig FAssn

/-! ## 1. Each rebinding rewrite keeps the generated name or gives none -/

section Rewrites

variable (p : Ptr)

-- `StateT.run_bind`, then the step's `pure (a, s)` packing (`bindAssocNaming`): the load's
-- result keeps `i5`; the locals after it are `Unit` (no structure: `unknown_function`).
#guard_msgs (drop error) in
example : FTotalTriple emp
    ((do let i5 ← Zig.callM (Zig.load (BitVec 32) 4 p); Zig.callM (Zig.load (BitVec 32) 4 (p.add i5.toNat))
      : MM Unit (BitVec 32)).run' ())
    (fun _ => emp) := by
  set_option fsym.report true in fsym

-- `lift_bind` of a `Result` program: the `add`'s result keeps `i3`.
#guard_msgs (drop error) in
example (a b : BitVec 32) : FTotalTriple emp
    (StateT.lift (do let i3 ← Zig.add false a b; Zig.add false i3 b : Result (BitVec 32)) : MemM _)
    (fun _ => emp) := by
  set_option fsym.report true in fsym

-- `bind_assoc` whose inner continuation is generated: the load keeps the inner `i3`, not `i5`.
#guard_msgs (drop error) in
example : FTotalTriple emp
    ((Zig.load (BitVec 32) 4 p >>= fun i3 => Zig.load (BitVec 32) 4 p) >>= fun i5 => pure i5)
    (fun _ => emp) := by
  set_option fsym.report true in fsym

-- `bind_assoc` whose inner continuation is no packing and not generated: no instruction (the
-- outer `i5` names the inner program's result, not the load's).
#guard_msgs (drop error) in
example : FTotalTriple emp
    ((Zig.load (BitVec 32) 4 p >>= fun x => Zig.load (BitVec 32) 4 (p.add x.toNat)) >>= fun i5 =>
      pure i5)
    (fun _ => emp) := by
  set_option fsym.report true in fsym

-- a unit command without a generated name (hand-written): no instruction, also not the
-- generated name of a later command (`i9`).
#guard_msgs (drop error) in
example (v : BitVec 32) : FTotalTriple emp
    (do Zig.store (α := BitVec 32) 4 p v; let i9 ← Zig.load (BitVec 32) 4 p
        Zig.load (BitVec 32) 4 (p.add i9.toNat) : MemM _)
    (fun _ => emp) := by
  set_option fsym.report true in fsym

-- a block whose value is a constant: after `StateT.run` its unit store packs the constant, not
-- the store's result, so the store does not take the block's generated name (`i7`).
#guard_msgs (drop error) in
example (v : BitVec 32) : FTotalTriple emp
    ((do let i7 ← (do Zig.callM (Zig.store (α := BitVec 32) 4 p v); pure (5 : BitVec 32))
         Zig.callM (Zig.load (BitVec 32) 4 (p.add i7.toNat)) : MM Unit (BitVec 32)).run' ())
    (fun _ => emp) := by
  set_option fsym.report true in fsym

-- the last command of its block has no continuation, so no instruction, also not the
-- generated name of an earlier result (`i3`) or another binder of the goal (`i7`).
#guard_msgs (drop error) in
example (q : Ptr) (x : BitVec 32) : FTotalTriple (up (pts p 4 x))
    (do let i3 ← Zig.load (BitVec 32) 4 p; Zig.load (BitVec 32) 4 (q.add i3.toNat) : MemM _)
    (fun i7 => ⟪i7 = x⟫ ⋆ emp) := by
  set_option fsym.report true in fsym

end Rewrites

/-! ## 2. Committed translations (`expected.txt`: their AIR instructions and Zig lines) -/

-- `weightedTardiness`: the overflow of its `add` (`i3`) and of its `mul` (`i8`).
#guard_msgs (drop error) in
example (j : Basic.Job) (start : BitVec 32) :
    FTotalTriple emp (StateT.lift (Basic.weightedTardiness j start) : MemM _) (fun _ => emp) := by
  set_option fsym.report true in fsym

-- `addTo` without ownership of `p`: its load (`i2`), the first step of a body with locals.
#guard_msgs (drop error) in
example (p : Ptr) (delta : BitVec 32) :
    FTotalTriple emp (Pointers.addTo p delta) (fun _ => emp) := by
  set_option fsym.report true in fsym

-- `addTo` without its bound: the overflow of its `add` (`i4`).
#guard_msgs (drop error) in
example (p : Ptr) (delta : BitVec 32) (old : BitVec 64) :
    FTotalTriple (up (pts p 8 old)) (Pointers.addTo p delta)
      (fun _ => up (pts p 8 (old + delta.setWidth 64))) := by
  set_option fsym.report true in fsym

-- `setOpt` without ownership of `p`: its store (`_i2`), a unit command.
#guard_msgs (drop error) in
example (p : Ptr) (v : Option (BitVec 32)) :
    FTotalTriple emp (Pointers.setOpt p v) (fun _ => emp) := by
  set_option fsym.report true in fsym

-- `same` without provenance facts: its pointer comparison (`i2`, a `callM`).
#guard_msgs (drop error) in
example (p q : Ptr) :
    FTotalTriple emp (Pointers.same p q) (fun r => ⟪r = decide (p.off = q.off)⟫ ⋆ emp) := by
  set_option fsym.report true in fsym

-- `factorial` without the bound of its index: the reachable panic of the bounds check, which
-- ends its branch (`Zig.Error.site`).
#guard_msgs (drop error) in
example (n : BitVec 64) :
    FTotalTriple emp (StateT.lift (Slices.factorial n) : MemM _) (fun _ => emp) := by
  set_option fsym.report true in fsym

-- `sum` without an invariant: its loop, which ends its block (`sum.loop7`).
#guard_msgs (drop error) in
example (xs : Array (BitVec 32)) :
    FTotalTriple emp (StateT.lift (Basic.sum xs) : MemM _) (fun _ => emp) := by
  set_option fsym.report true in fsym

end ResidualSites
