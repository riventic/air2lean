import ZigLean.Sep.Full.AutoAll
import Proofs.Basic.Gen
import Proofs.Pointers.Gen

/-!
# The AIR instruction of a residual goal (P08, ledger #residual-air-site)

`set_option fsym.report true in fsym` names the command each residual goal stopped at by its
generated binder (`origin.air`: `inst`, `binder`, `locals`), or says why it cannot (`reason`).
Part 1 runs every rewrite of the program normal form that rebinds a continuation on a small
program and pins that the generated name survives it or the site is null, never another ID.
Part 2 pins the reports of committed translations; `test_residual_sites.py` maps them to their
AIR instructions and Zig lines (`expected.txt`). docs/counterexamples.md §Residual goals.
-/

namespace ResidualSites

open Zig Zig.Full FAssn

/-! ## 1. Each rebinding rewrite keeps the generated name or gives none -/

section Rewrites

variable (p : Ptr)

-- `StateT.run_bind`, then the step's `pure (a, s)` packing (`bindAssocNaming`): the load's
-- result keeps `i5`; the locals after it are `Unit` (no structure: `unknown_function`).
example : FTotalTriple emp
    ((do let i5 ← Zig.callM (Zig.load (BitVec 32) 4 p); Zig.callM (Zig.load (BitVec 32) 4 (p.add i5.toNat))
      : MM Unit (BitVec 32)).run' ())
    (fun _ => emp) := by
  set_option fsym.report true in fsym
  all_goals sorry

-- `lift_bind` of a `Result` program: the `add`'s result keeps `i3`.
example (a b : BitVec 32) : FTotalTriple emp
    (StateT.lift (do let i3 ← Zig.add false a b; Zig.add false i3 b : Result (BitVec 32)) : MemM _)
    (fun _ => emp) := by
  set_option fsym.report true in fsym
  all_goals sorry

-- `bind_assoc` whose inner continuation is generated: the load keeps the inner `i3`, not `i5`.
example : FTotalTriple emp
    ((Zig.load (BitVec 32) 4 p >>= fun i3 => Zig.load (BitVec 32) 4 p) >>= fun i5 => pure i5)
    (fun _ => emp) := by
  set_option fsym.report true in fsym
  all_goals sorry

-- `bind_assoc` whose inner continuation is no packing and not generated: no instruction (the
-- outer `i5` names the inner program's result, not the load's).
example : FTotalTriple emp
    ((Zig.load (BitVec 32) 4 p >>= fun x => Zig.load (BitVec 32) 4 (p.add x.toNat)) >>= fun i5 =>
      pure i5)
    (fun _ => emp) := by
  set_option fsym.report true in fsym
  all_goals sorry

-- a unit command: the translator does not name it (yet), so no instruction, also not the
-- generated name of a later command (`i9`).
example (v : BitVec 32) : FTotalTriple emp
    (do Zig.store (α := BitVec 32) 4 p v; let i9 ← Zig.load (BitVec 32) 4 p; pure i9 : MemM _)
    (fun _ => emp) := by
  set_option fsym.report true in fsym
  all_goals sorry

-- the last command of its block has no continuation, so no instruction, also not the
-- generated name of an earlier result (`i3`).
example (q : Ptr) (x : BitVec 32) : FTotalTriple (up (pts p 4 x))
    (do let i3 ← Zig.load (BitVec 32) 4 p; Zig.load (BitVec 32) 4 (q.add i3.toNat) : MemM _)
    (fun _ => emp) := by
  set_option fsym.report true in fsym
  all_goals sorry

end Rewrites

/-! ## 2. Committed translations (`expected.txt`: their AIR instructions and Zig lines) -/

-- `weightedTardiness`: the overflow of its `add` (`i3`) and of its `mul` (`i8`).
example (j : Basic.Job) (start : BitVec 32) :
    FTotalTriple emp (StateT.lift (Basic.weightedTardiness j start) : MemM _) (fun _ => emp) := by
  set_option fsym.report true in fsym
  all_goals sorry

-- `addTo` without ownership of `p`: its load (`i2`), the first step of a body with locals.
example (p : Ptr) (delta : BitVec 32) :
    FTotalTriple emp (Pointers.addTo p delta) (fun _ => emp) := by
  set_option fsym.report true in fsym
  all_goals sorry

-- `addTo` without its bound: the overflow of its `add` (`i4`).
example (p : Ptr) (delta : BitVec 32) (old : BitVec 64) :
    FTotalTriple (up (pts p 8 old)) (Pointers.addTo p delta)
      (fun _ => up (pts p 8 (old + delta.setWidth 64))) := by
  set_option fsym.report true in fsym
  all_goals sorry

-- `same` without provenance facts: its pointer comparison (`i2`, a `callM`).
example (p q : Ptr) :
    FTotalTriple emp (Pointers.same p q) (fun r => ⟪r = decide (p.off = q.off)⟫ ⋆ emp) := by
  set_option fsym.report true in fsym
  all_goals sorry

end ResidualSites
