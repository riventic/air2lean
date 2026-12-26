import DeadlineBudget.Gen
import ZigLean.Sep.Fsym.AutoAll
import ZigLean.Sep.Std.IoTimeout
import Proofs.Shared.Budget

/-!
# A solver under a time budget (C04), for every `std.Io` and every solver

`solveUntil` of `deadline_budget.zig` reads a monotone clock before every step of a solver, and stops at
the first read at or past the deadline, at an answer, or after `cap` steps. `solveUntil_spec` holds for
**every `Io`** whose slot `now` meets a clock's contract and **every solver** whose `step` meets a
solver's (`Budget.Model`, `Proofs/Shared/Budget.lean`): the steps of both are relations on ghost states,
so a step may be nondeterministic. `Budget.Post` is what the verdicts say.

* **Order.** With a clock that does not go back (`Budget.Ordered`; every clock with the contract
  `clockOrdPre`/`clockOrdPost` is one, `Budget.ofOrd_spec`), no step is done once the clock's bound is at
  the deadline (`Budget.Run.lt_deadline`).
* **Termination** (`solveUntil_total`): over a clock that returns within `dn` stops and a solver whose
  step returns within `ds`, the call returns within `dn + ds` stops for each round and the last test.
* **It decides** (`Budget.Post.decided`): when one of the clock's next `cap` reads is at or past the
  deadline, the verdict is an answer or a timeout.
-/

namespace DeadlineBudget.Client

open Zig Zig.FAssn Zig.Budget

/-- The nanoseconds of a timestamp. -/
abbrev nanos (t : Io_Timestamp) : Int := t.nanoseconds.toInt

/-- The verdict as `Budget.Post`'s outcome. -/
@[reducible] def outcome : Verdict → Outcome
  | .solved => .solved
  | .expired => .expired
  | .capped => .capped

variable [Ext]

/-- The environment's `now` functions: `Ext.call0`. -/
def nowEnv : EnvFn Tgt (Option Ptr × Io_Clock) Io_Timestamp := fun f a => Ext.call0 f a.1 a.2

/-- The program's `now` functions, at their addresses in `mem0`. -/
def nowTbl : Table Tgt (Option Ptr × Io_Clock) Io_Timestamp :=
  [(⟨some 90, 0⟩, fun a => ConcM.liftMem (tickNow a.1 a.2))]

/-- The environment's solvers: `Ext.call1`. -/
def stepEnv : EnvFn Tgt (Option Ptr) Bool := fun f a => Ext.call1 f a

/-- The program's solvers, at their addresses in `mem0`. -/
def stepTbl : Table Tgt (Option Ptr) Bool := [(⟨some 1, 0⟩, fun a => ConcM.liftMem (countStep a))]

/-- The invariant of the loop: a run of `s.i` rounds from the states `c` and `x`. Written by hand: the
loop is in no family of `air2lean-invgen` (engine ledger, `p09-budget-loops`). -/
@[fsym_inv] def _root_.DeadlineBudget.solveUntil.loop7.inv (_ext : Ext) (io : Io) (_sv : Solver)
    (dl : Io_Timestamp) (cap : BitVec 32) (κ σ : Type) (f : Ptr) (C : Model κ Io_Timestamp)
    (M : Model σ Bool) (c : κ) (x : σ) (s0 s : solveUntilLocals) : FAssn :=
  FAssn.ex fun c' : κ => FAssn.ex fun x' : σ =>
    ⟪s.i.toNat ≤ cap.toNat⟫ ⋆ ⟪Run Eq C.Step M.Step nanos (nanos dl) c x s.i.toNat c' x'⟫ ⋆
      vtR (io.vtable.add 704) [f] ⋆ C.own c' ⋆ M.own x' ⋆ plain

/-- The rounds left. -/
@[fsym_inv] def _root_.DeadlineBudget.solveUntil.loop7.meas (cap : BitVec 32) (s : solveUntilLocals) : Nat :=
  cap.toNat - s.i.toNat

/-- The exit post of the loop: the verdict's meaning; leaving the loop at its condition is `capped`. -/
@[fsym_inv] def _root_.DeadlineBudget.solveUntil.loop7.post (io : Io) (dl : Io_Timestamp) (cap : BitVec 32)
    (κ σ : Type) (f : Ptr) (C : Model κ Io_Timestamp) (M : Model σ Bool) (c : κ) (x : σ)
    (r : solveUntilExit × solveUntilLocals) : FAssn :=
  FAssn.ex fun c' : κ => FAssn.ex fun x' : σ =>
    ⟪(match r.1 with
      | .ret v => Post Eq C.Step M.Step nanos (nanos dl) c x cap.toNat (outcome v) c' x'
      | .br6 => Post Eq C.Step M.Step nanos (nanos dl) c x cap.toNat .capped c' x'
      | _ => False)⟫ ⋆
      vtR (io.vtable.add 704) [f] ⋆ C.own c' ⋆ M.own x' ⋆ plain

variable {κ σ : Type} {C : Model κ Io_Timestamp} {M : Model σ Bool} (io : Io) (f : Ptr)
  (hv : 0 ≤ io.vtable.off) (sv : Solver)

section Partial

variable
  (hC : ∀ c, FnSpec (stepPre C (io.userdata, .awake) c) (stepPost C c) (nowTbl.callOr nowEnv f))
  (hM : ∀ x, FnSpec (stepPre M sv.ctx x) (stepPost M x) (stepTbl.callOr stepEnv sv.step))

include hv hC hM

set_option maxHeartbeats 4000000 in
/-- **`solveUntil`**, for every `Io` with a clock and every solver (module doc). -/
theorem solveUntil_spec (dl : Io_Timestamp) (cap : BitVec 32) (c : κ) (x : σ) :
    CTriple (vtR (io.vtable.add 704) [f] ⋆ C.own c ⋆ M.own x ⋆ plain) (solveUntil io sv dl cap)
      (fun r => FAssn.ex fun c' : κ => FAssn.ex fun x' : σ =>
        ⟪Post Eq C.Step M.Step nanos (nanos dl) c x cap.toNat (outcome r) c' x'⟫ ⋆
        vtR (io.vtable.add 704) [f] ⋆ C.own c' ⋆ M.own x' ⋆ plain) := by
  fsym [fun c => (hC c).call (io.userdata, Io_Clock.awake), fun x => (hM x).call sv.ctx, stepPre, stepPost]

set_option maxHeartbeats 4000000 in
/-- **`solveWithin`**: the verdict of `solveUntil` for the deadline that is the budget after a first read
`t`, which leaves the clock in the state `c₁`. `hB`: the budget after any time of the clock is in the range
of a timestamp (`addDuration` is checked). -/
theorem solveWithin_spec (budget : Io_Duration)
    (hB : ∀ c t c', C.Step c t c' → IoTimeout.Fits (nanos t + budget.nanoseconds.toInt))
    (cap : BitVec 32) (c : κ) (x : σ) :
    CTriple (vtR (io.vtable.add 704) [f] ⋆ C.own c ⋆ M.own x ⋆ plain) (solveWithin io sv budget cap)
      (fun r => FAssn.ex fun t : Io_Timestamp => FAssn.ex fun c₁ : κ => FAssn.ex fun dl : Io_Timestamp =>
        FAssn.ex fun c' : κ => FAssn.ex fun x' : σ =>
        ⟪C.Step c t c₁ ∧ nanos dl = nanos t + budget.nanoseconds.toInt⟫ ⋆
        ⟪Post Eq C.Step M.Step nanos (nanos dl) c₁ x cap.toNat (outcome r) c' x'⟫ ⋆
        vtR (io.vtable.add 704) [f] ⋆ C.own c' ⋆ M.own x' ⋆ plain) := by
  fsym [fun c => (hC c).call (io.userdata, Io_Clock.awake), stepPre, stepPost, solveUntil_spec io f hv sv hC hM]
  · exact (hB _ _ _ ‹_›).add.1
  · exact (hB _ _ _ ‹_›).add.2

end Partial

/-! ## It returns -/

section Total

/-! `dn` stops pay for a read of the clock, `ds` for a step of the solver. The premises are in each theorem's
own header: with `f` a section variable the walk cannot replace `f` by the loaded pointer (engine ledger,
`p09-aux-decl-bound`). -/

set_option maxHeartbeats 4000000 in
/-- **`solveUntil` returns**, with `solveUntil_spec`'s post: within `dn + ds` stops for each of its at most
`cap` rounds and the loop's last test. -/
theorem solveUntil_total (io : Io) (f : Ptr) (hv : 0 ≤ io.vtable.off) (sv : Solver) {dn ds : Nat}
    (hC : ∀ c, FnSpec (stepPre C (io.userdata, .awake) c) (stepPost C c)
      fun a => (nowTbl.callOr nowEnv f a).deadline dn)
    (hM : ∀ x, FnSpec (stepPre M sv.ctx x) (stepPost M x)
      fun a => (stepTbl.callOr stepEnv sv.step a).deadline ds)
    (dl : Io_Timestamp) (cap : BitVec 32) (c : κ) (x : σ) :
    CTriple (vtR (io.vtable.add 704) [f] ⋆ C.own c ⋆ M.own x ⋆ plain)
      ((solveUntil io sv dl cap).deadline ((dn + ds) * (cap.toNat + 1)))
      (fun r => FAssn.ex fun c' : κ => FAssn.ex fun x' : σ =>
        ⟪Post Eq C.Step M.Step nanos (nanos dl) c x cap.toNat (outcome r) c' x'⟫ ⋆
        vtR (io.vtable.add 704) [f] ⋆ C.own c' ⋆ M.own x' ⋆ plain) := by
  have hn : ∀ c, CTriple _ ((nowTbl.callOr nowEnv f (io.userdata, .awake)).deadline dn) _ := fun c =>
    (hC c).call (io.userdata, .awake)
  have hs : ∀ x, CTriple _ ((stepTbl.callOr stepEnv sv.step sv.ctx).deadline ds) _ := fun x =>
    (hM x).call sv.ctx
  fsym [hn, hs, stepPre, stepPost]

set_option maxHeartbeats 4000000 in
/-- **`solveWithin` returns**, with `solveWithin_spec`'s post: one read more than `solveUntil`. -/
theorem solveWithin_total (io : Io) (f : Ptr) (hv : 0 ≤ io.vtable.off) (sv : Solver) {dn ds : Nat}
    (hC : ∀ c, FnSpec (stepPre C (io.userdata, .awake) c) (stepPost C c)
      fun a => (nowTbl.callOr nowEnv f a).deadline dn)
    (hM : ∀ x, FnSpec (stepPre M sv.ctx x) (stepPost M x)
      fun a => (stepTbl.callOr stepEnv sv.step a).deadline ds)
    (budget : Io_Duration)
    (hB : ∀ c t c', C.Step c t c' → IoTimeout.Fits (nanos t + budget.nanoseconds.toInt))
    (cap : BitVec 32) (c : κ) (x : σ) :
    CTriple (vtR (io.vtable.add 704) [f] ⋆ C.own c ⋆ M.own x ⋆ plain)
      ((solveWithin io sv budget cap).deadline (dn + (dn + ds) * (cap.toNat + 1)))
      (fun r => FAssn.ex fun t : Io_Timestamp => FAssn.ex fun c₁ : κ => FAssn.ex fun dl : Io_Timestamp =>
        FAssn.ex fun c' : κ => FAssn.ex fun x' : σ =>
        ⟪C.Step c t c₁ ∧ nanos dl = nanos t + budget.nanoseconds.toInt⟫ ⋆
        ⟪Post Eq C.Step M.Step nanos (nanos dl) c₁ x cap.toNat (outcome r) c' x'⟫ ⋆
        vtR (io.vtable.add 704) [f] ⋆ C.own c' ⋆ M.own x' ⋆ plain) := by
  have hn : ∀ c, CTriple _ ((nowTbl.callOr nowEnv f (io.userdata, .awake)).deadline dn) _ := fun c =>
    (hC c).call (io.userdata, .awake)
  fsym [hn, stepPre, stepPost, solveUntil_total io f hv sv hC hM]
  · exact (hB _ _ _ ‹_›).add.1
  · exact (hB _ _ _ ‹_›).add.2

end Total

end DeadlineBudget.Client
