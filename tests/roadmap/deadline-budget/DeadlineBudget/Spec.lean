import DeadlineBudget.Gen
import ZigLean.Sep.Fsym.AutoAll
import Proofs.Shared.Budget

/-!
# What the solver under a time budget promises (C04)

The input of `air2lean-invgen` for the loop of `solveUntil` (`DeadlineBudget/Inv.lean`, `--contract`): the
statement of the function that runs it (`SolveStmt`), and the contracts of the two functions that the loop calls through
pointers, as rules for a call (`now_call`, `step_call`). `Client.lean` proves the statement.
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

section Calls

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

/-- A call of the clock's `now` through its pointer: a read of the clock `C`. -/
theorem now_call {κ : Type} {C : Model κ Io_Timestamp} {f : Ptr} {u : Option Ptr}
    (hC : ∀ c, FnSpec (stepPre C (u, .awake) c) (stepPost C c) (nowTbl.callOr nowEnv f)) (c : κ) :
    CTriple (C.own c) (nowTbl.callOr nowEnv f (u, .awake)) (fun t => FAssn.ex fun c' => ⟪C.Step c t c'⟫ ⋆ C.own c') :=
  ((hC c).call (u, .awake)).pre fun _ h => sep_lift.2 ⟨rfl, h⟩

/-- A call of a solver's `step` through its pointer: a step of the solver `M`. -/
theorem step_call {σ : Type} {M : Model σ Bool} {g : Ptr} {u : Option Ptr}
    (hM : ∀ x, FnSpec (stepPre M u x) (stepPost M x) (stepTbl.callOr stepEnv g)) (x : σ) :
    CTriple (M.own x) (stepTbl.callOr stepEnv g u) (fun b => FAssn.ex fun x' => ⟪M.Step x b x'⟫ ⋆ M.own x') :=
  ((hM x).call u).pre fun _ h => sep_lift.2 ⟨rfl, h⟩

end Calls

/-- What `solveUntil` promises for every `Io` with a clock `C` and every solver `M`. -/
def SolveStmt : Prop :=
  ∀ [Ext] (κ σ : Type) (C : Model κ Io_Timestamp) (M : Model σ Bool) (io : Io) (f : Ptr) (_ : 0 ≤ io.vtable.off)
    (sv : Solver) (_ : ∀ c, FnSpec (stepPre C (io.userdata, .awake) c) (stepPost C c) (nowTbl.callOr nowEnv f))
    (_ : ∀ x, FnSpec (stepPre M sv.ctx x) (stepPost M x) (stepTbl.callOr stepEnv sv.step))
    (dl : Io_Timestamp) (cap : BitVec 32) (c : κ) (x : σ),
    CTriple (vtR (io.vtable.add 704) [f] ⋆ C.own c ⋆ M.own x ⋆ plain) (solveUntil io sv dl cap)
      (fun r => FAssn.ex fun c' : κ => FAssn.ex fun x' : σ =>
        ⟪Post Eq C.Step M.Step nanos (nanos dl) c x cap.toNat (outcome r) c' x'⟫ ⋆
        vtR (io.vtable.add 704) [f] ⋆ C.own c' ⋆ M.own x' ⋆ plain)

end DeadlineBudget.Client
