import DeadlineBudget.Inv
namespace DeadlineBudget
open Zig Zig.FAssn Zig.Budget Client
theorem run : SolveStmt := by
  intro _ κ σ C M io f h1 sv h2 h3 dl cap c x
  unfold solveUntil
  fsym [@now_call, @step_call]

set_option fsym.report true in
theorem run' (ext : Ext) (κ σ : Type) (C : Model κ Io_Timestamp) (M : Model σ Bool) (io : Io) (f : Ptr) (h1 : 0 ≤ io.vtable.off)
    (sv : Solver) (h2 : ∀ c, FnSpec (stepPre C (io.userdata, .awake) c) (stepPost C c) (nowTbl.callOr nowEnv f))
    (h3 : ∀ x, FnSpec (stepPre M sv.ctx x) (stepPost M x) (stepTbl.callOr stepEnv sv.step))
    (dl : Io_Timestamp) (cap : BitVec 32) (c : κ) (x : σ) :
    CTriple (vtR (io.vtable.add 704) [f] ⋆ C.own c ⋆ M.own x ⋆ plain) (solveUntil io sv dl cap)
      (fun r => FAssn.ex fun c' : κ => FAssn.ex fun x' : σ =>
        ⟪Post Eq C.Step M.Step nanos (nanos dl) c x cap.toNat (outcome r) c' x'⟫ ⋆
        vtR (io.vtable.add 704) [f] ⋆ C.own c' ⋆ M.own x' ⋆ plain) := by
  unfold solveUntil
  fsym [@now_call, @step_call]
end DeadlineBudget
