import DeadlineBudget.Client

/-!
# A claim beyond the contracts, which has no proof (check.sh)

`never_expired` says that the budget is never used up. The walk's one open goal is the claim at an expired
run. It is false: the clock's first read may be at the deadline.
-/

namespace DeadlineBudget.Client

open Zig Zig.FAssn Zig.Budget

variable [Ext] {κ σ : Type} {C : Model κ Io_Timestamp} {M : Model σ Bool}

set_option maxHeartbeats 4000000 in
theorem never_expired (io : Io) (f : Ptr) (hv : 0 ≤ io.vtable.off) (sv : Solver)
    (hC : ∀ c, FnSpec (stepPre C (io.userdata, .awake) c) (stepPost C c) (nowTbl.callOr nowEnv f))
    (hM : ∀ x, FnSpec (stepPre M sv.ctx x) (stepPost M x) (stepTbl.callOr stepEnv sv.step))
    (dl : Io_Timestamp) (cap : BitVec 32) (c : κ) (x : σ) :
    CTriple (vtR (io.vtable.add 704) [f] ⋆ C.own c ⋆ M.own x ⋆ plain) (solveUntil io sv dl cap)
      (fun r => FAssn.ex fun c' : κ => FAssn.ex fun x' : σ => ⟪r ≠ .expired⟫ ⋆
        vtR (io.vtable.add 704) [f] ⋆ C.own c' ⋆ M.own x' ⋆ plain) := by
  refine (solveUntil_spec io f hv sv hC hM dl cap c x).post fun r _ ⟨c', x', hr⟩ => ?_
  obtain ⟨hp, hr⟩ := sep_lift.1 hr
  refine ⟨c', x', sep_lift.2 ⟨?_, hr⟩⟩
  cases r with
  | solved => exact nofun
  | capped => exact nofun
  | expired => skip

end DeadlineBudget.Client
