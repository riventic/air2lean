import DeadlineBudget.Client

/-!
# A claim beyond the contracts, which has no proof (check.sh)

`never_expired` says that the budget is never used up. The walk's one open goal is the claim at an expired
run. It is false: the clock's first read may be at the deadline.
-/

namespace DeadlineBudget.Client

open Zig Zig.FAssn

variable [Ext] {σ : Type} {C : ClockModel} {M : Model σ}

set_option maxHeartbeats 4000000 in
theorem never_expired (io : Io) (f : Ptr) (hv : 0 ≤ io.vtable.off) (sv : Solver)
    (h : ∀ lo, FnSpec (clockOrdPre C.D io.userdata C.own lo) (clockOrdPost C.mono nanos C.V C.own lo)
      (nowTbl.callOr nowEnv f)) (hD : C.D .awake) (hm : C.mono .awake)
    (hS : ∀ s, FnSpec (stepPre M sv.ctx s) (stepPost M s) (stepTbl.callOr stepEnv sv.step))
    (dl : Io_Timestamp) (cap : BitVec 32) (lo : Io_Clock → Int) (x : σ) :
    CTriple (vtR (io.vtable.add 704) [f] ⋆ C.own lo ⋆ M.own x ⋆ plain) (solveUntil io sv dl cap)
      (fun r => FAssn.ex fun x' : σ => ⟪r ≠ .expired⟫ ⋆
        vtR (io.vtable.add 704) [f] ⋆ FAssn.ex C.own ⋆ M.own x' ⋆ plain) := by
  refine (solveUntil_spec io f hv sv h hD hm hS dl cap lo x).post fun r _ ⟨x', hr⟩ => ?_
  obtain ⟨hp, hr⟩ := sep_lift.1 hr
  refine ⟨x', sep_lift.2 ⟨?_, hr⟩⟩
  cases hp with
  | solved => exact nofun
  | capped => exact nofun
  | expired _ _ _ _ => skip

end DeadlineBudget.Client
