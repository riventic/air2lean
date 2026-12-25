import IoClock.V0_17_1.Clock

/-!
# Claims beyond the clock contract: they must fail (check.sh)

* `any_nonneg` says that `elapsed` is not negative on any clock of the contract. For a clock without
  order the contract gives only the range of each read, so the walk's one open goal is the claim. It is
  false: `Runs.lean`, `elapsed_back`.
* `wall_ordered` says that `wallNow` is the clock that `Io.Threaded.now` is. The walk's open goal is that
  the wall clock and the clock asked for read the same. It is false: `Limits.lean`, `wall_no_clock`.
-/

namespace IoClock.V0_17_1.Clock
open Zig Zig.FAssn Zig.Os

variable [Ext] [HasEnv]

set_option maxHeartbeats 1000000 in
theorem any_nonneg {D mono : Io_Clock → Prop} {A B : Int} {R : (Io_Clock → Int) → FAssn} (io : V0_17_1.Io)
    (f : Ptr) (hv : 0 ≤ io.vtable.off) (hAB : B - A ≤ 2 ^ 95)
    (h : ∀ lo, FnSpec (clockOrdPre D io.userdata R lo)
      (clockOrdPost mono nanos (fun _ v => A ≤ v ∧ v < B) R lo) (tbl.callOr env f))
    {c : Io_Clock} (hD : D c) (lo : Io_Clock → Int) :
    CTriple (vtR (io.vtable.add 704) [f] ⋆ R lo) (elapsed io c)
      (fun d => ⟪0 ≤ d.raw.nanoseconds.toInt⟫ ⋆ vtR (io.vtable.add 704) [f] ⋆ FAssn.ex R) := by
  fsym [FnSpec.clockOrd_any h c hD]

theorem wall_ordered (hmono : HasEnv.env.ClockMono) (hlt : ∀ k i, HasEnv.env.clock k i < timespecLimit)
    (t : Ptr) (lo : Io_Clock → Int) :
    FnSpec (clockOrdPre (fun c => (osClock c).isSome) (some t) (Clocks t) lo)
      (clockOrdPost (KindMono osClock) nanos Range (Clocks t) lo) (fun a => wallNow a.1 a.2) := by
  refine clockOrd_of_read hmono hlt (fun c k n hk => ?_) lo
  fsym [wallNow_ct (c := c) (hlt .real n)]

end IoClock.V0_17_1.Clock
