import ZigLean.Sep.Os.EnvHostThread
import ZigLean.Sep.Sync.StructRest
import IoClock.V0_17_1.Clock

/-!
# Two threads that read one clock at once

* `now_shared`, `nowShared_slot`: `Io.Threaded.now` over a clock that any number of threads share
  (`clockAtLeast`, `ZigLean/Sep/Os/EnvClock.lean`). The slot meets the same clock contract with order as
  for one thread (`now_slot`), with a state that can be copied for another thread and put together again
  (`ClocksShared.dup`, `ClocksShared.join`).
* `laps_wp`: the client `laps` of **every** `Io` whose slot meets that contract with such a state. Two
  threads read the clock with no lock, and `main` reads it after it joined both: no duration is negative,
  and neither thread's is longer than `main`'s. Nothing relates the two threads' readings (`Neg.lean`).
* `lapsThreaded_every`: over the vtable of `Io.Threaded.io`, under every schedule.
-/

namespace IoClock.V0_17_1.Threads
open Zig Zig.FAssn Zig.Os Zig.Conc Zig.Conc.Proto IoClock.V0_17_1.Clock

variable [Ext]

/-! ## The slot over a shared clock -/

set_option maxHeartbeats 1000000 in
/-- **`Io.Threaded.nowPosix` on a shared clock** gives some read of it, not before the `n`-th. -/
theorem nowPosix_shared [HasEnv] {c : Io_Clock} {k : Clock} {n : Nat} (hk : osClock c = some k)
    (hl : ∀ i, HasEnv.env.clock k i < timespecLimit) :
    CTriple (clockAtLeast n ⋆ plain) (Io_Threaded_nowPosix c)
      (fun r => FAssn.ex fun i : Nat => ⟪n ≤ i ∧ nanos r = HasEnv.env.clock k i⟫ ⋆
        clockAtLeast (i + 1) ⋆ plain) := by
  have hs := fun i => toNat_secOf (hl i)
  have hn := fun i => toNat_nsecOf (HasEnv.env.clock k i)
  unfold timespecLimit at hl
  cases c <;> cases hk <;>
    fsym [Auto.intCast_nonneg_step, Auto.mul_nonneg_step, Auto.add_nonneg_step]

theorem now_shared [HasEnv] {c : Io_Clock} {k : Clock} {n : Nat} {t : Ptr} (hk : osClock c = some k)
    (hl : ∀ i, HasEnv.env.clock k i < timespecLimit) :
    CTriple (clockAtLeast n ⋆ (threadedAt t ⋆ plain)) (Io_Threaded_now (some t) c)
      (fun r => FAssn.ex fun i : Nat => ⟪n ≤ i ∧ nanos r = HasEnv.env.clock k i⟫ ⋆
        clockAtLeast (i + 1) ⋆ (threadedAt t ⋆ plain)) := by
  unfold threadedAt
  fsym [nowPosix_shared hk hl]

end IoClock.V0_17_1.Threads
