import CondTimed.Base
import ZigLean.Sep.Std.ThreadCondTimed

/-!
# std's `Thread.Condition` with `timedWait`

`cond_timed.zig` in the translations of 0.15.2 and 0.14.1, for x86_64-linux and aarch64-macos: the
program's `Thread.Condition` with `timedWait` is a `CondTimedImpl` (`timedCond`), for a waiter whose
clock state has readings in the range of premise OSK-03 (`Os.FitsU64`). The clock is `Timer.clk`,
`BOOTTIME` on Linux and `UPTIME_RAW` on macOS. The file supplies
the generated names only. `Base` is written by `check.sh`: the futex, timer, deadline, mutex, condition
and event instances of `Proofs/Threadsync` (their `case instances` sections) over this translation.
-/

namespace CondTimed.Spec

open Zig Zig.Conc Zig.Os CondTimed

/-- `Thread.Condition`'s code with the program's `timedWait`. -/
def condTimedCode [HasEnv] : ThreadCondTimedCode Tgt HasEnv.env :=
  { condCode, deadlineCode with
    twait := Thread_Condition_timedWait
    twait_eq := ⟨Thread_Condition_timedWaitLocals, Thread_Condition_timedWaitExit, inferInstance,
      .ret, _, fun _ _ _ => by
        simp only [Thread_Condition_timedWait, ThreadCondCode.twaitOf, pure_bind]
        rfl, fun _ => by rfl⟩ }

/-- **std's `Thread.Condition` is a condition with a wait that can time out**, for clocks whose readings
fit a `timespec` (`ClockLt`, premise OSK-01). A waiter's clock state is `clockIn _ FitsU64 _`, the one that premise
OSK-03 gives. -/
def timedCond [HasEnv] (hv : HasEnv.env.ClockLt) :
    CondTimedImpl Tgt Io (T := BitVec 64) (fun _ => True) (fun _ => True) :=
  condTimedCode.implOf cond rfl hv (.fitsU64 Timer.clk)

end CondTimed.Spec
