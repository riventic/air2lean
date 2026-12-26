import EventTimed.Base
-- Base's library imports, so that the build before the fixtures finds them (scripts/lean-deps.py)
import Proofs.Threadsync.EventCode
import ZigLean.Sep.Mem.TryBlock
import ZigLean.Sep.Std.ThreadEventTimed

/-!
# std's `Thread.ResetEvent` with `timedWait`

`event_timed.zig` in the translations of 0.15.2 and 0.14.1, for x86_64-linux and aarch64-macos: the
program's `Thread.ResetEvent` with `timedWait` is an `EventTimedImpl`, under the hypothesis
`Os.ElapsedFits` on its clock (`timedEvent`): `Timer.clk`, `BOOTTIME` on Linux and `UPTIME_RAW` on macOS.
The file supplies the generated names only. `Base` is written by `check.sh`: the futex, timer, deadline and
event instances of `Proofs/Threadsync` (their `case instances` sections) over this translation.
-/

namespace EventTimed.Spec

open Zig Zig.Conc Zig.Os EventTimed

/-- `Thread.ResetEvent`'s code with the program's `isSet`. -/
def eventCodeS [HasEnv] : ThreadEventCode Tgt :=
  { eventCode with
    peek := Thread_ResetEvent_isSet
    peek_eq := ⟨Thread_ResetEvent_isSetLocals, Thread_ResetEvent_isSetExit, inferInstance, .ret, _,
      fun _ => by
        simp only [Thread_ResetEvent_isSet, ThreadEventCode.peekOf, pure_bind]
        rfl, fun _ => by rfl⟩ }

/-- `Thread.ResetEvent`'s code with the program's `timedWait`. -/
def eventTimedCode [HasEnv] : ThreadEventTimedCode Tgt HasEnv.env :=
  { eventCodeS, deadlineCode with
    twait := Thread_ResetEvent_timedWait
    twait_eq := ⟨Thread_ResetEvent_timedWaitLocals, Thread_ResetEvent_timedWaitExit, inferInstance,
      .ret, _, fun _ _ => by
        simp only [Thread_ResetEvent_timedWait, ThreadEventCode.twaitOf, pure_bind]
        rfl, fun _ => by rfl⟩ }

/-- **std's `Thread.ResetEvent` is an event with a wait that can time out**, for clocks whose
readings fit a `timespec` (`ClockLt`, premise OSK-01) and a range `V` of the clock in which the elapsed
time fits (`ElapsedFits`). Premise OSK-03 gives the range `FitsU64`. -/
def timedEvent [HasEnv] {V : Clock → Int → Prop} (hv : HasEnv.env.ClockLt)
    (elapsedFits : ElapsedFits V Timer.clk) :
    EventTimedImpl Tgt Io (T := BitVec 64) (fun _ => True) (fun _ => True) (fun _ => True) :=
  eventTimedCode.implOf (eventCodeS.impl fun hE hcost => Futex.wakeCode.swWake_wp hE hcost) hv
    elapsedFits

/-- The program calls the contract's operation. -/
theorem timedWait_eq [HasEnv] {V : Clock → Int → Prop} (hv : HasEnv.env.ClockLt)
    (elapsedFits : ElapsedFits V Timer.clk) (p : Ptr) (ns : BitVec 64) :
    Thread_ResetEvent_timedWait p ns = (timedEvent hv elapsedFits).waitTimeout p ⟨⟩ ns :=
  rfl

end EventTimed.Spec
