import EventTimed.Gen
import ZigLean.Conc.RunResult
import ZigLean.Sep.Std.ThreadTimer
import ZigLean.Witness

/-!
# Runs of `event_timed.zig`, computed by the kernel

`once` starts a task that sets the event and waits for it with a timeout; its result has bit 0 for a wait
that returned and bit 1 for an event that is set right after the wait.

* `returned_run`: the wait returns with the event set.
* `returned_late_run`: with no time left the futex wait gives `error.Timeout`, and the read after it finds
  the event set: the wait returns.
* `timeout_run`, `timeout_zero_run`: `error.Timeout`, and the event is not set. The second schedule lets
  the task run after that, so a wait that went on would see the set (`mutations.py`).
* `late_set_run`, `late_set_zero_run`: `error.Timeout`, and the event is set. So the timeout does not mean
  that nobody set the event, with time left or without.
* `once_overflow_run`, `measure_overflow_run`: with a clock that jumps by 2^64 ns, which is a valid
  environment (`Timer.overflowClock_valid`), `Timer.read` panics. The hypothesis `Os.ElapsedFits` of
  `Spec.lean` excludes this clock.
* `measure_run`: the example clock advances by 1 ns per read.
* `measure_clock_run`: the timer does not read the wall clock, which here advances by 2 ns per read.

The same schedules give these outcomes over every translation of `check.sh`, for Linux and macOS.
-/

namespace EventTimed.Runs

open Zig Zig.Conc EventTimed

/-- The environment of the runs of `once`: the example's with a clock that counts up to 1000 and stays
there, so that the elapsed time fits (`Client.lean`, `hypotheses_hold`). -/
def steady : Os.Env := { Os.Env.example with clock := fun _ i => Nat.min i 1000 }

/-- `once(ns)` in the environment `env` by the schedule that takes the options `l`, then always 0. -/
def onceRun (env : Os.Env) (ns : BitVec 64) (l : List Nat) : Result (Except ErrName (BitVec 32) × Mem) :=
  Sched.run ⟨.any, .available⟩ dispatch 400 (fun i => l.getD i 0) (@once ⟨env⟩ ns) (mem0 .fresh)

/-- `measure()` in the environment `env`. -/
def measureRun (env : Os.Env) : Result (Except ErrName (BitVec 32) × Mem) :=
  Sched.run ⟨.any, .available⟩ dispatch 400 (fun _ => 0) (@measure ⟨env⟩) (mem0 .fresh)

theorem returned_run : Witness.okVal (onceRun steady 5 [0, 1, 1, 0, 1]) = some 3 := by
  decide +kernel

theorem returned_late_run :
    Witness.okVal (onceRun steady 0 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1]) = some 3 := by
  unfold onceRun
  iterate 12 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

theorem timeout_run : Witness.okVal (onceRun steady 5 []) = some 0 := by
  unfold onceRun
  iterate 8 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

theorem timeout_zero_run : Witness.okVal
    (onceRun steady 0 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1]) = some 0 := by
  unfold onceRun
  iterate 8 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

theorem late_set_run : Witness.okVal
    (onceRun steady 5 [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1]) = some 2 := by
  unfold onceRun
  iterate 12 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

theorem late_set_zero_run : Witness.okVal
    (onceRun steady 0 [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1]) = some 2 := by
  unfold onceRun
  iterate 12 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

theorem once_overflow_run :
    Witness.errOf (onceRun (Timer.overflowClock .example) 5 []) = some .overflow := by
  unfold onceRun
  iterate 8 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

theorem measure_run : Witness.okVal (measureRun .example) = some 1 := by
  decide +kernel

theorem measure_clock_run : Witness.okVal (measureRun
    { Os.Env.example with clock := fun k i => if k = .real then 2 * i else i }) = some 1 := by
  decide +kernel

theorem measure_overflow_run :
    Witness.errOf (measureRun (Timer.overflowClock .example)) = some .overflow := by
  decide +kernel

end EventTimed.Runs
