import CondTimed.Gen
import ZigLean.Conc.RunResult
import ZigLean.Sep.Std.ThreadTimer
import ZigLean.Witness

/-!
# Runs of std's `Thread.Condition.timedWait`, computed by the kernel

`mainWait` starts a task that stores the value and signals, and waits for the value with a timeout. A
run's `outcome` has the writes of the condition's state, as pairs `(waiters, signals)`.

* `timeout_run`: the wait times out, and the waiter takes its registration back.
* `absorbed_run`: the futex wait times out, and the producer signals before the waiter has left. The
  waiter finds the signal and takes it, so the wait gives no error.
* `woken_run`: the waiter is woken before its timeout.
* `assume_run`: `error.Timeout` does not say that nobody signaled: a client that takes it so fails.
* `handoff_expired`: `handoff` receives the value also when its first wait times out.
* `overflow_run`: with a clock that jumps by 2^64 ns, which is a valid environment
  (`Timer.overflowClock_valid`), `Timer.read` panics. The hypothesis `Os.ElapsedFits` of `Client.lean`
  excludes this clock.

The same schedules give these outcomes over every translation of `check.sh`, for Linux and macOS.
-/

namespace CondTimed.Runs

open Zig Zig.Conc CondTimed

/-- The `Box`, global 0, at its start values, which are zeros. Its condition is at 4, with the state
first. -/
def box (off : Int := 0) : Ptr := ⟨some 0, off⟩

/-- One wait with the timeout `ns`: the result of `receive`, with a producer that signals. -/
def mainWait [Zig.Os.HasEnv] (ns : BitVec 64) : ConcM Tgt (Except ErrName (BitVec 32)) := do
  match ← ConcM.sync (.spawn (Tgt.producer (box, false))) with
  | .error e => pure (.error e)
  | .ok a =>
    let r ← receive box ns
    let _ ← ConcM.sync (Tgt := Tgt) (.join a)
    pure r

/-- As `mainWait`, by a client that takes `error.Timeout` as "nobody signaled": it then locks the mutex
and takes for granted that `ready` is `false`. -/
def mainAssume [Zig.Os.HasEnv] (ns : BitVec 64) : ConcM Tgt (Except ErrName (BitVec 32)) := do
  match ← ConcM.sync (.spawn (Tgt.producer (box, false))) with
  | .error e => pure (.error e)
  | .ok a =>
    let r ← receive box ns
    if r matches .error "Timeout" then
      Thread_Mutex_lock box
      if ← ConcM.liftMem (letI := boolEncLoose; Zig.load Bool 1 (box 20)) then throw .unreachable
      Thread_Mutex_unlock box
    let _ ← ConcM.sync (Tgt := Tgt) (.join a)
    pure r

/-- A run from the globals `gs`, in the environment `env`, whose schedule's first choices are `l` (then
option 0). -/
def run (main : [Zig.Os.HasEnv] → ConcM Tgt (Except ErrName (BitVec 32))) (l : List Nat)
    (env : Os.Env := .example)
    (gs : List (Array Byte × Nat × BlockKind) := [(Array.replicate 24 (.int 0), 4, .global)]) :
    Result (Except ErrName (BitVec 32) × Mem) :=
  Sched.run ⟨.any, .available⟩ dispatch 1000 (fun n => l.getD n 0) (@main ⟨env⟩)
    (Mem.ofGlobals .fresh gs)

/-- The bytes' little-endian value. -/
def value (bs : Array Byte) : Nat :=
  bs.foldr (fun b a => a * 256 + match b with | .int v => v.toNat | _ => 0) 0

/-- The result of a run, and the writes of the condition's state as `(waiters, signals)`. -/
def outcome (r : Result (Except ErrName (BitVec 32) × Mem)) :
    Option (Except ErrName Nat × List (Nat × Nat)) :=
  match r.run with
  | some (.ok (v, m)) => some (v.map (·.toNat),
      match m.atomics.find? fun l => l.block == 0 && l.off == 4 with
      | some l => l.msgs.toList.map fun x => (value x.bytes % 65536, value x.bytes / 65536)
      | none => [])
  | _ => none

attribute [local zig_run] mainWait mainAssume run

/-- **The wait times out**. -/
theorem timeout_run :
    outcome (run (mainWait 5) []) = some (.error "Timeout", [(0, 0), (1, 0), (0, 0)]) := by
  iterate 8 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-- **A signal that comes before the waiter has left ends the wait as woken**, also after the timeout. -/
theorem absorbed_run :
    outcome (run (mainWait 5) [1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0,
      0, 1, 1, 0, 0, 1, 0, 0, 1]) = some (.ok 7, [(0, 0), (1, 0), (1, 1), (0, 0)]) := by
  iterate 8 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-- **The waiter is woken** before its timeout. -/
theorem woken_run :
    outcome (run (mainWait 5) [0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0,
      1, 1, 1, 0, 0, 1, 1, 0, 0, 1]) = some (.ok 7, [(0, 0), (1, 0), (1, 1), (0, 0)]) := by
  iterate 8 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-- **`error.Timeout` does not say that nobody signaled**: the client that takes it so fails. -/
theorem assume_run :
    Witness.errOf (run (mainAssume 5) [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1]) = some .unreachable := by
  iterate 8 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-- **`handoff` receives the value** also when its first wait times out. -/
theorem handoff_expired :
    outcome (run (handoff false 5) [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1] (gs := [])) =
      some (.ok 7, [(0, 0), (1, 0), (0, 0)]) := by
  iterate 8 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-- **A clock without a range breaks the wait**: `Timer.read` overflows. -/
theorem overflow_run :
    Witness.errOf (run (handoff false 5) [] (Timer.overflowClock .example) []) = some .overflow := by
  iterate 8 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

end CondTimed.Runs
