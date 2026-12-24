import CondCancel.Gen
import ZigLean.Conc.RunResult

/-!
# C14: runs in which 0.16.0's cancelable `Io.Condition.wait` breaks the condition's invariant

`CondCancel.Gen` is the translation of `cond_cancel.zig` with 0.16.0's std. Each theorem is one
kernel-computed run of it: the schedule's end is a deadlock, with the memory's facts that name the
cause (`End`: the condition's `waiters` and `signals`, the threads asleep at a futex, the
cancelation requests that no thread took).

* `cancelThenWait_lost`: std loses a wake-up. The canceled waiter left `(waiters, signals) =
  (0, 1)`, so at the end the second waiter (thread 3) sleeps at `(1, 1)`, although the main thread
  signaled after that waiter had registered. A `wait_cancelable_wp` that keeps `FCond.Inv` is
  false for this code: `(0, 1)` breaks `Inv.sv` (`signals ≤ waiters`), and the end breaks
  `Inv.cnt` (one signal, and the one registered waiter is asleep with no signaller to wake it).
* `cancelWhileSignaled_lost`: std loses a cancelation. The canceled waiter took the signal in
  place of its `error.Canceled` and waits again: no request and no signal is left.
* `cancelThenWait_undelivered`: a limit of the model, not of std. The request (of thread 1) came
  after the model's cancelable futex wait checked for one and before it slept: the thread sleeps
  with the request pending. `Io.Threaded` repeats its interrupt until the thread takes the request.
-/

open Zig CondCancel

namespace CondCancel.Runs

/-- What a finished run ends with (module doc). -/
structure End where
  error : Option Error
  waiters : Nat
  signals : Nat
  asleep : List ThreadId
  requests : List ThreadId
  deriving DecidableEq

/-- Byte `i` of the first block, which is each program's `Shared`. -/
def byte (m : Mem) (i : Nat) : Nat :=
  match m.blocks[0]? with
  | none => 0
  | some b =>
    match b.bytes[i]? with
    | some (Byte.int v) => v.toNat
    | _ => 0

/-- The end of a run in the memory `m`; the condition's state is at offset 20 of `Shared`. -/
def endAt (e : Option Error) (m : Mem) : End where
  error := e
  waiters := byte m 20 + 256 * byte m 21
  signals := byte m 22 + 256 * byte m 23
  asleep := (m.waiters.map (·.1)).toList
  requests := m.cancels.toList

/-- The run from `s` to its end, at most `fuel` turns (`Sched.go`, with the last memory). -/
def endFrom {α : Type} (dispatch : Tgt → ConcM Tgt Unit) (o : Nat → Nat) :
    Nat → Sched.State Tgt α → End
  | 0, s => endAt none s.mem
  | fuel + 1, s =>
    match Sched.next ⟨.any, .available⟩ dispatch o fuel s with
    | .inl (_, s') => endFrom dispatch o fuel s'
    | .inr (some (.error e), _) => endAt (some e) s.mem
    | .inr _ => endAt none s.mem

/-- The end of `main` under the schedule whose first choices are `l` (then option 0). -/
def endOf {α : Type} (dispatch : Tgt → ConcM Tgt Unit) (main : ConcM Tgt α) (l : List Nat) :
    Option End :=
  (Sched.start main (mem0 .fresh) 1000).map (endFrom dispatch (fun i => l.getD i 0) 1000)

/-- **A lost wake-up**: the second waiter, thread 3, sleeps for good (module doc). -/
theorem cancelThenWait_lost :
    endOf dispatch (cancelThenWait ⟨⟩) [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0,
      0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1] =
    some { error := some .deadlock, waiters := 1, signals := 1, asleep := [3], requests := [] } := by
  iterate 6 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-- **A lost cancelation**: the canceled waiter, thread 1, waits again (module doc). -/
theorem cancelWhileSignaled_lost :
    endOf dispatch (cancelWhileSignaled ⟨⟩) [0, 1, 1, 0, 1, 0, 1] =
    some { error := some .deadlock, waiters := 1, signals := 0, asleep := [1], requests := [] } := by
  iterate 6 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-- **A request that the model does not deliver** to a thread asleep in a cancelable wait (module
doc). -/
theorem cancelThenWait_undelivered :
    endOf dispatch (cancelThenWait ⟨⟩) [0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0,
      1] =
    some { error := some .deadlock, waiters := 1, signals := 0, asleep := [1], requests := [1] } := by
  iterate 6 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

end CondCancel.Runs
