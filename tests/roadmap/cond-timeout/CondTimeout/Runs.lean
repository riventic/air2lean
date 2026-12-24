import CondTimeout.Gen
import ZigLean.Sep.Sync.IoFutexHand
import ZigLean.Os.Futex
import ZigLean.Conc.RunResult

/-!
# Runs of std's `Io.Condition.waitTimeout` of Zig 0.17.1 through a vtable

The programs run over `io`, whose vtable is global 0. Its futex wait without a timeout and its wake
are the hand model's; with a timeout the wait is the OS model's timed futex wait (`Os.futexWait`),
whose expiry returns normally, as the slot's type `Cancelable!void` says. Its clock always reads the
same time, a parameter. A run's `outcome` has the writes of the condition's state, as pairs
`(waiters, signals)`.

* `timeout_run`: the wait times out, and the waiter takes its registration back.
* `absorbed_run`: the producer signals after the waiter's last look at the state. The wait still
  gives `error.Timeout`, and the signal goes with the waiter: `(1, 1)` becomes `(0, 0)`. So the caller
  must look at its predicate again, as `handoff` does (`handoff_expired`).
* `kept_run`: two waiters and one signal. The one that times out leaves the signal to the other:
  `(2, 1)` becomes `(1, 1)`, and both receivers end.
* `woken_run`: the waiter is woken before its deadline.
* `leftover_run`: a timed futex wait that starts with a wake left over from an earlier wait. It queues
  all the same, and at its next turn it returns as woken, an ordinary early return. It takes only its
  own wake: another thread's wake and another thread's queue entry stay.
* `clock_overflow`: with a clock at the greatest `i96`, a timeout of 1 ns overflows in std's
  `Io.Timestamp.addDuration`. So the contract of a wait with a timeout needs a range of the clock.
-/

namespace CondTimeout.Runs

open Zig Zig.Conc CondTimeout

/-- The vtable's functions: `futexWait`, `futexWaitUncancelable`, `futexWake`, `now`. -/
def fc : Ptr := ⟨some 1000, 0⟩
def fw : Ptr := ⟨some 1001, 0⟩
def fk : Ptr := ⟨some 1002, 0⟩
def fn : Ptr := ⟨some 1003, 0⟩

/-- The functions at `fw` and `fk` are the hand model's wait and wake (`IoFutexImpl.hand`). -/
def handCall (f : Ptr) (_ : Option Ptr) (p : Ptr) (x : BitVec 32) : ConcM Tgt Unit :=
  if f == fw then IoFutexImpl.hand.wait ⟨⟩ p x
  else if f == fk then IoFutexImpl.hand.wake ⟨⟩ p x else throw .illegal

/-- `futexWait`: with a timeout the OS model's timed wait, whose every return is normal. -/
def waitCall (f : Ptr) (_ : Option Ptr) (p : Ptr) (x : BitVec 32) (t : Io_Timeout) :
    ConcM Tgt (Except ErrName Unit) :=
  if f == fc then
    match t with
    | .none => IoFutexImpl.hand.waitCancelable ⟨⟩ p x
    | _ => do
      let _ ← Os.futexWait p x true
      pure (.ok ())
  else throw .illegal

/-- The clock that always reads `now`. -/
def nowCall (now : BitVec 96) (f : Ptr) (_ : Option Ptr) (_ : Io_Clock) : ConcM Tgt Io_Timestamp :=
  if f == fn then pure ⟨now⟩ else throw .illegal

@[reducible] def extAt (now : BitVec 96) : Ext := ⟨waitCall, handCall, nowCall now⟩

/-- The `Io` whose vtable is global 0. -/
def io : CondTimeout.Io := ⟨none, ⟨some 0, 0⟩⟩

/-- The vtable's bytes from its start to its slot `now`, the last one that the programs read. -/
def vtBytes : Array Byte :=
  Array.replicate 96 Byte.undef ++ Enc.encode fc ++ Enc.encode fw ++ Enc.encode fk ++
    Array.replicate 584 Byte.undef ++ Enc.encode fn

/-- The vtable, and a `Box` at its start values, which are zeros. -/
def gs : List (Array Byte × Nat × BlockKind) :=
  [(vtBytes, 8, .constGlobal), (Array.replicate 24 (.int 0), 4, .global)]

/-- The `Box`, global 1. Its condition is at 4, with the state first. -/
def box (off : Int := 0) : Ptr := ⟨some 1, off⟩

/-- The deadline `d` of the clock `awake`. -/
def at_ (d : BitVec 96) : Io_Timeout := .deadline ⟨⟨d⟩, .awake⟩

/-- `d` nanoseconds of the clock `awake`. -/
def after (d : BitVec 96) : Io_Timeout := .duration ⟨⟨d⟩, .awake⟩

section
variable [Ext]

/-- One wait with the timeout `t`: the result of `receive`, with a producer that signals. -/
def mainWait (t : Io_Timeout) : ConcM Tgt (Except ErrName (BitVec 32)) := do
  match ← ConcM.sync (.spawn (Tgt.producer (box, io, false))) with
  | .error e => pure (.error e)
  | .ok a =>
    let r ← receive box io t
    let _ ← ConcM.sync (Tgt := Tgt) (.join a)
    pure r

/-- The two receivers of `mainTwo`: with `true` the one that waits with the timeout `t`, which
passes its wake-up on when it did not time out. -/
def receiver (t : Io_Timeout) : Tgt → ConcM Tgt Unit
  | .producer (p, v, true) => do
    match ← receive p v t with
    | .ok _ => Io_Condition_signal (p.add 4) v
    | .error _ => pure ()
  | .producer (p, v, false) => discard (receiveUncancelable p v)

/-- Two receivers, a signal without a value, and the producer. -/
def mainTwo : ConcM Tgt (Except ErrName (BitVec 32)) := do
  match ← ConcM.sync (.spawn (Tgt.producer (box, io, true))) with
  | .error e => pure (.error e)
  | .ok a =>
    match ← ConcM.sync (.spawn (Tgt.producer (box, io, false))) with
    | .error e => pure (.error e)
    | .ok b =>
      Io_Condition_signal (box 4) io
      producer box io false
      let _ ← ConcM.sync (Tgt := Tgt) (.join a)
      let _ ← ConcM.sync (Tgt := Tgt) (.join b)
      pure (.ok 0)

/-- A run from `gs` whose schedule's first choices are `l` (then option 0). -/
def run (dispatch : Tgt → ConcM Tgt Unit) (main : ConcM Tgt (Except ErrName (BitVec 32)))
    (l : List Nat) :=
  Sched.run ⟨.any, .available⟩ dispatch 1000 (fun n => l.getD n 0) main (Mem.ofGlobals .fresh gs)

end

/-- The bytes' little-endian value. -/
def value (bs : Array Byte) : Nat :=
  bs.foldr (fun b a => a * 256 + match b with | .int v => v.toNat | _ => 0) 0

/-- The result of a run, and the writes of the condition's state as `(waiters, signals)`. -/
def outcome (r : Result (Except ErrName (BitVec 32) × Mem)) :
    Option (Except ErrName Nat × List (Nat × Nat)) :=
  match r.run with
  | some (.ok (v, m)) => some (v.map (·.toNat),
      match m.atomics.find? fun l => l.block == 1 && l.off == 4 with
      | some l => l.msgs.toList.map fun x => (value x.bytes % 65536, value x.bytes / 65536)
      | none => [])
  | _ => none

attribute [local zig_run] handCall waitCall nowCall mainWait receiver mainTwo run

/-- **The wait times out**: the clock is at the deadline. -/
theorem timeout_run : letI := extAt 5
    outcome (run dispatch (mainWait (at_ 5)) []) =
      some (.error "Timeout", [(0, 0), (1, 0), (0, 0)]) := by
  iterate 6 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-- **A signal goes with the waiter that times out**. -/
theorem absorbed_run : letI := extAt 5
    outcome (run dispatch (mainWait (at_ 5)) [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0,
      0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1]) =
      some (.error "Timeout", [(0, 0), (1, 0), (1, 1), (0, 0)]) := by
  iterate 6 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

set_option maxHeartbeats 1000000 in
/-- **The waiter that times out leaves the signal to the other one**. -/
theorem kept_run : letI := extAt 5
    outcome (run (receiver (at_ 5)) mainTwo [0, 0, 2, 1, 0, 0, 2, 0, 1, 0, 2, 0, 0, 0, 0, 0, 1, 0, 2,
      0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2,
      0, 0, 0, 0, 1, 1, 0, 1]) =
      some (.ok 0, [(0, 0), (1, 0), (2, 0), (2, 1), (1, 1), (0, 0)]) := by
  iterate 6 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-- **The waiter is woken** before its deadline. -/
theorem woken_run : letI := extAt 5
    outcome (run dispatch (mainWait (at_ 9)) [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0,
      0, 0, 0, 0, 0, 1, 0, 0, 0, 1]) =
      some (.ok 7, [(0, 0), (1, 0), (1, 1), (0, 0)]) := by
  iterate 6 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-- **`handoff` receives the value** also when its first wait times out. -/
theorem handoff_expired : letI := extAt 5
    Witness.okVal (run dispatch (handoff io false (at_ 5)) []) = some 7 := by
  iterate 6 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-- A memory where thread 0 has a wake left over, thread 1 a wake of its own, and thread 2 is asleep
at the condition's epoch. -/
def leftover : Mem :=
  let m := Mem.ofGlobals .fresh gs
  { m with woken := #[0, 1], waiters := #[(2, m.wordKey 1 8)] }

/-- **A wake left over from an earlier wait** ends a timed futex wait early (`FCond.MStep.queue`, then
`FCond.MStep.expire`), and is nobody else's: the wake of thread 1 and the sleep of thread 2 stay. -/
theorem leftover_run : letI := extAt 5
    ((Sched.run ⟨.any, .available⟩ dispatch 10 (fun _ => 0) (Os.futexWait (box 8) 0 true)
      leftover).run.map fun r => r.map fun (x, m) =>
        (x, m.woken, m.waiters == leftover.waiters)).bind Except.toOption =
      some (.woken, #[1], true) := by
  decide +kernel

/-- **A clock without a range breaks the wait**: `now + 1` overflows `i96`. -/
theorem clock_overflow : letI := extAt (BitVec.intMax 96)
    Witness.errOf (run dispatch (handoff io false (after 1)) []) = some .overflow := by
  iterate 6 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

end CondTimeout.Runs
