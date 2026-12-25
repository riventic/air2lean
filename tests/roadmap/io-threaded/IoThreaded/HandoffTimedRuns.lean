import IoThreaded.HandoffTimed
import IoThreaded.TimedBase

/-!
# Runs of `Io.Condition.waitTimeout` over `Io.Threaded`: Zig 0.17.1

The translated code runs from the program's own globals, down to the model's futex and OS clock, as in
`TimedRuns.lean`. A run's `outcome` has the writes of the condition's state, as pairs `(waiters, signals)`.

* `timeout_run`: the wait times out, and the waiter takes its registration back.
* `absorbed_run`: the producer signals after the waiter's last look at the state. The wait still gives
  `error.Timeout`, and the signal goes with the waiter: `(1, 1)` becomes `(0, 0)`. So `error.Timeout` does
  not say "nobody signaled" (`timeout_not_unsignaled`), and the caller must look at its predicate again, as
  `handoffTimed` does.
* `woken_run`: the producer signals while the waiter waits, before its deadline.
* `closed_safe`: the hypotheses of the closed program's results hold together, for the clocks of the
  runs. The program then gives 7 in a run that ends (`#guard`, which the interpreter evaluates).

One text for both OSes. `timed_mutations.py` changes the translated code, and a run then has another outcome.
-/

namespace IoThreaded.HandoffTimedRuns

open Zig Zig.Conc IoThreaded.Slots IoThreaded.TimedBase

/-- **The closed program's hypotheses hold together**: over the clocks `ticking`, with threads that start,
no run gives an error other than a stack overflow. The `#guard` is such a run, to its end: the program gives
7, by the choices of `timeout_run`. -/
theorem closed_safe {fuel : Nat} {o : Nat → Nat} (all : Bool) {e : Error} (he : e ≠ .stackOverflow) :
    letI := ticking
    (Sched.run ⟨.any, .available⟩ dispatch fuel o (iothreaded_threadedHandoffTimed all)
      (mem0 .fresh)).run ≠ some (.error e) :=
  letI := ticking
  HandoffTimed.threadedHandoffTimed_safe ⟨.any, .available⟩ rfl all ticking_osk.2 he
#guard letI := ticking
  Witness.okVal (Sched.run ⟨.any, .available⟩ dispatch 1000 (fun _ => 0)
    (iothreaded_threadedHandoffTimed false) (mem0 .fresh)) = some 7

/-- What `receiveTimed` with the timeout `to` returned, with a producer that signals. The `Parcel` is
`box`. -/
def mainWait [Os.HasEnv] (to : Io_Timeout) : ConcM Tgt (Except ErrName (BitVec 32)) := do
  let io ← ConcM.liftMem (Io_Threaded_io storage)
  match ← ConcM.sync (.spawn (Tgt.iothreaded_producer (box, io, false))) with
  | .error e => pure (.error e)
  | .ok a =>
    let r ← iothreaded_receiveTimed box io to
    let _ ← ConcM.sync (Tgt := Tgt) (.join a)
    pure r

/-- The bytes that the writes of the condition's state have, from `(waiters, signals)`. -/
def states (l : List (Nat × Nat)) : List (Array Byte) :=
  l.map fun (w, s) => Enc.encode (BitVec.ofNat 32 (w + 65536 * s))

/-- The producer signals just after the timeout. -/
def late : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1]

/-- The producer signals while the waiter waits. -/
def woken : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1]

/-! The kernel evaluates each run from an equal term, as in `TimedRuns.lean`: the start memory from one scan of
the globals, and two repeats of each loop unfolded, in the functions that reach one. -/

noncomputable def waitUnrolled [Os.HasEnv] (to : Io_Timeout) : { x // mainWait to = x } := by
  refine ⟨?x, ?h⟩
  case h =>
    simp (config := { unfoldPartialApp := true }) only [mainWait, iothreaded_receiveTimed,
      iothreaded_receiveTimed.loop6, Io_Condition_waitTimeout, Io_Condition_waitTimeout.loop24,
      Io_Condition_waitTimeout.loop50, Io_Condition_deregister, Io_Condition_deregister.loop10,
      Io_Mutex_lockUncancelable, Io_Mutex_unlock, Io_futexWake__anon_61005c422fa7,
      Io_futexWake__anon_abb0e28be9a9, Io_Threaded_futexWake, Io_Threaded_Thread_futexWake]
    iterate 2 simp (config := { singlePass := true }) only [Zig.loop.eq_1]
    exact rfl

noncomputable def produceUnrolled : { d // dispatch = d } := by
  refine ⟨?d, funext ?h⟩
  case h =>
    intro x
    simp (config := { unfoldPartialApp := true }) only [dispatch, iothreaded_producer, Io_Condition_signal,
      Io_Condition_signal.loop11, Io_Mutex_lockUncancelable, Io_Mutex_unlock, Io_Event_set,
      Io_futexWake__anon_61005c422fa7, Io_futexWake__anon_4452949d4fe3, Io_futexWake__anon_abb0e28be9a9,
      Io_Threaded_futexWake, Io_Threaded_Thread_futexWake]
    iterate 2 simp (config := { singlePass := true }) only [Zig.loop.eq_1]
    exact rfl

/-- What the kernel evaluates for a run of `mainWait`. -/
noncomputable def waitRun [Os.HasEnv] (to : Io_Timeout) (l : List Nat) :
    { r // run (mainWait to) l boxMem = r } :=
  ⟨Sched.run ⟨.any, .available⟩ produceUnrolled.1 1000 (fun n => l.getD n 0) (waitUnrolled to).1
    scanned.1, by rw [run, ← produceUnrolled.2, ← (waitUnrolled to).2, ← scanned.2]⟩

/-- **The wait times out**, and nobody has signaled. -/
theorem timeout_run : letI := ticking
    outcome (run (mainWait (after 1000000)) [] boxMem) =
      some (.error "Timeout", states [(0, 0), (1, 0), (0, 0)]) := by
  rw [(@waitRun ticking _ _).2]; decide +kernel

/-- **A signal just after the timeout goes with the waiter that times out**. -/
theorem absorbed_run : letI := ticking
    outcome (run (mainWait (after 1000000)) late boxMem) =
      some (.error "Timeout", states [(0, 0), (1, 0), (1, 1), (0, 0)]) := by
  rw [(@waitRun ticking _ _).2]; decide +kernel

/-- **`error.Timeout` does not say that nobody signaled.** -/
theorem timeout_not_unsignaled : ¬ ∀ (e : Os.HasEnv) l w,
    outcome (@run e _ (@mainWait e (after 1000000)) l boxMem) = some (.error "Timeout", w) →
      ∀ s ∈ w, s ≠ Enc.encode (BitVec.ofNat 32 (1 + 65536 * 1)) := fun h =>
  h ticking _ _ absorbed_run _ (.tail _ (.tail _ (.head _))) rfl

/-- **The waiter is woken** before its deadline. -/
theorem woken_run : letI := ticking
    outcome (run (mainWait (after 1000000)) woken boxMem) =
      some (.ok 7, states [(0, 0), (1, 0), (1, 1), (0, 0)]) := by
  rw [(@waitRun ticking _ _).2]; decide +kernel

end IoThreaded.HandoffTimedRuns
