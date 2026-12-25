import IoThreaded.TwiceTimed
import ZigLean.Conc.RunResult
import ZigLean.Mem.GlobalScan

/-!
# Runs of `Io.Event.waitTimeout` over `Io.Threaded`

The translated code runs from the program's own globals, down to the model's futex and OS clock.

* `timeout_run`: the wait times out, and the event is not set.
* `late_set_run`: the task sets the event after the waiter's last look at it. The wait still gives
  `error.Timeout`, and the event is set when it returns. So `error.Timeout` does not say "not set"
  (`timeout_not_unset`).
* `woken_run`: the event is set while the waiter waits, before its deadline.
* `closed_safe`: the hypotheses of the closed program's results hold together, for the clocks of the
  runs. The program then gives 36 in a run that ends (`#guard`, which the interpreter evaluates).
* `left_run`: the time left until a deadline that the clock has not reached.
* `overflow_run`, `cpu_run`: why the slot's timeouts have `FutOk` (`Clock.lean`). A deadline at the least
  `i96` overflows in std's `deadline - now`, and a CPU clock is outside OSK-01, whose model stops with
  `.unspecified`. No judgment allows either.

One text for every version and OS. The schedules depend on the version (`TimedEvent.late`, `woken`).
`timed_mutations.py` changes the translated code, and a run then has another outcome.
-/

namespace IoThreaded.TimedRuns

open Zig Zig.Conc IoThreaded.Slots IoThreaded.Clock

/-- The OS whose clocks read `f i` at the `i`-th read of the run. -/
@[reducible] def osAt (f : Nat → Nat) : Os.HasEnv := ⟨{ Os.Env.example with clock := fun _ => f }⟩

/-- Clocks that go on by a millisecond at each of the first ten reads. -/
@[reducible] def ticking : Os.HasEnv := osAt fun i => min i 10 * 1000000

/-- OSK-01 allows these clocks: they do not go back, and every reading fits a `timespec`. -/
theorem ticking_osk : ticking.env.ClockMono ∧ ticking.env.ClockLt :=
  ⟨fun _ _ i j _ => by show min i 10 * 1000000 ≤ min j 10 * 1000000; omega,
    fun _ i => by show min i 10 * 1000000 < _; unfold Os.timespecLimit; omega⟩

/-- **The closed program's hypotheses hold together**: over these clocks, with threads that start, no run
gives an error other than a stack overflow. The `#guard` is such a run, to its end: the program gives 36, and
both its waits time out. -/
theorem closed_safe {fuel : Nat} {o : Nat → Nat} {e : Error} (he : e ≠ .stackOverflow) :
    letI := ticking
    (Sched.run ⟨.any, .available⟩ dispatch fuel o iothreaded_threadedTwiceTimed (mem0 .fresh)).run ≠
      some (.error e) :=
  letI := ticking
  TwiceTimed.threadedTwiceTimed_safe ticking_osk.2 ⟨.any, .available⟩ rfl he
#guard letI := ticking
  Witness.okVal (Sched.run ⟨.any, .available⟩ dispatch 1000 (fun _ => 0) iothreaded_threadedTwiceTimed
    (mem0 .fresh)) = some 36

/-- The program's `storage` of its `Io.Threaded`: the one `var` besides `Thread.current`. -/
def storage : Ptr := ⟨some (globals0.findIdx fun g => g.2.2 == .global && 8 < g.1.size), 0⟩

/-- A `Box` in a global of its own, at its start values, which are zeros. Its event is at 4. The global has
room for a `Parcel` too (`HandoffTimedRuns.lean`), whose condition is at 4. -/
def box (off : Int := 0) : Ptr := ⟨some globals0.length, off⟩

/-- The program's globals and the one of `box`. -/
def boxGlobals : List (Array Byte × Nat × BlockKind) :=
  globals0 ++ [(Array.replicate 24 (.int 0), 4, .global)]

def boxMem : Mem := (Mem.ofGlobals .fresh boxGlobals).mainTls #[0]

/-- A run of `main` from `m` whose schedule's first choices are `l` (then option 0). -/
def run [Os.HasEnv] {α : Type} (main : ConcM Tgt α) (l : List Nat) (m : Mem) :
    Result (α × Mem) :=
  Sched.run ⟨.any, .available⟩ dispatch 1000 (fun n => l.getD n 0) main m

/-- What the wait with the timeout `to` returned, with a task that sets the event, and whether the event is
set right after it. -/
def mainWait [Os.HasEnv] (to : Io_Timeout) : ConcM Tgt (Except ErrName Unit × Bool) := do
  let io ← ConcM.liftMem (Io_Threaded_io storage)
  match ← ConcM.sync (.spawn (Tgt.iothreaded_add (box, io))) with
  | .error e => pure (.error e, false)
  | .ok a =>
    let r ← Io_Event_waitTimeout (box 4) io to
    let s ← Io_Event_isSet (box 4)
    let _ ← ConcM.sync (Tgt := Tgt) (.join a)
    pure (r, s)

/-- The value of a run, and the writes of the word at 4 of `box`: the event's are 0 `unset`, 1 `waiting`,
2 `is_set`. -/
def outcome {α : Type} (r : Result (α × Mem)) : Option (α × List (Array Byte)) :=
  match r.run with
  | some (.ok (v, m)) => some (v,
      match m.atomics.find? fun l => l.block == globals0.length && l.off == 4 with
      | some l => l.msgs.toList.map (·.bytes)
      | none => [])
  | _ => none

/-- The bytes that the event's writes have. -/
def writes (l : List Io_Event) : List (Array Byte) := l.map Enc.encode

/-- `d` nanoseconds of the clock `awake`. -/
def after (d : BitVec 96) : Io_Timeout := .duration ⟨⟨d⟩, .awake⟩

/-! The kernel evaluates each run from an equal term: the start memory comes from one scan of the globals,
and one repeat of each loop that a run enters is unfolded, since the kernel does not unfold `Zig.loop`.
These are the wait's (0.17.1) and the wake's (macOS). -/

def scanned : { m // boxMem = m } := ⟨_, congrArg (·.mainTls #[0]) (Mem.ofGlobals_scan .fresh boxGlobals)⟩

def waitOnce [Os.HasEnv] (to : Io_Timeout) : { x // mainWait to = x } := by
  refine ⟨?x, ?h⟩
  case h =>
    unfold mainWait Io_Event_waitTimeout
    try simp (config := { singlePass := true }) only [Zig.loop.eq_1]
    exact rfl

def wakeOnce : { d // dispatch = d } := by
  refine ⟨?d, funext ?h⟩
  case h =>
    intro x
    unfold dispatch iothreaded_add Io_Event_set Io_futexWake__anon_4452949d4fe3 Io_Threaded_futexWake
      Io_Threaded_Thread_futexWake
    try simp (config := { singlePass := true }) only [Zig.loop.eq_1]
    exact rfl

/-- What the kernel evaluates for a run of `mainWait`. -/
def waitRun [Os.HasEnv] (to : Io_Timeout) (l : List Nat) : { r // run (mainWait to) l boxMem = r } :=
  ⟨Sched.run ⟨.any, .available⟩ wakeOnce.1 1000 (fun n => l.getD n 0) (waitOnce to).1 scanned.1, by
    rw [run, ← wakeOnce.2, ← (waitOnce to).2, ← scanned.2]⟩

/-- **The wait times out**, and no task has set the event. -/
theorem timeout_run : letI := ticking
    outcome (run (mainWait (after 1000000)) [] boxMem) =
      some ((.error "Timeout", false), writes [.unset, .waiting, .is_set]) := by
  rw [(@waitRun ticking _ _).2]; decide +kernel

/-- **The event is set just after the timeout**, before the wait returns. -/
theorem late_set_run : letI := ticking
    outcome (run (mainWait (after 1000000)) TimedEvent.late boxMem) =
      some ((.error "Timeout", true), writes [.unset, .waiting, .is_set]) := by
  rw [(@waitRun ticking _ _).2]; decide +kernel

/-- **`error.Timeout` does not say that the event is not set.** -/
theorem timeout_not_unset : ¬ ∀ (e : Os.HasEnv) l b w,
    outcome (@run e _ (@mainWait e (after 1000000)) l boxMem) = some ((.error "Timeout", b), w) →
      b = false := fun h =>
  Bool.noConfusion (h ticking _ true _ late_set_run)

/-- **The event is set while the waiter waits**, before its deadline. -/
theorem woken_run : letI := ticking
    outcome (run (mainWait (after 1000000)) TimedEvent.woken boxMem) =
      some ((.ok (), true), writes [.unset, .waiting, .is_set]) := by
  rw [(@waitRun ticking _ _).2]; decide +kernel

/-- The nanoseconds left until the end of the timeout `to`, on `Io.Threaded`'s clock. -/
def timeLeft [Os.HasEnv] (to : Io_Timeout) : ConcM Tgt (Option Int) := do
  let io ← ConcM.liftMem (Io_Threaded_io storage)
  return (← Io_Timeout_toDurationFromNow to io).map (·.raw.nanoseconds.toInt)

/-- **The time left until a deadline** at 7 ns, when the clock reads 0. In the runs above the clock reads the
deadline itself, so they do not see the sign of the difference. -/
theorem left_run : letI := ticking
    outcome (run (timeLeft (.deadline ⟨⟨7⟩, .awake⟩)) [] boxMem) = some (some 7, []) := by
  rw [scanned.2]; decide +kernel

/-- `Io.Threaded`'s slot `futexWait` with the timeout `to`, on the event's word. -/
def slotWait [Os.HasEnv] (to : Io_Timeout) : ConcM Tgt (Except ErrName Unit) :=
  Io_Threaded_futexWait (some storage) (box 4) 0 to

/-- **A deadline too far from the clock overflows** in the slot. -/
theorem overflow_run : letI := osAt fun _ => 5
    Witness.errOf (run (slotWait (.deadline ⟨⟨BitVec.intMin 96⟩, .awake⟩)) [] boxMem) =
      some .overflow := by
  rw [scanned.2]; decide +kernel

/-- **A deadline of a CPU clock is outside the model** of the OS. -/
theorem cpu_run : letI := osAt fun _ => 5
    Witness.errOf (run (slotWait (.deadline ⟨⟨7⟩, .cpu_thread⟩)) [] boxMem) = some .unspecified := by
  rw [scanned.2]; decide +kernel

end IoThreaded.TimedRuns
