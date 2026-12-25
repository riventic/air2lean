import IoThreaded.TimedEvent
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
* The last line runs the closed program, whose waits both time out: it gives 36. The interpreter
  evaluates it, not the kernel.
* `overflow_run`, `cpu_run`: why the slot's timeouts have `FutOk` (`Clock.lean`). A deadline at the least
  `i96` overflows in std's `deadline - now`, and a CPU clock is outside OSK-01, whose model stops with
  `.unspecified`. No judgment allows either.

One text for every version and OS. A schedule is a list of the choices, whose length is up to the
version's code, so each run says that some schedule gives the result.
-/

namespace IoThreaded.TimedRuns

open Zig Zig.Conc IoThreaded.Slots IoThreaded.Clock

/-- The OS whose clocks read `f i` at the `i`-th read of the run. -/
@[reducible] def osAt (f : Nat → Nat) : Os.HasEnv := ⟨{ Os.Env.example with clock := fun _ => f }⟩

/-- A clock that goes on by a millisecond at each read. -/
@[reducible] def ticking : Os.HasEnv := osAt (· * 1000000)

/-- The program's `storage` of its `Io.Threaded`: the one `var` besides `Thread.current`. -/
def storage : Ptr := ⟨some (globals0.findIdx fun g => g.2.2 == .global && 8 < g.1.size), 0⟩

/-- A `Box` in a global of its own, at its start values. Its event is at 4. -/
def box (off : Int := 0) : Ptr := ⟨some globals0.length, off⟩

/-- The program's globals and the `Box`. -/
def boxGlobals : List (Array Byte × Nat × BlockKind) :=
  globals0 ++ [(Array.replicate 12 (.int 0), 4, .global)]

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

/-- The value of a run, and the writes of the `Box`'s event: 0 `unset`, 1 `waiting`, 2 `is_set`. -/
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

/-- The start memory from one scan of the globals, which the kernel evaluates. -/
theorem boxMem_eq : boxMem = (boxGlobals.foldl Mem.scanGlobal ({ place := .fresh }, 4096)).1.mainTls #[0] :=
  congrArg (·.mainTls #[0]) (Mem.ofGlobals_scan ..)

/-! The kernel does not unfold `Zig.loop`, so it evaluates the run with one repeat of the loops that a run
enters: the wait's (0.17.1) and the wake's (macOS). -/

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
theorem run_eq [Os.HasEnv] (to : Io_Timeout) (l : List Nat) :
    run (mainWait to) l boxMem = Sched.run ⟨.any, .available⟩ wakeOnce.1 1000 (fun n => l.getD n 0)
      (waitOnce to).1 ((boxGlobals.foldl Mem.scanGlobal ({ place := .fresh }, 4096)).1.mainTls #[0]) := by
  rw [run, ← wakeOnce.2, ← (waitOnce to).2, boxMem_eq]

/-- **The wait times out**, and no task has set the event. -/
theorem timeout_run : letI := ticking
    ∃ l, outcome (run (mainWait (after 1000000)) l boxMem) =
      some ((.error "Timeout", false), writes [.unset, .waiting, .is_set]) := by
  exact ⟨[], by rw [run_eq]; decide +kernel⟩

/-- **The event is set just after the timeout**, before the wait returns. The two versions stop at
different points, so each has its schedule. -/
theorem late_set_run : letI := ticking
    ∃ l, outcome (run (mainWait (after 1000000)) l boxMem) =
      some ((.error "Timeout", true), writes [.unset, .waiting, .is_set]) := by
  first
  | exact ⟨[0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1], by rw [run_eq]; decide +kernel⟩
  | exact ⟨[0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1], by rw [run_eq]; decide +kernel⟩

/-- **`error.Timeout` does not say that the event is not set.** -/
theorem timeout_not_unset : ¬ ∀ (e : Os.HasEnv) l b w,
    outcome (@run e _ (@mainWait e (after 1000000)) l boxMem) = some ((.error "Timeout", b), w) →
      b = false := fun h =>
  let ⟨l, hl⟩ := late_set_run
  Bool.noConfusion (h ticking l true _ hl)

/-- **The event is set while the waiter waits**, before its deadline. -/
theorem woken_run : letI := ticking
    ∃ l, outcome (run (mainWait (after 1000000)) l boxMem) =
      some ((.ok (), true), writes [.unset, .waiting, .is_set]) := by
  first
  | exact ⟨[0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1], by rw [run_eq]; decide +kernel⟩
  | exact ⟨[0, 1, 1, 0, 0, 0, 1, 0, 1], by rw [run_eq]; decide +kernel⟩

/-- `Io.Threaded`'s slot `futexWait` with the timeout `to`, on the event's word. -/
def slotWait [Os.HasEnv] (to : Io_Timeout) : ConcM Tgt (Except ErrName Unit) :=
  Io_Threaded_futexWait (some storage) (box 4) 0 to

/-- **A deadline too far from the clock overflows** in the slot. -/
theorem overflow_run : letI := osAt fun _ => 5
    Witness.errOf (run (slotWait (.deadline ⟨⟨BitVec.intMin 96⟩, .awake⟩)) [] boxMem) = some .overflow := by
  rw [boxMem_eq]
  decide +kernel

/-- **A deadline of a CPU clock is outside the model** of the OS. -/
theorem cpu_run : letI := osAt fun _ => 5
    Witness.errOf (run (slotWait (.deadline ⟨⟨7⟩, .cpu_thread⟩)) [] boxMem) = some .unspecified := by
  rw [boxMem_eq]
  decide +kernel

#guard letI := ticking
  Witness.okVal (run iothreaded_threadedTwiceTimed [] (mem0 .fresh)) = some 36

end IoThreaded.TimedRuns
