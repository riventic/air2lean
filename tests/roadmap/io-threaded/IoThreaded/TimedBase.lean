import IoThreaded.Client
import ZigLean.Conc.RunResult
import ZigLean.Mem.GlobalScan

/-!
# What the runs with a timeout share

The clocks, the start memory and the outcome of the runs of `TimedRuns.lean` (the event's wait) and
`HandoffTimedRuns.lean` (the condition's). Neither imports the other, so an audit of one does not replay the
other's kernel-computed runs too.
-/

namespace IoThreaded.TimedBase

open Zig Zig.Conc IoThreaded.Slots IoThreaded.Client

/-- The OS whose clocks read `f i` at the `i`-th read of the run. -/
@[reducible] def osAt (f : Nat → Nat) : Os.HasEnv := ⟨{ Os.Env.example with clock := fun _ => f }⟩

/-- Clocks that go on by a millisecond at each of the first ten reads. -/
@[reducible] def ticking : Os.HasEnv := osAt fun i => min i 10 * 1000000

/-- OSK-01 allows these clocks: they do not go back, and every reading fits a `timespec`. -/
theorem ticking_osk : ticking.env.ClockMono ∧ ticking.env.ClockLt :=
  ⟨fun _ _ i j _ => by show min i 10 * 1000000 ≤ min j 10 * 1000000; omega,
    fun _ i => by show min i 10 * 1000000 < _; unfold Os.timespecLimit; omega⟩

/-- The address of the program's `Io.Threaded`. -/
def threaded : Ptr := threadedIo.userdata.getD ⟨none, 0⟩

/-- A `Box` in a global of its own, at its start values, which are zeros. Its event is at 4. In
`HandoffTimedRuns.lean` a condition is at 4 and its mutex at 16. -/
def box (off : Int := 0) : Ptr := ⟨some globals0.length, off⟩

/-- The program's globals and the one of `box`. -/
def boxGlobals : List (Array Byte × Nat × BlockKind) :=
  globals0 ++ [(Array.replicate 24 (.int 0), 4, .global)]

def boxMem : Mem := (Mem.ofGlobals .fresh boxGlobals).mainTls #[0]

/-- A run of `main` from `m` whose schedule's first choices are `l` (then option 0). A spawned thread runs
`thread` of its target. -/
def run [Os.HasEnv] {α : Type} (main : ConcM Tgt α) (l : List Nat) (m : Mem)
    (thread : Tgt → ConcM Tgt Unit := dispatch) : Result (α × Mem) :=
  Sched.run ⟨.any, .available⟩ thread 1000 (fun n => l.getD n 0) main m

/-- The value of a run, and the writes of the word at 4 of `box`: the event's are 0 `unset`, 1 `waiting`,
2 `is_set`. -/
def outcome {α : Type} (r : Result (α × Mem)) : Option (α × List (Array Byte)) :=
  match r.run with
  | some (.ok (v, m)) => some (v,
      match m.atomics.find? fun l => l.block == globals0.length && l.off == 4 with
      | some l => l.msgs.toList.map (·.bytes)
      | none => [])
  | _ => none

/-- `d` nanoseconds of the clock `awake`. -/
def after (d : BitVec 96) : Io_Timeout := .duration ⟨⟨d⟩, .awake⟩

/-- The start memory as the kernel evaluates it: one scan of the globals by their sizes, and one of
`Io.Threaded`'s vtable, which the runs read. -/
noncomputable def scanned : { m // boxMem = m } := by
  refine ⟨?m, ?h⟩
  case h =>
    refine (congrArg (·.mainTls #[0]) (Mem.ofGlobals_lazy .fresh (ns := globalSizes.1 ++ [24]) ?_)).trans ?_
    · rw [boxGlobals, List.map_append]
      exact congrArg (· ++ [24]) globalSizes.2
    simp only [boxGlobals, globals0, Enc.record_encode, Enc.fields_scan]
    exact rfl

end IoThreaded.TimedBase
