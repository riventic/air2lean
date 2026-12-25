import ZigLean.Sep.Core.Conc
import IoClock.V0_17_1.Gen
import IoClock.V0_17_1.Expected

/-!
# Runs of the clock slot

The kernel computes each run, in the environment `setBack`: an OS of OSK-01 whose wall clock is set
back between two reads. No run uses a proof (`Clock.lean`), so a changed translation shows here as
another outcome (`mutations.py`).

* `threaded_awake`, `threaded_real`: two reads of `Io.Threaded`'s slot. The monotone clock goes on, and
  the wall clock goes back.
* `threaded_cpu`: a CPU clock is outside OSK-01, and the call has no behaviour.
* `elapsed_awake`, `raw_awake`: the clients over `Io.Threaded.now`.
* `elapsed_back`, `elapsed_wall`: the client `elapsed` gives a negative duration on the wall clock, and
  on `awake` over `wallNow`. So its result on a clock without order says nothing of the sign.
* `laps_awake`: the client whose two threads read the clock, over `Io.Threaded.now`.

`Limits.lean` has what the runs say of the contracts.
-/

namespace IoClock.V0_17_1.Runs
open Zig Zig.Os

/-- An OS whose wall clock is set back between the first read and the second, from 5 s + 7 ns to
3 s + 9 ns. Its monotone clocks tick once per read, ten times. -/
def setBack : Os.Env :=
  { Os.Env.example with clock := fun k i => match k with
      | .real => if i = 0 then 5000000007 else 3000000009
      | _ => 5000000007 + min i 10 }

/-- OSK-01 allows it: the monotone clocks do not go back, and every reading fits a `timespec`. -/
theorem setBack_mono : setBack.ClockMono := by
  intro k hk i j hij
  cases k <;> simp_all [setBack, Clock.monotone] <;> omega

theorem setBack_lt (k : Clock) (i : Nat) : setBack.clock k i < timespecLimit := by
  unfold timespecLimit setBack
  cases k <;> simp only [] <;> (try split) <;> omega

attribute [local instance] Ext.closed
instance : HasEnv := ⟨setBack⟩

/-- The bytes of a vtable up to its slot `now`, which has `f`. -/
def vtBytes (f : Ptr) : Array Byte := ⟨List.replicate 704 .undef ++ (Enc.encode f).toList⟩

/-- An `Io.Threaded` (its bytes are never read), a vtable with `Io.Threaded.now` and one with `wallNow`. -/
def gs : List (Array Byte × Nat × BlockKind) :=
  [(Array.replicate 8 .undef, 8, .global), (vtBytes threadedNow, 8, .constGlobal),
    (vtBytes wallFn, 8, .constGlobal)]

/-- The `Io.Threaded`. -/
def t : Ptr := ⟨some 0, 0⟩

/-- The memory at the start. -/
abbrev m₀ : Mem := Mem.ofGlobals .fresh gs

/-- The outcome of a run in the calling thread. -/
def out {α : Type} (x : ConcM Tgt α) : Option (Except Error α) :=
  ((Sched.soloRun 100 x).run m₀).run.map (·.map (·.1))

/-- Two reads of the clock `c`: the nanoseconds of both timestamps. -/
def twice (now : Option Ptr × Io_Clock → ConcM Tgt Io_Timestamp) (c : Io_Clock) : ConcM Tgt (Int × Int) := do
  let a ← now (some t, c)
  let b ← now (some t, c)
  pure (a.nanoseconds.toInt, b.nanoseconds.toInt)

theorem threaded_awake :
    out (twice (fun a => Io_Threaded_now a.1 a.2) .awake) = some (.ok (5000000007, 5000000008)) := by
  decide +kernel

theorem threaded_real :
    out (twice (fun a => Io_Threaded_now a.1 a.2) .real) = some (.ok (5000000007, 3000000009)) := by
  decide +kernel

theorem wall_awake :
    out (twice (fun a => wallNow a.1 a.2) .awake) = some (.ok (5000000007, 3000000009)) := by
  decide +kernel

theorem threaded_cpu : out (Io_Threaded_now (some t) .cpu_process) = some (.error .unspecified) := by
  decide +kernel

/-- The client over the vtable at the global `j`: the nanoseconds between two reads. -/
def between (j : Nat) (c : Io_Clock) : ConcM Tgt Int := do
  let d ← elapsed ⟨some t, ⟨some j, 0⟩⟩ c
  pure d.raw.nanoseconds.toInt

theorem elapsed_awake : out (between 1 .awake) = some (.ok 1) := by decide +kernel

/-- The other client: `Io.Clock.now` and `Io.Timestamp.untilNow`. -/
theorem raw_awake : out (do pure (← elapsedRaw ⟨some t, ⟨some 1, 0⟩⟩ .awake).nanoseconds.toInt) = some (.ok 1) := by
  decide +kernel

theorem elapsed_back : out (between 1 .real) = some (.ok (-1999999998)) := by decide +kernel

theorem elapsed_wall : out (between 2 .awake) = some (.ok (-1999999998)) := by decide +kernel

/-! ## Two threads -/

/-- The program's globals and one `Io.Threaded` (its bytes are never read). -/
abbrev globalsT : List (Array Byte × Nat × BlockKind) :=
  globals0 ++ [(Array.replicate 8 .undef, 8, .global)]

/-- The `Io.Threaded`. -/
abbrev tObj : Ptr := ⟨some globals0.length, 0⟩

/-- `laps` over the vtable of `Io.Threaded.io`, on one schedule: `awake` ticks once per read, and `main`'s are
the first and the last. -/
theorem laps_awake :
    (Sched.run ⟨.any, .available⟩ dispatch 500 (fun _ => 0) (lapsThreaded tObj .awake)
      (Mem.ofGlobals .fresh globalsT)).run.map (·.map fun p => p.1.map fun l =>
        (l.a.nanoseconds.toInt, l.b.nanoseconds.toInt, l.total.nanoseconds.toInt)) =
      some (.ok (.ok (1, 2, 3))) := by
  decide +kernel

end IoClock.V0_17_1.Runs
