import Proofs.Threadsync.WaitGroup
import ZigLean.Conc.RunResult

/-!
# What `WaitGroupImpl` excludes (`ZigLean/Sep/Sync/WaitGroup.lean`)

The contract is not vacuous: std's `Thread.WaitGroup` keeps it (`Threadsync.WG.waitGroupImpl`), and
two broken groups do not. `codeOf I` is `examples/threadsync`'s `waitGroup` with its group's calls
replaced by those of `I`. The client's results hold for every `WaitGroupImpl` whose environment the
program's start memory has, so a run of `codeOf I` that fails shows that the functions it calls are
no such `WaitGroupImpl`:

* a `wait` that returns at once (`waitEarly_excluded`): `main` reads the whole `Tally` while the
  tasks still write it (`waitEarly_fails`);
* a `startMany` that records nothing (`noStart_excluded`): `main`'s `wait` finds nothing pending and
  returns, the tasks finish without a start (`noStart_fails`). std's `finish` of a group with
  nothing pending fails its assertion (`finish_unstarted_fails`); the contract's `finish` has the
  premise that a finish is pending.

`codeOf_std` is the control: with std's three functions the same program is the generated one, which
completes (`Threadsync.WG.waitGroup_completes`). The runs use the oracle that always picks option 0,
and the kernel computes them (see `EventSet.lean`).
-/

open Zig

namespace Threadsync.WG.Early

/-- The example OS environment; the runs read no clock. -/
local instance : Zig.Os.HasEnv := ⟨Os.Env.example⟩

/-- The program's task with the group's `finish`. -/
def taskW (finish : Ptr → ConcM Tgt Unit) (p : Ptr) : ConcM Tgt Unit :=
  ThreadWaitGroupCode.taskFn (σ := taskLocals) threadMutex.lock threadMutex.unlock finish
    taskExit.ret (fun | .ret => pure ()) p

/-- The spawn targets, the tasks' with the group's `finish`. -/
def dispatchW (finish : Ptr → ConcM Tgt Unit) : Tgt → ConcM Tgt Unit
  | .producer a => discard (producer a)
  | .producerAll a => discard (producerAll a)
  | .work a => discard (work a)
  | .task a => (fun _ => ()) <$> taskW finish a

/-- `main` with the group's `startMany` and `wait`. -/
def mainW (startMany : Ptr → BitVec 64 → ConcM Tgt Unit) (wait : Ptr → ConcM Tgt Unit) :
    ConcM Tgt (Except ErrName (BitVec 32)) :=
  ThreadWaitGroupCode.mainOf Tgt.task tallyInit startMany wait (fun t => t.n) waitGroupExit.ret
    finWG (fun p => { (default : waitGroupLocals) with s := p }) (fun s => s.s)

/-- The program over the group `I`. -/
def codeOf (I : WaitGroupImpl Tgt) : ThreadWaitGroupCode Tgt :=
  { code with
    Wg := I
    task := taskW I.finish
    task_eq := fun _ => rfl
    dispatch := dispatchW I.finish
    dispatch_eq := fun tgt p h => by cases tgt <;> cases h; rfl
    main := mainW I.startMany I.wait
    main_eq := rfl }

/-- The one schedule of the runs below. -/
abbrev run0 (startMany : Ptr → BitVec 64 → ConcM Tgt Unit) (finish wait : Ptr → ConcM Tgt Unit) :
    Result (Except ErrName (BitVec 32) × Mem) :=
  Sched.run ⟨.any, .available⟩ (dispatchW finish) 1000 (fun _ => 0) (mainW startMany wait)
    (mem0 .fresh)

/-- **A group whose run fails is no `WaitGroupImpl`** whose environment the program's start memory
has (`WaitGroupImpl.env`; std's group asks for nothing, so every memory has its). -/
theorem excluded {startMany : Ptr → BitVec 64 → ConcM Tgt Unit} {finish wait : Ptr → ConcM Tgt Unit}
    {e : Error} (he : e ≠ .stackOverflow)
    (h : Witness.errOf (run0 startMany finish wait) = some e) :
    ¬ ∃ I : WaitGroupImpl Tgt, (mem0 .fresh).Knows I.env ∧ I.startMany = startMany ∧
      I.finish = finish ∧ I.wait = wait := by
  rintro ⟨I, hE, rfl, rfl, rfl⟩
  exact (codeOf I).run_safe ⟨.any, .available⟩ rfl (gs := []) (by decide)
    (.sep Persistent.emp .emp hE) he (Witness.errOf_eq_some.mp h)

/-- **Control**: with std's group the program is the generated one. -/
theorem codeOf_std : mainW Thread_WaitGroup_startMany Thread_WaitGroup_wait = waitGroup ∧
    dispatchW Thread_WaitGroup_finish = dispatch := by
  refine ⟨waitGroup_eq.symm, funext fun x => ?_⟩
  cases x with
  | task p => exact (congrArg _ (code.task_eq p)).symm.trans (dispatch_task p).symm
  | _ => rfl

/-- `main` reads the `Tally` before the tasks are done with it. -/
theorem waitEarly_fails : Witness.errOf (run0 Thread_WaitGroup_startMany Thread_WaitGroup_finish
    (fun _ => pure ())) = some .illegal := by
  delta run0 dispatchW taskW mainW
  iterate 8 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-- **The contract excludes a `wait` that returns early.** -/
theorem waitEarly_excluded : ¬ ∃ I : WaitGroupImpl Tgt, (mem0 .fresh).Knows I.env ∧
    I.startMany = Thread_WaitGroup_startMany ∧ I.finish = Thread_WaitGroup_finish ∧
    I.wait = fun _ => pure () :=
  excluded (by decide) waitEarly_fails

/-- With nothing recorded, `main` does not wait for the tasks. -/
theorem noStart_fails : Witness.errOf (run0 (fun _ _ => pure ()) Thread_WaitGroup_finish
    Thread_WaitGroup_wait) = some .illegal := by
  delta run0 dispatchW taskW mainW
  iterate 8 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-- **The contract excludes a `startMany` that records nothing.** -/
theorem noStart_excluded : ¬ ∃ I : WaitGroupImpl Tgt, (mem0 .fresh).Knows I.env ∧
    (I.startMany = fun _ _ => pure ()) ∧ I.finish = Thread_WaitGroup_finish ∧
    I.wait = Thread_WaitGroup_wait :=
  excluded (by decide) noStart_fails

/-- A finish of a fresh group, without a start. -/
def finishOnly : ConcM Tgt Unit := do
  let p ← Zig.allocStack 24 8
  let _ ← (Zig.store (α := Tally) 8 p tallyInit : CM Tgt Unit Unit).run ()
  Thread_WaitGroup_finish p

/-- **std's `finish` without a start fails** (`unreachable`: its assertion that a finish is
pending). The run spawns no thread and reaches no loop. -/
theorem finish_unstarted_fails : Witness.errOf (Sched.run ⟨.any, .available⟩ (fun _ => pure ())
    1000 (fun _ => 0) finishOnly (mem0 .fresh)) = some .unreachable := by
  decide +kernel

end Threadsync.WG.Early
