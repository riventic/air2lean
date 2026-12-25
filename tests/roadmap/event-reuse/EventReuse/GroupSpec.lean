import EventReuse.GroupBase
import ZigLean.Sep.Std.ThreadGroup

/-!
# std's `Thread.WaitGroup` with `reset` and `isDone`

`group.zig` in the translations of 0.14.1 and 0.15.2: the program's `Thread.ResetEvent` with `reset`
is an `EventImpl`, and its `Thread.WaitGroup` with `reset` and `isDone` a `WaitGroupImpl`. The file
supplies the generated names only. `GroupBase` is written by `check.sh`: the futex, event
and mutex instances of `Proofs/Threadsync` (their `case instances` sections) over this translation.
-/

namespace EventReuse.GroupSpec

open Zig Zig.Conc Zig.Conc.Proto EventReuse.Group

/-- `Thread.ResetEvent`'s code with the program's `reset`. -/
def eventCodeR [Zig.Os.HasEnv] : ThreadEventCode Tgt :=
  { eventCode with
    freset := Thread_ResetEvent_FutexImpl_reset
    freset_eq := ⟨Thread_ResetEvent_FutexImpl_resetLocals, Thread_ResetEvent_FutexImpl_resetExit,
      inferInstance, .br2, .ret, _, _, fun _ => by
        simp only [Thread_ResetEvent_FutexImpl_reset, ThreadEventCode.fresetOf, pure_bind]
        rfl, by rfl, by rfl⟩
    FR := { σ := Thread_ResetEvent_resetLocals, E := Thread_ResetEvent_resetExit, ret := .ret,
            fin := fun | .ret => pure () }
    reset := Thread_ResetEvent_reset
    reset_eq := fun _ => by
      simp only [Thread_ResetEvent_reset, ThreadMutexCode.wrapOf, pure_bind] <;> rfl
    peek := Thread_ResetEvent_isSet
    peek_eq := ⟨Thread_ResetEvent_isSetLocals, Thread_ResetEvent_isSetExit, inferInstance, .ret, _,
      fun _ => by
        simp only [Thread_ResetEvent_isSet, ThreadEventCode.peekOf, pure_bind]
        rfl, fun _ => by rfl⟩ }

/-- **std's `Thread.ResetEvent` is an event** that a client may reset and use again. -/
def resetEventR [Zig.Os.HasEnv] : EventImpl Tgt :=
  eventCodeR.impl fun hE hcost => Futex.wakeCode.swWake_wp hE hcost

/-- `Thread.WaitGroup`'s code with the program's `reset` and `isDone`. -/
def groupCode [Zig.Os.HasEnv] : ThreadGroupCode Tgt where
  Ev := resetEventR
  F := futexCode
  FS := { σ := Thread_WaitGroup_startManyLocals, E := Thread_WaitGroup_startManyExit, ret := .ret,
          fin := fun | .ret => pure () | _ => throw .panic }
  startMany := Thread_WaitGroup_startMany
  startMany_eq _ _ := by
    simp only [Thread_WaitGroup_startMany, ThreadGroupCode.startManyOf, bind_assoc, pure_bind]
    rfl
  FF := { σ := Thread_WaitGroup_finishLocals, E := Thread_WaitGroup_finishExit, ret := .ret,
          fin := fun | .ret => pure () | _ => throw .panic }
  finish := Thread_WaitGroup_finish
  finish_eq _ := by
    simp only [Thread_WaitGroup_finish, ThreadGroupCode.finishOf, bind_assoc, pure_bind,
      Norm.ite_bind]
    rfl
  FW := { σ := Thread_WaitGroup_waitLocals, E := Thread_WaitGroup_waitExit, ret := .ret,
          fin := fun | .ret => pure () | _ => throw .panic }
  wait := Thread_WaitGroup_wait
  wait_eq _ := by
    simp only [Thread_WaitGroup_wait, ThreadGroupCode.waitOf, bind_assoc, pure_bind,
      Norm.ite_bind]
    rfl
  reset := Thread_WaitGroup_reset
  reset_eq := ⟨Thread_WaitGroup_resetLocals, Thread_WaitGroup_resetExit, inferInstance, .br2, .ret,
    _, _, fun _ => by
      simp only [Thread_WaitGroup_reset, ThreadGroupCode.resetOf, pure_bind]
      rfl, fun _ => by rfl, by rfl⟩
  isDone := Thread_WaitGroup_isDone
  isDone_eq := ⟨Thread_WaitGroup_isDoneLocals, Thread_WaitGroup_isDoneExit, inferInstance, .br3,
    .ret, _, _, fun _ => by
      simp only [Thread_WaitGroup_isDone, ThreadGroupCode.isDoneOf, pure_bind]
      rfl, fun _ => by
      simp only [ThreadGroupCode.isDoneTailOf, pure_bind]
      rfl, fun _ => by rfl⟩

/-- **std's `Thread.WaitGroup` is a wait group** (`WaitGroupImpl`) that a client may reset and use
again. -/
def waitGroup [Zig.Os.HasEnv] : WaitGroupImpl Tgt := groupCode.impl

/-- The functions that the program calls are the contract's operations. -/
theorem ops_eq [Zig.Os.HasEnv] :
    Thread_WaitGroup_startMany = waitGroup.startMany ∧ Thread_WaitGroup_finish = waitGroup.finish ∧
    Thread_WaitGroup_wait = waitGroup.wait ∧ Thread_WaitGroup_reset = waitGroup.reset ∧
    Thread_WaitGroup_isDone = waitGroup.isDone :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end EventReuse.GroupSpec
