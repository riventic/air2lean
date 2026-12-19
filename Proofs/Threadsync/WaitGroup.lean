import Proofs.Threadsync.WaitGroup.Code
import Proofs.Threadsync.ThreadMutex
import Proofs.Threadsync.Event
import ZigLean.Conc.RunResult
import ZigLean.Witness

/-!
# `threadsync.waitGroup` over all schedules

`waitGroup` starts a `Thread.WaitGroup` with 2, spawns two tasks and waits on the group. Each
task adds 1 to a counter under a `Thread.Mutex` and finishes the group; the one whose finish
reads 3 (`main` waits, the other task finished) sets the group's `Thread.ResetEvent`. Then `main`
reads the whole `Tally` struct and joins the tasks. All sync objects are translated from Zig
0.15.2's std code (Linux, macOS, aarch64-linux); the futex under them is the model. The result is
2 under every schedule (`waitGroup_spec`), and no schedule gives an error (`waitGroup_safe`): no
data race on the `Tally` (its whole read included), no deadlock at a futex, no panic.

The proof is in the full-state concurrent separation logic (`docs/sep-threads.md`) and uses only
the contracts of the sync objects (`MutexImpl`, `EventImpl`). It is stated once, over the code
structure `ThreadWaitGroupCode` (`Proofs/Threadsync/WaitGroup/Code.lean`: the walks and the
results, for every translation and every implementation of the two contracts; the protocol and its
steps are `Proofs/Threadsync/WaitGroup/`). This file has no walk: it gives the program's generated
code as an instance (`code`: this translation's names, its code equations, the `Tally`'s decoding
`tally_decode`, and its `Thread.Mutex` and `Thread.ResetEvent` as `Threadsync.threadMutex` and
`Threadsync.resetEvent`), and the theorems are the structure's results at it, with one run that
the kernel computes (`waitGroup_completes`). The golden cases' instances are in
`Proofs/Threadsync/WaitGroupCases.lean`.
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.Full Zig.Full.FAssn Threadsync

namespace Threadsync.WG

-- BEGIN case instances

-- `main`'s event wait reaches the translated `std.time.Timer` (OSK-01): the results hold for every
-- OS environment (`[Zig.Os.HasEnv]`).

/-- The `Tally`'s decode, from the values of its four words. -/
theorem tally_decode {bs : Array Byte} {a : BitVec 64} {b c d : BitVec 32}
    (ha : (intOfBytes 64 (bs.extract 0 8)).run = some (.ok a))
    (hb : (intOfBytes 32 (bs.extract 8 12)).run = some (.ok b))
    (hc : (intOfBytes 32 (bs.extract 16 20)).run = some (.ok c))
    (hd : (intOfBytes 32 (bs.extract 20 24)).run = some (.ok d)) :
    ∃ v : Tally, Enc.decode bs = pure v ∧ v.n = d := by
  refine ⟨?v, ?hd, ?hn⟩
  case hd =>
    have ha' := Result.eq_pure_of_run ha
    have hb' := Result.eq_pure_of_run hb
    have hc' := Result.eq_pure_of_run hc
    have hd' := Result.eq_pure_of_run hd
    simp only [Enc.decode, Enc.decodeAt, Enc.size, Array.extract_extract, intSize,
      show alignUp ((64 + 7) / 8) (intAlign 64) = 8 from rfl,
      show alignUp ((32 + 7) / 8) (intAlign 32) = 4 from rfl]
    rw [show Min.min 8 (Min.min 8 16) = 8 from rfl,
      show Min.min (8 + 4) (Min.min (8 + 4) (Min.min (8 + 4) (Min.min (8 + 4) 16))) = 12 from rfl,
      show Min.min (16 + 4) (Min.min (16 + 4) (Min.min (16 + 4) (16 + 4))) = 20 from rfl,
      show (20 + 4 : Nat) = 24 from rfl, ha', hb', hc', hd']
    rfl
  case hn => rfl

nonvacuity_witness tally_decode :=
  ⟨Array.replicate 24 (.int 0), 0, 0, 0, 0, by with_unfolding_all rfl, by with_unfolding_all rfl,
    by with_unfolding_all rfl, by with_unfolding_all rfl, trivial⟩

/-! The code equations of `dispatch` (with the task abstracted) and of `main`, stated before the
instance (as fields, their `rfl`s may run past the heartbeat limit); the other code equations are
the instance's field proofs. -/

theorem dispatch_task (p : Ptr) : dispatch (Tgt.task p) = (fun _ => ()) <$> task p :=
  (fun x => (rfl : discard x = (fun _ => ()) <$> x)) (task p)

/-- `waitGroup`'s match on its exit. -/
def finWG : waitGroupExit → ConcM Tgt (Except ErrName (BitVec 32))
  | .ret v => pure v

/-- The `Tally`'s start value, which `main` stores (the mutex's word is the OS's, `mutexOf`). -/
abbrev tallyInit : Tally :=
  { wg := { state := { raw := 0 }, event := { impl := { state := { raw := 0 } } } },
    m := mutexOf 0,
    n := 0 }

theorem waitGroup_eq [Zig.Os.HasEnv] :
    waitGroup = ThreadWaitGroupCode.mainOf Tgt.task tallyInit Thread_WaitGroup_startMany
    Thread_WaitGroup_wait (fun t => t.n) waitGroupExit.ret finWG
    (fun p => { (default : waitGroupLocals) with s := p }) (fun s => s.s) := by
  simp only [waitGroup, ThreadWaitGroupCode.mainOf, pure_bind]
  rfl

/-- `waitGroup`'s generated code is `ThreadWaitGroupCode`'s. -/
def code [Zig.Os.HasEnv] : ThreadWaitGroupCode Tgt where
  M := threadMutex
  Ev := resetEvent
  F := futexCode
  c_ok := by decide
  μT := Tally
  zT := tallyInit
  zT_bytes := by decide +kernel
  nOf t := t.n
  size_eq := rfl
  decode := tally_decode
  sw := Tgt.task
  taskOf
    | .task p => some p
    | _ => none
  FS := { σ := Thread_WaitGroup_startManyLocals, E := Thread_WaitGroup_startManyExit, ret := .ret,
          fin := fun | .ret => pure () | _ => throw .panic }
  startMany := Thread_WaitGroup_startMany
  startMany_eq _ _ := by
    simp only [Thread_WaitGroup_startMany, ThreadWaitGroupCode.startManyOf, bind_assoc, pure_bind]
    rfl
  FF := { σ := Thread_WaitGroup_finishLocals, E := Thread_WaitGroup_finishExit, ret := .ret,
          fin := fun | .ret => pure () | _ => throw .panic }
  finish := Thread_WaitGroup_finish
  finish_eq _ := by
    simp only [Thread_WaitGroup_finish, ThreadWaitGroupCode.finishOf, bind_assoc, pure_bind,
      Norm.ite_bind]
    rfl
  FW := { σ := Thread_WaitGroup_waitLocals, E := Thread_WaitGroup_waitExit, ret := .ret,
          fin := fun | .ret => pure () | _ => throw .panic }
  wait := Thread_WaitGroup_wait
  wait_eq _ := by
    simp only [Thread_WaitGroup_wait, ThreadWaitGroupCode.waitOf, bind_assoc, pure_bind,
      Norm.ite_bind]
    rfl
  FT := { σ := taskLocals, E := taskExit, ret := .ret, fin := fun | .ret => pure () }
  task := task
  task_eq _ := by simp only [task, ThreadWaitGroupCode.taskFn, pure_bind]; rfl
  dispatch := dispatch
  dispatch_eq tgt p h := by cases tgt <;> cases h; exact dispatch_task _
  σ := waitGroupLocals
  init p := { (default : waitGroupLocals) with s := p }
  bOf s := s.s
  E := waitGroupExit
  ret := .ret
  fin := finWG
  main := waitGroup
  main_eq := waitGroup_eq

/-! ## The results -/

/-- **`threadsync.waitGroup` gives 2 under every schedule** (every oracle `o`, every `fuel`). -/
theorem waitGroup_spec [Zig.Os.HasEnv] (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env dispatch fuel o waitGroup (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 2 :=
  code.run_spec env henv h

/-- **No run of `threadsync.waitGroup` gives an error**: no data race on the `Tally` (its whole
read included), no deadlock at a futex, no panic, under every schedule. -/
theorem waitGroup_safe [Zig.Os.HasEnv] (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {e : Error} :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o waitGroup (mem0 σ)).run ≠ some (.error e) :=
  code.run_safe env henv

/-- **One schedule completes**: under the oracle that always picks option 0, the
`std.Thread.WaitGroup` client returns 2 within fuel 1000, from `mem0` with the translation's spawn
policy, in the example OS environment (`Os.Env.example`; the run reads no clock). The kernel
computes the run once the loops on its path are unfolded by their defining equation
(`docs/proof-tools.md`, concrete runs of programs with loops). -/
theorem waitGroup_completes :
    ∃ σ, Witness.okVal (Sched.run ⟨.any, .available⟩ dispatch 1000 (fun _ => 0)
      (@waitGroup ⟨Os.Env.example⟩) (mem0 σ)) = some 2 := by
  refine ⟨.fresh, ?_⟩
  iterate 8 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel
-- END case instances
end Threadsync.WG
