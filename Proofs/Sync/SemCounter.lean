import Proofs.SemCounter.IoCode
import Proofs.Sync.IoSemaphore
import ZigLean.Conc.RunResult

/-!
# `semaphoreCounter` over all schedules

`semaphoreCounter` spawns one thread; each of the two threads adds 1 two times to a counter `n`,
between `wait` and `post` of an `Io.Semaphore` with one permit (translated from Zig 0.16.0's std
code; the futex under it is the model). The result is 4 under every schedule
(`semaphoreCounter_spec`), and no schedule gives an error (`semaphoreCounter_safe`): no data race
on `n`, and no deadlock. One schedule completes with 4 (`semaphoreCounter_completes`, computed by
the kernel).

The proof is in the full-state concurrent separation logic (`docs/sep-threads.md`) and uses only
the semaphore's contract (`SemImpl`). It is stated once, over `semaphoreCounter`'s code structure
`IoSemCounterCode` (`Proofs/SemCounter/IoCode.lean`: the walks of `semWork` and `main` and the
results, for every translation and every semaphore implementation; the protocol, its steps and
`main`'s start and end are `Proofs/SemCounter/`: the free permit owns `n`, the thread that took
the permit owns `n` in its part, and the value of `n` is the number of increments of both
threads). This file has no walk: it gives the program's generated code as an instance (`code`:
this translation's names, its code equations, and its `Io.Semaphore` as `Sync.ioSem`), and the
theorems are the structure's results at it.
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.Full Zig.Full.FAssn Zig.SemCounter Zig.Client Sync

namespace Sync.SemCounter

/-- `semWork`'s generated code is the worker's (`CountWorker`), around `Sync.ioSem`. -/
def workCode : CountWorker Tgt ioSem.wait ioSem.post 16 40 where
  σ := semWorkLocals
  get1 s := s.local1
  set1 s v := { s with local1 := v }
  E := semWorkExit
  ret := .ret
  stop := .br3
  rep := .rep4
  again := semWork.again4
  body := semWork.loop4
  body_eq _ := by
    simp only [semWork.loop4, CountWorker.bodyOf, bind_assoc, pure_bind, Norm.ite_bind]; rfl
  k
    | .br3 => pure .ret
    | e => pure e
  fin
    | .ret => pure ()
    | _ => throw .panic
  work := semWork
  work_eq _ := by simp only [semWork, CountWorker.workOf, bind_assoc]; rfl

/-- `semaphoreCounter`'s generated code is `IoSemCounterCode`'s. -/
def code : IoSemCounterCode Tgt where
  S := ioSem
  hS := rfl
  μS := Io_Semaphore
  zS := { mutex := { state := ({ raw := Io_Mutex_State.unlocked } : atomic_Value_Io_Mutex_State) },
    cond := { state := ({ raw := (Zig.Packed.ofBits (0 : BitVec 32) : Io_Condition_State) } :
      atomic_Value_Io_Condition_State), epoch := ({ raw := (0 : BitVec 32) } : atomic_Value_u32) },
    permits := 1 }
  zS_bytes := by decide +kernel
  W := workCode
  sw := Tgt.semWork
  semOf
    | .semWork p => some p
    | _ => none
  dispatch := dispatch
  dispatch_eq tgt p h := by cases tgt <;> cases h; rfl
  F := {
    σ := semaphoreCounterLocals
    init := fun p => { (default : semaphoreCounterLocals) with c := p }
    bOf := fun s => s.c
    E := semaphoreCounterExit
    ret := .ret
    fin := fun | .ret v => pure v }
  main := semaphoreCounter
  main_eq _ := by simp only [semaphoreCounter, IoSemCounterCode.mainOf, pure_bind]; rfl

/-! ## The results -/

/-- **`semaphoreCounter` gives 4 under every schedule** (every oracle `o`, every `fuel`). -/
theorem semaphoreCounter_spec (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {v : Except ErrName (BitVec 32)}
    {m : Mem} (io : Io)
    (h : (Sched.run env dispatch fuel o (semaphoreCounter io) (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 4 :=
  code.run_spec env henv io h

/-- **No run of `semaphoreCounter` gives an error**: no data race on `n`, no deadlock, no panic,
under every schedule. -/
theorem semaphoreCounter_safe (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {e : Error} (io : Io) :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o (semaphoreCounter io) (mem0 σ)).run ≠ some (.error e) :=
  code.run_safe env henv io

/-- One schedule completes: under the oracle that always picks option 0, the semaphore counter returns 4 within
fuel 1000, from `mem0` with the translation's spawn policy. The kernel computes the run once the
`zig_run` set has unfolded its path (`docs/proof-tools.md`, concrete runs of programs with loops). -/
theorem semaphoreCounter_completes :
    ∃ σ, Witness.okVal (Sched.run ⟨.any, .available⟩ dispatch 1000 (fun _ => 0) (semaphoreCounter ⟨⟩) (mem0 σ)) = some 4 := by
  refine ⟨.fresh, ?_⟩
  iterate 6 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

end Sync.SemCounter
