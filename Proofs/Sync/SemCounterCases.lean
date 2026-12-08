import Proofs.SemCounter.IoCode
import Proofs.Sync.SemCases
import ZigLean.Conc.RunResult

/-!
# `semaphoreCounter` over all schedules, for the Zig 0.17.1 Sync profile

`Proofs/Sync/SemCounter.lean` for the actual Zig 0.17.1 Linux translation
(`Proofs/Sync/Gen/V0_17_1/H_6c696e7578/Gen.lean`): the translation's generated code as an
instance of `semaphoreCounter`'s code structure `IoSemCounterCode`
(`Proofs/SemCounter/IoCode.lean`), with that translation's `Io.Semaphore` contract
(`Proofs/Sync/SemCases.lean`). This file has no walk. `semaphoreCounter_spec` and
`semaphoreCounter_safe` have the public theorems' statements word for word, over this
translation's names (`assurance/theorem-list.json`: `cases`).
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.Full Zig.Full.FAssn Zig.SemCounter Zig.Client

namespace Sync.CaseContracts.V0_17_1.H_6c696e7578.SemCounter

open Sync.Gen.V0_17_1.H_6c696e7578

/-- `semWork`'s generated code is the worker's (`CountWorker`), around the case's semaphore. -/
def workCode : CountWorker Tgt sem.wait sem.post 16 40 where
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

/-- `semaphoreCounter`'s generated code in the Zig 0.17.1 translation is `IoSemCounterCode`'s. -/
def code : IoSemCounterCode Tgt where
  S := sem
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

/-- **`semaphoreCounter` gives 4 under every schedule** (every oracle `o`, every `fuel`), in the
Zig 0.17.1 translation. -/
theorem semaphoreCounter_spec (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {v : Except ErrName (BitVec 32)}
    {m : Mem} (io : Io)
    (h : (Sched.run env dispatch fuel o (semaphoreCounter io) (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 4 :=
  code.run_spec env henv io h

/-- **No run of `semaphoreCounter` gives an error** in the Zig 0.17.1 translation: no data race
on `n`, no deadlock, no panic, under every schedule. -/
theorem semaphoreCounter_safe (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {e : Error} (io : Io) :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o (semaphoreCounter io) (mem0 σ)).run ≠ some (.error e) :=
  code.run_safe env henv io

end Sync.CaseContracts.V0_17_1.H_6c696e7578.SemCounter
