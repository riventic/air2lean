import Proofs.Sync.SemCounter.Code
import Proofs.Sync.SemCases

/-!
# `semaphoreCounter` over all schedules, for each golden case of Sync

As `Proofs/Sync/SemCounter.lean`, for the translations of the golden cases (Zig 0.17.1 Linux,
Zig 0.16.0 Linux and Darwin: `Proofs/Sync/Gen/<version>/<host>/Gen.lean`). It repeats no walk:
the walks and the results are `SemCounterCode`'s (`Proofs/Sync/SemCounter/Code.lean`), once for every
translation and every implementation of the contract. This file gives each translation's names,
generated exit matches, start value of the semaphore and code equations (`worker`, `code`) with
its `Io.Semaphore` contract (`Proofs/Sync/SemCases.lean`). `semaphoreCounter_spec` and
`semaphoreCounter_safe` have the public theorems' statements word for word, over each
translation's names (checked by `scripts/theorem-inventory.py`, which derives each case theorem
from its public one).
-/

open Zig Zig.Conc Zig.SemCounter

namespace Sync.CaseContracts.V0_17_1.H_6c696e7578.SemCounter

open Sync.Gen.V0_17_1.H_6c696e7578

/-- `semWork`'s generated code in the Zig 0.17.1 Linux translation (as
`Sync.SemCounter.worker`). -/
def worker : Counted.Code Tgt sem.wait sem.post 16 40 where
  σ := semWorkLocals
  cnt s := s.local1
  setCnt s v := { s with local1 := v }
  E := semWorkExit
  ret := .ret
  mid := .br6
  stop := .br3
  rep := .rep4
  again := semWork.again4
  kB i
    | .br6 => Counted.stepOf (fun s v => { s with local1 := v }) .rep4 i
    | e => pure e
  body := semWork.loop4
  body_eq _ := by simp only [semWork.loop4, Counted.bodyOf, pure_bind]; rfl
  kW
    | .br3 => pure .ret
    | e => pure e
  fin
    | .ret => pure ()
    | _ => throw .panic
  work := semWork
  work_eq _ := by simp only [semWork, Counted.workOf]; rfl

/-- `semaphoreCounter`'s generated code in the Zig 0.17.1 Linux translation (as
`Sync.SemCounter.code`). -/
def code : SemCounterCode Tgt where
  S := sem
  hS := rfl
  μ := Io_Semaphore
  zS := {
    mutex := { state := ({ raw := Io_Mutex_State.unlocked } : atomic_Value_Io_Mutex_State) }
    cond := { state := ({ raw := (Zig.Packed.ofBits (0 : BitVec 32) : Io_Condition_State) } :
        atomic_Value_Io_Condition_State), epoch := ({ raw := (0 : BitVec 32) } : atomic_Value_u32) }
    permits := (1 : BitVec 64) }
  zS_bytes := by decide +kernel
  W := worker
  sw := Tgt.semWork
  semOf
    | .semWork p => some p
    | _ => none
  dispatch := dispatch
  M := {
    σ := semaphoreCounterLocals
    init p := { (default : semaphoreCounterLocals) with c := p }
    cOf s := s.c
    E := semaphoreCounterExit
    ret := .ret
    fin
      | .ret v => pure v
    main := semaphoreCounter
    main_eq _ := by
      simp only [semaphoreCounter, Counted.mainOf, SemCounterCode.tailOf, pure_bind]; rfl }

/-- **`semaphoreCounter` gives 4 under every schedule** (every oracle `o`, every `fuel`), in the
Zig 0.17.1 Linux translation. -/
theorem semaphoreCounter_spec (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {v : Except ErrName (BitVec 32)}
    {m : Mem} (io : Io)
    (h : (Sched.run env dispatch fuel o (semaphoreCounter io) (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 4 :=
  code.run_spec env henv io (gs := []) (by decide) (.sep Persistent.emp .emp .emp) h

/-- **No run of `semaphoreCounter` gives an error** in the Zig 0.17.1 Linux translation: no data
race on `n`, no deadlock, no panic, under every schedule. -/
theorem semaphoreCounter_safe (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {e : Error} (io : Io) :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o (semaphoreCounter io) (mem0 σ)).run ≠ some (.error e) :=
  code.run_safe env henv io (gs := []) (by decide) (.sep Persistent.emp .emp .emp)

end Sync.CaseContracts.V0_17_1.H_6c696e7578.SemCounter

namespace Sync.CaseContracts.V0_16_0.H_6c696e7578.SemCounter

open Sync.Gen.V0_16_0.H_6c696e7578

/-- `semWork`'s generated code in the Zig 0.16.0 Linux translation (as
`Sync.SemCounter.worker`). -/
def worker : Counted.Code Tgt sem.wait sem.post 16 40 where
  σ := semWorkLocals
  cnt s := s.local1
  setCnt s v := { s with local1 := v }
  E := semWorkExit
  ret := .ret
  mid := .br6
  stop := .br3
  rep := .rep4
  again := semWork.again4
  kB i
    | .br6 => Counted.stepOf (fun s v => { s with local1 := v }) .rep4 i
    | e => pure e
  body := semWork.loop4
  body_eq _ := by simp only [semWork.loop4, Counted.bodyOf, pure_bind]; rfl
  kW
    | .br3 => pure .ret
    | e => pure e
  fin
    | .ret => pure ()
    | _ => throw .panic
  work := semWork
  work_eq _ := by simp only [semWork, Counted.workOf]; rfl

/-- `semaphoreCounter`'s generated code in the Zig 0.16.0 Linux translation (as
`Sync.SemCounter.code`). -/
def code : SemCounterCode Tgt where
  S := sem
  hS := rfl
  μ := Io_Semaphore
  zS := {
    mutex := { state := ({ raw := Io_Mutex_State.unlocked } : atomic_Value_Io_Mutex_State) }
    cond := { state := ({ raw := (Zig.Packed.ofBits (0 : BitVec 32) : Io_Condition_State) } :
        atomic_Value_Io_Condition_State), epoch := ({ raw := (0 : BitVec 32) } : atomic_Value_u32) }
    permits := (1 : BitVec 64) }
  zS_bytes := by decide +kernel
  W := worker
  sw := Tgt.semWork
  semOf
    | .semWork p => some p
    | _ => none
  dispatch := dispatch
  M := {
    σ := semaphoreCounterLocals
    init p := { (default : semaphoreCounterLocals) with c := p }
    cOf s := s.c
    E := semaphoreCounterExit
    ret := .ret
    fin
      | .ret v => pure v
    main := semaphoreCounter
    main_eq _ := by
      simp only [semaphoreCounter, Counted.mainOf, SemCounterCode.tailOf, pure_bind]; rfl }

/-- **`semaphoreCounter` gives 4 under every schedule** (every oracle `o`, every `fuel`), in the
Zig 0.16.0 Linux translation. -/
theorem semaphoreCounter_spec (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {v : Except ErrName (BitVec 32)}
    {m : Mem} (io : Io)
    (h : (Sched.run env dispatch fuel o (semaphoreCounter io) (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 4 :=
  code.run_spec env henv io (gs := []) (by decide) (.sep Persistent.emp .emp .emp) h

/-- **No run of `semaphoreCounter` gives an error** in the Zig 0.16.0 Linux translation: no data
race on `n`, no deadlock, no panic, under every schedule. -/
theorem semaphoreCounter_safe (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {e : Error} (io : Io) :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o (semaphoreCounter io) (mem0 σ)).run ≠ some (.error e) :=
  code.run_safe env henv io (gs := []) (by decide) (.sep Persistent.emp .emp .emp)

end Sync.CaseContracts.V0_16_0.H_6c696e7578.SemCounter

namespace Sync.CaseContracts.V0_16_0.H_64617277696e.SemCounter

open Sync.Gen.V0_16_0.H_64617277696e

/-- `semWork`'s generated code in the Zig 0.16.0 Darwin translation (as
`Sync.SemCounter.worker`). -/
def worker : Counted.Code Tgt sem.wait sem.post 16 40 where
  σ := semWorkLocals
  cnt s := s.local1
  setCnt s v := { s with local1 := v }
  E := semWorkExit
  ret := .ret
  mid := .br6
  stop := .br3
  rep := .rep4
  again := semWork.again4
  kB i
    | .br6 => Counted.stepOf (fun s v => { s with local1 := v }) .rep4 i
    | e => pure e
  body := semWork.loop4
  body_eq _ := by simp only [semWork.loop4, Counted.bodyOf, pure_bind]; rfl
  kW
    | .br3 => pure .ret
    | e => pure e
  fin
    | .ret => pure ()
    | _ => throw .panic
  work := semWork
  work_eq _ := by simp only [semWork, Counted.workOf]; rfl

/-- `semaphoreCounter`'s generated code in the Zig 0.16.0 Darwin translation (as
`Sync.SemCounter.code`). -/
def code : SemCounterCode Tgt where
  S := sem
  hS := rfl
  μ := Io_Semaphore
  zS := {
    mutex := { state := ({ raw := Io_Mutex_State.unlocked } : atomic_Value_Io_Mutex_State) }
    cond := { state := ({ raw := (Zig.Packed.ofBits (0 : BitVec 32) : Io_Condition_State) } :
        atomic_Value_Io_Condition_State), epoch := ({ raw := (0 : BitVec 32) } : atomic_Value_u32) }
    permits := (1 : BitVec 64) }
  zS_bytes := by decide +kernel
  W := worker
  sw := Tgt.semWork
  semOf
    | .semWork p => some p
    | _ => none
  dispatch := dispatch
  M := {
    σ := semaphoreCounterLocals
    init p := { (default : semaphoreCounterLocals) with c := p }
    cOf s := s.c
    E := semaphoreCounterExit
    ret := .ret
    fin
      | .ret v => pure v
    main := semaphoreCounter
    main_eq _ := by
      simp only [semaphoreCounter, Counted.mainOf, SemCounterCode.tailOf, pure_bind]; rfl }

/-- **`semaphoreCounter` gives 4 under every schedule** (every oracle `o`, every `fuel`), in the
Zig 0.16.0 Darwin translation. -/
theorem semaphoreCounter_spec (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {v : Except ErrName (BitVec 32)}
    {m : Mem} (io : Io)
    (h : (Sched.run env dispatch fuel o (semaphoreCounter io) (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 4 :=
  code.run_spec env henv io (gs := []) (by decide) (.sep Persistent.emp .emp .emp) h

/-- **No run of `semaphoreCounter` gives an error** in the Zig 0.16.0 Darwin translation: no data
race on `n`, no deadlock, no panic, under every schedule. -/
theorem semaphoreCounter_safe (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {e : Error} (io : Io) :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o (semaphoreCounter io) (mem0 σ)).run ≠ some (.error e) :=
  code.run_safe env henv io (gs := []) (by decide) (.sep Persistent.emp .emp .emp)

end Sync.CaseContracts.V0_16_0.H_64617277696e.SemCounter
