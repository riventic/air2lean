import Proofs.Sync.Cases
import ZigLean.Sep.Std.IoMutex
import ZigLean.Sep.Sync.IoFutexHand
import Proofs.Shared.MutexCounter.IoCode
import ZigLean.Conc.RunResult

/-!
# The mutex contract for every enrolled Sync profile, and `mutexCounter` over it

Each instance supplies only its generated states and code equations to the existing
`IoMutexCode` contract. Its general `body_wp`, `lock_wp` and `unlock_wp` proofs are shared;
clients use the resulting `MutexImpl` rules with `fsym`. The profile-local types, encoders
and functions remain distinct.

`mutexCounter` (`Proofs/Sync/Mutex.lean`) over a golden case's mutex repeats no walk: the walks
and the results are `IoMutexCounterCode`'s (`Proofs/Shared/MutexCounter/IoCode.lean`). A case gives its
translation's names, generated exit matches, the mutex's start value and code equations
(`worker`, `code`); `mutexCounter_spec` and `mutexCounter_safe` have the public theorems'
statements word for word, over that translation's names (checked by
`scripts/theorem-inventory.py`, which derives each case theorem from its public one).

The marked blocks are copies of the public modules' (`Proofs/Sync/IoMutex.lean`: `mutex`;
`Proofs/Sync/Mutex.lean`: `counter`), renamed and kept fresh by
`scripts/gen-integrity.py write-instances`; edit the public block, never a copy.
-/

open Zig Zig.Conc

namespace Sync.CaseContracts.V0_17_1.H_6c696e7578

open Sync.Gen.V0_17_1.H_6c696e7578

-- BEGIN case instances from mutex
/-- The states of `Io.Mutex`. -/
def states : LockWord.States Io_Mutex_State where
  unl := .unlocked
  one := .locked_once
  two := .contended
  c := 2
  bits0 := rfl
  bits1 := rfl
  bits2 := rfl
  dec0 := rfl
  dec1 := rfl
  dec2 := rfl
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

/-- `Io.Mutex`'s code in this program. -/
def code : IoMutexCode Tgt IoFutexImpl.hand.ops where
  S := Io_Mutex_State
  st := states
  σ := Io_Mutex_lockUncancelableLocals
  E := Io_Mutex_lockUncancelableExit
  ret := .ret
  stop := .br22
  rep := .rep23
  again := Io_Mutex_lockUncancelable.again23
  again_rep := rfl
  again_stop := rfl
  body := Io_Mutex_lockUncancelable.loop23
  body_eq _ _ := by
    simp only [Io_Mutex_lockUncancelable.loop23, bind_assoc, pure_bind, Norm.ite_bind]; rfl
  lock := Io_Mutex_lockUncancelable
  lock_eq := ⟨_, _, fun _ _ => by
    simp only [Io_Mutex_lockUncancelable, IoMutexCode.lockOf, bind_assoc, pure_bind, Norm.ite_bind]
    rfl, rfl, rfl⟩
  μ := Io_Mutex_unlockLocals
  ν := Io_Mutex_unlockExit
  umid := .br7
  uret := .ret
  unlock := Io_Mutex_unlock
  unlock_eq := ⟨_, _, _, fun _ _ => by
    simp only [Io_Mutex_unlock, IoMutexCode.unlockOf, bind_assoc, pure_bind]; rfl,
    fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩

/-- **`Io.Mutex` of this program is a mutex** (`MutexImpl`). -/
def mutex : MutexImpl Tgt := code.impl

/-- A `lock` of `Io.Mutex` takes two turns, and an `unlock` takes two (`MutexImpl.Turns`). -/
theorem ioMutex_turns : mutex.Turns 2 2 := code.turns IoFutexImpl.hand_lockTurns
-- END case instances

end Sync.CaseContracts.V0_17_1.H_6c696e7578

namespace Sync.CaseContracts.V0_17_1.H_6c696e7578.MutexCounter

open Sync.Gen.V0_17_1.H_6c696e7578 Zig.MutexCounter

-- BEGIN case instances from counter
/-- `work`'s generated code: the counted loop between `Io.Mutex`'s `lock` and `unlock`. -/
def worker : Counted.Code Tgt mutex.lock mutex.unlock 16 20 where
  σ := workLocals
  cnt s := s.local1
  setCnt s v := { s with local1 := v }
  E := workExit
  ret := .ret
  mid := .br6
  stop := .br3
  rep := .rep4
  again := work.again4
  kB i
    | .br6 => Counted.stepOf (fun s v => { s with local1 := v }) .rep4 i
    | e => pure e
  body := work.loop4
  body_eq _ := by simp only [work.loop4, Counted.bodyOf, pure_bind]; rfl
  kW
    | .br3 => pure .ret
    | e => pure e
  fin
    | .ret => pure ()
    | _ => throw .panic
  work := work
  work_eq _ := by simp only [work, Counted.workOf]; rfl

/-- `mutexCounter`'s generated code (`IoMutexCounterCode`). -/
def code : IoMutexCounterCode Tgt where
  M := mutex
  hM := rfl
  μ := Io_Mutex
  zM := { state := ({ raw := Io_Mutex_State.unlocked } : atomic_Value_Io_Mutex_State) }
  zM_bytes := by decide +kernel
  W := worker
  sw := Tgt.work
  workOf
    | .work p => some p
    | _ => none
  dispatch := dispatch
  Mn := {
    σ := mutexCounterLocals
    init p := { (default : mutexCounterLocals) with c := p }
    cOf s := s.c
    E := mutexCounterExit
    ret := .ret
    fin
      | .ret v => pure v
    main := mutexCounter
    main_eq _ := by
      simp only [mutexCounter, Counted.mainOf, IoMutexCounterCode.tailOf, pure_bind]; rfl }

/-! ## The results -/

/-- **`mutexCounter` gives 4 under every schedule** (every oracle `o`, every `fuel`). -/
theorem mutexCounter_spec (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {v : Except ErrName (BitVec 32)} {m : Mem}
    (io : Io) (h : (Sched.run env dispatch fuel o (mutexCounter io) (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 4 :=
  code.run_spec env henv (gs := []) (by decide) io .emp h

/-- **No run of `mutexCounter` gives an error**: no data race on the counter, no deadlock at the
futex, no panic, under every schedule. -/
theorem mutexCounter_safe (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {e : Error} (io : Io) :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o (mutexCounter io) (mem0 σ)).run ≠ some (.error e) :=
  code.run_safe env henv (gs := []) (by decide) io .emp

/-- **`mutexCounter` ends** under every weakly fair schedule (premise SCH-01), although its threads
wait for a lock: from some bound on, every `fuel` gives 4 or a stack overflow (premise STK-01). -/
theorem mutexCounter_returns (env : Env) (henv : env.spawn = .available) {σ : Placement} (io : Io) :
    ∀ o, Sched.WeakFair env dispatch (mutexCounter io) (mem0 σ) o →
      ∃ bound, ∀ fuel, bound ≤ fuel →
        ∃ r, (Sched.run env dispatch fuel o (mutexCounter io) (mem0 σ)).run = some r ∧
          ((∃ m, r = .ok (.ok 4, m)) ∨ r = .error .stackOverflow) :=
  code.run_returns env henv (gs := []) (by decide) io .emp ioMutex_turns rfl
-- END case instances

end Sync.CaseContracts.V0_17_1.H_6c696e7578.MutexCounter

namespace Sync.CaseContracts.V0_16_0.H_6c696e7578

open Sync.Gen.V0_16_0.H_6c696e7578

-- BEGIN case instances from mutex
/-- The states of `Io.Mutex`. -/
def states : LockWord.States Io_Mutex_State where
  unl := .unlocked
  one := .locked_once
  two := .contended
  c := 2
  bits0 := rfl
  bits1 := rfl
  bits2 := rfl
  dec0 := rfl
  dec1 := rfl
  dec2 := rfl
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

/-- `Io.Mutex`'s code in this program. -/
def code : IoMutexCode Tgt IoFutexImpl.hand.ops where
  S := Io_Mutex_State
  st := states
  σ := Io_Mutex_lockUncancelableLocals
  E := Io_Mutex_lockUncancelableExit
  ret := .ret
  stop := .br22
  rep := .rep23
  again := Io_Mutex_lockUncancelable.again23
  again_rep := rfl
  again_stop := rfl
  body := Io_Mutex_lockUncancelable.loop23
  body_eq _ _ := by
    simp only [Io_Mutex_lockUncancelable.loop23, bind_assoc, pure_bind, Norm.ite_bind]; rfl
  lock := Io_Mutex_lockUncancelable
  lock_eq := ⟨_, _, fun _ _ => by
    simp only [Io_Mutex_lockUncancelable, IoMutexCode.lockOf, bind_assoc, pure_bind, Norm.ite_bind]
    rfl, rfl, rfl⟩
  μ := Io_Mutex_unlockLocals
  ν := Io_Mutex_unlockExit
  umid := .br7
  uret := .ret
  unlock := Io_Mutex_unlock
  unlock_eq := ⟨_, _, _, fun _ _ => by
    simp only [Io_Mutex_unlock, IoMutexCode.unlockOf, bind_assoc, pure_bind]; rfl,
    fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩

/-- **`Io.Mutex` of this program is a mutex** (`MutexImpl`). -/
def mutex : MutexImpl Tgt := code.impl

/-- A `lock` of `Io.Mutex` takes two turns, and an `unlock` takes two (`MutexImpl.Turns`). -/
theorem ioMutex_turns : mutex.Turns 2 2 := code.turns IoFutexImpl.hand_lockTurns
-- END case instances

end Sync.CaseContracts.V0_16_0.H_6c696e7578

namespace Sync.CaseContracts.V0_16_0.H_64617277696e

open Sync.Gen.V0_16_0.H_64617277696e

-- BEGIN case instances from mutex
/-- The states of `Io.Mutex`. -/
def states : LockWord.States Io_Mutex_State where
  unl := .unlocked
  one := .locked_once
  two := .contended
  c := 2
  bits0 := rfl
  bits1 := rfl
  bits2 := rfl
  dec0 := rfl
  dec1 := rfl
  dec2 := rfl
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

/-- `Io.Mutex`'s code in this program. -/
def code : IoMutexCode Tgt IoFutexImpl.hand.ops where
  S := Io_Mutex_State
  st := states
  σ := Io_Mutex_lockUncancelableLocals
  E := Io_Mutex_lockUncancelableExit
  ret := .ret
  stop := .br22
  rep := .rep23
  again := Io_Mutex_lockUncancelable.again23
  again_rep := rfl
  again_stop := rfl
  body := Io_Mutex_lockUncancelable.loop23
  body_eq _ _ := by
    simp only [Io_Mutex_lockUncancelable.loop23, bind_assoc, pure_bind, Norm.ite_bind]; rfl
  lock := Io_Mutex_lockUncancelable
  lock_eq := ⟨_, _, fun _ _ => by
    simp only [Io_Mutex_lockUncancelable, IoMutexCode.lockOf, bind_assoc, pure_bind, Norm.ite_bind]
    rfl, rfl, rfl⟩
  μ := Io_Mutex_unlockLocals
  ν := Io_Mutex_unlockExit
  umid := .br7
  uret := .ret
  unlock := Io_Mutex_unlock
  unlock_eq := ⟨_, _, _, fun _ _ => by
    simp only [Io_Mutex_unlock, IoMutexCode.unlockOf, bind_assoc, pure_bind]; rfl,
    fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩

/-- **`Io.Mutex` of this program is a mutex** (`MutexImpl`). -/
def mutex : MutexImpl Tgt := code.impl

/-- A `lock` of `Io.Mutex` takes two turns, and an `unlock` takes two (`MutexImpl.Turns`). -/
theorem ioMutex_turns : mutex.Turns 2 2 := code.turns IoFutexImpl.hand_lockTurns
-- END case instances

end Sync.CaseContracts.V0_16_0.H_64617277696e
