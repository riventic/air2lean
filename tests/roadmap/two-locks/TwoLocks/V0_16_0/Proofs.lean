import TwoLocks.Code
import TwoLocks.V0_16_0.Gen
import ZigLean.Conc.RunResult
import ZigLean.Sep.Sync.IoFutexHand
import ZigLean.Sep.Std.IoMutex

/-!
# `twoLocks` of two_locks.zig over all schedules

The per-item obligations of the translation: its `Io.Mutex` is a mutex (`ioMutex`, from the std
code's `IoMutexCode`), and its functions are `TwoLockCode`'s normal forms (`code`). The walks and
the results are the generic client's (`TwoLocks/Code.lean`). The program's `Io` futex slots are the
hand model's (`IoFutexImpl.hand`, STD-05, transitional). This file is the 0.17.1 instance; the
other version's is its copy with the version renamed (`scripts/fixtures.py instance`, check.sh).
-/

open Zig Zig.Conc Zig.TwoLocksClient

namespace TwoLocks.V0_16_0

/-- The states of `Io.Mutex`. -/
def ioMutexS : LockWord.States Io_Mutex_State where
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
def ioMutexCode : IoMutexCode Tgt IoFutexImpl.hand.ops where
  S := Io_Mutex_State
  st := ioMutexS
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
def ioMutex : MutexImpl Tgt := ioMutexCode.impl

/-- `two_locks.zig`'s generated code over its `Io.Mutex`. -/
def code : TwoLockCode Tgt where
  M := ioMutex
  hM := .inr (.inl rfl)
  μ := Io_Mutex
  zM := { state := ({ raw := Io_Mutex_State.unlocked } : atomic_Value_Io_Mutex_State) }
  zM_bytes := by decide +kernel
  Fb := { σ := bothLocals, E := bothExit, ret _ := .ret, fin := fun | .ret => pure () }
  both := both
  both_eq _ := by simp only [both, bothOf, pure_bind]; rfl
  Fi := { σ := innerLocals, E := innerExit, ret _ := .ret, fin := fun | .ret => pure () }
  inner := inner
  inner_eq _ := by simp only [inner, innerOf, pure_bind]; rfl
  Fw := { σ := workLocals, E := workExit, ret _ := .ret, fin := fun | .ret => pure () }
  work := work
  work_eq _ := by simp only [work, workOf]
  Fr := { σ := readLocals, E := readExit, ret := .ret, fin := fun | .ret v => pure v }
  read := read
  read_eq _ := by simp only [read, readOf, pure_bind]; rfl
  sw := Tgt.work
  wOf
    | .work p => some p
  dispatch := dispatch
  Fm := { σ := twoLocksLocals, E := twoLocksExit, ret := .ret, fin := fun | .ret v => pure v }
  init p := { (default : twoLocksLocals) with p := p }
  pOf s := s.p
  main := twoLocks
  main_eq _ := by simp only [twoLocks, mainOf, pure_bind]; rfl

/-- **`twoLocks` gives 24 under every schedule** (every oracle `o`, every `fuel`). -/
theorem twoLocks_spec (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat}
    {o : Nat → Nat} {v : Except ErrName (BitVec 32)} {m : Mem} (io : Io)
    (h : (Sched.run env dispatch fuel o (twoLocks io) (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 24 :=
  code.run_spec env henv io (gs := []) (by decide) .emp h

/-- **No run of `twoLocks` gives an error**: no data race on `x` or `y`, no deadlock between the
two locks, no panic, under every schedule. -/
theorem twoLocks_safe (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat}
    {o : Nat → Nat} {e : Error} (io : Io) : e ≠ .stackOverflow →
    (Sched.run env dispatch fuel o (twoLocks io) (mem0 σ)).run ≠ some (.error e) :=
  code.run_safe env henv io (gs := []) (by decide) .emp

/-- One schedule completes, with 24 (so `twoLocks_spec` is not empty). -/
theorem twoLocks_completes :
    ∃ σ, Witness.okVal (Sched.run ⟨.any, .available⟩ dispatch 1000 (fun _ => 0) (twoLocks ⟨⟩)
      (mem0 σ)) = some 24 := by
  refine ⟨.fresh, ?_⟩
  iterate 5 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

end TwoLocks.V0_16_0
