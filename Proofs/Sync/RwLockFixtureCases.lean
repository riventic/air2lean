import Proofs.RwRead.IoCode
import Proofs.Sync.RwLockCases
import ZigLean.Conc.RunResult

/-!
# `rwLockRead` and `rwLockSnapshotPair` over all schedules, for the Zig 0.17.1 Sync profile

`Proofs/Sync/RwLockFixture.lean` for the actual Zig 0.17.1 Linux translation
(`Proofs/Sync/Gen/V0_17_1/H_6c696e7578/Gen.lean`): the translation's generated code as an
instance of the two programs' code structure `IoRwReadCode` (`Proofs/RwRead/IoCode.lean`), with
that translation's `Io.RwLock` contract (`Proofs/Sync/RwLockCases.lean`). This file has no walk.
The four results have the public theorems' statements word for word, over this translation's
names (`assurance/theorem-list.json`: `cases`).
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.Full Zig.Full.FAssn Zig.RwRead Zig.Client

namespace Sync.CaseContracts.V0_17_1.H_6c696e7578.RwRead

open Sync.Gen.V0_17_1.H_6c696e7578

/-- `writer`'s generated code is the worker's (`CountWorker`), around the case's lock. -/
def writerCode : CountWorker Tgt rwLock.lock rwLock.unlock 16 56 where
  σ := writerLocals
  get1 s := s.local1
  set1 s v := { s with local1 := v }
  E := writerExit
  ret := .ret
  stop := .br3
  rep := .rep4
  again := writer.again4
  body := writer.loop4
  body_eq _ := by
    simp only [writer.loop4, CountWorker.bodyOf, bind_assoc, pure_bind, Norm.ite_bind]; rfl
  k
    | .br3 => pure .ret
    | e => pure e
  fin
    | .ret => pure ()
    | _ => throw .panic
  work := writer
  work_eq _ := by simp only [writer, CountWorker.workOf, bind_assoc]; rfl

/-- `rwLockRead`'s and `rwLockSnapshotPair`'s generated code in the Zig 0.17.1 translation is
`IoRwReadCode`'s. -/
def code : IoRwReadCode Tgt where
  R := rwLock
  hR := rfl
  μL := Io_RwLock
  zL := { state := 0, mutex := { state := ({ raw := Io_Mutex_State.unlocked } :
      atomic_Value_Io_Mutex_State) },
    semaphore := { mutex := { state := ({ raw := Io_Mutex_State.unlocked } :
        atomic_Value_Io_Mutex_State) },
      cond := { state := ({ raw := (Zig.Packed.ofBits (0 : BitVec 32) : Io_Condition_State) } :
        atomic_Value_Io_Condition_State), epoch := ({ raw := (0 : BitVec 32) } : atomic_Value_u32) },
      permits := 0 } }
  zL_bytes := by decide +kernel
  W := writerCode
  sw := Tgt.writer
  wOf
    | .writer p => some p
    | _ => none
  dispatch := dispatch
  dispatch_eq tgt p h := by cases tgt <;> cases h; rfl
  σr := readSharedLocals
  Er := readSharedExit
  rret := .ret
  rfin := fun | .ret v => pure v
  readShared := readShared
  read_eq _ := by simp only [readShared, IoRwReadCode.readOf, pure_bind]; rfl
  F1 := {
    σ := rwLockReadLocals
    init := fun p => { (default : rwLockReadLocals) with sh := p }
    bOf := fun s => s.sh
    E := rwLockReadExit
    ret := .ret
    fin := fun | .ret v => pure v }
  k1 _ p tid := IoRwReadCode.readTailOf readShared .ret p tid
  readMain := rwLockRead
  readMain_eq _ := by
    simp only [rwLockRead, IoRwReadCode.mainOf, IoRwReadCode.readTailOf, pure_bind]; rfl
  F2 := {
    σ := rwLockSnapshotPairLocals
    init := fun p => { (default : rwLockSnapshotPairLocals) with sh := p }
    bOf := fun s => s.sh
    E := rwLockSnapshotPairExit
    ret := .ret
    fin := fun | .ret v => pure v }
  k2 io p tid := IoRwReadCode.pairTailOf rwLock.lockShared rwLock.unlockShared .ret io p tid
  pairMain := rwLockSnapshotPair
  pairMain_eq _ := by
    simp only [rwLockSnapshotPair, IoRwReadCode.mainOf, IoRwReadCode.pairTailOf, pure_bind]; rfl

end Sync.CaseContracts.V0_17_1.H_6c696e7578.RwRead

/-! ## The results of `rwLockRead` -/

namespace Sync.CaseContracts.V0_17_1.H_6c696e7578.RwLockRead

open Sync.Gen.V0_17_1.H_6c696e7578

/-- **`rwLockRead` gives 2, 12 or 22 under every schedule** (every oracle `o`, every `fuel`), in
the Zig 0.17.1 translation. -/
theorem rwLockRead_spec (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat}
    {v : Except ErrName (BitVec 32)} {m : Mem} (io : Io)
    (h : (Sched.run env dispatch fuel o (rwLockRead io) (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 2 ∨ v = .ok 12 ∨ v = .ok 22 :=
  RwRead.code.read_spec env henv io h

/-- **No run of `rwLockRead` gives an error** in the Zig 0.17.1 translation: no data race on `n`,
no deadlock, no panic, under every schedule. -/
theorem rwLockRead_safe (env : Env) (henv : env.spawn = .available) {σ : Placement}
    {fuel : Nat} {o : Nat → Nat} {e : Error} (io : Io) :
    e ≠ .stackOverflow →
      (Sched.run env dispatch fuel o (rwLockRead io) (mem0 σ)).run ≠ some (.error e) :=
  RwRead.code.read_safe env henv io

end Sync.CaseContracts.V0_17_1.H_6c696e7578.RwLockRead

/-! ## The results of `rwLockSnapshotPair` -/

namespace Sync.CaseContracts.V0_17_1.H_6c696e7578.RwLockSnapshotPair

open Sync.Gen.V0_17_1.H_6c696e7578

/-- **`rwLockSnapshotPair` gives 0, 11 or 22 under every schedule** (every oracle `o`, every
`fuel`), in the Zig 0.17.1 translation. -/
theorem snapshotPair_spec (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat}
    {v : Except ErrName (BitVec 32)} {m : Mem} (io : Io)
    (h : (Sched.run env dispatch fuel o (rwLockSnapshotPair io) (mem0 σ)).run =
      some (.ok (v, m))) :
    v = .ok 0 ∨ v = .ok 11 ∨ v = .ok 22 :=
  RwRead.code.pair_spec env henv io h

/-- **No run of `rwLockSnapshotPair` gives an error** in the Zig 0.17.1 translation: no data
race on `n`, no deadlock, no panic, under every schedule. -/
theorem snapshotPair_safe (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat}
    {e : Error} (io : Io) :
    e ≠ .stackOverflow →
      (Sched.run env dispatch fuel o (rwLockSnapshotPair io) (mem0 σ)).run ≠ some (.error e) :=
  RwRead.code.pair_safe env henv io

end Sync.CaseContracts.V0_17_1.H_6c696e7578.RwLockSnapshotPair
