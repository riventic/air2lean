import Proofs.Sync.RwRead.Code
import Proofs.Sync.RwLockCases

/-!
# `rwLockRead` and `rwLockSnapshotPair` over all schedules, for each golden case of Sync

As `Proofs/Sync/RwLockFixture.lean`, for the translations of the golden cases (Zig 0.17.1
Linux, Zig 0.16.0 Linux and Darwin: `Proofs/Sync/Gen/<version>/<host>/Gen.lean`). It repeats no
walk: the walks and the results are `RwReadCode`'s (`Proofs/Sync/RwRead/Code.lean`), once for every
translation and every implementation of the contract. This file gives each translation's names,
generated exit matches, start value of the lock and code equations (`RwRead.worker`,
`RwRead.code`) with its `Io.RwLock` contract (`Proofs/Sync/RwLockCases.lean`). The four results
have the public theorems' statements word for word, over each translation's names (checked by
`scripts/theorem-inventory.py`, which derives each case theorem from its public one).
-/

open Zig Zig.Conc Zig.RwRead

namespace Sync.CaseContracts.V0_17_1.H_6c696e7578

open Sync.Gen.V0_17_1.H_6c696e7578

/-- `writer`'s generated code in the Zig 0.17.1 Linux translation (as `Sync.RwRead.worker`). -/
def RwRead.worker : Counted.Code Tgt rwLock.lock rwLock.unlock 16 56 where
  σ := writerLocals
  cnt s := s.local1
  setCnt s v := { s with local1 := v }
  E := writerExit
  ret := .ret
  mid := .br6
  stop := .br3
  rep := .rep4
  again := writer.again4
  kB i
    | .br6 => Counted.stepOf (fun s v => { s with local1 := v }) .rep4 i
    | e => pure e
  body := writer.loop4
  body_eq _ := by simp only [writer.loop4, Counted.bodyOf, pure_bind]; rfl
  kW
    | .br3 => pure .ret
    | e => pure e
  fin
    | .ret => pure ()
    | _ => throw .panic
  work := writer
  work_eq _ := by simp only [writer, Counted.workOf]; rfl

/-- The generated code of `rwLockRead` and `rwLockSnapshotPair` in the Zig 0.17.1 Linux
translation (as `Sync.RwRead.code`). -/
def RwRead.code : RwReadCode Tgt where
  Lk := rwLock
  hLk := rfl
  μ := Io_RwLock
  zL := {
    state := (0 : BitVec 64)
    mutex := { state := ({ raw := Io_Mutex_State.unlocked } : atomic_Value_Io_Mutex_State) }
    semaphore := {
      mutex := { state := ({ raw := Io_Mutex_State.unlocked } : atomic_Value_Io_Mutex_State) }
      cond := { state := ({ raw := (Zig.Packed.ofBits (0 : BitVec 32) : Io_Condition_State) } :
          atomic_Value_Io_Condition_State), epoch := ({ raw := (0 : BitVec 32) } : atomic_Value_u32) }
      permits := (0 : BitVec 64) } }
  zL_bytes := by decide +kernel
  W := RwRead.worker
  σs := readSharedLocals
  Es := readSharedExit
  sret := .ret
  sfin
    | .ret v => pure v
  readShared := readShared
  readShared_eq _ := by simp only [readShared, RwReadCode.readOf, pure_bind]; rfl
  sw := Tgt.writer
  wOf
    | .writer p => some p
    | _ => none
  dispatch := dispatch
  R := {
    σ := rwLockReadLocals
    init p := { (default : rwLockReadLocals) with sh := p }
    cOf s := s.sh
    E := rwLockReadExit
    ret := .ret
    fin
      | .ret v => pure v
    main := rwLockRead
    main_eq _ := by
      simp only [rwLockRead, Counted.mainOf, RwReadCode.readTailOf, pure_bind]; rfl }
  P := {
    σ := rwLockSnapshotPairLocals
    init p := { (default : rwLockSnapshotPairLocals) with sh := p }
    cOf s := s.sh
    E := rwLockSnapshotPairExit
    ret := .ret
    fin
      | .ret v => pure v
    main := rwLockSnapshotPair
    main_eq _ := by
      simp only [rwLockSnapshotPair, Counted.mainOf, RwReadCode.pairTailOf, pure_bind]; rfl }

namespace RwLockRead

/-- **`rwLockRead` gives 2, 12 or 22 under every schedule** (every oracle `o`, every `fuel`), in
the Zig 0.17.1 Linux translation. -/
theorem rwLockRead_spec (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat}
    {v : Except ErrName (BitVec 32)} {m : Mem} (io : Io)
    (h : (Sched.run env dispatch fuel o (rwLockRead io) (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 2 ∨ v = .ok 12 ∨ v = .ok 22 :=
  RwRead.code.read_spec env henv io (gs := []) (by decide)
    (.sep Persistent.emp .emp (.sep Persistent.emp .emp .emp)) h

/-- **No run of `rwLockRead` gives an error** in the Zig 0.17.1 Linux translation: no data race
on `n`, no deadlock, no panic, under every schedule. -/
theorem rwLockRead_safe (env : Env) (henv : env.spawn = .available) {σ : Placement}
    {fuel : Nat} {o : Nat → Nat} {e : Error} (io : Io) :
    e ≠ .stackOverflow →
      (Sched.run env dispatch fuel o (rwLockRead io) (mem0 σ)).run ≠ some (.error e) :=
  RwRead.code.read_safe env henv io (gs := []) (by decide)
    (.sep Persistent.emp .emp (.sep Persistent.emp .emp .emp))

end RwLockRead

namespace RwLockSnapshotPair

/-- **`rwLockSnapshotPair` gives 0, 11 or 22 under every schedule** (every oracle `o`, every
`fuel`), in the Zig 0.17.1 Linux translation. -/
theorem snapshotPair_spec (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat}
    {v : Except ErrName (BitVec 32)} {m : Mem} (io : Io)
    (h : (Sched.run env dispatch fuel o (rwLockSnapshotPair io) (mem0 σ)).run =
      some (.ok (v, m))) :
    v = .ok 0 ∨ v = .ok 11 ∨ v = .ok 22 :=
  RwRead.code.pair_spec env henv io (gs := []) (by decide)
    (.sep Persistent.emp .emp (.sep Persistent.emp .emp .emp)) h

/-- **No run of `rwLockSnapshotPair` gives an error** in the Zig 0.17.1 Linux translation: no
data race on `n`, no deadlock, no panic, under every schedule. -/
theorem snapshotPair_safe (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat}
    {e : Error} (io : Io) :
    e ≠ .stackOverflow →
      (Sched.run env dispatch fuel o (rwLockSnapshotPair io) (mem0 σ)).run ≠ some (.error e) :=
  RwRead.code.pair_safe env henv io (gs := []) (by decide)
    (.sep Persistent.emp .emp (.sep Persistent.emp .emp .emp))

end RwLockSnapshotPair

end Sync.CaseContracts.V0_17_1.H_6c696e7578

namespace Sync.CaseContracts.V0_16_0.H_6c696e7578

open Sync.Gen.V0_16_0.H_6c696e7578

/-- `writer`'s generated code in the Zig 0.16.0 Linux translation (as `Sync.RwRead.worker`). -/
def RwRead.worker : Counted.Code Tgt rwLock.lock rwLock.unlock 16 56 where
  σ := writerLocals
  cnt s := s.local1
  setCnt s v := { s with local1 := v }
  E := writerExit
  ret := .ret
  mid := .br6
  stop := .br3
  rep := .rep4
  again := writer.again4
  kB i
    | .br6 => Counted.stepOf (fun s v => { s with local1 := v }) .rep4 i
    | e => pure e
  body := writer.loop4
  body_eq _ := by simp only [writer.loop4, Counted.bodyOf, pure_bind]; rfl
  kW
    | .br3 => pure .ret
    | e => pure e
  fin
    | .ret => pure ()
    | _ => throw .panic
  work := writer
  work_eq _ := by simp only [writer, Counted.workOf]; rfl

/-- The generated code of `rwLockRead` and `rwLockSnapshotPair` in the Zig 0.16.0 Linux
translation (as `Sync.RwRead.code`). -/
def RwRead.code : RwReadCode Tgt where
  Lk := rwLock
  hLk := rfl
  μ := Io_RwLock
  zL := {
    state := (0 : BitVec 64)
    mutex := { state := ({ raw := Io_Mutex_State.unlocked } : atomic_Value_Io_Mutex_State) }
    semaphore := {
      mutex := { state := ({ raw := Io_Mutex_State.unlocked } : atomic_Value_Io_Mutex_State) }
      cond := { state := ({ raw := (Zig.Packed.ofBits (0 : BitVec 32) : Io_Condition_State) } :
          atomic_Value_Io_Condition_State), epoch := ({ raw := (0 : BitVec 32) } : atomic_Value_u32) }
      permits := (0 : BitVec 64) } }
  zL_bytes := by decide +kernel
  W := RwRead.worker
  σs := readSharedLocals
  Es := readSharedExit
  sret := .ret
  sfin
    | .ret v => pure v
  readShared := readShared
  readShared_eq _ := by simp only [readShared, RwReadCode.readOf, pure_bind]; rfl
  sw := Tgt.writer
  wOf
    | .writer p => some p
    | _ => none
  dispatch := dispatch
  R := {
    σ := rwLockReadLocals
    init p := { (default : rwLockReadLocals) with sh := p }
    cOf s := s.sh
    E := rwLockReadExit
    ret := .ret
    fin
      | .ret v => pure v
    main := rwLockRead
    main_eq _ := by
      simp only [rwLockRead, Counted.mainOf, RwReadCode.readTailOf, pure_bind]; rfl }
  P := {
    σ := rwLockSnapshotPairLocals
    init p := { (default : rwLockSnapshotPairLocals) with sh := p }
    cOf s := s.sh
    E := rwLockSnapshotPairExit
    ret := .ret
    fin
      | .ret v => pure v
    main := rwLockSnapshotPair
    main_eq _ := by
      simp only [rwLockSnapshotPair, Counted.mainOf, RwReadCode.pairTailOf, pure_bind]; rfl }

namespace RwLockRead

/-- **`rwLockRead` gives 2, 12 or 22 under every schedule** (every oracle `o`, every `fuel`), in
the Zig 0.16.0 Linux translation. -/
theorem rwLockRead_spec (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat}
    {v : Except ErrName (BitVec 32)} {m : Mem} (io : Io)
    (h : (Sched.run env dispatch fuel o (rwLockRead io) (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 2 ∨ v = .ok 12 ∨ v = .ok 22 :=
  RwRead.code.read_spec env henv io (gs := []) (by decide)
    (.sep Persistent.emp .emp (.sep Persistent.emp .emp .emp)) h

/-- **No run of `rwLockRead` gives an error** in the Zig 0.16.0 Linux translation: no data race
on `n`, no deadlock, no panic, under every schedule. -/
theorem rwLockRead_safe (env : Env) (henv : env.spawn = .available) {σ : Placement}
    {fuel : Nat} {o : Nat → Nat} {e : Error} (io : Io) :
    e ≠ .stackOverflow →
      (Sched.run env dispatch fuel o (rwLockRead io) (mem0 σ)).run ≠ some (.error e) :=
  RwRead.code.read_safe env henv io (gs := []) (by decide)
    (.sep Persistent.emp .emp (.sep Persistent.emp .emp .emp))

end RwLockRead

namespace RwLockSnapshotPair

/-- **`rwLockSnapshotPair` gives 0, 11 or 22 under every schedule** (every oracle `o`, every
`fuel`), in the Zig 0.16.0 Linux translation. -/
theorem snapshotPair_spec (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat}
    {v : Except ErrName (BitVec 32)} {m : Mem} (io : Io)
    (h : (Sched.run env dispatch fuel o (rwLockSnapshotPair io) (mem0 σ)).run =
      some (.ok (v, m))) :
    v = .ok 0 ∨ v = .ok 11 ∨ v = .ok 22 :=
  RwRead.code.pair_spec env henv io (gs := []) (by decide)
    (.sep Persistent.emp .emp (.sep Persistent.emp .emp .emp)) h

/-- **No run of `rwLockSnapshotPair` gives an error** in the Zig 0.16.0 Linux translation: no
data race on `n`, no deadlock, no panic, under every schedule. -/
theorem snapshotPair_safe (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat}
    {e : Error} (io : Io) :
    e ≠ .stackOverflow →
      (Sched.run env dispatch fuel o (rwLockSnapshotPair io) (mem0 σ)).run ≠ some (.error e) :=
  RwRead.code.pair_safe env henv io (gs := []) (by decide)
    (.sep Persistent.emp .emp (.sep Persistent.emp .emp .emp))

end RwLockSnapshotPair

end Sync.CaseContracts.V0_16_0.H_6c696e7578

namespace Sync.CaseContracts.V0_16_0.H_64617277696e

open Sync.Gen.V0_16_0.H_64617277696e

/-- `writer`'s generated code in the Zig 0.16.0 Darwin translation (as `Sync.RwRead.worker`). -/
def RwRead.worker : Counted.Code Tgt rwLock.lock rwLock.unlock 16 56 where
  σ := writerLocals
  cnt s := s.local1
  setCnt s v := { s with local1 := v }
  E := writerExit
  ret := .ret
  mid := .br6
  stop := .br3
  rep := .rep4
  again := writer.again4
  kB i
    | .br6 => Counted.stepOf (fun s v => { s with local1 := v }) .rep4 i
    | e => pure e
  body := writer.loop4
  body_eq _ := by simp only [writer.loop4, Counted.bodyOf, pure_bind]; rfl
  kW
    | .br3 => pure .ret
    | e => pure e
  fin
    | .ret => pure ()
    | _ => throw .panic
  work := writer
  work_eq _ := by simp only [writer, Counted.workOf]; rfl

/-- The generated code of `rwLockRead` and `rwLockSnapshotPair` in the Zig 0.16.0 Darwin
translation (as `Sync.RwRead.code`). -/
def RwRead.code : RwReadCode Tgt where
  Lk := rwLock
  hLk := rfl
  μ := Io_RwLock
  zL := {
    state := (0 : BitVec 64)
    mutex := { state := ({ raw := Io_Mutex_State.unlocked } : atomic_Value_Io_Mutex_State) }
    semaphore := {
      mutex := { state := ({ raw := Io_Mutex_State.unlocked } : atomic_Value_Io_Mutex_State) }
      cond := { state := ({ raw := (Zig.Packed.ofBits (0 : BitVec 32) : Io_Condition_State) } :
          atomic_Value_Io_Condition_State), epoch := ({ raw := (0 : BitVec 32) } : atomic_Value_u32) }
      permits := (0 : BitVec 64) } }
  zL_bytes := by decide +kernel
  W := RwRead.worker
  σs := readSharedLocals
  Es := readSharedExit
  sret := .ret
  sfin
    | .ret v => pure v
  readShared := readShared
  readShared_eq _ := by simp only [readShared, RwReadCode.readOf, pure_bind]; rfl
  sw := Tgt.writer
  wOf
    | .writer p => some p
    | _ => none
  dispatch := dispatch
  R := {
    σ := rwLockReadLocals
    init p := { (default : rwLockReadLocals) with sh := p }
    cOf s := s.sh
    E := rwLockReadExit
    ret := .ret
    fin
      | .ret v => pure v
    main := rwLockRead
    main_eq _ := by
      simp only [rwLockRead, Counted.mainOf, RwReadCode.readTailOf, pure_bind]; rfl }
  P := {
    σ := rwLockSnapshotPairLocals
    init p := { (default : rwLockSnapshotPairLocals) with sh := p }
    cOf s := s.sh
    E := rwLockSnapshotPairExit
    ret := .ret
    fin
      | .ret v => pure v
    main := rwLockSnapshotPair
    main_eq _ := by
      simp only [rwLockSnapshotPair, Counted.mainOf, RwReadCode.pairTailOf, pure_bind]; rfl }

namespace RwLockRead

/-- **`rwLockRead` gives 2, 12 or 22 under every schedule** (every oracle `o`, every `fuel`), in
the Zig 0.16.0 Darwin translation. -/
theorem rwLockRead_spec (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat}
    {v : Except ErrName (BitVec 32)} {m : Mem} (io : Io)
    (h : (Sched.run env dispatch fuel o (rwLockRead io) (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 2 ∨ v = .ok 12 ∨ v = .ok 22 :=
  RwRead.code.read_spec env henv io (gs := []) (by decide)
    (.sep Persistent.emp .emp (.sep Persistent.emp .emp .emp)) h

/-- **No run of `rwLockRead` gives an error** in the Zig 0.16.0 Darwin translation: no data race
on `n`, no deadlock, no panic, under every schedule. -/
theorem rwLockRead_safe (env : Env) (henv : env.spawn = .available) {σ : Placement}
    {fuel : Nat} {o : Nat → Nat} {e : Error} (io : Io) :
    e ≠ .stackOverflow →
      (Sched.run env dispatch fuel o (rwLockRead io) (mem0 σ)).run ≠ some (.error e) :=
  RwRead.code.read_safe env henv io (gs := []) (by decide)
    (.sep Persistent.emp .emp (.sep Persistent.emp .emp .emp))

end RwLockRead

namespace RwLockSnapshotPair

/-- **`rwLockSnapshotPair` gives 0, 11 or 22 under every schedule** (every oracle `o`, every
`fuel`), in the Zig 0.16.0 Darwin translation. -/
theorem snapshotPair_spec (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat}
    {v : Except ErrName (BitVec 32)} {m : Mem} (io : Io)
    (h : (Sched.run env dispatch fuel o (rwLockSnapshotPair io) (mem0 σ)).run =
      some (.ok (v, m))) :
    v = .ok 0 ∨ v = .ok 11 ∨ v = .ok 22 :=
  RwRead.code.pair_spec env henv io (gs := []) (by decide)
    (.sep Persistent.emp .emp (.sep Persistent.emp .emp .emp)) h

/-- **No run of `rwLockSnapshotPair` gives an error** in the Zig 0.16.0 Darwin translation: no
data race on `n`, no deadlock, no panic, under every schedule. -/
theorem snapshotPair_safe (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat}
    {e : Error} (io : Io) :
    e ≠ .stackOverflow →
      (Sched.run env dispatch fuel o (rwLockSnapshotPair io) (mem0 σ)).run ≠ some (.error e) :=
  RwRead.code.pair_safe env henv io (gs := []) (by decide)
    (.sep Persistent.emp .emp (.sep Persistent.emp .emp .emp))

end RwLockSnapshotPair

end Sync.CaseContracts.V0_16_0.H_64617277696e
