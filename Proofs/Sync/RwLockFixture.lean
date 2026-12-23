import Proofs.Sync.RwRead.Code
import Proofs.Sync.IoRwLock
import ZigLean.Conc.RunResult

/-!
# `rwLockRead` and `rwLockSnapshotPair` over all schedules

`rwLockRead` and `rwLockSnapshotPair` (examples/sync/sync.zig) spawn a writer, which adds 1 two
times to a counter `n` under the write lock of an `Io.RwLock` (translated from Zig's std code; the
futex under it is the model). `rwLockRead` reads `n` under the read lock while the writer runs
and again after its join: `10 * first + last` is 2, 12 or 22 under every schedule
(`rwLockRead_spec`). `rwLockSnapshotPair` reads `n` two times under one read lock: `10 * first +
second` is 0, 11 or 22 (`snapshotPair_spec`). No schedule gives an error (`rwLockRead_safe`,
`snapshotPair_safe`): no data race on `n`, no deadlock. One schedule of each completes
(`rwLockRead_completes`, `snapshotPair_completes`, computed by the kernel).

The proof is in the full-state concurrent separation logic (`docs/sep-threads.md`) and uses only
the reader/writer lock's contract (`RwLockImpl`). It is stated once, over the programs' code
structure `RwReadCode` (`Proofs/Sync/RwRead/Code.lean`: the walks of `writer`, `readShared` and both
`main`s and the results, for every translation and every implementation of the contract; the
protocol, its start, its thread steps and `main`'s end are `Proofs/Sync/RwRead/`). This file has no
walk: it gives the programs' generated code as an instance (`code`: this translation's names,
its generated exit matches, the lock's start value, its code equations, and its `Io.RwLock` as
`Sync.ioRwLock`), and the theorems are the structure's results at it.
-/

open Zig Zig.Conc Zig.RwRead

namespace Sync.RwRead

/-- `writer`'s generated code is the counted loop (`Counted.Code`) under this translation's
`Io.RwLock` write lock. -/
def worker : Counted.Code Tgt ioRwLock.lock ioRwLock.unlock 16 56 where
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

/-- The generated code of `rwLockRead` and `rwLockSnapshotPair` is the reader/writer lock
clients' (`RwReadCode`). -/
def code : RwReadCode Tgt where
  Lk := ioRwLock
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
  W := worker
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

end Sync.RwRead

/-! ## The results of `rwLockRead` -/

namespace Sync.RwLockRead

open Sync.RwRead (code)

/-- **`rwLockRead` gives 2, 12 or 22 under every schedule** (every oracle `o`, every `fuel`): the
first read sees 0, 1 or 2 increments, the read after the join sees both. -/
theorem rwLockRead_spec (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat}
    {v : Except ErrName (BitVec 32)} {m : Mem} (io : Io)
    (h : (Sched.run env dispatch fuel o (rwLockRead io) (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 2 ∨ v = .ok 12 ∨ v = .ok 22 :=
  code.read_spec env henv io (gs := []) (by decide)
    (.sep Persistent.emp .emp (.sep Persistent.emp .emp .emp)) h

/-- **No run of `rwLockRead` gives an error**: no data race on `n`, no deadlock, no panic, under
every schedule. -/
theorem rwLockRead_safe (env : Env) (henv : env.spawn = .available) {σ : Placement}
    {fuel : Nat} {o : Nat → Nat} {e : Error} (io : Io) :
    e ≠ .stackOverflow →
      (Sched.run env dispatch fuel o (rwLockRead io) (mem0 σ)).run ≠ some (.error e) :=
  code.read_safe env henv io (gs := []) (by decide)
    (.sep Persistent.emp .emp (.sep Persistent.emp .emp .emp))

/-- One schedule completes: under the oracle that always picks option 0, the `Io.RwLock` reader
returns 2 (it reads before the writer) within fuel 1000, from `mem0` with the translation's spawn
policy. The kernel computes the run once the `zig_run` set has unfolded its path
(`docs/proof-tools.md`, concrete runs of programs with loops). -/
theorem rwLockRead_completes :
    ∃ σ, Witness.okVal (Sched.run ⟨.any, .available⟩ dispatch 1000 (fun _ => 0) (rwLockRead ⟨⟩) (mem0 σ)) = some 2 := by
  refine ⟨.fresh, ?_⟩
  iterate 10 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

end Sync.RwLockRead

/-! ## The results of `rwLockSnapshotPair` -/

namespace Sync.RwLockSnapshotPair

open Sync.RwRead (code)

/-- **`rwLockSnapshotPair` gives 0, 11 or 22 under every schedule** (every oracle `o`, every
`fuel`): both loads are under one read lock and read one value, 0, 1 or 2 increments. -/
theorem snapshotPair_spec (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat}
    {v : Except ErrName (BitVec 32)} {m : Mem} (io : Io)
    (h : (Sched.run env dispatch fuel o (rwLockSnapshotPair io) (mem0 σ)).run =
      some (.ok (v, m))) :
    v = .ok 0 ∨ v = .ok 11 ∨ v = .ok 22 :=
  code.pair_spec env henv io (gs := []) (by decide)
    (.sep Persistent.emp .emp (.sep Persistent.emp .emp .emp)) h

/-- **No run of `rwLockSnapshotPair` gives an error**: no data race on `n`, no deadlock, no
panic, under every schedule. -/
theorem snapshotPair_safe (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat}
    {e : Error} (io : Io) :
    e ≠ .stackOverflow →
      (Sched.run env dispatch fuel o (rwLockSnapshotPair io) (mem0 σ)).run ≠ some (.error e) :=
  code.pair_safe env henv io (gs := []) (by decide)
    (.sep Persistent.emp .emp (.sep Persistent.emp .emp .emp))

/-- One schedule completes: under the oracle that always picks option 0, the snapshot-pair reader
returns 0 (both reads before the writer) within fuel 1000, from `mem0` with the translation's
spawn policy. The kernel computes the run once the `zig_run` set has unfolded its path
(`docs/proof-tools.md`, concrete runs of programs with loops). -/
theorem snapshotPair_completes :
    ∃ σ, Witness.okVal (Sched.run ⟨.any, .available⟩ dispatch 1000 (fun _ => 0) (rwLockSnapshotPair ⟨⟩) (mem0 σ)) = some 0 := by
  refine ⟨.fresh, ?_⟩
  iterate 10 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

end Sync.RwLockSnapshotPair
