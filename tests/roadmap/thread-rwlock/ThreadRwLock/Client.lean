import ThreadRwLock.Spec
import Proofs.Sync.RwRead.Try
import Proofs.Sync.SemCounter.Code

/-!
# Clients over `std.Thread.RwLock` and `std.Thread.Semaphore`, over all schedules

The programs `rwLockRead`, `rwLockSnapshotPair` and `semaphoreCounter` of `thread_rwlock.zig` are those of
`examples/sync`, over `std.Thread`'s objects. Their proofs are the clients' proofs over the contracts
(`RwReadCode`, `SemCounterCode`), which hold for every translation and implementation; this file gives
the generated code as instances: a struct with no `io` (`so = 0`), and `Thread.Mutex`'s contended value
(`c = 3`). It has no walk. One text serves the translations of 0.15.2 and 0.14.1, for x86_64-linux and
aarch64-linux.
-/

open Zig Zig.Conc Zig.Os

namespace ThreadRwLock.Client

open ThreadRwLock.Spec

variable [HasEnv]

/-! ## The programs as instances -/

/-- `writer`'s generated code is the counted loop under the `Thread.RwLock`'s write lock. -/
def writerCode : Counted.Code Tgt threadRwLock.lock threadRwLock.unlock 0 40 where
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

/-- The generated code of `rwLockRead` and `rwLockSnapshotPair` is the reader/writer lock clients'. -/
def rwCode : RwRead.RwReadCode Tgt where
  so := 0
  Lk := threadRwLock
  c := 3
  hLk := rfl
  μ := Shared
  zL := {
    l := { impl := {
      state := (0 : BitVec 64)
      mutex := { impl := { state := { raw := (0 : BitVec 32) } } }
      semaphore := {
        mutex := { impl := { state := { raw := (0 : BitVec 32) } } }
        cond := { impl := {
          state := { raw := (0 : BitVec 32) }, epoch := { raw := (0 : BitVec 32) } } }
        permits := (0 : BitVec 64) } } }
    n := (0 : BitVec 32) }
  zL_bytes := by decide +kernel
  W := writerCode
  σs := readSharedLocals
  Es := readSharedExit
  sret := .ret
  sfin
    | .ret v => pure v
  readShared := readShared
  readShared_eq _ := by simp only [readShared, RwRead.RwReadCode.readOf, pure_bind]; rfl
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
    main _ := rwLockRead
    main_eq _ := by
      simp only [rwLockRead, Counted.mainOf, RwRead.RwReadCode.readTailOf, pure_bind]; rfl }
  P := {
    σ := rwLockSnapshotPairLocals
    init p := { (default : rwLockSnapshotPairLocals) with sh := p }
    cOf s := s.sh
    E := rwLockSnapshotPairExit
    ret := .ret
    fin
      | .ret v => pure v
    main _ := rwLockSnapshotPair
    main_eq _ := by
      simp only [rwLockSnapshotPair, Counted.mainOf, RwRead.RwReadCode.pairTailOf, pure_bind]; rfl }

/-- The generated code of `rwLockTryRead` is the client's of `tryLockShared`. -/
def tryCode : RwRead.RwTryCode Tgt where
  toRwReadCode := rwCode
  LT := threadRwLockTryCode
  σt := tryReadLocals
  Et := tryReadExit
  tret := .ret
  tfin
    | .ret v => pure v
    | _ => throw .panic
  tryRead := tryRead
  tryRead_eq _ := by
    simp only [tryRead, RwRead.RwTryCode.tryReadOf, bind_assoc, pure_bind, Norm.ite_bind]; rfl
  T := {
    σ := rwLockTryReadLocals
    init p := { (default : rwLockTryReadLocals) with sh := p }
    cOf s := s.sh
    E := rwLockTryReadExit
    ret := .ret
    fin
      | .ret v => pure v
      | _ => throw .panic
    main _ := rwLockTryRead
    main_eq _ := by
      simp only [rwLockTryRead, Counted.mainOf, RwRead.RwTryCode.tryTailOf, bind_assoc, pure_bind,
        Norm.ite_bind]; rfl }

/-- `semWork`'s generated code is the counted loop between the `Thread.Semaphore`'s `wait` and
`post`. -/
def workCode : Counted.Code Tgt threadSem.wait threadSem.post 0 24 where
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

/-- `semaphoreCounter`'s generated code is the semaphore counter's. -/
def semCode : SemCounter.SemCounterCode Tgt where
  so := 0
  S := threadSem
  c := 3
  hS := rfl
  μ := SemCounter
  zS := {
    s := {
      mutex := { impl := { state := { raw := (0 : BitVec 32) } } }
      cond := { impl := {
        state := { raw := (0 : BitVec 32) }, epoch := { raw := (0 : BitVec 32) } } }
      permits := (1 : BitVec 64) }
    n := (0 : BitVec 32) }
  zS_bytes := by decide +kernel
  W := workCode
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
    main _ := semaphoreCounter
    main_eq _ := by
      simp only [semaphoreCounter, Counted.mainOf, SemCounter.SemCounterCode.tailOf, pure_bind]
      rfl }

/-! ## The results -/

variable (env : Zig.Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat}

include henv

/-- **`rwLockRead` gives 2, 12 or 22 under every schedule** (every oracle `o`, every `fuel`): the first
read sees 0, 1 or 2 of the writer's increments, the read after the join sees both. -/
theorem rwLockRead_spec {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env dispatch fuel o rwLockRead (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 2 ∨ v = .ok 12 ∨ v = .ok 22 :=
  rwCode.read_spec env henv ⟨⟩ (gs := []) (by decide)
    (.sep Persistent.emp .emp (.sep Persistent.emp .emp .emp)) h

/-- **No run of `rwLockRead` gives an error**: no data race on `n`, no deadlock, no panic. -/
theorem rwLockRead_safe {e : Error} (he : e ≠ .stackOverflow) :
    (Sched.run env dispatch fuel o rwLockRead (mem0 σ)).run ≠ some (.error e) :=
  rwCode.read_safe env henv ⟨⟩ (gs := []) (by decide)
    (.sep Persistent.emp .emp (.sep Persistent.emp .emp .emp)) he

/-- **`rwLockSnapshotPair` gives 0, 11 or 22 under every schedule**: both loads under one shared lock
see the same number of increments, for the writer is excluded between them. -/
theorem snapshotPair_spec {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env dispatch fuel o rwLockSnapshotPair (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 0 ∨ v = .ok 11 ∨ v = .ok 22 :=
  rwCode.pair_spec env henv ⟨⟩ (gs := []) (by decide)
    (.sep Persistent.emp .emp (.sep Persistent.emp .emp .emp)) h

/-- **No run of `rwLockSnapshotPair` gives an error.** -/
theorem snapshotPair_safe {e : Error} (he : e ≠ .stackOverflow) :
    (Sched.run env dispatch fuel o rwLockSnapshotPair (mem0 σ)).run ≠ some (.error e) :=
  rwCode.pair_safe env henv ⟨⟩ (gs := []) (by decide)
    (.sep Persistent.emp .emp (.sep Persistent.emp .emp .emp)) he

/-- **`rwLockTryRead` gives 2, 12, 22 or 32 under every schedule**: the first read, under a shared lock
taken by `tryLockShared`, sees 0, 1 or 2 increments or is refused (3); the last read sees both. -/
theorem rwLockTryRead_spec {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env dispatch fuel o rwLockTryRead (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 2 ∨ v = .ok 12 ∨ v = .ok 22 ∨ v = .ok 32 :=
  tryCode.try_spec env henv ⟨⟩ (gs := []) (by decide)
    (.sep Persistent.emp .emp (.sep Persistent.emp .emp .emp)) h

/-- **No run of `rwLockTryRead` gives an error**: a reader let in by `tryLockShared` is in no data race
with the writer. -/
theorem rwLockTryRead_safe {e : Error} (he : e ≠ .stackOverflow) :
    (Sched.run env dispatch fuel o rwLockTryRead (mem0 σ)).run ≠ some (.error e) :=
  tryCode.try_safe env henv ⟨⟩ (gs := []) (by decide)
    (.sep Persistent.emp .emp (.sep Persistent.emp .emp .emp)) he

/-- **`semaphoreCounter` gives 4 under every schedule**: the one permit guards `n`, so no increment is
lost. -/
theorem semaphoreCounter_spec {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env dispatch fuel o semaphoreCounter (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 4 :=
  semCode.run_spec env henv ⟨⟩ (gs := []) (by decide) (.sep Persistent.emp .emp .emp) h

/-- **No run of `semaphoreCounter` gives an error.** -/
theorem semaphoreCounter_safe {e : Error} (he : e ≠ .stackOverflow) :
    (Sched.run env dispatch fuel o semaphoreCounter (mem0 σ)).run ≠ some (.error e) :=
  semCode.run_safe env henv ⟨⟩ (gs := []) (by decide) (.sep Persistent.emp .emp .emp) he

end ThreadRwLock.Client
