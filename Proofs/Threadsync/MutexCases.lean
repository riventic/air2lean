import ZigLean.Witness
import ZigLean.Conc.RunResult
import Proofs.Threadsync.FutexCases
import ZigLean.Sep.Std.ThreadMutex
import Proofs.Shared.MutexCounter.ThreadCode

/-!
# `Thread.Mutex` as a mutex for every enrolled threadsync profile (0.14.1, 0.15.2)

Each Linux instance supplies only its generated names and code equations to `ThreadMutexCode`
(`ZigLean/Sep/Std/ThreadMutex.lean`) and its `Thread.Futex.wake` to `LinuxWakeCode`
(`ZigLean/Sep/Std/ThreadFutex.lean`); the walks of both are shared, and `mutex` is the
resulting `MutexImpl`. The Linux instances are the public one (`Threadsync.ThreadMutex.mutexCode`,
`Proofs/Threadsync/ThreadMutex.lean`) written by `scripts/gen-integrity.py write-instances`, which
fits its generated names (numbered exits and loop helpers) to each case's translation. The Linux
cases differ only in `tryLock` (an `or(1)` on x86_64, a weak `cmpxchg` on aarch64), which the
instance's `tryLock_eq` takes; 0.14.1's `Thread.Futex.wake` clamps with `math.cast`, which
`LinuxWakeCode`'s normal form absorbs. The 0.15.2 macOS case
(`DarwinImpl`, `os_unfair_lock`, premise OSL-01) is an instance of `DarwinMutexCode` (in-use
state `1` over opaque bytes, no caller resource), its own source here.

Each profile instantiates the public mutex counter code, safety and result theorems and
concrete completion witness with its own mutex and generated program.
-/

open Zig Zig.Conc

namespace Threadsync.CaseContracts.V0_15_2.H_64617277696e

open Threadsync.Gen.V0_15_2.H_64617277696e

-- BEGIN case instances source unfairLock
/-- `Thread.Mutex`'s code in this profile (`DarwinImpl` over the OS rows `os_unfair_lock_lock` and
`os_unfair_lock_unlock`, premise OSL-01). -/
def mutexCode : DarwinMutexCode Tgt where
  M := Thread_Mutex
  mutexOf w := { impl := { oul := { _os_unfair_lock_opaque := w } } }
  mutexOf_bytes w := by
    have h : (Enc.encode w).size = 4 := LawfulEnc.size_encode w
    show Enc.fields 4 [(0, Enc.fields 4 [(0, Enc.fields 4 [(0, Enc.encode w)])])] = _
    rw [fields_whole h, fields_whole h, fields_whole h]
  F := { σ := Thread_Mutex_DarwinImpl_lockLocals, E := Thread_Mutex_DarwinImpl_lockExit,
         ret := .ret, fin := fun | .ret => pure () }
  darwinLock := Thread_Mutex_DarwinImpl_lock
  darwinLock_eq _ := by
    simp only [Thread_Mutex_DarwinImpl_lock, ThreadMutexCode.wrapOf, pure_bind]
  FL := { σ := Thread_Mutex_lockLocals, E := Thread_Mutex_lockExit, ret := .ret,
          fin := fun | .ret => pure () }
  lock := Thread_Mutex_lock
  lock_eq _ := by
    simp only [Thread_Mutex_lock, ThreadMutexCode.wrapOf, pure_bind]
  FU := { σ := Thread_Mutex_DarwinImpl_unlockLocals, E := Thread_Mutex_DarwinImpl_unlockExit,
          ret := .ret, fin := fun | .ret => pure () }
  darwinUnlock := Thread_Mutex_DarwinImpl_unlock
  darwinUnlock_eq _ := by
    simp only [Thread_Mutex_DarwinImpl_unlock, ThreadMutexCode.wrapOf, pure_bind]
  FV := { σ := Thread_Mutex_unlockLocals, E := Thread_Mutex_unlockExit, ret := .ret,
          fin := fun | .ret => pure () }
  unlock := Thread_Mutex_unlock
  unlock_eq _ := by
    simp only [Thread_Mutex_unlock, ThreadMutexCode.wrapOf, pure_bind]

/-- This profile's `Thread.Mutex` is a mutex (`MutexImpl`). -/
def mutex : MutexImpl Tgt := mutexCode.impl
-- END case instances

end Threadsync.CaseContracts.V0_15_2.H_64617277696e

namespace Threadsync.CaseContracts.V0_15_2.H_6c696e7578

open Threadsync.Gen.V0_15_2.H_6c696e7578

-- BEGIN case instances from futexMutex
/-- `Thread.Mutex`'s code in this program (`ThreadMutexCode`, Linux `FutexImpl`). `tryLock_eq`
takes the acquire this target's translation has. -/
def mutexCode : ThreadMutexCode Tgt where
  M := Thread_Mutex
  mutexOf w := { impl := { state := { raw := w } } }
  mutexOf_bytes w := by
    have h : (Enc.encode w).size = 4 := LawfulEnc.size_encode w
    show Enc.fields 4 [(0, Enc.fields 4 [(0, Enc.fields 4 [(0, Enc.encode w)])])] = _
    rw [fields_whole h, fields_whole h, fields_whole h]
  dassert := debug_assert
  dassert_true := rfl
  W := Futex.wakeCode
  FW := Futex.waitCode
  σt := Thread_Mutex_FutexImpl_tryLockLocals
  Et := Thread_Mutex_FutexImpl_tryLockExit
  tret := .ret
  tfin
    | .ret v => pure v
    | _ => throw .panic
  tryLock := Thread_Mutex_FutexImpl_tryLock
  tryLock_eq := by
    first
    | exact .inl fun _ => by
        simp only [Thread_Mutex_FutexImpl_tryLock, ThreadMutexCode.tryOrOf, bind_assoc, pure_bind]
        exact rfl
    | exact .inr fun _ => by
        simp only [Thread_Mutex_FutexImpl_tryLock, ThreadMutexCode.tryCasOf, bind_assoc, pure_bind]
        exact rfl
  σs := Thread_Mutex_FutexImpl_lockSlowLocals
  Es := Thread_Mutex_FutexImpl_lockSlowExit
  sret := .ret
  stop := .br15
  rep := .rep16
  again := Thread_Mutex_FutexImpl_lockSlow.again16
  body := Thread_Mutex_FutexImpl_lockSlow.loop16
  body_eq _ := by
    simp only [Thread_Mutex_FutexImpl_lockSlow.loop16, ThreadMutexCode.bodyOf, bind_assoc,
      pure_bind, Norm.ite_bind] <;> rfl
  sk
    | .br15 => pure .ret
    | e => pure e
  sfin
    | .ret => pure ()
    | _ => throw .panic
  lockSlow := Thread_Mutex_FutexImpl_lockSlow
  lockSlow_eq _ := by
    simp only [Thread_Mutex_FutexImpl_lockSlow, ThreadMutexCode.slowOf, bind_assoc, pure_bind,
      Norm.ite_bind]
    exact rfl
  F := { σ := Thread_Mutex_FutexImpl_lockLocals, E := Thread_Mutex_FutexImpl_lockExit, ret := .ret,
         fin := fun | .ret => pure () | _ => throw .panic }
  futexLock := Thread_Mutex_FutexImpl_lock
  futexLock_eq _ := by
    simp only [Thread_Mutex_FutexImpl_lock, ThreadMutexCode.futexLockOf, bind_assoc, pure_bind,
      Norm.ite_bind]
    exact rfl
  FL := { σ := Thread_Mutex_lockLocals, E := Thread_Mutex_lockExit, ret := .ret,
          fin := fun | .ret => pure () }
  lock := Thread_Mutex_lock
  lock_eq _ := by
    simp only [Thread_Mutex_lock, ThreadMutexCode.wrapOf, pure_bind]
  FU := { σ := Thread_Mutex_FutexImpl_unlockLocals, E := Thread_Mutex_FutexImpl_unlockExit,
          ret := .ret, fin := fun | .ret => pure () | _ => throw .panic }
  futexUnlock := Thread_Mutex_FutexImpl_unlock
  futexUnlock_eq _ := by
    simp only [Thread_Mutex_FutexImpl_unlock, ThreadMutexCode.futexUnlockOf, bind_assoc, pure_bind,
      Norm.ite_bind]
    exact rfl
  FV := { σ := Thread_Mutex_unlockLocals, E := Thread_Mutex_unlockExit, ret := .ret,
          fin := fun | .ret => pure () }
  unlock := Thread_Mutex_unlock
  unlock_eq _ := by
    simp only [Thread_Mutex_unlock, ThreadMutexCode.wrapOf, pure_bind]

/-- This program's `Thread.Mutex` is a mutex (`MutexImpl`). -/
def mutex : MutexImpl Tgt := mutexCode.impl
-- END case instances

end Threadsync.CaseContracts.V0_15_2.H_6c696e7578

namespace Threadsync.CaseContracts.V0_15_2.H_6c696e75782d61617263683634

open Threadsync.Gen.V0_15_2.H_6c696e75782d61617263683634

-- BEGIN case instances from futexMutex
/-- `Thread.Mutex`'s code in this program (`ThreadMutexCode`, Linux `FutexImpl`). `tryLock_eq`
takes the acquire this target's translation has. -/
def mutexCode : ThreadMutexCode Tgt where
  M := Thread_Mutex
  mutexOf w := { impl := { state := { raw := w } } }
  mutexOf_bytes w := by
    have h : (Enc.encode w).size = 4 := LawfulEnc.size_encode w
    show Enc.fields 4 [(0, Enc.fields 4 [(0, Enc.fields 4 [(0, Enc.encode w)])])] = _
    rw [fields_whole h, fields_whole h, fields_whole h]
  dassert := debug_assert
  dassert_true := rfl
  W := Futex.wakeCode
  FW := Futex.waitCode
  σt := Thread_Mutex_FutexImpl_tryLockLocals
  Et := Thread_Mutex_FutexImpl_tryLockExit
  tret := .ret
  tfin
    | .ret v => pure v
    | _ => throw .panic
  tryLock := Thread_Mutex_FutexImpl_tryLock
  tryLock_eq := by
    first
    | exact .inl fun _ => by
        simp only [Thread_Mutex_FutexImpl_tryLock, ThreadMutexCode.tryOrOf, bind_assoc, pure_bind]
        exact rfl
    | exact .inr fun _ => by
        simp only [Thread_Mutex_FutexImpl_tryLock, ThreadMutexCode.tryCasOf, bind_assoc, pure_bind]
        exact rfl
  σs := Thread_Mutex_FutexImpl_lockSlowLocals
  Es := Thread_Mutex_FutexImpl_lockSlowExit
  sret := .ret
  stop := .br15
  rep := .rep16
  again := Thread_Mutex_FutexImpl_lockSlow.again16
  body := Thread_Mutex_FutexImpl_lockSlow.loop16
  body_eq _ := by
    simp only [Thread_Mutex_FutexImpl_lockSlow.loop16, ThreadMutexCode.bodyOf, bind_assoc,
      pure_bind, Norm.ite_bind] <;> rfl
  sk
    | .br15 => pure .ret
    | e => pure e
  sfin
    | .ret => pure ()
    | _ => throw .panic
  lockSlow := Thread_Mutex_FutexImpl_lockSlow
  lockSlow_eq _ := by
    simp only [Thread_Mutex_FutexImpl_lockSlow, ThreadMutexCode.slowOf, bind_assoc, pure_bind,
      Norm.ite_bind]
    exact rfl
  F := { σ := Thread_Mutex_FutexImpl_lockLocals, E := Thread_Mutex_FutexImpl_lockExit, ret := .ret,
         fin := fun | .ret => pure () | _ => throw .panic }
  futexLock := Thread_Mutex_FutexImpl_lock
  futexLock_eq _ := by
    simp only [Thread_Mutex_FutexImpl_lock, ThreadMutexCode.futexLockOf, bind_assoc, pure_bind,
      Norm.ite_bind]
    exact rfl
  FL := { σ := Thread_Mutex_lockLocals, E := Thread_Mutex_lockExit, ret := .ret,
          fin := fun | .ret => pure () }
  lock := Thread_Mutex_lock
  lock_eq _ := by
    simp only [Thread_Mutex_lock, ThreadMutexCode.wrapOf, pure_bind]
  FU := { σ := Thread_Mutex_FutexImpl_unlockLocals, E := Thread_Mutex_FutexImpl_unlockExit,
          ret := .ret, fin := fun | .ret => pure () | _ => throw .panic }
  futexUnlock := Thread_Mutex_FutexImpl_unlock
  futexUnlock_eq _ := by
    simp only [Thread_Mutex_FutexImpl_unlock, ThreadMutexCode.futexUnlockOf, bind_assoc, pure_bind,
      Norm.ite_bind]
    exact rfl
  FV := { σ := Thread_Mutex_unlockLocals, E := Thread_Mutex_unlockExit, ret := .ret,
          fin := fun | .ret => pure () }
  unlock := Thread_Mutex_unlock
  unlock_eq _ := by
    simp only [Thread_Mutex_unlock, ThreadMutexCode.wrapOf, pure_bind]

/-- This program's `Thread.Mutex` is a mutex (`MutexImpl`). -/
def mutex : MutexImpl Tgt := mutexCode.impl
-- END case instances

end Threadsync.CaseContracts.V0_15_2.H_6c696e75782d61617263683634

namespace Threadsync.CaseContracts.V0_14_1.H_6c696e7578

open Threadsync.Gen.V0_14_1.H_6c696e7578

-- BEGIN case instances from futexMutex
/-- `Thread.Mutex`'s code in this program (`ThreadMutexCode`, Linux `FutexImpl`). `tryLock_eq`
takes the acquire this target's translation has. -/
def mutexCode : ThreadMutexCode Tgt where
  M := Thread_Mutex
  mutexOf w := { impl := { state := { raw := w } } }
  mutexOf_bytes w := by
    have h : (Enc.encode w).size = 4 := LawfulEnc.size_encode w
    show Enc.fields 4 [(0, Enc.fields 4 [(0, Enc.fields 4 [(0, Enc.encode w)])])] = _
    rw [fields_whole h, fields_whole h, fields_whole h]
  dassert := debug_assert
  dassert_true := rfl
  W := Futex.wakeCode
  FW := Futex.waitCode
  σt := Thread_Mutex_FutexImpl_tryLockLocals
  Et := Thread_Mutex_FutexImpl_tryLockExit
  tret := .ret
  tfin
    | .ret v => pure v
    | _ => throw .panic
  tryLock := Thread_Mutex_FutexImpl_tryLock
  tryLock_eq := by
    first
    | exact .inl fun _ => by
        simp only [Thread_Mutex_FutexImpl_tryLock, ThreadMutexCode.tryOrOf, bind_assoc, pure_bind]
        exact rfl
    | exact .inr fun _ => by
        simp only [Thread_Mutex_FutexImpl_tryLock, ThreadMutexCode.tryCasOf, bind_assoc, pure_bind]
        exact rfl
  σs := Thread_Mutex_FutexImpl_lockSlowLocals
  Es := Thread_Mutex_FutexImpl_lockSlowExit
  sret := .ret
  stop := .br15
  rep := .rep16
  again := Thread_Mutex_FutexImpl_lockSlow.again16
  body := Thread_Mutex_FutexImpl_lockSlow.loop16
  body_eq _ := by
    simp only [Thread_Mutex_FutexImpl_lockSlow.loop16, ThreadMutexCode.bodyOf, bind_assoc,
      pure_bind, Norm.ite_bind] <;> rfl
  sk
    | .br15 => pure .ret
    | e => pure e
  sfin
    | .ret => pure ()
    | _ => throw .panic
  lockSlow := Thread_Mutex_FutexImpl_lockSlow
  lockSlow_eq _ := by
    simp only [Thread_Mutex_FutexImpl_lockSlow, ThreadMutexCode.slowOf, bind_assoc, pure_bind,
      Norm.ite_bind]
    exact rfl
  F := { σ := Thread_Mutex_FutexImpl_lockLocals, E := Thread_Mutex_FutexImpl_lockExit, ret := .ret,
         fin := fun | .ret => pure () | _ => throw .panic }
  futexLock := Thread_Mutex_FutexImpl_lock
  futexLock_eq _ := by
    simp only [Thread_Mutex_FutexImpl_lock, ThreadMutexCode.futexLockOf, bind_assoc, pure_bind,
      Norm.ite_bind]
    exact rfl
  FL := { σ := Thread_Mutex_lockLocals, E := Thread_Mutex_lockExit, ret := .ret,
          fin := fun | .ret => pure () }
  lock := Thread_Mutex_lock
  lock_eq _ := by
    simp only [Thread_Mutex_lock, ThreadMutexCode.wrapOf, pure_bind]
  FU := { σ := Thread_Mutex_FutexImpl_unlockLocals, E := Thread_Mutex_FutexImpl_unlockExit,
          ret := .ret, fin := fun | .ret => pure () | _ => throw .panic }
  futexUnlock := Thread_Mutex_FutexImpl_unlock
  futexUnlock_eq _ := by
    simp only [Thread_Mutex_FutexImpl_unlock, ThreadMutexCode.futexUnlockOf, bind_assoc, pure_bind,
      Norm.ite_bind]
    exact rfl
  FV := { σ := Thread_Mutex_unlockLocals, E := Thread_Mutex_unlockExit, ret := .ret,
          fin := fun | .ret => pure () }
  unlock := Thread_Mutex_unlock
  unlock_eq _ := by
    simp only [Thread_Mutex_unlock, ThreadMutexCode.wrapOf, pure_bind]

/-- This program's `Thread.Mutex` is a mutex (`MutexImpl`). -/
def mutex : MutexImpl Tgt := mutexCode.impl
-- END case instances

end Threadsync.CaseContracts.V0_14_1.H_6c696e7578

namespace Threadsync.CaseContracts.V0_14_1.H_6c696e75782d61617263683634

open Threadsync.Gen.V0_14_1.H_6c696e75782d61617263683634

-- BEGIN case instances from futexMutex
/-- `Thread.Mutex`'s code in this program (`ThreadMutexCode`, Linux `FutexImpl`). `tryLock_eq`
takes the acquire this target's translation has. -/
def mutexCode : ThreadMutexCode Tgt where
  M := Thread_Mutex
  mutexOf w := { impl := { state := { raw := w } } }
  mutexOf_bytes w := by
    have h : (Enc.encode w).size = 4 := LawfulEnc.size_encode w
    show Enc.fields 4 [(0, Enc.fields 4 [(0, Enc.fields 4 [(0, Enc.encode w)])])] = _
    rw [fields_whole h, fields_whole h, fields_whole h]
  dassert := debug_assert
  dassert_true := rfl
  W := Futex.wakeCode
  FW := Futex.waitCode
  σt := Thread_Mutex_FutexImpl_tryLockLocals
  Et := Thread_Mutex_FutexImpl_tryLockExit
  tret := .ret
  tfin
    | .ret v => pure v
    | _ => throw .panic
  tryLock := Thread_Mutex_FutexImpl_tryLock
  tryLock_eq := by
    first
    | exact .inl fun _ => by
        simp only [Thread_Mutex_FutexImpl_tryLock, ThreadMutexCode.tryOrOf, bind_assoc, pure_bind]
        exact rfl
    | exact .inr fun _ => by
        simp only [Thread_Mutex_FutexImpl_tryLock, ThreadMutexCode.tryCasOf, bind_assoc, pure_bind]
        exact rfl
  σs := Thread_Mutex_FutexImpl_lockSlowLocals
  Es := Thread_Mutex_FutexImpl_lockSlowExit
  sret := .ret
  stop := .br15
  rep := .rep16
  again := Thread_Mutex_FutexImpl_lockSlow.again16
  body := Thread_Mutex_FutexImpl_lockSlow.loop16
  body_eq _ := by
    simp only [Thread_Mutex_FutexImpl_lockSlow.loop16, ThreadMutexCode.bodyOf, bind_assoc,
      pure_bind, Norm.ite_bind] <;> rfl
  sk
    | .br15 => pure .ret
    | e => pure e
  sfin
    | .ret => pure ()
    | _ => throw .panic
  lockSlow := Thread_Mutex_FutexImpl_lockSlow
  lockSlow_eq _ := by
    simp only [Thread_Mutex_FutexImpl_lockSlow, ThreadMutexCode.slowOf, bind_assoc, pure_bind,
      Norm.ite_bind]
    exact rfl
  F := { σ := Thread_Mutex_FutexImpl_lockLocals, E := Thread_Mutex_FutexImpl_lockExit, ret := .ret,
         fin := fun | .ret => pure () | _ => throw .panic }
  futexLock := Thread_Mutex_FutexImpl_lock
  futexLock_eq _ := by
    simp only [Thread_Mutex_FutexImpl_lock, ThreadMutexCode.futexLockOf, bind_assoc, pure_bind,
      Norm.ite_bind]
    exact rfl
  FL := { σ := Thread_Mutex_lockLocals, E := Thread_Mutex_lockExit, ret := .ret,
          fin := fun | .ret => pure () }
  lock := Thread_Mutex_lock
  lock_eq _ := by
    simp only [Thread_Mutex_lock, ThreadMutexCode.wrapOf, pure_bind]
  FU := { σ := Thread_Mutex_FutexImpl_unlockLocals, E := Thread_Mutex_FutexImpl_unlockExit,
          ret := .ret, fin := fun | .ret => pure () | _ => throw .panic }
  futexUnlock := Thread_Mutex_FutexImpl_unlock
  futexUnlock_eq _ := by
    simp only [Thread_Mutex_FutexImpl_unlock, ThreadMutexCode.futexUnlockOf, bind_assoc, pure_bind,
      Norm.ite_bind]
    exact rfl
  FV := { σ := Thread_Mutex_unlockLocals, E := Thread_Mutex_unlockExit, ret := .ret,
          fin := fun | .ret => pure () }
  unlock := Thread_Mutex_unlock
  unlock_eq _ := by
    simp only [Thread_Mutex_unlock, ThreadMutexCode.wrapOf, pure_bind]

/-- This program's `Thread.Mutex` is a mutex (`MutexImpl`). -/
def mutex : MutexImpl Tgt := mutexCode.impl
-- END case instances

end Threadsync.CaseContracts.V0_14_1.H_6c696e75782d61617263683634

namespace Threadsync.CaseContracts.V0_14_1.H_6c696e7578.MutexCounter

open Threadsync.Gen.V0_14_1.H_6c696e7578
open Zig.MutexCounter

-- BEGIN case instances from counter

/-! The code equations, stated before the instance (as `Proofs/Threadsync/Handoff.lean` does):
`dispatch`'s with `work` abstracted, `work`'s and `main`'s with their matches as the named
`kW`/`finW` and `finM`. -/

theorem dispatch_work (p : Ptr) : dispatch (Tgt.work p) = (fun _ => ()) <$> work p :=
  (fun x => (rfl : discard x = (fun _ => ()) <$> x)) (work p)

/-- `work`'s match after its loop: at the loop's end, the return. -/
def kW : workExit → CM Tgt workLocals workExit
  | .br3 => pure .ret
  | e => pure e

/-- `work`'s match on its exit. -/
def finW : workExit → ConcM Tgt Unit
  | .ret => pure ()
  | _ => throw .panic

/-- `mutexCounter`'s match on its exit. -/
def finM : mutexCounterExit → ConcM Tgt (Except ErrName (BitVec 32))
  | .ret v => pure v

theorem body_eq (p : Ptr) : work.loop4 p = ThreadMutexCounterCode.bodyOf mutex.lock
    mutex.unlock (fun s => s.local1) (fun s v => { s with local1 := v }) .rep4 .br3 p := by
  simp only [work.loop4, ThreadMutexCounterCode.bodyOf, bind_assoc, pure_bind, Norm.ite_bind]
  rfl

theorem work_eq (p : Ptr) : work p = ThreadMutexCounterCode.workFn
    (fun s v => { s with local1 := v }) work.loop4 work.again4 kW finW p := by
  simp only [work, ThreadMutexCounterCode.workFn]
  rfl

theorem mutexCounter_eq : mutexCounter = ThreadMutexCounterCode.mainOf Tgt.work
    ({ m := mutexCode.mutexOf 0, n := 0 } : Counter) work (fun c => c.n) mutexCounterExit.ret finM
    (fun p => { (default : mutexCounterLocals) with c := p }) (fun s => s.c) := by
  simp only [mutexCounter, ThreadMutexCounterCode.mainOf, pure_bind]
  rfl

/-- `mutexCounter`'s generated code is the `std.Thread` `mutexCounter`'s
(`ThreadMutexCounterCode`). -/
def code : ThreadMutexCounterCode Tgt where
  M := mutex
  c_ok := by decide
  μC := Counter
  zC := { m := mutexCode.mutexOf 0, n := 0 }
  zC_bytes := by decide +kernel
  nOf c := c.n
  size_eq := rfl
  -- the `Counter`'s decode from its fields' (`Enc.record_decodeAt_of_reads`): the mutex's word
  -- inside its three one-field structs, then the counter
  decode _ hw hn := ⟨_, Enc.record_decodeAt_of_reads
    (.cons ((Enc.decodeAt_extract rfl (by decide)).trans
      (Enc.record_decodeAt_last rfl (by decide) (Enc.record_decodeAt_last rfl (by decide)
        (Enc.record_decodeAt_last rfl (by decide) (Enc.decodeAt_int (by decide) hw)))))
    (.last ((Enc.decodeAt_extract rfl (by decide)).trans (Enc.decodeAt_int (by decide) hn)))), rfl⟩
  sw := Tgt.work
  workOf
    | .work p => some p
    | _ => none
  σw := workLocals
  get1 s := s.local1
  set1 s v := { s with local1 := v }
  Ew := workExit
  rep := .rep4
  stop := .br3
  wret := .ret
  again := work.again4
  body := work.loop4
  body_eq := body_eq
  kw := kW
  wfin := finW
  work := work
  work_eq := work_eq
  dispatch := dispatch
  dispatch_eq tgt p h := by cases tgt <;> cases h; exact dispatch_work _
  σ := mutexCounterLocals
  init p := { (default : mutexCounterLocals) with c := p }
  bOf s := s.c
  E := mutexCounterExit
  ret := .ret
  fin := finM
  main := mutexCounter
  main_eq := mutexCounter_eq

/-! ## The results -/

/-- **`threadsync.mutexCounter` gives 4 under every schedule** (every oracle `o`, every `fuel`). -/
theorem mutexCounter_spec (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env dispatch fuel o mutexCounter (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 4 :=
  code.run_spec env henv (gs := []) (by decide) .emp h

/-- **No run of `threadsync.mutexCounter` gives an error**: no data race on the counter, no deadlock
at the futex, no panic, under every schedule. -/
theorem mutexCounter_safe (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {e : Error} :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o mutexCounter (mem0 σ)).run ≠ some (.error e) :=
  code.run_safe env henv (gs := []) (by decide) .emp

/-- One schedule completes: under the oracle that always picks option 0, the `std.Thread.Mutex` counter returns 4 within
fuel 1000, from `mem0` with the translation's spawn policy. The kernel computes the run once the
loops on its path are unfolded by their defining equation (`docs/proof-tools.md`, concrete runs of
programs with loops). -/
theorem mutexCounter_completes :
    ∃ σ, Witness.okVal (Sched.run ⟨.any, .available⟩ dispatch 1000 (fun _ => 0) mutexCounter (mem0 σ)) = some 4 := by
  refine ⟨.fresh, ?_⟩
  iterate 8 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

-- END case instances

end Threadsync.CaseContracts.V0_14_1.H_6c696e7578.MutexCounter

namespace Threadsync.CaseContracts.V0_14_1.H_6c696e75782d61617263683634.MutexCounter

open Threadsync.Gen.V0_14_1.H_6c696e75782d61617263683634
open Zig.MutexCounter

-- BEGIN case instances from counter

/-! The code equations, stated before the instance (as `Proofs/Threadsync/Handoff.lean` does):
`dispatch`'s with `work` abstracted, `work`'s and `main`'s with their matches as the named
`kW`/`finW` and `finM`. -/

theorem dispatch_work (p : Ptr) : dispatch (Tgt.work p) = (fun _ => ()) <$> work p :=
  (fun x => (rfl : discard x = (fun _ => ()) <$> x)) (work p)

/-- `work`'s match after its loop: at the loop's end, the return. -/
def kW : workExit → CM Tgt workLocals workExit
  | .br3 => pure .ret
  | e => pure e

/-- `work`'s match on its exit. -/
def finW : workExit → ConcM Tgt Unit
  | .ret => pure ()
  | _ => throw .panic

/-- `mutexCounter`'s match on its exit. -/
def finM : mutexCounterExit → ConcM Tgt (Except ErrName (BitVec 32))
  | .ret v => pure v

theorem body_eq (p : Ptr) : work.loop4 p = ThreadMutexCounterCode.bodyOf mutex.lock
    mutex.unlock (fun s => s.local1) (fun s v => { s with local1 := v }) .rep4 .br3 p := by
  simp only [work.loop4, ThreadMutexCounterCode.bodyOf, bind_assoc, pure_bind, Norm.ite_bind]
  rfl

theorem work_eq (p : Ptr) : work p = ThreadMutexCounterCode.workFn
    (fun s v => { s with local1 := v }) work.loop4 work.again4 kW finW p := by
  simp only [work, ThreadMutexCounterCode.workFn]
  rfl

theorem mutexCounter_eq : mutexCounter = ThreadMutexCounterCode.mainOf Tgt.work
    ({ m := mutexCode.mutexOf 0, n := 0 } : Counter) work (fun c => c.n) mutexCounterExit.ret finM
    (fun p => { (default : mutexCounterLocals) with c := p }) (fun s => s.c) := by
  simp only [mutexCounter, ThreadMutexCounterCode.mainOf, pure_bind]
  rfl

/-- `mutexCounter`'s generated code is the `std.Thread` `mutexCounter`'s
(`ThreadMutexCounterCode`). -/
def code : ThreadMutexCounterCode Tgt where
  M := mutex
  c_ok := by decide
  μC := Counter
  zC := { m := mutexCode.mutexOf 0, n := 0 }
  zC_bytes := by decide +kernel
  nOf c := c.n
  size_eq := rfl
  -- the `Counter`'s decode from its fields' (`Enc.record_decodeAt_of_reads`): the mutex's word
  -- inside its three one-field structs, then the counter
  decode _ hw hn := ⟨_, Enc.record_decodeAt_of_reads
    (.cons ((Enc.decodeAt_extract rfl (by decide)).trans
      (Enc.record_decodeAt_last rfl (by decide) (Enc.record_decodeAt_last rfl (by decide)
        (Enc.record_decodeAt_last rfl (by decide) (Enc.decodeAt_int (by decide) hw)))))
    (.last ((Enc.decodeAt_extract rfl (by decide)).trans (Enc.decodeAt_int (by decide) hn)))), rfl⟩
  sw := Tgt.work
  workOf
    | .work p => some p
    | _ => none
  σw := workLocals
  get1 s := s.local1
  set1 s v := { s with local1 := v }
  Ew := workExit
  rep := .rep4
  stop := .br3
  wret := .ret
  again := work.again4
  body := work.loop4
  body_eq := body_eq
  kw := kW
  wfin := finW
  work := work
  work_eq := work_eq
  dispatch := dispatch
  dispatch_eq tgt p h := by cases tgt <;> cases h; exact dispatch_work _
  σ := mutexCounterLocals
  init p := { (default : mutexCounterLocals) with c := p }
  bOf s := s.c
  E := mutexCounterExit
  ret := .ret
  fin := finM
  main := mutexCounter
  main_eq := mutexCounter_eq

/-! ## The results -/

/-- **`threadsync.mutexCounter` gives 4 under every schedule** (every oracle `o`, every `fuel`). -/
theorem mutexCounter_spec (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env dispatch fuel o mutexCounter (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 4 :=
  code.run_spec env henv (gs := []) (by decide) .emp h

/-- **No run of `threadsync.mutexCounter` gives an error**: no data race on the counter, no deadlock
at the futex, no panic, under every schedule. -/
theorem mutexCounter_safe (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {e : Error} :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o mutexCounter (mem0 σ)).run ≠ some (.error e) :=
  code.run_safe env henv (gs := []) (by decide) .emp

/-- One schedule completes: under the oracle that always picks option 0, the `std.Thread.Mutex` counter returns 4 within
fuel 1000, from `mem0` with the translation's spawn policy. The kernel computes the run once the
loops on its path are unfolded by their defining equation (`docs/proof-tools.md`, concrete runs of
programs with loops). -/
theorem mutexCounter_completes :
    ∃ σ, Witness.okVal (Sched.run ⟨.any, .available⟩ dispatch 1000 (fun _ => 0) mutexCounter (mem0 σ)) = some 4 := by
  refine ⟨.fresh, ?_⟩
  iterate 8 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

-- END case instances

end Threadsync.CaseContracts.V0_14_1.H_6c696e75782d61617263683634.MutexCounter

namespace Threadsync.CaseContracts.V0_15_2.H_6c696e7578.MutexCounter

open Threadsync.Gen.V0_15_2.H_6c696e7578
open Zig.MutexCounter

-- BEGIN case instances from counter

/-! The code equations, stated before the instance (as `Proofs/Threadsync/Handoff.lean` does):
`dispatch`'s with `work` abstracted, `work`'s and `main`'s with their matches as the named
`kW`/`finW` and `finM`. -/

theorem dispatch_work (p : Ptr) : dispatch (Tgt.work p) = (fun _ => ()) <$> work p :=
  (fun x => (rfl : discard x = (fun _ => ()) <$> x)) (work p)

/-- `work`'s match after its loop: at the loop's end, the return. -/
def kW : workExit → CM Tgt workLocals workExit
  | .br3 => pure .ret
  | e => pure e

/-- `work`'s match on its exit. -/
def finW : workExit → ConcM Tgt Unit
  | .ret => pure ()
  | _ => throw .panic

/-- `mutexCounter`'s match on its exit. -/
def finM : mutexCounterExit → ConcM Tgt (Except ErrName (BitVec 32))
  | .ret v => pure v

theorem body_eq (p : Ptr) : work.loop4 p = ThreadMutexCounterCode.bodyOf mutex.lock
    mutex.unlock (fun s => s.local1) (fun s v => { s with local1 := v }) .rep4 .br3 p := by
  simp only [work.loop4, ThreadMutexCounterCode.bodyOf, bind_assoc, pure_bind, Norm.ite_bind]
  rfl

theorem work_eq (p : Ptr) : work p = ThreadMutexCounterCode.workFn
    (fun s v => { s with local1 := v }) work.loop4 work.again4 kW finW p := by
  simp only [work, ThreadMutexCounterCode.workFn]
  rfl

theorem mutexCounter_eq : mutexCounter = ThreadMutexCounterCode.mainOf Tgt.work
    ({ m := mutexCode.mutexOf 0, n := 0 } : Counter) work (fun c => c.n) mutexCounterExit.ret finM
    (fun p => { (default : mutexCounterLocals) with c := p }) (fun s => s.c) := by
  simp only [mutexCounter, ThreadMutexCounterCode.mainOf, pure_bind]
  rfl

/-- `mutexCounter`'s generated code is the `std.Thread` `mutexCounter`'s
(`ThreadMutexCounterCode`). -/
def code : ThreadMutexCounterCode Tgt where
  M := mutex
  c_ok := by decide
  μC := Counter
  zC := { m := mutexCode.mutexOf 0, n := 0 }
  zC_bytes := by decide +kernel
  nOf c := c.n
  size_eq := rfl
  -- the `Counter`'s decode from its fields' (`Enc.record_decodeAt_of_reads`): the mutex's word
  -- inside its three one-field structs, then the counter
  decode _ hw hn := ⟨_, Enc.record_decodeAt_of_reads
    (.cons ((Enc.decodeAt_extract rfl (by decide)).trans
      (Enc.record_decodeAt_last rfl (by decide) (Enc.record_decodeAt_last rfl (by decide)
        (Enc.record_decodeAt_last rfl (by decide) (Enc.decodeAt_int (by decide) hw)))))
    (.last ((Enc.decodeAt_extract rfl (by decide)).trans (Enc.decodeAt_int (by decide) hn)))), rfl⟩
  sw := Tgt.work
  workOf
    | .work p => some p
    | _ => none
  σw := workLocals
  get1 s := s.local1
  set1 s v := { s with local1 := v }
  Ew := workExit
  rep := .rep4
  stop := .br3
  wret := .ret
  again := work.again4
  body := work.loop4
  body_eq := body_eq
  kw := kW
  wfin := finW
  work := work
  work_eq := work_eq
  dispatch := dispatch
  dispatch_eq tgt p h := by cases tgt <;> cases h; exact dispatch_work _
  σ := mutexCounterLocals
  init p := { (default : mutexCounterLocals) with c := p }
  bOf s := s.c
  E := mutexCounterExit
  ret := .ret
  fin := finM
  main := mutexCounter
  main_eq := mutexCounter_eq

/-! ## The results -/

/-- **`threadsync.mutexCounter` gives 4 under every schedule** (every oracle `o`, every `fuel`). -/
theorem mutexCounter_spec (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env dispatch fuel o mutexCounter (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 4 :=
  code.run_spec env henv (gs := []) (by decide) .emp h

/-- **No run of `threadsync.mutexCounter` gives an error**: no data race on the counter, no deadlock
at the futex, no panic, under every schedule. -/
theorem mutexCounter_safe (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {e : Error} :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o mutexCounter (mem0 σ)).run ≠ some (.error e) :=
  code.run_safe env henv (gs := []) (by decide) .emp

/-- One schedule completes: under the oracle that always picks option 0, the `std.Thread.Mutex` counter returns 4 within
fuel 1000, from `mem0` with the translation's spawn policy. The kernel computes the run once the
loops on its path are unfolded by their defining equation (`docs/proof-tools.md`, concrete runs of
programs with loops). -/
theorem mutexCounter_completes :
    ∃ σ, Witness.okVal (Sched.run ⟨.any, .available⟩ dispatch 1000 (fun _ => 0) mutexCounter (mem0 σ)) = some 4 := by
  refine ⟨.fresh, ?_⟩
  iterate 8 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

-- END case instances

end Threadsync.CaseContracts.V0_15_2.H_6c696e7578.MutexCounter

namespace Threadsync.CaseContracts.V0_15_2.H_6c696e75782d61617263683634.MutexCounter

open Threadsync.Gen.V0_15_2.H_6c696e75782d61617263683634
open Zig.MutexCounter

-- BEGIN case instances from counter

/-! The code equations, stated before the instance (as `Proofs/Threadsync/Handoff.lean` does):
`dispatch`'s with `work` abstracted, `work`'s and `main`'s with their matches as the named
`kW`/`finW` and `finM`. -/

theorem dispatch_work (p : Ptr) : dispatch (Tgt.work p) = (fun _ => ()) <$> work p :=
  (fun x => (rfl : discard x = (fun _ => ()) <$> x)) (work p)

/-- `work`'s match after its loop: at the loop's end, the return. -/
def kW : workExit → CM Tgt workLocals workExit
  | .br3 => pure .ret
  | e => pure e

/-- `work`'s match on its exit. -/
def finW : workExit → ConcM Tgt Unit
  | .ret => pure ()
  | _ => throw .panic

/-- `mutexCounter`'s match on its exit. -/
def finM : mutexCounterExit → ConcM Tgt (Except ErrName (BitVec 32))
  | .ret v => pure v

theorem body_eq (p : Ptr) : work.loop4 p = ThreadMutexCounterCode.bodyOf mutex.lock
    mutex.unlock (fun s => s.local1) (fun s v => { s with local1 := v }) .rep4 .br3 p := by
  simp only [work.loop4, ThreadMutexCounterCode.bodyOf, bind_assoc, pure_bind, Norm.ite_bind]
  rfl

theorem work_eq (p : Ptr) : work p = ThreadMutexCounterCode.workFn
    (fun s v => { s with local1 := v }) work.loop4 work.again4 kW finW p := by
  simp only [work, ThreadMutexCounterCode.workFn]
  rfl

theorem mutexCounter_eq : mutexCounter = ThreadMutexCounterCode.mainOf Tgt.work
    ({ m := mutexCode.mutexOf 0, n := 0 } : Counter) work (fun c => c.n) mutexCounterExit.ret finM
    (fun p => { (default : mutexCounterLocals) with c := p }) (fun s => s.c) := by
  simp only [mutexCounter, ThreadMutexCounterCode.mainOf, pure_bind]
  rfl

/-- `mutexCounter`'s generated code is the `std.Thread` `mutexCounter`'s
(`ThreadMutexCounterCode`). -/
def code : ThreadMutexCounterCode Tgt where
  M := mutex
  c_ok := by decide
  μC := Counter
  zC := { m := mutexCode.mutexOf 0, n := 0 }
  zC_bytes := by decide +kernel
  nOf c := c.n
  size_eq := rfl
  -- the `Counter`'s decode from its fields' (`Enc.record_decodeAt_of_reads`): the mutex's word
  -- inside its three one-field structs, then the counter
  decode _ hw hn := ⟨_, Enc.record_decodeAt_of_reads
    (.cons ((Enc.decodeAt_extract rfl (by decide)).trans
      (Enc.record_decodeAt_last rfl (by decide) (Enc.record_decodeAt_last rfl (by decide)
        (Enc.record_decodeAt_last rfl (by decide) (Enc.decodeAt_int (by decide) hw)))))
    (.last ((Enc.decodeAt_extract rfl (by decide)).trans (Enc.decodeAt_int (by decide) hn)))), rfl⟩
  sw := Tgt.work
  workOf
    | .work p => some p
    | _ => none
  σw := workLocals
  get1 s := s.local1
  set1 s v := { s with local1 := v }
  Ew := workExit
  rep := .rep4
  stop := .br3
  wret := .ret
  again := work.again4
  body := work.loop4
  body_eq := body_eq
  kw := kW
  wfin := finW
  work := work
  work_eq := work_eq
  dispatch := dispatch
  dispatch_eq tgt p h := by cases tgt <;> cases h; exact dispatch_work _
  σ := mutexCounterLocals
  init p := { (default : mutexCounterLocals) with c := p }
  bOf s := s.c
  E := mutexCounterExit
  ret := .ret
  fin := finM
  main := mutexCounter
  main_eq := mutexCounter_eq

/-! ## The results -/

/-- **`threadsync.mutexCounter` gives 4 under every schedule** (every oracle `o`, every `fuel`). -/
theorem mutexCounter_spec (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env dispatch fuel o mutexCounter (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 4 :=
  code.run_spec env henv (gs := []) (by decide) .emp h

/-- **No run of `threadsync.mutexCounter` gives an error**: no data race on the counter, no deadlock
at the futex, no panic, under every schedule. -/
theorem mutexCounter_safe (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {e : Error} :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o mutexCounter (mem0 σ)).run ≠ some (.error e) :=
  code.run_safe env henv (gs := []) (by decide) .emp

/-- One schedule completes: under the oracle that always picks option 0, the `std.Thread.Mutex` counter returns 4 within
fuel 1000, from `mem0` with the translation's spawn policy. The kernel computes the run once the
loops on its path are unfolded by their defining equation (`docs/proof-tools.md`, concrete runs of
programs with loops). -/
theorem mutexCounter_completes :
    ∃ σ, Witness.okVal (Sched.run ⟨.any, .available⟩ dispatch 1000 (fun _ => 0) mutexCounter (mem0 σ)) = some 4 := by
  refine ⟨.fresh, ?_⟩
  iterate 8 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

-- END case instances

end Threadsync.CaseContracts.V0_15_2.H_6c696e75782d61617263683634.MutexCounter

namespace Threadsync.CaseContracts.V0_15_2.H_64617277696e.MutexCounter

open Threadsync.Gen.V0_15_2.H_64617277696e
open Zig.MutexCounter

-- BEGIN case instances from counter

/-! The code equations, stated before the instance (as `Proofs/Threadsync/Handoff.lean` does):
`dispatch`'s with `work` abstracted, `work`'s and `main`'s with their matches as the named
`kW`/`finW` and `finM`. -/

theorem dispatch_work (p : Ptr) : dispatch (Tgt.work p) = (fun _ => ()) <$> work p :=
  (fun x => (rfl : discard x = (fun _ => ()) <$> x)) (work p)

/-- `work`'s match after its loop: at the loop's end, the return. -/
def kW : workExit → CM Tgt workLocals workExit
  | .br3 => pure .ret
  | e => pure e

/-- `work`'s match on its exit. -/
def finW : workExit → ConcM Tgt Unit
  | .ret => pure ()
  | _ => throw .panic

/-- `mutexCounter`'s match on its exit. -/
def finM : mutexCounterExit → ConcM Tgt (Except ErrName (BitVec 32))
  | .ret v => pure v

theorem body_eq (p : Ptr) : work.loop4 p = ThreadMutexCounterCode.bodyOf mutex.lock
    mutex.unlock (fun s => s.local1) (fun s v => { s with local1 := v }) .rep4 .br3 p := by
  simp only [work.loop4, ThreadMutexCounterCode.bodyOf, bind_assoc, pure_bind, Norm.ite_bind]
  rfl

theorem work_eq (p : Ptr) : work p = ThreadMutexCounterCode.workFn
    (fun s v => { s with local1 := v }) work.loop4 work.again4 kW finW p := by
  simp only [work, ThreadMutexCounterCode.workFn]
  rfl

theorem mutexCounter_eq : mutexCounter = ThreadMutexCounterCode.mainOf Tgt.work
    ({ m := mutexCode.mutexOf 0, n := 0 } : Counter) work (fun c => c.n) mutexCounterExit.ret finM
    (fun p => { (default : mutexCounterLocals) with c := p }) (fun s => s.c) := by
  simp only [mutexCounter, ThreadMutexCounterCode.mainOf, pure_bind]
  rfl

/-- `mutexCounter`'s generated code is the `std.Thread` `mutexCounter`'s
(`ThreadMutexCounterCode`). -/
def code : ThreadMutexCounterCode Tgt where
  M := mutex
  c_ok := by decide
  μC := Counter
  zC := { m := mutexCode.mutexOf 0, n := 0 }
  zC_bytes := by decide +kernel
  nOf c := c.n
  size_eq := rfl
  -- the `Counter`'s decode from its fields' (`Enc.record_decodeAt_of_reads`): the mutex's word
  -- inside its three one-field structs, then the counter
  decode _ hw hn := ⟨_, Enc.record_decodeAt_of_reads
    (.cons ((Enc.decodeAt_extract rfl (by decide)).trans
      (Enc.record_decodeAt_last rfl (by decide) (Enc.record_decodeAt_last rfl (by decide)
        (Enc.record_decodeAt_last rfl (by decide) (Enc.decodeAt_int (by decide) hw)))))
    (.last ((Enc.decodeAt_extract rfl (by decide)).trans (Enc.decodeAt_int (by decide) hn)))), rfl⟩
  sw := Tgt.work
  workOf
    | .work p => some p
    | _ => none
  σw := workLocals
  get1 s := s.local1
  set1 s v := { s with local1 := v }
  Ew := workExit
  rep := .rep4
  stop := .br3
  wret := .ret
  again := work.again4
  body := work.loop4
  body_eq := body_eq
  kw := kW
  wfin := finW
  work := work
  work_eq := work_eq
  dispatch := dispatch
  dispatch_eq tgt p h := by cases tgt <;> cases h; exact dispatch_work _
  σ := mutexCounterLocals
  init p := { (default : mutexCounterLocals) with c := p }
  bOf s := s.c
  E := mutexCounterExit
  ret := .ret
  fin := finM
  main := mutexCounter
  main_eq := mutexCounter_eq

/-! ## The results -/

/-- **`threadsync.mutexCounter` gives 4 under every schedule** (every oracle `o`, every `fuel`). -/
theorem mutexCounter_spec (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env dispatch fuel o mutexCounter (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 4 :=
  code.run_spec env henv (gs := []) (by decide) .emp h

/-- **No run of `threadsync.mutexCounter` gives an error**: no data race on the counter, no deadlock
at the futex, no panic, under every schedule. -/
theorem mutexCounter_safe (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {e : Error} :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o mutexCounter (mem0 σ)).run ≠ some (.error e) :=
  code.run_safe env henv (gs := []) (by decide) .emp

/-- One schedule completes: under the oracle that always picks option 0, the `std.Thread.Mutex` counter returns 4 within
fuel 1000, from `mem0` with the translation's spawn policy. The kernel computes the run once the
loops on its path are unfolded by their defining equation (`docs/proof-tools.md`, concrete runs of
programs with loops). -/
theorem mutexCounter_completes :
    ∃ σ, Witness.okVal (Sched.run ⟨.any, .available⟩ dispatch 1000 (fun _ => 0) mutexCounter (mem0 σ)) = some 4 := by
  refine ⟨.fresh, ?_⟩
  iterate 8 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

-- END case instances

end Threadsync.CaseContracts.V0_15_2.H_64617277696e.MutexCounter
