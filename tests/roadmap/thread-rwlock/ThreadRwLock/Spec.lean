import ThreadRwLock.Base
import ZigLean.Sep.Std.IoRwLock
import ZigLean.Sep.Std.IoSem

/-!
# std's `Thread.Semaphore` and `Thread.RwLock`

`thread_rwlock.zig` in the translations of 0.15.2 and 0.14.1, for x86_64-linux and aarch64-linux: the
program's `Thread.Semaphore` is a semaphore (`SemImpl`) and its `Thread.RwLock` a reader/writer lock
(`RwLockImpl`). std's code of both is the code of 0.16.0's `Io.Semaphore` and `Io.RwLock`
(`IoSemCode`, `IoRwLockCode`), without the `Io` argument, over `Thread.Mutex` and `Thread.Condition`;
this file gives the program's names and the unfolding equations. `Base` is written by `check.sh`: the
futex, timer, mutex and condition instances of `Proofs/Threadsync` (their `case instances` sections)
over this translation.

`Thread.RwLock`'s functions only call `DefaultRwLock`'s, so they are those (`UnitFrame.wrapOf_eq`).
With libc, std picks `PthreadRwLock` instead, which is no part of this file.
-/

namespace ThreadRwLock.Spec

open Zig Zig.Conc Zig.Os ThreadRwLock

/-- `Thread.Semaphore`'s code in this program. -/
def threadSemCode [HasEnv] : IoSemCode Tgt where
  M := mutex
  C := cond
  c_eq := rfl
  σ := Thread_Semaphore_waitLocals
  E := Thread_Semaphore_waitExit
  ret := .ret
  stop := .br3
  rep := .rep4
  again := Thread_Semaphore_wait.again4
  body p _ := Thread_Semaphore_wait.loop4 p
  body_eq _ _ := by
    simp only [Thread_Semaphore_wait.loop4, bind_assoc, pure_bind, Norm.ite_bind]; rfl
  wait p _ := Thread_Semaphore_wait p
  wait_eq := ⟨_, _, fun _ _ => by
    simp only [Thread_Semaphore_wait, IoSemCode.waitOf, IoSemCode.lockLoopOf, bind_assoc,
      pure_bind]; rfl,
    fun _ _ => by simp only [IoSemCode.takeOf, bind_assoc, pure_bind, Norm.ite_bind]; rfl,
    by rfl⟩
  σp := Thread_Semaphore_postLocals
  Ep := Thread_Semaphore_postExit
  pret := .ret
  post p _ := Thread_Semaphore_post p
  post_eq := ⟨_, fun _ _ => by
    simp only [Thread_Semaphore_post, IoSemCode.postOf, pure_bind]; rfl, by rfl⟩

/-- **`Thread.Semaphore` of this program is a semaphore** (`SemImpl`): `wait` and `post`, with the
program's `Thread.Mutex` and `Thread.Condition`. -/
def threadSem [HasEnv] : SemImpl Tgt := threadSemCode.impl

/-! `Thread.RwLock`'s functions are `DefaultRwLock`'s. -/

theorem lock_eq [HasEnv] (p : Ptr) :
    Thread_RwLock_lock p = Thread_RwLock_DefaultRwLock_lock p :=
  UnitFrame.wrapOf_eq
    { σ := Thread_RwLock_lockLocals, E := Thread_RwLock_lockExit, ret := .ret,
      fin := fun | .ret => pure () }
    Thread_RwLock_DefaultRwLock_lock p

theorem unlock_eq (p : Ptr) :
    Thread_RwLock_unlock p = Thread_RwLock_DefaultRwLock_unlock p :=
  UnitFrame.wrapOf_eq
    { σ := Thread_RwLock_unlockLocals, E := Thread_RwLock_unlockExit, ret := .ret,
      fin := fun | .ret => pure () }
    Thread_RwLock_DefaultRwLock_unlock p

theorem lockShared_eq (p : Ptr) :
    Thread_RwLock_lockShared p = Thread_RwLock_DefaultRwLock_lockShared p :=
  UnitFrame.wrapOf_eq
    { σ := Thread_RwLock_lockSharedLocals, E := Thread_RwLock_lockSharedExit, ret := .ret,
      fin := fun | .ret => pure () }
    Thread_RwLock_DefaultRwLock_lockShared p

theorem unlockShared_eq (p : Ptr) :
    Thread_RwLock_unlockShared p = Thread_RwLock_DefaultRwLock_unlockShared p :=
  UnitFrame.wrapOf_eq
    { σ := Thread_RwLock_unlockSharedLocals, E := Thread_RwLock_unlockSharedExit, ret := .ret,
      fin := fun | .ret => pure () }
    Thread_RwLock_DefaultRwLock_unlockShared p

theorem tryLockShared_eq (p : Ptr) :
    Thread_RwLock_tryLockShared p = Thread_RwLock_DefaultRwLock_tryLockShared p :=
  wrapV_eq (σ := Thread_RwLock_tryLockSharedLocals) _ Thread_RwLock_tryLockSharedExit.ret _
    fun _ => rfl

/-- `Thread.RwLock`'s code (`DefaultRwLock`) in this program. -/
def threadRwLockCode [HasEnv] : IoRwLockCode Tgt where
  M := mutex
  S := threadSem
  c_eq := rfl
  σL := Thread_RwLock_DefaultRwLock_lockLocals
  EL := Thread_RwLock_DefaultRwLock_lockExit
  lret := .ret
  lmid := .br7
  lock p _ := Thread_RwLock_lock p
  lock_eq := ⟨_, _, fun _ _ => by
    simp only [lock_eq, Thread_RwLock_DefaultRwLock_lock, IoRwLockCode.lockOf, pure_bind]
    rfl, by rfl, by rfl⟩
  σU := Thread_RwLock_DefaultRwLock_unlockLocals
  EU := Thread_RwLock_DefaultRwLock_unlockExit
  uret := .ret
  unlock p _ := Thread_RwLock_unlock p
  unlock_eq := ⟨_, fun _ _ => by
    simp only [unlock_eq, Thread_RwLock_DefaultRwLock_unlock, IoRwLockCode.unlockOf, pure_bind]
    rfl, by rfl⟩
  σR := Thread_RwLock_DefaultRwLock_lockSharedLocals
  ER := Thread_RwLock_DefaultRwLock_lockSharedExit
  getSt s := s.state
  setSt s v := { s with state := v }
  get_set _ _ := rfl
  rret := .ret
  rslow := .br6
  rfail := .br14
  rnext := .br8
  rrep := .rep7
  again := Thread_RwLock_DefaultRwLock_lockShared.again7
  again_rep := rfl
  again_ret := rfl
  again_slow := rfl
  body := Thread_RwLock_DefaultRwLock_lockShared.loop7
  body_eq := ⟨_, _, fun _ => by
    simp only [Thread_RwLock_DefaultRwLock_lockShared.loop7, IoRwLockCode.bodyOf, bind_assoc,
      pure_bind]
    rfl, fun _ => by rfl, by rfl, by rfl, by rfl, by rfl⟩
  lockShared p _ := Thread_RwLock_lockShared p
  lockShared_eq := ⟨_, _, fun _ _ => by
    simp only [lockShared_eq, Thread_RwLock_DefaultRwLock_lockShared, IoRwLockCode.lockSharedOf,
      pure_bind]
    rfl, fun _ _ => by rfl, fun _ _ => by rfl, by rfl⟩
  σS := Thread_RwLock_DefaultRwLock_unlockSharedLocals
  ES := Thread_RwLock_DefaultRwLock_unlockSharedExit
  sret := .ret
  smid := .br3
  s8 := .br7
  unlockShared p _ := Thread_RwLock_unlockShared p
  unlockShared_eq := ⟨_, _, _, fun _ _ => by
    simp only [unlockShared_eq, Thread_RwLock_DefaultRwLock_unlockShared,
      IoRwLockCode.unlockSharedOf, bind_assoc, pure_bind]
    rfl, fun _ _ => by rfl, fun _ _ => by rfl, by rfl, by rfl⟩

/-- **`Thread.RwLock` of this program is a reader/writer lock** (`RwLockImpl`): `lock`, `unlock`,
`lockShared` and `unlockShared` (`DefaultRwLock`, std's choice without libc). -/
def threadRwLock [HasEnv] : RwLockImpl Tgt := threadRwLockCode.impl

/-- `Thread.Mutex` of this program with its `tryLock`. -/
def mutexTry : MutexTryImpl Tgt := mutexCode.tryImpl Thread_Mutex_tryLock fun _ =>
  wrapV_eq (σ := Thread_Mutex_tryLockLocals) _ Thread_Mutex_tryLockExit.ret _ fun _ => rfl

/-- `Thread.RwLock`'s code with `tryLockShared`, over `Thread.Mutex` with its `tryLock`. -/
def threadRwLockTryCode [HasEnv] : IoRwLockTryCode Tgt where
  toIoRwLockCode := threadRwLockCode
  MT := mutexTry
  MT_eq := rfl
  σT := Thread_RwLock_DefaultRwLock_tryLockSharedLocals
  ET := Thread_RwLock_DefaultRwLock_tryLockSharedExit
  tret := .ret
  tfail := .br9
  tslow := .br4
  tno := .br20
  tryLockShared p _ := Thread_RwLock_tryLockShared p
  tryLockShared_eq := ⟨_, _, _, _, fun _ _ => by
    simp only [tryLockShared_eq, Thread_RwLock_DefaultRwLock_tryLockShared,
      IoRwLockCode.tryLockSharedOf, pure_bind]
    rfl, by rfl, by rfl, fun _ _ => by rfl, fun _ _ => by rfl, by rfl, by rfl, fun _ => by rfl⟩

/-- **`Thread.RwLock` of this program with its `tryLockShared`** (`RwLockTryImpl`). -/
def threadRwLockTry [HasEnv] : RwLockTryImpl Tgt := threadRwLockTryCode.impl

end ThreadRwLock.Spec
