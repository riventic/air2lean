import Proofs.Threadsync.Futex
import ZigLean.Sep.Full.ThreadMutex
import ZigLean.Sep.Full.Mutex
import ZigLean.Sep.Full.LockSteps
import ZigLean.Sep.Full.AutoWP

/-!
# `Thread.Mutex` of `examples/threadsync` as a mutex (`MutexImpl`, 0.15.2, x86_64-linux)

The per-item obligation of `Thread.Mutex` (Zig 0.15.2's std code, Linux `FutexImpl`) in this
program's generated code: `Thread_Mutex_lock` and `Thread_Mutex_unlock` satisfy the mutex contract
(`ZigLean/Sep/Full/Mutex.lean`) for every protocol that has the lock (`FLock.Fits`). The program's
code is an instance of `ThreadMutexCode` (`ZigLean/Sep/Full/ThreadMutex.lean`), which proves the
contract once for every program: `mutexCode` names the generated functions and proves their
equations. The contended value is `3`. `tryLock_eq` takes either acquire (`or(1)`, or a weak
`cmpxchg 0 → 1`).

Every golden profile has its own instance in `Proofs/Threadsync/MutexCases.lean`: the Linux ones
of `ThreadMutexCode` (x86_64 `or(1)`, aarch64 weak `cmpxchg`) are the block below, fitted to each
case's translation by `scripts/gen-integrity.py write-instances`; the macOS one of `DarwinMutexCode`
(`os_unfair_lock`, premise OSL-01, in-use state `1`). Clients use only the contract
`MutexImpl`, so their proofs are one text for every profile.
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.Full Zig.Full.FLock

namespace Threadsync

namespace ThreadMutex

variable {γ : Type} {L : FLock γ} {K : FPrim γ} {P : Proto Tgt γ}
  {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}

-- BEGIN case instances source futexMutex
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

/-- `lock` by thread `t` at `out` (`g`), at an entry place of the primitive, whose part admits
the `timespec` block of the futex wait and pays the loop's ticks (`ThreadMutexCode.lockPre`): it
holds the mutex, with a resource `rL` (`ThreadMutexCode.lock_wp` at `mutexCode`). -/
theorem lock_wp (hP : L.Fits K P U ok) (hcost : P.cost = none) {p : Ptr} (hp : p = L.ptr)
    (hc : L.c = ThreadMutexCode.c) (t : ThreadId) (g : γ) (hg : L.ph g = .out) (hok : ok g)
    (hen : K.enter (K.pl.ph g)) (hu : ThreadMutexCode.lockPre t (L.part g)) (io : Io)
    (G : ThreadId → γ) (m : Mem) (d : Nat) (hi : P.inv (upd G t g) m) :
    P.WP t (Thread_Mutex_lock p) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
      ∃ rL, P.inv (upd G' t (L.set g .holds rL)) m') G m d :=
  mutexCode.lock_wp hP hcost hp hc t g hg hok hen hu io G m d hi

/-- `unlock` by the holder `t` (`g`), the current thread: the owner check passes, and it goes to
`out` (`ThreadMutexCode.unlock_wp` at `mutexCode`). -/
theorem unlock_wp (hP : L.Fits K P U ok) (hcost : P.cost = none) {p : Ptr} (hp : p = L.ptr)
    (hc : L.c = ThreadMutexCode.c) (t : ThreadId) (g : γ) (hg : L.ph g = .holds) (hok : ok g)
    (io : Io) (G : ThreadId → γ) (m : Mem) (d : Nat) (hi : P.inv (upd G t g) m)
    (hcur : m.current = t) :
    P.WP t (Thread_Mutex_unlock p) (fun _ G' m' d' => d' ≤ d ∧ m'.current = t ∧
      P.inv (upd G' t (L.set g .out rnil)) m') G m d :=
  mutexCode.unlock_wp hP hcost hp hc t g hg hok io G m d hi hcur

end ThreadMutex

/-- **`Thread.Mutex` of this program is a mutex** (`MutexImpl`, `ThreadMutexCode.impl`). -/
def threadMutex : MutexImpl Tgt := ThreadMutex.mutex

/-- The `Thread.Mutex` with the word `w` (`mutexCode`'s `mutexOf`). -/
abbrev mutexOf : BitVec 32 → Thread_Mutex := ThreadMutex.mutexCode.mutexOf

/-- The contended value of the mutex word (`threadMutex`'s: `3`, Linux `FutexImpl`). -/
abbrev mutexC : Nat := threadMutex.c

end Threadsync
