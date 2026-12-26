import ZigLean.Conc.Basic
import ZigLean.Basic
import ZigLean.Mem.Thread
import ZigLean.Os.Errno
import ZigLean.SimpAttr

/-!
# Calls and sync ops in a concurrent function

`Zig.CM Tgt σ α`: the body monad of a concurrent function, its locals over `ConcM`. The lifts
of calls to the other function kinds (`callMC`, `callSharedC`, `callRC`), the sync ops that
`Emit.lean` writes (each atomic op: a `pick` of the oracle, then the op in `MemM`; `spawnC`,
`joinC`; `detachC` and `transferHandleC`, which do not stop), and the lemmas
that `partial_fixpoint` needs to see through them (as `ZigLean/Mem/Basic.lean` has for `MM`).
-/

namespace Zig

/-- The body monad of a concurrent function. -/
abbrev CM (Tgt σ α : Type) := StateT σ (ConcM Tgt) α

variable {Tgt σ α : Type}

/-- A call from a concurrent function to another one. -/
@[inline] def callC (r : ConcM Tgt α) : CM Tgt σ α := StateT.lift r

/-- A call into the environment (`docs/interfaces.md`): the last arm of a call through a pointer
of an open interface's function type, taken for a pointer that is no function of the program
(the generated `Ext.call<i>`). The identity; a marker for the proof rules and the token of
premise EXT-05. -/
def extCall (r : ConcM Tgt α) : ConcM Tgt α := r

/-- A call from a concurrent function to a function that uses memory: no stop. -/
@[inline] def callMC (r : MemM α) : CM Tgt σ α := StateT.lift (ConcM.liftMem r)

/-- A call from a concurrent function to a pure function. -/
@[inline] def callRC (r : Result α) : CM Tgt σ α := StateT.lift (ConcM.liftMem (StateT.lift r))

/-- A call from a concurrent function to a memory operation on state that other threads change: a
stop, then the operation (`ConcM.shared`). -/
@[inline] def callSharedC (r : MemM α) : CM Tgt σ α := callC (ConcM.shared r)

/-- A choice of the oracle among `count m` options (`SyncOp.pick`): another thread can run
first. -/
def pickC (count : Mem → Nat) : CM Tgt σ Nat := StateT.lift (ConcM.sync (Tgt := Tgt) (.pick count))

/-- A scheduling point (`SyncOp.yield`): another thread can run first. An operation that reads or
writes state that other threads share needs one before it
(`docs/architecture-audit/2026-12-24-cancel-scheduling-points.md`). -/
def yieldC : CM Tgt σ Unit := callC ConcM.yield

/-! ### Atomic ops: the oracle picks the message or the place (`ZigLean/Mem/Thread.lean`) -/

def atomicLoadC {n : Nat} (ord : AtomicOrder) (align : Nat) (p : Ptr) : CM Tgt σ (BitVec n) := do
  let c ← pickC (loadCount n ord align p)
  callMC (atomicLoadAt c ord align p)

def atomicStoreC {n : Nat} (ord : AtomicOrder) (align : Nat) (p : Ptr) (v : BitVec n) :
    CM Tgt σ Unit := do
  let c ← pickC (storeCount n ord align p)
  callMC (atomicStoreAt c ord align p v)

def atomicRmwC {n : Nat} (op : RmwOp) (signed : Bool) (ord : AtomicOrder) (align : Nat) (p : Ptr)
    (v : BitVec n) : CM Tgt σ (BitVec n) := do
  let c ← pickC (rmwCount n ord align p)
  callMC (atomicRmwAt c op signed ord align p v)

def cmpxchgC {n : Nat} (succ fail : AtomicOrder) (align : Nat) (p : Ptr) (expected new : BitVec n) :
    CM Tgt σ (Option (BitVec n)) := do
  let c ← pickC (casCount n succ fail align p expected)
  callMC (cmpxchgAt c succ fail align p expected new)

def atomicLoadAsC (α : Type) {n : Nat} [Packed α n] (ord : AtomicOrder) (align : Nat) (p : Ptr) :
    CM Tgt σ α := do
  let c ← pickC (loadCount n ord align p)
  callMC (atomicLoadAs α c ord align p)

def atomicStoreAsC {α : Type} {n : Nat} [Packed α n] (ord : AtomicOrder) (align : Nat) (p : Ptr)
    (v : α) : CM Tgt σ Unit := do
  let c ← pickC (storeCount n ord align p)
  callMC (atomicStoreAs c ord align p v)

def atomicRmwAsC {α : Type} {n : Nat} [Packed α n] (op : RmwOp) (ord : AtomicOrder) (align : Nat)
    (p : Ptr) (v : α) : CM Tgt σ α := do
  let c ← pickC (rmwCount n ord align p)
  callMC (atomicRmwAs c op ord align p v)

def cmpxchgAsC {α : Type} {n : Nat} [Packed α n] (succ fail : AtomicOrder) (align : Nat) (p : Ptr)
    (expected new : α) : CM Tgt σ (Option α) := do
  let c ← pickC (casCount n succ fail align p (Packed.toBits expected))
  callMC (cmpxchgAs c succ fail align p expected new)

/-- Weak CAS has one scheduler choice covering both message selection and spurious failure. -/
def cmpxchgWeakC {n : Nat} (succ fail : AtomicOrder) (align : Nat) (p : Ptr)
    (expected new : BitVec n) : CM Tgt σ (Option (BitVec n)) := do
  let c ← pickC (weakCasCount n succ fail align p expected)
  callMC (cmpxchgWeakAt c succ fail align p expected new)

def cmpxchgWeakAsC {α : Type} {n : Nat} [Packed α n] (succ fail : AtomicOrder) (align : Nat)
    (p : Ptr) (expected new : α) : CM Tgt σ (Option α) := do
  let c ← pickC (weakCasCount n succ fail align p (Packed.toBits expected))
  callMC (cmpxchgWeakAs c succ fail align p expected new)

/-- **A sync op of a hand-written std row whose native code may change the caller's `errno`**
(premise OSK-02): the op, then `Os.errnoReturn` in the same turn, whatever the op returned. std's
code that starts a thread calls `mmap`, `malloc` and `pthread_create`, and each of them may store
`errno`, also when the spawn succeeds. The change is not part of `Thread.fork`: a raw Linux `clone`
(`Os.Linux.clone`) forks too, and calls no libc. -/
def ConcM.syncErrno (op : SyncOp Tgt) : ConcM Tgt op.Resp := do
  let r ← ConcM.sync op
  ConcM.liftMem (Os.errnoReturn fun _ => r)

/-- `Thread.spawn`: a new thread, or a declared error when the run's environment lets assignment
fail (`Env.spawn`, `docs/std-models.md` §Thread model). It may change the caller's `errno`
(`ConcM.syncErrno`). -/
def spawnC (t : Tgt) : CM Tgt σ (Except ErrName ThreadId) :=
  StateT.lift (ConcM.syncErrno (.spawn t))

/-- `Thread.join`: waits until thread `tid` ends. -/
def joinC (tid : ThreadId) : CM Tgt σ Unit := StateT.lift (discard (ConcM.sync (Tgt := Tgt) (.join tid)))

/-- `Thread.detach` (C07): no stop; the owner releases the handle and the thread runs on
independently (`Thread.detach`). -/
def detachC (tid : ThreadId) : CM Tgt σ Unit := callMC (Thread.detach tid)

/-- An explicit handle transfer (C07, `Thread.transferHandle`): no stop. Not emitted by the
translator; a hand-written client or proof inserts it where a handle passes to another thread. -/
def transferHandleC (tid owner : ThreadId) : CM Tgt σ Unit := callMC (Thread.transferHandle tid owner)

/-! ### Futex (`std.Io`, 0.16.0; `docs/std-models.md` §Thread model) -/

/-- `std.Io`: the model has one `Io`. Its fields (`userdata`, the `vtable` of function
pointers) are not translated: the std code calls the futex through `Io.futexWait` and
`Io.futexWake`, which are the model. -/
structure Io where
  deriving DecidableEq, Repr, Inhabited

/-- 16 bytes, the size of `std.Io` (two pointers), held as the model handle `.io`
(`Byte.handle`): no other type reads them. -/
instance : Enc Io where
  size := 16
  align := 8
  encode _ := handleBytes .io 16
  decode bs := do
    if (← handleOfBytes 16 bs) = .io then pure ⟨⟩ else throw .unspecified

/-- `std.Io.Group`: the model keeps a group's tasks and its awaiter in `Mem.groups`, keyed by the
group's address (`Thread.groupAdd`, `groupTake`). In the group's own bytes it keeps only the
task that was added last, if any (`Thread.groupToken`): its fields (`token`, the implementation's record, and
`state`) are not translated. The only value is `Io.Group.init`, a group without tasks. -/
structure IoGroup where
  deriving DecidableEq, Repr, Inhabited

/-- `Io.Group.init`. -/
def IoGroup.init : IoGroup := ⟨⟩

/-- 16 bytes, the size of `std.Io.Group` (a pointer and a `usize`), held as the model handle
`.ioGroup` (`Byte.handle`): no other type reads them, so no view of a group (a field, a cast, a
neighbouring field's pointer, an integer address) gives a value where the native bytes are
`Io.Threaded`'s. A group with tasks (`ModelHandle.ioGroupBusy`) has no value here: a load of it is
`.unspecified` (conservative; natively the copy counts tasks that never leave it). -/
instance : Enc IoGroup where
  size := 16
  align := 8
  encode _ := handleBytes .ioGroup 16
  decode bs := do
    if (← handleOfBytes 16 bs) = .ioGroup then pure ⟨⟩ else throw .unspecified

/-- `Io.futexWaitUncancelable(T, ptr, expected)`: the `u32` bits of `expected`, at a private key
(`Io.Threaded`'s futexes are private). -/
def futexWaitC {α : Type} {n : Nat} [Packed α n] (_ : Io) (p : Ptr) (expected : α) : CM Tgt σ Unit :=
  StateT.lift (discard (ConcM.sync (Tgt := Tgt) (.wait p ((Packed.toBits expected).setWidth 32) false)))

/-- The option of the oracle with which a cancelation request that arrived during a blocking
cancelation point is delivered there (`error.Canceled`); option 1 leaves it pending for the next
cancelation point. -/
def cancelDelivered : Nat := 0

/-- The end of a blocking cancelation point: a request that arrived while it blocked is
delivered (`error.Canceled`) or stays pending for the next cancelation point (the oracle's
choice); with no request, `ok`. -/
def lateCancelC : CM Tgt σ (Except ErrName Unit) := do
  if ← callMC Thread.cancelPending then
    if (← pickC (fun _ => 2)) = cancelDelivered then
      callMC Thread.takeCancel
      pure (.error "Canceled")
    else pure (.ok ())
  else pure (.ok ())

/-- `Io.futexWait(T, ptr, expected)`, a cancelation point (`docs/std-models.md` §Cancelation).
A request that is pending at the call is delivered at once (`Syscall.start` returns
`error.Canceled`, `Io/Threaded.zig:1347-1364`). Else the wait is `futexWaitC` (it may return
spuriously); a request that arrived while it waited (`requestCancel` wakes the task) is delivered
or stays pending, the oracle's choice: std signals the blocked syscall, but a wake can win. The
first test needs no scheduling point of its own: a request that arrives between the thread's last
stop and the test is one that arrives at the wait's stop, where the wait may return at once and
`lateCancelC` delivers it. -/
def futexWaitCancelableC {α : Type} {n : Nat} [Packed α n] (io : Io) (p : Ptr) (expected : α) :
    CM Tgt σ (Except ErrName Unit) := do
  if ← callMC Thread.cancelPending then
    callMC Thread.takeCancel
    pure (.error "Canceled")
  else
    futexWaitC io p expected
    lateCancelC

/-- A futex wake of up to `n` waiters at `p`'s private key (`Thread.futexWakePtr`). At an `undefined`
pointer the threads woken are open: `.unspecified` (`Ptr.isUndef`). -/
def futexWakeAt (p : Ptr) (n : BitVec 32) : ConcM Tgt Unit :=
  if p.isUndef then throw .unspecified else discard (ConcM.sync (Tgt := Tgt) (.wake p n.toNat))

/-- `Io.futexWake(T, ptr, max_waiters)`, at `ptr`'s private key (`futexWakeAt`). -/
def futexWakeC (_ : Io) (p : Ptr) (n : BitVec 32) : CM Tgt σ Unit := StateT.lift (futexWakeAt p n)

/-! ### `Io.Group` (0.16.0; `docs/std-models.md` §Thread model, §Cancelation)

A task of a group that gets its own thread is a model thread: the group records it
(`Mem.groups`), and `Group.await` joins each task of the group. `Group.async` does not promise a
thread: std runs the task in the caller or defers it until `await`, so the generated code calls
`groupAsyncWithPolicyC` (`ZigLean/Conc/Spawn.lean`), an oracle choice among `groupAsyncC` (a
thread), the caller (eager) and `groupDeferC` (deferred), which the run's environment picks
(`Env`). When the environment's assignment fails (`SpawnPolicy.fallible`), `Group.async` runs
the task in the caller and `Group.concurrent` returns `ConcurrencyUnavailable`. `Group.cancel`
gives each task a cancelation request (`Thread.requestCancel`, one task after another), which the
task's next cancelation point delivers, and then joins the tasks. From the take of the tasks to its
end, an await or a cancel is the group's only one, and the group gets no new task
(`Thread.groupTake`, `groupDone`, `groupAdd`).

The spawn target of a task runs in `ConcM.groupTask g`, as the target of an `Io.async` task writes
its result: what a thread does besides its function is part of its dispatcher (`ConcM.tlsThread`,
`Os.Linux.cloneThread`), so the scheduler knows nothing of groups. -/

/-- A task of the group at `g` that runs `body` (`Group.Task.start`, `Io/Threaded.zig`): it reads the
group's status, and leaves the group's count at its end (`Thread.groupEnter`, `groupLeave`), whether
or not anybody awaits the group. The join that sees the task's end sees that too. -/
def ConcM.groupTask (g : Ptr) (body : ConcM Tgt Unit) : ConcM Tgt Unit := do
  ConcM.liftMem (Thread.groupEnter g)
  body
  ConcM.liftMem (Thread.groupLeave g)

/-- One outcome of `Io.Group.async(g, io, function, args)`: the task `t` runs as a new thread of
the group. The dispatcher runs `t` in `ConcM.groupTask g`. The caller's `errno` may change
(`ConcM.syncErrno`), before the task that the caller runs itself after a failure. -/
def groupAsyncC (g : Ptr) (_ : Io) (t : Tgt) (fallback : ConcM Tgt Unit) : CM Tgt σ Unit := do
  match ← StateT.lift (ConcM.syncErrno (.spawn t)) with
  | .ok tid => callMC (Thread.groupAdd g tid)
  | .error _ => callC fallback

/-- One outcome of `Io.Group.async`: the task `t` is deferred until the group's `await` or
`cancel` (`SyncOp.spawnGated`): a thread of the group that starts only once `Thread.groupTake`
releases it. In std this is the task that runs inside `await`. The record that std allocates for
it may change the caller's `errno` (`ConcM.syncErrno`). -/
def groupDeferC (g : Ptr) (_ : Io) (t : Tgt) : CM Tgt σ Unit := do
  let tid ← StateT.lift (ConcM.syncErrno (.spawnGated t))
  callMC (Thread.groupAdd g tid)

/-- `Io.Group.concurrent`: a thread of the group, or `error.ConcurrencyUnavailable` when the
environment's assignment fails (`SpawnPolicy.fallible`). Either way the caller's `errno` may
change (`ConcM.syncErrno`). -/
def groupConcurrentC (g : Ptr) (_ : Io) (t : Tgt) : CM Tgt σ (Except ErrName Unit) := do
  match ← StateT.lift (ConcM.syncErrno (.spawn t)) with
  | .ok tid =>
    callMC (Thread.groupAdd g tid)
    pure (.ok ())
  | .error _ => pure (.error "ConcurrencyUnavailable")

/-- Cancelation requests for `n` of the tasks `tids`, one after another: the oracle picks the next
task (`pickC`, so each request follows a scheduling point). std walks its list of worker threads and
changes each worker's status with its own atomic op (`cancelThreads`, `Io/Threaded.zig`), and any
worker may run any task: a task can act on its request before another task has one, in any order. -/
def groupRequestFrom : Nat → List ThreadId → CM Tgt σ Unit
  | 0, _ => pure ()
  | n + 1, tids => do
    let c ← pickC (fun _ => tids.length)
    callMC (Thread.requestCancel tids[c]?.toArray)
    groupRequestFrom n (tids.eraseIdx c)

/-- A cancelation request for each of the tasks `tids`, in any order (`groupRequestFrom`). -/
def groupRequestC (tids : List ThreadId) : CM Tgt σ Unit := groupRequestFrom tids.length tids

/-- The joins of `Group.await` by an `Io` task (a nested group). Before each join, a pending
request of the awaiter is delivered or left pending (the oracle's choice: std delivers it while a
task still runs and returns `ok` when the group has already finished); a delivered request makes
the awaiter cancel the rest of the group (`groupRequestC`), wait for it and return `error.Canceled`
(`groupAwait`, `Io/Threaded.zig`). After the last join the same choice is made.

Each test of the request runs right after a scheduling point: `groupAwaitC`'s, then the join
before it. std blocks and takes a request that arrives at any time until the group has finished; no
other thread sees that it blocks, so that run is the one where the awaiter stays at the point
until the request is there. -/
def groupAwaitTaskC : List ThreadId → CM Tgt σ (Except ErrName Unit)
  | [] => lateCancelC
  | tid :: rest => do
    let deliver ← if ← callMC Thread.cancelPending then do
        let c ← pickC (fun _ => 2)
        pure (decide (c = cancelDelivered))
      else pure false
    if deliver then
      callMC Thread.takeCancel
      groupRequestC (tid :: rest)
      for u in tid :: rest do joinC u
      callMC (Thread.dropCancels (tid :: rest).toArray)
      pure (.error "Canceled")
    else
      joinC tid
      groupAwaitTaskC rest

/-- `Io.Group.await`: joins each task of the group, in the order of their spawn. `main` is not
an `Io` task and is never canceled; an awaiting task can be (`groupAwaitTaskC`). The take reads
the group's shared status (an atomic op in std), so a scheduling point comes first. A task needs a
second one: a deferred task that the take releases can run before the request is tested. Every end
of the await, also a canceled one, comes after the last join and ends the awaiter
(`Thread.groupDone`). -/
def groupAwaitC (g : Ptr) (_ : Io) : CM Tgt σ (Except ErrName Unit) := do
  yieldC
  let tids ← callMC (Thread.groupTake g)
  let r ← if ← callMC Thread.isTask then do
      yieldC
      groupAwaitTaskC tids.toList
    else do
      for tid in tids do joinC tid
      pure (.ok ())
  callMC (Thread.groupDone g tids)
  pure r

/-- `Io.Group.cancel`: a cancelation request for each task of the group (`groupRequestC`), then a
join of each (the canceler's wait is uncancelable). The take and each request follow a
scheduling point: a task can pass its cancelation points before its request arrives. A task
that ended before its request never observes it; the requests end with the joined tasks, and then
the awaiter does (`Thread.groupDone`). -/
def groupCancelC (g : Ptr) (_ : Io) : CM Tgt σ Unit := do
  yieldC
  let tids ← callMC (Thread.groupTake g)
  groupRequestC tids.toList
  for tid in tids do joinC tid
  callMC (Thread.dropCancels tids)
  callMC (Thread.groupDone g tids)

/-! ### `std.Thread` (0.14.1, 0.15.2; `docs/std-models.md` §Thread model) -/

/-- The owner check (`Thread.mutexOwnerCheck`) that the translator puts at the start of the
translated `Thread.Mutex.FutexImpl.unlock` (`Air2Lean.ownerCheckedUnlocks`): the mutex word is at
offset 0 of `p`. -/
def mutexOwnerCheck (p : Ptr) : ConcM Tgt Unit := ConcM.liftMem (Thread.mutexOwnerCheck p)

/-- `Thread.Futex.wake(ptr, max_waiters)`, at `ptr`'s private key (`futexWakeAt`). -/
def threadFutexWakeC (p : Ptr) (n : BitVec 32) : CM Tgt σ Unit := StateT.lift (futexWakeAt p n)

/-! ### `os_unfair_lock` (macOS; premise OSL-01)

A C function of libc, so the model is the lock's contract (premise OSL-01), built from the
model's ops on the word's four bytes (`ZigLean/Mem/Thread.lean`, §`os_unfair_lock`): `0` while the
lock is free (`OS_UNFAIR_LOCK_INIT`), the opaque model handle `unfairHeld` while it is in use, so
the model promises no held value. A completed lock is an acquire, an unlock a release (the
happens-before edge); a waiter sleeps at the word's private key (`SyncOp.unfairWait`), so a
deadlock is `.deadlock`. Recursive locking, an unlock by a thread that does not hold the lock and
a word that the program overwrote while the lock was in use are outside the contract: `.illegal`
(the C library ends the process, or the storage is not a lock). No fairness is promised. -/

/-- One acquire try of `os_unfair_lock_lock`/`trylock` at the word `p` (`Thread.unfairTryAt`):
`true` if it took the free lock. -/
def osUnfairTryC (p : Ptr) : CM Tgt σ Bool := do
  let c ← pickC (casCount 32 .acquire .relaxed 4 p 0)
  callMC (Thread.unfairTryAt c p)

/-- The sleep of `os_unfair_lock_lock` at the word `p` while the lock is in use
(`SyncOp.unfairWait`). -/
def osUnfairWaitC (p : Ptr) : CM Tgt σ Unit :=
  StateT.lift (discard (ConcM.sync (Tgt := Tgt) (.unfairWait p)))

/-- One try of `os_unfair_lock_lock` at the word `p`: it takes a free lock (`false`: done); on a
held one, the recursion check (`Thread.unfairRecursionCheck`) and the sleep while the lock is in
use (`osUnfairWaitC`), then `true`: try again. -/
def osUnfairLockTry (p : Ptr) : CM Tgt σ Bool := do
  if ← osUnfairTryC p then pure false
  else
    callMC (Thread.unfairRecursionCheck p)
    osUnfairWaitC p
    pure true

/-- `os_unfair_lock_lock` (`Thread.Mutex.DarwinImpl.lock`): tries until it holds the lock. -/
def osUnfairLockC (p : Ptr) : CM Tgt σ Unit := do
  let _ ← loop (osUnfairLockTry p) id
  pure ()

-- A model that holds a loop is in the kernel-run set (`ZigLean.SimpAttr`).
attribute [zig_run] osUnfairLockC

/-- The release of `os_unfair_lock_unlock` at the word `p` (`Thread.unfairReleaseAt`). -/
def osUnfairReleaseC (p : Ptr) : CM Tgt σ Unit := do
  let c ← pickC (rmwCount 32 .release 4 p)
  callMC (Thread.unfairReleaseAt c p)

/-- `os_unfair_lock_unlock`: the owner check (`Thread.mutexOwnerCheck`: an unlock by a thread
that does not hold the lock is `.illegal`, as the C function terminates the process), the release
of the word to `0` (`osUnfairReleaseC`), then a wake of one waiter. -/
def osUnfairUnlockC (p : Ptr) : CM Tgt σ Unit := do
  callMC (Thread.mutexOwnerCheck p)
  osUnfairReleaseC p
  threadFutexWakeC p 1

/-- `os_unfair_lock_trylock`: one acquire try (no recursion check: the C function returns `false`
to the holder). -/
def osUnfairTryLockC (p : Ptr) : CM Tgt σ Bool := osUnfairTryC p

section Monotone
open Lean.Order

theorem ConcM.monotone_liftMem {γ : Type} [PartialOrder γ] (f : γ → MemM α) (hmono : monotone f) :
    monotone (fun x => (ConcM.liftMem (f x) : ConcM Tgt α)) := by
  intro x₁ x₂ hx n m
  have h : (f x₁).run m ⊑ (f x₂).run m := hmono x₁ x₂ hx m
  show CoN.le (.leaf ((f x₁).run m)) (.leaf ((f x₂).run m))
  generalize (f x₁).run m = a at h ⊢
  generalize (f x₂).run m = b at h ⊢
  cases h with
  | bot => exact .bot _
  | refl => exact CoN.le_refl _

@[partial_fixpoint_monotone]
theorem monotone_callC {γ : Type} [PartialOrder γ] (f : γ → ConcM Tgt α) (hmono : monotone f) :
    monotone (fun (x : γ) => (callC (f x) : CM Tgt σ α)) := by
  apply monotone_of_monotone_apply
  intro s
  show monotone (fun x => (f x) >>= fun a => pure (a, s))
  exact monotone_bind _ _ _ hmono (monotone_const _)

@[partial_fixpoint_monotone]
theorem monotone_groupAsyncC {γ : Type} [PartialOrder γ] (g : Ptr) (io : Io) (t : Tgt)
    (f : γ → ConcM Tgt Unit) (hmono : monotone f) :
    monotone (fun x => (groupAsyncC g io t (f x) : CM Tgt σ Unit)) := by
  unfold groupAsyncC
  apply monotone_bind _ _ _ (monotone_const _)
  apply monotone_of_monotone_apply
  intro r
  cases r with
  | ok tid => exact monotone_const _
  | error e => exact monotone_callC f hmono

@[partial_fixpoint_monotone]
theorem monotone_callMC {γ : Type} [PartialOrder γ] (f : γ → MemM α) (hmono : monotone f) :
    monotone (fun (x : γ) => (callMC (f x) : CM Tgt σ α)) :=
  monotone_callC _ (ConcM.monotone_liftMem f hmono)

@[partial_fixpoint_monotone]
theorem monotone_callRC {γ : Type} [PartialOrder γ] (f : γ → Result α) (hmono : monotone f) :
    monotone (fun (x : γ) => (callRC (f x) : CM Tgt σ α)) := by
  apply monotone_callC _ (ConcM.monotone_liftMem _ _)
  apply monotone_of_monotone_apply
  intro m
  show monotone (fun x => (f x) >>= fun a => pure (a, m))
  exact monotone_bind _ _ _ hmono (monotone_const _)

@[partial_fixpoint_monotone]
theorem monotone_runCM' {γ : Type} [PartialOrder γ] (f : γ → CM Tgt σ α) (hmono : monotone f)
    (s : σ) : monotone (fun (x : γ) => (f x).run' s) := by
  have h := Functor.monotone_map (fun x => StateT.run (f x) s) (·.1) (monotone_stateTRun f hmono s)
  simpa [StateT.run', StateT.run] using h

@[partial_fixpoint_monotone]
theorem monotone_loopCM {ε γ : Type} [PartialOrder γ] (f : γ → CM Tgt σ ε) (again : ε → Bool)
    (hmono : monotone f) : monotone (fun (x : γ) => loop (f x) again) := by
  intro x1 x2 hx
  have hle : f x1 ⊑ f x2 := hmono x1 x2 hx
  apply loop.fixpoint_induct (f x1) again (motive := fun v => v ⊑ loop (f x2) again)
  · exact fun _ hc h => csup_le hc h
  · intro l hl
    rw [loop.eq_1 (f x2) again]
    apply PartialOrder.rel_trans (MonoBind.bind_mono_left hle)
    apply MonoBind.bind_mono_right
    intro e
    split
    · exact hl
    · exact PartialOrder.rel_refl

end Monotone

end Zig
