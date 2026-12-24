import ZigLean.Conc.Future
import ZigLean.Conc.Sched

/-!
# Scheduling points of the cancelation operations: exhaustive outcome sets

`docs/architecture-audit/2026-12-24-cancel-scheduling-points.md`. A thread takes turns only at its
stops, so an operation that reads or changes state of other threads in the middle of a turn
loses the native runs in which another thread moves first. Each client below is run under
**every** schedule (a depth-first search over the oracle's choices; a search that does not end
fails), and its set of results is compared with the exact expected set.

The parameters `Points` name each scheduling point of `Io.Group.await` and `Io.Group.cancel`, and
`Clauses` each clause of the group's awaiter: std asserts that a group has at most one. With all of
them the operations are the model's (`await_model`, `cancel_model`, `concurrent_model`, `defer_model`), and each mutant drops
one: a scheduling point less loses results; a clause less accepts a program that std stops at an
assertion, or rejects a correct one. `Accesses` names each access of std to the group's bytes that the
model records: one less accepts a data race. `before` is the model without any of them, `noAwaiter`
the one without the clauses and the accesses.

`native.zig` has the clients `cancelResult`, `cancelOrder` and `awaitForwards` as Zig code, `awaiters.zig`
the ones of the awaiter, `races.zig` the ones of the accesses.

Run with `lake env lean --run tests/roadmap/cancellation/Schedules.lean`.
-/

open Zig

namespace Cancel.Schedules

/-! ## The operations, with each scheduling point as a parameter -/

/-- How the requests of one group reach its tasks. -/
inductive Requests where
  /-- One after another in any order, each after a scheduling point (the model). -/
  | anyOrder
  /-- One after another in the order of the spawns, each after a scheduling point. -/
  | spawnOrder
  /-- All at once, after a scheduling point. -/
  | together
  /-- All at once, in the turn of the operation before it. -/
  | noStop
  deriving DecidableEq

/-- When a call stops being the group's awaiter. -/
inductive End where
  /-- After its last join, on every path, and only the calling thread's own entry (the model). -/
  | afterJoins
  /-- As `afterJoins`, but it removes the entry of any thread. -/
  | anyThread
  /-- Right after the take. -/
  | beforeJoins
  /-- As `afterJoins`, but not when the await returns `error.Canceled`. -/
  | unlessCanceled
  | never
  deriving DecidableEq

/-- The accesses to the group's bytes (`ZigLean/Mem/Thread.lean`, §`Io.Group`). -/
structure Accesses where
  /-- `async` and `concurrent` count the task. -/
  count : Bool := true
  /-- The task's load when it starts. -/
  start : Bool := true
  /-- The load of an await or a cancel without a task. -/
  load : Bool := true
  /-- An await or a cancel with tasks sets its flag. -/
  flag : Bool := true
  /-- The same call's plain write of `state`. -/
  state : Bool := true
  /-- The task's `fetchSub` when it ends. -/
  leave : Bool := true
  /-- The awaiter has seen each `fetchSub`. -/
  sees : Bool := true
  /-- The awaiter's plain write of the token at its end. -/
  clear : Bool := true

/-- The model without the accesses. -/
def Accesses.none : Accesses := ⟨false, false, false, false, false, false, false, false⟩

structure Clauses where
  /-- The take records the calling thread as the group's awaiter. -/
  recorded : Bool := true
  /-- The take rejects a group with an awaiter. -/
  takeChecks : Bool := true
  /-- A group with an awaiter gets no new task. -/
  addChecks : Bool := true
  /-- The take of a group without a task records nothing. -/
  emptyFree : Bool := true
  ends : End := .afterJoins
  accesses : Accesses := {}

structure Points where
  awaitTake : Bool := true
  awaitTest : Bool := true
  cancelTake : Bool := true
  requests : Requests := .anyOrder
  clauses : Clauses := {}

/-- The model without the group's awaiter and accesses. -/
def noAwaiter : Points := { clauses := { recorded := false, accesses := .none } }

/-- The model before the scheduling points and the awaiter were added. -/
def before : Points := { noAwaiter with
  awaitTake := false, awaitTest := false, cancelTake := false, requests := .noStop }

variable {Tgt σ : Type}

def stopIf (b : Bool) (next : CM Tgt σ α) : CM Tgt σ α :=
  match b with
  | true => do yieldC; next
  | false => next

def request (tids : List ThreadId) : Requests → CM Tgt σ Unit
  | .anyOrder => groupRequestC tids
  | .spawnOrder => do for u in tids do { yieldC; callMC (Thread.requestCancel #[u]) }
  | .together => do yieldC; callMC (Thread.requestCancel tids.toArray)
  | .noStop => callMC (Thread.requestCancel tids.toArray)

def awaitTask (s : Points) : List ThreadId → CM Tgt σ (Except ErrName Unit)
  | [] => lateCancelC
  | tid :: rest => do
    let deliver ← if ← callMC Thread.cancelPending then do
        let c ← pickC (fun _ => 2)
        pure (decide (c = cancelDelivered))
      else pure false
    if deliver then
      callMC Thread.takeCancel
      request (tid :: rest) s.requests
      for u in tid :: rest do joinC u
      callMC (Thread.dropCancels (tid :: rest).toArray)
      pure (.error "Canceled")
    else
      joinC tid
      awaitTask s rest

def on (b : Bool) (x : MemM Unit) : MemM Unit :=
  match b with
  | true => x
  | false => pure ()

def addAccess (a : Accesses) (g : Ptr) (tid : ThreadId) : MemM Unit := do
  on a.count do Thread.groupToken (← get).current g .atomicWrite
  on a.start (Thread.groupToken tid g .atomicRead)

def takeAccess (a : Accesses) (g : Ptr) (empty : Bool) : MemM Unit := do
  let t := (← get).current
  if empty then on a.load (Thread.groupToken t g .atomicRead)
  else
    on a.flag (Thread.groupToken t g .atomicWrite)
    on a.state (Thread.accessAs t (g.add 8) 8 8 .write)

def leave (a : Accesses) (g : Ptr) : List ThreadId → MemM Unit
  | [] => pure ()
  | tid :: rest => do
    on a.leave (Thread.groupToken tid g .atomicWrite)
    on a.sees do acquireClock ((← get).clocks[tid]!)
    leave a g rest

def doneAccess (a : Accesses) (g : Ptr) (tids : Array ThreadId) : MemM Unit := do
  leave a g tids.toList
  if !tids.isEmpty then on a.clear do Thread.groupToken (← get).current g .write

/-- `Thread.groupDone` with the accesses `s.clauses.accesses`. -/
def endCall (s : Points) (g : Ptr) (tids : Array ThreadId) : MemM Unit := do
  doneAccess s.clauses.accesses g tids
  modify fun m => { m with groups := m.groups.filter (· != (g, .awaiter m.current)) }

def take (s : Points) (g : Ptr) : MemM (Array ThreadId) := do
  if s.clauses.takeChecks && (← get).groupAwaited g then throw .illegal
  takeAccess s.clauses.accesses g ((← get).groupTasks g).isEmpty
  let m ← get
  let tids := m.groupTasks g
  let awaiter : Array (Ptr × GroupEntry) :=
    if !s.clauses.recorded || (s.clauses.emptyFree && tids.isEmpty) then #[] else #[(g, .awaiter m.current)]
  let others := m.groups.filter (·.1 != g)
  set { m with scOff := m.scOffIf true, groups := others ++ awaiter }
  pure tids

def add (s : Points) (g : Ptr) (tid : ThreadId) : MemM Unit := do
  if s.clauses.addChecks && (← get).groupAwaited g then throw .illegal
  addAccess s.clauses.accesses g tid
  let m ← get
  set { m with scOff := m.scOffIf true, groups := m.groups.push (g, .task tid) }

/-- The end of the awaiter right after the take, in the mutant that has it there. -/
def doneEarly (s : Points) (g : Ptr) : MemM Unit :=
  match s.clauses.ends with
  | .beforeJoins => endCall s g #[]
  | _ => pure ()

def done (s : Points) (g : Ptr) (tids : Array ThreadId) (canceled : Bool) : MemM Unit :=
  match s.clauses.ends with
  | .afterJoins => endCall s g tids
  | .anyThread => do
    doneAccess s.clauses.accesses g tids
    modify fun m => { m with groups := m.groups.filter fun e => !(e.1 == g && e.2.isAwaiter) }
  | .unlessCanceled => if canceled then doneAccess s.clauses.accesses g tids else endCall s g tids
  | .beforeJoins | .never => doneAccess s.clauses.accesses g tids

def canceled : Except ErrName Unit → Bool
  | .error _ => true
  | .ok _ => false

def await (s : Points) (g : Ptr) (_ : Io) : CM Tgt σ (Except ErrName Unit) :=
  stopIf s.awaitTake do
    let tids ← callMC (do let tids ← take s g; doneEarly s g; pure tids)
    let r ← if ← callMC Thread.isTask then
        stopIf s.awaitTest (awaitTask s tids.toList)
      else do
        for tid in tids do joinC tid
        pure (.ok ())
    callMC (done s g tids (canceled r))
    pure r

def cancel (s : Points) (g : Ptr) (_ : Io) : CM Tgt σ Unit :=
  stopIf s.cancelTake do
    let tids ← callMC (do let tids ← take s g; doneEarly s g; pure tids)
    request tids.toList s.requests
    for tid in tids do joinC tid
    callMC (Thread.dropCancels tids)
    callMC (done s g tids false)

theorem awaitTask_model : ∀ tids, (awaitTask {} tids : CM Tgt σ _) = groupAwaitTaskC tids
  | [] => rfl
  | tid :: rest => by simp only [awaitTask, groupAwaitTaskC, awaitTask_model rest]; rfl

theorem take_model (g : Ptr) :
    (do let tids ← take {} g; doneEarly {} g; pure tids) = Thread.groupTake g := by
  have h : take {} g = Thread.groupTake g := rfl
  simp only [h, doneEarly, pure_bind, bind_pure]

theorem leave_model (g : Ptr) : ∀ tids, leave {} g tids = Thread.groupLeave g tids
  | [] => rfl
  | tid :: rest => by simp only [leave, Thread.groupLeave, leave_model g rest]; rfl

theorem done_model (g : Ptr) (tids : Array ThreadId) (canceled : Bool) :
    done {} g tids canceled = Thread.groupDone g tids := by
  simp only [done, endCall, doneAccess, leave_model]; rfl

/-- With every scheduling point and clause, the parametric operations are the model's. -/
theorem await_model (g : Ptr) (io : Io) : (await {} g io : CM Tgt σ _) = groupAwaitC g io := by
  simp only [await, take_model, done_model, stopIf, awaitTask_model, groupAwaitC, bind_assoc]

theorem cancel_model (g : Ptr) (io : Io) : (cancel {} g io : CM Tgt σ _) = groupCancelC g io := by
  simp only [cancel, take_model, done_model]; rfl

theorem add_model (g : Ptr) (tid : ThreadId) : add {} g tid = Thread.groupAdd g tid := rfl

/-- `Io.Group.concurrent`. -/
def concurrentWith (s : Points) (g : Ptr) (_ : Io) (t : Tgt) : CM Tgt σ (Except ErrName Unit) := do
  match ← StateT.lift (ConcM.sync (.spawn t)) with
  | .ok tid =>
    callMC (add s g tid)
    pure (.ok ())
  | .error _ => pure (.error "ConcurrencyUnavailable")

/-- `Io.Group.async`, deferred. -/
def deferWith (s : Points) (g : Ptr) (_ : Io) (t : Tgt) : CM Tgt σ Unit := do
  let tid ← StateT.lift (ConcM.sync (.spawnGated t))
  callMC (add s g tid)

theorem concurrent_model (g : Ptr) (io : Io) (t : Tgt) :
    (concurrentWith {} g io t : CM Tgt σ _) = groupConcurrentC g io t := rfl

theorem defer_model (g : Ptr) (io : Io) (t : Tgt) :
    (deferWith {} g io t : CM Tgt σ _) = groupDeferC g io t := rfl

/-! ## The clients

`r` is the plain result word, `x` a flag that tasks use to tell each other what they did. -/

/-- The two calls that wait for a group. -/
inductive How where
  | await
  | cancel

def How.name : How → String
  | .await => "await"
  | .cancel => "cancel"

/-- A use of a group by one thread. -/
inductive Use where
  /-- Starts a task in the group and finishes the group. -/
  | own (how : How)
  /-- Finishes the group, which has no task. -/
  | empty (how : How)
  /-- Adds a task to the group, and joins it. -/
  | add

def Use.name : Use → String
  | .own how => how.name
  | .empty how => s!"{how.name} without a task"
  | .add => "add"

inductive Task where
  /-- Stores 7 in `r` if its cancelation point returns `error.Canceled`. -/
  | canceledTo7 (r : Ptr)
  /-- Sets `x` if its cancelation point returns `error.Canceled`. -/
  | raise (x : Ptr)
  /-- Stores 1 in `r` if it sees `x` and passes a cancelation point after that. -/
  | passAfter (x r : Ptr)
  /-- Starts `canceledTo7 r` in its own group, sets `x`, then awaits the group. -/
  | awaiter (g x r : Ptr)
  /-- Awaits its own group with one deferred task, `raiseThenPoint`. -/
  | deferrer (g x r : Ptr)
  /-- Sets `x`, then stores 7 in `r` if its cancelation point returns `error.Canceled`. -/
  | raiseThenPoint (x r : Ptr)
  /-- Once it sees `x`, adds a task to the group of `main`, and joins it. -/
  | adder (g x : Ptr)
  /-- Starts `raise x` and `passAfter x r` in its own group, then awaits it. -/
  | awaitTwo (g x r : Ptr)
  /-- Sets `x`, then one `Io.futexWait` and one `Io.checkCancel`; `r` gets both results. -/
  | waiter (stop : Bool) (w x r : Ptr)
  | idle
  /-- Adds 1 to `r`. -/
  | bump (r : Ptr)
  | setFlag (x : Ptr)
  /-- Finishes a group, then stores 1 in `r`. -/
  | finisher (how : How) (g r : Ptr)
  /-- Runs `finisher` in a new thread and joins it. -/
  | startsFinisher (how : How) (g r : Ptr)
  /-- `finisher` once it sees `x`. -/
  | finisherAfter (how : How) (g x r : Ptr)
  /-- Awaits a group, then sets `x`. -/
  | awaitThenSet (g x : Ptr)
  /-- Sets `x`, then stores 1 in `r` if it sees `y`. -/
  | setThenSee (x y r : Ptr)
  /-- Once it sees `x`, adds a task to the group and sets `y`; then `finisherAfter z`. -/
  | addAfter (g x y z r : Ptr)
  /-- Awaits its own group twice, each time with one task. `r` is 2 if the first await is canceled, else 1. -/
  | awaitsTwice (g r : Ptr)
  /-- Adds a task to a group, joins it and stores 1 in `r`. -/
  | addInside (g r : Ptr)
  /-- Once it sees `x` with the order `ord`, uses the group and stores 1 in `r`. -/
  | useAfter (ord : AtomicOrder) (u : Use) (g x r : Ptr)
  /-- Stores 1 in `r` if it sees `x`. -/
  | see (x r : Ptr)
  /-- Reads 8 bytes at `p`, then sets `y`. -/
  | readThenSet (p y : Ptr)
  /-- `readThenSet` once it sees `x`. -/
  | readAfter (p x y : Ptr)

abbrev M := CM Task Unit

def word (v : BitVec 32) : M Ptr := do
  let p ← callMC (alloc .heap 4 4)
  callMC (store 4 p v)
  pure p

def group : M Ptr := callMC (alloc .stack 16 8)

def set (x : Ptr) (ord : AtomicOrder := .release) : M Unit := atomicStoreC ord 4 x (1 : BitVec 32)

def isSet (x : Ptr) (ord : AtomicOrder := .acquire) : M Bool := do
  pure ((← atomicLoadC (n := 32) ord 4 x) == 1)

def concurrent (s : Points) (g : Ptr) (t : Task) : M Unit := discard (concurrentWith s g ⟨⟩ t)

def finish (s : Points) (g : Ptr) : How → M Unit
  | .await => discard (await s g ⟨⟩)
  | .cancel => cancel s g ⟨⟩

def thread (t : Task) : M ThreadId := do
  match ← spawnC t with
  | .ok u => pure u
  | .error _ => callMC (throw .deadlock) -- not with `SpawnPolicy.available`

def addJoined (s : Points) (g : Ptr) : M Unit := do
  let u ← thread .idle
  callMC (add s g u)
  joinC u

def use (s : Points) (g : Ptr) : Use → M Unit
  | .own how => do
    concurrent s g .idle
    finish s g how
  | .empty how => finish s g how
  | .add => addJoined s g

def readThenSet (p y : Ptr) : M Unit := do
  callMC (loadDiscardBytes 8 8 p)
  set y

def body (s : Points) : Task → M Unit
  | .canceledTo7 r => do
    if canceled (← checkCancelC ⟨⟩) then callMC (store 4 r (7 : BitVec 32))
  | .raise x => do
    if canceled (← checkCancelC ⟨⟩) then set x
  | .passAfter x r => do
    if ← isSet x then
      if !canceled (← checkCancelC ⟨⟩) then callMC (store 4 r (1 : BitVec 32))
  | .awaiter g x r => do
    concurrent s g (.canceledTo7 r)
    set x
    discard (await s g ⟨⟩)
  | .deferrer g x r => do
    deferWith s g ⟨⟩ (.raiseThenPoint x r)
    discard (await s g ⟨⟩)
  | .raiseThenPoint x r => do
    set x
    if canceled (← checkCancelC ⟨⟩) then callMC (store 4 r (7 : BitVec 32))
  | .adder g x => do
    if ← isSet x then addJoined s g
  | .awaitTwo g x r => do
    concurrent s g (.raise x)
    concurrent s g (.passAfter x r)
    discard (await s g ⟨⟩)
  | .waiter stop w x r => do
    set x
    stopIf stop do
      let first ← futexWaitCancelableC ⟨⟩ w (0 : BitVec 32)
      let second ← checkCancelC ⟨⟩
      callMC (store 4 r (BitVec.ofNat 32
        ((if canceled first then 2 else 0) + if canceled second then 1 else 0)))
  | .idle => pure ()
  | .bump r => do callMC (store 4 r ((← callMC (load (BitVec 32) 4 r)) + 1))
  | .setFlag x => set x
  | .finisher how g r => do
    finish s g how
    callMC (store 4 r (1 : BitVec 32))
  | .startsFinisher how g r => do joinC (← thread (.finisher how g r))
  | .finisherAfter how g x r => do
    if ← isSet x then
      finish s g how
      callMC (store 4 r (1 : BitVec 32))
  | .awaitThenSet g x => do
    discard (await s g ⟨⟩)
    set x
  | .setThenSee x y r => do
    set x
    if ← isSet y then callMC (store 4 r (1 : BitVec 32))
  | .addAfter g x y z r => do
    if ← isSet x then
      let u ← thread .idle
      callMC (add s g u)
      set y
      if ← isSet z then
        discard (await s g ⟨⟩)
        callMC (store 4 r (1 : BitVec 32))
  | .awaitsTwice g r => do
    concurrent s g .idle
    let first ← await s g ⟨⟩
    concurrent s g .idle
    discard (await s g ⟨⟩)
    callMC (store 4 r (if canceled first then 2 else 1 : BitVec 32))
  | .addInside g r => do
    addJoined s g
    callMC (store 4 r (1 : BitVec 32))
  | .useAfter ord u g x r => do
    if ← isSet x ord then
      use s g u
      callMC (store 4 r (1 : BitVec 32))
  | .see x r => do
    if ← isSet x then callMC (store 4 r (1 : BitVec 32))
  | .readThenSet p y => readThenSet p y
  | .readAfter p x y => do
    if ← isSet x then readThenSet p y

def dispatch (s : Points) (t : Task) : ConcM Task Unit := (body s t).run' ()

def result (r : Ptr) : M (BitVec 32) := callMC (load (BitVec 32) 4 r)

/-- `main` cancels the group of `t` once it has seen `x`, else awaits it. -/
def cancelOnceSeen (s : Points) (x r : Ptr) (t : Task) : M (BitVec 32) := do
  let g ← group
  concurrent s g t
  if ← isSet x then cancel s g ⟨⟩ else discard (await s g ⟨⟩)
  result r

/-- One task that a cancelation request may or may not reach in time. -/
def cancelResult (s : Points) : M (BitVec 32) := do
  let r ← word 0
  let g ← group
  concurrent s g (.canceledTo7 r)
  cancel s g ⟨⟩
  result r

/-- As `cancelResult`, for a deferred task: it runs only once the cancel took it. -/
def cancelDeferred (s : Points) : M (BitVec 32) := do
  let r ← word 0
  let g ← group
  deferWith s g ⟨⟩ (.canceledTo7 r)
  cancel s g ⟨⟩
  result r

/-- Two tasks: one acts on its request, the other passes a cancelation point after that. -/
def cancelOrder (firstRaises : Bool) (s : Points) : M (BitVec 32) := do
  let r ← word 0
  let x ← word 0
  let g ← group
  if firstRaises then
    concurrent s g (.raise x)
    concurrent s g (.passAfter x r)
  else
    concurrent s g (.passAfter x r)
    concurrent s g (.raise x)
  cancel s g ⟨⟩
  result r

/-- A task sets `x` and awaits its group; `main` cancels the task only after it has seen `x`. -/
def awaitForwards (s : Points) : M (BitVec 32) := do
  let r ← word 0
  let x ← word 0
  cancelOnceSeen s x r (.awaiter (← group) x r)

/-- As `awaitForwards`, but a deferred task sets `x`: it runs only once the await took it. -/
def awaitDeferred (s : Points) : M (BitVec 32) := do
  let r ← word 0
  let x ← word 0
  cancelOnceSeen s x r (.deferrer (← group) x r)

/-- A canceled awaiter requests its two tasks one after another. -/
def awaitOrder (s : Points) : M (BitVec 32) := do
  let r ← word 0
  let x ← word 0
  let own ← group
  let g ← group
  concurrent s g (.awaitTwo own x r)
  cancel s g ⟨⟩
  result r

/-- Another thread adds a task to the group of `main` once `main` has set `x`. The model rejects a
group that takes another thread's task (`Thread.join`), so the run where it does is `.illegal`. -/
def lateAdd (useAwait : Bool) (s : Points) : M (BitVec 32) := do
  let r ← word 0
  let x ← word 0
  let g ← group
  match ← spawnC (.adder g x) with
  | .error _ => pure 99
  | .ok u =>
    set x
    if useAwait then discard (await s g ⟨⟩) else cancel s g ⟨⟩
    joinC u
    result r

/-! ### Clients of the awaiter

A deferred task runs only once an await or a cancel has taken it, so it is inside that call. -/

/-- While `main` waits for its group, a task of the group starts a thread that finishes it too. -/
def twoAwaiters (first second : How) (s : Points) : M (BitVec 32) := do
  let r ← word 0
  let g ← group
  deferWith s g ⟨⟩ (.startsFinisher second g r)
  finish s g first
  result r

/-- A task finishes its own group while `main` does. -/
def insideTask (first second : How) (s : Points) : M (BitVec 32) := do
  let r ← word 0
  let g ← group
  deferWith s g ⟨⟩ (.finisher second g r)
  finish s g first
  result r

/-- Another thread finishes the group once the only task is at its end: `main`'s call may have returned
(1) or not. -/
def tasksEnded (first second : How) (s : Points) : M (BitVec 32) := do
  let r ← word 0
  let x ← word 0
  let g ← group
  let u ← thread (.finisherAfter second g x r)
  deferWith s g ⟨⟩ (.setFlag x)
  finish s g first
  joinC u
  result r

/-- Another thread adds a task to the group once the task of `main` runs, and awaits it once `main` is
done with its call. The result has 1 if it got there, and 2 if the first task saw the new one
added, so that `main`'s call had not returned. -/
def addWhileAwaited (first : How) (s : Points) : M (BitVec 32) := do
  let r ← word 0
  let q ← word 0
  let x ← word 0
  let y ← word 0
  let z ← word 0
  let g ← group
  let u ← thread (.addAfter g x y z r)
  deferWith s g ⟨⟩ (.setThenSee x y q)
  finish s g first
  set z
  joinC u
  pure ((← result q) * 2 + (← result r))

/-- A task adds another one to its group while `main` waits for the group. -/
def addInside (first : How) (s : Points) : M (BitVec 32) := do
  let r ← word 0
  let g ← group
  deferWith s g ⟨⟩ (.addInside g r)
  finish s g first
  result r

/-- `main` uses its group again after each call, also a call without a task. -/
def again (first second : How) (s : Points) : M (BitVec 32) := do
  let r ← word 0
  let g ← group
  for how in [first, second] do
    concurrent s g (.bump r)
    finish s g how
    finish s g how
  result r

/-- A task uses its group again after an await that may have been canceled. -/
def againAfterCanceled (s : Points) : M (BitVec 32) := do
  let r ← word 0
  let own ← group
  let g ← group
  concurrent s g (.awaitsTwice own r)
  cancel s g ⟨⟩
  result r

/-- Two threads finish a group without a task. -/
def emptyGroup (first second : How) (s : Points) : M (BitVec 32) := do
  let r ← word 0
  let g ← group
  let u ← thread (.finisher second g r)
  finish s g first
  joinC u
  result r

/-- A thread awaits the group before it has a task, and ends that await while `main` is the group's
awaiter. A task that sees it ended awaits the group: `main` still is. -/
def emptyAwaitEnds (first : How) (s : Points) : M (BitVec 32) := do
  let r ← word 0
  let x ← word 0
  let g ← group
  let u ← thread (.awaitThenSet g x)
  deferWith s g ⟨⟩ (.finisherAfter .await g x r)
  finish s g first
  joinC u
  result r

/-! ### Clients of the accesses to the group's bytes -/

/-- `main` uses a group and sets a flag; the thread that sees it uses the group too. With the order
`relaxed` the flag gives no happens-before edge. -/
def handOver (relaxed : Bool) (first second : Use) (s : Points) : M (BitVec 32) := do
  let r ← word 0
  let x ← word 0
  let g ← group
  let u ← thread (.useAfter (if relaxed then .relaxed else .acquire) second g x r)
  use s g first
  set x (if relaxed then .relaxed else .release)
  joinC u
  result r

/-- `main` stores `Io.Group.init` in the group while its task runs. -/
def resetEarly (s : Points) : M (BitVec 32) := do
  let r ← word 0
  let x ← word 0
  let g ← group
  concurrent s g (.see x r)
  callMC (store 8 g IoGroup.init)
  set x
  discard (await s g ⟨⟩)
  result r

/-- `main` reads the token once it has seen the last thing that the task does, but not its end. -/
def readAtEnd (s : Points) : M (BitVec 32) := do
  let r ← word 0
  let x ← word 0
  let g ← group
  concurrent s g (.setFlag x)
  if ← isSet x then
    callMC (loadDiscardBytes 8 8 g)
    callMC (store 4 r (1 : BitVec 32))
  discard (await s g ⟨⟩)
  result r

/-- Another thread reads the token while `main` adds a task to the group; later both know of the read. -/
def readBesideAdd (s : Points) : M (BitVec 32) := do
  let r ← word 0
  let y ← word 0
  let g ← group
  let u ← thread (.readThenSet g y)
  concurrent s g (.see y r)
  discard (isSet y)
  discard (await s g ⟨⟩)
  joinC u
  result r

/-- Another thread reads the word at offset `off` of the group after `main` has added a task; the task
may know of the read, `main` does not. -/
def readBesideAwait (off : Int) (s : Points) : M (BitVec 32) := do
  let r ← word 0
  let x ← word 0
  let y ← word 0
  let g ← group
  let u ← thread (.readAfter (g.add off) x y)
  concurrent s g (.see y r)
  set x
  discard (await s g ⟨⟩)
  joinC u
  result r

/-- The group's block has ended before the call. -/
def deadGroup (how : How) (s : Points) : M (BitVec 32) := do
  let g ← group
  callMC (free g)
  finish s g how
  pure 0

/-- The group's block has 8 bytes. -/
def shortGroup (how : How) (s : Points) : M (BitVec 32) := do
  let g ← callMC (alloc .stack 8 8)
  use s g (.own how)
  pure 0

/-- The first test of `Io.futexWait` without (`stop = false`, the model) and with a scheduling
point before it: `r` gets 2 if the wait is canceled, plus 1 if the next point is. -/
def waitCanceled (stop : Bool) (w : BitVec 32) (s : Points) : M (BitVec 32) := do
  let r ← word 9
  let x ← word 0
  let g ← group
  concurrent s g (.waiter stop (← word w) x r)
  if ← isSet x then cancel s g ⟨⟩ else discard (await s g ⟨⟩)
  result r

/-! ## Every schedule -/

/-- The next prefix of choices in depth-first order; `none` after the last one. -/
def next (pre opts : Array Nat) : Option (Array Nat) := Id.run do
  let mut i := opts.size
  while i > 0 do
    i := i - 1
    let c := pre.getD i 0
    if c + 1 < opts[i]! then
      return some (((Array.range i).map fun j => pre.getD j 0).push (c + 1))
  return none

def render : Sched.Out (BitVec 32) → String
  | none => "no result"
  | some (.error e) => reprStr e
  | some (.ok (v, _)) => toString v.toNat

/-- The sorted set of results of `client` under every schedule, and the number of schedules. -/
def outcomes (s : Points) (client : Points → M (BitVec 32)) : IO (List String × Nat) := do
  let main := (client s).run' ()
  let mut pre := #[]
  let mut seen : List String := []
  let mut runs := 0
  repeat
    let p := pre
    let (r, opts) := Sched.runTrace ⟨.any, .available⟩ (dispatch s) 200 (fun i => p.getD i 0) main {}
    runs := runs + 1
    let v := render r
    unless seen.contains v do seen := v :: seen
    match next pre opts with
    | some q => pre := q
    | none => return (seen.mergeSort, runs)
    if runs > 3000000 then throw (IO.userError "the search did not end")
  return (seen, runs)

def expect (name : String) (s : Points) (client : Points → M (BitVec 32)) (want : List String) :
    IO Unit := do
  let (got, runs) ← outcomes s client
  IO.println s!"{name}: {got} ({runs} schedules)"
  unless got == want do throw (IO.userError s!"{name}: expected {want}")

def illegal : String := reprStr Error.illegal

/-- The model, and the model before the scheduling points: every client lost a result. -/
def model : IO Unit := do
  for (name, client, all, old) in ([
      ("cancelResult", cancelResult, ["0", "7"], ["7"]),
      ("cancelDeferred", cancelDeferred, ["0", "7"], ["7"]),
      ("cancelOrder", cancelOrder true, ["0", "1"], ["0"]),
      ("cancelOrder, other spawn order", cancelOrder false, ["0", "1"], ["0"]),
      ("awaitForwards", awaitForwards, ["0", "7"], ["0"]),
      ("awaitDeferred", awaitDeferred, ["0", "7"], ["0"]),
      ("awaitOrder", awaitOrder, ["0", "1"], ["0"]),
      ("lateAdd to a cancel", lateAdd false, ["0", illegal], ["0"]),
      ("lateAdd to an await", lateAdd true, ["0", illegal], ["0"])] :
      List (String × (Points → M (BitVec 32)) × List String × List String)) do
    expect name {} client all
    expect s!"{name}, before" before client old

/-- `Io.futexWait` needs no scheduling point before its first test: one more adds no result. -/
def waits : IO Unit := do
  for (w, want) in [((0 : BitVec 32), ["0", "1", "2", reprStr Error.deadlock]),
      (1, ["0", "1", "2"])] do
    expect s!"waitCanceled {w.toNat}" {} (waitCanceled false w) want
    expect s!"waitCanceled {w.toNat}, one more stop" {} (waitCanceled true w) want

def hows : List How := [.await, .cancel]

/-- For each of the two calls. -/
def each (name : String) (s : Points) (client : How → Points → M (BitVec 32)) (want : List String) :
    IO Unit := do
  for a in hows do expect s!"{name}, {a.name}" s (client a) want

/-- For each pair of the two calls. -/
def pairs (name : String) (s : Points) (client : How → How → Points → M (BitVec 32))
    (want : List String) : IO Unit := do
  for a in hows do each s!"{name}, {a.name}" s (client a) want

/-- The group's awaiter: what std stops at an assertion is `.illegal`, and the correct clients have
the results that they have without it. -/
def awaiters : IO Unit := do
  for (name, client, all, old) in ([
      ("twoAwaiters", twoAwaiters, [illegal], ["1"]),
      ("insideTask", insideTask, [illegal], ["1"]),
      ("tasksEnded", tasksEnded, ["0", illegal], ["0", "1"]),
      ("again", again, ["2"], ["2"]),
      ("emptyGroup", emptyGroup, ["1"], ["1"])] :
      List (String × (How → How → Points → M (BitVec 32)) × List String × List String)) do
    pairs name {} client all
    pairs s!"{name}, no awaiter" noAwaiter client old
  each "addWhileAwaited" {} addWhileAwaited ["0", illegal]
  each "addWhileAwaited, no awaiter" noAwaiter addWhileAwaited ["0", "1", "3", illegal]
  each "addInside" {} addInside [illegal]
  each "emptyAwaitEnds" {} emptyAwaitEnds [illegal]
  each "emptyAwaitEnds, no awaiter" noAwaiter emptyAwaitEnds ["0", "1", illegal]
  for s in [{}, noAwaiter] do expect "againAfterCanceled" s againAfterCanceled ["1", "2"]

/-- Each mutant drops one clause of the awaiter. The named client then has other results than in
`awaiters`, so that check rejects the mutant. -/
def awaiterMutants : IO Unit := do
  pairs "awaiter-not-recorded" noAwaiter twoAwaiters ["1"]
  pairs "take-ignores-awaiter" { clauses := { takeChecks := false } } twoAwaiters ["1"]
  each "add-ignores-awaiter" { clauses := { addChecks := false } } addInside ["1"]
  each "empty-group-awaited" { clauses := { emptyFree := false } } (emptyGroup · .await) ["1", illegal]
  pairs "awaiter-never-ends" { clauses := { ends := .never } } again [illegal]
  pairs "awaiter-ends-before-joins" { clauses := { ends := .beforeJoins } } twoAwaiters ["1"]
  expect "awaiter-kept-on-cancel" { clauses := { ends := .unlessCanceled } } againAfterCanceled
    ["1", illegal]
  each "any-end-clears-awaiter" { clauses := { ends := .anyThread } } emptyAwaitEnds
    ["1", illegal]
  IO.println "awaiter mutants: each changed a result"

/-- The accesses to the group's bytes: two uses without a happens-before edge race when one of them has a
plain access, and the model without the accesses accepts them. The atomic ones alone do not race. -/
def races : IO Unit := do
  let own := hows.map Use.own
  let load := hows.map Use.empty
  let add := [Use.add]
  for (first, second) in own.flatMap (fun a => (own ++ load ++ add).map (a, ·)) ++
      load.flatMap (fun a => own.map (a, ·)) do
    let name := s!"handOver, {first.name}, {second.name}"
    expect name {} (handOver true first second) ["0", illegal]
    expect s!"{name}, no accesses" noAwaiter (handOver true first second) ["0", "1"]
    expect s!"{name}, synchronized" {} (handOver false first second) ["0", "1"]
  for (first, second) in load.flatMap (fun a => (load ++ add).map (a, ·)) ++ [(Use.add, Use.add)] do
    expect s!"handOver, {first.name}, {second.name}" {} (handOver true first second) ["0", "1"]
  for (name, client, all, old) in ([
      ("resetEarly", resetEarly, [illegal], ["0", "1"]),
      ("readAtEnd", readAtEnd, ["0", illegal], ["0", "1"]),
      ("readBesideAdd", readBesideAdd, [illegal], ["0", "1"]),
      ("readBesideAwait, token", readBesideAwait 0, ["0", illegal], ["0", "1"]),
      ("readBesideAwait, state", readBesideAwait 8, ["0", illegal], ["0", "1"]),
      ("deadGroup, await", deadGroup .await, [illegal], ["0"]),
      ("deadGroup, cancel", deadGroup .cancel, [illegal], ["0"]),
      ("shortGroup, await", shortGroup .await, [illegal], ["0"]),
      ("shortGroup, cancel", shortGroup .cancel, [illegal], ["0"])] :
      List (String × (Points → M (BitVec 32)) × List String × List String)) do
    expect name {} client all
    expect s!"{name}, no accesses" noAwaiter client old

/-- Each mutant drops one access, or the edge from a task's end to the awaiter. The named client then
has other results than in `races` and `awaiters`. -/
def accessMutants : IO Unit := do
  let without (a : Accesses) : Points := { clauses := { accesses := a } }
  expect "add-not-counted" (without { count := false }) readBesideAdd ["1", illegal]
  expect "task-start-not-recorded" (without { start := false }) resetEarly ["1", illegal]
  expect "empty-load-not-recorded" (without { load := false })
    (handOver true (.own .await) (.empty .await)) ["0", "1"]
  expect "take-flag-not-recorded" (without { flag := false }) (readBesideAwait 0) ["0", "1", illegal]
  expect "take-state-not-recorded" (without { state := false }) (readBesideAwait 8) ["0", "1"]
  expect "task-end-not-recorded" (without { leave := false }) readAtEnd ["0", "1"]
  expect "task-end-not-seen" (without { sees := false }) againAfterCanceled [illegal]
  expect "clear-not-recorded" (without { clear := false })
    (handOver true (.own .await) (.empty .await)) ["0", "1"]
  IO.println "access mutants: each changed a result"

/-- Each mutant drops one scheduling point, or the free order of the requests. The named client
then has only the results `old`, so the check of `model` rejects the mutant. -/
def mutants : IO Unit := do
  expect "await-take-no-stop" { awaitTake := false } (lateAdd true) ["0"]
  expect "await-test-no-stop" { awaitTest := false } awaitDeferred ["0"]
  expect "cancel-take-no-stop" { cancelTake := false } (lateAdd false) ["0"]
  expect "request-no-stop" { requests := .noStop } cancelDeferred ["7"]
  expect "requests-together" { requests := .together } (cancelOrder true) ["0"]
  expect "requests-in-spawn-order" { requests := .spawnOrder } (cancelOrder false) ["0"]
  IO.println "scheduling point mutants: each lost a result"

/-- The run of `handOver true (.own .await) (.own .await)` under one schedule in which the second thread
sees the flag: the value in `r`, or whether the run is `.illegal`. -/
def racyRun (s : Points) : Except Bool Nat :=
  match (Sched.runTrace ⟨.any, .available⟩ (dispatch s) 200 (fun i => #[0, 0, 2].getD i 0)
      ((handOver true (.own .await) (.own .await) s).run' ()) {}).1 with
  | some (.ok (v, _)) => .ok v.toNat
  | some (.error .illegal) => .error true
  | _ => .error false

/-- **The finding, by the kernel**: the model without the accesses accepts two awaits whose accesses to
the group race natively (`races.zig`). -/
theorem racy_accepted_before : racyRun noAwaiter = .ok 1 := by decide +kernel

/-- The model rejects them. -/
theorem racy_rejected : racyRun {} = .error true := by decide +kernel

def main : IO Unit := do
  model
  waits
  mutants
  awaiters
  awaiterMutants
  races
  accessMutants

end Cancel.Schedules

def main : IO Unit := Cancel.Schedules.main
