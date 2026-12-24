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
them the operations are the model's (`await_model`, `cancel_model`, `add_model`), and each mutant drops
one: a scheduling point less loses results; a clause less accepts a program that std stops at an
assertion, or rejects a correct one. `before` is the model without any of them, `noAwaiter` the one
without the clauses.

`native.zig` has the clients `cancelResult`, `cancelOrder` and `awaitForwards` as Zig code, `awaiters.zig`
the ones of the awaiter.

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

structure Points where
  awaitTake : Bool := true
  awaitTest : Bool := true
  cancelTake : Bool := true
  requests : Requests := .anyOrder
  clauses : Clauses := {}

/-- The model without the group's awaiter. -/
def noAwaiter : Points := { clauses := { recorded := false } }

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

def take (s : Points) (g : Ptr) : MemM (Array ThreadId) := do
  let m ← get
  if s.clauses.takeChecks && m.groupAwaited g then throw .illegal
  let tids := m.groupTasks g
  let awaiter : Array (Ptr × GroupEntry) :=
    if !s.clauses.recorded || (s.clauses.emptyFree && tids.isEmpty) then #[] else #[(g, .awaiter m.current)]
  let others := m.groups.filter (·.1 != g)
  set { m with scOff := m.scOffIf true, groups := others ++ awaiter }
  pure tids

def add (s : Points) (g : Ptr) (tid : ThreadId) : MemM Unit := do
  let m ← get
  if s.clauses.addChecks && m.groupAwaited g then throw .illegal
  set { m with scOff := m.scOffIf true, groups := m.groups.push (g, .task tid) }

/-- The end of the awaiter right after the take, in the mutant that has it there. -/
def doneEarly (s : Points) (g : Ptr) : MemM Unit :=
  match s.clauses.ends with
  | .beforeJoins => Thread.groupDone g
  | _ => pure ()

def done (s : Points) (g : Ptr) (canceled : Bool) : MemM Unit :=
  match s.clauses.ends with
  | .afterJoins => Thread.groupDone g
  | .anyThread => modify fun m =>
    { m with groups := m.groups.filter fun e => !(e.1 == g && e.2.isAwaiter) }
  | .unlessCanceled => if canceled then pure () else Thread.groupDone g
  | .beforeJoins | .never => pure ()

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
    callMC (done s g (canceled r))
    pure r

def cancel (s : Points) (g : Ptr) (_ : Io) : CM Tgt σ Unit :=
  stopIf s.cancelTake do
    let tids ← callMC (do let tids ← take s g; doneEarly s g; pure tids)
    request tids.toList s.requests
    for tid in tids do joinC tid
    callMC (Thread.dropCancels tids)
    callMC (done s g false)

theorem awaitTask_model : ∀ tids, (awaitTask {} tids : CM Tgt σ _) = groupAwaitTaskC tids
  | [] => rfl
  | tid :: rest => by simp only [awaitTask, groupAwaitTaskC, awaitTask_model rest]; rfl

theorem take_model (g : Ptr) :
    (do let tids ← take {} g; doneEarly {} g; pure tids) = Thread.groupTake g := by
  have h : take {} g = Thread.groupTake g := rfl
  simp only [h, doneEarly, pure_bind, bind_pure]

theorem done_model (g : Ptr) (canceled : Bool) : done {} g canceled = Thread.groupDone g := rfl

/-- With every scheduling point and clause, the parametric operations are the model's. -/
theorem await_model (g : Ptr) (io : Io) : (await {} g io : CM Tgt σ _) = groupAwaitC g io := by
  simp only [await, take_model, done_model, stopIf, awaitTask_model, groupAwaitC, bind_assoc]

theorem cancel_model (g : Ptr) (io : Io) : (cancel {} g io : CM Tgt σ _) = groupCancelC g io := by
  simp only [cancel, take_model, done_model]; rfl

theorem add_model (g : Ptr) (tid : ThreadId) : add {} g tid = Thread.groupAdd g tid := rfl

/-! ## The clients

`r` is the plain result word, `x` a flag that tasks use to tell each other what they did. -/

/-- The two calls that wait for a group. -/
inductive How where
  | await
  | cancel

def How.name : How → String
  | .await => "await"
  | .cancel => "cancel"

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
  /-- Once it sees `x`, starts `canceledTo7 r` in the group of `main`, and awaits it. -/
  | adder (g x r : Ptr)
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

abbrev M := CM Task Unit

def word (v : BitVec 32) : M Ptr := do
  let p ← callMC (alloc .heap 4 4)
  callMC (store 4 p v)
  pure p

def group : M Ptr := callMC (alloc .stack 16 8)

def set (x : Ptr) : M Unit := atomicStoreC .release 4 x (1 : BitVec 32)

def isSet (x : Ptr) : M Bool := do
  pure ((← atomicLoadC (n := 32) .acquire 4 x) == 1)

def concurrent (g : Ptr) (t : Task) : M Unit := discard (groupConcurrentC g ⟨⟩ t)

def finish (s : Points) (g : Ptr) : How → M Unit
  | .await => discard (await s g ⟨⟩)
  | .cancel => cancel s g ⟨⟩

def thread (t : Task) : M ThreadId := do
  match ← spawnC t with
  | .ok u => pure u
  | .error _ => callMC (throw .deadlock) -- not with `SpawnPolicy.available`

def body (s : Points) : Task → M Unit
  | .canceledTo7 r => do
    if canceled (← checkCancelC ⟨⟩) then callMC (store 4 r (7 : BitVec 32))
  | .raise x => do
    if canceled (← checkCancelC ⟨⟩) then set x
  | .passAfter x r => do
    if ← isSet x then
      if !canceled (← checkCancelC ⟨⟩) then callMC (store 4 r (1 : BitVec 32))
  | .awaiter g x r => do
    concurrent g (.canceledTo7 r)
    set x
    discard (await s g ⟨⟩)
  | .deferrer g x r => do
    groupDeferC g ⟨⟩ (.raiseThenPoint x r)
    discard (await s g ⟨⟩)
  | .raiseThenPoint x r => do
    set x
    if canceled (← checkCancelC ⟨⟩) then callMC (store 4 r (7 : BitVec 32))
  | .adder g x r => do
    if ← isSet x then
      concurrent g (.canceledTo7 r)
      discard (await s g ⟨⟩)
  | .awaitTwo g x r => do
    concurrent g (.raise x)
    concurrent g (.passAfter x r)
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
    concurrent g .idle
    let first ← await s g ⟨⟩
    concurrent g .idle
    discard (await s g ⟨⟩)
    callMC (store 4 r (if canceled first then 2 else 1 : BitVec 32))

def dispatch (s : Points) (t : Task) : ConcM Task Unit := (body s t).run' ()

def result (r : Ptr) : M (BitVec 32) := callMC (load (BitVec 32) 4 r)

/-- `main` cancels the group of `t` once it has seen `x`, else awaits it. -/
def cancelOnceSeen (s : Points) (x r : Ptr) (t : Task) : M (BitVec 32) := do
  let g ← group
  concurrent g t
  if ← isSet x then cancel s g ⟨⟩ else discard (await s g ⟨⟩)
  result r

/-- One task that a cancelation request may or may not reach in time. -/
def cancelResult (s : Points) : M (BitVec 32) := do
  let r ← word 0
  let g ← group
  concurrent g (.canceledTo7 r)
  cancel s g ⟨⟩
  result r

/-- As `cancelResult`, for a deferred task: it runs only once the cancel took it. -/
def cancelDeferred (s : Points) : M (BitVec 32) := do
  let r ← word 0
  let g ← group
  groupDeferC g ⟨⟩ (.canceledTo7 r)
  cancel s g ⟨⟩
  result r

/-- Two tasks: one acts on its request, the other passes a cancelation point after that. -/
def cancelOrder (firstRaises : Bool) (s : Points) : M (BitVec 32) := do
  let r ← word 0
  let x ← word 0
  let g ← group
  if firstRaises then
    concurrent g (.raise x)
    concurrent g (.passAfter x r)
  else
    concurrent g (.passAfter x r)
    concurrent g (.raise x)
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
  concurrent g (.awaitTwo own x r)
  cancel s g ⟨⟩
  result r

/-- Another thread adds a task to the group of `main` once `main` has set `x`. The model rejects a
group that takes another thread's task (`Thread.join`), so the run where it does is `.illegal`. -/
def lateAdd (useAwait : Bool) (s : Points) : M (BitVec 32) := do
  let r ← word 0
  let x ← word 0
  let g ← group
  match ← spawnC (.adder g x r) with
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
  groupDeferC g ⟨⟩ (.startsFinisher second g r)
  finish s g first
  result r

/-- A task finishes its own group while `main` does. -/
def insideTask (first second : How) (s : Points) : M (BitVec 32) := do
  let r ← word 0
  let g ← group
  groupDeferC g ⟨⟩ (.finisher second g r)
  finish s g first
  result r

/-- Another thread finishes the group once the only task is at its end: `main`'s call may have returned
(1) or not. -/
def tasksEnded (first second : How) (s : Points) : M (BitVec 32) := do
  let r ← word 0
  let x ← word 0
  let g ← group
  let u ← thread (.finisherAfter second g x r)
  groupDeferC g ⟨⟩ (.setFlag x)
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
  groupDeferC g ⟨⟩ (.setThenSee x y q)
  finish s g first
  set z
  joinC u
  pure ((← result q) * 2 + (← result r))

/-- `main` uses its group again after each call, also a call without a task. -/
def again (first second : How) (s : Points) : M (BitVec 32) := do
  let r ← word 0
  let g ← group
  for how in [first, second] do
    concurrent g (.bump r)
    finish s g how
    finish s g how
  result r

/-- A task uses its group again after an await that may have been canceled. -/
def againAfterCanceled (s : Points) : M (BitVec 32) := do
  let r ← word 0
  let own ← group
  let g ← group
  concurrent g (.awaitsTwice own r)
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
  groupDeferC g ⟨⟩ (.finisherAfter .await g x r)
  finish s g first
  joinC u
  result r

/-- The first test of `Io.futexWait` without (`stop = false`, the model) and with a scheduling
point before it: `r` gets 2 if the wait is canceled, plus 1 if the next point is. -/
def waitCanceled (stop : Bool) (w : BitVec 32) (s : Points) : M (BitVec 32) := do
  let r ← word 9
  let x ← word 0
  let g ← group
  concurrent g (.waiter stop (← word w) x r)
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
      ("tasksEnded", tasksEnded, ["0", "1", illegal], ["0", "1"]),
      ("again", again, ["2"], ["2"]),
      ("emptyGroup", emptyGroup, ["1"], ["1"])] :
      List (String × (How → How → Points → M (BitVec 32)) × List String × List String)) do
    pairs name {} client all
    pairs s!"{name}, no awaiter" noAwaiter client old
  each "addWhileAwaited" {} addWhileAwaited ["0", "1", illegal]
  each "addWhileAwaited, no awaiter" noAwaiter addWhileAwaited ["0", "1", "3", illegal]
  each "emptyAwaitEnds" {} emptyAwaitEnds ["0", illegal]
  each "emptyAwaitEnds, no awaiter" noAwaiter emptyAwaitEnds ["0", "1", illegal]
  for s in [{}, noAwaiter] do expect "againAfterCanceled" s againAfterCanceled ["1", "2"]

/-- Each mutant drops one clause of the awaiter. The named client then has other results than in
`awaiters`, so that check rejects the mutant. -/
def awaiterMutants : IO Unit := do
  pairs "awaiter-not-recorded" { clauses := { recorded := false } } twoAwaiters ["1"]
  pairs "take-ignores-awaiter" { clauses := { takeChecks := false } } twoAwaiters ["1"]
  each "add-ignores-awaiter" { clauses := { addChecks := false } } addWhileAwaited
    ["0", "1", "3", illegal]
  each "empty-group-awaited" { clauses := { emptyFree := false } } (emptyGroup · .await) ["1", illegal]
  pairs "awaiter-never-ends" { clauses := { ends := .never } } again [illegal]
  pairs "awaiter-ends-before-joins" { clauses := { ends := .beforeJoins } } tasksEnded ["0", "1"]
  expect "awaiter-kept-on-cancel" { clauses := { ends := .unlessCanceled } } againAfterCanceled
    ["1", illegal]
  each "any-end-clears-awaiter" { clauses := { ends := .anyThread } } emptyAwaitEnds
    ["0", "1", illegal]
  IO.println "awaiter mutants: each changed a result"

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

def main : IO Unit := do
  model
  waits
  mutants
  awaiters
  awaiterMutants

end Cancel.Schedules

def main : IO Unit := Cancel.Schedules.main
