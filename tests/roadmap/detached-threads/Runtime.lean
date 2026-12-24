import ZigLean.Conc.Call
import ZigLean.Conc.Sched

/-!
# Detached threads and join handles: run-level witnesses (C07)

The all-schedules results are kernel theorems: `Proofs/Models/Detach/Worker.lean` (a detached worker
that owns and frees its heap buffer) and `Proofs/Models/Detach/Transfer.lean` (a handle that is joined
by a thread that did not spawn its target), over the model rules of `ZigLean/Conc/Detach.lean`. This
file pins, by kernel evaluation of `Sched.run`, what the model accepts and rejects. `every p main` runs
`main` under each sequence of the oracle's choices; the other witnesses name their schedule.

1. **Stack data.** `launch` keeps a 4-byte stack local, spawns a reader with its address,
   detaches the reader, yields once and exits its frame (frees the block). `main` goes on
   after `launch` returns. A schedule where the reader runs before the frame exit reads `5`;
   one where it runs after reads a dead block: `.illegal`. A schedule where `main` ends first
   ends the run (the process exit) before the reader reads.
2. **Any holder consumes.** A thread that did not spawn `a` joins or detaches it: accepted, with the
   join edge to the thread that joined.
3. **Consumed once.** A second join or detach by any thread is `.illegal`, also while the first join
   waits; so are a self-join and a circle of joins.
4. **The spawn happens before.** A handle that reaches its consumer through a relaxed atomic is
   `.illegal`, through release/acquire it is right.
5. **No handle is lost.** `main`'s end is `.illegal` if a thread is neither joined nor detached,
   whichever thread spawned it.
6. **The end of a block** races with an access of a thread that another thread joined.
7. **A group belongs to the spawner of its tasks** (THR-04): an await or a cancel by another thread is
   `.illegal`, and nobody awaits a group with tasks of two threads. Two awaits at the same time are
   not always found (`two_awaits_missed`, a known gap).

`mutations.py` changes the model's rules and requires the named theorems to fail. No `native_decide` is
used.
-/

open Zig

namespace Detach.Runtime

inductive Tgt where
  /-- Reads the `u32` at `p`. -/
  | reader (p : Ptr)
  /-- Ends at once. -/
  | idle
  /-- Sleeps at the futex `p`, which nobody wakes. -/
  | sleep (p : Ptr)
  /-- Stores `5` at `p`. -/
  | write (p : Ptr)
  /-- Joins the handle `h`. -/
  | join (h : ThreadId)
  /-- Detaches the handle `h`. -/
  | detach (h : ThreadId)
  /-- Takes the handle `h` and ends. -/
  | drop (h : ThreadId)
  /-- Yields, then joins `h`. -/
  | later (h : ThreadId)
  /-- Reads a handle at `p` with the order `o`, and joins it if there is one. -/
  | take (o : AtomicOrder) (p : Ptr)
  /-- Spawns a thread and ends without consuming the handle. -/
  | leaver
  /-- Awaits the group `g`. -/
  | await (g : Ptr)
  /-- Cancels the group `g`. -/
  | cancel (g : Ptr)
  /-- Spawns a task in the group `g`, and awaits it if `aw`. -/
  | addTo (g : Ptr) (aw : Bool)

def mem {α : Type} (x : MemM α) : ConcM Tgt α := ConcM.liftMem x
def yield : ConcM Tgt Unit := ConcM.sync (Tgt := Tgt) .yield
/-- `joinC` without locals. -/
def join (h : ThreadId) : ConcM Tgt Unit := Prod.fst <$> (joinC h : CM Tgt Unit Unit).run ()
def detach (h : ThreadId) : ConcM Tgt Unit := mem (Thread.detach h)
def spawn (t : Tgt) : ConcM Tgt ThreadId := do
  match ← ConcM.sync (.spawn t) with
  | .ok c => pure c
  | .error _ => throw .unspecified

/-- One task in the group `g`, with a thread of its own. -/
def add (g : Ptr) : ConcM Tgt Unit := do
  let _ ← (groupConcurrentC g ⟨⟩ .idle : CM Tgt Unit _).run ()
def await (g : Ptr) : ConcM Tgt Unit := do
  let _ ← (groupAwaitC g ⟨⟩ : CM Tgt Unit _).run ()
def cancel (g : Ptr) : ConcM Tgt Unit := do
  let _ ← (groupCancelC g ⟨⟩ : CM Tgt Unit _).run ()

def dispatch : Tgt → ConcM Tgt Unit
  | .reader p => do let _ ← mem (load (BitVec 32) 4 p); pure ()
  | .idle | .drop _ => pure ()
  | .sleep p => do let _ ← ConcM.sync (Tgt := Tgt) (.wait p 0 false); pure ()
  | .write p => mem (store 4 p (5 : BitVec 32))
  | .join h => join h
  | .detach h => detach h
  | .later h => do yield; join h
  | .take o p => do
    let v : BitVec 64 ← mem (atomicLoadAt 0 o 8 p)
    if v = 0 then pure () else join v.toNat
  | .leaver => do let _ ← spawn .idle; pure ()
  | .await g => await g
  | .cancel g => cancel g
  | .addTo g aw => do add g; if aw then await g

/-- The outcome of a run: `ok` with its value, `.illegal`, a deadlock, another error or no result. -/
inductive Out where
  | ok (v : Nat) | illegal | deadlock | other | none
  deriving DecidableEq

def classify : Option (Except Error (Nat × Mem)) → Out
  | some (.ok (v, _)) => .ok v
  | some (.error .illegal) => .illegal
  | some (.error .deadlock) => .deadlock
  | some (.error _) => .other
  | none => .none

/-- The oracle that picks option `cs[i]` at choice `i` (modulo the number of options) and the
first option afterwards. Choice 0 is `main`'s first turn, the only option. -/
def pick (cs : List Nat) : Nat → Nat := fun i => cs.getD i 0

/-- The outcome of `main` under `pick cs`, and the number of options at each choice. -/
def trace (main : ConcM Tgt Nat) (cs : List Nat) : Out × List Nat :=
  let r := Sched.runTrace ⟨.any, .available⟩ dispatch 30 (pick cs) main {}
  (classify r.1, r.2.toList)

def run (cs : List Nat) (main : ConcM Tgt Nat) : Out := (trace main cs).1

/-- Every schedule: the run of the prefix `cs` (option 0 afterwards), then each run that takes
another option at a later choice. `.none` if the bound on the choices that differ is too small. -/
def explore (main : ConcM Tgt Nat) : Nat → List Nat → List Out
  | 0, _ => [.none]
  | n + 1, cs =>
    match trace main cs with
    | (r, tr) => r :: next (explore main n) cs (tr.drop cs.length)
where
  /-- The other options at each choice after `cs`, whose option counts are the list. -/
  next (go : List Nat → List Out) (cs : List Nat) : List Nat → List Out
    | [] => []
    | k :: ks => (List.range (k - 1)).flatMap (fun c => go (cs ++ [c + 1])) ++ next go (cs ++ [0]) ks

/-- Each schedule of `main` has the outcome `r`. -/
def every (r : Out) (main : ConcM Tgt Nat) : Bool := (explore main 12 []).all (· == r)

/-! ## 1. Stack data dies with the frame -/

/-- A frame with a stack local whose address a detached reader captured. -/
def launch : ConcM Tgt Unit := do
  let x ← mem (allocStack 4 4)
  mem (store 4 x (5 : BitVec 32))
  let w ← spawn (.reader x)
  detach w
  yield
  mem (free x)

def stackMain : ConcM Tgt Nat := do
  launch
  yield
  yield
  pure 0

/-- The reader runs before the frame exit: it reads the live local, but the detach gives no
happens-before edge (`ThreadRec.released`), so the frame exit (a write of the block, audit #3)
races with that read. -/
theorem stack_read_before_exit : run [0, 1] stackMain = .illegal := by decide +kernel

/-- The reader runs after the frame exit: a use after free. -/
theorem stack_read_after_exit : run [0, 0, 1] stackMain = .illegal := by decide +kernel

/-- `main` ends before the reader runs: the run (the process) ends. -/
theorem stack_main_ends_first : run [0, 0, 0] stackMain = .ok 0 := by decide +kernel

/-! ## 2. Any holder may consume the handle -/

/-- `main` spawns the writer, `B` joins it, `main` joins `B` and reads what the writer wrote: the two
join edges order the read after the write. -/
def moved : ConcM Tgt Nat := do
  let x ← mem (allocStack 4 4)
  mem (store 4 x (0 : BitVec 32))
  let a ← spawn (.write x)
  let b ← spawn (.join a)
  join b
  let v : BitVec 32 ← mem (load (BitVec 32) 4 x)
  mem (free x)
  pure v.toNat

theorem moved_ok : every (.ok 5) moved = true := by decide +kernel

/-- `B` detaches the thread that `main` spawned. -/
def movedDetach : ConcM Tgt Nat := do
  let a ← spawn .idle
  let b ← spawn (.detach a)
  join b
  pure 0

theorem movedDetach_ok : every (.ok 0) movedDetach = true := by decide +kernel

/-! ## 3. Consumed once -/

def joinTwice : ConcM Tgt Nat := do
  let a ← spawn .idle
  join a
  join a
  pure 0

theorem join_twice_illegal : every .illegal joinTwice = true := by decide +kernel

def joinAfterDetach : ConcM Tgt Nat := do
  let a ← spawn .idle
  detach a
  join a
  pure 0

theorem join_after_detach_illegal : every .illegal joinAfterDetach = true := by decide +kernel

def detachAfterJoin : ConcM Tgt Nat := do
  let a ← spawn .idle
  join a
  detach a
  pure 0

theorem detach_after_join_illegal : every .illegal detachAfterJoin = true := by decide +kernel

def detachTwice : ConcM Tgt Nat := do
  let a ← spawn .idle
  detach a
  detach a
  pure 0

theorem detach_twice_illegal : every .illegal detachTwice = true := by decide +kernel

/-- `main` and `B` both join `a`. -/
def bothJoin (a : Tgt) : ConcM Tgt Nat := do
  let a ← spawn a
  let b ← spawn (.join a)
  join a
  join b
  pure 0

/-- Two joins of one thread are `.illegal` under every schedule, whichever comes first. -/
theorem both_join_illegal : every .illegal (bothJoin .idle) = true := by decide +kernel

/-- `a` sleeps until the end of the run, unless its wait returns spuriously. -/
def bothJoinSleeper : ConcM Tgt Nat := do
  let p ← mem (allocStack 4 4)
  mem (store 4 p (0 : BitVec 32))
  bothJoin (.sleep p)

/-- Also when the target never ends: the second call is refused at the call, not when the target
ends. (A join that consumes the handle only when the target ended gives a deadlock here.) -/
theorem both_join_sleeper_illegal : every .illegal bothJoinSleeper = true := by decide +kernel

/-- `B` detaches the thread that `main` joins. -/
def joinAndDetach : ConcM Tgt Nat := do
  let a ← spawn .idle
  let b ← spawn (.detach a)
  join a
  join b
  pure 0

theorem join_and_detach_illegal : every .illegal joinAndDetach = true := by decide +kernel

/-- A thread joins itself (its handle reaches it by its number, as from a global): `EDEADLK`. -/
def selfJoin : ConcM Tgt Nat := do
  let a ← spawn (.join 1)
  yield
  detach a
  pure 0

theorem self_join_illegal : run [0, 1] selfJoin = .illegal := by decide +kernel

/-- `B` joins the thread that joins `B`: `EDEADLK`. The handle of `C` (thread 2) reaches `B`
(thread 1) by its number, as from a global. -/
def circle : ConcM Tgt Nat := do
  let b ← spawn (.later 2)
  let _ ← spawn (.later b)
  yield; yield; yield; yield
  pure 0

/-- The threads 1 and 2 wait for each other while `main` still runs: the next turn of either is
`.illegal`, not a deadlock. (Every schedule is `.illegal`; the kernel checks two.) -/
theorem circle_illegal :
    run [0, 0, 1, 1, 1, 1] circle = .illegal ∧ run [0, 0, 2, 2, 2, 2] circle = .illegal := by
  decide +kernel

/-! ## 4. The spawn happens before the consumer -/

/-- `B` starts before `C` is spawned and gets `C`'s handle through an atomic: with release/acquire the
join is right, with relaxed it does not happen after the spawn. -/
def handOver (st ld : AtomicOrder) : ConcM Tgt Nat := do
  let p ← mem (allocStack 8 8)
  mem (store 8 p (0 : BitVec 64))
  let b ← spawn (.take ld p)
  let c ← spawn .idle
  mem (atomicStoreAt 0 st 8 p (BitVec.ofNat 64 c))
  yield
  join b
  pure 1

theorem hand_over_relaxed_illegal :
    run [0, 0, 0, 1] (handOver .relaxed .relaxed) = .illegal := by decide +kernel

theorem hand_over_acq_rel_ok :
    run [0, 0, 0, 1] (handOver .release .acquire) = .ok 1 := by decide +kernel

/-! ## 5. No handle is lost -/

def leaveUnjoined (det : Bool) : ConcM Tgt Nat := do
  let w ← spawn .idle
  if det then detach w
  pure 0

theorem unjoined_illegal : every .illegal (leaveUnjoined false) = true := by decide +kernel

theorem detached_ok : every (.ok 0) (leaveUnjoined true) = true := by decide +kernel

/-- `main` joins a thread that leaked the handle of its own child. -/
def childLeaks : ConcM Tgt Nat := do
  let b ← spawn .leaver
  join b
  pure 0

/-- **A leak by a child thread** keeps its report: `.illegal`, at `main`'s end. -/
theorem child_leak_illegal : every .illegal childLeaks = true := by decide +kernel

/-- `B` takes the handle and ends: nobody joins `a`. -/
def lost : ConcM Tgt Nat := do
  let a ← spawn .idle
  let b ← spawn (.drop a)
  join b
  pure 0

theorem lost_illegal : every .illegal lost = true := by decide +kernel

/-- A detached thread still holds the handle when `main` ends: natively correct (the process ends). -/
def heldByDetached (t : ThreadId → Tgt) : ConcM Tgt Nat := do
  let a ← spawn .idle
  let b ← spawn (t a)
  detach b
  pure 0

theorem held_by_detached_ok : every (.ok 0) (heldByDetached .join) = true := by decide +kernel

/-! ## 6. The frame exit after another thread's join -/

/-- `B` joins the writer, but `main` frees the block without joining `B`: nothing orders the write before
the free. An exemption by `ThreadRec.spawner` would accept it. -/
def freeUnordered : ConcM Tgt Nat := do
  let x ← mem (allocStack 4 4)
  mem (store 4 x (0 : BitVec 32))
  let a ← spawn (.write x)
  let b ← spawn (.join a)
  yield
  mem (free x)
  join b
  pure 0

theorem free_unordered_illegal : every .illegal freeUnordered = true := by decide +kernel

/-! ## 7. A group belongs to the spawner of its tasks -/

/-- `main` spawns a task of a group, and `B` does `t` with the group. If `aw`, `main` awaits the group
too; `stop`: after a yield. -/
def groupOf (t : Ptr → Tgt) (aw : Bool) (stop := false) : ConcM Tgt Nat := do
  let g ← mem (allocStack 16 8)
  add g
  let b ← spawn (t g)
  if stop then yield
  if aw then await g
  join b
  pure 1

theorem await_by_other_illegal : every .illegal (groupOf .await false) = true := by decide +kernel

theorem cancel_by_other_illegal : every .illegal (groupOf .cancel false) = true := by decide +kernel

/-- The number of schedules of `main`, of those that return 1, and of those that are `.illegal`. -/
def counts (main : ConcM Tgt Nat) : Nat × Nat × Nat :=
  let l := explore main 12 []
  (l.length, l.countP (· == .ok 1), l.countP (· == .illegal))

/-- **A gap of the model, not a guarantee** (`group-second-awaiter`, `docs/engine-ledger.md`). `main`
awaits the group while `B` awaits or cancels it. Natively this is undefined: std asserts that there is no
other awaiter. The model accepts every schedule, because no stop comes before `main`'s await: `main`
empties the list in the turn that spawns `B`, `B` then finds no task, and the rule of the spawner has
nothing to check. The fix must turn these runs into `.illegal`. -/
theorem two_awaits_missed :
    counts (groupOf .await true) = (5, 5, 0) ∧ counts (groupOf .cancel true) = (5, 5, 0) := by
  decide +kernel

/-- With a stop before `main`'s await, `B` can come first. Only those schedules are `.illegal`. -/
theorem two_awaits_after_stop : counts (groupOf .await true true) = (10, 7, 3) := by decide +kernel

/-- `main` and `B` each spawned a task of the group: neither may await it. -/
def mixedGroup (byMain : Bool) : ConcM Tgt Nat := do
  let g ← mem (allocStack 16 8)
  add g
  let b ← spawn (.addTo g !byMain)
  join b
  if byMain then await g
  pure 1

theorem mixed_group_illegal :
    every .illegal (mixedGroup true) = true ∧ every .illegal (mixedGroup false) = true := by
  decide +kernel

/-- A thread other than `main` awaits its own group. -/
def ownGroup : ConcM Tgt Nat := do
  let g ← mem (allocStack 16 8)
  let b ← spawn (.addTo g true)
  join b
  pure 1

theorem own_group_ok : every (.ok 1) ownGroup = true := by decide +kernel

end Detach.Runtime
