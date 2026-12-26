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
   one where it runs after reads a dead block: `.illegal`, also when `main` ended before it. Only the
   schedule where the process exits first gives `main`'s value.
2. **Any holder consumes.** A thread that did not spawn `a` joins or detaches it: accepted, with the
   join edge to the thread that joined.
3. **Consumed once.** A second join or detach by any thread is `.illegal`, also while the first join
   waits; so are a self-join and a circle of joins.
4. **The spawn happens before.** A handle that reaches its consumer through a relaxed atomic is
   `.illegal`, through release/acquire it is right.
5. **No handle is lost.** `main`'s end is `.illegal` if a thread is neither joined nor detached,
   whichever thread spawned it.
6. **The end of a block** races with an access of a thread that another thread joined.
7. **Any thread may await or cancel a group**, once the spawns of its tasks happened before. Without that
   edge, beside another awaiter, by a task of the group, and after another await without an edge from its
   end, it is `.illegal` in every schedule.

`mutations.py` changes the model's rules and requires the named theorems to fail. No `native_decide` is
used. The group's rules (7) have too many schedules for the kernel: `#guard` evaluates all of them, and a
theorem pins one.
-/

open Zig

namespace Detach.Runtime

/-- What a thread does with a group. -/
inductive Use where
  | await | cancel
  /-- Spawns a task in the group. -/
  | add
  /-- `add`, then awaits the group. -/
  | addAwait

inductive Tgt where
  /-- Reads the `u32` at `p`. -/
  | reader (p : Ptr)
  /-- Ends at once. -/
  | idle
  /-- Sleeps at the futex `p`, which nobody wakes. -/
  | sleep (p : Ptr)
  /-- Stores `5` at `p`. -/
  | write (p : Ptr)
  /-- Stores the address of its own stack local at `p`. -/
  | publish (p : Ptr)
  /-- Joins the handle `h`. -/
  | join (h : ThreadId)
  /-- Detaches the handle `h`. -/
  | detach (h : ThreadId)
  /-- Takes the handle `h` and ends. -/
  | drop (h : ThreadId)
  /-- Spawns a thread that joins `h`, and joins that thread. -/
  | joinJoiner (h : ThreadId)
  /-- If it reads `1` at `x`: reads the `u32` at `p`. -/
  | readIf (x p : Ptr)
  /-- Reads a handle at `p` with the order `o`, and joins it if there is one. -/
  | take (o : AtomicOrder) (p : Ptr)
  /-- Spawns a thread and ends without consuming the handle. -/
  | leaver
  /-- Uses the group `g`. -/
  | use (u : Use) (g : Ptr)
  /-- A task of the group `g`: it does `u` with its own group, if given. -/
  | task (g : Ptr) (u : Option Use := none)
  /-- If it reads `1` at `x` with the order `o`: uses the group `g` and stores `1` at `r`. -/
  | useAfter (o : AtomicOrder) (x r : Ptr) (u : Use) (g : Ptr)

def mem {α : Type} (x : MemM α) : ConcM Tgt α := ConcM.liftMem x
def yield : ConcM Tgt Unit := ConcM.sync (Tgt := Tgt) .yield
/-- `joinC` without locals. -/
def join (h : ThreadId) : ConcM Tgt Unit := Prod.fst <$> (joinC h : CM Tgt Unit Unit).run ()
def detach (h : ThreadId) : ConcM Tgt Unit := mem (Thread.detach h)
def spawn (t : Tgt) : ConcM Tgt ThreadId := do
  match ← ConcM.sync (.spawn t) with
  | .ok c => pure c
  | .error _ => throw .unspecified

/-- A new group. -/
def group : ConcM Tgt Ptr := do
  let g ← mem (allocStack 16 8)
  mem (store 8 g IoGroup.init)
  pure g
/-- A task in the group `g` that does `u`, with a thread of its own. -/
def add (g : Ptr) (u : Option Use := none) : ConcM Tgt Unit := do
  let _ ← (groupConcurrentC g ⟨⟩ (.task g u) : CM Tgt Unit _).run ()
/-- As `add`, deferred until the await or cancel of the group. -/
def defer (g : Ptr) (u : Option Use := none) : ConcM Tgt Unit :=
  (groupDeferC g ⟨⟩ (.task g u) : CM Tgt Unit _).run' ()
def use : Use → Ptr → ConcM Tgt Unit
  | .await, g => do let _ ← (groupAwaitC g ⟨⟩ : CM Tgt Unit _).run ()
  | .cancel, g => (groupCancelC g ⟨⟩ : CM Tgt Unit _).run' ()
  | .add, g => add g
  | .addAwait, g => do add g; let _ ← (groupAwaitC g ⟨⟩ : CM Tgt Unit _).run ()

def dispatch : Tgt → ConcM Tgt Unit
  | .reader p => do let _ ← mem (load (BitVec 32) 4 p); pure ()
  | .idle | .drop _ => pure ()
  | .sleep p => do let _ ← ConcM.sync (Tgt := Tgt) (.wait p 0 false); pure ()
  | .write p => mem (store 4 p (5 : BitVec 32))
  | .publish p => do
    let x ← mem (allocStack 4 4)
    mem (store 4 x (5 : BitVec 32))
    mem (store 8 p x)
    mem (free x)
  | .join h => join h
  | .detach h => detach h
  | .joinJoiner h => do join (← spawn (.join h))
  | .readIf x p => do
    let v : BitVec 64 ← mem (atomicLoadAt 0 .acquire 8 x)
    if v = 1 then let _ ← mem (load (BitVec 32) 4 p); pure ()
  | .take o p => do
    let v : BitVec 64 ← mem (atomicLoadAt 0 o 8 p)
    if v = 0 then pure () else join v.toNat
  | .leaver => do let _ ← spawn .idle; pure ()
  | .use u g => use u g
  | .task g none => ConcM.groupTask g (pure ())
  | .task g (some u) => ConcM.groupTask g (use u g)
  | .useAfter o x r u g => do
    let v : BitVec 64 ← (atomicLoadC o 8 x : CM Tgt Unit _).run' ()
    if v = 1 then
      use u g
      mem (store 8 r (1 : BitVec 64))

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

/-- The outcome of `main` under `pick cs`, and the number of options at each choice. Irreducible for
the elaborator only: the kernel evaluates it, and a theorem that a mutant refutes (`mutations.py`)
reports at once instead of `decide`'s diagnosis evaluating the run again in `whnf` (above 12 GB). -/
@[irreducible] def trace (main : ConcM Tgt Nat) (cs : List Nat) : Out × List Nat :=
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

/-- The outcomes of the schedules of `main` are exactly `rs`. -/
def exactly (rs : List Out) (main : ConcM Tgt Nat) : Bool :=
  let l := explore main 12 []
  l.all rs.contains && rs.all l.contains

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

/-- `main` ends and the process exits before the reader runs. -/
theorem stack_main_ends_first : run [0, 0, 0, 0] stackMain = .ok 0 := by decide +kernel

/-- `main` ends first and the reader runs before the process exits: a use after free. -/
theorem stack_read_after_main : run [0, 0, 0, 0, 1] stackMain = .illegal := by decide +kernel

/-- `main` frees the local that the detached reader captured, sets the flag `f` last and ends. (Nobody
frees `f`: it stands for a global.) -/
def freedAtEnd : ConcM Tgt Nat := do
  let f ← mem (allocStack 8 8)
  mem (store 8 f (0 : BitVec 64))
  let x ← mem (allocStack 4 4)
  mem (store 4 x (5 : BitVec 32))
  let w ← spawn (.readIf f x)
  detach w
  mem (free x)
  mem (atomicStoreAt 0 .release 8 f (1 : BitVec 64))
  pure 0

/-- **After `main`'s end detached threads run on** until the process exits: the reader sees the flag only
then, so a run that ended with `main` would miss its use after free. -/
theorem freed_at_end_illegal : exactly [.ok 0, .illegal] freedAtEnd = true := by decide +kernel

/-- As `freedAtEnd`, but nobody joins or detaches the reader `a`. Beside it `main` detaches `b`, which
sleeps, so `main`'s end reports no leak: `b` might hold `a`'s handle. -/
def undetachedBesideDetached : ConcM Tgt Nat := do
  let f ← mem (allocStack 8 8)
  mem (store 8 f (0 : BitVec 64))
  let p ← mem (allocStack 4 4)
  mem (store 4 p (0 : BitVec 32))
  let x ← mem (allocStack 4 4)
  mem (store 4 x (5 : BitVec 32))
  let _ ← spawn (.readIf f x)
  let b ← spawn (.sleep p)
  detach b
  mem (free x)
  mem (atomicStoreAt 0 .release 8 f (1 : BitVec 64))
  pure 0

/-- **Every thread that is left runs on after `main`'s end, detached or not**: `a` reads `main`'s dead
local when `b` has not started, when it has started, and when it sleeps (its second turn, with option 0 of
the futex wait). -/
theorem undetached_beside_detached_illegal :
    run [0, 0, 1] undetachedBesideDetached = .illegal ∧
      run [0, 0, 2, 1] undetachedBesideDetached = .illegal ∧
        run [0, 0, 2, 2, 0, 1] undetachedBesideDetached = .illegal := by decide +kernel

/-- The process exits first. -/
theorem undetached_beside_detached_exits : run [0, 0, 0] undetachedBesideDetached = .ok 0 := by
  decide +kernel

/-- The worker publishes the address of its own local; `main` joins it and reads there (`deref`), or
reads only the address. -/
def joinedStack (deref : Bool) : ConcM Tgt Nat := do
  let p ← mem (allocStack 8 8)
  join (← spawn (.publish p))
  let x ← mem (load Ptr 8 p)
  if deref then let v ← mem (load (BitVec 32) 4 x); pure v.toNat else pure 0

/-- **A joined thread's stack is gone**: the join orders the thread's end before the read, so it is a
use after free on every schedule, not a race. -/
theorem joined_stack_illegal : every .illegal (joinedStack true) = true := by decide +kernel

/-- The address alone is `main`'s to read after the join. -/
theorem joined_stack_address_ok : every (.ok 0) (joinedStack false) = true := by decide +kernel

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

/-- `main` detaches the thread that the detached thread `B` waits to join. -/
def detachWhileJoined : ConcM Tgt Nat := do
  let p ← mem (allocStack 4 4)
  mem (store 4 p (0 : BitVec 32))
  let a ← spawn (.sleep p)
  let b ← spawn (.join a)
  detach b
  yield
  detach a
  pure 0

/-- The join call consumed the handle, so the detach is refused while `B` waits. (`main` ends right after
it, so nothing else would report it.) -/
theorem detach_while_joined_illegal :
    run [0, 0, 1, 2] detachWhileJoined = .illegal := by decide +kernel

/-- A thread joins itself (its handle reaches it by its number, as from a global): `EDEADLK`. -/
def selfJoin : ConcM Tgt Nat := do
  let a ← spawn (.join 1)
  yield
  detach a
  pure 0

theorem self_join_illegal : run [0, 1] selfJoin = .illegal := by decide +kernel

/-- `B` joins the thread `C` that joins `B`: `EDEADLK`. `B` spawns `C` with its own handle (1), which
reaches it by its number, as from a global. Both handles are open: the spawns happened before. `main`
sleeps, so without the check for a circle the run is a deadlock; `main` fails if its wait returns
spuriously. -/
def circle : ConcM Tgt Nat := do
  let p ← mem (allocStack 4 4)
  mem (store 4 p (0 : BitVec 32))
  let _ ← spawn (.joinJoiner 1)
  let _ ← ConcM.sync (Tgt := Tgt) (.wait p 0 false)
  throw .unspecified

/-- The threads 1 and 2 wait for each other: the next turn of either is `.illegal`, not a deadlock. -/
theorem circle_illegal : exactly [.illegal, .other] circle = true := by decide +kernel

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

/-! ## 7. The awaiter of a group -/

/-- `main` spawns a task of a group, then a thread that does `other` with the group. `mine`: what `main`
does with it meanwhile. -/
def groupOf (other : Use) (mine : Option Use) (spawnTask : Ptr → ConcM Tgt Unit := add) :
    ConcM Tgt Nat := do
  let g ← group
  spawnTask g
  let b ← spawn (.use other g)
  if let some u := mine then use u g
  join b
  pure 1

/-- Another thread than the spawner awaits or cancels, after the spawns. -/
theorem other_awaits_ok :
    every (.ok 1) (groupOf .await none) = true ∧ every (.ok 1) (groupOf .cancel none) = true := by
  decide +kernel

/-- The same with a deferred task, which starts once the other thread has taken it. -/
theorem other_awaits_deferred_ok :
    every (.ok 1) (groupOf .await none defer) = true ∧
      every (.ok 1) (groupOf .cancel none defer) = true := by
  decide +kernel

/-- `main` and `B` each spawn a task of the group, and either one awaits both. -/
def mixedGroup (byMain : Bool) : ConcM Tgt Nat := do
  let g ← group
  add g
  let b ← spawn (.use (if byMain then .add else .addAwait) g)
  join b
  if byMain then use .await g
  pure 1

#guard every (.ok 1) (mixedGroup true)
#guard every (.ok 1) (mixedGroup false)

/-- `main` uses the group, then sets a flag with the order `st`. `B`, which was spawned before that, reads
the flag with the order `ld` and does `u` with the group if it is set. The result is 1 if `B` did, and 0
if it saw no flag; then `main` awaits what is left. -/
def handGroup (mine u : Use) (st ld : AtomicOrder) : ConcM Tgt Nat := do
  let g ← group
  let x ← mem (allocStack 8 8)
  let r ← mem (allocStack 8 8)
  mem (store 8 x (0 : BitVec 64))
  mem (store 8 r (0 : BitVec 64))
  let b ← spawn (.useAfter ld x r u g)
  use mine g
  (atomicStoreC st 8 x (1 : BitVec 64) : CM Tgt Unit _).run' ()
  join b
  let v : BitVec 64 ← mem (load (BitVec 64) 8 r)
  if v = 0 then use .await g
  pure v.toNat

/-- Without an edge from the spawn, each schedule in which `B` finds the task is `.illegal`: no schedule
gives 1. -/
theorem await_unordered_illegal :
    run [] (handGroup .add .await .relaxed .relaxed) = .illegal := by decide +kernel

#guard exactly [.ok 0, .illegal] (handGroup .add .await .relaxed .relaxed)
#guard exactly [.ok 0, .illegal] (handGroup .add .cancel .relaxed .relaxed)

theorem await_ordered_ok :
    run [] (handGroup .add .await .release .acquire) = .ok 1 := by decide +kernel

#guard exactly [.ok 0, .ok 1] (handGroup .add .await .release .acquire)
#guard exactly [.ok 0, .ok 1] (handGroup .add .cancel .release .acquire)

/-- **One awaiter**: `main` awaits or cancels the group while `B` does. Natively std's assertion that
there is no other awaiter fails, or the plain write at the end of the first call races. -/
theorem two_awaiters_illegal :
    run [] (groupOf .await (some .await)) = .illegal ∧
      run [] (groupOf .cancel (some .await)) = .illegal := by decide +kernel

#guard every .illegal (groupOf .await (some .await))
#guard every .illegal (groupOf .cancel (some .await))
#guard every .illegal (groupOf .await (some .cancel))
#guard every .illegal (groupOf .cancel (some .cancel))

/-- After a whole await by `main`, `B` uses the group with no edge from its end. No handle is left to
check: the accesses to the group's bytes race. -/
theorem reuse_unordered_illegal :
    run [0, 0, 0, 0, 1] (handGroup .addAwait .await .relaxed .relaxed) = .illegal ∧
      run [0, 0, 0, 0, 1] (handGroup .addAwait .addAwait .relaxed .relaxed) = .illegal := by
  decide +kernel

#guard exactly [.ok 0, .illegal] (handGroup .addAwait .await .relaxed .relaxed)
#guard exactly [.ok 0, .illegal] (handGroup .addAwait .cancel .relaxed .relaxed)
#guard exactly [.ok 0, .illegal] (handGroup .addAwait .addAwait .relaxed .relaxed)

theorem reuse_ordered_ok :
    run [0, 0, 0, 0, 1] (handGroup .addAwait .await .release .acquire) = .ok 1 ∧
      run [0, 0, 0, 0, 1] (handGroup .addAwait .addAwait .release .acquire) = .ok 1 := by
  decide +kernel

#guard exactly [.ok 0, .ok 1] (handGroup .addAwait .await .release .acquire)
#guard exactly [.ok 0, .ok 1] (handGroup .addAwait .cancel .release .acquire)
#guard exactly [.ok 0, .ok 1] (handGroup .addAwait .addAwait .release .acquire)

/-- `main` spawns another task of the group while `B` awaits or cancels it. std allows it while a task of
the group still runs; the model rejects it in every schedule (conservative). -/
theorem add_beside_awaiter_illegal :
    run [] (groupOf .await (some .add)) = .illegal := by decide +kernel

#guard every .illegal (groupOf .await (some .add))
#guard every .illegal (groupOf .cancel (some .add))

/-- A task of the group does `u` with its own group, after another task if `two`. `main` awaits the group
too, or sleeps: if the task's call returned, a schedule would end in a deadlock. After a spurious wake of
`main` the outcome is `other`. -/
def insideTask (u : Use) (two mainAwaits : Bool) (deferred := false) : ConcM Tgt Nat := do
  let g ← group
  let x ← mem (allocStack 4 4)
  mem (store 4 x (0 : BitVec 32))
  if two then add g
  if deferred then defer g u else add g u
  if mainAwaits then
    use .await g
    return 1
  let _ ← ConcM.sync (Tgt := Tgt) (.wait x 0 false)
  throw .unspecified

theorem inside_task_illegal :
    exactly [.illegal, .other] (insideTask .await false false) = true := by decide +kernel

#guard exactly [.illegal, .other] (insideTask .cancel false false)
#guard exactly [.illegal, .other] (insideTask .await true false)
#guard exactly [.illegal, .other] (insideTask .cancel true false)

/-- `main` awaits the group too, and learns of the task's end by its join: nothing races, so only the
group's awaiter and its token reject this. -/
theorem inside_task_awaited_illegal :
    every .illegal (insideTask .await false true) = true ∧
      every .illegal (insideTask .cancel false true) = true ∧
      every .illegal (insideTask .await false true true) = true := by
  decide +kernel

#guard every .illegal (insideTask .await true true)
#guard every .illegal (insideTask .cancel true true)

end Detach.Runtime
