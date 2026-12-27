import ZigLean
import ZigLean.Sep.Thread.ThreadSpawn
import ZigLean.Sep.Fsym.AutoAll

/-!
# A spawn, an await and a cancel may change the caller's `errno` (premise OSK-02)

std's code that starts a thread calls `mmap`, `malloc` and `pthread_create`, and each of them may
store `errno`, also when the spawn fails. So the rows of `Thread.spawn`, `Io.Group` and `Io.async`
end with `Os.errnoReturn` (`ConcM.syncErrno`, `spawnOutcomeC`). `await` and `cancel` of a group or a
future end with it too: std's code calls `pthread_kill` for a cancelation and `free` for the future's
record. `Thread.join` keeps the cell.

- **Negative**: the counterexample to the frame that a refused spawn had before (`m' = m`): a
  memory in which the cell holds 0 before and 12 after (`cell_changes`), so neither "every frame
  stays" nor "the program reads the value that it stored" holds (`frame_lost`, `old_value_lost`).
- **Positive**: ownership stays, and the read after the refusal returns some value (`refused_read`).
- **Runs** (`main`): each row, then a read of the cell that the program cleared before; the mutants
  are the rows without the change. A fork alone, which a raw Linux `clone` is, keeps the cell.
-/

open Zig Zig.FAssn Zig.Conc Zig.Conc.Proto

namespace SpawnFailure.Errno

inductive Target where
  | worker
  /-- An `Io.async` task with its record. -/
  | task (slot : Ptr)

private def dispatch : Target → ConcM Target Unit
  | .worker => pure ()
  | .task slot => ConcM.liftMem (Future.complete slot (1 : BitVec 32))

/-! ## The counterexample -/

/-- Thread 0 has a cell with the value 0; the next word of the environment is 12 (`ENOMEM`). -/
def m0 : Mem :=
  let blk : Block :=
    { bytes := Enc.encode (0 : BitVec 32), align := 4, kind := .errno 0, live := true, addr := 4096 }
  { blocks := #[blk], arbitrary := #[12], os := { errno := #[(0, 0)] } }

/-- The address of the cell. -/
abbrev cell : Ptr := ⟨some 0, 0⟩

/-- What thread 0 reads from its cell. -/
def value (m : Mem) : Option (BitVec 32) :=
  match ((load (BitVec 32) 4 cell).run m).run with
  | some (.ok (v, _)) => some v
  | _ => none

theorem cell_changes : value m0 = some 0 ∧ value m0.changeErrno = some 12 := by decide +kernel

/-- **Not every frame of the memory stays over a refused spawn**, whatever the protocol: the frame
"the cell holds 0" is lost. -/
theorem frame_lost {γ : Type} (P : Proto Target γ) (G : ThreadId → γ) (n : Nat) :
    ¬ ∀ frame : Mem → Prop, frame m0 →
      P.WP 0 ((spawnOutcomeC 1 Target.worker : CM Target Unit _).run ())
        (fun _ _ m' _ => frame m') G m0 n := fun h => by
  have h := h (fun m => value m = some 0) cell_changes.1
  have run : (spawnOutcomeC 1 Target.worker : CM Target Unit _).run () n m0 =
      .leaf (some (.ok ((.error (spawnErrorAt 0), ()), m0.changeErrno))) := rfl
  unfold WP at h
  rw [run] at h
  simp only [Safe, cell_changes.2] at h
  exact absurd h.2 (by decide)

/-- A program that reads `errno` after a refused spawn. -/
def readAfter (p : Ptr) : CM Target Unit (Except ErrName ThreadId × BitVec 32) := do
  let r ← spawnOutcomeC 1 .worker
  let e ← callMC (load (BitVec 32) 4 p)
  pure (r, e)

/-- **The program does not read the value that the cell had before the spawn.** -/
theorem old_value_lost {γ : Type} (P : Proto Target γ) (G : ThreadId → γ) (n : Nat) :
    ¬ ∀ m, value m = some 0 →
      P.WP 0 ((readAfter cell).run ()) (fun r _ _ _ => r.1.2 = 0) G m n := fun h => by
  have h := h m0 cell_changes.1
  unfold WP at h
  have run : ∃ m', ((readAfter cell).run ()) n m0 =
      .leaf (some (.ok (((.error (spawnErrorAt 0), 12), ()), m'))) := by
    have hl : ∃ m', ((load (BitVec 32) 4 cell).run m0.changeErrno).run = some (.ok (12, m')) := by
      have hv := cell_changes.2
      unfold value at hv
      split at hv
      · rename_i v m' hr
        cases hv
        exact ⟨m', hr⟩
      · cases hv
    obtain ⟨m', hl⟩ := hl
    refine ⟨m', ?_⟩
    change CoN.bind (CoN.bind (.leaf ((load (BitVec 32) 4 cell).run m0.changeErrno).run) _) _ = _
    rw [hl]
    rfl
  obtain ⟨m', run⟩ := run
  rw [run] at h
  simp only [Safe] at h
  exact absurd h.2 (by decide)

/-! ## What stays -/

variable {γ : Type} {P : Proto Target γ} {G : ThreadId → γ} {own : ThreadId → Res} {rO : Res}
  {m : Mem} {t : ThreadId} {n : Nat}

/-- **After a refused spawn the program reads some value**, and the thread's parts are as before,
with the fact that the cell is the thread's. -/
theorem refused_read (hP : P.Partial) {p : Ptr} (ho : FOwned own rO m) (hc : m.current = t)
    (ht : t < m.threads.size) (hp : errnoAt p t (own t)) :
    P.WP t ((readAfter p).run ())
      (fun r _ m' _ => r.1.1 = .error "ThreadQuotaExceeded" ∧
        ∃ r', FOwned (upd own t r') rO m' ∧ errnoAt p t r') G m n := by
  unfold readAfter
  refine WP.failedSpawnCleanup (by decide) ?_
  simp only [StateT.run_bind]
  refine WP.bind (WP.callC ?_)
  refine WP.liftMem_fownedCurS (Pa := errnoAt p t) (Qa := fun _ => errnoAt p t) (by fsym)
    ho.changeErrno (by rw [Mem.changeErrno_current]; exact hc)
    (by rw [Mem.changeErrno_threads]; exact ht) hp (fun e m' r' _ _ ho' hr _ => ?_) (.inl hP)
  exact WP.pure' ⟨rfl, r', ho', hr⟩

/-! ## Runs -/

/-- Runs `setup`, clears `errno`, runs the row that `setup` returns, reads `errno`, then runs the
cleanup that the row returns. -/
private def reads (setup : CM Target Unit (CM Target Unit (CM Target Unit Unit))) :
    ConcM Target (BitVec 32) := (do
  let p ← callMC Os.errnoPtr
  let row ← setup
  callMC (store 4 p (0 : BitVec 32))
  let cleanup ← row
  let e ← callMC (load (BitVec 32) 4 p)
  cleanup
  pure e : CM Target Unit _).run' ()

private def newGroup : CM Target Unit Ptr := do
  let g ← callMC (alloc .stack 16 8)
  callMC (store 8 g IoGroup.init)
  pure g

private def join : Except ErrName ThreadId → CM Target Unit Unit
  | .ok child => joinC child
  | .error _ => pure ()

private def await (g : Ptr) : CM Target Unit Unit := discard (groupAwaitC g {})

/-- The rows, each with its executions fixed by the choice that it takes. -/
private def rows : List (String × CM Target Unit (CM Target Unit Unit)) := [
  ("a spawn", do return join (← spawnC .worker)),
  ("a refused spawn", do return join (← spawnOutcomeC 1 .worker)),
  ("Io.Group.async", do
    let g ← newGroup
    groupAsyncWithPolicyC .fallible g {} .worker (pure ())
    return await g),
  ("Io.Group.async, a deferred task", do
    let g ← newGroup
    groupDeferC g {} .worker
    return await g),
  ("Io.Group.concurrent", do
    let g ← newGroup
    discard (groupConcurrentC g {} .worker)
    return await g),
  ("a refused Io.Group.concurrent", do
    let g ← newGroup
    discard (groupConcurrentOutcomeC 1 g {} .worker)
    return await g),
  ("Io.async", do
    let f ← asyncWithPolicyC (α := BitVec 32) .fallible .task (pure 1)
    let p ← callMC (alloc .stack 16 8)
    callMC (store 8 p f)
    return discard (awaitC (α := BitVec 32) {} p))]

/-- The rows without the change. The first is also a fork alone, as in a raw Linux `clone`
(`Os.Linux.clone`), which calls no libc. -/
private def mutants : List (String × CM Target Unit (CM Target Unit Unit)) := [
  ("spawn-keeps-errno", do return join (← StateT.lift (ConcM.sync (.spawn .worker)))),
  ("refused-spawn-keeps-errno", do return join (.error (spawnErrorAt 0))),
  ("async-choice-keeps-errno", do
    let g ← newGroup
    let _ ← StateT.lift (ConcM.sync (Tgt := Target) .asyncChoice)
    groupAsyncOutcomeC 1 g {} .worker (pure ())
    return await g),
  ("deferred-task-keeps-errno", do
    let g ← newGroup
    let tid ← StateT.lift (ConcM.sync (.spawnGated .worker))
    callMC (Thread.groupAdd g tid)
    return await g),
  ("refused-concurrent-keeps-errno", do
    let g ← newGroup
    let _ : Except ErrName Unit := .error "ConcurrencyUnavailable"
    return await g)]

/-- A group with one task, then `op` on it. -/
private def onGroup (op : Ptr → CM Target Unit Unit) :
    CM Target Unit (CM Target Unit (CM Target Unit Unit)) := do
  let g ← newGroup
  discard (groupConcurrentC g {} .worker)
  return do
    op g
    return pure ()

/-- A pending future, then `op` on it. -/
private def onFuture (op : Ptr → CM Target Unit (BitVec 32)) :
    CM Target Unit (CM Target Unit (CM Target Unit Unit)) := do
  let f ← asyncC (α := BitVec 32) .task (pure 1)
  let p ← callMC (alloc .stack 16 8)
  callMC (store 8 p f)
  return do
    discard (op p)
    return pure ()

/-- The rows that wait for a task, each after the start of the task. -/
private def ends : List (String × CM Target Unit (CM Target Unit (CM Target Unit Unit))) := [
  ("Io.Group.await", onGroup await),
  ("Io.Group.cancel", onGroup fun g => groupCancelC g {}),
  ("Io.Future.await", onFuture fun p => awaitC {} p),
  ("Io.Future.cancel", onFuture fun p => cancelC {} p)]

/-- `ends` without the change. -/
private def endMutants : List (String × CM Target Unit (CM Target Unit (CM Target Unit Unit))) := [
  ("group-await-keeps-errno", onGroup fun g => do
    yieldC
    let tids ← callMC (Thread.groupTake g)
    for tid in tids do joinC tid
    callMC (Thread.groupDone g tids)),
  ("group-cancel-keeps-errno", onGroup fun g => do
    yieldC
    let tids ← callMC (Thread.groupTake g)
    groupRequestC tids.toList
    for tid in tids do joinC tid
    callMC (Thread.dropCancels tids)
    callMC (Thread.groupDone g tids)),
  ("future-await-keeps-errno", onFuture (consume false)),
  ("future-cancel-keeps-errno", onFuture (consume true))]
where
  /-- `awaitC`, or `cancelC`, of a pending future. -/
  consume (cancel : Bool) (p : Ptr) : CM Target Unit (BitVec 32) := do
    let f ← callMC (load (Future (BitVec 32)) 8 p)
    let some slot := f.task | callMC (throw .unspecified)
    let tid ← callMC (load ThreadId 8 slot)
    if cancel then
      yieldC
      callMC (Future.requestCancel tid)
    joinC tid
    let r ← callMC (Future.take (BitVec 32) slot)
    callMC (store 8 p ({ task := none, result := some r } : Future (BitVec 32)))
    if cancel then callMC (Future.dropCancel tid)
    pure r

/-- `Thread.join`, which calls no libc function that stores `errno`. -/
private def threadJoin : CM Target Unit (CM Target Unit (CM Target Unit Unit)) := do
  let r ← spawnC .worker
  return do
    join r
    return pure ()

/-- What the row of `setup` leaves in a cleared `errno` when the environment's words are all 12, over
24 schedules; `none` is a run that did not return. -/
private def results (spawn : SpawnPolicy)
    (setup : CM Target Unit (CM Target Unit (CM Target Unit Unit))) : List (Option (BitVec 32)) :=
  (List.range 24).map fun seed =>
    match (Sched.run ⟨.any, spawn⟩ dispatch 200 (fun turn => seed + turn * 7) (reads setup)
      { arbitrary := Array.replicate 32 12 }).run with
    | some (.ok (e, _)) => some e
    | _ => none

def main : IO Unit := do
  let changed := rows.map (fun (name, row) => (name, results .fallible (pure row))) ++
    ends.map (fun (name, setup) => (name, results .available setup))
  let kept := mutants.map (fun (name, row) => (name, results .fallible (pure row))) ++
    endMutants.map (fun (name, setup) => (name, results .available setup))
  for (name, rs) in changed do
    unless rs.all (· == some 12) do
      throw (IO.userError s!"{name}: a run kept errno or did not return: {rs}")
  for (name, rs) in kept do
    unless rs.all (· == some 0) do
      throw (IO.userError s!"mutant {name} is not the row without the change: {rs}")
    IO.println s!"mutant {name} rejected"
  unless (results .available threadJoin).all (· == some 0) do
    throw (IO.userError "Thread.join: a run changed errno or did not return")
  IO.println "errno after an await and a cancel passed"
  IO.println "errno after a spawn passed"

end SpawnFailure.Errno

def main : IO Unit := SpawnFailure.Errno.main
