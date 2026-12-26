import ZigLean
import ZigLean.Sep.Thread.ThreadSpawn

/-!
# A spawn may change the caller's `errno` (premise OSK-02)

std's code that starts a thread calls `mmap`, `malloc` and `pthread_create`, and each of them may
store `errno`, also when the spawn fails. So the rows of `Thread.spawn`, `Io.Group` and `Io.async`
end with `Os.errnoReturn` (`ConcM.syncErrno`, `spawnOutcomeC`).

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
  { blocks := #[{ bytes := Enc.encode (0 : BitVec 32), align := 4, kind := .errno 0, live := true,
      addr := 4096 }]
    arbitrary := #[12]
    os := { errno := #[(0, 0)] } }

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
  unfold WP at h
  have h : m0.changeErrno.threads.size = m0.threads.size ∧ value m0.changeErrno = some 0 := h
  rw [cell_changes.2] at h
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
    have e : ((readAfter cell).run ()) n m0 =
        ((callMC (load (BitVec 32) 4 cell) >>= fun e => pure (.error (spawnErrorAt 0), e) :
          CM Target Unit (Except ErrName ThreadId × BitVec 32)).run ()) n m0.changeErrno := rfl
    rw [e]
    simp only [StateT.run_bind, callMC, callC, StateT.run_lift, bind, ConcM.bind, ConcM.liftMem, hl,
      pure, ConcM.pure, CoN.bind, StateT.run, StateT.pure]
  obtain ⟨m', run⟩ := run
  rw [run] at h
  exact absurd h.2 (by decide : (12 : BitVec 32) ≠ 0)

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

/-- Clears `errno`, runs `row`, reads `errno`, then runs the cleanup that `row` returns. -/
private def reads (row : CM Target Unit (CM Target Unit Unit)) : ConcM Target (BitVec 32) := (do
  let p ← callMC Os.errnoPtr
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

/-- What `row` leaves in a cleared `errno` when the environment's words are all 12, over 24
schedules; `none` is a run that did not return. -/
private def results (row : CM Target Unit (CM Target Unit Unit)) : List (Option (BitVec 32)) :=
  (List.range 24).map fun seed =>
    match (Sched.run ⟨.any, .fallible⟩ dispatch 200 (fun turn => seed + turn * 7) (reads row)
      { arbitrary := Array.replicate 32 12 }).run with
    | some (.ok (e, _)) => some e
    | _ => none

def main : IO Unit := do
  for (name, row) in rows do
    unless (results row).all (· == some 12) do
      throw (IO.userError s!"{name}: a run kept errno or did not return: {results row}")
  for (name, row) in mutants do
    unless (results row).all (· == some 0) do
      throw (IO.userError s!"mutant {name} is not the row without the change: {results row}")
    IO.println s!"mutant {name} rejected"
  IO.println "errno after a spawn passed"

end SpawnFailure.Errno

def main : IO Unit := SpawnFailure.Errno.main
