import Proofs.Sync.SnapshotCache.Client
import Proofs.Sync.IoMutex

/-!
# A snapshot cache against the mutex contract (C14 client)

A model client written in Lean (it is not a Zig export): the cache is a block with a mutex word
(bytes 0..4) and two `u32` fields `a` (4..8) and `b` (8..12), with the invariant `a + b = 10`.
A writer thread does two updates `a += 1; b -= 1`, each under the mutex; between its two stores
the invariant is broken. `main` takes the mutex once, reads `a` and `b`, releases it, joins the
writer and returns `a + b`. The result is 10 under every schedule (`cache_spec`) and no schedule
gives an error (`cache_safe`): the reader always sees a consistent snapshot, never the half-done
update.

The client's code, its protocol and its walks are stated once, in the full-state concurrent
separation logic, for every mutex implementation with the contended value 2 and every
translation's spawn targets (`Proofs/Sync/SnapshotCache/Client.lean`: `Zig.SnapshotCache.run_spec`,
`run_safe`); they use only the mutex contract's rules and never unfold an implementation. This
file instantiates them for the public translation: the writer's spawn target `Tgt.work` (read back
by `workOf`) and the translated `Io.Mutex` (`Sync.ioMutex`, `Proofs/Sync/IoMutex.lean`), whose
operations are `Io_Mutex_lockUncancelable` / `Io_Mutex_unlock`. `Proofs/Sync/SnapshotCacheCases.lean`
gives the same results for the golden cases' translations. The run the kernel computes
(`cache_completes`) depends on the translation's code.

Scope: one reader, one writer, two updates; no fairness, no termination claim (partial
correctness and strict safety under every schedule of the model).
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn Sync

namespace Sync.SnapshotCache

-- BEGIN case instances
/-- The writer's argument: the cache of a `work` target. -/
def workOf : Tgt → Option Ptr
  | .work p => some p
  | _ => none

/-! ## The results, for the translated `Io.Mutex` -/

/-- The cache client with the translated std mutex. -/
abbrev stdMain := Zig.SnapshotCache.cacheMain Tgt.work Io_Mutex_lockUncancelable Io_Mutex_unlock

/-- The spawn targets with the translated std mutex. -/
abbrev stdDispatch := Zig.SnapshotCache.dispatch workOf Io_Mutex_lockUncancelable Io_Mutex_unlock

/-- **The reader sees a consistent snapshot under every schedule**: every completed run of the
cache client returns `a + b = 10` (every oracle, every fuel). -/
theorem cache_spec (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {v : Except ErrName (BitVec 32)} {m : Mem}
    (io : Io) (h : (Sched.run env stdDispatch fuel o (stdMain io) (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 10 :=
  Zig.SnapshotCache.run_spec workOf Tgt.work (fun _ => rfl) ioMutex rfl env henv io (gs := [])
    (by decide) .emp h

/-- **No run of the cache client gives an error**: no data race on `a` or `b`, no deadlock at
the futex, no lifetime error at the free, under every schedule. -/
theorem cache_safe (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {e : Error} (io : Io) :
    e ≠ .stackOverflow → (Sched.run env stdDispatch fuel o (stdMain io) (mem0 σ)).run ≠ some (.error e) :=
  Zig.SnapshotCache.run_safe workOf Tgt.work (fun _ => rfl) ioMutex rfl env henv io (gs := [])
    (by decide) .emp
-- END case instances

/-- One schedule completes: under the oracle that always picks option 0, the cache client
returns 10 within fuel 1000. The kernel computes the run. -/
theorem cache_completes :
    ∃ σ, Witness.okVal (Sched.run ⟨.any, .available⟩ stdDispatch 1000 (fun _ => 0) (stdMain ⟨⟩) (mem0 σ)) = some 10 :=
  ⟨.fresh, by decide +kernel⟩

end Sync.SnapshotCache
