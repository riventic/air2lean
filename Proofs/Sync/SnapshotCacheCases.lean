import Proofs.Sync.SnapshotCache.Client
import Proofs.Sync.MutexCases

/-!
# The snapshot cache client, for the Zig 0.17.1 Sync profile

`Proofs/Sync/SnapshotCache.lean` for the actual Zig 0.17.1 Linux translation
(`Proofs/Sync/Gen/V0_17_1/H_6c696e7578/Gen.lean`). It repeats no walk: the cache's code, its
protocol, its walks and its results are stated once, for every translation's spawn targets and
every mutex implementation (`Proofs/Sync/SnapshotCache/Client.lean`); this file instantiates them with
that translation's spawn target `Tgt.work` (read back by `workOf`) and its `Io.Mutex` contract
(`mutex`, `Proofs/Sync/MutexCases.lean`). `cache_spec` and `cache_safe` have the public theorems'
statements word for word, over this translation's names (checked by
`scripts/theorem-inventory.py`, which derives each case theorem from its public one). The marked
block is a renamed copy of the public module's, kept fresh by
`scripts/gen-integrity.py write-instances`; edit the public block, never the copy.
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn

namespace Sync.CaseContracts.V0_17_1.H_6c696e7578.SnapshotCache

open Sync.Gen.V0_17_1.H_6c696e7578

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
  Zig.SnapshotCache.run_spec workOf Tgt.work (fun _ => rfl) mutex rfl env henv io (gs := [])
    (by decide) .emp h

/-- **No run of the cache client gives an error**: no data race on `a` or `b`, no deadlock at
the futex, no lifetime error at the free, under every schedule. -/
theorem cache_safe (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {e : Error} (io : Io) :
    e ≠ .stackOverflow → (Sched.run env stdDispatch fuel o (stdMain io) (mem0 σ)).run ≠ some (.error e) :=
  Zig.SnapshotCache.run_safe workOf Tgt.work (fun _ => rfl) mutex rfl env henv io (gs := [])
    (by decide) .emp
-- END case instances

end Sync.CaseContracts.V0_17_1.H_6c696e7578.SnapshotCache
