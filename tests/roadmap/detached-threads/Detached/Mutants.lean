import ZigLean

/-!
# Designated mutants of `Thread.detach` (C07, `assurance/mutation-map.json`)

`check.sh` substitutes each of these for `Zig.detachC` in a copy of the retained translation
(`Detached/Gen.lean`), rebuilds the witnesses (`Detached/Witness.lean`) against the copy and
requires them to fail:

- `keep-handle`: the detach releases the thread but does not consume the handle (`joined` stays
  `false`). Killed by `join_after_detach_illegal` (the join then waits for the thread and
  succeeds) and `detachGlobal_ok` (`main` ends with an unjoined thread).
- `not-released`: the detach consumes the handle as a join would, without `released`. `Mem.solo`
  then counts the running thread as joined and skips the race scan
  (`docs/architecture-audit/2026-12-08-detached-solo-race.md`). Killed by `global_read_races`.
-/

namespace Detached.Mutant

open Zig

/-- `Thread.detach` with the record's change replaced by `f`; the checks are those of the model. -/
def detachWith {Tgt σ : Type} (f : ThreadRec → ThreadRec) (tid : ThreadId) : CM Tgt σ Unit :=
  callMC do
    let m ← get
    let some rec := m.threads[tid]?
      | throw .illegal
    if rec.spawner != m.current || rec.joined || m.isGated tid then throw .illegal
    set { m with threads := m.threads.set! tid (f rec) }

def keepHandle {Tgt σ : Type} : ThreadId → CM Tgt σ Unit :=
  detachWith fun rec => { rec with released := true }

def notReleased {Tgt σ : Type} : ThreadId → CM Tgt σ Unit :=
  detachWith fun rec => { rec with joined := true }

end Detached.Mutant
