import ZigLean

/-!
# The concrete runs of `Proofs/Sync/Proofs.lean`, for every translation

The schedule, the new mutex and the reading of a run's `Bool` result that the kernel-computed
steps of `Proofs/Sync/Proofs.lean` use, for every program's spawn targets (`Tgt`): the public
theorems and each golden case's (`Proofs/Sync/ProofsCases.lean`) state the same text over their
own translation. The snapshot race negative uses no translation: its run is stated and computed
once here (`unprotectedSnapshot_rejected`).
-/

open Zig

namespace Sync

/-- The schedule that always takes option 0. -/
def sc : Nat → Nat := fun _ => 0

/-- A new mutex (all bytes 0: `.unlocked`) in a stack block. -/
def newMutex {Tgt : Type} : ConcM Tgt Ptr := do
  let p ← ConcM.liftMem (alloc .stack 4 4)
  ConcM.liftMem (store (α := BitVec 32) 4 p 0)
  pure p

/-- `true`/`false` for a statement about a run. -/
def boolOf (r : Result (Bool × Mem)) : Option Bool :=
  match r.run with
  | some (.ok (b, _)) => some b
  | _ => none

/-- Remove the shared-hold/clock-transfer boundary at the snapshot client's actual counter offset
(`Proofs/Sync/RwLockFixture.lean`). The child writes with its fork clock; the parent reads without
an acquire or join edge. -/
def unprotectedSnapshot : MemM (BitVec 32) := do
  let p ← alloc .stack 64 8
  store 4 (p.add 56) (0 : BitVec 32)
  let child ← Thread.fork
  modify fun m => { m with current := child }
  store 4 (p.add 56) (1 : BitVec 32)
  modify fun m => { m with current := 0 }
  load (BitVec 32) 4 (p.add 56)

/-- The real footprint/race checker rejects the counter read that lacks the lock's clock edge,
from the start memory of a program with no globals. -/
theorem unprotectedSnapshot_rejected :
    ∃ σ, (match (unprotectedSnapshot.run (Mem.ofGlobals σ [])).run with
     | some (.error .illegal) => true
     | _ => false) = true := ⟨.fresh, by decide +kernel⟩

end Sync
