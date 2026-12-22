import Proofs.Threads.Gen.V0_15_2.H_6c696e7578.Gen
import ZigLean.Conc.Lemmas
import ZigLean.Mem.RaceAtomic

/-!
# The step facts of `Proofs/Threads/Proofs.lean` for each golden case with its own translation

The listed theorems of `Proofs/Threads/Proofs.lean`, with the same statements, for each golden
case whose translation is not the public one (0.15.2 on Linux): the public module's
`case instances` block (`scripts/gen-integrity.py instances` checks the copy). They are facts of
the memory model, from the library (`noRace_of_allAtomic`, `readOpts_newest`).
-/

open Zig

namespace Threads.CaseContracts.V0_15_2.H_6c696e7578.Zig

open Threads.Gen.V0_15_2.H_6c696e7578

-- BEGIN case instances
/-- An atomic access at `(b, o, n)` does not race if every earlier access to block `b` is
atomic. -/
theorem noRace_of_atomic {m : Mem} {b : BlockId} {o n : Nat} {k : AccessKind}
    (hk : k.isAtomic = true) (hall : ∀ e ∈ m.footprint, e.block = b → e.kind.isAtomic = true) :
    NoRace m b o n k :=
  noRace_of_allAtomic hk hall

/-- Option 0 of a read is the newest message: the first schedule of a search is the sequentially
consistent one. -/
theorem readOpts_zero_of_floor (m : Mem) (li : Nat) (h : floorPos m li < (m.atomics[li]!).msgs.size) :
    (readOpts m li false)[0]? = some ((m.atomics[li]!).msgs.size - 1) :=
  Conc.Proto.readOpts_newest (by omega)
-- END case instances

end Threads.CaseContracts.V0_15_2.H_6c696e7578.Zig
