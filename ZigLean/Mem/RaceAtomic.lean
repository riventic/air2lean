import ZigLean.Mem.Lemmas

/-!
# Atomic accesses do not race with atomic accesses

An atomic access races only with a plain one (`racePair_atomic`): an atomic access to a block
whose earlier accesses are all atomic does not race (`noRace_of_allAtomic`).
-/

namespace Zig

/-- An atomic access at `(b, o, n)` does not race if every earlier access to block `b` is
atomic. -/
theorem noRace_of_allAtomic {m : Mem} {b : BlockId} {o n : Nat} {k : AccessKind}
    (hk : k.isAtomic = true) (hall : ∀ e ∈ m.footprint, e.block = b → e.kind.isAtomic = true) :
    NoRace m b o n k := by
  apply noRace_of_raceAt
  unfold raceAt
  rw [Array.findSome?_eq_none_iff]
  intro e he
  by_cases hbeq : e.block = b
  · have := racePair_atomic (hall e he hbeq) hk
    simp [this]
  · have hb : (e.block == b) = false := by simpa using hbeq
    simp [hb]

end Zig
