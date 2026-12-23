module

public import ZigLean.Mem.Alloc
public import ZigLean.Mem.Lemmas

/-!
# Facts about `rawAlloc` (proof-only)

The failure decision of an allocation attempt (`Mem.allocDenied`) and `rawAlloc` unfolded into
its three outcomes (`rawAlloc_eq`); the finite policy as a failure oracle (`AllocPolicy.asOracle`,
M03: the same decision for every `usize` request, `allocDenied_asOracle`, `rawAlloc_asOracle`;
`mapDenied_asOracle` in `ZigLean/Os/MmapRun.lean` for the page mappings of the translated
allocators). The full-state rules (`ZigLean/Sep/Mem/Block.lean`) use them. Proof-only: this module imports
`ZigLean.Mem.Lemmas`, so it stays out of the runtime umbrella.
-/

@[expose] public section

namespace Zig

/-- Every failure decision of `rawAlloc`: a fixed/legacy rule or the general oracle/budget. -/
def Mem.allocDenied (m : Mem) (n : Nat) : Prop :=
  (m.failAt = some m.allocs ∨ m.allocPolicy.maxBytes < n ∨ m.allocs ∈ m.allocPolicy.failures) ∨
    m.oracleDenies n = true

/-- `rawAlloc` counts the attempt, then fails without changing the heap (by the failure
decision, or for want of room in the address space: `Mem.roomFor`) or allocates a block. -/
theorem rawAlloc_eq (m : Mem) (n align : Nat) [Decidable (m.allocDenied n)] :
    (rawAlloc n align).run m =
      if m.allocDenied n then pure (none, { m with allocs := m.allocs + 1 })
      else if m.roomFor n align then (some <$> alloc .heap n align).run { m with allocs := m.allocs + 1 }
      else pure (none, { m with allocs := m.allocs + 1 }) := by
  by_cases hc : m.failAt = some m.allocs ∨ m.allocPolicy.maxBytes < n ∨ m.allocs ∈ m.allocPolicy.failures
  · simp only [show m.allocDenied n from .inl hc, ↓reduceIte]
    simp [rawAlloc, hc, zig_unfold, set, StateT.set, MonadStateOf.set]
  by_cases ho : m.oracleDenies n = true
  · simp only [show m.allocDenied n from .inr ho, ↓reduceIte]
    simp only [not_or] at hc
    simp [rawAlloc, hc, ho, zig_unfold, set, StateT.set, MonadStateOf.set]
  · simp only [show ¬ m.allocDenied n from fun h => h.elim hc ho, ↓reduceIte]
    simp only [not_or] at hc
    cases hr : m.roomFor n align <;>
      simp [rawAlloc, hc, ho, hr, zig_unfold, set, StateT.set, MonadStateOf.set]

/-! ## The finite policy as a failure oracle (M03) -/

/-- A policy as a general failure oracle with no fixed cap or failure list: its cap and finite
failure indices move into `fails`; the budget and the oracle itself are kept. -/
def AllocPolicy.asOracle (P : AllocPolicy) : AllocPolicy :=
  { P with
    maxBytes := unboundedAllocBytes
    failures := []
    fails := fun i n => (decide (P.maxBytes < n) || P.failures.contains i) || P.fails i n }

/-- The finite-list policy embeds in the oracle policy: every `usize` request gets the same
failure decision. -/
theorem allocDenied_asOracle (m : Mem) (n : Nat) (hn : n < unboundedAllocBytes) :
    ({ m with allocPolicy := m.allocPolicy.asOracle } : Mem).allocDenied n ↔ m.allocDenied n := by
  have hcap : ¬ unboundedAllocBytes < n := Nat.not_lt.mpr (Nat.le_of_lt hn)
  simp only [Mem.allocDenied, Mem.oracleDenies, AllocPolicy.asOracle, Mem.liveAllocBytes, hcap,
    List.not_mem_nil, or_false, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem]
  constructor
  · rintro (h | ((h | h) | h) | h)
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
    · exact .inl (.inr (.inr h))
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  · rintro ((h | h | h) | h | h)
    · exact .inl h
    · exact .inr (.inl (.inl (.inl h)))
    · exact .inr (.inl (.inl (.inr h)))
    · exact .inr (.inl (.inr h))
    · exact .inr (.inr h)

/-- The embedding at the level of runs: the list policy and its oracle form give the same
outcome and the same memory apart from the policy field. -/
theorem rawAlloc_asOracle (m : Mem) (n align : Nat) (hn : n < unboundedAllocBytes) :
    (rawAlloc n align).run m =
      (fun r : Option Ptr × Mem => (r.1, { r.2 with allocPolicy := m.allocPolicy })) <$>
        (rawAlloc n align).run { m with allocPolicy := m.allocPolicy.asOracle } := by
  classical
  rw [rawAlloc_eq, rawAlloc_eq]
  by_cases hd : m.allocDenied n
  · simp only [hd, (allocDenied_asOracle m n hn).mpr hd, ↓reduceIte]; rfl
  · simp only [hd, mt (allocDenied_asOracle m n hn).mp hd, ↓reduceIte]
    have e : ({ m with allocPolicy := m.allocPolicy.asOracle } : Mem).roomFor n align =
        m.roomFor n align := rfl
    rw [e]
    cases hr : m.roomFor n align
    · rfl
    · simp only [↓reduceIte, StateT.run_map]
      rw [alloc_run_eq (kind := .heap) ({ m with allocs := m.allocs + 1 } : Mem) hr,
        alloc_run_eq (kind := .heap)
          ({ m with allocPolicy := m.allocPolicy.asOracle, allocs := m.allocs + 1 } : Mem) hr]
      rfl

end Zig
