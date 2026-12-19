import ThreadLocals.Leak
import ZigLean.Sep.Full.Witness
import ZigLean.Witness

/-!
This executes the actual allocation/store
prefix of `ThreadLocals.leaked` from the generated nonempty-global memory. It does not replace
the generated main or worker and does not claim that the invalid program safely returns.

The original `leaked_never_ok` concludes in `Not`, not a registered safety/return judgment.
Its strength-log comparison stays exact. This new initializer's actual FTTriple type has its
own computed nonvacuity and liveness companions; none is inferred from a theorem's name.
-/

open Zig Zig.Conc Zig.Full Zig.Full.FAssn

namespace ThreadLocals.LeakNonvacuity

def prepareSlot : MemM Ptr := do
  let p ← allocStack 8 8
  storeUndef Ptr 8 p
  pure p

/-- The pointer and all metadata come from the allocation. Globals and plain mode stay whole. -/
def prepared (p : Ptr) : FAssn :=
  FAssn.ex fun b : BlockId => FAssn.ex fun A : Nat =>
    ⟪p.block = some b ∧ p.off = 0 ∧ A % 8 = 0⟫ ⋆
      ((up (bytesAt p A 8 .stack (Array.replicate 8 .undef)) ⋆ bext b 8 .stack) ⋆
        (globals Leak.startGlobals ⋆ plain))

theorem prepareSlot_spec :
    FTTriple (globals Leak.startGlobals ⋆ plain) prepareSlot prepared := by
  have localSlot : FTTriple plain prepareSlot (fun p =>
      FAssn.ex fun b : BlockId => FAssn.ex fun A : Nat =>
        ⟪p.block = some b ∧ p.off = 0 ∧ A % 8 = 0⟫ ⋆
          ((up (bytesAt p A 8 .stack (writeBytes (Array.replicate 8 .undef) 0
              (Array.replicate (Enc.size Ptr) .undef))) ⋆ bext b 8 .stack) ⋆ plain)) := by
    fsym [prepareSlot]
  refine localSlot.frameL.post fun p r h => ?_
  obtain ⟨rg, rs, hd, he, hg, b, A, hs⟩ := h
  obtain ⟨ha, hs⟩ := sep_lift.mp hs
  rw [Leak.slot_undef] at hs
  refine ⟨b, A, sep_lift.mpr ⟨ha, ?_⟩⟩
  rw [Full.sep_left_comm_eq]
  exact ⟨rg, rs, hd, he, hg, hs⟩

/-- The actual constructor returns the output-slot pointer required by the original program.
Only the result is specified; the entire memory is obtained from that run, never seeded. -/
theorem prepareSlot_returns :
    ∃ m', (prepareSlot.run (ThreadLocals.mem0 .fresh)).run = some (.ok (Leak.pBlk, m')) := by
  have hr : runValue prepareSlot (ThreadLocals.mem0 .fresh) = some (.ok Leak.pBlk) := by
    decide +kernel
  unfold runValue at hr
  obtain ⟨result, hrun, hresult⟩ := Option.map_eq_some_iff.mp hr
  cases result with
  | error e => cases hresult
  | ok result =>
      obtain ⟨p, m'⟩ := result
      cases hresult
      exact ⟨m', hrun⟩

liveness_witness prepareSlot_spec := by
  change Witness.FTTLive (globals Leak.startGlobals ⋆ plain) prepareSlot
  obtain ⟨m', hr⟩ := prepareSlot_returns
  obtain ⟨hh, hp⟩ := initRes_holds_plain .fresh Leak.startGlobals (by simp [Leak.startGlobals])
  have hs := Mem.init_fseq .fresh Leak.startGlobals Leak.start_fit
  have hh' : Holds (ThreadLocals.mem0 .fresh) _ rnil :=
    Holds.congrMem (m := Mem.ofGlobals .fresh Leak.startGlobals) rfl rfl hh
  have hc : (ThreadLocals.mem0 .fresh).FConc := by
    change (Mem.ofGlobals .fresh Leak.startGlobals).FConc
    exact hs.fconc
  exact ⟨ThreadLocals.mem0 .fresh, _, rnil, hh', hp, hc,
    .of_owns (Witness.owns_of_footprint rfl _ _), (Leak.pBlk, m'), hr⟩

/-- Admission is the same real start, forgetting only the successful-run witness. -/
theorem start_admitted : Witness.FTTAdmit (globals Leak.startGlobals ⋆ plain) := by
  obtain ⟨m, r, rF, hh, hp, hc, ho, _⟩ := prepareSlot_spec.returns
  exact ⟨m, r, rF, hh, hp, hc, ho, trivial⟩

nonvacuity_witness prepareSlot_spec := by
  change Witness.FTTAdmit (globals Leak.startGlobals ⋆ plain)
  exact start_admitted

end ThreadLocals.LeakNonvacuity
