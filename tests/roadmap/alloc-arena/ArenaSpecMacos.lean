import ArenaSpecMacos.Entries
import ArenaSpecMacos.HeadsInv
import ArenaSpecMacos.Loop66
import AllocArena.Admission

/-!
# The stock `ArenaAllocator` on aarch64-macos

The contracts of `AllocArena/Code.lean` for the aarch64-macos translation
(`AllocArena/ArenaMacos.lean`), proved by the walks of `ArenaSpec.lean` over this module's own
code (`free_ct`, …); `Code`'s theorems applied to them are its specification. The blocks between
the `case instances` markers here and in `ArenaSpecMacos/*.lean` are generated:
`scripts/gen-integrity.py write-instances` derives them from `ArenaSpec*.lean`'s.
-/

namespace AllocArena.ArenaSpecMacos

open Zig Zig.Region Zig.FAssn AllocArena.Core AllocArena.ArenaMacos

-- BEGIN case instances from reset
/-! ## Creation -/

/-- **Creation**: `allocator` of an initialized struct (`init`: the child and two empty lists) over a child
whose state and a part of whose fee the arena takes: the invariant of a fresh ledger with a positive fee
and an accepted request (`FAllocInv.creationPost`). -/
theorem creation (CI : ChildAlloc) (ctx : Ptr) :
    FTotalTriple (mem CI ctx none none ⋆ (CI.cown ⋆ vtR CI.vtp CI.fns.toList)) (heap_ArenaAllocator_allocator ctx)
      (fun _ => FAssn.ex fun γ => FAssn.ex fun e => (inv CI γ e ctx).creationPost) := by fsym

-- The precondition holds at a program's start.
nonvacuity_witness creation := ⟨Admission.child, ⟨some 1, 0⟩, Admission.creation_start.toFAdmit⟩

/-! ## `deinit` and `reset`

The child enters through `CAllocSpec` of the allocator that the arena's vtable selects among the
module's allocators (`tables`, `CVTable.dispatch`). Each loop is `CTriple.loop` with its invariant;
the bodies and the entries are walked by `fsym`. -/

/-- `countListCapacity`'s loop over a list from `it`, by induction on the list (the loop unfolded
once, `Zig.loop_run`), in the caller's thread (`reset` runs it). -/
theorem count_loop (CI : ChildAlloc) :
    ∀ (ns : List ChildNode) (it : Option Ptr) (c : BitVec 64),
      FTTotalTriple (⟪c.toNat + node.cap ns < 2 ^ 64⟫ ⋆ (node.Chain CI ns it ⋆ plain))
        ((Zig.loop heap_ArenaAllocator_countListCapacity.loop6
          heap_ArenaAllocator_countListCapacity.again6).run ⟨c, it⟩)
        (fun r => FAssn.ex fun c' : BitVec 64 =>
          ⟪r = (.br5, ⟨c', none⟩) ∧ c'.toNat = c.toNat + node.cap ns⟫ ⋆ (node.Chain CI ns it ⋆ plain))
  | [], none, c => by
    rw [Zig.loop_run]
    conv in StateT.run heap_ArenaAllocator_countListCapacity.loop6 _ =>
      rw [heap_ArenaAllocator_countListCapacity.loop6]
    fsym [heap_ArenaAllocator_countListCapacity.again6.eq_def]
  | nd :: ns, some N, c => by
    rw [Zig.loop_run]
    conv in StateT.run heap_ArenaAllocator_countListCapacity.loop6 _ =>
      rw [heap_ArenaAllocator_countListCapacity.loop6]
    fsym [heap_ArenaAllocator_countListCapacity.again6.eq_def, count_loop CI]
  | [], some _, _ | _ :: _, none, _ => by
    rw [Zig.loop_run]
    conv in StateT.run heap_ArenaAllocator_countListCapacity.loop6 _ =>
      rw [heap_ArenaAllocator_countListCapacity.loop6]
    fsym

/-- `countListCapacity` (`CountCt`). -/
theorem count_spec : CountCt heap_ArenaAllocator_countListCapacity := fun CI ns x =>
  FTTotalTriple.eupd (chain_cap_le (Y := node) (by decide)).sepL.eupd <| FTTotalTriple.lift fun _ => by
    unfold heap_ArenaAllocator_countListCapacity
    fsym [count_loop CI]

/-- `deinit` (`DeinitCt`): both lists, by `loop9`. -/
theorem deinit_ct : DeinitCt tables fun c v u f => heap_ArenaAllocator_deinit ⟨⟨c, v⟩, ⟨u, f⟩⟩ := by
  intro CI h used fl cu cf
  unfold heap_ArenaAllocator_deinit
  fsym [loop19_ct CI h]

/-! ## `reset` -/

/-- `reset(.free_all)` (`ResetFreeAllCt`): `deinit` gives both lists back to the child, the list
heads become empty, and the arena has no node at epoch `e + 1` (`bumps_restart`). -/
theorem reset_free_all_ct : ResetFreeAllCt tables fun ctx => heap_ArenaAllocator_reset ctx .free_all := by
  intro CI h γ e ctx cu cf
  have hd := child_decode CI
  unfold heap_ArenaAllocator_reset
  fsym [deinit_ct CI h, bumps_restart (L := node.lay CI)]

/-- `reset(.retain_capacity)` (`ResetRetainCt`): each list's capacity (`count_spec`), then
`loop66_ct` gives every node back to the child except at most one per list, and what is kept is
the arena at epoch `e + 1` with the kept nodes' capacities (`node_keep`). -/
theorem reset_retain_capacity_ct :
    ResetRetainCt tables fun ctx => heap_ArenaAllocator_reset ctx .retain_capacity := by
  intro CI h hfit γ e ctx cu cf
  have hd := child_decode CI
  unfold heap_ArenaAllocator_reset RetainPost
  fsym [count_spec CI, loop66_ct CI h ctx]

/-- `reset(.retain_with_limit l)` (`ResetLimitCt`): as `retain_capacity` with the limit `l` (a
limit of `0` is `free_all`'s path: `deinit`, `bumps_restart`). -/
theorem reset_retain_with_limit_ct :
    ResetLimitCt tables fun ctx l => heap_ArenaAllocator_reset ctx (.retain_with_limit l) := by
  intro CI h hfit γ e ctx cu cf l
  have hd := child_decode CI
  unfold heap_ArenaAllocator_reset RetainPost
  fsym [count_spec CI, loop66_ct CI h ctx, deinit_ct CI h, bumps_restart (L := node.lay CI)]
-- END case instances

end AllocArena.ArenaSpecMacos

#print axioms AllocArena.ArenaSpecMacos.creation
#print axioms AllocArena.ArenaSpecMacos.free_ct
#print axioms AllocArena.ArenaSpecMacos.resize_ct
#print axioms AllocArena.ArenaSpecMacos.remap_ct
#print axioms AllocArena.ArenaSpecMacos.count_spec
#print axioms AllocArena.ArenaSpecMacos.deinit_ct
#print axioms AllocArena.ArenaSpecMacos.reset_free_all_ct
#print axioms AllocArena.ArenaSpecMacos.reset_retain_capacity_ct
#print axioms AllocArena.ArenaSpecMacos.reset_retain_with_limit_ct
