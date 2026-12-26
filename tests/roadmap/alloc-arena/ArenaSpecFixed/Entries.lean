import AllocArena.ArenaFixedLinux
import AllocArena.Admission
import AllocArena.Code
import ZigLean.Sep.Fsym.AutoAll

/-!
# `ArenaSpecFixed`: the creation and the walks of `free`, `resize` and `remap`

The patched arena's entries, in their own module so that they build in parallel with `reset`'s
walks. `free` and `resize` are this translation's own blocks (the bounds check: the walks are
`ArenaSpec/Entries.lean`'s, with their own heartbeat budgets); the blocks of `creation` and `remap` are generated
(`scripts/gen-integrity.py write-instances`).
-/

namespace AllocArena.ArenaSpecFixed

open Zig Zig.Region Zig.FAssn AllocArena.Core AllocArena.ArenaFixedLinux

-- BEGIN case instances from creation
/-- **Creation**: `allocator` of an initialized struct (`init`: the child and two empty lists) over a child
whose state and a part of whose fee the arena takes: the invariant of a fresh ledger with a positive fee
and an accepted request (`FAllocInv.creationPost`). -/
theorem creation (CI : ChildAlloc) (ctx : Ptr) :
    FTotalTriple (mem CI ctx none none ⋆ (CI.cown ⋆ vtR CI.vtp CI.fns.toList)) (heap_ArenaAllocator_allocator ctx)
      (fun _ => FAssn.ex fun γ => FAssn.ex fun e => (inv CI γ e ctx).creationPost) := by fsym

-- The precondition holds at a program's start.
nonvacuity_witness creation := ⟨Admission.child, ⟨some 1, 0⟩, Admission.creation_start.toFAdmit⟩
-- END case instances

-- BEGIN case instances source free
set_option maxHeartbeats 550000 in
/-- `free`'s run, case by case, with the bounds check. -/
theorem free_ct : FreeCt fun ctx s k ra => heap_ArenaAllocator_free ctx s ⟨BitVec.ofNat 6 k⟩ ra := by
  intro CI γ e ctx s k ra φ bs hlen hpos
  unfold heap_ArenaAllocator_free
  fsym
-- END case instances

-- BEGIN case instances source resize
set_option maxHeartbeats 1150000 in
/-- `resize`'s run, case by case, with the bounds check. -/
theorem resize_ct :
    ResizeCt fun ctx s k n ra => heap_ArenaAllocator_resize ctx s ⟨BitVec.ofNat 6 k⟩ n ra := by
  intro CI γ e ctx s k n ra A S K q q' φ tl hpos hn hq
  unfold heap_ArenaAllocator_resize
  fsym
-- END case instances

-- BEGIN case instances from remap
/-- `remap` is `resize` (the whole-region form, `resize_granted_of`), and returns `memory.ptr`
when it succeeds. -/
theorem remap_ct :
    RemapCt fun ctx s k n ra => heap_ArenaAllocator_remap ctx s ⟨BitVec.ofNat 6 k⟩ n ra := by
  intro CI γ e ctx s k n ra φ bs hlen hpos hn
  unfold heap_ArenaAllocator_remap
  fsym [resize_granted_of resize_ct CI γ e ctx s k n ra φ bs hlen hpos hn]
-- END case instances

end AllocArena.ArenaSpecFixed
