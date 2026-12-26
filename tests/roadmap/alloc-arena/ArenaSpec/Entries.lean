import AllocArena.ArenaLinux
import AllocArena.Admission
import AllocArena.Code
import ZigLean.Sep.Fsym.AutoAll

/-!
# `ArenaSpec`: the creation and the walks of `free`, `resize` and `remap`

The invariant of a fresh arena (`creation`), and the contracts `FreeCt`, `ResizeCt` and `RemapCt` (`AllocArena/Code.lean`) for this translation's
entries, walked by `fsym` (docs/alloc-arena.md has the invariant and the proofs), in
their own module so that they build in parallel with `reset`'s walks (`ArenaSpec/Walk.lean`,
`ArenaSpec/Loop66.lean`). The blocks between the `case instances`
markers are the public walks: `scripts/gen-integrity.py write-instances` derives them onto the
other translations (`ArenaSpecMacos/Entries.lean`, `ArenaSpecFixed/Entries.lean`).
-/

namespace AllocArena.ArenaSpec

open Zig Zig.Region Zig.FAssn AllocArena.Core AllocArena.ArenaLinux

-- BEGIN case instances source creation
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
set_option maxHeartbeats 400000 in
/-- `free`'s run, case by case (docs/alloc-arena.md). -/
theorem free_ct : FreeCt fun ctx s k ra => heap_ArenaAllocator_free ctx s ⟨BitVec.ofNat 6 k⟩ ra := by
  intro CI γ e ctx s k ra φ bs hlen hpos
  unfold heap_ArenaAllocator_free
  fsym
-- END case instances

-- BEGIN case instances source resize
set_option maxHeartbeats 950000 in
/-- `resize`'s run, case by case, against the refined contract (`FAllocSpec.resize`): from the
token, the client's part `q'` of the grant's share and the bytes a shrink releases. A slice that
is not the first node's last one only shrinks (the released bytes become junk); the last one moves
`end_index` (shrink, or growth into the tail when it fits: the client gets the new bytes, its part
of the share is re-lent at the new end). A successful resize re-points the grant at the new
length (`Upd.reassign`). The updates take the released bytes' length, labels and bytes from the
statement. `n` against `len` is split by the walk where a return needs it: the released bytes'
`if` before the updates, and the returned `n <= len` that the postcondition matches on. -/
theorem resize_ct :
    ResizeCt fun ctx s k n ra => heap_ArenaAllocator_resize ctx s ⟨BitVec.ofNat 6 k⟩ n ra := by
  intro CI γ e ctx s k n ra A S K q q' φ tl hpos hn hq
  unfold heap_ArenaAllocator_resize
  fsym
-- END case instances

-- BEGIN case instances source remap
/-- `remap` is `resize` (the whole-region form, `resize_granted_of`), and returns `memory.ptr`
when it succeeds. -/
theorem remap_ct :
    RemapCt fun ctx s k n ra => heap_ArenaAllocator_remap ctx s ⟨BitVec.ofNat 6 k⟩ n ra := by
  intro CI γ e ctx s k n ra φ bs hlen hpos hn
  unfold heap_ArenaAllocator_remap
  fsym [resize_granted_of resize_ct CI γ e ctx s k n ra φ bs hlen hpos hn]
-- END case instances

end AllocArena.ArenaSpec
