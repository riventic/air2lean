import ArenaSpecFixed.HeadsInv
import ArenaSpecFixed.Loop66
import ArenaSpecFixed.Entries
import ArenaSpecFixed.Spec
import ArenaSpecFixed.Bound

/-! The patched `ArenaAllocator` (`upstream/arena-fix.patch`): `countListCapacity`, `deinit` and `reset` meet the contracts of
`AllocArena/Code.lean`, whose theorems are then its specification (docs/alloc-arena.md, "What is proved and checked"). -/

namespace AllocArena.ArenaSpecFixed

open Zig AllocArena.Core AllocArena.ArenaFixedLinux

-- BEGIN case instances from reset
/-- `countListCapacity`. -/
theorem count_spec : CountCt heap_ArenaAllocator_countListCapacity := fun CI ns x => by
  simp only [NodeLayout.chain_seg]
  fsym [heap_ArenaAllocator_countListCapacity]

/-- `deinit`. -/
theorem deinit_ct : DeinitCt tables fun c v u f => heap_ArenaAllocator_deinit ⟨⟨c, v⟩, ⟨u, f⟩⟩ :=
  fun CI h _ _ _ _ => by fsym [heap_ArenaAllocator_deinit, loop19_ct CI h]

/-- `reset(.free_all)`. -/
theorem reset_free_all_ct : ResetFreeAllCt tables fun ctx => heap_ArenaAllocator_reset ctx .free_all :=
  fun CI h _ _ _ _ _ => by
    have hd := child_decode CI
    fsym [heap_ArenaAllocator_reset, deinit_ct CI h, bumps_restart (L := node.lay CI)]

/-- `reset(.retain_capacity)`. -/
theorem reset_retain_capacity_ct : ResetRetainCt tables fun ctx => heap_ArenaAllocator_reset ctx .retain_capacity :=
  fun CI h hfit _ _ ctx _ _ => by
    have hd := child_decode CI
    fsym [heap_ArenaAllocator_reset, count_spec CI, loop66_ct CI h ctx]

/-- `reset(.retain_with_limit l)`; a limit of `0` is `free_all`'s path. -/
theorem reset_retain_with_limit_ct : ResetLimitCt tables fun ctx l => heap_ArenaAllocator_reset ctx (.retain_with_limit l) :=
  fun CI h hfit _ _ ctx _ _ l => by
    have hd := child_decode CI
    fsym [heap_ArenaAllocator_reset, count_spec CI, loop66_ct CI h ctx, deinit_ct CI h, bumps_restart (L := node.lay CI)]
-- END case instances

end AllocArena.ArenaSpecFixed
