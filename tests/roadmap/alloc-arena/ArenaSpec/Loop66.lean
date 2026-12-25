import ArenaSpec.RetainInv

/-!
# `ArenaSpec`: `loop66` of `reset`'s retaining modes

The walk of the loop over the two lists by its generated invariant (`ArenaSpec/RetainInv.lean`), in a module of
its own: it is the longest walk of the arena, and `reset`'s two retaining modes use it.
-/

namespace AllocArena.ArenaSpec

open Zig Zig.Region Zig.FAssn AllocArena.Core AllocArena.ArenaLinux

-- BEGIN case instances source loop66
section Retain

variable (CI : ChildAlloc) (h : CAllocSpec (CVTable.dispatch tables CI.fns) CI.cctx CI.toFAllocInv)
  (ctx : Ptr) (Ac Sc : Nat) (Kc : BlockKind)

include h in
set_option maxHeartbeats 8000000 in
/-- **`loop66`** handles the lists in turn (`CTriple.loop`): each list's nodes go back to the child but the one
it keeps, asked to keep the capacity in `i64` (`Core.retained`). The walk is one for every list: its invariant
(generated) never looks at the index, nor at how many lists there are. -/
theorem loop66_ct (hfit : CI.FitsUpTo (2 ^ 63) 3) (i61 : Vector Ptr 2) (i64 : Vector (BitVec 64) 2) (c0 c1 : Nat)
    (s0 s : heap_ArenaAllocator_resetLocals) :
    CTriple (Tgt := Tgt) (heap_ArenaAllocator_reset.loop66.inv ctx i61 i64 CI Ac Sc Kc c0 c1 s0 s)
      ((Zig.loop (heap_ArenaAllocator_reset.loop66 ctx i61 i64) heap_ArenaAllocator_reset.again66).run s)
      (heap_ArenaAllocator_reset.loop66.post ctx i61 i64 CI Ac Sc Kc c0 c1 s0) :=
  CTriple.loop (heap_ArenaAllocator_reset.loop66.inv ctx i61 i64 CI Ac Sc Kc c0 c1 s0) _ (fun s => by
    have hd := child_decode CI
    unfold heap_ArenaAllocator_reset.loop66 heap_ArenaAllocator_reset.loop66.inv
      heap_ArenaAllocator_reset.loop66.post
    fsym [loop78_item CI h, CAllocSpec.free_cown h, CAllocSpec.alloc_cown h hfit, CAllocSpec.resize_upTo h hfit,
      FTotalTriple.region_storePacked_wpts, FTotalTriple.region_store_wpts, FTotalTriple.region_storeAll]) s

end Retain
-- END case instances

end AllocArena.ArenaSpec
