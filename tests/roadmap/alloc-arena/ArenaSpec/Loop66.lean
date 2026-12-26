import ArenaSpec.RetainInv

/-!
# `ArenaSpec`: `loop66` of `reset`'s retaining modes

The walk of the loop over the two lists by its generated invariant (`ArenaSpec/RetainInv.lean`), in a module of
its own: it is the longest walk of the arena, and `reset`'s two retaining modes use it.
-/

namespace AllocArena.ArenaSpec

open Zig Zig.Region Zig.FAssn AllocArena.Core AllocArena.ArenaLinux

-- BEGIN case instances source loop66
/-! ## `reset`'s retaining modes

`retain_capacity` and `retain_with_limit` sum each list's buffer sizes (`count_spec`), then
`loop66` handles the two lists in turn: `loop78` gives every node of a list back to the child but
the last one, which the arena keeps (`Last`, `AllocArena/Core.lean`), resized to the list's share
of the limit (`std.mem.alignBackward(24 + limit, 2)` bytes): given back if that is just the header,
kept as it is if it has that size, else shrunk or grown in place by the child
(`CAllocSpec.resize_upTo`, the walk splitting on its released bytes' `if`), else replaced by a new node of that size
(`CAllocSpec.alloc_cown`, the old one given back; the new node's header words are stored over the
granted bytes: `region_storePacked_wpts`, `region_store_wpts`, `region_storeAll`), else kept as
it is (the result `ok` false). Each kept node is a whole node with `end_index` `0` and no next node
(`Kept`); the walk folds it from the node's parts, whatever path made it. The child takes every
request up to `2 ^ 63` bytes (`FAllocInv.FitsUpTo`, the hypothesis `hfit`): a kept node holds at
most a list's buffer sizes and a header (`count_spec`). A kept node holds at most its list's
capacity, and while `ok` its list's share rounded down to even (`KeptAt`). The kept nodes are the
arena at the next epoch, with their buffer sizes as its capacities (`node_keep`). -/

section Retain

variable (CI : ChildAlloc) (h : CAllocSpec (CVTable.dispatch tables CI.fns) CI.cctx CI.toFAllocInv)
  (ctx : Ptr) (Ac Sc : Nat) (Kc : BlockKind)

include h in
set_option maxHeartbeats 5400000 in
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
    fsym [loop78_ct CI h, CAllocSpec.free_cown h, CAllocSpec.alloc_cown h hfit, CAllocSpec.resize_upTo h hfit,
      FTotalTriple.region_storePacked_wpts, FTotalTriple.region_store_wpts, FTotalTriple.region_storeAll]) s

end Retain
-- END case instances

end AllocArena.ArenaSpec
