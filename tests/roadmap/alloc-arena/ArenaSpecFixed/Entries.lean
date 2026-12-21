import AllocArena.ArenaFixedLinux
import AllocArena.Code
import ZigLean.Sep.Full.AutoAll

/-!
# `ArenaSpecFixed`: the walks of `free`, `resize` and `remap`

The patched arena's entries, in their own module so that they build in parallel with `reset`'s
walks. `free` and `resize` are this translation's own blocks (the bounds check: the walks are
`ArenaSpec/Entries.lean`'s, with their own heartbeat budgets); `remap`'s block is generated
(`scripts/gen-integrity.py write-instances`).
-/

namespace AllocArena.ArenaSpecFixed

open Zig Zig.Region Zig.Full Zig.Full.FAssn AllocArena.Core AllocArena.ArenaFixedLinux

-- BEGIN case instances source free
set_option maxHeartbeats 400000 in
/-- `free`'s run, case by case, with the bounds check. -/
theorem free_ct : FreeCt fun ctx s k ra => heap_ArenaAllocator_free ctx s ⟨BitVec.ofNat 6 k⟩ ra := by
  intro CI γ e ctx s k ra φ bs hlen hpos
  unfold heap_ArenaAllocator_free
  fsym [free_other_upd, free_last_upd]
-- END case instances

-- BEGIN case instances source resize
set_option maxHeartbeats 4350000 in
/-- `resize`'s run, case by case, with the bounds check. -/
theorem resize_ct :
    ResizeCt fun ctx s k n ra => heap_ArenaAllocator_resize ctx s ⟨BitVec.ofNat 6 k⟩ n ra := by
  intro CI γ e ctx s k n ra A S K q q' φ tl hpos hn hq
  unfold heap_ArenaAllocator_resize
  fsym [resize_other_upd (S := S) (k := k) (n := n.toNat) (tl := tl),
    resize_shrink_upd (S := S) (k := k) (n := n.toNat) (tl := tl),
    resize_grow_upd (S := S) (k := k) (n := n.toNat) (tl := tl),
    resize_false_upd (S := S) (k := k) (n := n.toNat) (tl := tl)]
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
