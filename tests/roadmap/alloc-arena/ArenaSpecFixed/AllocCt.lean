import ArenaSpecFixed.Alloc

/-!
# `ArenaSpecFixed`: `alloc`

The entry: its guard returns `null` for a request that the size arithmetic cannot take, and its loop keeps the state that
`alloc` starts from (`loop31.inv`, generated from the statement `AllocStmt`). The loop's step is walked in parts
(`loop31_part`, ledger #join-state-from-paths).
-/

namespace AllocArena.ArenaSpecFixed

open Zig Zig.Region Zig.FAssn AllocArena.Core AllocArena.ArenaFixedLinux

/-- **`alloc`**: its guard, then its loop by the generated invariant. -/
theorem alloc_ct : AllocCt tables fun ctx len k ra => heap_ArenaAllocator_alloc ctx len ⟨BitVec.ofNat 6 k⟩ ra := by
  intro CI h γ e ctx len k ra φ hl hk hfit
  unfold heap_ArenaAllocator_alloc
  fsym [loop31_part CI h γ e ctx len k hl hk]

end AllocArena.ArenaSpecFixed
