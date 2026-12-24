import AllocArena.ArenaLinux
import AllocArena.Code
import ZigLean.Sep.Fsym.AutoAll
namespace AllocArena.Probe2
open Zig Zig.Region Zig.FAssn AllocArena.Core AllocArena.ArenaLinux
set_option maxHeartbeats 1000000 in
set_option trace.fsym true in
theorem free_ct : FreeCt fun ctx s k ra => heap_ArenaAllocator_free ctx s ⟨BitVec.ofNat 6 k⟩ ra := by
  intro CI γ e ctx s k ra φ bs hlen hpos
  unfold heap_ArenaAllocator_free
  fsym
end AllocArena.Probe2
