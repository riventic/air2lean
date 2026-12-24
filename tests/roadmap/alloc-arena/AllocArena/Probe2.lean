import AllocArena.Code
import AllocArena.ArenaLinux
import ZigLean.Sep.Fsym.AutoAll
namespace AllocArena.Probe2
open Zig Zig.Region Zig.FAssn AllocArena.Core AllocArena.ArenaLinux
set_option maxHeartbeats 4250000 in
set_option trace.fsym true in
theorem resize_ct :
    ResizeCt fun ctx s k n ra => heap_ArenaAllocator_resize ctx s ⟨BitVec.ofNat 6 k⟩ n ra := by
  intro CI γ e ctx s k n ra A S K q q' φ tl hpos hn hq
  unfold heap_ArenaAllocator_resize
  fsym
end AllocArena.Probe2
