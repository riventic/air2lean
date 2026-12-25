import Keep.Gen
import ZigLean.Sep.Inv.Walked

/-!
# The nodes of `keep.zig`'s lists

The input of `air2lean-invgen` for the walks that keep nodes (`Keep/Inv.lean`, `--contract Keep.node`):
the assertion of one node. Everything else the generator reads off the loops.
-/

namespace Keep
open Zig Zig.FAssn

/-- The node at `p`: its fields `next` and `val`. -/
abbrev node (p : Ptr) (v : BitVec 32) (q : Option Ptr) : FAssn := up (pts p 8 q) ⋆ up (pts (p.add 8) 4 v)

end Keep
