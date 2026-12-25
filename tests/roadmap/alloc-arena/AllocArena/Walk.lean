import AllocArena.Core
import ZigLean.Sep.Fsym.AutoAll
import ZigLean.Sep.Inv.NodeList

/-!
# The arena's walks that give a list's nodes back to the child

`deinit` and `reset` walk the lists of nodes and free each one. What one step of such a walk does is one
contract, once for every translation of the arena and every child: a whole node of the list (`listed`) goes
back to the child, whose reservoir takes the node's fee (`free_node`). The invariants of the walks are
generated from it (`air2lean-invgen`, `ArenaSpec*/WalkInv.lean`).
-/

namespace AllocArena.Core

open Zig Zig.FAssn

/-- The nodes of the lists that the arena walks (`deinit`, `reset`, the search of `alloc`): whole nodes over the child allocator. -/
abbrev listed (CI : ChildAlloc) : Ptr → ChildNode → Option Ptr → FAssn := node.WholeAt CI

/-- What the lists' nodes hold together: the sum that `countListCapacity` adds up. -/
abbrev capacity : List ChildNode → Nat := node.cap

/-- **A node goes back to the child** by `free` of its whole block. -/
theorem free_node {Tgt : Type} {CI : ChildAlloc} {vt : CVTable Tgt} (h : CAllocSpec vt CI.cctx CI.toFAllocInv)
    (s : Slice) (nd : ChildNode) (q : Option Ptr) (ra : BitVec 64) (hs : s.len.toNat = nd.sz) :
    CTriple (listed CI s.ptr nd q ⋆ (CI.cown ⋆ vtR CI.vtp CI.fns.toList)) (vt.free CI.cctx s 3 ra)
      (fun _ => CI.cown ⋆ vtR CI.vtp CI.fns.toList) := by
  rcases s with ⟨N, len⟩
  fsym [CAllocSpec.free' h, ChildAlloc.cown_refund]

end AllocArena.Core
