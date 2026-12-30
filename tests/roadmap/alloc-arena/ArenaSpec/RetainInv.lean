-- air2lean-invgen: {"contracts":["AllocArena.Core.retained","AllocArena.Core.Room","AllocArena.ArenaSpec.child_decode","AllocArena.ArenaSpec.loop78_ct","Zig.CAllocSpec.free_cown","Zig.CAllocSpec.alloc_cown","Zig.CAllocSpec.resize_upTo","Zig.FTotalTriple.region_storePacked_wpts","Zig.FTotalTriple.region_store_wpts","Zig.FTotalTriple.region_storeAll"],"generator":{"lean":"4.34.0","modules":[["Air2Lean.InvGen","884b07c40197caedf9c7b203563d77c11f723f1b5cf91882159668e3a5a4eeab"],["Air2Lean.InvGenBranch","d112dd8efbc64a6d0e1e25aabcff21245a651a031e92df753fec399a988bdd7f"],["Air2Lean.InvGenCalls","f19cf8d89727aff8052c11015bcf130ff2945a15071861d30c2cab00fadfded9"],["Air2Lean.InvGenConsume","9020c25450f0d7b40d1df5029457496c11237016d2263aeca15b6c3b382a09be"],["Air2Lean.InvGenContents","448ba748169bb86afb54b1ad5355045066e0d1e7b5caf5b366eff7d8f2895a68"],["Air2Lean.InvGenDigest","f8a4e52a7d80cce4b2ad7fa800c13ec6c6c44d8c295681c2d347d9b71776ded5"],["Air2Lean.InvGenHeap","030e78236978c2d5f7ee3845a6749fe1a5bcf143fb52e410f0000ae4055289f7"],["Air2Lean.InvGenIndexed","b3d01d1f24c985d26a358cc228b1703c216ac7d94b8bb702a6fdf7705fb8af8b"],["Air2Lean.InvGenKeep","5f700d2b948c5a26403d33893585e5295e63c0cc127986e521a659393a8a9f72"],["Air2Lean.InvGenMain","0c9177b1c16794a7309185a82eccad824a362de95c040331796f516df0959db0"],["Air2Lean.InvGenOffer","aca177c6f5ae71f344a758354173192edb3db0b72c9cf23d65a26b53a6a6467b"],["Air2Lean.InvGenProtocol","dff5af4a42a8f93626158fa190da5f5c0e7f98beeb4770fbe0b395f1140c001c"],["Air2Lean.InvGenRetry","ab0b2b49b488f86595980f55453d3d7320b56b8e942b15c03d215378fc576f6e"],["Air2Lean.InvGenState","f8d28c56ab62ff5da1eb5ecf29ababce95994260cbf98de12d4d3f24aeced846"],["Air2Lean.InvGenSwap","2693bdc6f52d10172b6aa17a4bb5364e5087bd1205f8d8308d6d80033cecac5b"],["Air2Lean.InvGenSwept","667429063a56657e364d1b88143ea5f9f83e67a000ebd1a1a511933774702d5f"],["Air2Lean.InvGenSwitch","6d3b710990a1809db08e5e95278a8fc714d48dbcf9bb0b1e97b39f9e2a724c8b"],["Air2Lean.InvGenValue","7d9cdab4e0e100a3f9cdf0e030bffa847df33b97191c29ab0c34d75b6f8240f4"],["Air2Lean.Names","ff001de88890760c80567d0faf573fc992039986507cc2e6eba9c2490f11bf61"],["Air2Lean.Revision","0abdb80bf11b8b7e1b0820755e2015f43cce91c00db65dd085b2a8afa6e65f8c"]],"revision":"cdb163640984a658f23d9eba4811c6a1cbf11f566ec452946812e4fba1212d3c"},"inputs":[["tests/roadmap/alloc-arena/AllocArena/ArenaLinux.lean","87f6a31f1c7ac8824aa16930e3a47fca0c57c72b5631c44f20416b6887836730"],["tests/roadmap/alloc-arena/ArenaSpec/Walk.lean","9525a3daa835ccd4635d3be93dde4bc9a7e9ab8212b9a9166c50f670f96e32be"]],"loops":[{"fingerprint":"880925e4c6a69f4a9355fafd98aee59a6652ed1050d7d1f03e9aef1e439b0025","function":"arena_sum","loop":"arena_sum.loop27","none":"a call: Zig.callMC (Zig.load (BitVec 8) 1 (i9.ptr.elem 1 i28))"},{"fingerprint":"9149e5ba978cfab8610cdbd518b28ead4b19c90723232e7322329e861f31fc82","function":"heap_ArenaAllocator_alloc","loop":"heap_ArenaAllocator_alloc.loop21","none":"a nested loop without generated definitions: #[heap_ArenaAllocator_alloc.loop287]"},{"fingerprint":"9149e5ba978cfab8610cdbd518b28ead4b19c90723232e7322329e861f31fc82","function":"heap_ArenaAllocator_alloc","loop":"heap_ArenaAllocator_alloc.loop287","none":"an unsupported lifted step: Zig.loadBits"},{"fingerprint":"f9d332325eca3e3c55e07bc77dc44aaf80363557d04a367e13e1c8cec0c797bb","function":"heap_ArenaAllocator_countListCapacity","loop":"heap_ArenaAllocator_countListCapacity.loop6","none":"an unsupported command Zig.callR"},{"fingerprint":"15116951f3aa7888cd185e43737b68b6632a431cc54632581fa0acbabc0f542f","function":"heap_ArenaAllocator_deinit","loop":"heap_ArenaAllocator_deinit.loop19","none":"a call: Zig.callMC (AllocArena.ArenaLinux.heap_ArenaAllocator_Node_allocatedSliceUnsafe i24)"},{"fingerprint":"15116951f3aa7888cd185e43737b68b6632a431cc54632581fa0acbabc0f542f","function":"heap_ArenaAllocator_deinit","loop":"heap_ArenaAllocator_deinit.loop9","none":"a nested loop without generated definitions: #[heap_ArenaAllocator_deinit.loop19]"},{"fingerprint":"03d5ef07ff398b6cc8d1ec000d6de30ebca2535c84c2b2d78e13523db495ab3e","function":"heap_ArenaAllocator_pushFreeList","loop":"heap_ArenaAllocator_pushFreeList.loop19","none":"a pointer projection of a value that is not a parameter or a node"},{"fingerprint":"be88f57e757b106d6641550f6367477e495df193803685ae8a34e2fc6cfaa9f5","function":"heap_ArenaAllocator_queryCapacity","loop":"heap_ArenaAllocator_queryCapacity.loop11","none":"an unsupported command Zig.callR"},{"credits":{"none":"the contracts of the calls state no count of steps"},"family":"sweep","fingerprint":"db8049833f95b8cfb7360b8fc554ad2265d959801e2f8b81db548c6d8486248c","function":"heap_ArenaAllocator_reset","loop":"heap_ArenaAllocator_reset.loop66","pruned":[]},{"fingerprint":"db8049833f95b8cfb7360b8fc554ad2265d959801e2f8b81db548c6d8486248c","function":"heap_ArenaAllocator_reset","loop":"heap_ArenaAllocator_reset.loop78","none":"an unsupported command Zig.callRC"}],"module":"AllocArena.ArenaLinux","namespace":"AllocArena.ArenaLinux","output":"c2645009110a5e124d765f2d23cfec2b0e6b961f8e522cc4e25715302d15968d","specs":["ArenaSpec.Walk"],"version":3}
import AllocArena.ArenaLinux
import ArenaSpec.Walk
import ZigLean.Sep.Inv.Swept
import ZigLean.Sep.Core.Ghost
import ZigLean.Sep.Fsym.AutoAttr
import ZigLean.Sep.Inv.ListSeg

/-!
Generated by `air2lean-invgen` (`docs/invariant-synthesis.md`) from `AllocArena.ArenaLinux`: do not edit.
Untrusted: the proofs that use these definitions are checked by the kernel.
-/

set_option linter.unusedVariables false

namespace AllocArena.ArenaLinux
open Zig Zig Zig.FAssn

/-- Item `i` of `heap_ArenaAllocator_reset.loop66` before the loop handles it: `AllocArena.Core.retained`'s. -/
def heap_ArenaAllocator_reset.loop66.before (p0 : Ptr) (i61 : Vector Ptr 2) (i64 : Vector (BitVec 64) 2) (CI : ChildAlloc) (A : Nat) (S : Nat) (K : BlockKind) (gs : Vector (ItemGhost Nat) 2) (i : Nat) : FAssn :=
  inBounds 2 i fun h =>
  (Core.retained CI p0 A S K).before (i61[i], i64[i]) gs[i].val

/-- The invariant of `heap_ArenaAllocator_reset.loop66`, a loop over 2 items: what `AllocArena.Core.retained` makes of the ones below `local55`,
`heap_ArenaAllocator_reset.loop66.before` of the others. `s0` holds the locals at loop entry.
Nothing is said of `it`, which an iteration changes. -/
@[fsym_inv] def heap_ArenaAllocator_reset.loop66.inv (p0 : Ptr) (i61 : Vector Ptr 2) (i64 : Vector (BitVec 64) 2) (CI : ChildAlloc) (A : Nat) (S : Nat) (K : BlockKind) (g0 g1 : Nat) (s0 s : heap_ArenaAllocator_resetLocals) : FAssn :=
  ⟪s.local55.toNat ≤ 2⟫ ⋆
    swept 2 ((Core.retained CI p0 A S K).done s.ok (fun i h => (i61[i], i64[i])) #v[⟨g0⟩, ⟨g1⟩]) (heap_ArenaAllocator_reset.loop66.before p0 i61 i64 CI A S K #v[⟨g0⟩, ⟨g1⟩]) s.local55.toNat ⋆
    Core.Cm CI p0 A S K ⋆
    plain

/-- The exit of `heap_ArenaAllocator_reset.loop66`: every item handled. -/
@[fsym_inv] def heap_ArenaAllocator_reset.loop66.post (p0 : Ptr) (i61 : Vector Ptr 2) (i64 : Vector (BitVec 64) 2) (CI : ChildAlloc) (A : Nat) (S : Nat) (K : BlockKind) (g0 g1 : Nat) (s0 : heap_ArenaAllocator_resetLocals) (r : heap_ArenaAllocator_resetExit × heap_ArenaAllocator_resetLocals) : FAssn :=
  ⟪r.1 = heap_ArenaAllocator_resetExit.br65 ∧
      r.2.local55.toNat = 2⟫ ⋆
    sweptAll 2 ((Core.retained CI p0 A S K).done r.2.ok (fun i h => (i61[i], i64[i])) #v[⟨g0⟩, ⟨g1⟩]) ⋆
    Core.Cm CI p0 A S K ⋆
    plain

end AllocArena.ArenaLinux
