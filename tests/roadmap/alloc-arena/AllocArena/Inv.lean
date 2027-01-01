-- air2lean-invgen: {"generator":{"lean":"4.34.0","modules":[["Air2Lean.InvGen","b06c3d5b71bef7b4c0f552f56823b9fce337959d56d7bfd56a3717212ffe4c7f"],["Air2Lean.InvGenBranch","d112dd8efbc64a6d0e1e25aabcff21245a651a031e92df753fec399a988bdd7f"],["Air2Lean.InvGenCalls","f19cf8d89727aff8052c11015bcf130ff2945a15071861d30c2cab00fadfded9"],["Air2Lean.InvGenConsume","9020c25450f0d7b40d1df5029457496c11237016d2263aeca15b6c3b382a09be"],["Air2Lean.InvGenContents","448ba748169bb86afb54b1ad5355045066e0d1e7b5caf5b366eff7d8f2895a68"],["Air2Lean.InvGenCount","33ccfbce3741b5a69001a87a3606f4d81d6ad2f5517fd3a95a966a35bfac3c20"],["Air2Lean.InvGenCountProtocol","31686dbae7f2574026b115022efeebb1a33313b8337804ef748810683f1e6d7b"],["Air2Lean.InvGenDigest","96b117bde5e31649cddd55a1231a07225b7080bf4f6859d29432f184129e311d"],["Air2Lean.InvGenFollow","9a735076460f6e4f75d47a4070229abb415f8d0f027ea80080676c410f97dbda"],["Air2Lean.InvGenHeap","030e78236978c2d5f7ee3845a6749fe1a5bcf143fb52e410f0000ae4055289f7"],["Air2Lean.InvGenIndexed","b3d01d1f24c985d26a358cc228b1703c216ac7d94b8bb702a6fdf7705fb8af8b"],["Air2Lean.InvGenKeep","5f700d2b948c5a26403d33893585e5295e63c0cc127986e521a659393a8a9f72"],["Air2Lean.InvGenMain","67f90f89e591b5e4a6c457785450e568f3a923408e8d82b36ed49dd67768bc92"],["Air2Lean.InvGenOffer","2f0cc2afa5eacb1be68ea92c8d154bea4f80aeba8819c43c9469d122a38c2ce5"],["Air2Lean.InvGenProtocol","ed88fd5e4c036d33a75c6b9e341847513d077f13c9d6dce99f6857292691e078"],["Air2Lean.InvGenRetry","c6790d7e6de46d842c2b503eb458d2de2f8c4e02c6c40eea82170e6ee50315ed"],["Air2Lean.InvGenState","f8d28c56ab62ff5da1eb5ecf29ababce95994260cbf98de12d4d3f24aeced846"],["Air2Lean.InvGenSwap","2693bdc6f52d10172b6aa17a4bb5364e5087bd1205f8d8308d6d80033cecac5b"],["Air2Lean.InvGenSwept","0bf02c342b7e9dfef30c83d3dd9bef09ebfa51cdac141451f766f03b85b18433"],["Air2Lean.InvGenSwitch","9e624e62b2a0e9c0aee2fc9c143c53e1e730be823e40e3629bba4cede1d97e9a"],["Air2Lean.InvGenValue","75c6ffa4cdc0dc5825e4afd5ec72d04d7662725a396503283a77ec1f9f4291c4"],["Air2Lean.InvGenWait","1db6d200bf88be0bbfd6dce45f8bf2b6f97099deb9d1fda8225308bdc8868900"],["Air2Lean.Names","ff001de88890760c80567d0faf573fc992039986507cc2e6eba9c2490f11bf61"],["Air2Lean.Revision","0abdb80bf11b8b7e1b0820755e2015f43cce91c00db65dd085b2a8afa6e65f8c"]],"revision":"a32b64d43eac7fbf6e2f75356e6025f8de7dd06fdfa1eaf83bb12e020a4cd9ab"},"inputs":[["tests/roadmap/alloc-arena/AllocArena/ArenaLinux.lean","87f6a31f1c7ac8824aa16930e3a47fca0c57c72b5631c44f20416b6887836730"]],"loops":[{"fingerprint":"880925e4c6a69f4a9355fafd98aee59a6652ed1050d7d1f03e9aef1e439b0025","function":"arena_sum","loop":"arena_sum.loop27","none":"an iteration does not fold the step: `sum'.toNat + i36.toNat < 2 ^ 64` (side_condition_not_proved)"},{"fingerprint":"9149e5ba978cfab8610cdbd518b28ead4b19c90723232e7322329e861f31fc82","function":"heap_ArenaAllocator_alloc","loop":"heap_ArenaAllocator_alloc.loop21","none":"a nested loop without generated definitions: #[heap_ArenaAllocator_alloc.loop287]"},{"fingerprint":"9149e5ba978cfab8610cdbd518b28ead4b19c90723232e7322329e861f31fc82","function":"heap_ArenaAllocator_alloc","loop":"heap_ArenaAllocator_alloc.loop287","none":"an unsupported lifted step: Zig.loadBits"},{"fingerprint":"f9d332325eca3e3c55e07bc77dc44aaf80363557d04a367e13e1c8cec0c797bb","function":"heap_ArenaAllocator_countListCapacity","loop":"heap_ArenaAllocator_countListCapacity.loop6","none":"an unsupported command Zig.callR"},{"fingerprint":"15116951f3aa7888cd185e43737b68b6632a431cc54632581fa0acbabc0f542f","function":"heap_ArenaAllocator_deinit","loop":"heap_ArenaAllocator_deinit.loop19","none":"a call: Zig.callMC (AllocArena.ArenaLinux.heap_ArenaAllocator_Node_allocatedSliceUnsafe i24)"},{"fingerprint":"15116951f3aa7888cd185e43737b68b6632a431cc54632581fa0acbabc0f542f","function":"heap_ArenaAllocator_deinit","loop":"heap_ArenaAllocator_deinit.loop9","none":"a nested loop without generated definitions: #[heap_ArenaAllocator_deinit.loop19]"},{"fingerprint":"03d5ef07ff398b6cc8d1ec000d6de30ebca2535c84c2b2d78e13523db495ab3e","function":"heap_ArenaAllocator_pushFreeList","loop":"heap_ArenaAllocator_pushFreeList.loop19","none":"a pointer projection of a value that is not a parameter or a node"},{"fingerprint":"be88f57e757b106d6641550f6367477e495df193803685ae8a34e2fc6cfaa9f5","function":"heap_ArenaAllocator_queryCapacity","loop":"heap_ArenaAllocator_queryCapacity.loop11","none":"the stored value names what `heap_ArenaAllocator_countListCapacity` returns (a `--contract` may say it by an equation)"},{"fingerprint":"db8049833f95b8cfb7360b8fc554ad2265d959801e2f8b81db548c6d8486248c","function":"heap_ArenaAllocator_reset","loop":"heap_ArenaAllocator_reset.loop66","none":"a nested loop without generated definitions: #[heap_ArenaAllocator_reset.loop78]"},{"fingerprint":"db8049833f95b8cfb7360b8fc554ad2265d959801e2f8b81db548c6d8486248c","function":"heap_ArenaAllocator_reset","loop":"heap_ArenaAllocator_reset.loop78","none":"an unsupported command Zig.callRC"}],"module":"AllocArena.ArenaLinux","namespace":"AllocArena.ArenaLinux","output":"89a9d54d65fe68fca0ac714dc8a260447db69dc4ea67d9aa8a930a690793ff65","states":[{"family":"nodes","fingerprint":"0cd992e23edbdadefc462d5537270b8c1d61856d9ebeb15582a0b424c0171461","function":"heap_ArenaAllocator_allocator","state":"heap_ArenaAllocator"},{"family":"bump","fingerprint":"999df6121117f50e6dd96ac0b61a3d808b318d61ed65fccdd192f67fc5b26b26","function":"heap_FixedBufferAllocator_allocator","state":"heap_FixedBufferAllocator"}],"version":3}
import AllocArena.ArenaLinux
import ZigLean.Sep.Inv.Bump
import ZigLean.Sep.Inv.NodeBump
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

/-- The `heap_ArenaAllocator_Node` of the `heap_ArenaAllocator`: its size at 0, its index at 8, lock-free words, and its link. -/
abbrev heap_ArenaAllocator_Node.layout : Zig.NodeLayout where
  hdr := 24
  link := 16
  lg := 3
  unit := 2
  words N sz i := wpts N (BitVec.ofNat 64 sz) ⋆ wpts (N.add 8) i

instance : heap_ArenaAllocator_Node.layout.Lawful := ⟨rfl, by decide, rfl, ownsList_words2⟩

/-- The memory of the `heap_ArenaAllocator` at `ctx` over the child `CI` when its used nodes start at `u` and its free nodes at `f`. -/
def heap_ArenaAllocator.mem (CI : Zig.ChildAlloc) (ctx : Zig.Ptr) (u f : Option Zig.Ptr) : FAssn :=
  (FAssn.ex fun A : Nat => FAssn.ex fun S : Nat => FAssn.ex fun K : Zig.BlockKind => up (regionIn ctx A S K 8 CI.bytes)) ⋆
    (aptsE (ctx.add 16) u ⋆ aptsE (ctx.add 24) f)

/-- The invariant of the `heap_ArenaAllocator` at `ctx`, an allocator over the nodes of the child `CI` (`Zig.nodeInv`), at epoch `e` of the ledger `γ`. -/
abbrev heap_ArenaAllocator.inv (CI : Zig.ChildAlloc) (ctx : Zig.Ptr) (γ e : Nat) : Zig.FAllocInv :=
  nodeInv heap_ArenaAllocator_Node.layout CI (heap_ArenaAllocator.mem CI ctx) γ e

/-- The memory of the `heap_FixedBufferAllocator` at `ctx` when its index word holds `i` and its slice is the region `N`. -/
def heap_FixedBufferAllocator.hdr (ctx : Zig.Ptr) (N : Zig.BumpBuf) (i : BitVec 64) : FAssn :=
  alignedAt ctx 8 ⋆ up (pts ctx 8 i) ⋆ up (pts (ctx.add 8) 8 (⟨N.ptr, BitVec.ofNat 64 N.cap⟩ : Zig.Slice))

/-- The invariant of the `heap_FixedBufferAllocator` at `ctx`, a bump allocator over the region `N` (`Zig.bumpInv`), at epoch `e` of the ledger `γ`. -/
abbrev heap_FixedBufferAllocator.inv (ctx : Zig.Ptr) (N : Zig.BumpBuf) (γ e : Nat) : Zig.FAllocInv :=
  bumpInv (heap_FixedBufferAllocator.hdr ctx N) (bumpFits 64 N) N γ e

end AllocArena.ArenaLinux
