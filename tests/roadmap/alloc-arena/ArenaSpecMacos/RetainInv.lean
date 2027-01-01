-- air2lean-invgen: {"contracts":["AllocArena.Core.retained","AllocArena.Core.Room","AllocArena.ArenaSpecMacos.child_decode","AllocArena.ArenaSpecMacos.loop78_ct","Zig.CAllocSpec.free_cown","Zig.CAllocSpec.alloc_cown","Zig.CAllocSpec.resize_upTo","Zig.FTotalTriple.region_storePacked_wpts","Zig.FTotalTriple.region_store_wpts","Zig.FTotalTriple.region_storeAll"],"generator":{"lean":"4.34.0","modules":[["Air2Lean.InvGen","b06c3d5b71bef7b4c0f552f56823b9fce337959d56d7bfd56a3717212ffe4c7f"],["Air2Lean.InvGenBranch","d112dd8efbc64a6d0e1e25aabcff21245a651a031e92df753fec399a988bdd7f"],["Air2Lean.InvGenCalls","f19cf8d89727aff8052c11015bcf130ff2945a15071861d30c2cab00fadfded9"],["Air2Lean.InvGenConsume","9020c25450f0d7b40d1df5029457496c11237016d2263aeca15b6c3b382a09be"],["Air2Lean.InvGenContents","448ba748169bb86afb54b1ad5355045066e0d1e7b5caf5b366eff7d8f2895a68"],["Air2Lean.InvGenCount","33ccfbce3741b5a69001a87a3606f4d81d6ad2f5517fd3a95a966a35bfac3c20"],["Air2Lean.InvGenCountProtocol","31686dbae7f2574026b115022efeebb1a33313b8337804ef748810683f1e6d7b"],["Air2Lean.InvGenDigest","96b117bde5e31649cddd55a1231a07225b7080bf4f6859d29432f184129e311d"],["Air2Lean.InvGenFollow","9a735076460f6e4f75d47a4070229abb415f8d0f027ea80080676c410f97dbda"],["Air2Lean.InvGenHeap","030e78236978c2d5f7ee3845a6749fe1a5bcf143fb52e410f0000ae4055289f7"],["Air2Lean.InvGenIndexed","b3d01d1f24c985d26a358cc228b1703c216ac7d94b8bb702a6fdf7705fb8af8b"],["Air2Lean.InvGenKeep","5f700d2b948c5a26403d33893585e5295e63c0cc127986e521a659393a8a9f72"],["Air2Lean.InvGenMain","67f90f89e591b5e4a6c457785450e568f3a923408e8d82b36ed49dd67768bc92"],["Air2Lean.InvGenOffer","2f0cc2afa5eacb1be68ea92c8d154bea4f80aeba8819c43c9469d122a38c2ce5"],["Air2Lean.InvGenProtocol","ed88fd5e4c036d33a75c6b9e341847513d077f13c9d6dce99f6857292691e078"],["Air2Lean.InvGenRetry","c6790d7e6de46d842c2b503eb458d2de2f8c4e02c6c40eea82170e6ee50315ed"],["Air2Lean.InvGenState","f8d28c56ab62ff5da1eb5ecf29ababce95994260cbf98de12d4d3f24aeced846"],["Air2Lean.InvGenSwap","2693bdc6f52d10172b6aa17a4bb5364e5087bd1205f8d8308d6d80033cecac5b"],["Air2Lean.InvGenSwept","0bf02c342b7e9dfef30c83d3dd9bef09ebfa51cdac141451f766f03b85b18433"],["Air2Lean.InvGenSwitch","9e624e62b2a0e9c0aee2fc9c143c53e1e730be823e40e3629bba4cede1d97e9a"],["Air2Lean.InvGenValue","75c6ffa4cdc0dc5825e4afd5ec72d04d7662725a396503283a77ec1f9f4291c4"],["Air2Lean.InvGenWait","1db6d200bf88be0bbfd6dce45f8bf2b6f97099deb9d1fda8225308bdc8868900"],["Air2Lean.Names","ff001de88890760c80567d0faf573fc992039986507cc2e6eba9c2490f11bf61"],["Air2Lean.Revision","0abdb80bf11b8b7e1b0820755e2015f43cce91c00db65dd085b2a8afa6e65f8c"]],"revision":"a32b64d43eac7fbf6e2f75356e6025f8de7dd06fdfa1eaf83bb12e020a4cd9ab"},"inputs":[["tests/roadmap/alloc-arena/AllocArena/ArenaMacos.lean","85b3413d68c1dcc5a7ff870ebf220aad6855cb9d42a79727247b6aa8f3ab21db"],["tests/roadmap/alloc-arena/ArenaSpecMacos/Walk.lean","ffeea415c552d4d8bf53352f9b55a625bb9ca54955a6818d2541b617b88270ee"]],"loops":[{"fingerprint":"7a1fd4238521bf04c3c7ba9089b31a98ae5cdaa10383fbb2ab45fd824cc9b553","function":"arena_sum","loop":"arena_sum.loop27","none":"a call: Zig.callMC (Zig.load (BitVec 8) 1 (i9.ptr.elem 1 i28))"},{"fingerprint":"715bf5811e7a17edf28833877652c86d048ca91ce03e4f62dfe78b76598d016b","function":"heap_ArenaAllocator_alloc","loop":"heap_ArenaAllocator_alloc.loop21","none":"a nested loop without generated definitions: #[heap_ArenaAllocator_alloc.loop287]"},{"fingerprint":"715bf5811e7a17edf28833877652c86d048ca91ce03e4f62dfe78b76598d016b","function":"heap_ArenaAllocator_alloc","loop":"heap_ArenaAllocator_alloc.loop287","none":"an unsupported lifted step: Zig.loadBits"},{"fingerprint":"b02e5b80d1ade829df3cbd74a79f537d6a74cd02ae38cd78968ca46dc7abc415","function":"heap_ArenaAllocator_countListCapacity","loop":"heap_ArenaAllocator_countListCapacity.loop6","none":"an unsupported command Zig.callR"},{"fingerprint":"9ac7fbbec147794fa562c071b8fc83bd6075d48206e6669a4bfcc5ccfc83fd2e","function":"heap_ArenaAllocator_deinit","loop":"heap_ArenaAllocator_deinit.loop19","none":"a call: Zig.callMC (AllocArena.ArenaMacos.heap_ArenaAllocator_Node_allocatedSliceUnsafe i24)"},{"fingerprint":"9ac7fbbec147794fa562c071b8fc83bd6075d48206e6669a4bfcc5ccfc83fd2e","function":"heap_ArenaAllocator_deinit","loop":"heap_ArenaAllocator_deinit.loop9","none":"a nested loop without generated definitions: #[heap_ArenaAllocator_deinit.loop19]"},{"fingerprint":"e8834735a0f748d9a55ef4338646a58edc12aa7fe7732246198381851e6f0032","function":"heap_ArenaAllocator_pushFreeList","loop":"heap_ArenaAllocator_pushFreeList.loop19","none":"a pointer projection of a value that is not a parameter or a node"},{"fingerprint":"80e386088206d1a8cf395b0372c57a93b147b724a6f22851b4b62846c190eca4","function":"heap_ArenaAllocator_queryCapacity","loop":"heap_ArenaAllocator_queryCapacity.loop11","none":"an unsupported command Zig.callR"},{"credits":{"none":"the contracts of the calls state no count of steps"},"family":"sweep","fingerprint":"263fc8704fb5345bb9d8b89c363bbcd3648f496d0e26c06abeb70ad9fa7c141d","function":"heap_ArenaAllocator_reset","loop":"heap_ArenaAllocator_reset.loop66","pruned":[]},{"fingerprint":"263fc8704fb5345bb9d8b89c363bbcd3648f496d0e26c06abeb70ad9fa7c141d","function":"heap_ArenaAllocator_reset","loop":"heap_ArenaAllocator_reset.loop78","none":"an unsupported command Zig.callRC"}],"module":"AllocArena.ArenaMacos","namespace":"AllocArena.ArenaMacos","output":"e27568e4b9a136a9ba4f79fcf290041fbb235096dc6f832ba21d4d190eda8524","specs":["ArenaSpecMacos.Walk"],"version":3}
import AllocArena.ArenaMacos
import ArenaSpecMacos.Walk
import ZigLean.Sep.Inv.Swept
import ZigLean.Sep.Core.Ghost
import ZigLean.Sep.Fsym.AutoAttr
import ZigLean.Sep.Inv.ListSeg

/-!
Generated by `air2lean-invgen` (`docs/invariant-synthesis.md`) from `AllocArena.ArenaMacos`: do not edit.
Untrusted: the proofs that use these definitions are checked by the kernel.
-/

set_option linter.unusedVariables false

namespace AllocArena.ArenaMacos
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

end AllocArena.ArenaMacos
