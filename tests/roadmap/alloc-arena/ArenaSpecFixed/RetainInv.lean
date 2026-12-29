-- air2lean-invgen: {"contracts":["AllocArena.Core.retained","AllocArena.Core.Room","AllocArena.ArenaSpecFixed.child_decode","AllocArena.ArenaSpecFixed.loop78_ct","Zig.CAllocSpec.free_cown","Zig.CAllocSpec.alloc_cown","Zig.CAllocSpec.resize_upTo","Zig.FTotalTriple.region_storePacked_wpts","Zig.FTotalTriple.region_store_wpts","Zig.FTotalTriple.region_storeAll"],"generator":{"lean":"4.34.0","modules":[["Air2Lean.InvGen","6d15c07abbf4eed7cc0d992ea4f6951daeb4638f5b798274a3b9f3281c09c0f0"],["Air2Lean.InvGenBranch","d112dd8efbc64a6d0e1e25aabcff21245a651a031e92df753fec399a988bdd7f"],["Air2Lean.InvGenCalls","f19cf8d89727aff8052c11015bcf130ff2945a15071861d30c2cab00fadfded9"],["Air2Lean.InvGenConsume","9020c25450f0d7b40d1df5029457496c11237016d2263aeca15b6c3b382a09be"],["Air2Lean.InvGenDigest","f8a4e52a7d80cce4b2ad7fa800c13ec6c6c44d8c295681c2d347d9b71776ded5"],["Air2Lean.InvGenHeap","f2874a5e6a1a441008871ca5dfcd588d82fe728c2ea5f68752f050221985824e"],["Air2Lean.InvGenIndexed","b3d01d1f24c985d26a358cc228b1703c216ac7d94b8bb702a6fdf7705fb8af8b"],["Air2Lean.InvGenKeep","5f700d2b948c5a26403d33893585e5295e63c0cc127986e521a659393a8a9f72"],["Air2Lean.InvGenMain","ddee688c7bb8a23a510c4b25dcf0756b832df12a7c634f25e143a88fe47a79bf"],["Air2Lean.InvGenOffer","aca177c6f5ae71f344a758354173192edb3db0b72c9cf23d65a26b53a6a6467b"],["Air2Lean.InvGenRetry","ab0b2b49b488f86595980f55453d3d7320b56b8e942b15c03d215378fc576f6e"],["Air2Lean.InvGenState","f8d28c56ab62ff5da1eb5ecf29ababce95994260cbf98de12d4d3f24aeced846"],["Air2Lean.InvGenSwap","2693bdc6f52d10172b6aa17a4bb5364e5087bd1205f8d8308d6d80033cecac5b"],["Air2Lean.InvGenSwept","2208aafb98d778318004785e3ebac3c7ad2234eb039cb076092d91d8b44bb02f"],["Air2Lean.InvGenSwitch","6d3b710990a1809db08e5e95278a8fc714d48dbcf9bb0b1e97b39f9e2a724c8b"],["Air2Lean.InvGenValue","7d9cdab4e0e100a3f9cdf0e030bffa847df33b97191c29ab0c34d75b6f8240f4"],["Air2Lean.Names","ff001de88890760c80567d0faf573fc992039986507cc2e6eba9c2490f11bf61"],["Air2Lean.Revision","0abdb80bf11b8b7e1b0820755e2015f43cce91c00db65dd085b2a8afa6e65f8c"]],"revision":"980875420a0db7620fa2e4d3e511a5c1ce4b636a41819a6826bf7789dc6dd5a2"},"inputs":[["tests/roadmap/alloc-arena/AllocArena/ArenaFixedLinux.lean","7a1b86e2997ef5d5ceec1f4863cad1234e456140d95fe7098eed297bb0d234be"],["tests/roadmap/alloc-arena/ArenaSpecFixed/Walk.lean","267eacc996711f4f3b6dd85d98a89c55a582f972a5ff72760da271a4a8c75824"]],"loops":[{"fingerprint":"43eac9ac313aae65d6b752b4cd4b13b4c92810f3949f43a225448a2c9a4a4cd8","function":"arena_sum","loop":"arena_sum.loop27","none":"a call: Zig.callMC (Zig.load (BitVec 8) 1 (i9.ptr.elem 1 i28))"},{"fingerprint":"fa34678de5b918aba2d545c65bfb5f83164e5fb308bf8f5e462c66d4310f9ae6","function":"heap_ArenaAllocator_alloc","loop":"heap_ArenaAllocator_alloc.loop31","none":"a nested loop without generated definitions: #[heap_ArenaAllocator_alloc.loop375]"},{"fingerprint":"fa34678de5b918aba2d545c65bfb5f83164e5fb308bf8f5e462c66d4310f9ae6","function":"heap_ArenaAllocator_alloc","loop":"heap_ArenaAllocator_alloc.loop375","none":"an unsupported lifted step: Zig.loadBits"},{"fingerprint":"56d6fb355c5e8609badde2f3c49e782bb99fcc810ce320058687d36e3542590d","function":"heap_ArenaAllocator_countListCapacity","loop":"heap_ArenaAllocator_countListCapacity.loop6","none":"an unsupported command Zig.callR"},{"fingerprint":"f2ef41570a27f0ceb1cd977b4e17b39dbbf45def4bbef5560e348f801120a151","function":"heap_ArenaAllocator_deinit","loop":"heap_ArenaAllocator_deinit.loop19","none":"a call: Zig.callMC (AllocArena.ArenaFixedLinux.heap_ArenaAllocator_Node_allocatedSliceUnsafe i24)"},{"fingerprint":"f2ef41570a27f0ceb1cd977b4e17b39dbbf45def4bbef5560e348f801120a151","function":"heap_ArenaAllocator_deinit","loop":"heap_ArenaAllocator_deinit.loop9","none":"a nested loop without generated definitions: #[heap_ArenaAllocator_deinit.loop19]"},{"fingerprint":"a23f27eb13b8db3a5486753da9a8277a503dba1426c3d4d2f85f88e97fe29223","function":"heap_ArenaAllocator_pushFreeList","loop":"heap_ArenaAllocator_pushFreeList.loop19","none":"a pointer projection of a value that is not a parameter or a node"},{"fingerprint":"4115cadae111c84c08013a9a5d59721896bc069005f1fa5611b36c3bcd63467e","function":"heap_ArenaAllocator_queryCapacity","loop":"heap_ArenaAllocator_queryCapacity.loop11","none":"an unsupported command Zig.callR"},{"credits":{"none":"the contracts of the calls state no count of steps"},"family":"sweep","fingerprint":"561f2aeffdb6b89c003d98f0e2279a6d438189ccfa038d53798bbeb1403f4a55","function":"heap_ArenaAllocator_reset","loop":"heap_ArenaAllocator_reset.loop66","pruned":[]},{"fingerprint":"561f2aeffdb6b89c003d98f0e2279a6d438189ccfa038d53798bbeb1403f4a55","function":"heap_ArenaAllocator_reset","loop":"heap_ArenaAllocator_reset.loop78","none":"an unsupported command Zig.callRC"},{"fingerprint":"158cef87b064d52d23f171db1c57296160aa63ecaeb318087c88a31a97c1b425","function":"session_checksum","loop":"session_checksum.loop6","none":"a call: Zig.callM (Zig.readSlice (BitVec 8) 1 i15)"},{"fingerprint":"b7c8067b9b0b8a99324d5342349d45ec7aeb3986b600dd19999789848c235e21","function":"session_copyAll","loop":"session_copyAll.loop7","none":"a call: Zig.callC (AllocArena.ArenaFixedLinux.mem_Allocator_create__anon_1e39676912c1 p0)"},{"fingerprint":"21809e1066d6d5e57cc7448fe4350e78119e62b7bb40ca6dd606975e28f1cde0","function":"session_serve","loop":"session_serve.loop5","none":"a call: Zig.callC (AllocArena.ArenaFixedLinux.session_answer i13 i15)"},{"fingerprint":"5e876bdda6f2ab7bf4219e44430c0d0a3c8c044878a781c7277d5e38dc6b45d1","function":"session_sumBytes","loop":"session_sumBytes.loop7","none":"no call by one of the given contracts (a loop of the file generated without them)"}],"module":"AllocArena.ArenaFixedLinux","namespace":"AllocArena.ArenaFixedLinux","output":"902f688e96ef775c9a9c09e3bd6f2bce16637db42c759f7ffab27dae3694a719","specs":["ArenaSpecFixed.Walk"],"version":3}
import AllocArena.ArenaFixedLinux
import ArenaSpecFixed.Walk
import ZigLean.Sep.Inv.Swept
import ZigLean.Sep.Core.Ghost
import ZigLean.Sep.Fsym.AutoAttr
import ZigLean.Sep.Inv.ListSeg

/-!
Generated by `air2lean-invgen` (`docs/invariant-synthesis.md`) from `AllocArena.ArenaFixedLinux`: do not edit.
Untrusted: the proofs that use these definitions are checked by the kernel.
-/

set_option linter.unusedVariables false

namespace AllocArena.ArenaFixedLinux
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

end AllocArena.ArenaFixedLinux
