-- air2lean-invgen: {"contracts":["AllocArena.ArenaSpecFixed.loop19_ct"],"generator":{"lean":"4.34.0","modules":[["Air2Lean.InvGen","b06c3d5b71bef7b4c0f552f56823b9fce337959d56d7bfd56a3717212ffe4c7f"],["Air2Lean.InvGenBranch","d112dd8efbc64a6d0e1e25aabcff21245a651a031e92df753fec399a988bdd7f"],["Air2Lean.InvGenCalls","f19cf8d89727aff8052c11015bcf130ff2945a15071861d30c2cab00fadfded9"],["Air2Lean.InvGenConsume","9020c25450f0d7b40d1df5029457496c11237016d2263aeca15b6c3b382a09be"],["Air2Lean.InvGenContents","448ba748169bb86afb54b1ad5355045066e0d1e7b5caf5b366eff7d8f2895a68"],["Air2Lean.InvGenCount","33ccfbce3741b5a69001a87a3606f4d81d6ad2f5517fd3a95a966a35bfac3c20"],["Air2Lean.InvGenCountProtocol","31686dbae7f2574026b115022efeebb1a33313b8337804ef748810683f1e6d7b"],["Air2Lean.InvGenDigest","96b117bde5e31649cddd55a1231a07225b7080bf4f6859d29432f184129e311d"],["Air2Lean.InvGenFollow","9a735076460f6e4f75d47a4070229abb415f8d0f027ea80080676c410f97dbda"],["Air2Lean.InvGenHeap","030e78236978c2d5f7ee3845a6749fe1a5bcf143fb52e410f0000ae4055289f7"],["Air2Lean.InvGenIndexed","b3d01d1f24c985d26a358cc228b1703c216ac7d94b8bb702a6fdf7705fb8af8b"],["Air2Lean.InvGenKeep","5f700d2b948c5a26403d33893585e5295e63c0cc127986e521a659393a8a9f72"],["Air2Lean.InvGenMain","67f90f89e591b5e4a6c457785450e568f3a923408e8d82b36ed49dd67768bc92"],["Air2Lean.InvGenOffer","2f0cc2afa5eacb1be68ea92c8d154bea4f80aeba8819c43c9469d122a38c2ce5"],["Air2Lean.InvGenProtocol","ed88fd5e4c036d33a75c6b9e341847513d077f13c9d6dce99f6857292691e078"],["Air2Lean.InvGenRetry","c6790d7e6de46d842c2b503eb458d2de2f8c4e02c6c40eea82170e6ee50315ed"],["Air2Lean.InvGenState","f8d28c56ab62ff5da1eb5ecf29ababce95994260cbf98de12d4d3f24aeced846"],["Air2Lean.InvGenSwap","2693bdc6f52d10172b6aa17a4bb5364e5087bd1205f8d8308d6d80033cecac5b"],["Air2Lean.InvGenSwept","0bf02c342b7e9dfef30c83d3dd9bef09ebfa51cdac141451f766f03b85b18433"],["Air2Lean.InvGenSwitch","9e624e62b2a0e9c0aee2fc9c143c53e1e730be823e40e3629bba4cede1d97e9a"],["Air2Lean.InvGenValue","75c6ffa4cdc0dc5825e4afd5ec72d04d7662725a396503283a77ec1f9f4291c4"],["Air2Lean.InvGenWait","1db6d200bf88be0bbfd6dce45f8bf2b6f97099deb9d1fda8225308bdc8868900"],["Air2Lean.Names","ff001de88890760c80567d0faf573fc992039986507cc2e6eba9c2490f11bf61"],["Air2Lean.Revision","0abdb80bf11b8b7e1b0820755e2015f43cce91c00db65dd085b2a8afa6e65f8c"]],"revision":"a32b64d43eac7fbf6e2f75356e6025f8de7dd06fdfa1eaf83bb12e020a4cd9ab"},"inputs":[["tests/roadmap/alloc-arena/AllocArena/ArenaFixedLinux.lean","7a1b86e2997ef5d5ceec1f4863cad1234e456140d95fe7098eed297bb0d234be"],["tests/roadmap/alloc-arena/ArenaSpecFixed/Walk.lean","267eacc996711f4f3b6dd85d98a89c55a582f972a5ff72760da271a4a8c75824"]],"loops":[{"fingerprint":"43eac9ac313aae65d6b752b4cd4b13b4c92810f3949f43a225448a2c9a4a4cd8","function":"arena_sum","loop":"arena_sum.loop27","none":"a call: Zig.callMC (Zig.load (BitVec 8) 1 (i9.ptr.elem 1 i28))"},{"fingerprint":"fa34678de5b918aba2d545c65bfb5f83164e5fb308bf8f5e462c66d4310f9ae6","function":"heap_ArenaAllocator_alloc","loop":"heap_ArenaAllocator_alloc.loop31","none":"a nested loop without generated definitions: #[heap_ArenaAllocator_alloc.loop375]"},{"fingerprint":"fa34678de5b918aba2d545c65bfb5f83164e5fb308bf8f5e462c66d4310f9ae6","function":"heap_ArenaAllocator_alloc","loop":"heap_ArenaAllocator_alloc.loop375","none":"an unsupported lifted step: Zig.loadBits"},{"fingerprint":"56d6fb355c5e8609badde2f3c49e782bb99fcc810ce320058687d36e3542590d","function":"heap_ArenaAllocator_countListCapacity","loop":"heap_ArenaAllocator_countListCapacity.loop6","none":"an unsupported command Zig.callR"},{"fingerprint":"f2ef41570a27f0ceb1cd977b4e17b39dbbf45def4bbef5560e348f801120a151","function":"heap_ArenaAllocator_deinit","loop":"heap_ArenaAllocator_deinit.loop19","none":"a call: Zig.callMC (AllocArena.ArenaFixedLinux.heap_ArenaAllocator_Node_allocatedSliceUnsafe i24)"},{"credits":{"none":"the contracts of the calls state no count of steps"},"family":"sweep","fingerprint":"f2ef41570a27f0ceb1cd977b4e17b39dbbf45def4bbef5560e348f801120a151","function":"heap_ArenaAllocator_deinit","loop":"heap_ArenaAllocator_deinit.loop9","pruned":[]},{"fingerprint":"a23f27eb13b8db3a5486753da9a8277a503dba1426c3d4d2f85f88e97fe29223","function":"heap_ArenaAllocator_pushFreeList","loop":"heap_ArenaAllocator_pushFreeList.loop19","none":"a pointer projection of a value that is not a parameter or a node"},{"fingerprint":"4115cadae111c84c08013a9a5d59721896bc069005f1fa5611b36c3bcd63467e","function":"heap_ArenaAllocator_queryCapacity","loop":"heap_ArenaAllocator_queryCapacity.loop11","none":"an unsupported command Zig.callR"},{"fingerprint":"561f2aeffdb6b89c003d98f0e2279a6d438189ccfa038d53798bbeb1403f4a55","function":"heap_ArenaAllocator_reset","loop":"heap_ArenaAllocator_reset.loop66","none":"a nested loop without generated definitions: #[heap_ArenaAllocator_reset.loop78]"},{"fingerprint":"561f2aeffdb6b89c003d98f0e2279a6d438189ccfa038d53798bbeb1403f4a55","function":"heap_ArenaAllocator_reset","loop":"heap_ArenaAllocator_reset.loop78","none":"an unsupported command Zig.callRC"},{"fingerprint":"158cef87b064d52d23f171db1c57296160aa63ecaeb318087c88a31a97c1b425","function":"session_checksum","loop":"session_checksum.loop6","none":"a call: Zig.callM (Zig.readSlice (BitVec 8) 1 i15)"},{"fingerprint":"b7c8067b9b0b8a99324d5342349d45ec7aeb3986b600dd19999789848c235e21","function":"session_copyAll","loop":"session_copyAll.loop7","none":"a call: Zig.callC (AllocArena.ArenaFixedLinux.mem_Allocator_create__anon_1e39676912c1 p0)"},{"fingerprint":"21809e1066d6d5e57cc7448fe4350e78119e62b7bb40ca6dd606975e28f1cde0","function":"session_serve","loop":"session_serve.loop5","none":"a call: Zig.callC (AllocArena.ArenaFixedLinux.session_answer i13 i15)"},{"fingerprint":"5e876bdda6f2ab7bf4219e44430c0d0a3c8c044878a781c7277d5e38dc6b45d1","function":"session_sumBytes","loop":"session_sumBytes.loop7","none":"no call by one of the given contracts (a loop of the file generated without them)"}],"module":"AllocArena.ArenaFixedLinux","namespace":"AllocArena.ArenaFixedLinux","output":"0b96fec3deb093fa819f526ab8025d2a4d0ee013f63e3ee5f2c98a1a9e7532b8","specs":["ArenaSpecFixed.Walk"],"version":3}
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

/-- Item `i` of `heap_ArenaAllocator_deinit.loop9` before the loop handles it: what `loop19_ct` requires. -/
def heap_ArenaAllocator_deinit.loop9.before (i7 : Vector (Option Ptr) 2) (CI : ChildAlloc) (i : Nat) : FAssn :=
  inBounds 2 i fun h =>
  FAssn.ex fun ns : List ChildNode =>
  Core.node.Chain CI ns i7[i]

/-- Item `i` of `heap_ArenaAllocator_deinit.loop9` once the loop has handled it: what `loop19_ct` leaves. -/
def heap_ArenaAllocator_deinit.loop9.after (i7 : Vector (Option Ptr) 2) (CI : ChildAlloc) (i : Nat) : FAssn :=
  FAssn.emp

/-- The invariant of `heap_ArenaAllocator_deinit.loop9`, a loop over 2 items: `heap_ArenaAllocator_deinit.loop9.after` of the ones below `local1`,
`heap_ArenaAllocator_deinit.loop9.before` of the others. `s0` holds the locals at loop entry.
Nothing is said of `it`, which an iteration changes. -/
@[fsym_inv] def heap_ArenaAllocator_deinit.loop9.inv (p0 : heap_ArenaAllocator) (i7 : Vector (Option Ptr) 2) (CI : ChildAlloc) (s0 s : heap_ArenaAllocator_deinitLocals) : FAssn :=
  FAssn.ex fun st : heap_ArenaAllocator_State =>
  ⟪p0 = { child_allocator := { ptr := CI.cctx, vtable := CI.vtp : mem_Allocator }, state := st : heap_ArenaAllocator } ∧
      s.local1.toNat ≤ 2⟫ ⋆
    swept 2 (heap_ArenaAllocator_deinit.loop9.after i7 CI) (heap_ArenaAllocator_deinit.loop9.before i7 CI) s.local1.toNat ⋆
    CI.cown ⋆
    vtR CI.vtp CI.fns.toList ⋆
    plain

/-- The exit of `heap_ArenaAllocator_deinit.loop9`: every item handled. -/
@[fsym_inv] def heap_ArenaAllocator_deinit.loop9.post (p0 : heap_ArenaAllocator) (i7 : Vector (Option Ptr) 2) (CI : ChildAlloc) (s0 : heap_ArenaAllocator_deinitLocals) (r : heap_ArenaAllocator_deinitExit × heap_ArenaAllocator_deinitLocals) : FAssn :=
  ⟪r.1 = heap_ArenaAllocator_deinitExit.br8 ∧
      r.2.local1.toNat = 2⟫ ⋆
    sweptAll 2 (heap_ArenaAllocator_deinit.loop9.after i7 CI) ⋆
    CI.cown ⋆
    vtR CI.vtp CI.fns.toList ⋆
    plain

end AllocArena.ArenaFixedLinux
