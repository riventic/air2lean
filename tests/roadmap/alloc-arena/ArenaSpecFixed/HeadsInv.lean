-- air2lean-invgen: {"contracts":["AllocArena.ArenaSpecFixed.loop19_ct"],"generator":{"lean":"4.34.0","modules":[["Air2Lean.InvGen","73c895238997c264155fca95832b5a169e72ae96c6f258f3b0d4d40c6281b9a2"],["Air2Lean.InvGenConsume","5e68110f46034d92fbb4d52bc7b6b60acb253afbb7c008957108db817b4aa637"],["Air2Lean.InvGenKeep","ebd65dcb5fc3a07afd91de922927d04e29eae34a1b980d1bc149b34705208b50"],["Air2Lean.InvGenMain","b7cada5020676077fa310986b299009eda81f0ae104823e7456240559587b707"],["Air2Lean.InvGenOffer","6b19ac2ff1ff4b0c7d5bdcc15e9e9cd0a769a1b6631e2e64e06db27480938837"],["Air2Lean.InvGenRetry","ab0b2b49b488f86595980f55453d3d7320b56b8e942b15c03d215378fc576f6e"],["Air2Lean.InvGenState","f8d28c56ab62ff5da1eb5ecf29ababce95994260cbf98de12d4d3f24aeced846"],["Air2Lean.InvGenSwept","ee1c84237a0ded410f47492ba2d25850398b88ff25607502f31effb0ce32254d"],["Air2Lean.Names","ff001de88890760c80567d0faf573fc992039986507cc2e6eba9c2490f11bf61"],["Air2Lean.Revision","0abdb80bf11b8b7e1b0820755e2015f43cce91c00db65dd085b2a8afa6e65f8c"]],"revision":"52e1596ddd1f6a6737b321606f10b176fca470504790781610baa7c66bce0a81"},"inputs":[["tests/roadmap/alloc-arena/AllocArena/ArenaFixedLinux.lean","52d7dcb794ecf6f1e545c1b0f5c50e9eaeb60add7a3a2274a861dfe386d61cde"],["tests/roadmap/alloc-arena/ArenaSpecFixed/Walk.lean","d5564b6fb0eaedc2f928c0fec8a3985a495dc5cc82dd34516166eab934f5868a"]],"loops":[{"fingerprint":"c61f5e3558ee73d5b0447f93f7eb067206626618d864a514f71f9918889494d2","function":"arena_sum","loop":"arena_sum.loop27","none":"a call: Zig.callMC (Zig.load (BitVec 8) 1 (i9.ptr.elem 1 i28))"},{"fingerprint":"91a6087609f81aa7394fa8695ecf93bd202f060e60bee693db8c051a9113a0a8","function":"heap_ArenaAllocator_alloc","loop":"heap_ArenaAllocator_alloc.loop31","none":"a nested loop without generated definitions: #[heap_ArenaAllocator_alloc.loop375]"},{"fingerprint":"91a6087609f81aa7394fa8695ecf93bd202f060e60bee693db8c051a9113a0a8","function":"heap_ArenaAllocator_alloc","loop":"heap_ArenaAllocator_alloc.loop375","none":"an unsupported lifted step: Zig.loadBits"},{"fingerprint":"ce88eeb4705ca212eee5a585aa23907058abe0ef7d44a47d725accddc9a34778","function":"heap_ArenaAllocator_countListCapacity","loop":"heap_ArenaAllocator_countListCapacity.loop6","none":"an unsupported command Zig.callR"},{"fingerprint":"6c2bd6bb4bc384bd8a6018e5254cce775e0c88c572b410bee4d6138137d5b915","function":"heap_ArenaAllocator_deinit","loop":"heap_ArenaAllocator_deinit.loop19","none":"a call: Zig.callMC (AllocArena.ArenaFixedLinux.heap_ArenaAllocator_Node_allocatedSliceUnsafe i24)"},{"credits":{"none":"the contracts of the calls state no count of steps"},"family":"sweep","fingerprint":"6c2bd6bb4bc384bd8a6018e5254cce775e0c88c572b410bee4d6138137d5b915","function":"heap_ArenaAllocator_deinit","loop":"heap_ArenaAllocator_deinit.loop9","pruned":[]},{"fingerprint":"3481b06f00a6ae37e27edac98bcb68dec3be5e726037745219d18af5be5f1222","function":"heap_ArenaAllocator_pushFreeList","loop":"heap_ArenaAllocator_pushFreeList.loop19","none":"a pointer projection of a value that is not a parameter or a node"},{"fingerprint":"8dc0bb36b3fdf1f4173be0469ae78622c0c0b97f3f7bd99eb740445d4971fe25","function":"heap_ArenaAllocator_queryCapacity","loop":"heap_ArenaAllocator_queryCapacity.loop11","none":"an unsupported command Zig.callR"},{"fingerprint":"28cc36fa8006e6c35d7c7dd48c08a3a8399b8c04220d1d1aef789b44698bf92a","function":"heap_ArenaAllocator_reset","loop":"heap_ArenaAllocator_reset.loop66","none":"a nested loop without generated definitions: #[heap_ArenaAllocator_reset.loop78]"},{"fingerprint":"28cc36fa8006e6c35d7c7dd48c08a3a8399b8c04220d1d1aef789b44698bf92a","function":"heap_ArenaAllocator_reset","loop":"heap_ArenaAllocator_reset.loop78","none":"an unsupported command Zig.callRC"},{"fingerprint":"77c1ebfd11c6abf092f22f4384f5ea4aebff1313a635ae00c3278510ee9c4b59","function":"session_checksum","loop":"session_checksum.loop6","none":"a call: Zig.callM (Zig.readSlice (BitVec 8) 1 i15)"},{"fingerprint":"391095afa5ea44b0dd675806f9eabc54363878756a0f00796c4181034f417328","function":"session_copyAll","loop":"session_copyAll.loop7","none":"a call: Zig.callC (AllocArena.ArenaFixedLinux.mem_Allocator_create__anon_1e39676912c1 p0)"},{"fingerprint":"1acd7fbe6b2141888843ba1f09c224d1d651f6d7f2dd85886c6f9bba190af48d","function":"session_serve","loop":"session_serve.loop5","none":"a call: Zig.callC (AllocArena.ArenaFixedLinux.session_answer i13 i15)"},{"fingerprint":"1b08e82eccb7fd69250e9db31bf289f024157af0adaa2b7458a5074b27f2929d","function":"session_sumBytes","loop":"session_sumBytes.loop7","none":"no call by one of the given contracts (a loop of the file generated without them)"}],"module":"AllocArena.ArenaFixedLinux","namespace":"AllocArena.ArenaFixedLinux","output":"0b96fec3deb093fa819f526ab8025d2a4d0ee013f63e3ee5f2c98a1a9e7532b8","specs":["ArenaSpecFixed.Walk"],"version":3}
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
