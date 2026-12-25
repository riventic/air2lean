-- air2lean-invgen: {"contracts":["AllocArena.Core.listed","AllocArena.ArenaSpecFixed.give_back"],"generator":{"lean":"4.34.0","modules":[["Air2Lean.InvGen","c9f1452b1264a7d05fc10b69e5ab3d814e87f230b59b3826bf0516f70bf83c42"],["Air2Lean.InvGenConsume","5e68110f46034d92fbb4d52bc7b6b60acb253afbb7c008957108db817b4aa637"],["Air2Lean.InvGenKeep","ebd65dcb5fc3a07afd91de922927d04e29eae34a1b980d1bc149b34705208b50"],["Air2Lean.InvGenMain","b7cada5020676077fa310986b299009eda81f0ae104823e7456240559587b707"],["Air2Lean.InvGenOffer","c290c3bc81e4608ec6ea5b2141792668c157018fa6fe192d985f7c503c8d3bd8"],["Air2Lean.InvGenRetry","70f8da9ebd0fb9e5102e8aa6e9d0ac45f71e5b25e64a9409c6816f1193a007ed"],["Air2Lean.InvGenState","f8d28c56ab62ff5da1eb5ecf29ababce95994260cbf98de12d4d3f24aeced846"],["Air2Lean.InvGenSwept","ee1c84237a0ded410f47492ba2d25850398b88ff25607502f31effb0ce32254d"],["Air2Lean.Names","ff001de88890760c80567d0faf573fc992039986507cc2e6eba9c2490f11bf61"],["Air2Lean.Revision","0abdb80bf11b8b7e1b0820755e2015f43cce91c00db65dd085b2a8afa6e65f8c"]],"revision":"783a991aa209d9fdae3a24999eb4f90c10b992c409ba245a7712e972ad3eeac2"},"inputs":[["tests/roadmap/alloc-arena/AllocArena/ArenaFixedLinux.lean","52d7dcb794ecf6f1e545c1b0f5c50e9eaeb60add7a3a2274a861dfe386d61cde"],["tests/roadmap/alloc-arena/ArenaSpecFixed/Tables.lean","208176d7e7ef941a1e0cfcc4e5815f8bc97f91a1b4af19b5a2cdd441791eed62"]],"loops":[{"fingerprint":"c61f5e3558ee73d5b0447f93f7eb067206626618d864a514f71f9918889494d2","function":"arena_sum","loop":"arena_sum.loop27","none":"a call: Zig.callMC (Zig.load (BitVec 8) 1 (i9.ptr.elem 1 i28))"},{"fingerprint":"91a6087609f81aa7394fa8695ecf93bd202f060e60bee693db8c051a9113a0a8","function":"heap_ArenaAllocator_alloc","loop":"heap_ArenaAllocator_alloc.loop31","none":"a nested loop without generated definitions: #[heap_ArenaAllocator_alloc.loop375]"},{"fingerprint":"91a6087609f81aa7394fa8695ecf93bd202f060e60bee693db8c051a9113a0a8","function":"heap_ArenaAllocator_alloc","loop":"heap_ArenaAllocator_alloc.loop375","none":"the step check gave 0 `fsym` reports, not one: (deterministic) timeout at `whnf`, maximum number of heartbeats (200000) has been reached\n\nNote: Use `set_option maxHeartbeats <num>` to set the limit.\n\nHint: Additional diagnostic information may be available using the `set_option diagnostics true` command."},{"fingerprint":"ce88eeb4705ca212eee5a585aa23907058abe0ef7d44a47d725accddc9a34778","function":"heap_ArenaAllocator_countListCapacity","loop":"heap_ArenaAllocator_countListCapacity.loop6","none":"an unsupported command Zig.callR"},{"credits":{"count":"zs.length"},"family":"consuming-walk","fingerprint":"6c2bd6bb4bc384bd8a6018e5254cce775e0c88c572b410bee4d6138137d5b915","function":"heap_ArenaAllocator_deinit","loop":"heap_ArenaAllocator_deinit.loop19","pruned":[]},{"fingerprint":"6c2bd6bb4bc384bd8a6018e5254cce775e0c88c572b410bee4d6138137d5b915","function":"heap_ArenaAllocator_deinit","loop":"heap_ArenaAllocator_deinit.loop9","none":"an unsupported command Zig.callRC"},{"fingerprint":"3481b06f00a6ae37e27edac98bcb68dec3be5e726037745219d18af5be5f1222","function":"heap_ArenaAllocator_pushFreeList","loop":"heap_ArenaAllocator_pushFreeList.loop19","none":"a pointer projection of a value that is not a parameter or a node"},{"fingerprint":"8dc0bb36b3fdf1f4173be0469ae78622c0c0b97f3f7bd99eb740445d4971fe25","function":"heap_ArenaAllocator_queryCapacity","loop":"heap_ArenaAllocator_queryCapacity.loop11","none":"an unsupported command Zig.callR"},{"fingerprint":"28cc36fa8006e6c35d7c7dd48c08a3a8399b8c04220d1d1aef789b44698bf92a","function":"heap_ArenaAllocator_reset","loop":"heap_ArenaAllocator_reset.loop66","none":"an inner loop"},{"credits":{"none":"the step does not keep the count (each body run one step, the measure lowered by exactly one, zero at the exit): `[head✝].length = 0` (postcondition_not_proved)"},"family":"consuming-walk","fingerprint":"28cc36fa8006e6c35d7c7dd48c08a3a8399b8c04220d1d1aef789b44698bf92a","function":"heap_ArenaAllocator_reset","loop":"heap_ArenaAllocator_reset.loop78","pruned":[]},{"fingerprint":"77c1ebfd11c6abf092f22f4384f5ea4aebff1313a635ae00c3278510ee9c4b59","function":"session_checksum","loop":"session_checksum.loop6","none":"a call: Zig.callM (Zig.readSlice (BitVec 8) 1 i15)"},{"fingerprint":"391095afa5ea44b0dd675806f9eabc54363878756a0f00796c4181034f417328","function":"session_copyAll","loop":"session_copyAll.loop7","none":"an exit at a node (`break`, `return`): the walk ends before the list does"},{"fingerprint":"1acd7fbe6b2141888843ba1f09c224d1d651f6d7f2dd85886c6f9bba190af48d","function":"session_serve","loop":"session_serve.loop5","none":"the error of a result that no `match` tests: ?m.57"},{"fingerprint":"1b08e82eccb7fd69250e9db31bf289f024157af0adaa2b7458a5074b27f2929d","function":"session_sumBytes","loop":"session_sumBytes.loop7","none":"no call by one of the given contracts (a loop of the file generated without them)"}],"module":"AllocArena.ArenaFixedLinux","namespace":"AllocArena.ArenaFixedLinux","output":"a10bf43e2c9d932109a53ca469cfccebbd471218eb5ee8f188b2d7638bdb8b55","specs":["ArenaSpecFixed.Tables"],"version":3}
import AllocArena.ArenaFixedLinux
import ArenaSpecFixed.Tables
import ZigLean.Sep.Inv.Consumed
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

/-- The invariant of `heap_ArenaAllocator_deinit.loop19`, a walk of the list `xs` at `it` that gives each node away by the contract `AllocArena.ArenaSpecFixed.give_back`: `zs` are
the `n` nodes left. `s0` holds the locals at loop entry. -/
@[fsym_inv] def heap_ArenaAllocator_deinit.loop19.inv (p0 : heap_ArenaAllocator) (CI : ChildAlloc) (p0_state : heap_ArenaAllocator_State) (xs : List ChildNode) (s0 : heap_ArenaAllocator_deinitLocals) (s : heap_ArenaAllocator_deinitLocals) (n : Nat) : FAssn :=
  FAssn.ex fun zs : List ChildNode =>
    ⟪zs <:+ xs ∧
      zs.length = n ∧
      s.local1 = s0.local1 ∧
      p0 = { child_allocator := { ptr := CI.cctx, vtable := CI.vtp }, state := p0_state }⟫ ⋆
    listSeg (Core.node.WholeAt CI) s.it none zs ⋆
    CI.cown ⋆
    (vtR CI.vtp CI.fns.toList) ⋆
    plain

/-- The exit post of `heap_ArenaAllocator_deinit.loop19`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def heap_ArenaAllocator_deinit.loop19.post (p0 : heap_ArenaAllocator) (CI : ChildAlloc) (p0_state : heap_ArenaAllocator_State) (xs : List ChildNode) (s0 : heap_ArenaAllocator_deinitLocals) (r : heap_ArenaAllocator_deinitExit × heap_ArenaAllocator_deinitLocals) : FAssn :=
  ⟪r.1 = .br18⟫ ⋆ ⟪r.2.it = none ∧ r.2.local1 = s0.local1⟫ ⋆
    CI.cown ⋆
    (vtR CI.vtp CI.fns.toList) ⋆
    plain

/-- The credit-mode invariant of `heap_ArenaAllocator_deinit.loop19` (a walk that counts its steps, `loop_exact`): `heap_ArenaAllocator_deinit.loop19.inv` without the plain mode, at the exact count `n` of the body runs left before the last one.
`s0` holds the locals at loop entry. -/
@[fsym_inv] def heap_ArenaAllocator_deinit.loop19.credits.inv (p0 : heap_ArenaAllocator) (CI : ChildAlloc) (p0_state : heap_ArenaAllocator_State) (xs : List ChildNode) (s0 : heap_ArenaAllocator_deinitLocals) (s : heap_ArenaAllocator_deinitLocals) (n : Nat) : FAssn :=
  FAssn.ex fun zs : List ChildNode =>
    ⟪zs <:+ xs ∧
      zs.length = n ∧
      s.local1 = s0.local1 ∧
      p0 = { child_allocator := { ptr := CI.cctx, vtable := CI.vtp }, state := p0_state }⟫ ⋆
    listSeg (Core.node.WholeAt CI) s.it none zs ⋆
    CI.cown ⋆
    (vtR CI.vtp CI.fns.toList)

/-- The exit post of `heap_ArenaAllocator_deinit.loop19.credits`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def heap_ArenaAllocator_deinit.loop19.credits.post (p0 : heap_ArenaAllocator) (CI : ChildAlloc) (p0_state : heap_ArenaAllocator_State) (xs : List ChildNode) (s0 : heap_ArenaAllocator_deinitLocals) (r : heap_ArenaAllocator_deinitExit × heap_ArenaAllocator_deinitLocals) : FAssn :=
  ⟪r.1 = .br18⟫ ⋆ ⟪r.2.it = none ∧ r.2.local1 = s0.local1⟫ ⋆
    CI.cown ⋆
    (vtR CI.vtp CI.fns.toList)

/-- The invariant of `heap_ArenaAllocator_reset.loop78`, a walk of the list `xs` at `it` that gives each node away by the contract `AllocArena.ArenaSpecFixed.give_back`: `zs` are
the `n` nodes left. `s0` holds the locals at loop entry. -/
@[fsym_inv] def heap_ArenaAllocator_reset.loop78.inv (p0 : Ptr) (CI : ChildAlloc) (p0_A : Nat) (p0_S : Nat) (p0_K : Zig.BlockKind) (p0_bs : Array Zig.Byte) (xs : List ChildNode) (s0 : heap_ArenaAllocator_resetLocals) (s : heap_ArenaAllocator_resetLocals) (n : Nat) : FAssn :=
  FAssn.ex fun zs : List ChildNode =>
    ⟪zs <:+ xs ∧
      zs.length = n ∧
      s.ok = s0.ok ∧
      s.local55 = s0.local55 ∧
      p0_bs.size = 16 ∧
      Zig.Enc.decode p0_bs = pure ({ ptr := CI.cctx, vtable := CI.vtp } : mem_Allocator) ∧
      (s.it = none → s0.it = none) ∧
      (s.it = none → zs.length = xs.length)⟫ ⋆
    listSeg (Core.node.WholeAt CI) s.it none zs ⋆
    up (regionIn p0 p0_A p0_S p0_K 8 p0_bs) ⋆
    CI.cown ⋆
    (vtR CI.vtp CI.fns.toList) ⋆
    plain

/-- The exit post of `heap_ArenaAllocator_reset.loop78`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def heap_ArenaAllocator_reset.loop78.post (p0 : Ptr) (CI : ChildAlloc) (p0_A : Nat) (p0_S : Nat) (p0_K : Zig.BlockKind) (p0_bs : Array Zig.Byte) (xs : List ChildNode) (s0 : heap_ArenaAllocator_resetLocals) (r : heap_ArenaAllocator_resetExit × heap_ArenaAllocator_resetLocals) : FAssn :=
  (match r.1 with
    | (.br77 e) => FAssn.ex fun z : ChildNode => ⟪[z] <:+ xs ∧ r.2.it = none ∧ r.2.ok = s0.ok ∧ r.2.local55 = s0.local55⟫ ⋆ (Core.node.WholeAt CI) e z none
    | .br68 => ⟪r.2.it = none ∧ xs.length = 0 ∧ s0.it = none ∧ r.2.ok = s0.ok ∧ r.2.local55 = s0.local55⟫
    | _ => ⟪False⟫) ⋆
    up (regionIn p0 p0_A p0_S p0_K 8 p0_bs) ⋆
    CI.cown ⋆
    (vtR CI.vtp CI.fns.toList) ⋆
    plain

end AllocArena.ArenaFixedLinux
