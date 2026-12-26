-- air2lean-invgen: {"contracts":["AllocArena.ArenaSpecFixed.alignedIndex_of","AllocArena.Core.listed","AllocArena.ArenaSpecFixed.Fits","AllocArena.ArenaSpecFixed.AllocStmt"],"generator":{"lean":"4.34.0","modules":[["Air2Lean.InvGen","73c895238997c264155fca95832b5a169e72ae96c6f258f3b0d4d40c6281b9a2"],["Air2Lean.InvGenConsume","5e68110f46034d92fbb4d52bc7b6b60acb253afbb7c008957108db817b4aa637"],["Air2Lean.InvGenKeep","ebd65dcb5fc3a07afd91de922927d04e29eae34a1b980d1bc149b34705208b50"],["Air2Lean.InvGenMain","b7cada5020676077fa310986b299009eda81f0ae104823e7456240559587b707"],["Air2Lean.InvGenOffer","6b19ac2ff1ff4b0c7d5bdcc15e9e9cd0a769a1b6631e2e64e06db27480938837"],["Air2Lean.InvGenRetry","ab0b2b49b488f86595980f55453d3d7320b56b8e942b15c03d215378fc576f6e"],["Air2Lean.InvGenState","f8d28c56ab62ff5da1eb5ecf29ababce95994260cbf98de12d4d3f24aeced846"],["Air2Lean.InvGenSwept","ee1c84237a0ded410f47492ba2d25850398b88ff25607502f31effb0ce32254d"],["Air2Lean.Names","ff001de88890760c80567d0faf573fc992039986507cc2e6eba9c2490f11bf61"],["Air2Lean.Revision","0abdb80bf11b8b7e1b0820755e2015f43cce91c00db65dd085b2a8afa6e65f8c"]],"revision":"52e1596ddd1f6a6737b321606f10b176fca470504790781610baa7c66bce0a81"},"inputs":[["tests/roadmap/alloc-arena/AllocArena/ArenaFixedLinux.lean","52d7dcb794ecf6f1e545c1b0f5c50e9eaeb60add7a3a2274a861dfe386d61cde"],["tests/roadmap/alloc-arena/ArenaSpecFixed/SearchSpec.lean","36a0543483ebf6a1fccee1768332107480dcac308a2397f080f5de5597916e27"]],"loops":[{"fingerprint":"c61f5e3558ee73d5b0447f93f7eb067206626618d864a514f71f9918889494d2","function":"arena_sum","loop":"arena_sum.loop27","none":"a call: Zig.callMC (Zig.load (BitVec 8) 1 (i9.ptr.elem 1 i28))"},{"credits":{"none":"the invariant is of partial correctness: a loop that tries again may never succeed"},"family":"retry","fingerprint":"91a6087609f81aa7394fa8695ecf93bd202f060e60bee693db8c051a9113a0a8","function":"heap_ArenaAllocator_alloc","loop":"heap_ArenaAllocator_alloc.loop31","pruned":[],"unwalked":"the step is the module's proof: the body calls through a recursive group, by contracts that only the proof has"},{"credits":{"count":"zs.length"},"family":"keeping-walk","fingerprint":"91a6087609f81aa7394fa8695ecf93bd202f060e60bee693db8c051a9113a0a8","function":"heap_ArenaAllocator_alloc","loop":"heap_ArenaAllocator_alloc.loop375","pruned":[]},{"fingerprint":"ce88eeb4705ca212eee5a585aa23907058abe0ef7d44a47d725accddc9a34778","function":"heap_ArenaAllocator_countListCapacity","loop":"heap_ArenaAllocator_countListCapacity.loop6","none":"an unsupported command Zig.callR"},{"fingerprint":"6c2bd6bb4bc384bd8a6018e5254cce775e0c88c572b410bee4d6138137d5b915","function":"heap_ArenaAllocator_deinit","loop":"heap_ArenaAllocator_deinit.loop19","none":"a call: Zig.callMC (AllocArena.ArenaFixedLinux.heap_ArenaAllocator_Node_allocatedSliceUnsafe i24)"},{"fingerprint":"6c2bd6bb4bc384bd8a6018e5254cce775e0c88c572b410bee4d6138137d5b915","function":"heap_ArenaAllocator_deinit","loop":"heap_ArenaAllocator_deinit.loop9","none":"a nested loop without generated definitions: #[heap_ArenaAllocator_deinit.loop19]"},{"fingerprint":"3481b06f00a6ae37e27edac98bcb68dec3be5e726037745219d18af5be5f1222","function":"heap_ArenaAllocator_pushFreeList","loop":"heap_ArenaAllocator_pushFreeList.loop19","none":"a pointer projection of a value that is not a parameter or a node"},{"fingerprint":"8dc0bb36b3fdf1f4173be0469ae78622c0c0b97f3f7bd99eb740445d4971fe25","function":"heap_ArenaAllocator_queryCapacity","loop":"heap_ArenaAllocator_queryCapacity.loop11","none":"an unsupported command Zig.callR"},{"fingerprint":"28cc36fa8006e6c35d7c7dd48c08a3a8399b8c04220d1d1aef789b44698bf92a","function":"heap_ArenaAllocator_reset","loop":"heap_ArenaAllocator_reset.loop66","none":"a nested loop without generated definitions: #[heap_ArenaAllocator_reset.loop78]"},{"fingerprint":"28cc36fa8006e6c35d7c7dd48c08a3a8399b8c04220d1d1aef789b44698bf92a","function":"heap_ArenaAllocator_reset","loop":"heap_ArenaAllocator_reset.loop78","none":"an unsupported command Zig.callRC"},{"fingerprint":"77c1ebfd11c6abf092f22f4384f5ea4aebff1313a635ae00c3278510ee9c4b59","function":"session_checksum","loop":"session_checksum.loop6","none":"a call: Zig.callM (Zig.readSlice (BitVec 8) 1 i15)"},{"fingerprint":"391095afa5ea44b0dd675806f9eabc54363878756a0f00796c4181034f417328","function":"session_copyAll","loop":"session_copyAll.loop7","none":"an exit at a node (`break`, `return`): the walk ends before the list does"},{"fingerprint":"1acd7fbe6b2141888843ba1f09c224d1d651f6d7f2dd85886c6f9bba190af48d","function":"session_serve","loop":"session_serve.loop5","none":"the error of a result that no `match` tests: ?m.66"},{"fingerprint":"1b08e82eccb7fd69250e9db31bf289f024157af0adaa2b7458a5074b27f2929d","function":"session_sumBytes","loop":"session_sumBytes.loop7","none":"no call by one of the given contracts (a loop of the file generated without them)"}],"module":"AllocArena.ArenaFixedLinux","namespace":"AllocArena.ArenaFixedLinux","output":"0265aff1dcb24b32f82c7e649127a969c3f55f1dcef235e1783c4ed084d34abd","specs":["ArenaSpecFixed.SearchSpec"],"version":3}
import AllocArena.ArenaFixedLinux
import ArenaSpecFixed.SearchSpec
import ZigLean.Sep.Inv.Walked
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

/-- The invariant of `heap_ArenaAllocator_alloc.loop31`, a loop that tries again: the state that `heap_ArenaAllocator_alloc` starts from
(the precondition of `AllocArena.ArenaSpecFixed.AllocStmt`), with the parts that the locals hold. -/
@[fsym_inv] def heap_ArenaAllocator_alloc.loop31.inv (p1 : BitVec 64) (p2 : mem_Alignment) (i12 : Ptr) (CI : ChildAlloc) (γ : Nat) (e : Nat) (k : Nat) (φ : Frac) (s0 s : heap_ArenaAllocator_allocLocals) : FAssn :=
  FAssn.ex fun cu : Nat =>
  FAssn.ex fun cf : Nat =>
  FAssn.ex fun u' : Option Ptr =>
  FAssn.ex fun f : Option Ptr =>
  ⟪p2 = { bits := BitVec.ofNat 6 k : mem_Alignment } ∧
      s.cur_new_node = none ∧
      s.cur_first_node = u' ∧
      0 < φ.val⟫ ⋆
    ArenaLinux.heap_ArenaAllocator.mem CI i12 u' f ⋆
    CI.cown ⋆
    vtR CI.vtp CI.fns.toList ⋆
    ArenaLinux.heap_ArenaAllocator_Node.layout.Used CI γ e cu u' ⋆
    ArenaLinux.heap_ArenaAllocator_Node.layout.ChainC CI f cf ⋆
    epTok γ e φ ⋆
    plain

/-- The exits of `heap_ArenaAllocator_alloc.loop31`: the function's returns,
by the postcondition of `AllocArena.ArenaSpecFixed.AllocStmt`. -/
@[fsym_inv] def heap_ArenaAllocator_alloc.loop31.post (p1 : BitVec 64) (p2 : mem_Alignment) (i12 : Ptr) (CI : ChildAlloc) (γ : Nat) (e : Nat) (k : Nat) (φ : Frac) (s0 : heap_ArenaAllocator_allocLocals) (r : heap_ArenaAllocator_allocExit × heap_ArenaAllocator_allocLocals) : FAssn :=
  match r.1 with
  | .ret v => (((Core.inv CI γ e i12).allocPost p1.toNat k φ v).sep plain)
  | _ => ⟪False⟫

/-- What an iteration of `heap_ArenaAllocator_alloc.loop375` at the node `C` does to its pointer locals, `s'` before it and `s` after. -/
def heap_ArenaAllocator_alloc.loop375.step (C : Zig.Ptr) (s' s : heap_ArenaAllocator_allocLocals) : Prop :=
  s.it_prev = some C ∧ (s.best_fit_prev = s'.it_prev ∧ s.best_fit = some C ∨
    s.best_fit_prev = s'.best_fit_prev ∧ s.best_fit = s'.best_fit)

/-- The invariant of `heap_ArenaAllocator_alloc.loop375`, a walk of the list `xs` at `it` that keeps nodes (`best_fit`): `ys` are
the nodes passed, last first, with `heap_ArenaAllocator_alloc.loop375.step` for each, and `zs` the `n` nodes left.
`s0` holds the locals at loop entry. -/
@[fsym_inv] def heap_ArenaAllocator_alloc.loop375.inv (p1 : BitVec 64) (p2 : mem_Alignment) (CI : ChildAlloc) (xs : List ChildNode) (s0 : heap_ArenaAllocator_allocLocals) (s : heap_ArenaAllocator_allocLocals) (n : Nat) : FAssn :=
  FAssn.ex fun ys : List ChildNode => FAssn.ex fun zs : List ChildNode =>
    ⟪xs = ys.reverse ++ zs ∧
      zs.length = n ∧
      s.cur_first_node = s0.cur_first_node ∧
      s.cur_new_node = s0.cur_new_node ∧
      s.local33 = s0.local33 ∧
      s.local34 = s0.local34 ∧
      s.local46 = s0.local46 ∧
      s.local132 = s0.local132 ∧
      s.local166 = s0.local166 ∧
      s.size = s0.size ∧
      s.local192 = s0.local192 ∧
      s.local238 = s0.local238 ∧
      s.local321 = s0.local321 ∧
      s.local358 = s0.local358 ∧
      s.local359 = s0.local359 ∧
      s.local360 = s0.local360 ∧
      s.local361 = s0.local361 ∧
      s.local464 = s0.local464 ∧
      s.local465 = s0.local465 ∧
      s.local487 = s0.local487 ∧
      s.local659 = s0.local659 ∧
      s.local820 = s0.local820 ∧
      s.local860 = s0.local860 ∧
      p1.toNat + 2 ^ p2.bits.toNat < 2 ^ 64 ∧
      Known s.best_fit_prev ∧
      Known s.best_fit ∧
      Known s.it_prev ∧
      (s.best_fit = none → s.best_fit_diff = 18446744073709551615) ∧
      (s.best_fit = none → ys.length = 0)⟫ ⋆
    walked (Core.node.WholeAt CI) AllocArena.ArenaFixedLinux.heap_ArenaAllocator_alloc.loop375.step s0.it s0 s.it s ys ⋆
    listSeg (Core.node.WholeAt CI) s.it none zs ⋆
    plain

/-- The exit post of `heap_ArenaAllocator_alloc.loop375`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def heap_ArenaAllocator_alloc.loop375.post (p1 : BitVec 64) (p2 : mem_Alignment) (CI : ChildAlloc) (xs : List ChildNode) (s0 : heap_ArenaAllocator_allocLocals) (r : heap_ArenaAllocator_allocExit × heap_ArenaAllocator_allocLocals) : FAssn :=
  ⟪r.1 = heap_ArenaAllocator_allocExit.br374 ∧
      r.2.it = none ∧
      r.2.cur_first_node = s0.cur_first_node ∧
      r.2.cur_new_node = s0.cur_new_node ∧
      r.2.local33 = s0.local33 ∧
      r.2.local34 = s0.local34 ∧
      r.2.local46 = s0.local46 ∧
      r.2.local132 = s0.local132 ∧
      r.2.local166 = s0.local166 ∧
      r.2.size = s0.size ∧
      r.2.local192 = s0.local192 ∧
      r.2.local238 = s0.local238 ∧
      r.2.local321 = s0.local321 ∧
      r.2.local358 = s0.local358 ∧
      r.2.local359 = s0.local359 ∧
      r.2.local360 = s0.local360 ∧
      r.2.local361 = s0.local361 ∧
      r.2.local464 = s0.local464 ∧
      r.2.local465 = s0.local465 ∧
      r.2.local487 = s0.local487 ∧
      r.2.local659 = s0.local659 ∧
      r.2.local820 = s0.local820 ∧
      r.2.local860 = s0.local860 ∧
      Known r.2.best_fit_prev ∧
      Known r.2.best_fit ∧
      Known r.2.it_prev ∧
      (r.2.best_fit = none → xs.length = 0)⟫ ⋆
    walked (Core.node.WholeAt CI) AllocArena.ArenaFixedLinux.heap_ArenaAllocator_alloc.loop375.step s0.it s0 none r.2 xs.reverse ⋆
    plain

/-- The credit-mode invariant of `heap_ArenaAllocator_alloc.loop375` (a walk that counts its steps, `loop_exact`): `heap_ArenaAllocator_alloc.loop375.inv` without the plain mode, at the exact count `n` of the body runs left before the last one.
`s0` holds the locals at loop entry. -/
@[fsym_inv] def heap_ArenaAllocator_alloc.loop375.credits.inv (p1 : BitVec 64) (p2 : mem_Alignment) (CI : ChildAlloc) (xs : List ChildNode) (s0 : heap_ArenaAllocator_allocLocals) (s : heap_ArenaAllocator_allocLocals) (n : Nat) : FAssn :=
  FAssn.ex fun ys : List ChildNode => FAssn.ex fun zs : List ChildNode =>
    ⟪xs = ys.reverse ++ zs ∧
      zs.length = n ∧
      s.cur_first_node = s0.cur_first_node ∧
      s.cur_new_node = s0.cur_new_node ∧
      s.local33 = s0.local33 ∧
      s.local34 = s0.local34 ∧
      s.local46 = s0.local46 ∧
      s.local132 = s0.local132 ∧
      s.local166 = s0.local166 ∧
      s.size = s0.size ∧
      s.local192 = s0.local192 ∧
      s.local238 = s0.local238 ∧
      s.local321 = s0.local321 ∧
      s.local358 = s0.local358 ∧
      s.local359 = s0.local359 ∧
      s.local360 = s0.local360 ∧
      s.local361 = s0.local361 ∧
      s.local464 = s0.local464 ∧
      s.local465 = s0.local465 ∧
      s.local487 = s0.local487 ∧
      s.local659 = s0.local659 ∧
      s.local820 = s0.local820 ∧
      s.local860 = s0.local860 ∧
      p1.toNat + 2 ^ p2.bits.toNat < 2 ^ 64 ∧
      Known s.best_fit_prev ∧
      Known s.best_fit ∧
      Known s.it_prev ∧
      (s.best_fit = none → s.best_fit_diff = 18446744073709551615) ∧
      (s.best_fit = none → ys.length = 0)⟫ ⋆
    walked (Core.node.WholeAt CI) AllocArena.ArenaFixedLinux.heap_ArenaAllocator_alloc.loop375.step s0.it s0 s.it s ys ⋆
    listSeg (Core.node.WholeAt CI) s.it none zs

/-- The exit post of `heap_ArenaAllocator_alloc.loop375.credits`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def heap_ArenaAllocator_alloc.loop375.credits.post (p1 : BitVec 64) (p2 : mem_Alignment) (CI : ChildAlloc) (xs : List ChildNode) (s0 : heap_ArenaAllocator_allocLocals) (r : heap_ArenaAllocator_allocExit × heap_ArenaAllocator_allocLocals) : FAssn :=
  ⟪r.1 = heap_ArenaAllocator_allocExit.br374 ∧
      r.2.it = none ∧
      r.2.cur_first_node = s0.cur_first_node ∧
      r.2.cur_new_node = s0.cur_new_node ∧
      r.2.local33 = s0.local33 ∧
      r.2.local34 = s0.local34 ∧
      r.2.local46 = s0.local46 ∧
      r.2.local132 = s0.local132 ∧
      r.2.local166 = s0.local166 ∧
      r.2.size = s0.size ∧
      r.2.local192 = s0.local192 ∧
      r.2.local238 = s0.local238 ∧
      r.2.local321 = s0.local321 ∧
      r.2.local358 = s0.local358 ∧
      r.2.local359 = s0.local359 ∧
      r.2.local360 = s0.local360 ∧
      r.2.local361 = s0.local361 ∧
      r.2.local464 = s0.local464 ∧
      r.2.local465 = s0.local465 ∧
      r.2.local487 = s0.local487 ∧
      r.2.local659 = s0.local659 ∧
      r.2.local820 = s0.local820 ∧
      r.2.local860 = s0.local860 ∧
      Known r.2.best_fit_prev ∧
      Known r.2.best_fit ∧
      Known r.2.it_prev ∧
      (r.2.best_fit = none → xs.length = 0)⟫ ⋆
    walked (Core.node.WholeAt CI) AllocArena.ArenaFixedLinux.heap_ArenaAllocator_alloc.loop375.step s0.it s0 none r.2 xs.reverse

end AllocArena.ArenaFixedLinux
