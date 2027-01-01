-- air2lean-invgen: {"contracts":["AllocArena.ArenaSpecFixed.alignedIndex_of","AllocArena.Core.listed","AllocArena.ArenaSpecFixed.Fits","AllocArena.ArenaSpecFixed.AllocStmt"],"generator":{"lean":"4.34.0","modules":[["Air2Lean.InvGen","b06c3d5b71bef7b4c0f552f56823b9fce337959d56d7bfd56a3717212ffe4c7f"],["Air2Lean.InvGenBranch","d112dd8efbc64a6d0e1e25aabcff21245a651a031e92df753fec399a988bdd7f"],["Air2Lean.InvGenCalls","f19cf8d89727aff8052c11015bcf130ff2945a15071861d30c2cab00fadfded9"],["Air2Lean.InvGenConsume","9020c25450f0d7b40d1df5029457496c11237016d2263aeca15b6c3b382a09be"],["Air2Lean.InvGenContents","448ba748169bb86afb54b1ad5355045066e0d1e7b5caf5b366eff7d8f2895a68"],["Air2Lean.InvGenCount","33ccfbce3741b5a69001a87a3606f4d81d6ad2f5517fd3a95a966a35bfac3c20"],["Air2Lean.InvGenCountProtocol","31686dbae7f2574026b115022efeebb1a33313b8337804ef748810683f1e6d7b"],["Air2Lean.InvGenDigest","96b117bde5e31649cddd55a1231a07225b7080bf4f6859d29432f184129e311d"],["Air2Lean.InvGenFollow","9a735076460f6e4f75d47a4070229abb415f8d0f027ea80080676c410f97dbda"],["Air2Lean.InvGenHeap","030e78236978c2d5f7ee3845a6749fe1a5bcf143fb52e410f0000ae4055289f7"],["Air2Lean.InvGenIndexed","b3d01d1f24c985d26a358cc228b1703c216ac7d94b8bb702a6fdf7705fb8af8b"],["Air2Lean.InvGenKeep","5f700d2b948c5a26403d33893585e5295e63c0cc127986e521a659393a8a9f72"],["Air2Lean.InvGenMain","67f90f89e591b5e4a6c457785450e568f3a923408e8d82b36ed49dd67768bc92"],["Air2Lean.InvGenOffer","2f0cc2afa5eacb1be68ea92c8d154bea4f80aeba8819c43c9469d122a38c2ce5"],["Air2Lean.InvGenProtocol","ed88fd5e4c036d33a75c6b9e341847513d077f13c9d6dce99f6857292691e078"],["Air2Lean.InvGenRetry","c6790d7e6de46d842c2b503eb458d2de2f8c4e02c6c40eea82170e6ee50315ed"],["Air2Lean.InvGenState","f8d28c56ab62ff5da1eb5ecf29ababce95994260cbf98de12d4d3f24aeced846"],["Air2Lean.InvGenSwap","2693bdc6f52d10172b6aa17a4bb5364e5087bd1205f8d8308d6d80033cecac5b"],["Air2Lean.InvGenSwept","0bf02c342b7e9dfef30c83d3dd9bef09ebfa51cdac141451f766f03b85b18433"],["Air2Lean.InvGenSwitch","9e624e62b2a0e9c0aee2fc9c143c53e1e730be823e40e3629bba4cede1d97e9a"],["Air2Lean.InvGenValue","75c6ffa4cdc0dc5825e4afd5ec72d04d7662725a396503283a77ec1f9f4291c4"],["Air2Lean.InvGenWait","1db6d200bf88be0bbfd6dce45f8bf2b6f97099deb9d1fda8225308bdc8868900"],["Air2Lean.Names","ff001de88890760c80567d0faf573fc992039986507cc2e6eba9c2490f11bf61"],["Air2Lean.Revision","0abdb80bf11b8b7e1b0820755e2015f43cce91c00db65dd085b2a8afa6e65f8c"]],"revision":"a32b64d43eac7fbf6e2f75356e6025f8de7dd06fdfa1eaf83bb12e020a4cd9ab"},"inputs":[["tests/roadmap/alloc-arena/AllocArena/ArenaFixedLinux.lean","7a1b86e2997ef5d5ceec1f4863cad1234e456140d95fe7098eed297bb0d234be"],["tests/roadmap/alloc-arena/ArenaSpecFixed/SearchSpec.lean","36a0543483ebf6a1fccee1768332107480dcac308a2397f080f5de5597916e27"]],"loops":[{"fingerprint":"43eac9ac313aae65d6b752b4cd4b13b4c92810f3949f43a225448a2c9a4a4cd8","function":"arena_sum","loop":"arena_sum.loop27","none":"a call: Zig.callMC (Zig.load (BitVec 8) 1 (i9.ptr.elem 1 i28))"},{"credits":{"none":"the invariant is of partial correctness: a loop that tries again may never succeed"},"family":"retry","fingerprint":"fa34678de5b918aba2d545c65bfb5f83164e5fb308bf8f5e462c66d4310f9ae6","function":"heap_ArenaAllocator_alloc","loop":"heap_ArenaAllocator_alloc.loop31","pruned":[],"unwalked":"the step is the module's proof: the body calls through a recursive group, by contracts that only the proof has"},{"credits":{"count":"zs.length"},"family":"keeping-walk","fingerprint":"fa34678de5b918aba2d545c65bfb5f83164e5fb308bf8f5e462c66d4310f9ae6","function":"heap_ArenaAllocator_alloc","loop":"heap_ArenaAllocator_alloc.loop375","pruned":[]},{"fingerprint":"56d6fb355c5e8609badde2f3c49e782bb99fcc810ce320058687d36e3542590d","function":"heap_ArenaAllocator_countListCapacity","loop":"heap_ArenaAllocator_countListCapacity.loop6","none":"an unsupported command Zig.callR"},{"fingerprint":"f2ef41570a27f0ceb1cd977b4e17b39dbbf45def4bbef5560e348f801120a151","function":"heap_ArenaAllocator_deinit","loop":"heap_ArenaAllocator_deinit.loop19","none":"a call: Zig.callMC (AllocArena.ArenaFixedLinux.heap_ArenaAllocator_Node_allocatedSliceUnsafe i24)"},{"fingerprint":"f2ef41570a27f0ceb1cd977b4e17b39dbbf45def4bbef5560e348f801120a151","function":"heap_ArenaAllocator_deinit","loop":"heap_ArenaAllocator_deinit.loop9","none":"a nested loop without generated definitions: #[heap_ArenaAllocator_deinit.loop19]"},{"fingerprint":"a23f27eb13b8db3a5486753da9a8277a503dba1426c3d4d2f85f88e97fe29223","function":"heap_ArenaAllocator_pushFreeList","loop":"heap_ArenaAllocator_pushFreeList.loop19","none":"a pointer projection of a value that is not a parameter or a node"},{"fingerprint":"4115cadae111c84c08013a9a5d59721896bc069005f1fa5611b36c3bcd63467e","function":"heap_ArenaAllocator_queryCapacity","loop":"heap_ArenaAllocator_queryCapacity.loop11","none":"an unsupported command Zig.callR"},{"fingerprint":"561f2aeffdb6b89c003d98f0e2279a6d438189ccfa038d53798bbeb1403f4a55","function":"heap_ArenaAllocator_reset","loop":"heap_ArenaAllocator_reset.loop66","none":"a nested loop without generated definitions: #[heap_ArenaAllocator_reset.loop78]"},{"fingerprint":"561f2aeffdb6b89c003d98f0e2279a6d438189ccfa038d53798bbeb1403f4a55","function":"heap_ArenaAllocator_reset","loop":"heap_ArenaAllocator_reset.loop78","none":"an unsupported command Zig.callRC"},{"fingerprint":"158cef87b064d52d23f171db1c57296160aa63ecaeb318087c88a31a97c1b425","function":"session_checksum","loop":"session_checksum.loop6","none":"a call: Zig.callM (Zig.readSlice (BitVec 8) 1 i15)"},{"fingerprint":"b7c8067b9b0b8a99324d5342349d45ec7aeb3986b600dd19999789848c235e21","function":"session_copyAll","loop":"session_copyAll.loop7","none":"an exit at a node (`break`, `return`): the walk ends before the list does"},{"fingerprint":"21809e1066d6d5e57cc7448fe4350e78119e62b7bb40ca6dd606975e28f1cde0","function":"session_serve","loop":"session_serve.loop5","none":"a call: Zig.callC (AllocArena.ArenaFixedLinux.session_answer i13 i15)"},{"fingerprint":"5e876bdda6f2ab7bf4219e44430c0d0a3c8c044878a781c7277d5e38dc6b45d1","function":"session_sumBytes","loop":"session_sumBytes.loop7","none":"no call by one of the given contracts (a loop of the file generated without them)"}],"module":"AllocArena.ArenaFixedLinux","namespace":"AllocArena.ArenaFixedLinux","output":"0265aff1dcb24b32f82c7e649127a969c3f55f1dcef235e1783c4ed084d34abd","specs":["ArenaSpecFixed.SearchSpec"],"version":3}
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
