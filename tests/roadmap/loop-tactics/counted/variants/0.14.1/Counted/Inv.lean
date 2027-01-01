-- air2lean-invgen: {"generator":{"lean":"4.34.0","modules":[["Air2Lean.InvGen","b06c3d5b71bef7b4c0f552f56823b9fce337959d56d7bfd56a3717212ffe4c7f"],["Air2Lean.InvGenBranch","d112dd8efbc64a6d0e1e25aabcff21245a651a031e92df753fec399a988bdd7f"],["Air2Lean.InvGenCalls","f19cf8d89727aff8052c11015bcf130ff2945a15071861d30c2cab00fadfded9"],["Air2Lean.InvGenConsume","9020c25450f0d7b40d1df5029457496c11237016d2263aeca15b6c3b382a09be"],["Air2Lean.InvGenContents","448ba748169bb86afb54b1ad5355045066e0d1e7b5caf5b366eff7d8f2895a68"],["Air2Lean.InvGenCount","33ccfbce3741b5a69001a87a3606f4d81d6ad2f5517fd3a95a966a35bfac3c20"],["Air2Lean.InvGenCountProtocol","31686dbae7f2574026b115022efeebb1a33313b8337804ef748810683f1e6d7b"],["Air2Lean.InvGenDigest","96b117bde5e31649cddd55a1231a07225b7080bf4f6859d29432f184129e311d"],["Air2Lean.InvGenFollow","9a735076460f6e4f75d47a4070229abb415f8d0f027ea80080676c410f97dbda"],["Air2Lean.InvGenHeap","030e78236978c2d5f7ee3845a6749fe1a5bcf143fb52e410f0000ae4055289f7"],["Air2Lean.InvGenIndexed","b3d01d1f24c985d26a358cc228b1703c216ac7d94b8bb702a6fdf7705fb8af8b"],["Air2Lean.InvGenKeep","5f700d2b948c5a26403d33893585e5295e63c0cc127986e521a659393a8a9f72"],["Air2Lean.InvGenMain","67f90f89e591b5e4a6c457785450e568f3a923408e8d82b36ed49dd67768bc92"],["Air2Lean.InvGenOffer","2f0cc2afa5eacb1be68ea92c8d154bea4f80aeba8819c43c9469d122a38c2ce5"],["Air2Lean.InvGenProtocol","ed88fd5e4c036d33a75c6b9e341847513d077f13c9d6dce99f6857292691e078"],["Air2Lean.InvGenRetry","c6790d7e6de46d842c2b503eb458d2de2f8c4e02c6c40eea82170e6ee50315ed"],["Air2Lean.InvGenState","f8d28c56ab62ff5da1eb5ecf29ababce95994260cbf98de12d4d3f24aeced846"],["Air2Lean.InvGenSwap","2693bdc6f52d10172b6aa17a4bb5364e5087bd1205f8d8308d6d80033cecac5b"],["Air2Lean.InvGenSwept","0bf02c342b7e9dfef30c83d3dd9bef09ebfa51cdac141451f766f03b85b18433"],["Air2Lean.InvGenSwitch","9e624e62b2a0e9c0aee2fc9c143c53e1e730be823e40e3629bba4cede1d97e9a"],["Air2Lean.InvGenValue","75c6ffa4cdc0dc5825e4afd5ec72d04d7662725a396503283a77ec1f9f4291c4"],["Air2Lean.InvGenWait","1db6d200bf88be0bbfd6dce45f8bf2b6f97099deb9d1fda8225308bdc8868900"],["Air2Lean.Names","ff001de88890760c80567d0faf573fc992039986507cc2e6eba9c2490f11bf61"],["Air2Lean.Revision","0abdb80bf11b8b7e1b0820755e2015f43cce91c00db65dd085b2a8afa6e65f8c"]],"revision":"a32b64d43eac7fbf6e2f75356e6025f8de7dd06fdfa1eaf83bb12e020a4cd9ab"},"inputs":[["tests/roadmap/loop-tactics/counted/variants/0.14.1/Counted/Gen.lean","406f2aedf5cca5e8e9fed6a986c3804656c105f485fc0c356c6466ff7b9d51b4"]],"loops":[{"credits":{"none":"the body takes no step (`Zig.tick`): there is nothing to count"},"family":"stride","fingerprint":"78644bcc3156cc5ed95a99d77edf955cfa144814eedbf3ba4c6030acca47048c","function":"above","loop":"above.loop4","pruned":[]},{"credits":{"count":"(p1.toNat - s.i.toNat + 3) / 4"},"family":"stride","fingerprint":"f221979b754d0ae07528c10542165a1ddc0a282c16844cf4b0584706b3091f7f","function":"blocks","loop":"blocks.loop5","pruned":[]},{"credits":{"count":"(p1.toNat - s.i.toNat + 15) / 16"},"family":"stride","fingerprint":"85e6ce3e29f444733dd2177d578a8eb495bec0ca57b97d919733015fe4fa60c0","function":"chunks","loop":"chunks.loop5","pruned":[]},{"credits":{"none":"the body takes no step (`Zig.tick`): there is nothing to count"},"family":"stride","fingerprint":"9d94a7ce4992682b4981ba4e57c024649bb4607c27e65d01e66ecc28753ee1c0","function":"chunksOf","loop":"chunksOf.loop5","pruned":[]},{"credits":{"count":"s.i.toNat - 0"},"family":"counted","fingerprint":"bc620c1963414577f391079de3f7ec497b980d7b92d40b1f4e08b6684edc1996","function":"down","loop":"down.loop5","pruned":[{"fact":"s0.i.toNat ≤ s.i.toNat","residual":"cand0 p0 s0 v0 { i := i14 }","walk":1},{"fact":"v.toNat = v0.toNat + 3 * (s.i.toNat - s0.i.toNat)","residual":"cand4 p0 s0 v0 { i := i14 } i11","walk":1}]},{"credits":{"count":"p1.len.toNat - s.i.toNat"},"family":"counted","fingerprint":"6642e2e6a9600a69c987779f82efccd2572de69d30f798b8495099897a4b6489","function":"lenCount","loop":"lenCount.loop5","pruned":[{"fact":"s.i.toNat ≤ s0.i.toNat","residual":"cand1 p0 p1 s0 v0 { i := i17 }","walk":1},{"fact":"v.toNat = v0.toNat + (s0.i.toNat - s.i.toNat)","residual":"cand5 p0 p1 s0 v0 { i := i17 } i14","walk":1}]},{"credits":{"count":"p1.toNat - s.i.toNat"},"family":"counted","fingerprint":"0c03dd8a57a8bc4d7f950c53f96a7c95dcadc4d8edc485ead8bf22f1b9b0c295","function":"pairAt","loop":"pairAt.loop5","pruned":[{"fact":"s.i.toNat ≤ s0.i.toNat","residual":"cand1 p0 p1 s0 v0 v1 t0 { i := i19 }","walk":1},{"fact":"w0.toNat = v0.toNat + (s0.i.toNat - s.i.toNat)","residual":"cand5 p0 p1 s0 v0 v1 t0 { i := i19 } i12","walk":1},{"fact":"w1.toNat = v1.toNat + 2 * (s0.i.toNat - s.i.toNat)","residual":"cand8 p0 p1 s0 v0 v1 t0 { i := i19 } i16","walk":1}]},{"credits":{"count":"v0.toNat - s.i.toNat"},"family":"counted","fingerprint":"46334ff3ac908e0a8a8913f51f5d84293e49b39c8c0e6578cd3cb1f3ec31a546","function":"readBound","loop":"readBound.loop5","pruned":[{"fact":"s.i.toNat ≤ s0.i.toNat","residual":"cand1 p0 p1 s0 i8 v1 { i := i15 }","walk":1},{"fact":"v.toNat = v1.toNat + (s0.i.toNat - s.i.toNat)","residual":"cand5 p0 p1 s0 i8 v1 { i := i15 } i12","walk":1}]},{"credits":{"none":"the body takes no step (`Zig.tick`): there is nothing to count"},"family":"stride","fingerprint":"acb4062d02faa194e52a4eea9ada687e6d8607f197105a80e32e6c69f034b0bb","function":"rest","loop":"rest.loop4","pruned":[]},{"credits":{"none":"the body takes no step (`Zig.tick`): there is nothing to count"},"family":"stride","fingerprint":"1a015537eaca4315d393b6c3cbbe081982bea29027b2f1ded27c6f2744ec5b9e","function":"roundUp","loop":"roundUp.loop5","pruned":[]},{"credits":{"count":"p1.toNat - s.i.toNat"},"family":"counted","fingerprint":"f34bdac887da9a8e05cff0505349b8d40a391cd993b0a5e2bb7010a6f1fa9aff","function":"tri","loop":"tri.loop5","pruned":[{"fact":"s.i.toNat ≤ s0.i.toNat","residual":"cand1 p0 p1 s0 v0 { i := i16 }","walk":1}]},{"credits":{"count":"p1.toNat + 1 - s.i.toNat"},"family":"counted","fingerprint":"358a29e2f01f008593efd9862f854185bf724adf6c93863189f0054968639e27","function":"upLe","loop":"upLe.loop5","pruned":[{"fact":"s.i.toNat ≤ s0.i.toNat","residual":"cand1 p0 p1 s0 v0 { i := i14 }","walk":1},{"fact":"v.toNat = v0.toNat + (s0.i.toNat - s.i.toNat)","residual":"cand6 p0 p1 s0 v0 { i := i14 } i11","walk":1}]},{"credits":{"count":"p1.toNat - s.i.toNat"},"family":"counted","fingerprint":"4de75be317e1d09d15f68634149a8782d7b90a8f402ddffc9e54ae8992df4d4c","function":"upNe","loop":"upNe.loop5","pruned":[{"fact":"s.i.toNat ≤ s0.i.toNat","residual":"cand1 p0 p1 s0 v0 { i := i14 }","walk":1},{"fact":"v.toNat = v0.toNat + (s0.i.toNat - s.i.toNat)","residual":"cand5 p0 p1 s0 v0 { i := i14 } i11","walk":1}]}],"module":"Counted.Gen","namespace":"Counted","output":"2867db868b1bad6c0979cf258c9735498e3ae81ecda4a45882631c64d50ab98d","version":3}
import Counted.Gen
import ZigLean.Sep.Inv.TSum
import ZigLean.Sep.Mem.Arr
import ZigLean.Sep.Core.Ghost
import ZigLean.Sep.Fsym.AutoAttr
import ZigLean.Sep.Inv.ListSeg

/-!
Generated by `air2lean-invgen` (`docs/invariant-synthesis.md`) from `Counted.Gen`: do not edit.
Untrusted: the proofs that use these definitions are checked by the kernel.
-/

set_option linter.unusedVariables false

namespace Counted
open Zig Zig Zig.FAssn

/-- The invariant of `above.loop4`, a stride loop: `i` goes up by 16 per iteration while `s.i.toNat <= p0.toNat`.
`s0` holds the locals at loop entry, `vₖ` a cell's value there. -/
@[fsym_inv] def above.loop4.inv (p0 : BitVec 64) (s0 : aboveLocals) (s : aboveLocals) : FAssn :=
  ⟪s0.i.toNat ≤ s.i.toNat ∧
      (s.i.toNat = s0.i.toNat ∨ s.i.toNat < p0.toNat + 1 + 16) ∧
      (s.i.toNat - s0.i.toNat) % 16 = 0 ∧
      p0.toNat + 1 + 16 ≤ 2 ^ 64⟫

/-- The measure of `above.loop4`: the iterations left. -/
@[fsym_inv] def above.loop4.meas (p0 : BitVec 64) (s : aboveLocals) : Nat :=
  (p0.toNat + 1 - s.i.toNat + 15) / 16

/-- The exit post of `above.loop4`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def above.loop4.post (p0 : BitVec 64) (s0 : aboveLocals) (r : aboveExit × aboveLocals) : FAssn :=
  ⟪r.1 = aboveExit.br3 ∧
      p0.toNat + 1 ≤ r.2.i.toNat ∧
      s0.i.toNat ≤ r.2.i.toNat ∧
      (r.2.i.toNat = s0.i.toNat ∨ r.2.i.toNat < p0.toNat + 1 + 16) ∧
      (r.2.i.toNat - s0.i.toNat) % 16 = 0⟫

/-- The invariant of `blocks.loop5`, a stride loop: `i` goes up by 4 per iteration while `s.i.toNat < p1.toNat`.
`s0` holds the locals at loop entry, `vₖ` a cell's value there. -/
@[fsym_inv] def blocks.loop5.inv (p0 : Zig.Ptr) (p1 : BitVec 32) (s0 : blocksLocals) (v0 : BitVec 32) (s : blocksLocals) : FAssn :=
  ⟪s0.i.toNat ≤ s.i.toNat ∧
      (s.i.toNat = s0.i.toNat ∨ s.i.toNat < p1.toNat + 4) ∧
      (s.i.toNat - s0.i.toNat) % 4 = 0 ∧
      p1.toNat + 4 ≤ 2 ^ 32 ∧
      v0.toNat + ((p1.toNat - s0.i.toNat + 3) / 4) < 2 ^ 32⟫ ⋆
    (FAssn.ex fun v : BitVec 32 => ⟪v.toNat = v0.toNat + ((s.i.toNat - s0.i.toNat + 3) / 4)⟫ ⋆ up (pts p0 4 v)) ⋆
    plain

/-- The measure of `blocks.loop5`: the iterations left. -/
@[fsym_inv] def blocks.loop5.meas (p0 : Zig.Ptr) (p1 : BitVec 32) (s : blocksLocals) : Nat :=
  (p1.toNat - s.i.toNat + 3) / 4

/-- The exit post of `blocks.loop5`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def blocks.loop5.post (p0 : Zig.Ptr) (p1 : BitVec 32) (s0 : blocksLocals) (v0 : BitVec 32) (r : blocksExit × blocksLocals) : FAssn :=
  ⟪r.1 = blocksExit.br4 ∧
      p1.toNat ≤ r.2.i.toNat ∧
      s0.i.toNat ≤ r.2.i.toNat ∧
      (r.2.i.toNat = s0.i.toNat ∨ r.2.i.toNat < p1.toNat + 4) ∧
      (r.2.i.toNat - s0.i.toNat) % 4 = 0⟫ ⋆
    (FAssn.ex fun v : BitVec 32 => ⟪v.toNat = v0.toNat + ((r.2.i.toNat - s0.i.toNat + 3) / 4)⟫ ⋆ up (pts p0 4 v)) ⋆
    plain

/-- The credit-mode invariant of `blocks.loop5` (a walk that counts its steps, `loop_exact`): `blocks.loop5.inv` without the plain mode, at the exact count `n` of the body runs left before the last one.
`s0` holds the locals at loop entry. -/
@[fsym_inv] def blocks.loop5.credits.inv (p0 : Zig.Ptr) (p1 : BitVec 32) (s0 : blocksLocals) (v0 : BitVec 32) (s : blocksLocals) (n : Nat) : FAssn :=
  ⟪s0.i.toNat ≤ s.i.toNat ∧
      (s.i.toNat = s0.i.toNat ∨ s.i.toNat < p1.toNat + 4) ∧
      (s.i.toNat - s0.i.toNat) % 4 = 0 ∧
      p1.toNat + 4 ≤ 2 ^ 32 ∧
      v0.toNat + ((p1.toNat - s0.i.toNat + 3) / 4) < 2 ^ 32 ∧
      n = (p1.toNat - s.i.toNat + 3) / 4⟫ ⋆
    (FAssn.ex fun v : BitVec 32 => ⟪v.toNat = v0.toNat + ((s.i.toNat - s0.i.toNat + 3) / 4)⟫ ⋆ up (pts p0 4 v))

/-- The exit post of `blocks.loop5.credits`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def blocks.loop5.credits.post (p0 : Zig.Ptr) (p1 : BitVec 32) (s0 : blocksLocals) (v0 : BitVec 32) (r : blocksExit × blocksLocals) : FAssn :=
  ⟪r.1 = blocksExit.br4 ∧
      p1.toNat ≤ r.2.i.toNat ∧
      s0.i.toNat ≤ r.2.i.toNat ∧
      (r.2.i.toNat = s0.i.toNat ∨ r.2.i.toNat < p1.toNat + 4) ∧
      (r.2.i.toNat - s0.i.toNat) % 4 = 0⟫ ⋆
    (FAssn.ex fun v : BitVec 32 => ⟪v.toNat = v0.toNat + ((r.2.i.toNat - s0.i.toNat + 3) / 4)⟫ ⋆ up (pts p0 4 v))

/-- The invariant of `chunks.loop5`, a stride loop: `i` goes up by at most 16 per iteration, to `p1.toNat`.
`s0` holds the locals at loop entry, `vₖ` a cell's value there. -/
@[fsym_inv] def chunks.loop5.inv (p0 : Zig.Ptr) (p1 : BitVec 64) (s0 : chunksLocals) (v0 : BitVec 64) (s : chunksLocals) : FAssn :=
  ⟪s0.i.toNat ≤ s.i.toNat ∧
      ((s.i.toNat - s0.i.toNat) % 16 = 0 ∨ s.i.toNat = p1.toNat) ∧
      s.i.toNat ≤ p1.toNat ∧
      v0.toNat + ((p1.toNat - s0.i.toNat + 15) / 16) < 2 ^ 64⟫ ⋆
    (FAssn.ex fun v : BitVec 64 => ⟪v.toNat = v0.toNat + ((s.i.toNat - s0.i.toNat + 15) / 16)⟫ ⋆ up (pts p0 8 v)) ⋆
    plain

/-- The measure of `chunks.loop5`: the iterations left. -/
@[fsym_inv] def chunks.loop5.meas (p0 : Zig.Ptr) (p1 : BitVec 64) (s : chunksLocals) : Nat :=
  (p1.toNat - s.i.toNat + 15) / 16

/-- The exit post of `chunks.loop5`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def chunks.loop5.post (p0 : Zig.Ptr) (p1 : BitVec 64) (s0 : chunksLocals) (v0 : BitVec 64) (r : chunksExit × chunksLocals) : FAssn :=
  ⟪r.1 = chunksExit.br4 ∧
      r.2.i.toNat = p1.toNat ∧
      s0.i.toNat ≤ r.2.i.toNat ∧
      ((r.2.i.toNat - s0.i.toNat) % 16 = 0 ∨ r.2.i.toNat = p1.toNat)⟫ ⋆
    (FAssn.ex fun v : BitVec 64 => ⟪v.toNat = v0.toNat + ((r.2.i.toNat - s0.i.toNat + 15) / 16)⟫ ⋆ up (pts p0 8 v)) ⋆
    plain

/-- The credit-mode invariant of `chunks.loop5` (a walk that counts its steps, `loop_exact`): `chunks.loop5.inv` without the plain mode, at the exact count `n` of the body runs left before the last one.
`s0` holds the locals at loop entry. -/
@[fsym_inv] def chunks.loop5.credits.inv (p0 : Zig.Ptr) (p1 : BitVec 64) (s0 : chunksLocals) (v0 : BitVec 64) (s : chunksLocals) (n : Nat) : FAssn :=
  ⟪s0.i.toNat ≤ s.i.toNat ∧
      ((s.i.toNat - s0.i.toNat) % 16 = 0 ∨ s.i.toNat = p1.toNat) ∧
      s.i.toNat ≤ p1.toNat ∧
      v0.toNat + ((p1.toNat - s0.i.toNat + 15) / 16) < 2 ^ 64 ∧
      n = (p1.toNat - s.i.toNat + 15) / 16⟫ ⋆
    (FAssn.ex fun v : BitVec 64 => ⟪v.toNat = v0.toNat + ((s.i.toNat - s0.i.toNat + 15) / 16)⟫ ⋆ up (pts p0 8 v))

/-- The exit post of `chunks.loop5.credits`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def chunks.loop5.credits.post (p0 : Zig.Ptr) (p1 : BitVec 64) (s0 : chunksLocals) (v0 : BitVec 64) (r : chunksExit × chunksLocals) : FAssn :=
  ⟪r.1 = chunksExit.br4 ∧
      r.2.i.toNat = p1.toNat ∧
      s0.i.toNat ≤ r.2.i.toNat ∧
      ((r.2.i.toNat - s0.i.toNat) % 16 = 0 ∨ r.2.i.toNat = p1.toNat)⟫ ⋆
    (FAssn.ex fun v : BitVec 64 => ⟪v.toNat = v0.toNat + ((r.2.i.toNat - s0.i.toNat + 15) / 16)⟫ ⋆ up (pts p0 8 v))

/-- The invariant of `chunksOf.loop5`, a stride loop: `i` goes up by at most p1.toNat per iteration, to `p0.toNat`.
`s0` holds the locals at loop entry, `vₖ` a cell's value there. -/
@[fsym_inv] def chunksOf.loop5.inv (p0 : BitVec 64) (p1 : BitVec 64) (s0 : chunksOfLocals) (s : chunksOfLocals) : FAssn :=
  ⟪s0.i.toNat ≤ s.i.toNat ∧
      0 < p1.toNat ∧
      s.i.toNat ≤ p0.toNat⟫

/-- The measure of `chunksOf.loop5`: the iterations left. -/
@[fsym_inv] def chunksOf.loop5.meas (p0 : BitVec 64) (p1 : BitVec 64) (s : chunksOfLocals) : Nat :=
  p0.toNat - s.i.toNat

/-- The exit post of `chunksOf.loop5`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def chunksOf.loop5.post (p0 : BitVec 64) (p1 : BitVec 64) (s0 : chunksOfLocals) (r : chunksOfExit × chunksOfLocals) : FAssn :=
  ⟪r.1 = chunksOfExit.br4 ∧
      r.2.i.toNat = p0.toNat ∧
      s0.i.toNat ≤ r.2.i.toNat⟫

/-- The invariant of `down.loop5`, a counted loop: `i` goes down by 1 while `i > 0`.
`s0` holds the locals at loop entry.
`v0` is `*p0` there, which goes up by 3 per iteration. -/
@[fsym_inv] def down.loop5.inv (p0 : Zig.Ptr) (s0 : downLocals) (v0 : BitVec 64) (s : downLocals) : FAssn :=
  ⟪s.i.toNat ≤ s0.i.toNat ∧
      0 ≤ s.i.toNat ∧
      v0.toNat + 3 * (s0.i.toNat - 0) < 2 ^ 64⟫ ⋆
    (FAssn.ex fun v : BitVec 64 => ⟪v.toNat = v0.toNat + 3 * (s0.i.toNat - s.i.toNat)⟫ ⋆ up (pts p0 8 v)) ⋆
    plain

/-- The measure of `down.loop5`: the iterations left. -/
@[fsym_inv] def down.loop5.meas (p0 : Zig.Ptr) (s : downLocals) : Nat :=
  s.i.toNat - 0

/-- The exit post of `down.loop5`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def down.loop5.post (p0 : Zig.Ptr) (s0 : downLocals) (v0 : BitVec 64) (r : downExit × downLocals) : FAssn :=
  ⟪r.1 = downExit.br4 ∧
      r.2.i.toNat = 0⟫ ⋆
    (FAssn.ex fun v : BitVec 64 => ⟪v.toNat = v0.toNat + 3 * (s0.i.toNat - 0)⟫ ⋆ up (pts p0 8 v)) ⋆
    plain

/-- The credit-mode invariant of `down.loop5` (a walk that counts its steps, `loop_exact`): `down.loop5.inv` without the plain mode, at the exact count `n` of the body runs left before the last one.
`s0` holds the locals at loop entry. -/
@[fsym_inv] def down.loop5.credits.inv (p0 : Zig.Ptr) (s0 : downLocals) (v0 : BitVec 64) (s : downLocals) (n : Nat) : FAssn :=
  ⟪s.i.toNat ≤ s0.i.toNat ∧
      0 ≤ s.i.toNat ∧
      v0.toNat + 3 * (s0.i.toNat - 0) < 2 ^ 64 ∧
      n = s.i.toNat - 0⟫ ⋆
    (FAssn.ex fun v : BitVec 64 => ⟪v.toNat = v0.toNat + 3 * (s0.i.toNat - s.i.toNat)⟫ ⋆ up (pts p0 8 v))

/-- The exit post of `down.loop5.credits`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def down.loop5.credits.post (p0 : Zig.Ptr) (s0 : downLocals) (v0 : BitVec 64) (r : downExit × downLocals) : FAssn :=
  ⟪r.1 = downExit.br4 ∧
      r.2.i.toNat = 0⟫ ⋆
    (FAssn.ex fun v : BitVec 64 => ⟪v.toNat = v0.toNat + 3 * (s0.i.toNat - 0)⟫ ⋆ up (pts p0 8 v))

/-- The invariant of `lenCount.loop5`, a counted loop: `i` goes up by 1 while `i < p1.len`.
`s0` holds the locals at loop entry.
`v0` is `*p0` there, which goes up by 1 per iteration. -/
@[fsym_inv] def lenCount.loop5.inv (p0 : Zig.Ptr) (p1 : Zig.Slice) (s0 : lenCountLocals) (v0 : BitVec 64) (s : lenCountLocals) : FAssn :=
  ⟪s0.i.toNat ≤ s.i.toNat ∧
      s.i.toNat ≤ p1.len.toNat ∧
      v0.toNat + (p1.len.toNat - s0.i.toNat) < 2 ^ 64⟫ ⋆
    (FAssn.ex fun v : BitVec 64 => ⟪v.toNat = v0.toNat + (s.i.toNat - s0.i.toNat)⟫ ⋆ up (pts p0 8 v)) ⋆
    plain

/-- The measure of `lenCount.loop5`: the iterations left. -/
@[fsym_inv] def lenCount.loop5.meas (p0 : Zig.Ptr) (p1 : Zig.Slice) (s : lenCountLocals) : Nat :=
  p1.len.toNat - s.i.toNat

/-- The exit post of `lenCount.loop5`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def lenCount.loop5.post (p0 : Zig.Ptr) (p1 : Zig.Slice) (s0 : lenCountLocals) (v0 : BitVec 64) (r : lenCountExit × lenCountLocals) : FAssn :=
  ⟪r.1 = lenCountExit.br4 ∧
      r.2.i.toNat = p1.len.toNat⟫ ⋆
    (FAssn.ex fun v : BitVec 64 => ⟪v.toNat = v0.toNat + (p1.len.toNat - s0.i.toNat)⟫ ⋆ up (pts p0 8 v)) ⋆
    plain

/-- The credit-mode invariant of `lenCount.loop5` (a walk that counts its steps, `loop_exact`): `lenCount.loop5.inv` without the plain mode, at the exact count `n` of the body runs left before the last one.
`s0` holds the locals at loop entry. -/
@[fsym_inv] def lenCount.loop5.credits.inv (p0 : Zig.Ptr) (p1 : Zig.Slice) (s0 : lenCountLocals) (v0 : BitVec 64) (s : lenCountLocals) (n : Nat) : FAssn :=
  ⟪s0.i.toNat ≤ s.i.toNat ∧
      s.i.toNat ≤ p1.len.toNat ∧
      v0.toNat + (p1.len.toNat - s0.i.toNat) < 2 ^ 64 ∧
      n = p1.len.toNat - s.i.toNat⟫ ⋆
    (FAssn.ex fun v : BitVec 64 => ⟪v.toNat = v0.toNat + (s.i.toNat - s0.i.toNat)⟫ ⋆ up (pts p0 8 v))

/-- The exit post of `lenCount.loop5.credits`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def lenCount.loop5.credits.post (p0 : Zig.Ptr) (p1 : Zig.Slice) (s0 : lenCountLocals) (v0 : BitVec 64) (r : lenCountExit × lenCountLocals) : FAssn :=
  ⟪r.1 = lenCountExit.br4 ∧
      r.2.i.toNat = p1.len.toNat⟫ ⋆
    (FAssn.ex fun v : BitVec 64 => ⟪v.toNat = v0.toNat + (p1.len.toNat - s0.i.toNat)⟫ ⋆ up (pts p0 8 v))

/-- The invariant of `pairAt.loop5`, a counted loop: `i` goes up by 1 while `i < p1`.
`s0` holds the locals at loop entry.
`v0` is `p0[0]` there, which goes up by 1 per iteration.
`v1` is `p0[1]` there, which goes up by 2 per iteration. -/
@[fsym_inv] def pairAt.loop5.inv (p0 : Zig.Ptr) (p1 : BitVec 32) (s0 : pairAtLocals) (v0 : BitVec 64) (v1 : BitVec 64) (t0 : List (BitVec 64)) (s : pairAtLocals) : FAssn :=
  ⟪s0.i.toNat ≤ s.i.toNat ∧
      s.i.toNat ≤ p1.toNat ∧
      v0.toNat + (p1.toNat - s0.i.toNat) < 2 ^ 64 ∧
      v1.toNat + 2 * (p1.toNat - s0.i.toNat) < 2 ^ 64⟫ ⋆
    (FAssn.ex fun w0 : BitVec 64 => FAssn.ex fun w1 : BitVec 64 => ⟪w0.toNat = v0.toNat + (s.i.toNat - s0.i.toNat) ∧ w1.toNat = v1.toNat + 2 * (s.i.toNat - s0.i.toNat)⟫ ⋆ up (arr p0 (w0 :: w1 :: t0))) ⋆
    plain

/-- The measure of `pairAt.loop5`: the iterations left. -/
@[fsym_inv] def pairAt.loop5.meas (p0 : Zig.Ptr) (p1 : BitVec 32) (s : pairAtLocals) : Nat :=
  p1.toNat - s.i.toNat

/-- The exit post of `pairAt.loop5`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def pairAt.loop5.post (p0 : Zig.Ptr) (p1 : BitVec 32) (s0 : pairAtLocals) (v0 : BitVec 64) (v1 : BitVec 64) (t0 : List (BitVec 64)) (r : pairAtExit × pairAtLocals) : FAssn :=
  ⟪r.1 = pairAtExit.br4 ∧
      r.2.i.toNat = p1.toNat⟫ ⋆
    (FAssn.ex fun w0 : BitVec 64 => FAssn.ex fun w1 : BitVec 64 => ⟪w0.toNat = v0.toNat + (p1.toNat - s0.i.toNat) ∧ w1.toNat = v1.toNat + 2 * (p1.toNat - s0.i.toNat)⟫ ⋆ up (arr p0 (w0 :: w1 :: t0))) ⋆
    plain

/-- The credit-mode invariant of `pairAt.loop5` (a walk that counts its steps, `loop_exact`): `pairAt.loop5.inv` without the plain mode, at the exact count `n` of the body runs left before the last one.
`s0` holds the locals at loop entry. -/
@[fsym_inv] def pairAt.loop5.credits.inv (p0 : Zig.Ptr) (p1 : BitVec 32) (s0 : pairAtLocals) (v0 : BitVec 64) (v1 : BitVec 64) (t0 : List (BitVec 64)) (s : pairAtLocals) (n : Nat) : FAssn :=
  ⟪s0.i.toNat ≤ s.i.toNat ∧
      s.i.toNat ≤ p1.toNat ∧
      v0.toNat + (p1.toNat - s0.i.toNat) < 2 ^ 64 ∧
      v1.toNat + 2 * (p1.toNat - s0.i.toNat) < 2 ^ 64 ∧
      n = p1.toNat - s.i.toNat⟫ ⋆
    (FAssn.ex fun w0 : BitVec 64 => FAssn.ex fun w1 : BitVec 64 => ⟪w0.toNat = v0.toNat + (s.i.toNat - s0.i.toNat) ∧ w1.toNat = v1.toNat + 2 * (s.i.toNat - s0.i.toNat)⟫ ⋆ up (arr p0 (w0 :: w1 :: t0)))

/-- The exit post of `pairAt.loop5.credits`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def pairAt.loop5.credits.post (p0 : Zig.Ptr) (p1 : BitVec 32) (s0 : pairAtLocals) (v0 : BitVec 64) (v1 : BitVec 64) (t0 : List (BitVec 64)) (r : pairAtExit × pairAtLocals) : FAssn :=
  ⟪r.1 = pairAtExit.br4 ∧
      r.2.i.toNat = p1.toNat⟫ ⋆
    (FAssn.ex fun w0 : BitVec 64 => FAssn.ex fun w1 : BitVec 64 => ⟪w0.toNat = v0.toNat + (p1.toNat - s0.i.toNat) ∧ w1.toNat = v1.toNat + 2 * (p1.toNat - s0.i.toNat)⟫ ⋆ up (arr p0 (w0 :: w1 :: t0)))

/-- The invariant of `readBound.loop5`, a counted loop: `i` goes up by 1 while `i < *p1`.
`s0` holds the locals at loop entry.
`v0` is `*p1`, which the loop only reads.
`v1` is `*p0` there, which goes up by 1 per iteration. -/
@[fsym_inv] def readBound.loop5.inv (p0 : Zig.Ptr) (p1 : Zig.Ptr) (s0 : readBoundLocals) (v0 : BitVec 32) (v1 : BitVec 64) (s : readBoundLocals) : FAssn :=
  ⟪s0.i.toNat ≤ s.i.toNat ∧
      s.i.toNat ≤ v0.toNat ∧
      v1.toNat + (v0.toNat - s0.i.toNat) < 2 ^ 64⟫ ⋆
    up (pts p1 4 v0) ⋆
    (FAssn.ex fun v : BitVec 64 => ⟪v.toNat = v1.toNat + (s.i.toNat - s0.i.toNat)⟫ ⋆ up (pts p0 8 v)) ⋆
    plain

/-- The measure of `readBound.loop5`: the iterations left. -/
@[fsym_inv] def readBound.loop5.meas (p0 : Zig.Ptr) (p1 : Zig.Ptr) (v0 : BitVec 32) (s : readBoundLocals) : Nat :=
  v0.toNat - s.i.toNat

/-- The exit post of `readBound.loop5`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def readBound.loop5.post (p0 : Zig.Ptr) (p1 : Zig.Ptr) (s0 : readBoundLocals) (v0 : BitVec 32) (v1 : BitVec 64) (r : readBoundExit × readBoundLocals) : FAssn :=
  ⟪r.1 = readBoundExit.br4 ∧
      r.2.i.toNat = v0.toNat⟫ ⋆
    up (pts p1 4 v0) ⋆
    (FAssn.ex fun v : BitVec 64 => ⟪v.toNat = v1.toNat + (v0.toNat - s0.i.toNat)⟫ ⋆ up (pts p0 8 v)) ⋆
    plain

/-- The credit-mode invariant of `readBound.loop5` (a walk that counts its steps, `loop_exact`): `readBound.loop5.inv` without the plain mode, at the exact count `n` of the body runs left before the last one.
`s0` holds the locals at loop entry. -/
@[fsym_inv] def readBound.loop5.credits.inv (p0 : Zig.Ptr) (p1 : Zig.Ptr) (s0 : readBoundLocals) (v0 : BitVec 32) (v1 : BitVec 64) (s : readBoundLocals) (n : Nat) : FAssn :=
  ⟪s0.i.toNat ≤ s.i.toNat ∧
      s.i.toNat ≤ v0.toNat ∧
      v1.toNat + (v0.toNat - s0.i.toNat) < 2 ^ 64 ∧
      n = v0.toNat - s.i.toNat⟫ ⋆
    up (pts p1 4 v0) ⋆
    (FAssn.ex fun v : BitVec 64 => ⟪v.toNat = v1.toNat + (s.i.toNat - s0.i.toNat)⟫ ⋆ up (pts p0 8 v))

/-- The exit post of `readBound.loop5.credits`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def readBound.loop5.credits.post (p0 : Zig.Ptr) (p1 : Zig.Ptr) (s0 : readBoundLocals) (v0 : BitVec 32) (v1 : BitVec 64) (r : readBoundExit × readBoundLocals) : FAssn :=
  ⟪r.1 = readBoundExit.br4 ∧
      r.2.i.toNat = v0.toNat⟫ ⋆
    up (pts p1 4 v0) ⋆
    (FAssn.ex fun v : BitVec 64 => ⟪v.toNat = v1.toNat + (v0.toNat - s0.i.toNat)⟫ ⋆ up (pts p0 8 v))

/-- The invariant of `rest.loop4`, a stride loop: `r` goes down by 8 per iteration while `s.r.toNat >= 8`.
`s0` holds the locals at loop entry, `vₖ` a cell's value there. -/
@[fsym_inv] def rest.loop4.inv (s0 : restLocals) (s : restLocals) : FAssn :=
  ⟪s.r.toNat ≤ s0.r.toNat ∧
      (s.r.toNat = s0.r.toNat ∨ 8 ≤ s.r.toNat + 8) ∧
      (s0.r.toNat - s.r.toNat) % 8 = 0⟫

/-- The measure of `rest.loop4`: the iterations left. -/
@[fsym_inv] def rest.loop4.meas (s : restLocals) : Nat :=
  (s.r.toNat + 8 - 8) / 8

/-- The exit post of `rest.loop4`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def rest.loop4.post (s0 : restLocals) (r : restExit × restLocals) : FAssn :=
  ⟪r.1 = restExit.br3 ∧
      r.2.r.toNat < 8 ∧
      r.2.r.toNat ≤ s0.r.toNat ∧
      (r.2.r.toNat = s0.r.toNat ∨ 8 ≤ r.2.r.toNat + 8) ∧
      (s0.r.toNat - r.2.r.toNat) % 8 = 0⟫

/-- The invariant of `roundUp.loop5`, a stride loop: `i` goes up by p1.toNat per iteration while `s.i.toNat < p0.toNat`.
`s0` holds the locals at loop entry, `vₖ` a cell's value there. -/
@[fsym_inv] def roundUp.loop5.inv (p0 : BitVec 64) (p1 : BitVec 64) (s0 : roundUpLocals) (s : roundUpLocals) : FAssn :=
  ⟪s0.i.toNat ≤ s.i.toNat ∧
      (s.i.toNat = s0.i.toNat ∨ s.i.toNat < p0.toNat + p1.toNat) ∧
      0 < p1.toNat ∧
      p0.toNat + p1.toNat ≤ 2 ^ 64⟫

/-- The measure of `roundUp.loop5`: the iterations left. -/
@[fsym_inv] def roundUp.loop5.meas (p0 : BitVec 64) (p1 : BitVec 64) (s : roundUpLocals) : Nat :=
  p0.toNat - s.i.toNat

/-- The exit post of `roundUp.loop5`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def roundUp.loop5.post (p0 : BitVec 64) (p1 : BitVec 64) (s0 : roundUpLocals) (r : roundUpExit × roundUpLocals) : FAssn :=
  ⟪r.1 = roundUpExit.br4 ∧
      p0.toNat ≤ r.2.i.toNat ∧
      s0.i.toNat ≤ r.2.i.toNat ∧
      (r.2.i.toNat = s0.i.toNat ∨ r.2.i.toNat < p0.toNat + p1.toNat)⟫

/-- The invariant of `tri.loop5`, a counted loop: `i` goes up by 1 while `i < p1`.
`s0` holds the locals at loop entry.
`v0` is `*p0` there, which goes up by `(fun u => u) i` per iteration. -/
@[fsym_inv] def tri.loop5.inv (p0 : Zig.Ptr) (p1 : BitVec 32) (s0 : triLocals) (v0 : BitVec 64) (s : triLocals) : FAssn :=
  ⟪s0.i.toNat ≤ s.i.toNat ∧
      s.i.toNat ≤ p1.toNat ∧
      v0.toNat + (tsum p1.toNat (fun u => u) - tsum s0.i.toNat (fun u => u)) < 2 ^ 64⟫ ⋆
    (FAssn.ex fun v : BitVec 64 => ⟪v.toNat + (tsum p1.toNat (fun u => u) - tsum s.i.toNat (fun u => u)) = v0.toNat + (tsum p1.toNat (fun u => u) - tsum s0.i.toNat (fun u => u))⟫ ⋆ up (pts p0 8 v)) ⋆
    plain

/-- The measure of `tri.loop5`: the iterations left. -/
@[fsym_inv] def tri.loop5.meas (p0 : Zig.Ptr) (p1 : BitVec 32) (s : triLocals) : Nat :=
  p1.toNat - s.i.toNat

/-- The exit post of `tri.loop5`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def tri.loop5.post (p0 : Zig.Ptr) (p1 : BitVec 32) (s0 : triLocals) (v0 : BitVec 64) (r : triExit × triLocals) : FAssn :=
  ⟪r.1 = triExit.br4 ∧
      r.2.i.toNat = p1.toNat⟫ ⋆
    (FAssn.ex fun v : BitVec 64 => ⟪v.toNat = v0.toNat + (tsum p1.toNat (fun u => u) - tsum s0.i.toNat (fun u => u))⟫ ⋆ up (pts p0 8 v)) ⋆
    plain

/-- The credit-mode invariant of `tri.loop5` (a walk that counts its steps, `loop_exact`): `tri.loop5.inv` without the plain mode, at the exact count `n` of the body runs left before the last one.
`s0` holds the locals at loop entry. -/
@[fsym_inv] def tri.loop5.credits.inv (p0 : Zig.Ptr) (p1 : BitVec 32) (s0 : triLocals) (v0 : BitVec 64) (s : triLocals) (n : Nat) : FAssn :=
  ⟪s0.i.toNat ≤ s.i.toNat ∧
      s.i.toNat ≤ p1.toNat ∧
      v0.toNat + (tsum p1.toNat (fun u => u) - tsum s0.i.toNat (fun u => u)) < 2 ^ 64 ∧
      n = p1.toNat - s.i.toNat⟫ ⋆
    (FAssn.ex fun v : BitVec 64 => ⟪v.toNat + (tsum p1.toNat (fun u => u) - tsum s.i.toNat (fun u => u)) = v0.toNat + (tsum p1.toNat (fun u => u) - tsum s0.i.toNat (fun u => u))⟫ ⋆ up (pts p0 8 v))

/-- The exit post of `tri.loop5.credits`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def tri.loop5.credits.post (p0 : Zig.Ptr) (p1 : BitVec 32) (s0 : triLocals) (v0 : BitVec 64) (r : triExit × triLocals) : FAssn :=
  ⟪r.1 = triExit.br4 ∧
      r.2.i.toNat = p1.toNat⟫ ⋆
    (FAssn.ex fun v : BitVec 64 => ⟪v.toNat = v0.toNat + (tsum p1.toNat (fun u => u) - tsum s0.i.toNat (fun u => u))⟫ ⋆ up (pts p0 8 v))

/-- The invariant of `upLe.loop5`, a counted loop: `i` goes up by 1 while `i <= p1`.
`s0` holds the locals at loop entry.
`v0` is `*p0` there, which goes up by 1 per iteration. -/
@[fsym_inv] def upLe.loop5.inv (p0 : Zig.Ptr) (p1 : BitVec 32) (s0 : upLeLocals) (v0 : BitVec 64) (s : upLeLocals) : FAssn :=
  ⟪s0.i.toNat ≤ s.i.toNat ∧
      s.i.toNat ≤ p1.toNat + 1 ∧
      p1.toNat + 1 < 2 ^ 32 ∧
      v0.toNat + (p1.toNat + 1 - s0.i.toNat) < 2 ^ 64⟫ ⋆
    (FAssn.ex fun v : BitVec 64 => ⟪v.toNat = v0.toNat + (s.i.toNat - s0.i.toNat)⟫ ⋆ up (pts p0 8 v)) ⋆
    plain

/-- The measure of `upLe.loop5`: the iterations left. -/
@[fsym_inv] def upLe.loop5.meas (p0 : Zig.Ptr) (p1 : BitVec 32) (s : upLeLocals) : Nat :=
  p1.toNat + 1 - s.i.toNat

/-- The exit post of `upLe.loop5`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def upLe.loop5.post (p0 : Zig.Ptr) (p1 : BitVec 32) (s0 : upLeLocals) (v0 : BitVec 64) (r : upLeExit × upLeLocals) : FAssn :=
  ⟪r.1 = upLeExit.br4 ∧
      r.2.i.toNat = p1.toNat + 1⟫ ⋆
    (FAssn.ex fun v : BitVec 64 => ⟪v.toNat = v0.toNat + (p1.toNat + 1 - s0.i.toNat)⟫ ⋆ up (pts p0 8 v)) ⋆
    plain

/-- The credit-mode invariant of `upLe.loop5` (a walk that counts its steps, `loop_exact`): `upLe.loop5.inv` without the plain mode, at the exact count `n` of the body runs left before the last one.
`s0` holds the locals at loop entry. -/
@[fsym_inv] def upLe.loop5.credits.inv (p0 : Zig.Ptr) (p1 : BitVec 32) (s0 : upLeLocals) (v0 : BitVec 64) (s : upLeLocals) (n : Nat) : FAssn :=
  ⟪s0.i.toNat ≤ s.i.toNat ∧
      s.i.toNat ≤ p1.toNat + 1 ∧
      p1.toNat + 1 < 2 ^ 32 ∧
      v0.toNat + (p1.toNat + 1 - s0.i.toNat) < 2 ^ 64 ∧
      n = p1.toNat + 1 - s.i.toNat⟫ ⋆
    (FAssn.ex fun v : BitVec 64 => ⟪v.toNat = v0.toNat + (s.i.toNat - s0.i.toNat)⟫ ⋆ up (pts p0 8 v))

/-- The exit post of `upLe.loop5.credits`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def upLe.loop5.credits.post (p0 : Zig.Ptr) (p1 : BitVec 32) (s0 : upLeLocals) (v0 : BitVec 64) (r : upLeExit × upLeLocals) : FAssn :=
  ⟪r.1 = upLeExit.br4 ∧
      r.2.i.toNat = p1.toNat + 1⟫ ⋆
    (FAssn.ex fun v : BitVec 64 => ⟪v.toNat = v0.toNat + (p1.toNat + 1 - s0.i.toNat)⟫ ⋆ up (pts p0 8 v))

/-- The invariant of `upNe.loop5`, a counted loop: `i` goes up by 1 while `i != p1`.
`s0` holds the locals at loop entry.
`v0` is `*p0` there, which goes up by 1 per iteration. -/
@[fsym_inv] def upNe.loop5.inv (p0 : Zig.Ptr) (p1 : BitVec 32) (s0 : upNeLocals) (v0 : BitVec 64) (s : upNeLocals) : FAssn :=
  ⟪s0.i.toNat ≤ s.i.toNat ∧
      s.i.toNat ≤ p1.toNat ∧
      v0.toNat + (p1.toNat - s0.i.toNat) < 2 ^ 64⟫ ⋆
    (FAssn.ex fun v : BitVec 64 => ⟪v.toNat = v0.toNat + (s.i.toNat - s0.i.toNat)⟫ ⋆ up (pts p0 8 v)) ⋆
    plain

/-- The measure of `upNe.loop5`: the iterations left. -/
@[fsym_inv] def upNe.loop5.meas (p0 : Zig.Ptr) (p1 : BitVec 32) (s : upNeLocals) : Nat :=
  p1.toNat - s.i.toNat

/-- The exit post of `upNe.loop5`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def upNe.loop5.post (p0 : Zig.Ptr) (p1 : BitVec 32) (s0 : upNeLocals) (v0 : BitVec 64) (r : upNeExit × upNeLocals) : FAssn :=
  ⟪r.1 = upNeExit.br4 ∧
      r.2.i.toNat = p1.toNat⟫ ⋆
    (FAssn.ex fun v : BitVec 64 => ⟪v.toNat = v0.toNat + (p1.toNat - s0.i.toNat)⟫ ⋆ up (pts p0 8 v)) ⋆
    plain

/-- The credit-mode invariant of `upNe.loop5` (a walk that counts its steps, `loop_exact`): `upNe.loop5.inv` without the plain mode, at the exact count `n` of the body runs left before the last one.
`s0` holds the locals at loop entry. -/
@[fsym_inv] def upNe.loop5.credits.inv (p0 : Zig.Ptr) (p1 : BitVec 32) (s0 : upNeLocals) (v0 : BitVec 64) (s : upNeLocals) (n : Nat) : FAssn :=
  ⟪s0.i.toNat ≤ s.i.toNat ∧
      s.i.toNat ≤ p1.toNat ∧
      v0.toNat + (p1.toNat - s0.i.toNat) < 2 ^ 64 ∧
      n = p1.toNat - s.i.toNat⟫ ⋆
    (FAssn.ex fun v : BitVec 64 => ⟪v.toNat = v0.toNat + (s.i.toNat - s0.i.toNat)⟫ ⋆ up (pts p0 8 v))

/-- The exit post of `upNe.loop5.credits`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def upNe.loop5.credits.post (p0 : Zig.Ptr) (p1 : BitVec 32) (s0 : upNeLocals) (v0 : BitVec 64) (r : upNeExit × upNeLocals) : FAssn :=
  ⟪r.1 = upNeExit.br4 ∧
      r.2.i.toNat = p1.toNat⟫ ⋆
    (FAssn.ex fun v : BitVec 64 => ⟪v.toNat = v0.toNat + (p1.toNat - s0.i.toNat)⟫ ⋆ up (pts p0 8 v))

end Counted
