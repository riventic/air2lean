-- air2lean-invgen: {"contracts":["Zig.mul_unsigned_of_lt","Zig.Float.fastAdd_ok","Zig.Float.fastSub_ok","Zig.Float.fastMul_ok","Zig.Float.fastNeg_ok","Zig.Float.fastDiv_ok","Zig.FTotalTriple.regionLoadFirst"],"generator":{"lean":"4.34.0","modules":[["Air2Lean.InvGen","b06c3d5b71bef7b4c0f552f56823b9fce337959d56d7bfd56a3717212ffe4c7f"],["Air2Lean.InvGenBranch","d112dd8efbc64a6d0e1e25aabcff21245a651a031e92df753fec399a988bdd7f"],["Air2Lean.InvGenCalls","f19cf8d89727aff8052c11015bcf130ff2945a15071861d30c2cab00fadfded9"],["Air2Lean.InvGenConsume","9020c25450f0d7b40d1df5029457496c11237016d2263aeca15b6c3b382a09be"],["Air2Lean.InvGenContents","448ba748169bb86afb54b1ad5355045066e0d1e7b5caf5b366eff7d8f2895a68"],["Air2Lean.InvGenCount","33ccfbce3741b5a69001a87a3606f4d81d6ad2f5517fd3a95a966a35bfac3c20"],["Air2Lean.InvGenCountProtocol","31686dbae7f2574026b115022efeebb1a33313b8337804ef748810683f1e6d7b"],["Air2Lean.InvGenDigest","96b117bde5e31649cddd55a1231a07225b7080bf4f6859d29432f184129e311d"],["Air2Lean.InvGenFollow","9a735076460f6e4f75d47a4070229abb415f8d0f027ea80080676c410f97dbda"],["Air2Lean.InvGenHeap","030e78236978c2d5f7ee3845a6749fe1a5bcf143fb52e410f0000ae4055289f7"],["Air2Lean.InvGenIndexed","b3d01d1f24c985d26a358cc228b1703c216ac7d94b8bb702a6fdf7705fb8af8b"],["Air2Lean.InvGenKeep","5f700d2b948c5a26403d33893585e5295e63c0cc127986e521a659393a8a9f72"],["Air2Lean.InvGenMain","67f90f89e591b5e4a6c457785450e568f3a923408e8d82b36ed49dd67768bc92"],["Air2Lean.InvGenOffer","2f0cc2afa5eacb1be68ea92c8d154bea4f80aeba8819c43c9469d122a38c2ce5"],["Air2Lean.InvGenProtocol","ed88fd5e4c036d33a75c6b9e341847513d077f13c9d6dce99f6857292691e078"],["Air2Lean.InvGenRetry","c6790d7e6de46d842c2b503eb458d2de2f8c4e02c6c40eea82170e6ee50315ed"],["Air2Lean.InvGenState","f8d28c56ab62ff5da1eb5ecf29ababce95994260cbf98de12d4d3f24aeced846"],["Air2Lean.InvGenSwap","2693bdc6f52d10172b6aa17a4bb5364e5087bd1205f8d8308d6d80033cecac5b"],["Air2Lean.InvGenSwept","0bf02c342b7e9dfef30c83d3dd9bef09ebfa51cdac141451f766f03b85b18433"],["Air2Lean.InvGenSwitch","9e624e62b2a0e9c0aee2fc9c143c53e1e730be823e40e3629bba4cede1d97e9a"],["Air2Lean.InvGenValue","75c6ffa4cdc0dc5825e4afd5ec72d04d7662725a396503283a77ec1f9f4291c4"],["Air2Lean.InvGenWait","1db6d200bf88be0bbfd6dce45f8bf2b6f97099deb9d1fda8225308bdc8868900"],["Air2Lean.Names","ff001de88890760c80567d0faf573fc992039986507cc2e6eba9c2490f11bf61"],["Air2Lean.Revision","0abdb80bf11b8b7e1b0820755e2015f43cce91c00db65dd085b2a8afa6e65f8c"]],"revision":"a32b64d43eac7fbf6e2f75356e6025f8de7dd06fdfa1eaf83bb12e020a4cd9ab"},"inputs":[["tests/roadmap/loop-tactics/partial/variants/0.16.0/Partial/Gen.lean","83e79678bcf0d9a1b5ae92b08ce75ac67fecc70aa85db204b04feafed9161e39"],["ZigLean/Sep/Inv/FastFold.lean","0a8028a82f5b554d37187a9f29286a12b239524949f02c8baf8815ed021e32db"]],"loops":[{"fingerprint":"d55299300173ebb1953181d24b16995e7a25834076a197837d90e77d83d8062f","function":"crossed","loop":"crossed.loop13","none":"`a`, `b` are computed from each other"},{"credits":{"none":"the contracts of the calls state no count of steps"},"family":"digest","fingerprint":"3d55e9f0cd8c3db73b5ca4710a8e007fb2f764f0a9bd3b681f35f0a32f880868","function":"dot","loop":"dot.loop22","pruned":[]},{"fingerprint":"48c4662def0431eafb1dd4e67f5cd1728008eeaa16ec2427dc546d3c5651cdcb","function":"either","loop":"either.loop11","none":"an iteration that folds its item in 2 ways"},{"fingerprint":"d642adbd0e62f10368aad3fae0734682c1db7ee6a3df11fa87fbf88c3da3c91e","function":"front","loop":"front.loop10","none":"the items of a slice that gets shorter, owned as a region of bytes"},{"credits":{"none":"the contracts of the calls state no count of steps"},"family":"digest","fingerprint":"2496561e8d7d74a591f424d2106a816482991e49aed66b7997acd68ec9fee782","function":"horner","loop":"horner.loop12","pruned":[]},{"credits":{"none":"the contracts of the calls state no count of steps"},"family":"digest","fingerprint":"91c18b224eaa447067f836437a73d7888399fb84f37a1018f3cfeb0b4c6cb33f","function":"powers","loop":"powers.loop12","pruned":[]},{"credits":{"none":"the contracts of the calls state no count of steps"},"family":"digest","fingerprint":"c168f494c1c0005744dec03387e647f68a5edb8007b36d609cc96da9c51db728","function":"product","loop":"product.loop11","pruned":[]},{"fingerprint":"bb923d740302a112eb605eb508bcc419b267e01a8af405936f9ce65873436af0","function":"quotients","loop":"quotients.loop11","none":"the stored value names what `@divTrunc` returns (a `--contract` may say it by an equation)"},{"fingerprint":"3b464b1609c532e0d1f4f566052219ee0daa85783d1faca60b8a1df334512461","function":"«until»","loop":"until.loop11","none":"an exit before the last item (`break`, `return`): the items from `local4` on are not folded"}],"module":"Partial.Gen","namespace":"Partial","output":"a9d818adc66378e2da1f8964845f4a3f195679bdaea3b6dc29302025b366a4d5","specs":["ZigLean.Sep.Inv.FastFold"],"version":3}
import Partial.Gen
import ZigLean.Sep.Inv.FastFold
import ZigLean.Sep.Inv.Fill
import ZigLean.Sep.Core.Ghost
import ZigLean.Sep.Fsym.AutoAttr
import ZigLean.Sep.Inv.ListSeg

/-!
Generated by `air2lean-invgen` (`docs/invariant-synthesis.md`) from `Partial.Gen`: do not edit.
Untrusted: the proofs that use these definitions are checked by the kernel.
-/

set_option linter.unusedVariables false

namespace Partial
open Zig Zig Zig.FAssn

/-- The invariant of `dot.loop22`, a loop that folds `s` over the items that `local5` passes. `s0` holds the locals at loop entry.
The caller's walk of an iteration shows: `((FExpr.leaf (v0 s.local5.toNat)).mul (FExpr.leaf (v1 s.local5.toNat))).Fits`, and `(s.s.add ((FExpr.leaf (v0 s.local5.toNat)).mul (FExpr.leaf (v1 s.local5.toNat)))).Fits`. -/
@[fsym_inv] def dot.loop22.inv (i9 : Slice) (i12 : Slice) (i13 : BitVec 64) (B0 Z0 : Nat) (L0 : BlockKind) (c0 : Array Byte) (v0 : Nat → F32) (B1 Z1 : Nat) (L1 : BlockKind) (c1 : Array Byte) (v1 : Nat → F32) (s0 s : dotLocals) : FAssn :=
  ⟪FirstItems v0 c0 i13.toNat ∧
      4 * i13.toNat ≤ c0.size ∧
      FirstItems v1 c1 i13.toNat ∧
      4 * i13.toNat ≤ c1.size ∧
      i13.toNat ≤ i9.len.toNat ∧
      i13.toNat ≤ i12.len.toNat ∧
      s0.local5.toNat ≤ s.local5.toNat ∧
      s.local5.toNat ≤ i13.toNat ∧
      Folded (fun u x => x.add ((FExpr.leaf (v0 u)).mul (FExpr.leaf (v1 u)))) s0.local5.toNat s0.s s.local5.toNat s.s⟫ ⋆
    up (regionIn i9.ptr B0 Z0 L0 4 c0) ⋆
    up (regionIn i12.ptr B1 Z1 L1 4 c1) ⋆
    unmetered

/-- The exit of `dot.loop22`: the items passed are folded. -/
@[fsym_inv] def dot.loop22.post (i9 : Slice) (i12 : Slice) (i13 : BitVec 64) (B0 Z0 : Nat) (L0 : BlockKind) (c0 : Array Byte) (v0 : Nat → F32) (B1 Z1 : Nat) (L1 : BlockKind) (c1 : Array Byte) (v1 : Nat → F32) (s0 : dotLocals) (r : dotExit × dotLocals) : FAssn :=
  ⟪r.1 = dotExit.br21 ∧
      r.2.local5.toNat = i13.toNat ∧
      FirstItems v0 c0 i13.toNat ∧
      4 * i13.toNat ≤ c0.size ∧
      FirstItems v1 c1 i13.toNat ∧
      4 * i13.toNat ≤ c1.size ∧
      i13.toNat ≤ i9.len.toNat ∧
      i13.toNat ≤ i12.len.toNat ∧
      Folded (fun u x => x.add ((FExpr.leaf (v0 u)).mul (FExpr.leaf (v1 u)))) s0.local5.toNat s0.s i13.toNat r.2.s⟫ ⋆
    up (regionIn i9.ptr B0 Z0 L0 4 c0) ⋆
    up (regionIn i12.ptr B1 Z1 L1 4 c1) ⋆
    unmetered

/-- The measure of `dot.loop22`: the items left. -/
@[fsym_inv] def dot.loop22.meas (i9 : Slice) (i12 : Slice) (i13 : BitVec 64) (s : dotLocals) : Nat :=
  i13.toNat - s.local5.toNat

/-- The invariant of `horner.loop12`, a loop that folds `s` over the items that `local5` passes. `s0` holds the locals at loop entry.
The caller's walk of an iteration shows: `(s.s.mul (FExpr.leaf p2)).Fits`, and `((s.s.mul (FExpr.leaf p2)).sub (FExpr.leaf (v0 s.local5.toNat))).Fits`. -/
@[fsym_inv] def horner.loop12.inv (p2 : F64) (i9 : Slice) (i10 : BitVec 64) (B0 Z0 : Nat) (L0 : BlockKind) (c0 : Array Byte) (v0 : Nat → F64) (s0 s : hornerLocals) : FAssn :=
  ⟪FirstItems v0 c0 i10.toNat ∧
      8 * i10.toNat ≤ c0.size ∧
      i10.toNat ≤ i9.len.toNat ∧
      s0.local5.toNat ≤ s.local5.toNat ∧
      s.local5.toNat ≤ i10.toNat ∧
      Folded (fun u x => (x.mul (FExpr.leaf p2)).sub (FExpr.leaf (v0 u))) s0.local5.toNat s0.s s.local5.toNat s.s⟫ ⋆
    up (regionIn i9.ptr B0 Z0 L0 8 c0) ⋆
    unmetered

/-- The exit of `horner.loop12`: the items passed are folded. -/
@[fsym_inv] def horner.loop12.post (p2 : F64) (i9 : Slice) (i10 : BitVec 64) (B0 Z0 : Nat) (L0 : BlockKind) (c0 : Array Byte) (v0 : Nat → F64) (s0 : hornerLocals) (r : hornerExit × hornerLocals) : FAssn :=
  ⟪r.1 = hornerExit.br11 ∧
      r.2.local5.toNat = i10.toNat ∧
      FirstItems v0 c0 i10.toNat ∧
      8 * i10.toNat ≤ c0.size ∧
      i10.toNat ≤ i9.len.toNat ∧
      Folded (fun u x => (x.mul (FExpr.leaf p2)).sub (FExpr.leaf (v0 u))) s0.local5.toNat s0.s i10.toNat r.2.s⟫ ⋆
    up (regionIn i9.ptr B0 Z0 L0 8 c0) ⋆
    unmetered

/-- The measure of `horner.loop12`: the items left. -/
@[fsym_inv] def horner.loop12.meas (p2 : F64) (i9 : Slice) (i10 : BitVec 64) (s : hornerLocals) : Nat :=
  i10.toNat - s.local5.toNat

/-- The invariant of `powers.loop12`, a loop that folds `h`, `p0` over the items that `local5` passes. `s0` holds the locals at loop entry.
The caller's walk of an iteration shows: `∀ w1 : BitVec 64, Folded (fun u x => x * (10 : BitVec (64 : Nat))) s0.local5.toNat h1 s.local5.toNat w1 → w1.toNat * (10 : Nat) < (2 : Nat) ^ (64 : Nat)`. -/
@[fsym_inv] def powers.loop12.inv (p0 : Ptr) (i9 : Slice) (i10 : BitVec 64) (h1 : BitVec 64) (B0 Z0 : Nat) (L0 : BlockKind) (c0 : Array Byte) (v0 : Nat → BitVec 16) (s0 s : powersLocals) : FAssn :=
  FAssn.ex fun w1 : BitVec 64 =>
  ⟪FirstItems v0 c0 i10.toNat ∧
      2 * i10.toNat ≤ c0.size ∧
      i10.toNat ≤ i9.len.toNat ∧
      s0.local5.toNat ≤ s.local5.toNat ∧
      s.local5.toNat ≤ i10.toNat ∧
      Folded (fun u x => mulWrap (x ^^^ BitVec.ofNat (32 : Nat) (v0 u).toNat) (31 : BitVec (32 : Nat))) s0.local5.toNat s0.h s.local5.toNat s.h ∧
      Folded (fun u x => x * (10 : BitVec (64 : Nat))) s0.local5.toNat h1 s.local5.toNat w1⟫ ⋆
    up (pts p0 8 w1) ⋆
    up (regionIn i9.ptr B0 Z0 L0 2 c0) ⋆
    unmetered

/-- The exit of `powers.loop12`: the items passed are folded. -/
@[fsym_inv] def powers.loop12.post (p0 : Ptr) (i9 : Slice) (i10 : BitVec 64) (h1 : BitVec 64) (B0 Z0 : Nat) (L0 : BlockKind) (c0 : Array Byte) (v0 : Nat → BitVec 16) (s0 : powersLocals) (r : powersExit × powersLocals) : FAssn :=
  FAssn.ex fun w1 : BitVec 64 =>
  ⟪r.1 = powersExit.br11 ∧
      r.2.local5.toNat = i10.toNat ∧
      FirstItems v0 c0 i10.toNat ∧
      2 * i10.toNat ≤ c0.size ∧
      i10.toNat ≤ i9.len.toNat ∧
      Folded (fun u x => mulWrap (x ^^^ BitVec.ofNat (32 : Nat) (v0 u).toNat) (31 : BitVec (32 : Nat))) s0.local5.toNat s0.h i10.toNat r.2.h ∧
      Folded (fun u x => x * (10 : BitVec (64 : Nat))) s0.local5.toNat h1 i10.toNat w1⟫ ⋆
    up (pts p0 8 w1) ⋆
    up (regionIn i9.ptr B0 Z0 L0 2 c0) ⋆
    unmetered

/-- The measure of `powers.loop12`: the items left. -/
@[fsym_inv] def powers.loop12.meas (p0 : Ptr) (i9 : Slice) (i10 : BitVec 64) (s : powersLocals) : Nat :=
  i10.toNat - s.local5.toNat

/-- The invariant of `product.loop11`, a loop that folds `p` over the items that `local4` passes. `s0` holds the locals at loop entry.
The caller's walk of an iteration shows: `s.p.toNat * (v0 s.local4.toNat).toNat < (2 : Nat) ^ (32 : Nat)`. -/
@[fsym_inv] def product.loop11.inv (i8 : Slice) (i9 : BitVec 64) (B0 Z0 : Nat) (L0 : BlockKind) (c0 : Array Byte) (v0 : Nat → BitVec 32) (s0 s : productLocals) : FAssn :=
  ⟪FirstItems v0 c0 i9.toNat ∧
      4 * i9.toNat ≤ c0.size ∧
      i9.toNat ≤ i8.len.toNat ∧
      s0.local4.toNat ≤ s.local4.toNat ∧
      s.local4.toNat ≤ i9.toNat ∧
      Folded (fun u x => x * v0 u) s0.local4.toNat s0.p s.local4.toNat s.p⟫ ⋆
    up (regionIn i8.ptr B0 Z0 L0 4 c0) ⋆
    unmetered

/-- The exit of `product.loop11`: the items passed are folded. -/
@[fsym_inv] def product.loop11.post (i8 : Slice) (i9 : BitVec 64) (B0 Z0 : Nat) (L0 : BlockKind) (c0 : Array Byte) (v0 : Nat → BitVec 32) (s0 : productLocals) (r : productExit × productLocals) : FAssn :=
  ⟪r.1 = productExit.br10 ∧
      r.2.local4.toNat = i9.toNat ∧
      FirstItems v0 c0 i9.toNat ∧
      4 * i9.toNat ≤ c0.size ∧
      i9.toNat ≤ i8.len.toNat ∧
      Folded (fun u x => x * v0 u) s0.local4.toNat s0.p i9.toNat r.2.p⟫ ⋆
    up (regionIn i8.ptr B0 Z0 L0 4 c0) ⋆
    unmetered

/-- The measure of `product.loop11`: the items left. -/
@[fsym_inv] def product.loop11.meas (i8 : Slice) (i9 : BitVec 64) (s : productLocals) : Nat :=
  i9.toNat - s.local4.toNat

end Partial
