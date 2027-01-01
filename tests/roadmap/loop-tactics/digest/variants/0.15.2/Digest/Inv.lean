-- air2lean-invgen: {"generator":{"lean":"4.34.0","modules":[["Air2Lean.InvGen","b06c3d5b71bef7b4c0f552f56823b9fce337959d56d7bfd56a3717212ffe4c7f"],["Air2Lean.InvGenBranch","d112dd8efbc64a6d0e1e25aabcff21245a651a031e92df753fec399a988bdd7f"],["Air2Lean.InvGenCalls","f19cf8d89727aff8052c11015bcf130ff2945a15071861d30c2cab00fadfded9"],["Air2Lean.InvGenConsume","9020c25450f0d7b40d1df5029457496c11237016d2263aeca15b6c3b382a09be"],["Air2Lean.InvGenContents","448ba748169bb86afb54b1ad5355045066e0d1e7b5caf5b366eff7d8f2895a68"],["Air2Lean.InvGenCount","33ccfbce3741b5a69001a87a3606f4d81d6ad2f5517fd3a95a966a35bfac3c20"],["Air2Lean.InvGenCountProtocol","31686dbae7f2574026b115022efeebb1a33313b8337804ef748810683f1e6d7b"],["Air2Lean.InvGenDigest","96b117bde5e31649cddd55a1231a07225b7080bf4f6859d29432f184129e311d"],["Air2Lean.InvGenFollow","9a735076460f6e4f75d47a4070229abb415f8d0f027ea80080676c410f97dbda"],["Air2Lean.InvGenHeap","030e78236978c2d5f7ee3845a6749fe1a5bcf143fb52e410f0000ae4055289f7"],["Air2Lean.InvGenIndexed","b3d01d1f24c985d26a358cc228b1703c216ac7d94b8bb702a6fdf7705fb8af8b"],["Air2Lean.InvGenKeep","5f700d2b948c5a26403d33893585e5295e63c0cc127986e521a659393a8a9f72"],["Air2Lean.InvGenMain","67f90f89e591b5e4a6c457785450e568f3a923408e8d82b36ed49dd67768bc92"],["Air2Lean.InvGenOffer","2f0cc2afa5eacb1be68ea92c8d154bea4f80aeba8819c43c9469d122a38c2ce5"],["Air2Lean.InvGenProtocol","ed88fd5e4c036d33a75c6b9e341847513d077f13c9d6dce99f6857292691e078"],["Air2Lean.InvGenRetry","c6790d7e6de46d842c2b503eb458d2de2f8c4e02c6c40eea82170e6ee50315ed"],["Air2Lean.InvGenState","f8d28c56ab62ff5da1eb5ecf29ababce95994260cbf98de12d4d3f24aeced846"],["Air2Lean.InvGenSwap","2693bdc6f52d10172b6aa17a4bb5364e5087bd1205f8d8308d6d80033cecac5b"],["Air2Lean.InvGenSwept","0bf02c342b7e9dfef30c83d3dd9bef09ebfa51cdac141451f766f03b85b18433"],["Air2Lean.InvGenSwitch","9e624e62b2a0e9c0aee2fc9c143c53e1e730be823e40e3629bba4cede1d97e9a"],["Air2Lean.InvGenValue","75c6ffa4cdc0dc5825e4afd5ec72d04d7662725a396503283a77ec1f9f4291c4"],["Air2Lean.InvGenWait","1db6d200bf88be0bbfd6dce45f8bf2b6f97099deb9d1fda8225308bdc8868900"],["Air2Lean.Names","ff001de88890760c80567d0faf573fc992039986507cc2e6eba9c2490f11bf61"],["Air2Lean.Revision","0abdb80bf11b8b7e1b0820755e2015f43cce91c00db65dd085b2a8afa6e65f8c"]],"revision":"a32b64d43eac7fbf6e2f75356e6025f8de7dd06fdfa1eaf83bb12e020a4cd9ab"},"inputs":[["tests/roadmap/loop-tactics/digest/variants/0.15.2/Digest/Gen.lean","da834e4dfa983739b72c214dc2bba59f49e85221e3d7d1434bb9c6f7a582fd81"]],"loops":[{"fingerprint":"391c8a1da812c88cc6435335f2cb6af2a87fc1953439a9d2aea4453eb105933c","function":"crossed","loop":"crossed.loop13","none":"`a`, `b` are computed from each other"},{"credits":{"none":"the contracts of the calls state no count of steps"},"family":"digest","fingerprint":"ea61775fae4c2ddb8d7df492c674fd3d688fe70df587e89ed67c22d4b2affff4","function":"digits","loop":"digits.loop8","pruned":[]},{"fingerprint":"80aafc93580472dc9816ecd50c3506fc387621fc650d6d757eedad0ea8431c74","function":"either","loop":"either.loop10","none":"an iteration that folds its item in 2 ways"},{"credits":{"none":"the contracts of the calls state no count of steps"},"family":"digest","fingerprint":"63ae2c045ebbafda3f72e1c1c0e153f83dde86f64bde7e1ee3ed91e7e4b01e63","function":"fnv","loop":"fnv.loop10","pruned":[]},{"credits":{"none":"the contracts of the calls state no count of steps"},"family":"digest","fingerprint":"65724261df34a255d61f31af05e9184b05f8baeb9d8cb7893df43172f9c037ab","function":"front","loop":"front.loop10","pruned":[]},{"fingerprint":"7e8d6a8a3503c20c93f2c324d4dc4391e2a919abe4de3fbf3933a3b5103b6fe7","function":"halves","loop":"halves.loop7","none":"a store to `p0.elem 4 ?m.10`, at no place that goes up or down with the index"},{"fingerprint":"8571fa625f70d86f1524ee2b9754cc4108ac714a09ed46e5c8ca217a50f53156","function":"into","loop":"into.loop10","none":"a store to `s.next.ptr`, which the loop computes"},{"credits":{"none":"the contracts of the calls state no count of steps"},"family":"digest","fingerprint":"346b586e68e195320add07a39844ada3754b69cc1df7b56dc2ef1c01829a6c7a","function":"pearson","loop":"pearson.loop6","pruned":[]},{"credits":{"none":"the contracts of the calls state no count of steps"},"family":"digest","fingerprint":"c02a31fde8179aee1a444b7df82476d64d8498db668cb5436444397d7d519704","function":"reversed","loop":"reversed.loop6","pruned":[]},{"credits":{"none":"the contracts of the calls state no count of steps"},"family":"digest","fingerprint":"0663e8427f57746f03f5a4aa03d2d761d98229e63d1ea0c7fb71209114886eb4","function":"sums","loop":"sums.loop13","pruned":[]},{"credits":{"none":"the contracts of the calls state no count of steps"},"family":"digest","fingerprint":"19ac6796e3a230c07c64984b0389acbe235157c7f34fef3c651a7be4a86d4080","function":"triples","loop":"triples.loop10","pruned":[]},{"fingerprint":"32115642d83775c5eb141d0f44c7bc58400a3bc146d5ce99f6372504f1f82427","function":"«until»","loop":"until.loop10","none":"an exit before the last item (`break`, `return`): the items from `next` on are not folded"}],"module":"Digest.Gen","namespace":"Digest","output":"522886391e397437f3a7eec2138f7a87b8fceb805173cb2fa1a2e3f8fc46f6c7","version":3}
import Digest.Gen
import ZigLean.Sep.Inv.Fill
import ZigLean.Sep.Core.Ghost
import ZigLean.Sep.Fsym.AutoAttr
import ZigLean.Sep.Inv.ListSeg

/-!
Generated by `air2lean-invgen` (`docs/invariant-synthesis.md`) from `Digest.Gen`: do not edit.
Untrusted: the proofs that use these definitions are checked by the kernel.
-/

set_option linter.unusedVariables false

namespace Digest
open Zig Zig Zig.FAssn

/-- The invariant of `digits.loop8`, a loop that folds `rest`, `p0` over the items that `i` passes. `s0` holds the locals at loop entry. -/
@[fsym_inv] def digits.loop8.inv (p0 : Ptr) (p1 : BitVec 64) (A1 S1 : Nat) (K1 : BlockKind) (h1 : Array Byte) (s0 s : digitsLocals) : FAssn :=
  FAssn.ex fun w1 : Array Byte =>
  ⟪w1.size = h1.size ∧
      p1.toNat ≤ p1.toNat - 1 + 1 ∧
      (s0.i.toNat < p1.toNat → p1.toNat - 1 - s0.i.toNat + 1 ≤ h1.size) ∧
      s0.i.toNat ≤ s.i.toNat ∧
      s.i.toNat ≤ p1.toNat ∧
      Folded (fun u x => shr false x (8 : BitVec (6 : Nat))) s0.i.toNat s0.rest s.i.toNat s.rest ∧
      Folded (fun u x => writeBytes x (p1.toNat - (1 : Nat) - u) (Enc.encode (trunc (8 : Nat) (foldUp (fun u x => shr false x (8 : BitVec (6 : Nat))) s0.i.toNat u s0.rest)))) s0.i.toNat h1 s.i.toNat w1⟫ ⋆
    up (regionIn p0 A1 S1 K1 1 w1) ⋆
    unmetered

/-- The exit of `digits.loop8`: the items passed are folded. -/
@[fsym_inv] def digits.loop8.post (p0 : Ptr) (p1 : BitVec 64) (A1 S1 : Nat) (K1 : BlockKind) (h1 : Array Byte) (s0 : digitsLocals) (r : digitsExit × digitsLocals) : FAssn :=
  FAssn.ex fun w1 : Array Byte =>
  ⟪r.1 = digitsExit.br7 ∧
      r.2.i.toNat = p1.toNat ∧
      w1.size = h1.size ∧
      p1.toNat ≤ p1.toNat - 1 + 1 ∧
      (s0.i.toNat < p1.toNat → p1.toNat - 1 - s0.i.toNat + 1 ≤ h1.size) ∧
      Folded (fun u x => shr false x (8 : BitVec (6 : Nat))) s0.i.toNat s0.rest p1.toNat r.2.rest ∧
      Folded (fun u x => writeBytes x (p1.toNat - (1 : Nat) - u) (Enc.encode (trunc (8 : Nat) (foldUp (fun u x => shr false x (8 : BitVec (6 : Nat))) s0.i.toNat u s0.rest)))) s0.i.toNat h1 p1.toNat w1⟫ ⋆
    up (regionIn p0 A1 S1 K1 1 w1) ⋆
    unmetered

/-- The measure of `digits.loop8`: the items left. -/
@[fsym_inv] def digits.loop8.meas (p0 : Ptr) (p1 : BitVec 64) (s : digitsLocals) : Nat :=
  p1.toNat - s.i.toNat

/-- The invariant of `fnv.loop10`, a loop that folds `p0` over the items that `local3` passes. `s0` holds the locals at loop entry. -/
@[fsym_inv] def fnv.loop10.inv (p0 : Ptr) (i7 : Slice) (i8 : BitVec 64) (h0 : BitVec 32) (v0 : List (BitVec 8)) (s0 s : fnvLocals) : FAssn :=
  FAssn.ex fun w0 : BitVec 32 =>
  ⟪i8.toNat ≤ v0.length ∧
      i8.toNat ≤ i7.len.toNat ∧
      s0.local3.toNat ≤ s.local3.toNat ∧
      s.local3.toNat ≤ i8.toNat ∧
      Folded (fun u x => mulWrap (x ^^^ BitVec.ofNat (32 : Nat) v0[u]!.toNat) (16777619 : BitVec (32 : Nat))) s0.local3.toNat h0 s.local3.toNat w0⟫ ⋆
    up (pts p0 4 w0) ⋆
    up (arr i7.ptr v0) ⋆
    unmetered

/-- The exit of `fnv.loop10`: the items passed are folded. -/
@[fsym_inv] def fnv.loop10.post (p0 : Ptr) (i7 : Slice) (i8 : BitVec 64) (h0 : BitVec 32) (v0 : List (BitVec 8)) (s0 : fnvLocals) (r : fnvExit × fnvLocals) : FAssn :=
  FAssn.ex fun w0 : BitVec 32 =>
  ⟪r.1 = fnvExit.br9 ∧
      r.2.local3.toNat = i8.toNat ∧
      i8.toNat ≤ v0.length ∧
      i8.toNat ≤ i7.len.toNat ∧
      Folded (fun u x => mulWrap (x ^^^ BitVec.ofNat (32 : Nat) v0[u]!.toNat) (16777619 : BitVec (32 : Nat))) s0.local3.toNat h0 i8.toNat w0⟫ ⋆
    up (pts p0 4 w0) ⋆
    up (arr i7.ptr v0) ⋆
    unmetered

/-- The measure of `fnv.loop10`: the items left. -/
@[fsym_inv] def fnv.loop10.meas (p0 : Ptr) (i7 : Slice) (i8 : BitVec 64) (s : fnvLocals) : Nat :=
  i8.toNat - s.local3.toNat

/-- The invariant of `front.loop10`, a loop that folds `h` over the items that `next` passes. `s0` holds the locals at loop entry. -/
@[fsym_inv] def front.loop10.inv (v0 : List (BitVec 32)) (s0 s : frontLocals) : FAssn :=
  ⟪s0.next.len.toNat ≤ v0.length ∧
      s.next.len.toNat ≤ s0.next.len.toNat ∧
      s.next.ptr.block = s0.next.ptr.block ∧
      s.next.ptr.off = s0.next.ptr.off + ((4 * (s0.next.len.toNat - s.next.len.toNat) : Nat) : Int) ∧
      Folded (fun u x => mulWrap (x ^^^ v0[u]!) (31 : BitVec (32 : Nat))) 0 s0.h (s0.next.len.toNat - s.next.len.toNat) s.h⟫ ⋆
    up (arr s0.next.ptr v0) ⋆
    unmetered

/-- The exit of `front.loop10`: the items passed are folded. -/
@[fsym_inv] def front.loop10.post (v0 : List (BitVec 32)) (s0 : frontLocals) (r : frontExit × frontLocals) : FAssn :=
  ⟪r.1 = frontExit.br9 ∧
      r.2.next.len.toNat < 1 ∧
      r.2.next.len.toNat ≤ s0.next.len.toNat ∧
      r.2.next.ptr.block = s0.next.ptr.block ∧
      r.2.next.ptr.off = s0.next.ptr.off + ((4 * (s0.next.len.toNat - r.2.next.len.toNat) : Nat) : Int) ∧
      s0.next.len.toNat ≤ v0.length ∧
      Folded (fun u x => mulWrap (x ^^^ v0[u]!) (31 : BitVec (32 : Nat))) 0 s0.h (s0.next.len.toNat - r.2.next.len.toNat) r.2.h⟫ ⋆
    up (arr s0.next.ptr v0) ⋆
    unmetered

/-- The measure of `front.loop10`: the items left. -/
@[fsym_inv] def front.loop10.meas (s : frontLocals) : Nat :=
  s.next.len.toNat

/-- The invariant of `pearson.loop6`, a loop that folds `p0` over the items that `i` passes. `s0` holds the locals at loop entry. -/
@[fsym_inv] def pearson.loop6.inv (p0 : Ptr) (p1 : Ptr) (p2 : BitVec 64) (h0 : BitVec 8) (v0 : List (BitVec 8)) (s0 s : pearsonLocals) : FAssn :=
  FAssn.ex fun w0 : BitVec 8 =>
  ⟪p2.toNat ≤ v0.length ∧
      s0.i.toNat ≤ s.i.toNat ∧
      s.i.toNat ≤ p2.toNat ∧
      Folded (fun u x => #v[(7 : BitVec (8 : Nat)), (12 : BitVec (8 : Nat)), (1 : BitVec (8 : Nat)), (9 : BitVec (8 : Nat)), (0 : BitVec (8 : Nat)), (4 : BitVec (8 : Nat)), (15 : BitVec (8 : Nat)), (2 : BitVec (8 : Nat)), (11 : BitVec (8 : Nat)), (6 : BitVec (8 : Nat)), (13 : BitVec (8 : Nat)), (8 : BitVec (8 : Nat)), (3 : BitVec (8 : Nat)), (14 : BitVec (8 : Nat)), (5 : BitVec (8 : Nat)), (10 : BitVec (8 : Nat))][((x ^^^ v0[u]!) &&& (15 : BitVec (8 : Nat))).toNat]!) s0.i.toNat h0 s.i.toNat w0⟫ ⋆
    up (pts p0 1 w0) ⋆
    up (arr p1 v0) ⋆
    unmetered

/-- The exit of `pearson.loop6`: the items passed are folded. -/
@[fsym_inv] def pearson.loop6.post (p0 : Ptr) (p1 : Ptr) (p2 : BitVec 64) (h0 : BitVec 8) (v0 : List (BitVec 8)) (s0 : pearsonLocals) (r : pearsonExit × pearsonLocals) : FAssn :=
  FAssn.ex fun w0 : BitVec 8 =>
  ⟪r.1 = pearsonExit.br5 ∧
      r.2.i.toNat = p2.toNat ∧
      p2.toNat ≤ v0.length ∧
      Folded (fun u x => #v[(7 : BitVec (8 : Nat)), (12 : BitVec (8 : Nat)), (1 : BitVec (8 : Nat)), (9 : BitVec (8 : Nat)), (0 : BitVec (8 : Nat)), (4 : BitVec (8 : Nat)), (15 : BitVec (8 : Nat)), (2 : BitVec (8 : Nat)), (11 : BitVec (8 : Nat)), (6 : BitVec (8 : Nat)), (13 : BitVec (8 : Nat)), (8 : BitVec (8 : Nat)), (3 : BitVec (8 : Nat)), (14 : BitVec (8 : Nat)), (5 : BitVec (8 : Nat)), (10 : BitVec (8 : Nat))][((x ^^^ v0[u]!) &&& (15 : BitVec (8 : Nat))).toNat]!) s0.i.toNat h0 p2.toNat w0⟫ ⋆
    up (pts p0 1 w0) ⋆
    up (arr p1 v0) ⋆
    unmetered

/-- The measure of `pearson.loop6`: the items left. -/
@[fsym_inv] def pearson.loop6.meas (p0 : Ptr) (p1 : Ptr) (p2 : BitVec 64) (s : pearsonLocals) : Nat :=
  p2.toNat - s.i.toNat

/-- The invariant of `reversed.loop6`, a loop that folds `p0` over the items that `i` passes. `s0` holds the locals at loop entry. -/
@[fsym_inv] def reversed.loop6.inv (p0 : Ptr) (p1 : Ptr) (p2 : BitVec 64) (A0 S0 : Nat) (K0 : BlockKind) (h0 : Array Byte) (v0 : List (BitVec 32)) (s0 s : reversedLocals) : FAssn :=
  FAssn.ex fun w0 : Array Byte =>
  ⟪w0.size = h0.size ∧
      p2.toNat ≤ p2.toNat - 1 + 1 ∧
      (s0.i.toNat < p2.toNat → 4 * (p2.toNat - 1 - s0.i.toNat) + 4 ≤ h0.size) ∧
      p2.toNat ≤ v0.length ∧
      s0.i.toNat ≤ s.i.toNat ∧
      s.i.toNat ≤ p2.toNat ∧
      Folded (fun u x => writeBytes x ((4 : Nat) * (p2.toNat - (1 : Nat) - u)) (Enc.encode v0[u]!)) s0.i.toNat h0 s.i.toNat w0⟫ ⋆
    up (regionIn p0 A0 S0 K0 4 w0) ⋆
    up (arr p1 v0) ⋆
    unmetered

/-- The exit of `reversed.loop6`: the items passed are folded. -/
@[fsym_inv] def reversed.loop6.post (p0 : Ptr) (p1 : Ptr) (p2 : BitVec 64) (A0 S0 : Nat) (K0 : BlockKind) (h0 : Array Byte) (v0 : List (BitVec 32)) (s0 : reversedLocals) (r : reversedExit × reversedLocals) : FAssn :=
  FAssn.ex fun w0 : Array Byte =>
  ⟪r.1 = reversedExit.br5 ∧
      r.2.i.toNat = p2.toNat ∧
      w0.size = h0.size ∧
      p2.toNat ≤ p2.toNat - 1 + 1 ∧
      (s0.i.toNat < p2.toNat → 4 * (p2.toNat - 1 - s0.i.toNat) + 4 ≤ h0.size) ∧
      p2.toNat ≤ v0.length ∧
      Folded (fun u x => writeBytes x ((4 : Nat) * (p2.toNat - (1 : Nat) - u)) (Enc.encode v0[u]!)) s0.i.toNat h0 p2.toNat w0⟫ ⋆
    up (regionIn p0 A0 S0 K0 4 w0) ⋆
    up (arr p1 v0) ⋆
    unmetered

/-- The measure of `reversed.loop6`: the items left. -/
@[fsym_inv] def reversed.loop6.meas (p0 : Ptr) (p1 : Ptr) (p2 : BitVec 64) (s : reversedLocals) : Nat :=
  p2.toNat - s.i.toNat

/-- The invariant of `sums.loop13`, a loop that folds `a`, `b` over the items that `local6` passes. `s0` holds the locals at loop entry. -/
@[fsym_inv] def sums.loop13.inv (i10 : Slice) (i11 : BitVec 64) (v0 : List (BitVec 16)) (s0 s : sumsLocals) : FAssn :=
  ⟪i11.toNat ≤ v0.length ∧
      i11.toNat ≤ i10.len.toNat ∧
      s0.local6.toNat ≤ s.local6.toNat ∧
      s.local6.toNat ≤ i11.toNat ∧
      Folded (fun u x => addWrap x (BitVec.ofNat (32 : Nat) v0[u]!.toNat)) s0.local6.toNat s0.a s.local6.toNat s.a ∧
      Folded (fun u x => addWrap x (addWrap (foldUp (fun u x => addWrap x (BitVec.ofNat (32 : Nat) v0[u]!.toNat)) s0.local6.toNat u s0.a) (BitVec.ofNat (32 : Nat) v0[u]!.toNat))) s0.local6.toNat s0.b s.local6.toNat s.b⟫ ⋆
    up (arr i10.ptr v0) ⋆
    unmetered

/-- The exit of `sums.loop13`: the items passed are folded. -/
@[fsym_inv] def sums.loop13.post (i10 : Slice) (i11 : BitVec 64) (v0 : List (BitVec 16)) (s0 : sumsLocals) (r : sumsExit × sumsLocals) : FAssn :=
  ⟪r.1 = sumsExit.br12 ∧
      r.2.local6.toNat = i11.toNat ∧
      i11.toNat ≤ v0.length ∧
      i11.toNat ≤ i10.len.toNat ∧
      Folded (fun u x => addWrap x (BitVec.ofNat (32 : Nat) v0[u]!.toNat)) s0.local6.toNat s0.a i11.toNat r.2.a ∧
      Folded (fun u x => addWrap x (addWrap (foldUp (fun u x => addWrap x (BitVec.ofNat (32 : Nat) v0[u]!.toNat)) s0.local6.toNat u s0.a) (BitVec.ofNat (32 : Nat) v0[u]!.toNat))) s0.local6.toNat s0.b i11.toNat r.2.b⟫ ⋆
    up (arr i10.ptr v0) ⋆
    unmetered

/-- The measure of `sums.loop13`: the items left. -/
@[fsym_inv] def sums.loop13.meas (i10 : Slice) (i11 : BitVec 64) (s : sumsLocals) : Nat :=
  i11.toNat - s.local6.toNat

/-- The invariant of `triples.loop10`, a loop that folds `h` over the items that `next` passes. `s0` holds the locals at loop entry. -/
@[fsym_inv] def triples.loop10.inv (v0 : List (BitVec 16)) (s0 s : triplesLocals) : FAssn :=
  ⟪s0.next.len.toNat ≤ v0.length ∧
      s.next.len.toNat ≤ s0.next.len.toNat ∧
      (s0.next.len.toNat - s.next.len.toNat) % 3 = 0 ∧
      s.next.ptr.block = s0.next.ptr.block ∧
      s.next.ptr.off = s0.next.ptr.off + ((2 * (s0.next.len.toNat - s.next.len.toNat) : Nat) : Int) ∧
      Folded (fun u x => mulWrap (addWrap (x ^^^ v0[(3 : Nat) * u]!) v0[(3 : Nat) * u + (1 : Nat)]!) v0[(3 : Nat) * u + (2 : Nat)]!) 0 s0.h ((s0.next.len.toNat - s.next.len.toNat) / 3) s.h⟫ ⋆
    up (arr s0.next.ptr v0) ⋆
    unmetered

/-- The exit of `triples.loop10`: the items passed are folded. -/
@[fsym_inv] def triples.loop10.post (v0 : List (BitVec 16)) (s0 : triplesLocals) (r : triplesExit × triplesLocals) : FAssn :=
  ⟪r.1 = triplesExit.br9 ∧
      r.2.next.len.toNat < 3 ∧
      r.2.next.len.toNat ≤ s0.next.len.toNat ∧
      (s0.next.len.toNat - r.2.next.len.toNat) % 3 = 0 ∧
      r.2.next.ptr.block = s0.next.ptr.block ∧
      r.2.next.ptr.off = s0.next.ptr.off + ((2 * (s0.next.len.toNat - r.2.next.len.toNat) : Nat) : Int) ∧
      s0.next.len.toNat ≤ v0.length ∧
      Folded (fun u x => mulWrap (addWrap (x ^^^ v0[(3 : Nat) * u]!) v0[(3 : Nat) * u + (1 : Nat)]!) v0[(3 : Nat) * u + (2 : Nat)]!) 0 s0.h ((s0.next.len.toNat - r.2.next.len.toNat) / 3) r.2.h⟫ ⋆
    up (arr s0.next.ptr v0) ⋆
    unmetered

/-- The measure of `triples.loop10`: the items left. -/
@[fsym_inv] def triples.loop10.meas (s : triplesLocals) : Nat :=
  s.next.len.toNat

end Digest
