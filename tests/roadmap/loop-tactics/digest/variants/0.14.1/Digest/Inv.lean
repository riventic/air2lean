-- air2lean-invgen: {"generator":{"lean":"4.34.0","modules":[["Air2Lean.InvGen","b06c3d5b71bef7b4c0f552f56823b9fce337959d56d7bfd56a3717212ffe4c7f"],["Air2Lean.InvGenBranch","d112dd8efbc64a6d0e1e25aabcff21245a651a031e92df753fec399a988bdd7f"],["Air2Lean.InvGenCalls","f19cf8d89727aff8052c11015bcf130ff2945a15071861d30c2cab00fadfded9"],["Air2Lean.InvGenConsume","9020c25450f0d7b40d1df5029457496c11237016d2263aeca15b6c3b382a09be"],["Air2Lean.InvGenContents","448ba748169bb86afb54b1ad5355045066e0d1e7b5caf5b366eff7d8f2895a68"],["Air2Lean.InvGenCount","33ccfbce3741b5a69001a87a3606f4d81d6ad2f5517fd3a95a966a35bfac3c20"],["Air2Lean.InvGenCountProtocol","31686dbae7f2574026b115022efeebb1a33313b8337804ef748810683f1e6d7b"],["Air2Lean.InvGenDigest","96b117bde5e31649cddd55a1231a07225b7080bf4f6859d29432f184129e311d"],["Air2Lean.InvGenFollow","9a735076460f6e4f75d47a4070229abb415f8d0f027ea80080676c410f97dbda"],["Air2Lean.InvGenHeap","030e78236978c2d5f7ee3845a6749fe1a5bcf143fb52e410f0000ae4055289f7"],["Air2Lean.InvGenIndexed","b3d01d1f24c985d26a358cc228b1703c216ac7d94b8bb702a6fdf7705fb8af8b"],["Air2Lean.InvGenKeep","5f700d2b948c5a26403d33893585e5295e63c0cc127986e521a659393a8a9f72"],["Air2Lean.InvGenMain","67f90f89e591b5e4a6c457785450e568f3a923408e8d82b36ed49dd67768bc92"],["Air2Lean.InvGenOffer","2f0cc2afa5eacb1be68ea92c8d154bea4f80aeba8819c43c9469d122a38c2ce5"],["Air2Lean.InvGenProtocol","ed88fd5e4c036d33a75c6b9e341847513d077f13c9d6dce99f6857292691e078"],["Air2Lean.InvGenRetry","c6790d7e6de46d842c2b503eb458d2de2f8c4e02c6c40eea82170e6ee50315ed"],["Air2Lean.InvGenState","f8d28c56ab62ff5da1eb5ecf29ababce95994260cbf98de12d4d3f24aeced846"],["Air2Lean.InvGenSwap","2693bdc6f52d10172b6aa17a4bb5364e5087bd1205f8d8308d6d80033cecac5b"],["Air2Lean.InvGenSwept","0bf02c342b7e9dfef30c83d3dd9bef09ebfa51cdac141451f766f03b85b18433"],["Air2Lean.InvGenSwitch","9e624e62b2a0e9c0aee2fc9c143c53e1e730be823e40e3629bba4cede1d97e9a"],["Air2Lean.InvGenValue","75c6ffa4cdc0dc5825e4afd5ec72d04d7662725a396503283a77ec1f9f4291c4"],["Air2Lean.InvGenWait","1db6d200bf88be0bbfd6dce45f8bf2b6f97099deb9d1fda8225308bdc8868900"],["Air2Lean.Names","ff001de88890760c80567d0faf573fc992039986507cc2e6eba9c2490f11bf61"],["Air2Lean.Revision","0abdb80bf11b8b7e1b0820755e2015f43cce91c00db65dd085b2a8afa6e65f8c"]],"revision":"a32b64d43eac7fbf6e2f75356e6025f8de7dd06fdfa1eaf83bb12e020a4cd9ab"},"inputs":[["tests/roadmap/loop-tactics/digest/variants/0.14.1/Digest/Gen.lean","eefc1eb90a137205e362ad96aa139ccdd17efa644890cf4d3ef1e93410a7fc84"]],"loops":[{"fingerprint":"7f781b9cdccd6a333c15ff6cf06f22e2e3fddb3784696023f98722de067ac013","function":"crossed","loop":"crossed.loop12","none":"`a`, `b` are computed from each other"},{"credits":{"none":"the contracts of the calls state no count of steps"},"family":"digest","fingerprint":"fe9c5fa8294d7020e21c5a445add3e8a3ee2f8eae2bf6e221e52d5e85fe898c1","function":"digits","loop":"digits.loop8","pruned":[]},{"fingerprint":"435e8baaf791275f496b5139ad9d774a6f492cc95fcdda08e6f0c1acbc80a6e7","function":"either","loop":"either.loop9","none":"an iteration that folds its item in 2 ways"},{"credits":{"none":"the contracts of the calls state no count of steps"},"family":"digest","fingerprint":"ba6a9410630ed7a958c184508d238097463332b0d0bab2dc4fe6d23eab47e561","function":"fnv","loop":"fnv.loop9","pruned":[]},{"credits":{"none":"the contracts of the calls state no count of steps"},"family":"digest","fingerprint":"d8628a98728b0ab6a17ee49dfdd59cba8f8edfba33252d9e65fe9e3275902a5a","function":"front","loop":"front.loop9","pruned":[]},{"fingerprint":"92854c46cd554dde6d7e95350f1d44291e9250f145d7b6674f715db86ea9bd05","function":"halves","loop":"halves.loop7","none":"a store to `p0.elem 4 ?m.10`, at no place that goes up or down with the index"},{"fingerprint":"157ef657c62da0ae0a3b8db5d1c88a7e91dcfb3aa12d22a0af451061bd3ab024","function":"into","loop":"into.loop9","none":"a store to `s.next.ptr`, which the loop computes"},{"credits":{"none":"the contracts of the calls state no count of steps"},"family":"digest","fingerprint":"f6f67fa76642de8801b46209a7fe9864af6c11e631429bdf6e1e2d79b7ce6e54","function":"pearson","loop":"pearson.loop6","pruned":[]},{"credits":{"none":"the contracts of the calls state no count of steps"},"family":"digest","fingerprint":"4a71aa39a22cfc570641a3475d13a420f26d17dec81721ae43e3830c842754ac","function":"reversed","loop":"reversed.loop6","pruned":[]},{"credits":{"none":"the contracts of the calls state no count of steps"},"family":"digest","fingerprint":"1408361b008eda777c3b2e6ff73fa979dd7445f93f062c09db0458b83f92e7a1","function":"sums","loop":"sums.loop12","pruned":[]},{"credits":{"none":"the contracts of the calls state no count of steps"},"family":"digest","fingerprint":"77ce819aea65807de909d54771a25593c98ab3eb9f0ab9ffc829072aebc3515a","function":"triples","loop":"triples.loop9","pruned":[]},{"fingerprint":"b43a322ab1f5a1555bad3af54593963c7532c8a9bcca88f58c619ab0f00cf78b","function":"«until»","loop":"until.loop9","none":"an exit before the last item (`break`, `return`): the items from `next` on are not folded"}],"module":"Digest.Gen","namespace":"Digest","output":"fbb0df197520c8810763371f1a0b99b1ff1e3b065a550efb813f9f16892ffccd","version":3}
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

/-- The invariant of `fnv.loop9`, a loop that folds `p0` over the items that `local3` passes. `s0` holds the locals at loop entry. -/
@[fsym_inv] def fnv.loop9.inv (p0 : Ptr) (i6 : Slice) (i7 : BitVec 64) (h0 : BitVec 32) (v0 : List (BitVec 8)) (s0 s : fnvLocals) : FAssn :=
  FAssn.ex fun w0 : BitVec 32 =>
  ⟪i7.toNat ≤ v0.length ∧
      i7.toNat ≤ i6.len.toNat ∧
      s0.local3.toNat ≤ s.local3.toNat ∧
      s.local3.toNat ≤ i7.toNat ∧
      Folded (fun u x => mulWrap (x ^^^ BitVec.ofNat (32 : Nat) v0[u]!.toNat) (16777619 : BitVec (32 : Nat))) s0.local3.toNat h0 s.local3.toNat w0⟫ ⋆
    up (pts p0 4 w0) ⋆
    up (arr i6.ptr v0) ⋆
    unmetered

/-- The exit of `fnv.loop9`: the items passed are folded. -/
@[fsym_inv] def fnv.loop9.post (p0 : Ptr) (i6 : Slice) (i7 : BitVec 64) (h0 : BitVec 32) (v0 : List (BitVec 8)) (s0 : fnvLocals) (r : fnvExit × fnvLocals) : FAssn :=
  FAssn.ex fun w0 : BitVec 32 =>
  ⟪r.1 = fnvExit.br8 ∧
      r.2.local3.toNat = i7.toNat ∧
      i7.toNat ≤ v0.length ∧
      i7.toNat ≤ i6.len.toNat ∧
      Folded (fun u x => mulWrap (x ^^^ BitVec.ofNat (32 : Nat) v0[u]!.toNat) (16777619 : BitVec (32 : Nat))) s0.local3.toNat h0 i7.toNat w0⟫ ⋆
    up (pts p0 4 w0) ⋆
    up (arr i6.ptr v0) ⋆
    unmetered

/-- The measure of `fnv.loop9`: the items left. -/
@[fsym_inv] def fnv.loop9.meas (p0 : Ptr) (i6 : Slice) (i7 : BitVec 64) (s : fnvLocals) : Nat :=
  i7.toNat - s.local3.toNat

/-- The invariant of `front.loop9`, a loop that folds `h` over the items that `next` passes. `s0` holds the locals at loop entry. -/
@[fsym_inv] def front.loop9.inv (v0 : List (BitVec 32)) (s0 s : frontLocals) : FAssn :=
  ⟪s0.next.len.toNat ≤ v0.length ∧
      s.next.len.toNat ≤ s0.next.len.toNat ∧
      s.next.ptr.block = s0.next.ptr.block ∧
      s.next.ptr.off = s0.next.ptr.off + ((4 * (s0.next.len.toNat - s.next.len.toNat) : Nat) : Int) ∧
      Folded (fun u x => mulWrap (x ^^^ v0[u]!) (31 : BitVec (32 : Nat))) 0 s0.h (s0.next.len.toNat - s.next.len.toNat) s.h⟫ ⋆
    up (arr s0.next.ptr v0) ⋆
    unmetered

/-- The exit of `front.loop9`: the items passed are folded. -/
@[fsym_inv] def front.loop9.post (v0 : List (BitVec 32)) (s0 : frontLocals) (r : frontExit × frontLocals) : FAssn :=
  ⟪r.1 = frontExit.br8 ∧
      r.2.next.len.toNat < 1 ∧
      r.2.next.len.toNat ≤ s0.next.len.toNat ∧
      r.2.next.ptr.block = s0.next.ptr.block ∧
      r.2.next.ptr.off = s0.next.ptr.off + ((4 * (s0.next.len.toNat - r.2.next.len.toNat) : Nat) : Int) ∧
      s0.next.len.toNat ≤ v0.length ∧
      Folded (fun u x => mulWrap (x ^^^ v0[u]!) (31 : BitVec (32 : Nat))) 0 s0.h (s0.next.len.toNat - r.2.next.len.toNat) r.2.h⟫ ⋆
    up (arr s0.next.ptr v0) ⋆
    unmetered

/-- The measure of `front.loop9`: the items left. -/
@[fsym_inv] def front.loop9.meas (s : frontLocals) : Nat :=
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

/-- The invariant of `sums.loop12`, a loop that folds `a`, `b` over the items that `local6` passes. `s0` holds the locals at loop entry. -/
@[fsym_inv] def sums.loop12.inv (i9 : Slice) (i10 : BitVec 64) (v0 : List (BitVec 16)) (s0 s : sumsLocals) : FAssn :=
  ⟪i10.toNat ≤ v0.length ∧
      i10.toNat ≤ i9.len.toNat ∧
      s0.local6.toNat ≤ s.local6.toNat ∧
      s.local6.toNat ≤ i10.toNat ∧
      Folded (fun u x => addWrap x (BitVec.ofNat (32 : Nat) v0[u]!.toNat)) s0.local6.toNat s0.a s.local6.toNat s.a ∧
      Folded (fun u x => addWrap x (addWrap (foldUp (fun u x => addWrap x (BitVec.ofNat (32 : Nat) v0[u]!.toNat)) s0.local6.toNat u s0.a) (BitVec.ofNat (32 : Nat) v0[u]!.toNat))) s0.local6.toNat s0.b s.local6.toNat s.b⟫ ⋆
    up (arr i9.ptr v0) ⋆
    unmetered

/-- The exit of `sums.loop12`: the items passed are folded. -/
@[fsym_inv] def sums.loop12.post (i9 : Slice) (i10 : BitVec 64) (v0 : List (BitVec 16)) (s0 : sumsLocals) (r : sumsExit × sumsLocals) : FAssn :=
  ⟪r.1 = sumsExit.br11 ∧
      r.2.local6.toNat = i10.toNat ∧
      i10.toNat ≤ v0.length ∧
      i10.toNat ≤ i9.len.toNat ∧
      Folded (fun u x => addWrap x (BitVec.ofNat (32 : Nat) v0[u]!.toNat)) s0.local6.toNat s0.a i10.toNat r.2.a ∧
      Folded (fun u x => addWrap x (addWrap (foldUp (fun u x => addWrap x (BitVec.ofNat (32 : Nat) v0[u]!.toNat)) s0.local6.toNat u s0.a) (BitVec.ofNat (32 : Nat) v0[u]!.toNat))) s0.local6.toNat s0.b i10.toNat r.2.b⟫ ⋆
    up (arr i9.ptr v0) ⋆
    unmetered

/-- The measure of `sums.loop12`: the items left. -/
@[fsym_inv] def sums.loop12.meas (i9 : Slice) (i10 : BitVec 64) (s : sumsLocals) : Nat :=
  i10.toNat - s.local6.toNat

/-- The invariant of `triples.loop9`, a loop that folds `h` over the items that `next` passes. `s0` holds the locals at loop entry. -/
@[fsym_inv] def triples.loop9.inv (v0 : List (BitVec 16)) (s0 s : triplesLocals) : FAssn :=
  ⟪s0.next.len.toNat ≤ v0.length ∧
      s.next.len.toNat ≤ s0.next.len.toNat ∧
      (s0.next.len.toNat - s.next.len.toNat) % 3 = 0 ∧
      s.next.ptr.block = s0.next.ptr.block ∧
      s.next.ptr.off = s0.next.ptr.off + ((2 * (s0.next.len.toNat - s.next.len.toNat) : Nat) : Int) ∧
      Folded (fun u x => mulWrap (addWrap (x ^^^ v0[(3 : Nat) * u]!) v0[(3 : Nat) * u + (1 : Nat)]!) v0[(3 : Nat) * u + (2 : Nat)]!) 0 s0.h ((s0.next.len.toNat - s.next.len.toNat) / 3) s.h⟫ ⋆
    up (arr s0.next.ptr v0) ⋆
    unmetered

/-- The exit of `triples.loop9`: the items passed are folded. -/
@[fsym_inv] def triples.loop9.post (v0 : List (BitVec 16)) (s0 : triplesLocals) (r : triplesExit × triplesLocals) : FAssn :=
  ⟪r.1 = triplesExit.br8 ∧
      r.2.next.len.toNat < 3 ∧
      r.2.next.len.toNat ≤ s0.next.len.toNat ∧
      (s0.next.len.toNat - r.2.next.len.toNat) % 3 = 0 ∧
      r.2.next.ptr.block = s0.next.ptr.block ∧
      r.2.next.ptr.off = s0.next.ptr.off + ((2 * (s0.next.len.toNat - r.2.next.len.toNat) : Nat) : Int) ∧
      s0.next.len.toNat ≤ v0.length ∧
      Folded (fun u x => mulWrap (addWrap (x ^^^ v0[(3 : Nat) * u]!) v0[(3 : Nat) * u + (1 : Nat)]!) v0[(3 : Nat) * u + (2 : Nat)]!) 0 s0.h ((s0.next.len.toNat - r.2.next.len.toNat) / 3) r.2.h⟫ ⋆
    up (arr s0.next.ptr v0) ⋆
    unmetered

/-- The measure of `triples.loop9`: the items left. -/
@[fsym_inv] def triples.loop9.meas (s : triplesLocals) : Nat :=
  s.next.len.toNat

end Digest
