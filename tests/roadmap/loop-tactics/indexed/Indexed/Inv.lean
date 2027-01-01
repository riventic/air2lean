-- air2lean-invgen: {"generator":{"lean":"4.34.0","modules":[["Air2Lean.InvGen","b06c3d5b71bef7b4c0f552f56823b9fce337959d56d7bfd56a3717212ffe4c7f"],["Air2Lean.InvGenBranch","d112dd8efbc64a6d0e1e25aabcff21245a651a031e92df753fec399a988bdd7f"],["Air2Lean.InvGenCalls","f19cf8d89727aff8052c11015bcf130ff2945a15071861d30c2cab00fadfded9"],["Air2Lean.InvGenConsume","9020c25450f0d7b40d1df5029457496c11237016d2263aeca15b6c3b382a09be"],["Air2Lean.InvGenContents","448ba748169bb86afb54b1ad5355045066e0d1e7b5caf5b366eff7d8f2895a68"],["Air2Lean.InvGenCount","33ccfbce3741b5a69001a87a3606f4d81d6ad2f5517fd3a95a966a35bfac3c20"],["Air2Lean.InvGenCountProtocol","31686dbae7f2574026b115022efeebb1a33313b8337804ef748810683f1e6d7b"],["Air2Lean.InvGenDigest","96b117bde5e31649cddd55a1231a07225b7080bf4f6859d29432f184129e311d"],["Air2Lean.InvGenFollow","9a735076460f6e4f75d47a4070229abb415f8d0f027ea80080676c410f97dbda"],["Air2Lean.InvGenHeap","030e78236978c2d5f7ee3845a6749fe1a5bcf143fb52e410f0000ae4055289f7"],["Air2Lean.InvGenIndexed","b3d01d1f24c985d26a358cc228b1703c216ac7d94b8bb702a6fdf7705fb8af8b"],["Air2Lean.InvGenKeep","5f700d2b948c5a26403d33893585e5295e63c0cc127986e521a659393a8a9f72"],["Air2Lean.InvGenMain","67f90f89e591b5e4a6c457785450e568f3a923408e8d82b36ed49dd67768bc92"],["Air2Lean.InvGenOffer","2f0cc2afa5eacb1be68ea92c8d154bea4f80aeba8819c43c9469d122a38c2ce5"],["Air2Lean.InvGenProtocol","ed88fd5e4c036d33a75c6b9e341847513d077f13c9d6dce99f6857292691e078"],["Air2Lean.InvGenRetry","c6790d7e6de46d842c2b503eb458d2de2f8c4e02c6c40eea82170e6ee50315ed"],["Air2Lean.InvGenState","f8d28c56ab62ff5da1eb5ecf29ababce95994260cbf98de12d4d3f24aeced846"],["Air2Lean.InvGenSwap","2693bdc6f52d10172b6aa17a4bb5364e5087bd1205f8d8308d6d80033cecac5b"],["Air2Lean.InvGenSwept","0bf02c342b7e9dfef30c83d3dd9bef09ebfa51cdac141451f766f03b85b18433"],["Air2Lean.InvGenSwitch","9e624e62b2a0e9c0aee2fc9c143c53e1e730be823e40e3629bba4cede1d97e9a"],["Air2Lean.InvGenValue","75c6ffa4cdc0dc5825e4afd5ec72d04d7662725a396503283a77ec1f9f4291c4"],["Air2Lean.InvGenWait","1db6d200bf88be0bbfd6dce45f8bf2b6f97099deb9d1fda8225308bdc8868900"],["Air2Lean.Names","ff001de88890760c80567d0faf573fc992039986507cc2e6eba9c2490f11bf61"],["Air2Lean.Revision","0abdb80bf11b8b7e1b0820755e2015f43cce91c00db65dd085b2a8afa6e65f8c"]],"revision":"a32b64d43eac7fbf6e2f75356e6025f8de7dd06fdfa1eaf83bb12e020a4cd9ab"},"inputs":[["tests/roadmap/loop-tactics/indexed/Indexed/Gen.lean","8ddee1af6b3188fe3013f4393c7000b8f41a2c7eac6dbe94e2133587952cad8c"]],"loops":[{"credits":{"none":"the contracts of the calls state no count of steps"},"family":"indexed","fingerprint":"b9d45eae597915f9f655ed1e62ef85721c7300105895ac803479fefb64a893c5","function":"addBlock","loop":"addBlock.loop5","pruned":[]},{"credits":{"none":"the contracts of the calls state no count of steps"},"family":"indexed","fingerprint":"5d84c76aa6d60d6f7bfa583758be40b9aaba34c2f16a3eda23addff5f1007541","function":"addInto","loop":"addInto.loop20","pruned":[]},{"credits":{"none":"the contracts of the calls state no count of steps"},"family":"indexed","fingerprint":"7cf9b1ac8bdea2a884f18295bc6a4023fd16d92a3bb34d283a57a180dc8ae5db","function":"chunks","loop":"chunks.loop5","pruned":[]},{"credits":{"none":"the contracts of the calls state no count of steps"},"family":"indexed","fingerprint":"5b4cf53c8d4151c7d08fd119bc5acb0edabedf6ed0c789695114afd578beb322","function":"fib","loop":"fib.loop5","pruned":[]},{"credits":{"none":"the contracts of the calls state no count of steps"},"family":"digest","fingerprint":"2b678dfe77dee2f698ad1fcf91c74270f4f0f3b6ac9796ba4a44bf12cee2053c","function":"powers","loop":"powers.loop11","pruned":[]},{"fingerprint":"c04857114e5c4013383de5af3abcfa13db7330379929216202f531bba723e72e","function":"shifted","loop":"shifted.loop5","none":"an item of `p0` read at `s.i ^^^ 1`, which is not known to be below the index `i`"},{"credits":{"none":"the contracts of the calls state no count of steps"},"family":"indexed","fingerprint":"ace3ef4e9f0888aac8d6c08fba1b8b502dba2cedb6e5958d96755acdbdb00252","function":"sums","loop":"sums.loop6","pruned":[]},{"credits":{"none":"the contracts of the calls state no count of steps"},"family":"indexed","fingerprint":"167ca0165bdce170200d7adf09c42ff606b989fb560d1845438c9f6075289f0d","function":"triples","loop":"triples.loop9","pruned":[]},{"fingerprint":"044bf302f80b93d7adc6b46e4739f66f83b494878cc44bc7ac9b75b62bf68bbd","function":"twice","loop":"twice.loop5","none":"two stores to `p0` in an iteration"},{"fingerprint":"965aa02fd4c813e216788ec6942fb5ddea90898bb9370e44d90f6bebeb0cdf54","function":"upTo","loop":"upTo.loop20","none":"an exit before the last item (`break`, `return`): the items from the index `local3` on are not written"}],"module":"Indexed.Gen","namespace":"Indexed","output":"bcce626dfb942dea788c4cf5da33b1ecc82373c47362a50ee3eb4da0fcb8979a","version":3}
import Indexed.Gen
import ZigLean.Sep.Inv.Fill
import ZigLean.Sep.Core.Ghost
import ZigLean.Sep.Fsym.AutoAttr
import ZigLean.Sep.Inv.ListSeg

/-!
Generated by `air2lean-invgen` (`docs/invariant-synthesis.md`) from `Indexed.Gen`: do not edit.
Untrusted: the proofs that use these definitions are checked by the kernel.
-/

set_option linter.unusedVariables false

namespace Indexed
open Zig Zig Zig.FAssn

/-- The invariant of `addBlock.loop5`, a loop that writes item `local2` of `p0`. `s0` holds the locals at loop entry. -/
@[fsym_inv] def addBlock.loop5.inv (p0 : Ptr) (p1 : Ptr) (a0 : Nat) (h0 : Vector (BitVec 32) 8) (b0 : Nat) (v0 : Vector (BitVec 32) 8) (s0 s : addBlockLocals) : FAssn :=
  FAssn.ex fun w0 : Vector (BitVec 32) 8 =>
  ⟪4 ∣ a0 ∧
      4 ∣ b0 ∧
      s0.local2.toNat ≤ s.local2.toNat ∧
      s.local2.toNat ≤ 8 ∧
      Folded (fun u y => y.setIfInBounds u (addWrap y[u]! v0[u]!)) s0.local2.toNat h0 s.local2.toNat w0⟫ ⋆
    up (pts p0 a0 w0) ⋆
    up (pts p1 b0 v0) ⋆
    unmetered

/-- The exit of `addBlock.loop5`: every item written. -/
@[fsym_inv] def addBlock.loop5.post (p0 : Ptr) (p1 : Ptr) (a0 : Nat) (h0 : Vector (BitVec 32) 8) (b0 : Nat) (v0 : Vector (BitVec 32) 8) (s0 : addBlockLocals) (r : addBlockExit × addBlockLocals) : FAssn :=
  FAssn.ex fun w0 : Vector (BitVec 32) 8 =>
  ⟪r.1 = addBlockExit.br4 ∧
      r.2.local2.toNat = 8 ∧
      4 ∣ a0 ∧
      4 ∣ b0 ∧
      Folded (fun u y => y.setIfInBounds u (addWrap y[u]! v0[u]!)) s0.local2.toNat h0 8 w0⟫ ⋆
    up (pts p0 a0 w0) ⋆
    up (pts p1 b0 v0) ⋆
    unmetered

/-- The measure of `addBlock.loop5`: the items left. -/
@[fsym_inv] def addBlock.loop5.meas (p0 : Ptr) (p1 : Ptr) (s : addBlockLocals) : Nat :=
  8 - s.local2.toNat

/-- The invariant of `addInto.loop20`, a loop that writes item `local3` of `i7.ptr`. `s0` holds the locals at loop entry. -/
@[fsym_inv] def addInto.loop20.inv (i7 : Slice) (i10 : Slice) (i11 : BitVec 64) (h0 : List (BitVec 16)) (v0 : List (BitVec 16)) (s0 s : addIntoLocals) : FAssn :=
  FAssn.ex fun w0 : List (BitVec 16) =>
  ⟪i11.toNat ≤ h0.length ∧
      w0.length = h0.length ∧
      i11.toNat ≤ v0.length ∧
      i11.toNat ≤ i7.len.toNat ∧
      i11.toNat ≤ i10.len.toNat ∧
      s0.local3.toNat ≤ s.local3.toNat ∧
      s.local3.toNat ≤ i11.toNat ∧
      Folded (fun u y => y.set u (addWrap y[u]! v0[u]!)) s0.local3.toNat h0 s.local3.toNat w0⟫ ⋆
    up (arr i7.ptr w0) ⋆
    up (arr i10.ptr v0) ⋆
    unmetered

/-- The exit of `addInto.loop20`: every item written. -/
@[fsym_inv] def addInto.loop20.post (i7 : Slice) (i10 : Slice) (i11 : BitVec 64) (h0 : List (BitVec 16)) (v0 : List (BitVec 16)) (s0 : addIntoLocals) (r : addIntoExit × addIntoLocals) : FAssn :=
  FAssn.ex fun w0 : List (BitVec 16) =>
  ⟪r.1 = addIntoExit.br19 ∧
      r.2.local3.toNat = i11.toNat ∧
      i11.toNat ≤ h0.length ∧
      w0.length = h0.length ∧
      i11.toNat ≤ v0.length ∧
      i11.toNat ≤ i7.len.toNat ∧
      i11.toNat ≤ i10.len.toNat ∧
      Folded (fun u y => y.set u (addWrap y[u]! v0[u]!)) s0.local3.toNat h0 i11.toNat w0⟫ ⋆
    up (arr i7.ptr w0) ⋆
    up (arr i10.ptr v0) ⋆
    unmetered

/-- The measure of `addInto.loop20`: the items left. -/
@[fsym_inv] def addInto.loop20.meas (i7 : Slice) (i10 : Slice) (i11 : BitVec 64) (s : addIntoLocals) : Nat :=
  i11.toNat - s.local3.toNat

/-- The invariant of `chunks.loop5`, a loop that writes item `local2` of `p0`. `s0` holds the locals at loop entry. -/
@[fsym_inv] def chunks.loop5.inv (p0 : Ptr) (p1 : Ptr) (A0 S0 : Nat) (K0 : BlockKind) (h0 : Array Byte) (v0 : List (BitVec 8)) (s0 s : chunksLocals) : FAssn :=
  FAssn.ex fun w0 : Array Byte =>
  ⟪4 * 8 ≤ h0.size ∧
      w0.size = h0.size ∧
      4 * 8 ≤ v0.length ∧
      s0.local2.toNat ≤ s.local2.toNat ∧
      s.local2.toNat ≤ 8 ∧
      FirstItems (fillUp (T := Vector (BitVec 8) 4) (fun u f => vectorFrom v0 ((4 : Nat) * u) (4 : Nat)) s0.local2.toNat s.local2.toNat (itemAt (Vector (BitVec 8) 4) h0)) w0 s.local2.toNat⟫ ⋆
    up (regionIn p0 A0 S0 K0 1 w0) ⋆
    up (arr p1 v0) ⋆
    unmetered

/-- The exit of `chunks.loop5`: every item written. -/
@[fsym_inv] def chunks.loop5.post (p0 : Ptr) (p1 : Ptr) (A0 S0 : Nat) (K0 : BlockKind) (h0 : Array Byte) (v0 : List (BitVec 8)) (s0 : chunksLocals) (r : chunksExit × chunksLocals) : FAssn :=
  FAssn.ex fun w0 : Array Byte =>
  ⟪r.1 = chunksExit.br4 ∧
      r.2.local2.toNat = 8 ∧
      4 * 8 ≤ h0.size ∧
      w0.size = h0.size ∧
      4 * 8 ≤ v0.length ∧
      FirstItems (fillUp (T := Vector (BitVec 8) 4) (fun u f => vectorFrom v0 ((4 : Nat) * u) (4 : Nat)) s0.local2.toNat 8 (itemAt (Vector (BitVec 8) 4) h0)) w0 8⟫ ⋆
    up (regionIn p0 A0 S0 K0 1 w0) ⋆
    up (arr p1 v0) ⋆
    unmetered

/-- The measure of `chunks.loop5`: the items left. -/
@[fsym_inv] def chunks.loop5.meas (p0 : Ptr) (p1 : Ptr) (s : chunksLocals) : Nat :=
  8 - s.local2.toNat

/-- The invariant of `fib.loop5`, a loop that writes item `i` of `p0`. `s0` holds the locals at loop entry. -/
@[fsym_inv] def fib.loop5.inv (p0 : Ptr) (p1 : BitVec 64) (A0 S0 : Nat) (K0 : BlockKind) (h0 : Array Byte) (s0 s : fibLocals) : FAssn :=
  FAssn.ex fun w0 : Array Byte =>
  ⟪8 * p1.toNat ≤ h0.size ∧
      w0.size = h0.size ∧
      2 ≤ s0.i.toNat ∧
      s0.i.toNat ≤ s.i.toNat ∧
      s.i.toNat ≤ p1.toNat ∧
      FirstItems (fillUp (T := BitVec 64) (fun u f => addWrap (f (u - (1 : Nat))) (f (u - (2 : Nat)))) s0.i.toNat s.i.toNat (itemAt (BitVec 64) h0)) w0 s.i.toNat⟫ ⋆
    up (regionIn p0 A0 S0 K0 8 w0) ⋆
    unmetered

/-- The exit of `fib.loop5`: every item written. -/
@[fsym_inv] def fib.loop5.post (p0 : Ptr) (p1 : BitVec 64) (A0 S0 : Nat) (K0 : BlockKind) (h0 : Array Byte) (s0 : fibLocals) (r : fibExit × fibLocals) : FAssn :=
  FAssn.ex fun w0 : Array Byte =>
  ⟪r.1 = fibExit.br4 ∧
      r.2.i.toNat = p1.toNat ∧
      8 * p1.toNat ≤ h0.size ∧
      w0.size = h0.size ∧
      2 ≤ s0.i.toNat ∧
      FirstItems (fillUp (T := BitVec 64) (fun u f => addWrap (f (u - (1 : Nat))) (f (u - (2 : Nat)))) s0.i.toNat p1.toNat (itemAt (BitVec 64) h0)) w0 p1.toNat⟫ ⋆
    up (regionIn p0 A0 S0 K0 8 w0) ⋆
    unmetered

/-- The measure of `fib.loop5`: the items left. -/
@[fsym_inv] def fib.loop5.meas (p0 : Ptr) (p1 : BitVec 64) (s : fibLocals) : Nat :=
  p1.toNat - s.i.toNat

/-- The invariant of `powers.loop11`, a loop that folds `p`, `i8.ptr` over the items that `local4` passes. `s0` holds the locals at loop entry. -/
@[fsym_inv] def powers.loop11.inv (i8 : Slice) (i9 : BitVec 64) (A1 S1 : Nat) (K1 : BlockKind) (h1 : Array Byte) (s0 s : powersLocals) : FAssn :=
  FAssn.ex fun w1 : Array Byte =>
  ⟪w1.size = h1.size ∧
      4 * i9.toNat ≤ h1.size ∧
      i9.toNat ≤ i8.len.toNat ∧
      s0.local4.toNat ≤ s.local4.toNat ∧
      s.local4.toNat ≤ i9.toNat ∧
      Folded (fun u x => mulWrap x (3 : BitVec (32 : Nat))) s0.local4.toNat s0.p s.local4.toNat s.p ∧
      Folded (fun u x => writeBytes x ((4 : Nat) * u) (Enc.encode (foldUp (fun u x => mulWrap x (3 : BitVec (32 : Nat))) s0.local4.toNat u s0.p))) s0.local4.toNat h1 s.local4.toNat w1⟫ ⋆
    up (regionIn i8.ptr A1 S1 K1 4 w1) ⋆
    unmetered

/-- The exit of `powers.loop11`: the items passed are folded. -/
@[fsym_inv] def powers.loop11.post (i8 : Slice) (i9 : BitVec 64) (A1 S1 : Nat) (K1 : BlockKind) (h1 : Array Byte) (s0 : powersLocals) (r : powersExit × powersLocals) : FAssn :=
  FAssn.ex fun w1 : Array Byte =>
  ⟪r.1 = powersExit.br10 ∧
      r.2.local4.toNat = i9.toNat ∧
      w1.size = h1.size ∧
      4 * i9.toNat ≤ h1.size ∧
      i9.toNat ≤ i8.len.toNat ∧
      Folded (fun u x => mulWrap x (3 : BitVec (32 : Nat))) s0.local4.toNat s0.p i9.toNat r.2.p ∧
      Folded (fun u x => writeBytes x ((4 : Nat) * u) (Enc.encode (foldUp (fun u x => mulWrap x (3 : BitVec (32 : Nat))) s0.local4.toNat u s0.p))) s0.local4.toNat h1 i9.toNat w1⟫ ⋆
    up (regionIn i8.ptr A1 S1 K1 4 w1) ⋆
    unmetered

/-- The measure of `powers.loop11`: the items left. -/
@[fsym_inv] def powers.loop11.meas (i8 : Slice) (i9 : BitVec 64) (s : powersLocals) : Nat :=
  i9.toNat - s.local4.toNat

/-- The invariant of `sums.loop6`, a loop that writes item `i` of `p0`. `s0` holds the locals at loop entry. -/
@[fsym_inv] def sums.loop6.inv (p0 : Ptr) (p1 : Ptr) (p2 : BitVec 64) (A0 S0 : Nat) (K0 : BlockKind) (h0 : Array Byte) (v0 : List (BitVec 16)) (s0 s : sumsLocals) : FAssn :=
  FAssn.ex fun w0 : Array Byte =>
  ⟪2 * p2.toNat ≤ h0.size ∧
      w0.size = h0.size ∧
      p2.toNat ≤ v0.length ∧
      1 ≤ s0.i.toNat ∧
      s0.i.toNat ≤ s.i.toNat ∧
      s.i.toNat ≤ p2.toNat ∧
      FirstItems (fillUp (T := BitVec 16) (fun u f => addWrap (f (u - (1 : Nat))) v0[u]!) s0.i.toNat s.i.toNat (itemAt (BitVec 16) h0)) w0 s.i.toNat⟫ ⋆
    up (regionIn p0 A0 S0 K0 2 w0) ⋆
    up (arr p1 v0) ⋆
    unmetered

/-- The exit of `sums.loop6`: every item written. -/
@[fsym_inv] def sums.loop6.post (p0 : Ptr) (p1 : Ptr) (p2 : BitVec 64) (A0 S0 : Nat) (K0 : BlockKind) (h0 : Array Byte) (v0 : List (BitVec 16)) (s0 : sumsLocals) (r : sumsExit × sumsLocals) : FAssn :=
  FAssn.ex fun w0 : Array Byte =>
  ⟪r.1 = sumsExit.br5 ∧
      r.2.i.toNat = p2.toNat ∧
      2 * p2.toNat ≤ h0.size ∧
      w0.size = h0.size ∧
      p2.toNat ≤ v0.length ∧
      1 ≤ s0.i.toNat ∧
      FirstItems (fillUp (T := BitVec 16) (fun u f => addWrap (f (u - (1 : Nat))) v0[u]!) s0.i.toNat p2.toNat (itemAt (BitVec 16) h0)) w0 p2.toNat⟫ ⋆
    up (regionIn p0 A0 S0 K0 2 w0) ⋆
    up (arr p1 v0) ⋆
    unmetered

/-- The measure of `sums.loop6`: the items left. -/
@[fsym_inv] def sums.loop6.meas (p0 : Ptr) (p1 : Ptr) (p2 : BitVec 64) (s : sumsLocals) : Nat :=
  p2.toNat - s.i.toNat

/-- The invariant of `triples.loop9`, a loop that writes item `local2` of `i6.ptr`. `s0` holds the locals at loop entry. -/
@[fsym_inv] def triples.loop9.inv (i6 : Slice) (i7 : BitVec 64) (A0 S0 : Nat) (K0 : BlockKind) (h0 : Array Byte) (s0 s : triplesLocals) : FAssn :=
  FAssn.ex fun w0 : Array Byte =>
  ⟪4 * i7.toNat ≤ h0.size ∧
      w0.size = h0.size ∧
      i7.toNat ≤ i6.len.toNat ∧
      s0.local2.toNat ≤ s.local2.toNat ∧
      s.local2.toNat ≤ i7.toNat ∧
      FirstItems (fillUp (T := BitVec 32) (fun u f => mulWrap (trunc (32 : Nat) (BitVec.ofNat (64 : Nat) u)) (3 : BitVec (32 : Nat))) s0.local2.toNat s.local2.toNat (itemAt (BitVec 32) h0)) w0 s.local2.toNat⟫ ⋆
    up (regionIn i6.ptr A0 S0 K0 4 w0) ⋆
    unmetered

/-- The exit of `triples.loop9`: every item written. -/
@[fsym_inv] def triples.loop9.post (i6 : Slice) (i7 : BitVec 64) (A0 S0 : Nat) (K0 : BlockKind) (h0 : Array Byte) (s0 : triplesLocals) (r : triplesExit × triplesLocals) : FAssn :=
  FAssn.ex fun w0 : Array Byte =>
  ⟪r.1 = triplesExit.br8 ∧
      r.2.local2.toNat = i7.toNat ∧
      4 * i7.toNat ≤ h0.size ∧
      w0.size = h0.size ∧
      i7.toNat ≤ i6.len.toNat ∧
      FirstItems (fillUp (T := BitVec 32) (fun u f => mulWrap (trunc (32 : Nat) (BitVec.ofNat (64 : Nat) u)) (3 : BitVec (32 : Nat))) s0.local2.toNat i7.toNat (itemAt (BitVec 32) h0)) w0 i7.toNat⟫ ⋆
    up (regionIn i6.ptr A0 S0 K0 4 w0) ⋆
    unmetered

/-- The measure of `triples.loop9`: the items left. -/
@[fsym_inv] def triples.loop9.meas (i6 : Slice) (i7 : BitVec 64) (s : triplesLocals) : Nat :=
  i7.toNat - s.local2.toNat

end Indexed
