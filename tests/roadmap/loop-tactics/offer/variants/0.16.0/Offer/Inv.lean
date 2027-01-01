-- air2lean-invgen: {"contracts":["Offer.feed_spec","Offer.guess_spec","Offer.spend_spec","Offer.spendVec_spec"],"generator":{"lean":"4.34.0","modules":[["Air2Lean.InvGen","b06c3d5b71bef7b4c0f552f56823b9fce337959d56d7bfd56a3717212ffe4c7f"],["Air2Lean.InvGenBranch","d112dd8efbc64a6d0e1e25aabcff21245a651a031e92df753fec399a988bdd7f"],["Air2Lean.InvGenCalls","f19cf8d89727aff8052c11015bcf130ff2945a15071861d30c2cab00fadfded9"],["Air2Lean.InvGenConsume","9020c25450f0d7b40d1df5029457496c11237016d2263aeca15b6c3b382a09be"],["Air2Lean.InvGenContents","448ba748169bb86afb54b1ad5355045066e0d1e7b5caf5b366eff7d8f2895a68"],["Air2Lean.InvGenCount","33ccfbce3741b5a69001a87a3606f4d81d6ad2f5517fd3a95a966a35bfac3c20"],["Air2Lean.InvGenCountProtocol","31686dbae7f2574026b115022efeebb1a33313b8337804ef748810683f1e6d7b"],["Air2Lean.InvGenDigest","96b117bde5e31649cddd55a1231a07225b7080bf4f6859d29432f184129e311d"],["Air2Lean.InvGenFollow","9a735076460f6e4f75d47a4070229abb415f8d0f027ea80080676c410f97dbda"],["Air2Lean.InvGenHeap","030e78236978c2d5f7ee3845a6749fe1a5bcf143fb52e410f0000ae4055289f7"],["Air2Lean.InvGenIndexed","b3d01d1f24c985d26a358cc228b1703c216ac7d94b8bb702a6fdf7705fb8af8b"],["Air2Lean.InvGenKeep","5f700d2b948c5a26403d33893585e5295e63c0cc127986e521a659393a8a9f72"],["Air2Lean.InvGenMain","67f90f89e591b5e4a6c457785450e568f3a923408e8d82b36ed49dd67768bc92"],["Air2Lean.InvGenOffer","2f0cc2afa5eacb1be68ea92c8d154bea4f80aeba8819c43c9469d122a38c2ce5"],["Air2Lean.InvGenProtocol","ed88fd5e4c036d33a75c6b9e341847513d077f13c9d6dce99f6857292691e078"],["Air2Lean.InvGenRetry","c6790d7e6de46d842c2b503eb458d2de2f8c4e02c6c40eea82170e6ee50315ed"],["Air2Lean.InvGenState","f8d28c56ab62ff5da1eb5ecf29ababce95994260cbf98de12d4d3f24aeced846"],["Air2Lean.InvGenSwap","2693bdc6f52d10172b6aa17a4bb5364e5087bd1205f8d8308d6d80033cecac5b"],["Air2Lean.InvGenSwept","0bf02c342b7e9dfef30c83d3dd9bef09ebfa51cdac141451f766f03b85b18433"],["Air2Lean.InvGenSwitch","9e624e62b2a0e9c0aee2fc9c143c53e1e730be823e40e3629bba4cede1d97e9a"],["Air2Lean.InvGenValue","75c6ffa4cdc0dc5825e4afd5ec72d04d7662725a396503283a77ec1f9f4291c4"],["Air2Lean.InvGenWait","1db6d200bf88be0bbfd6dce45f8bf2b6f97099deb9d1fda8225308bdc8868900"],["Air2Lean.Names","ff001de88890760c80567d0faf573fc992039986507cc2e6eba9c2490f11bf61"],["Air2Lean.Revision","0abdb80bf11b8b7e1b0820755e2015f43cce91c00db65dd085b2a8afa6e65f8c"]],"revision":"a32b64d43eac7fbf6e2f75356e6025f8de7dd06fdfa1eaf83bb12e020a4cd9ab"},"inputs":[["tests/roadmap/loop-tactics/offer/variants/0.16.0/Offer/Gen.lean","f75572ddb4f0f726e1139e0d904e2c9a894649be9576e3f9c59b1b59e9bda675"],["tests/roadmap/loop-tactics/offer/OfferSpec.lean","d1ed0d81c005a72f2037bb59cb8afc5d08f61622325a476f2e4f5a1ebed680d5"]],"loops":[{"fingerprint":"4eaceab4ea204f64f4cb5d65ea0b65f6ed4c63e0dad55390586590c9af17bbc5","function":"offersAll","loop":"offersAll.loop9","none":"`feed` is not offered the items from the index `i` on"},{"fingerprint":"cd588c2782c925606c12e41a680f201e5c953347b8994c1b985a8cc91ef2b405","function":"skipsOne","loop":"skipsOne.loop9","none":"`feed` is not offered the items from the index `i` on"},{"credits":{"none":"the steps of the call are not counted"},"family":"offer","fingerprint":"db47823d8911110f4c8a0dfaff699e068d42b232177ba6b3fa2a2b2b43e61c06","function":"spendAllE","loop":"spendAllE.loop5","pruned":[{"fact":"SomeOf res_of_call bytes.length","residual":"`SomeOf (Except.ok i0) bytes.length` (postcondition_not_proved)"}]},{"credits":{"none":"the steps of the call are not counted"},"family":"offer","fingerprint":"a296fbf3a1ab8fe708672e2a3888fd2f4d6c4dd3cb500101cd20fc186121c54d","function":"spendAllVecE","loop":"spendAllVecE.loop5","pruned":[{"fact":"SomeOf res_of_call bytes.length","residual":"`SomeOf (Except.ok i0) bytes.length` (postcondition_not_proved)"}]},{"fingerprint":"cdf5e88883ccf7f91c6b133dea4d2561744deb96a9111d6faf896642e050ec3d","function":"stepsByOne","loop":"stepsByOne.loop9","none":"no local goes on by the result of the call `Offer.feed` (a repeating iteration writes [i])"},{"credits":{"none":"the invariant is of partial correctness: `Offer.feed_spec` does not prove that each iteration ends and leaves fewer items (postcondition_not_proved)"},"family":"offer","fingerprint":"802da37f4002287d959c143fc4c4be647b849e70b3a18b104e46ac761cf46a4c","function":"sumAll","loop":"sumAll.loop9","pruned":[]},{"credits":{"none":"the steps of the call are not counted"},"family":"offer","fingerprint":"016cdd42f04681e597720783c89fbc1784b0843ac2ff4299eb823d636aafb765","function":"sumSome","loop":"sumSome.loop9","pruned":[]},{"fingerprint":"9a026d78459ec542b49ceca26f7cfcf802c8720973e3bbf855456e6cb5f39aca","function":"trusts","loop":"trusts.loop9","none":"the contract `Offer.guess_spec` does not make its facts invariant: `EUpd\n  (up (pts p0 4 v') ⋆\n    up (arr (i5.ptr.elem 4 s.i) (List.drop s.i.toNat xs)) ⋆ up (arr i5.ptr (List.take s.i.toNat xs)) ⋆ plain ⋆ spent 1)\n  (if again9 (trustsExit.rep9, { i := i38 }).fst = true then\n    ex fun v' =>\n      ⟪(trustsExit.rep9, { i := i38 }).snd.i.toNat ≤ i5.len.toNat ∧ i5.len.toNat = xs.length⟫ ⋆\n        up (pts p0 4 v') ⋆ offered (fun q ys => up (arr q ys)) 4 i5.ptr xs ⋆ plain\n  else\n    ex fun v' =>\n      ⟪match (trustsExit.rep9, { i := i38 }).fst with\n          | trustsExit.br8 => (trustsExit.rep9, { i := i38 }).snd.i.toNat = i5.len.toNat\n          | x => False⟫ ⋆\n        up (pts p0 4 v') ⋆ offered (fun q ys => up (arr q ys)) 4 i5.ptr xs ⋆ plain)` (postcondition_not_proved)"}],"module":"Offer.Gen","namespace":"Offer","output":"063fbb015fb93aec9c7e287c72db5bfff422dead7532b25895771c44c1aead75","specs":["OfferSpec"],"version":3}
import Offer.Gen
import OfferSpec
import ZigLean.Sep.Inv.Offer
import ZigLean.Sep.Inv.Slot
import ZigLean.Sep.Core.Ghost
import ZigLean.Sep.Fsym.AutoAttr
import ZigLean.Sep.Inv.ListSeg

/-!
Generated by `air2lean-invgen` (`docs/invariant-synthesis.md`) from `Offer.Gen`: do not edit.
Untrusted: the proofs that use these definitions are checked by the kernel.
-/

set_option linter.unusedVariables false

namespace Offer
open Zig Zig Zig.FAssn

/-- The invariant of `spendAllE.loop5`, a loop that offers `spend` the items `bytes` from `i` on: what the
contract says of one call on all of them, with `i` as its result. `s0` holds the locals at loop entry. -/
@[fsym_inv] def spendAllE.loop5.inv (p0 : Ptr) (p1 : Slice) (l : BitVec 64) (A : Nat) (S : Nat) (K : BlockKind) (bytes : List UInt8) (s0 s : spendAllELocals) : FAssn :=
  FAssn.ex fun l' : BitVec 64 =>
  ⟪s.i.toNat ≤ p1.len.toNat ∧
      p1.len.toNat = bytes.length ∧
      Spent l l' bytes (Except.ok s.i : Except ErrName (BitVec 64)) ∧
      AtMost (Except.ok s.i : Except ErrName (BitVec 64)) bytes.length⟫ ⋆
    up (pts p0 8 l') ⋆
    offered (fun (q : Ptr) (ys : List UInt8) => up (bytesAt q A S K (List.map wbyte ys).toArray)) 1 p1.ptr bytes ⋆
    plain

/-- The exits of `spendAllE.loop5`: the invariant's facts at the index, or the contract's at the error returned. -/
@[fsym_inv] def spendAllE.loop5.post (p0 : Ptr) (p1 : Slice) (l : BitVec 64) (A : Nat) (S : Nat) (K : BlockKind) (bytes : List UInt8) (s0 : spendAllELocals) (r : spendAllEExit × spendAllELocals) : FAssn :=
  FAssn.ex fun l' : BitVec 64 =>
  ⟪(match r.1 with
      | (.ret (.error e)) => Spent l l' bytes (Except.error e : Except ErrName (BitVec 64)) ∧ AtMost (Except.error e : Except ErrName (BitVec 64)) bytes.length
      | .br4 => r.2.i.toNat = p1.len.toNat ∧ Spent l l' bytes (Except.ok r.snd.i : Except ErrName (BitVec 64)) ∧ AtMost (Except.ok r.snd.i : Except ErrName (BitVec 64)) bytes.length
      | _ => False)⟫ ⋆
    up (pts p0 8 l') ⋆
    offered (fun (q : Ptr) (ys : List UInt8) => up (bytesAt q A S K (List.map wbyte ys).toArray)) 1 p1.ptr bytes ⋆
    plain

/-- The items that `spendAllE.loop5` has still to offer: each iteration takes one or more. -/
@[fsym_inv] def spendAllE.loop5.meas (p0 : Ptr) (p1 : Slice) (l : BitVec 64) (A : Nat) (S : Nat) (K : BlockKind) (bytes : List UInt8) (s : spendAllELocals) : Nat :=
  p1.len.toNat - s.i.toNat

/-- The invariant of `spendAllVecE.loop5`, a loop that offers `spendVec` the items `bytes` from `i` on: what the
contract says of one call on all of them, with `i` as its result. `s0` holds the locals at loop entry. -/
@[fsym_inv] def spendAllVecE.loop5.inv (p0 : Ptr) (p1 : Slice) (l : BitVec 64) (A : Nat) (S : Nat) (K : BlockKind) (bytes : List UInt8) (s0 s : spendAllVecELocals) : FAssn :=
  FAssn.ex fun l' : BitVec 64 =>
  ⟪s.local33 = s0.local33 ∧
      s.i.toNat ≤ p1.len.toNat ∧
      p1.len.toNat = bytes.length ∧
      Spent l l' bytes (Except.ok s.i : Except ErrName (BitVec 64)) ∧
      AtMost (Except.ok s.i : Except ErrName (BitVec 64)) bytes.length⟫ ⋆
    up (pts p0 8 l') ⋆
    slotAt s.local33 8 16 ⋆
    offered (fun (q : Ptr) (ys : List UInt8) => up (bytesAt q A S K (List.map wbyte ys).toArray)) 1 p1.ptr bytes ⋆
    plain

/-- The exits of `spendAllVecE.loop5`: the invariant's facts at the index, or the contract's at the error returned. -/
@[fsym_inv] def spendAllVecE.loop5.post (p0 : Ptr) (p1 : Slice) (l : BitVec 64) (A : Nat) (S : Nat) (K : BlockKind) (bytes : List UInt8) (s0 : spendAllVecELocals) (r : spendAllVecEExit × spendAllVecELocals) : FAssn :=
  FAssn.ex fun l' : BitVec 64 =>
  ⟪r.2.local33 = s0.local33 ∧
      (match r.1 with
      | (.ret (.error e)) => Spent l l' bytes (Except.error e : Except ErrName (BitVec 64)) ∧ AtMost (Except.error e : Except ErrName (BitVec 64)) bytes.length
      | .br4 => r.2.i.toNat = p1.len.toNat ∧ Spent l l' bytes (Except.ok r.snd.i : Except ErrName (BitVec 64)) ∧ AtMost (Except.ok r.snd.i : Except ErrName (BitVec 64)) bytes.length
      | _ => False)⟫ ⋆
    up (pts p0 8 l') ⋆
    slotAt r.snd.local33 8 16 ⋆
    offered (fun (q : Ptr) (ys : List UInt8) => up (bytesAt q A S K (List.map wbyte ys).toArray)) 1 p1.ptr bytes ⋆
    plain

/-- The items that `spendAllVecE.loop5` has still to offer: each iteration takes one or more. -/
@[fsym_inv] def spendAllVecE.loop5.meas (p0 : Ptr) (p1 : Slice) (l : BitVec 64) (A : Nat) (S : Nat) (K : BlockKind) (bytes : List UInt8) (s : spendAllVecELocals) : Nat :=
  p1.len.toNat - s.i.toNat

/-- The invariant of `sumAll.loop9`, a loop that offers `feed` the items `xs` from `i` on: what the
contract says of one call on all of them, with `i` as its result. `s0` holds the locals at loop entry. -/
@[fsym_inv] def sumAll.loop9.inv (p0 : Ptr) (i5 : Slice) (v : BitVec 32) (xs : List (BitVec 32)) (s0 s : sumAllLocals) : FAssn :=
  FAssn.ex fun v' : BitVec 32 =>
  ⟪s.i.toNat ≤ i5.len.toNat ∧
      i5.len.toNat = xs.length ∧
      Fed v v' xs s.i ∧
      s.i.toNat ≤ xs.length⟫ ⋆
    up (pts p0 4 v') ⋆
    offered (fun (q : Ptr) (ys : List (BitVec 32)) => up (arr q ys)) 4 i5.ptr xs ⋆
    plain

/-- The exits of `sumAll.loop9`: the invariant's facts at the index, or the contract's at the error returned. -/
@[fsym_inv] def sumAll.loop9.post (p0 : Ptr) (i5 : Slice) (v : BitVec 32) (xs : List (BitVec 32)) (s0 : sumAllLocals) (r : sumAllExit × sumAllLocals) : FAssn :=
  FAssn.ex fun v' : BitVec 32 =>
  ⟪(match r.1 with
      | .br8 => r.2.i.toNat = i5.len.toNat ∧ Fed v v' xs r.snd.i ∧ r.snd.i.toNat ≤ xs.length
      | _ => False)⟫ ⋆
    up (pts p0 4 v') ⋆
    offered (fun (q : Ptr) (ys : List (BitVec 32)) => up (arr q ys)) 4 i5.ptr xs ⋆
    plain

/-- The invariant of `sumSome.loop9`, a loop that offers `feed` the items `xs` from `i` on: what the
contract says of one call on all of them, with `i` as its result. `s0` holds the locals at loop entry. -/
@[fsym_inv] def sumSome.loop9.inv (p0 : Ptr) (i5 : Slice) (v : BitVec 32) (xs : List (BitVec 32)) (s0 s : sumSomeLocals) : FAssn :=
  FAssn.ex fun v' : BitVec 32 =>
  ⟪s.i.toNat ≤ i5.len.toNat ∧
      i5.len.toNat = xs.length ∧
      Fed v v' xs s.i ∧
      s.i.toNat ≤ xs.length⟫ ⋆
    up (pts p0 4 v') ⋆
    offered (fun (q : Ptr) (ys : List (BitVec 32)) => up (arr q ys)) 4 i5.ptr xs ⋆
    plain

/-- The exits of `sumSome.loop9`: the invariant's facts at the index, or the contract's at the error returned. -/
@[fsym_inv] def sumSome.loop9.post (p0 : Ptr) (i5 : Slice) (v : BitVec 32) (xs : List (BitVec 32)) (s0 : sumSomeLocals) (r : sumSomeExit × sumSomeLocals) : FAssn :=
  FAssn.ex fun v' : BitVec 32 =>
  ⟪(match r.1 with
      | .br8 => Fed v v' xs r.snd.i ∧ r.snd.i.toNat ≤ xs.length
      | _ => False)⟫ ⋆
    up (pts p0 4 v') ⋆
    offered (fun (q : Ptr) (ys : List (BitVec 32)) => up (arr q ys)) 4 i5.ptr xs ⋆
    plain

/-- The items that `sumSome.loop9` has still to offer: each iteration takes one or more. -/
@[fsym_inv] def sumSome.loop9.meas (p0 : Ptr) (i5 : Slice) (v : BitVec 32) (xs : List (BitVec 32)) (s : sumSomeLocals) : Nat :=
  i5.len.toNat - s.i.toNat

end Offer
