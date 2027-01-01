-- air2lean-invgen: {"contracts":["Items.add_spec","Items.halve_spec","Items.put_spec","Items.need_spec","Items.within_spec","Items.clear_spec"],"generator":{"lean":"4.34.0","modules":[["Air2Lean.InvGen","b06c3d5b71bef7b4c0f552f56823b9fce337959d56d7bfd56a3717212ffe4c7f"],["Air2Lean.InvGenBranch","d112dd8efbc64a6d0e1e25aabcff21245a651a031e92df753fec399a988bdd7f"],["Air2Lean.InvGenCalls","f19cf8d89727aff8052c11015bcf130ff2945a15071861d30c2cab00fadfded9"],["Air2Lean.InvGenConsume","9020c25450f0d7b40d1df5029457496c11237016d2263aeca15b6c3b382a09be"],["Air2Lean.InvGenContents","448ba748169bb86afb54b1ad5355045066e0d1e7b5caf5b366eff7d8f2895a68"],["Air2Lean.InvGenCount","33ccfbce3741b5a69001a87a3606f4d81d6ad2f5517fd3a95a966a35bfac3c20"],["Air2Lean.InvGenCountProtocol","31686dbae7f2574026b115022efeebb1a33313b8337804ef748810683f1e6d7b"],["Air2Lean.InvGenDigest","96b117bde5e31649cddd55a1231a07225b7080bf4f6859d29432f184129e311d"],["Air2Lean.InvGenFollow","9a735076460f6e4f75d47a4070229abb415f8d0f027ea80080676c410f97dbda"],["Air2Lean.InvGenHeap","030e78236978c2d5f7ee3845a6749fe1a5bcf143fb52e410f0000ae4055289f7"],["Air2Lean.InvGenIndexed","b3d01d1f24c985d26a358cc228b1703c216ac7d94b8bb702a6fdf7705fb8af8b"],["Air2Lean.InvGenKeep","5f700d2b948c5a26403d33893585e5295e63c0cc127986e521a659393a8a9f72"],["Air2Lean.InvGenMain","67f90f89e591b5e4a6c457785450e568f3a923408e8d82b36ed49dd67768bc92"],["Air2Lean.InvGenOffer","2f0cc2afa5eacb1be68ea92c8d154bea4f80aeba8819c43c9469d122a38c2ce5"],["Air2Lean.InvGenProtocol","ed88fd5e4c036d33a75c6b9e341847513d077f13c9d6dce99f6857292691e078"],["Air2Lean.InvGenRetry","c6790d7e6de46d842c2b503eb458d2de2f8c4e02c6c40eea82170e6ee50315ed"],["Air2Lean.InvGenState","f8d28c56ab62ff5da1eb5ecf29ababce95994260cbf98de12d4d3f24aeced846"],["Air2Lean.InvGenSwap","2693bdc6f52d10172b6aa17a4bb5364e5087bd1205f8d8308d6d80033cecac5b"],["Air2Lean.InvGenSwept","0bf02c342b7e9dfef30c83d3dd9bef09ebfa51cdac141451f766f03b85b18433"],["Air2Lean.InvGenSwitch","9e624e62b2a0e9c0aee2fc9c143c53e1e730be823e40e3629bba4cede1d97e9a"],["Air2Lean.InvGenValue","75c6ffa4cdc0dc5825e4afd5ec72d04d7662725a396503283a77ec1f9f4291c4"],["Air2Lean.InvGenWait","1db6d200bf88be0bbfd6dce45f8bf2b6f97099deb9d1fda8225308bdc8868900"],["Air2Lean.Names","ff001de88890760c80567d0faf573fc992039986507cc2e6eba9c2490f11bf61"],["Air2Lean.Revision","0abdb80bf11b8b7e1b0820755e2015f43cce91c00db65dd085b2a8afa6e65f8c"]],"revision":"a32b64d43eac7fbf6e2f75356e6025f8de7dd06fdfa1eaf83bb12e020a4cd9ab"},"inputs":[["tests/roadmap/loop-tactics/items/Items/Gen.lean","b350319ac85535a178e8eed0cd438d6ecdcf93e9204b046a2d014e9fa36ef63d"],["tests/roadmap/loop-tactics/items/ItemsSpec.lean","3a5563b67c0f4220ee8bea88dff128a5c94662c1d8c777cc7c2eb59dc0558f68"]],"loops":[{"credits":{"none":"the contracts of the calls state no count of steps"},"family":"sweep","fingerprint":"aff097f7ff75ca8bb510368bd5b329969a9ade4147553dc7a36379efffb43c5c","function":"addEach","loop":"addEach.loop10","pruned":[]},{"credits":{"none":"the contracts of the calls state no count of steps"},"family":"sweep","fingerprint":"14870cd6e99e30901bfb4155ca3c4a97673f9e53d89dbac05fefa993f8216876","function":"addFour","loop":"addFour.loop5","pruned":[]},{"fingerprint":"3c23ea9354010d853e105949b24f5facf060daacb536fd831c3e7417e769952b","function":"addHalf","loop":"addHalf.loop8","none":"the bound `s.n` of the index `i` changes in the loop"},{"credits":{"none":"the contracts of the calls state no count of steps"},"family":"sweep","fingerprint":"f91eeb6949a3e30f0ebac410e157bfa54e46203b8b7eea6862ed6c04a223f829","function":"addPairs","loop":"addPairs.loop20","pruned":[]},{"fingerprint":"ca06fa60eb353648e79fd7232ea8db5add31f11b2d6be1ed69817324a5859226","function":"addUntil","loop":"addUntil.loop10","none":"an exit before the last item (`break`, `return`): the items from the index `local3` on are not handled"},{"fingerprint":"fd8271469167806fff784a10dde34fa45ec61ed4464894f5b4d80a16a65900f4","function":"clearEach","loop":"clearEach.loop20","none":"a node store outside the reversal"},{"credits":{"none":"the contracts of the calls state no count of steps"},"family":"sweep","fingerprint":"fd8271469167806fff784a10dde34fa45ec61ed4464894f5b4d80a16a65900f4","function":"clearEach","loop":"clearEach.loop9","pruned":[]},{"credits":{"none":"the contracts of the calls state no count of steps"},"family":"sweep","fingerprint":"57b15931c39531c06d0a34bd6fb61724e31860dd700dda3b3d9399fc6de44eaf","function":"needEach","loop":"needEach.loop9","pruned":[]},{"credits":{"none":"the contracts of the calls state no count of steps"},"family":"sweep","fingerprint":"bdfaec825a0a3b552d2eb1b3ba522fa7d3be2eecbe17203703deda71e71df48c","function":"probe","loop":"probe.loop10","pruned":[]},{"fingerprint":"0898c81c0375355c7d5c6b5ff84a958c8ab2767bcc9eb44c6b6269184069482a","function":"putPlace","loop":"putPlace.loop9","none":"a contract names the index `local2` itself, not only the item: `up (pts x 8 s.local2)`"},{"credits":{"none":"the contracts of the calls state no count of steps"},"family":"sweep","fingerprint":"7f224fd1c8412ef7f2df4134ba283268317f80bad92ffe716162c9d1cfb15334","function":"runJobs","loop":"runJobs.loop9","pruned":[]}],"module":"Items.Gen","namespace":"Items","output":"63c05c694b03ffbbb972cedba59f67cbd3faa692ed988c4c076a3c003f87a6da","specs":["ItemsSpec"],"version":3}
import Items.Gen
import ItemsSpec
import ZigLean.Sep.Inv.Swept
import ZigLean.Sep.Mem.ItemCells
import ZigLean.Sep.Core.Ghost
import ZigLean.Sep.Fsym.AutoAttr
import ZigLean.Sep.Inv.ListSeg

/-!
Generated by `air2lean-invgen` (`docs/invariant-synthesis.md`) from `Items.Gen`: do not edit.
Untrusted: the proofs that use these definitions are checked by the kernel.
-/

set_option linter.unusedVariables false

namespace Items
open Zig Zig Zig.FAssn

/-- An item `x` of `addEach.loop10` before the loop handles it: what `add_spec` requires. -/
abbrev addEach.loop10.before (p2 : BitVec 32) (x : Ptr × BitVec 32) : FAssn :=
  up (pts x.fst 4 x.snd)

/-- An item `x` of `addEach.loop10` once the loop has handled it: what `add_spec` leaves. -/
abbrev addEach.loop10.after (p2 : BitVec 32) (x : Ptr × BitVec 32) : FAssn :=
  up (pts x.fst 4 (addWrap x.snd p2))

/-- The invariant of `addEach.loop10`, a loop over the items `xs`: `addEach.loop10.after` of the ones below `local3` (`zs`),
`addEach.loop10.before` of the ones from it on (`ys`). `s0` holds the locals at loop entry. -/
@[fsym_inv] def addEach.loop10.inv (p2 : BitVec 32) (i7 : Slice) (i8 : BitVec 64) (xs : List (Ptr × BitVec 32)) (s0 s : addEachLocals) : FAssn :=
  FAssn.ex fun zs => FAssn.ex fun ys =>
  ⟪i8.toNat = xs.length ∧
      i7.len.toNat = xs.length ∧
      xs = zs ++ ys ∧
      s.local3.toNat = zs.length⟫ ⋆
    eachItem (handled (addEach.loop10.after p2)) zs ⋆
    eachItem (addEach.loop10.before p2) ys ⋆
    itemCells i7.ptr 8 (xs.map (fun x => x.fst)) ⋆
    plain

/-- The exit of `addEach.loop10`: every item handled. -/
@[fsym_inv] def addEach.loop10.post (p2 : BitVec 32) (i7 : Slice) (i8 : BitVec 64) (xs : List (Ptr × BitVec 32)) (s0 : addEachLocals) (r : addEachExit × addEachLocals) : FAssn :=
  ⟪r.1 = addEachExit.br9 ∧
      r.2.local3.toNat = xs.length⟫ ⋆
    eachItem (addEach.loop10.after p2) xs ⋆
    itemCells i7.ptr 8 (xs.map (fun x => x.fst)) ⋆
    plain

/-- The measure of `addEach.loop10`: the items left. -/
@[fsym_inv] def addEach.loop10.meas (p2 : BitVec 32) (i7 : Slice) (i8 : BitVec 64) (s : addEachLocals) : Nat :=
  i8.toNat - s.local3.toNat

/-- An item `x` of `addFour.loop5` before the loop handles it: what `add_spec` requires. -/
abbrev addFour.loop5.before (p1 : BitVec 32) (x : Ptr × BitVec 32) : FAssn :=
  up (pts x.fst 4 x.snd)

/-- An item `x` of `addFour.loop5` once the loop has handled it: what `add_spec` leaves. -/
abbrev addFour.loop5.after (p1 : BitVec 32) (x : Ptr × BitVec 32) : FAssn :=
  up (pts x.fst 4 (addWrap x.snd p1))

/-- The invariant of `addFour.loop5`, a loop over the items `xs`: `addFour.loop5.after` of the ones below `local2` (`zs`),
`addFour.loop5.before` of the ones from it on (`ys`). `s0` holds the locals at loop entry. -/
@[fsym_inv] def addFour.loop5.inv (p0 : Ptr) (p1 : BitVec 32) (xs : List (Ptr × BitVec 32)) (s0 s : addFourLocals) : FAssn :=
  FAssn.ex fun zs => FAssn.ex fun ys =>
  ⟪4 = xs.length ∧
      xs = zs ++ ys ∧
      s.local2.toNat = zs.length⟫ ⋆
    eachItem (handled (addFour.loop5.after p1)) zs ⋆
    eachItem (addFour.loop5.before p1) ys ⋆
    itemCells p0 8 (xs.map (fun x => x.fst)) ⋆
    plain

/-- The exit of `addFour.loop5`: every item handled. -/
@[fsym_inv] def addFour.loop5.post (p0 : Ptr) (p1 : BitVec 32) (xs : List (Ptr × BitVec 32)) (s0 : addFourLocals) (r : addFourExit × addFourLocals) : FAssn :=
  ⟪r.1 = addFourExit.br4 ∧
      r.2.local2.toNat = xs.length⟫ ⋆
    eachItem (addFour.loop5.after p1) xs ⋆
    itemCells p0 8 (xs.map (fun x => x.fst)) ⋆
    plain

/-- The measure of `addFour.loop5`: the items left. -/
@[fsym_inv] def addFour.loop5.meas (p0 : Ptr) (p1 : BitVec 32) (s : addFourLocals) : Nat :=
  4 - s.local2.toNat

/-- An item `x` of `addPairs.loop20` before the loop handles it: what `add_spec` requires. -/
abbrev addPairs.loop20.before (x : Ptr × BitVec 32 × BitVec 32) : FAssn :=
  up (pts x.fst 4 x.snd.snd)

/-- An item `x` of `addPairs.loop20` once the loop has handled it: what `add_spec` leaves. -/
abbrev addPairs.loop20.after (x : Ptr × BitVec 32 × BitVec 32) : FAssn :=
  up (pts x.fst 4 (addWrap x.snd.snd x.snd.fst))

/-- The invariant of `addPairs.loop20`, a loop over the items `xs`: `addPairs.loop20.after` of the ones below `local3` (`zs`),
`addPairs.loop20.before` of the ones from it on (`ys`). `s0` holds the locals at loop entry. -/
@[fsym_inv] def addPairs.loop20.inv (i7 : Slice) (i10 : Slice) (i11 : BitVec 64) (xs : List (Ptr × BitVec 32 × BitVec 32)) (s0 s : addPairsLocals) : FAssn :=
  FAssn.ex fun zs => FAssn.ex fun ys =>
  ⟪i11.toNat = xs.length ∧
      i7.len.toNat = xs.length ∧
      i10.len.toNat = xs.length ∧
      xs = zs ++ ys ∧
      s.local3.toNat = zs.length⟫ ⋆
    eachItem (handled addPairs.loop20.after) zs ⋆
    eachItem addPairs.loop20.before ys ⋆
    itemCells i7.ptr 8 (xs.map (fun x => x.fst)) ⋆
    itemCells i10.ptr 4 (xs.map (fun x => x.snd.fst)) ⋆
    plain

/-- The exit of `addPairs.loop20`: every item handled. -/
@[fsym_inv] def addPairs.loop20.post (i7 : Slice) (i10 : Slice) (i11 : BitVec 64) (xs : List (Ptr × BitVec 32 × BitVec 32)) (s0 : addPairsLocals) (r : addPairsExit × addPairsLocals) : FAssn :=
  ⟪r.1 = addPairsExit.br19 ∧
      r.2.local3.toNat = xs.length⟫ ⋆
    eachItem addPairs.loop20.after xs ⋆
    itemCells i7.ptr 8 (xs.map (fun x => x.fst)) ⋆
    itemCells i10.ptr 4 (xs.map (fun x => x.snd.fst)) ⋆
    plain

/-- The measure of `addPairs.loop20`: the items left. -/
@[fsym_inv] def addPairs.loop20.meas (i7 : Slice) (i10 : Slice) (i11 : BitVec 64) (s : addPairsLocals) : Nat :=
  i11.toNat - s.local3.toNat

/-- An item `x` of `clearEach.loop9` before the loop handles it: what `clear_spec` requires. -/
abbrev clearEach.loop9.before (x : Option Ptr × List (BitVec 32)) : FAssn :=
  listSeg node x.fst none x.snd

/-- An item `x` of `clearEach.loop9` once the loop has handled it: what `clear_spec` leaves. -/
abbrev clearEach.loop9.after (x : Option Ptr × List (BitVec 32)) : FAssn :=
  listSeg node x.fst none (List.map (fun x => 0) x.snd)

/-- The invariant of `clearEach.loop9`, a loop over the items `xs`: `clearEach.loop9.after` of the ones below `local2` (`zs`),
`clearEach.loop9.before` of the ones from it on (`ys`). `s0` holds the locals at loop entry.
Nothing is said of `it`, which an iteration changes. -/
@[fsym_inv] def clearEach.loop9.inv (i6 : Slice) (i7 : BitVec 64) (xs : List (Option Ptr × List (BitVec 32))) (s0 s : clearEachLocals) : FAssn :=
  FAssn.ex fun zs => FAssn.ex fun ys =>
  ⟪i7.toNat = xs.length ∧
      i6.len.toNat = xs.length ∧
      xs = zs ++ ys ∧
      s.local2.toNat = zs.length⟫ ⋆
    eachItem (handled clearEach.loop9.after) zs ⋆
    eachItem clearEach.loop9.before ys ⋆
    itemCells i6.ptr 8 (xs.map (fun x => x.fst)) ⋆
    plain

/-- The exit of `clearEach.loop9`: every item handled. -/
@[fsym_inv] def clearEach.loop9.post (i6 : Slice) (i7 : BitVec 64) (xs : List (Option Ptr × List (BitVec 32))) (s0 : clearEachLocals) (r : clearEachExit × clearEachLocals) : FAssn :=
  ⟪r.1 = clearEachExit.br8 ∧
      r.2.local2.toNat = xs.length⟫ ⋆
    eachItem clearEach.loop9.after xs ⋆
    itemCells i6.ptr 8 (xs.map (fun x => x.fst)) ⋆
    plain

/-- The measure of `clearEach.loop9`: the items left. -/
@[fsym_inv] def clearEach.loop9.meas (i6 : Slice) (i7 : BitVec 64) (s : clearEachLocals) : Nat :=
  i7.toNat - s.local2.toNat

/-- An item `x` of `needEach.loop9` before the loop handles it: what `need_spec` requires. -/
abbrev needEach.loop9.before (x : BitVec 32) : FAssn :=
  ⟪x ≠ 0⟫

/-- An item `x` of `needEach.loop9` once the loop has handled it: what `need_spec` leaves. -/
abbrev needEach.loop9.after (x : BitVec 32) : FAssn :=
  ⟪x ≠ 0⟫

/-- The invariant of `needEach.loop9`, a loop over the items `xs`: `needEach.loop9.after` of the ones below `local2` (`zs`),
`needEach.loop9.before` of the ones from it on (`ys`). `s0` holds the locals at loop entry. -/
@[fsym_inv] def needEach.loop9.inv (i6 : Slice) (i7 : BitVec 64) (xs : List (BitVec 32)) (s0 s : needEachLocals) : FAssn :=
  FAssn.ex fun zs => FAssn.ex fun ys =>
  ⟪i7.toNat = xs.length ∧
      i6.len.toNat = xs.length ∧
      xs = zs ++ ys ∧
      s.local2.toNat = zs.length⟫ ⋆
    eachItem (handled needEach.loop9.after) zs ⋆
    eachItem needEach.loop9.before ys ⋆
    itemCells i6.ptr 4 xs ⋆
    plain

/-- The exit of `needEach.loop9`: every item handled. -/
@[fsym_inv] def needEach.loop9.post (i6 : Slice) (i7 : BitVec 64) (xs : List (BitVec 32)) (s0 : needEachLocals) (r : needEachExit × needEachLocals) : FAssn :=
  ⟪r.1 = needEachExit.br8 ∧
      r.2.local2.toNat = xs.length⟫ ⋆
    eachItem needEach.loop9.after xs ⋆
    itemCells i6.ptr 4 xs ⋆
    plain

/-- The measure of `needEach.loop9`: the items left. -/
@[fsym_inv] def needEach.loop9.meas (i6 : Slice) (i7 : BitVec 64) (s : needEachLocals) : Nat :=
  i7.toNat - s.local2.toNat

/-- The invariant of `probe.loop10`, a loop over the items `xs`, which it only reads. `s0` holds the locals at loop entry. -/
@[fsym_inv] def probe.loop10.inv (p0 : Ptr) (i7 : Slice) (i8 : BitVec 64) (v : BitVec 32) (xs : List (BitVec 32)) (s0 s : probeLocals) : FAssn :=
  ⟪i8.toNat = xs.length ∧
      i7.len.toNat = xs.length ∧
      s.local3.toNat ≤ xs.length⟫ ⋆
    itemCells i7.ptr 4 xs ⋆
    up (pts p0 4 v) ⋆
    plain

/-- The exit of `probe.loop10`: every item handled. -/
@[fsym_inv] def probe.loop10.post (p0 : Ptr) (i7 : Slice) (i8 : BitVec 64) (v : BitVec 32) (xs : List (BitVec 32)) (s0 : probeLocals) (r : probeExit × probeLocals) : FAssn :=
  ⟪r.1 = probeExit.br9 ∧
      r.2.local3.toNat = xs.length⟫ ⋆
    itemCells i7.ptr 4 xs ⋆
    up (pts p0 4 v) ⋆
    plain

/-- The measure of `probe.loop10`: the items left. -/
@[fsym_inv] def probe.loop10.meas (p0 : Ptr) (i7 : Slice) (i8 : BitVec 64) (s : probeLocals) : Nat :=
  i8.toNat - s.local3.toNat

/-- An item `x` of `runJobs.loop9` before the loop handles it: what `add_spec`, `halve_spec` requires. -/
abbrev runJobs.loop9.before (x : Job × BitVec 32) : FAssn :=
  up (pts x.fst.cell 4 x.snd)

/-- An item `x` of `runJobs.loop9` once the loop has handled it: what `add_spec`, `halve_spec` leaves. -/
abbrev runJobs.loop9.after (x : Job × BitVec 32) : FAssn :=
  up (pts x.fst.cell 4 (addWrap x.snd x.fst.by / 2))

/-- The invariant of `runJobs.loop9`, a loop over the items `xs`: `runJobs.loop9.after` of the ones below `local2` (`zs`),
`runJobs.loop9.before` of the ones from it on (`ys`). `s0` holds the locals at loop entry. -/
@[fsym_inv] def runJobs.loop9.inv (i6 : Slice) (i7 : BitVec 64) (xs : List (Job × BitVec 32)) (s0 s : runJobsLocals) : FAssn :=
  FAssn.ex fun zs => FAssn.ex fun ys =>
  ⟪i7.toNat = xs.length ∧
      i6.len.toNat = xs.length ∧
      xs = zs ++ ys ∧
      s.local2.toNat = zs.length⟫ ⋆
    eachItem (handled runJobs.loop9.after) zs ⋆
    eachItem runJobs.loop9.before ys ⋆
    itemCells i6.ptr 8 (xs.map (fun x => x.fst)) ⋆
    plain

/-- The exit of `runJobs.loop9`: every item handled. -/
@[fsym_inv] def runJobs.loop9.post (i6 : Slice) (i7 : BitVec 64) (xs : List (Job × BitVec 32)) (s0 : runJobsLocals) (r : runJobsExit × runJobsLocals) : FAssn :=
  ⟪r.1 = runJobsExit.br8 ∧
      r.2.local2.toNat = xs.length⟫ ⋆
    eachItem runJobs.loop9.after xs ⋆
    itemCells i6.ptr 8 (xs.map (fun x => x.fst)) ⋆
    plain

/-- The measure of `runJobs.loop9`: the items left. -/
@[fsym_inv] def runJobs.loop9.meas (i6 : Slice) (i7 : BitVec 64) (s : runJobsLocals) : Nat :=
  i7.toNat - s.local2.toNat

end Items
