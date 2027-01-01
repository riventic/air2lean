-- air2lean-invgen: {"contracts":["Switch.wordsLeft","Switch.accepted","Switch.sumFrom","Switch.stringsLeft","Switch.stringLeft","Switch.doubleLeft","Switch.followLeft","Switch.thriceLeft","Switch.climbLeft","Switch.lapLeft","Switch.lapsLeft"],"generator":{"lean":"4.34.0","modules":[["Air2Lean.InvGen","b06c3d5b71bef7b4c0f552f56823b9fce337959d56d7bfd56a3717212ffe4c7f"],["Air2Lean.InvGenBranch","d112dd8efbc64a6d0e1e25aabcff21245a651a031e92df753fec399a988bdd7f"],["Air2Lean.InvGenCalls","f19cf8d89727aff8052c11015bcf130ff2945a15071861d30c2cab00fadfded9"],["Air2Lean.InvGenConsume","9020c25450f0d7b40d1df5029457496c11237016d2263aeca15b6c3b382a09be"],["Air2Lean.InvGenContents","448ba748169bb86afb54b1ad5355045066e0d1e7b5caf5b366eff7d8f2895a68"],["Air2Lean.InvGenCount","33ccfbce3741b5a69001a87a3606f4d81d6ad2f5517fd3a95a966a35bfac3c20"],["Air2Lean.InvGenCountProtocol","31686dbae7f2574026b115022efeebb1a33313b8337804ef748810683f1e6d7b"],["Air2Lean.InvGenDigest","96b117bde5e31649cddd55a1231a07225b7080bf4f6859d29432f184129e311d"],["Air2Lean.InvGenFollow","9a735076460f6e4f75d47a4070229abb415f8d0f027ea80080676c410f97dbda"],["Air2Lean.InvGenHeap","030e78236978c2d5f7ee3845a6749fe1a5bcf143fb52e410f0000ae4055289f7"],["Air2Lean.InvGenIndexed","b3d01d1f24c985d26a358cc228b1703c216ac7d94b8bb702a6fdf7705fb8af8b"],["Air2Lean.InvGenKeep","5f700d2b948c5a26403d33893585e5295e63c0cc127986e521a659393a8a9f72"],["Air2Lean.InvGenMain","67f90f89e591b5e4a6c457785450e568f3a923408e8d82b36ed49dd67768bc92"],["Air2Lean.InvGenOffer","2f0cc2afa5eacb1be68ea92c8d154bea4f80aeba8819c43c9469d122a38c2ce5"],["Air2Lean.InvGenProtocol","ed88fd5e4c036d33a75c6b9e341847513d077f13c9d6dce99f6857292691e078"],["Air2Lean.InvGenRetry","c6790d7e6de46d842c2b503eb458d2de2f8c4e02c6c40eea82170e6ee50315ed"],["Air2Lean.InvGenState","f8d28c56ab62ff5da1eb5ecf29ababce95994260cbf98de12d4d3f24aeced846"],["Air2Lean.InvGenSwap","2693bdc6f52d10172b6aa17a4bb5364e5087bd1205f8d8308d6d80033cecac5b"],["Air2Lean.InvGenSwept","0bf02c342b7e9dfef30c83d3dd9bef09ebfa51cdac141451f766f03b85b18433"],["Air2Lean.InvGenSwitch","9e624e62b2a0e9c0aee2fc9c143c53e1e730be823e40e3629bba4cede1d97e9a"],["Air2Lean.InvGenValue","75c6ffa4cdc0dc5825e4afd5ec72d04d7662725a396503283a77ec1f9f4291c4"],["Air2Lean.InvGenWait","1db6d200bf88be0bbfd6dce45f8bf2b6f97099deb9d1fda8225308bdc8868900"],["Air2Lean.Names","ff001de88890760c80567d0faf573fc992039986507cc2e6eba9c2490f11bf61"],["Air2Lean.Revision","0abdb80bf11b8b7e1b0820755e2015f43cce91c00db65dd085b2a8afa6e65f8c"]],"revision":"a32b64d43eac7fbf6e2f75356e6025f8de7dd06fdfa1eaf83bb12e020a4cd9ab"},"inputs":[["tests/roadmap/loop-tactics/switch/variants/0.16.0/Switch/Gen.lean","066aedefdcf9482ae22471556493c590188eb306272bd2c85f1a9367b673b1dc"],["tests/roadmap/loop-tactics/switch/SwitchSpec.lean","8834df07a5327d96d5241d4d59477bd8f762dd567d585a49c12859c8fd7b6ee2"]],"loops":[{"credits":{"none":"the steps of a machine are not counted"},"family":"switch","fingerprint":"96728f26e84dde1fd5503882e3370b7763765ee81b54f2b6ee6d25a8978d4bd7","function":"accepts","loop":"accepts.loop7","pruned":[]},{"fingerprint":"8b119f8cebfe88211a609812b49c512992528cc49f62838602a9882c7365a05b","function":"bounce","loop":"bounce.loop6","none":"the state 5 goes to 9, and the others count down: the loop may not end; as a machine of fixed states: a next state that the iteration reads or computes, on a path that passes no item: the loop may not end"},{"credits":{"none":"the steps of a machine are not counted"},"family":"switch","fingerprint":"03b1c02a72498688533eb9e5452467bf6b650caabf7e757588fd73f0f6abe822","function":"checksum","loop":"checksum.loop10","pruned":[]},{"credits":{"none":"the steps of a machine are not counted"},"family":"switch","fingerprint":"d797223dbda0365821d42e57e6973c07ac7dc8aa944b835e9cbb7c1962ba9972","function":"climb","loop":"climb.loop6","pruned":[]},{"credits":{"none":"the steps of a machine are not counted"},"family":"switch","fingerprint":"0ea35d929562ba8ab5c06be749b76e824bec8f62c243dbfdbdd368c3c63b7cae","function":"double","loop":"double.loop5","pruned":[]},{"credits":{"none":"the steps of a machine are not counted"},"family":"switch","fingerprint":"57f7d4e8c7b679eca55d6ce9d8d013566c3e414ae81c4db72661ba155a1696d1","function":"follow","loop":"follow.loop10","pruned":[]},{"fingerprint":"56c67abe42ef2d14aa6d6e932da783792c48f60302c514d3b397dc352b7c1112","function":"halve","loop":"halve.loop6","none":"a next state that the iteration reads or computes is not the state moved down by a number; as a machine of fixed states: a next state that the iteration reads or computes, on a path that passes no item: the loop may not end"},{"credits":{"none":"the steps of a machine are not counted"},"family":"switch","fingerprint":"5125c9cf7b2537b4d3f920f750a2299a3c3b3ebfbf39b513e1c0df7906a255d0","function":"laps","loop":"laps.loop5","pruned":[]},{"credits":{"none":"the steps of a machine are not counted"},"family":"switch","fingerprint":"5125c9cf7b2537b4d3f920f750a2299a3c3b3ebfbf39b513e1c0df7906a255d0","function":"laps","loop":"laps.loop9","pruned":[]},{"fingerprint":"e09eb6ba6a2a661adadd520f3fa61c122be2ad37a5807da21080610491863822","function":"spin","loop":"spin.loop8","none":"the states `look → wait → look` pass no item on the way: the loop may not end"},{"credits":{"none":"the steps of a machine are not counted"},"family":"switch","fingerprint":"800a877ed06c6dbad1c53c07a44a262fb5fe31b63a79353e8c58777927ec47bd","function":"strings","loop":"strings.loop10","pruned":[]},{"credits":{"none":"the steps of a machine are not counted"},"family":"switch","fingerprint":"800a877ed06c6dbad1c53c07a44a262fb5fe31b63a79353e8c58777927ec47bd","function":"strings","loop":"strings.loop39","pruned":[]},{"credits":{"none":"the steps of a machine are not counted"},"family":"switch","fingerprint":"7fc25be7859eabcf6b0f73f9cfbe825a1b8d775ca475bb923a82a0dbed14d1a6","function":"thrice","loop":"thrice.loop6","pruned":[]},{"credits":{"none":"the steps of a machine are not counted"},"family":"switch","fingerprint":"2eade851aed7fb3a273d50c637b362549c38405d2d70fd5ee8fdffe20ce3bffd","function":"words","loop":"words.loop10","pruned":[]}],"module":"Switch.Gen","namespace":"Switch","output":"d9576403d12a3f2dd3bbd8e580d844a56ad58bd93c478f7e355c5db1b2d3291b","specs":["SwitchSpec"],"version":3}
import Switch.Gen
import SwitchSpec
import ZigLean.Sep.Inv.Switch
import ZigLean.Sep.Core.Ghost
import ZigLean.Sep.Fsym.AutoAttr
import ZigLean.Sep.Inv.ListSeg

/-!
Generated by `air2lean-invgen` (`docs/invariant-synthesis.md`) from `Switch.Gen`: do not edit.
Untrusted: the proofs that use these definitions are checked by the kernel.
-/

set_option linter.unusedVariables false

namespace Switch
open Zig Zig Zig.FAssn

/-- The rank of a state of `accepts.loop7`: the longest way from it by transitions that pass no item. -/
def accepts.loop7.rank (k : BitVec 8) : Nat :=
  if k = 3 then 0 else if k = 9 then 0 else 1

/-- The measure of `accepts.loop7`: the items left, and among states that pass none their rank. -/
@[fsym_inv] def accepts.loop7.meas (i4 : Slice) (s : acceptsLocals) : Nat :=
  2 * (i4.len.toNat - s.i.toNat) + accepts.loop7.rank s.dispatchValue7

/-- The invariant of `accepts.loop7`, a machine of 4 states, by what `accepted` says is left. `s0` holds the locals at loop entry. -/
@[fsym_inv] def accepts.loop7.inv (i4 : Slice) (xs : List (BitVec 8)) (s0 s : acceptsLocals) : FAssn :=
  ⟪i4.len.toNat = xs.length ∧
      s0.i.toNat ≤ s.i.toNat ∧
      s.i.toNat ≤ i4.len.toNat ∧
      Pending (fun l => accepted s.dispatchValue7 l) xs (accepted s0.dispatchValue7 (List.drop s0.i.toNat xs)) s.i.toNat⟫ ⋆
    up (arr i4.ptr xs) ⋆
    plain

/-- The exit of `accepts.loop7`: nothing is left to compute. -/
@[fsym_inv] def accepts.loop7.post (i4 : Slice) (xs : List (BitVec 8)) (s0 : acceptsLocals) (r : acceptsExit × acceptsLocals) : FAssn :=
  ⟪s0.i.toNat ≤ r.snd.i.toNat ∧
      r.snd.i.toNat ≤ i4.len.toNat ∧
      (match r.1 with
      | .ret v => Pending (fun l => v) xs (accepted s0.dispatchValue7 (List.drop s0.i.toNat xs)) r.snd.i.toNat
      | _ => False)⟫ ⋆
    up (arr i4.ptr xs) ⋆
    plain

/-- The rank of a state of `checksum.loop10`: the longest way from it by transitions that pass no item. -/
def checksum.loop10.rank : Sum → Nat
  | Sum.start => 2
  | Sum.item => 1
  | Sum.end => 0

/-- The measure of `checksum.loop10`: the items left, and among states that pass none their rank. -/
@[fsym_inv] def checksum.loop10.meas (i4 : Slice) (s : checksumLocals) : Nat :=
  3 * (i4.len.toNat - s.i.toNat) + checksum.loop10.rank s.dispatchValue10

/-- The invariant of `checksum.loop10`, a machine of 3 states, by what `sumFrom` says is left. `s0` holds the locals at loop entry. -/
@[fsym_inv] def checksum.loop10.inv (i4 : Slice) (xs : List (BitVec 8)) (s0 s : checksumLocals) : FAssn :=
  ⟪i4.len.toNat = xs.length ∧
      s0.i.toNat ≤ s.i.toNat ∧
      s.i.toNat ≤ i4.len.toNat ∧
      (s.dispatchValue10 = Sum.item → (lt false s.i i4.len) = true) ∧
      checksum.loop10.meas i4 s = 3 * (i4.len.toNat - s.i.toNat) + checksum.loop10.rank s.dispatchValue10 ∧
      Pending (fun l => sumFrom s.dispatchValue10 s.sum l) xs (sumFrom s0.dispatchValue10 s0.sum (List.drop s0.i.toNat xs)) s.i.toNat⟫ ⋆
    up (arr i4.ptr xs) ⋆
    plain

/-- The exit of `checksum.loop10`: nothing is left to compute. -/
@[fsym_inv] def checksum.loop10.post (i4 : Slice) (xs : List (BitVec 8)) (s0 : checksumLocals) (r : checksumExit × checksumLocals) : FAssn :=
  ⟪s0.i.toNat ≤ r.snd.i.toNat ∧
      r.snd.i.toNat ≤ i4.len.toNat ∧
      r.1 = checksumExit.br9 ∧
      Pending (fun l => r.snd.sum) xs (sumFrom s0.dispatchValue10 s0.sum (List.drop s0.i.toNat xs)) r.snd.i.toNat⟫ ⋆
    up (arr i4.ptr xs) ⋆
    plain

/-- The measure of `climb.loop6`: how far its state still counts. -/
@[fsym_inv] def climb.loop6.meas (s : climbLocals) : Nat :=
  100 - s.dispatchValue6.toNat

/-- The invariant of `climb.loop6`, a machine whose state counts up, by what `climbLeft` says is left. `s0` holds the locals at loop entry. -/
@[fsym_inv] def climb.loop6.inv (s0 s : climbLocals) : FAssn :=
  ⟪s0.dispatchValue6.toNat ≤ s.dispatchValue6.toNat ∧
      s.dispatchValue6.toNat ≤ 100 ∧
      s.local3 = s.dispatchValue6 ∧
      (s.total.toNat + climbLeft s.dispatchValue6) % 2 ^ 64 = (s0.total.toNat + climbLeft s0.dispatchValue6) % 2 ^ 64⟫

/-- The exit of `climb.loop6`: nothing is left to compute. -/
@[fsym_inv] def climb.loop6.post (s0 : climbLocals) (r : climbExit × climbLocals) : FAssn :=
  ⟪s0.dispatchValue6.toNat ≤ r.snd.dispatchValue6.toNat ∧
      r.snd.dispatchValue6.toNat ≤ 100 ∧
      (match r.1 with
      | .br5 v => v.toNat = (s0.total.toNat + climbLeft s0.dispatchValue6) % 2 ^ 64
      | _ => False)⟫

/-- The rank of a state of `double.loop5`: the longest way from it by transitions that pass no item. -/
def double.loop5.rank : Phase → Nat
  | Phase.ask => 1
  | Phase.take => 0
  | Phase.stop => 0

/-- The measure of `double.loop5`: the items left, and among states that pass none their rank. -/
@[fsym_inv] def double.loop5.meas (s : doubleLocals) : Nat :=
  2 * (s.left.toNat) + double.loop5.rank s.dispatchValue5

/-- The invariant of `double.loop5`, a machine of 3 states, by what `doubleLeft` says is left. `s0` holds the locals at loop entry. -/
@[fsym_inv] def double.loop5.inv (s0 s : doubleLocals) : FAssn :=
  ⟪s.left.toNat ≤ s0.left.toNat ∧
      (s.dispatchValue5 = Phase.take → (s.left == 0) = false) ∧
      (s.dispatchValue5 = Phase.stop → (s.left == 0) = true) ∧
      double.loop5.meas s = 2 * (s.left.toNat) + double.loop5.rank s.dispatchValue5 ∧
      (s.sum.toNat + doubleLeft s.dispatchValue5 s.left.toNat) % 2 ^ 32 = (s0.sum.toNat + doubleLeft s0.dispatchValue5 s0.left.toNat) % 2 ^ 32⟫

/-- The exit of `double.loop5`: nothing is left to compute. -/
@[fsym_inv] def double.loop5.post (s0 : doubleLocals) (r : doubleExit × doubleLocals) : FAssn :=
  ⟪r.snd.left.toNat ≤ s0.left.toNat ∧
      (match r.1 with
      | .ret v => v.toNat = (s0.sum.toNat + doubleLeft s0.dispatchValue5 s0.left.toNat) % 2 ^ 32
      | _ => False)⟫

/-- The rank of a state of `follow.loop10`: the longest way from it by transitions that pass no item. -/
def follow.loop10.rank (k : BitVec 8) : Nat :=
  if k = 0 then 0 else 1

/-- The measure of `follow.loop10`: the items left, and among states that pass none their rank. -/
@[fsym_inv] def follow.loop10.meas (i4 : Slice) (s : followLocals) : Nat :=
  2 * (i4.len.toNat - s.i.toNat) + follow.loop10.rank s.dispatchValue10 % 2

/-- The invariant of `follow.loop10`, a machine of 1 states, by what `followLeft` says is left. `s0` holds the locals at loop entry. -/
@[fsym_inv] def follow.loop10.inv (i4 : Slice) (xs : List (BitVec 8)) (s0 s : followLocals) : FAssn :=
  ⟪i4.len.toNat = xs.length ∧
      s0.i.toNat ≤ s.i.toNat ∧
      s.i.toNat ≤ i4.len.toNat ∧
      Pending (fun l => (s.count.toNat + followLeft s.dispatchValue10 l) % 2 ^ 32) xs ((s0.count.toNat + followLeft s0.dispatchValue10 (List.drop s0.i.toNat xs)) % 2 ^ 32) s.i.toNat⟫ ⋆
    up (arr i4.ptr xs) ⋆
    plain

/-- The exit of `follow.loop10`: nothing is left to compute. -/
@[fsym_inv] def follow.loop10.post (i4 : Slice) (xs : List (BitVec 8)) (s0 : followLocals) (r : followExit × followLocals) : FAssn :=
  ⟪s0.i.toNat ≤ r.snd.i.toNat ∧
      r.snd.i.toNat ≤ i4.len.toNat ∧
      r.1 = followExit.br9 ∧
      Pending (fun l => r.snd.count.toNat) xs ((s0.count.toNat + followLeft s0.dispatchValue10 (List.drop s0.i.toNat xs)) % 2 ^ 32) r.snd.i.toNat⟫ ⋆
    up (arr i4.ptr xs) ⋆
    plain

/-- The rank of a state of `laps.loop5`: the longest way from it by transitions that pass no item. -/
def laps.loop5.rank : Lap → Nat
  | Lap.count => 1
  | Lap.done => 0

/-- The measure of `laps.loop5`: the items left, and among states that pass none their rank. -/
@[fsym_inv] def laps.loop5.meas (s : lapsLocals) : Nat :=
  laps.loop5.rank s.dispatchValue5 % 2

/-- The invariant of `laps.loop5`, a machine of 2 states, by what `lapsLeft` says is left. `s0` holds the locals at loop entry. -/
@[fsym_inv] def laps.loop5.inv (s0 s : lapsLocals) : FAssn :=
  ⟪laps.loop5.meas s = laps.loop5.rank s.dispatchValue5 % 2 ∧
      (s.acc.toNat + lapsLeft s.dispatchValue5 s.remaining) % 2 ^ 8 = (s0.acc.toNat + lapsLeft s0.dispatchValue5 s0.remaining) % 2 ^ 8⟫

/-- The exit of `laps.loop5`: nothing is left to compute. -/
@[fsym_inv] def laps.loop5.post (s0 : lapsLocals) (r : lapsExit × lapsLocals) : FAssn :=
  ⟪(match r.1 with
      | .ret v => v.toNat = (s0.acc.toNat + lapsLeft s0.dispatchValue5 s0.remaining) % 2 ^ 8
      | _ => False)⟫

/-- The measure of `laps.loop9`: how far its state still counts. -/
@[fsym_inv] def laps.loop9.meas (s : lapsLocals) : Nat :=
  s.dispatchValue9.toNat

/-- The invariant of `laps.loop9`, a machine whose state counts down, by what `lapLeft` says is left. `s0` holds the locals at loop entry. -/
@[fsym_inv] def laps.loop9.inv (s0 s : lapsLocals) : FAssn :=
  ⟪s.dispatchValue9.toNat ≤ s0.dispatchValue9.toNat ∧
      s.dispatchValue5 = s0.dispatchValue5 ∧
      s.remaining = s.dispatchValue9 ∧
      (s.acc.toNat + lapLeft s.dispatchValue9) % 2 ^ 8 = (s0.acc.toNat + lapLeft s0.dispatchValue9) % 2 ^ 8⟫

/-- The exit of `laps.loop9`: nothing is left to compute. -/
@[fsym_inv] def laps.loop9.post (s0 : lapsLocals) (r : lapsExit × lapsLocals) : FAssn :=
  ⟪r.snd.dispatchValue9.toNat ≤ s0.dispatchValue9.toNat ∧
      r.2.dispatchValue5 = s0.dispatchValue5 ∧
      (match r.1 with
      | .dispatch5 v => (v = Lap.done) ∧ (r.snd.acc.toNat + lapsLeft v r.snd.remaining) % 2 ^ 8 = (s0.acc.toNat + lapLeft s0.dispatchValue9) % 2 ^ 8
      | _ => False)⟫

/-- The rank of a state of `strings.loop10`: the longest way from it by transitions that pass no item. -/
def strings.loop10.rank : Text → Nat
  | Text.text => 1
  | Text.end => 0

/-- The measure of `strings.loop10`: the items left, and among states that pass none their rank. -/
@[fsym_inv] def strings.loop10.meas (i4 : Slice) (s : stringsLocals) : Nat :=
  2 * (i4.len.toNat - s.i.toNat) + strings.loop10.rank s.dispatchValue10 % 2

/-- The invariant of `strings.loop10`, a machine of 2 states, by what `stringsLeft` says is left. `s0` holds the locals at loop entry. -/
@[fsym_inv] def strings.loop10.inv (i4 : Slice) (xs : List (BitVec 8)) (s0 s : stringsLocals) : FAssn :=
  ⟪i4.len.toNat = xs.length ∧
      s0.count.toNat + stringsLeft s0.dispatchValue10 (List.drop s0.i.toNat xs) < 2 ^ 32 ∧
      s0.i.toNat ≤ s.i.toNat ∧
      s.i.toNat ≤ i4.len.toNat ∧
      strings.loop10.meas i4 s = 2 * (i4.len.toNat - s.i.toNat) + strings.loop10.rank s.dispatchValue10 % 2 ∧
      Due (fun l => s.count.toNat + stringsLeft s.dispatchValue10 l) xs (s0.count.toNat + stringsLeft s0.dispatchValue10 (List.drop s0.i.toNat xs)) s.i.toNat ∧
      Pending (fun l => s.count.toNat + stringsLeft s.dispatchValue10 l) xs (s0.count.toNat + stringsLeft s0.dispatchValue10 (List.drop s0.i.toNat xs)) s.i.toNat⟫ ⋆
    up (arr i4.ptr xs) ⋆
    plain

/-- The exit of `strings.loop10`: nothing is left to compute. -/
@[fsym_inv] def strings.loop10.post (i4 : Slice) (xs : List (BitVec 8)) (s0 : stringsLocals) (r : stringsExit × stringsLocals) : FAssn :=
  ⟪s0.i.toNat ≤ r.snd.i.toNat ∧
      r.snd.i.toNat ≤ i4.len.toNat ∧
      r.1 = stringsExit.br9 ∧
      Pending (fun l => r.snd.count.toNat) xs (s0.count.toNat + stringsLeft s0.dispatchValue10 (List.drop s0.i.toNat xs)) r.snd.i.toNat⟫ ⋆
    up (arr i4.ptr xs) ⋆
    plain

/-- The rank of a state of `strings.loop39`: the longest way from it by transitions that pass no item. -/
def strings.loop39.rank : Str → Nat
  | Str.body => 0
  | Str.escape => 0

/-- The measure of `strings.loop39`: the items left, and among states that pass none their rank. -/
@[fsym_inv] def strings.loop39.meas (i4 : Slice) (s : stringsLocals) : Nat :=
  (i4.len.toNat - s.i.toNat) + strings.loop39.rank s.dispatchValue39

/-- The invariant of `strings.loop39`, a machine of 2 states, by what `stringLeft` says is left. `s0` holds the locals at loop entry. -/
@[fsym_inv] def strings.loop39.inv (i4 : Slice) (xs : List (BitVec 8)) (s0 s : stringsLocals) : FAssn :=
  ⟪i4.len.toNat = xs.length ∧
      s0.count.toNat + stringLeft s0.dispatchValue39 (List.drop s0.i.toNat xs) < 2 ^ 32 ∧
      s0.i.toNat ≤ s.i.toNat ∧
      s.i.toNat ≤ i4.len.toNat ∧
      s.dispatchValue10 = s0.dispatchValue10 ∧
      strings.loop39.meas i4 s = (i4.len.toNat - s.i.toNat) + strings.loop39.rank s.dispatchValue39 ∧
      Due (fun l => s.count.toNat + stringLeft s.dispatchValue39 l) xs (s0.count.toNat + stringLeft s0.dispatchValue39 (List.drop s0.i.toNat xs)) s.i.toNat ∧
      Pending (fun l => s.count.toNat + stringLeft s.dispatchValue39 l) xs (s0.count.toNat + stringLeft s0.dispatchValue39 (List.drop s0.i.toNat xs)) s.i.toNat⟫ ⋆
    up (arr i4.ptr xs) ⋆
    plain

/-- The exit of `strings.loop39`: nothing is left to compute. -/
@[fsym_inv] def strings.loop39.post (i4 : Slice) (xs : List (BitVec 8)) (s0 : stringsLocals) (r : stringsExit × stringsLocals) : FAssn :=
  ⟪s0.i.toNat ≤ r.snd.i.toNat ∧
      r.snd.i.toNat ≤ i4.len.toNat ∧
      r.2.dispatchValue10 = s0.dispatchValue10 ∧
      (match r.1 with
      | .dispatch10 v => (v = Text.end ∨ v = Text.text) ∧ Pending (fun l => r.snd.count.toNat + stringsLeft v l) xs (s0.count.toNat + stringLeft s0.dispatchValue39 (List.drop s0.i.toNat xs)) r.snd.i.toNat
      | _ => False)⟫ ⋆
    up (arr i4.ptr xs) ⋆
    plain

/-- The measure of `thrice.loop6`: how far its state still counts. -/
@[fsym_inv] def thrice.loop6.meas (s : thriceLocals) : Nat :=
  s.dispatchValue6.toNat

/-- The invariant of `thrice.loop6`, a machine whose state counts down, by what `thriceLeft` says is left. `s0` holds the locals at loop entry. -/
@[fsym_inv] def thrice.loop6.inv (s0 s : thriceLocals) : FAssn :=
  ⟪s.dispatchValue6.toNat ≤ s0.dispatchValue6.toNat ∧
      s.local3 = s.dispatchValue6 ∧
      (s.total.toNat + thriceLeft s.dispatchValue6) % 2 ^ 32 = (s0.total.toNat + thriceLeft s0.dispatchValue6) % 2 ^ 32⟫

/-- The exit of `thrice.loop6`: nothing is left to compute. -/
@[fsym_inv] def thrice.loop6.post (s0 : thriceLocals) (r : thriceExit × thriceLocals) : FAssn :=
  ⟪r.snd.dispatchValue6.toNat ≤ s0.dispatchValue6.toNat ∧
      r.1 = thriceExit.br5 ∧
      r.snd.total.toNat = (s0.total.toNat + thriceLeft s0.dispatchValue6) % 2 ^ 32⟫

/-- The rank of a state of `words.loop10`: the longest way from it by transitions that pass no item. -/
def words.loop10.rank : Word → Nat
  | Word.gap => 1
  | Word.word => 2
  | Word.done => 0

/-- The measure of `words.loop10`: the items left, and among states that pass none their rank. -/
@[fsym_inv] def words.loop10.meas (i4 : Slice) (s : wordsLocals) : Nat :=
  3 * (i4.len.toNat - s.i.toNat) + words.loop10.rank s.dispatchValue10

/-- The invariant of `words.loop10`, a machine of 3 states, by what `wordsLeft` says is left. `s0` holds the locals at loop entry. -/
@[fsym_inv] def words.loop10.inv (i4 : Slice) (xs : List (BitVec 8)) (s0 s : wordsLocals) : FAssn :=
  ⟪i4.len.toNat = xs.length ∧
      s0.i.toNat ≤ s.i.toNat ∧
      s.i.toNat ≤ i4.len.toNat ∧
      (s.dispatchValue10 = Word.done → (s.i == i4.len) = true) ∧
      words.loop10.meas i4 s = 3 * (i4.len.toNat - s.i.toNat) + words.loop10.rank s.dispatchValue10 ∧
      Pending (fun l => (s.count.toNat + wordsLeft s.dispatchValue10 l) % 2 ^ 32) xs ((s0.count.toNat + wordsLeft s0.dispatchValue10 (List.drop s0.i.toNat xs)) % 2 ^ 32) s.i.toNat⟫ ⋆
    up (arr i4.ptr xs) ⋆
    plain

/-- The exit of `words.loop10`: nothing is left to compute. -/
@[fsym_inv] def words.loop10.post (i4 : Slice) (xs : List (BitVec 8)) (s0 : wordsLocals) (r : wordsExit × wordsLocals) : FAssn :=
  ⟪s0.i.toNat ≤ r.snd.i.toNat ∧
      r.snd.i.toNat ≤ i4.len.toNat ∧
      r.1 = wordsExit.br9 ∧
      Pending (fun l => r.snd.count.toNat) xs ((s0.count.toNat + wordsLeft s0.dispatchValue10 (List.drop s0.i.toNat xs)) % 2 ^ 32) r.snd.i.toNat⟫ ⋆
    up (arr i4.ptr xs) ⋆
    plain

end Switch
