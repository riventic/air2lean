-- air2lean-invgen: {"contracts":["Sweep.add_spec","Sweep.halve_spec","Sweep.clear_spec","Sweep.fitted"],"generator":{"lean":"4.34.0","modules":[["Air2Lean.InvGen","b06c3d5b71bef7b4c0f552f56823b9fce337959d56d7bfd56a3717212ffe4c7f"],["Air2Lean.InvGenBranch","d112dd8efbc64a6d0e1e25aabcff21245a651a031e92df753fec399a988bdd7f"],["Air2Lean.InvGenCalls","f19cf8d89727aff8052c11015bcf130ff2945a15071861d30c2cab00fadfded9"],["Air2Lean.InvGenConsume","9020c25450f0d7b40d1df5029457496c11237016d2263aeca15b6c3b382a09be"],["Air2Lean.InvGenContents","448ba748169bb86afb54b1ad5355045066e0d1e7b5caf5b366eff7d8f2895a68"],["Air2Lean.InvGenCount","33ccfbce3741b5a69001a87a3606f4d81d6ad2f5517fd3a95a966a35bfac3c20"],["Air2Lean.InvGenCountProtocol","31686dbae7f2574026b115022efeebb1a33313b8337804ef748810683f1e6d7b"],["Air2Lean.InvGenDigest","96b117bde5e31649cddd55a1231a07225b7080bf4f6859d29432f184129e311d"],["Air2Lean.InvGenFollow","9a735076460f6e4f75d47a4070229abb415f8d0f027ea80080676c410f97dbda"],["Air2Lean.InvGenHeap","030e78236978c2d5f7ee3845a6749fe1a5bcf143fb52e410f0000ae4055289f7"],["Air2Lean.InvGenIndexed","b3d01d1f24c985d26a358cc228b1703c216ac7d94b8bb702a6fdf7705fb8af8b"],["Air2Lean.InvGenKeep","5f700d2b948c5a26403d33893585e5295e63c0cc127986e521a659393a8a9f72"],["Air2Lean.InvGenMain","67f90f89e591b5e4a6c457785450e568f3a923408e8d82b36ed49dd67768bc92"],["Air2Lean.InvGenOffer","2f0cc2afa5eacb1be68ea92c8d154bea4f80aeba8819c43c9469d122a38c2ce5"],["Air2Lean.InvGenProtocol","ed88fd5e4c036d33a75c6b9e341847513d077f13c9d6dce99f6857292691e078"],["Air2Lean.InvGenRetry","c6790d7e6de46d842c2b503eb458d2de2f8c4e02c6c40eea82170e6ee50315ed"],["Air2Lean.InvGenState","f8d28c56ab62ff5da1eb5ecf29ababce95994260cbf98de12d4d3f24aeced846"],["Air2Lean.InvGenSwap","2693bdc6f52d10172b6aa17a4bb5364e5087bd1205f8d8308d6d80033cecac5b"],["Air2Lean.InvGenSwept","0bf02c342b7e9dfef30c83d3dd9bef09ebfa51cdac141451f766f03b85b18433"],["Air2Lean.InvGenSwitch","9e624e62b2a0e9c0aee2fc9c143c53e1e730be823e40e3629bba4cede1d97e9a"],["Air2Lean.InvGenValue","75c6ffa4cdc0dc5825e4afd5ec72d04d7662725a396503283a77ec1f9f4291c4"],["Air2Lean.InvGenWait","1db6d200bf88be0bbfd6dce45f8bf2b6f97099deb9d1fda8225308bdc8868900"],["Air2Lean.Names","ff001de88890760c80567d0faf573fc992039986507cc2e6eba9c2490f11bf61"],["Air2Lean.Revision","0abdb80bf11b8b7e1b0820755e2015f43cce91c00db65dd085b2a8afa6e65f8c"]],"revision":"a32b64d43eac7fbf6e2f75356e6025f8de7dd06fdfa1eaf83bb12e020a4cd9ab"},"inputs":[["tests/roadmap/loop-tactics/sweep/variants/0.16.0/Sweep/Gen.lean","379d0837f8c17f3e89d3e3e94ced2d6fbe226aee2cb30195d55cfcdb4824e9f3"],["tests/roadmap/loop-tactics/sweep/SweepSpec.lean","7391790e9f75c48e72f16e1905677adad1deba15943a7ba3a0281689b0c28ef9"]],"loops":[{"credits":{"none":"the contracts of the calls state no count of steps"},"family":"sweep","fingerprint":"fa14cadeba3e5fa9b5a425a9015f9c4bcd2c2abbfc6efb4b61dec051026007df","function":"addAll","loop":"addAll.loop9","pruned":[]},{"fingerprint":"406cd46bb942d4f4183fbc4065ca44b15b13bb38ded4765d5f8183a67db8439e","function":"addInto","loop":"addInto.loop8","none":"`up (pts p0 4 v)` is not about the item, and the iteration changes it"},{"fingerprint":"a439613d498c5a630621f6a720feba93a34dbade4275dd23f821bfb97c296444","function":"addUntil","loop":"addUntil.loop8","none":"an exit before the last item (`break`, `return`): the items from the index `local5` on are not handled"},{"credits":{"none":"the contracts of the calls state no count of steps"},"family":"sweep","fingerprint":"3302b8ee23fa6d229faa78a516fb1be9afbd2b3dcadc1d18f80b0c1579a1db1d","function":"averageAll","loop":"averageAll.loop8","pruned":[]},{"fingerprint":"35535ffd11b99a3c5e90e43523ce6face92b59bd6161f3d72dadeb020bc35dd4","function":"clearAll","loop":"clearAll.loop17","none":"a node store outside the reversal"},{"credits":{"none":"the contracts of the calls state no count of steps"},"family":"sweep","fingerprint":"35535ffd11b99a3c5e90e43523ce6face92b59bd6161f3d72dadeb020bc35dd4","function":"clearAll","loop":"clearAll.loop7","pruned":[]},{"credits":{"none":"the contracts of the calls state no count of steps"},"family":"sweep","fingerprint":"80a301c19a70dc81d1a639bc4b3ba571b9f1f5662d1a76c24f227ddac8a85d6a","function":"fitAll","loop":"fitAll.loop13","pruned":[]},{"fingerprint":"80541c65fedcfb283852fb05673c700d7726567edef36b35caaa3694298c8c9b","function":"fitLast","loop":"fitLast.loop13","none":"an iteration does not make `Sweep.fitted` of its item (each way through it must, and an iteration may change `ok` only as its `weaker` allows): `EUpd\n  (up (pts i6[s.local10.toNat] 4 i7[s.local10.toNat]) ⋆\n    plain ⋆\n      spent 1 ⋆\n        firstItems (fitted.done s.ok (fun i h => (i6[i], i7[i])) #v[{ val := g0 }, { val := g1 }, { val := g2 }])\n            (itemsTo 3 s.local10.toNat) ⋆\n          nextItems (before i6 i7 #v[{ val := g0 }, { val := g1 }, { val := g2 }]) (s.local10.toNat + 1)\n            (itemsFrom 3 (s.local10.toNat + 1)))\n …` (postcondition_not_proved)"}],"module":"Sweep.Gen","namespace":"Sweep","output":"32c87dad07833af2075af8c6b5c59359882bd627491e7f7410c00af21ece9394","specs":["SweepSpec"],"version":3}
import Sweep.Gen
import SweepSpec
import ZigLean.Sep.Inv.Swept
import ZigLean.Sep.Core.Ghost
import ZigLean.Sep.Fsym.AutoAttr
import ZigLean.Sep.Inv.ListSeg

/-!
Generated by `air2lean-invgen` (`docs/invariant-synthesis.md`) from `Sweep.Gen`: do not edit.
Untrusted: the proofs that use these definitions are checked by the kernel.
-/

set_option linter.unusedVariables false

namespace Sweep
open Zig Zig Zig.FAssn

/-- Item `i` of `addAll.loop9` before the loop handles it: what `add_spec` requires. -/
def addAll.loop9.before (p4 : BitVec 32) (i5 : Vector Ptr 4) (vs : Vector (ItemGhost (BitVec 32)) 4) (i : Nat) : FAssn :=
  inBounds 4 i fun h =>
  up (pts i5[i] 4 vs[i].val)

/-- Item `i` of `addAll.loop9` once the loop has handled it: what `add_spec` leaves. -/
def addAll.loop9.after (p4 : BitVec 32) (i5 : Vector Ptr 4) (vs : Vector (ItemGhost (BitVec 32)) 4) (i : Nat) : FAssn :=
  inBounds 4 i fun h =>
  up (pts i5[i] 4 (addWrap vs[i].val p4))

/-- The invariant of `addAll.loop9`, a loop over 4 items: `addAll.loop9.after` of the ones below `local6`,
`addAll.loop9.before` of the others. `s0` holds the locals at loop entry. -/
@[fsym_inv] def addAll.loop9.inv (p4 : BitVec 32) (i5 : Vector Ptr 4) (v0 v1 v2 v3 : BitVec 32) (s0 s : addAllLocals) : FAssn :=
  ⟪s.local6.toNat ≤ 4⟫ ⋆
    swept 4 (addAll.loop9.after p4 i5 #v[⟨v0⟩, ⟨v1⟩, ⟨v2⟩, ⟨v3⟩]) (addAll.loop9.before p4 i5 #v[⟨v0⟩, ⟨v1⟩, ⟨v2⟩, ⟨v3⟩]) s.local6.toNat ⋆
    plain

/-- The exit of `addAll.loop9`: every item handled. -/
@[fsym_inv] def addAll.loop9.post (p4 : BitVec 32) (i5 : Vector Ptr 4) (v0 v1 v2 v3 : BitVec 32) (s0 : addAllLocals) (r : addAllExit × addAllLocals) : FAssn :=
  ⟪r.1 = addAllExit.br8 ∧
      r.2.local6.toNat = 4⟫ ⋆
    sweptAll 4 (addAll.loop9.after p4 i5 #v[⟨v0⟩, ⟨v1⟩, ⟨v2⟩, ⟨v3⟩]) ⋆
    plain

/-- The measure of `addAll.loop9`: the items left. -/
@[fsym_inv] def addAll.loop9.meas (p4 : BitVec 32) (i5 : Vector Ptr 4) (s : addAllLocals) : Nat :=
  4 - s.local6.toNat

/-- Item `i` of `averageAll.loop8` before the loop handles it: what `add_spec`, `halve_spec` requires. -/
def averageAll.loop8.before (p3 : BitVec 32) (i4 : Vector Ptr 3) (vs : Vector (ItemGhost (BitVec 32)) 3) (i : Nat) : FAssn :=
  inBounds 3 i fun h =>
  up (pts i4[i] 4 vs[i].val)

/-- Item `i` of `averageAll.loop8` once the loop has handled it: what `add_spec`, `halve_spec` leaves. -/
def averageAll.loop8.after (p3 : BitVec 32) (i4 : Vector Ptr 3) (vs : Vector (ItemGhost (BitVec 32)) 3) (i : Nat) : FAssn :=
  inBounds 3 i fun h =>
  up (pts i4[i] 4 (addWrap vs[i].val p3 / 2))

/-- The invariant of `averageAll.loop8`, a loop over 3 items: `averageAll.loop8.after` of the ones below `local5`,
`averageAll.loop8.before` of the others. `s0` holds the locals at loop entry. -/
@[fsym_inv] def averageAll.loop8.inv (p3 : BitVec 32) (i4 : Vector Ptr 3) (v0 v1 v2 : BitVec 32) (s0 s : averageAllLocals) : FAssn :=
  ⟪s.local5.toNat ≤ 3⟫ ⋆
    swept 3 (averageAll.loop8.after p3 i4 #v[⟨v0⟩, ⟨v1⟩, ⟨v2⟩]) (averageAll.loop8.before p3 i4 #v[⟨v0⟩, ⟨v1⟩, ⟨v2⟩]) s.local5.toNat ⋆
    plain

/-- The exit of `averageAll.loop8`: every item handled. -/
@[fsym_inv] def averageAll.loop8.post (p3 : BitVec 32) (i4 : Vector Ptr 3) (v0 v1 v2 : BitVec 32) (s0 : averageAllLocals) (r : averageAllExit × averageAllLocals) : FAssn :=
  ⟪r.1 = averageAllExit.br7 ∧
      r.2.local5.toNat = 3⟫ ⋆
    sweptAll 3 (averageAll.loop8.after p3 i4 #v[⟨v0⟩, ⟨v1⟩, ⟨v2⟩]) ⋆
    plain

/-- The measure of `averageAll.loop8`: the items left. -/
@[fsym_inv] def averageAll.loop8.meas (p3 : BitVec 32) (i4 : Vector Ptr 3) (s : averageAllLocals) : Nat :=
  3 - s.local5.toNat

/-- Item `i` of `clearAll.loop7` before the loop handles it: what `clear_spec` requires. -/
def clearAll.loop7.before (i3 : Vector (Option Ptr) 3) (vss : Vector (ItemGhost (List (BitVec 32))) 3) (i : Nat) : FAssn :=
  inBounds 3 i fun h =>
  listSeg node i3[i] none vss[i].val

/-- Item `i` of `clearAll.loop7` once the loop has handled it: what `clear_spec` leaves. -/
def clearAll.loop7.after (i3 : Vector (Option Ptr) 3) (vss : Vector (ItemGhost (List (BitVec 32))) 3) (i : Nat) : FAssn :=
  inBounds 3 i fun h =>
  listSeg node i3[i] none (List.map (fun x => 0) vss[i].val)

/-- The invariant of `clearAll.loop7`, a loop over 3 items: `clearAll.loop7.after` of the ones below `local4`,
`clearAll.loop7.before` of the others. `s0` holds the locals at loop entry.
Nothing is said of `it`, which an iteration changes. -/
@[fsym_inv] def clearAll.loop7.inv (i3 : Vector (Option Ptr) 3) (vs0 vs1 vs2 : List (BitVec 32)) (s0 s : clearAllLocals) : FAssn :=
  ⟪s.local4.toNat ≤ 3⟫ ⋆
    swept 3 (clearAll.loop7.after i3 #v[⟨vs0⟩, ⟨vs1⟩, ⟨vs2⟩]) (clearAll.loop7.before i3 #v[⟨vs0⟩, ⟨vs1⟩, ⟨vs2⟩]) s.local4.toNat ⋆
    plain

/-- The exit of `clearAll.loop7`: every item handled. -/
@[fsym_inv] def clearAll.loop7.post (i3 : Vector (Option Ptr) 3) (vs0 vs1 vs2 : List (BitVec 32)) (s0 : clearAllLocals) (r : clearAllExit × clearAllLocals) : FAssn :=
  ⟪r.1 = clearAllExit.br6 ∧
      r.2.local4.toNat = 3⟫ ⋆
    sweptAll 3 (clearAll.loop7.after i3 #v[⟨vs0⟩, ⟨vs1⟩, ⟨vs2⟩]) ⋆
    plain

/-- The measure of `clearAll.loop7`: the items left. -/
@[fsym_inv] def clearAll.loop7.meas (i3 : Vector (Option Ptr) 3) (s : clearAllLocals) : Nat :=
  3 - s.local4.toNat

/-- Item `i` of `fitAll.loop13` before the loop handles it: `Sweep.fitted`'s. -/
def fitAll.loop13.before (i6 : Vector Ptr 3) (i7 : Vector (BitVec 32) 3) (gs : Vector (ItemGhost (BitVec 32)) 3) (i : Nat) : FAssn :=
  inBounds 3 i fun h =>
  fitted.before (i6[i], i7[i]) gs[i].val

/-- The invariant of `fitAll.loop13`, a loop over 3 items: what `Sweep.fitted` makes of the ones below `local10`,
`fitAll.loop13.before` of the others. `s0` holds the locals at loop entry. -/
@[fsym_inv] def fitAll.loop13.inv (i6 : Vector Ptr 3) (i7 : Vector (BitVec 32) 3) (g0 g1 g2 : BitVec 32) (s0 s : fitAllLocals) : FAssn :=
  ⟪s.local10.toNat ≤ 3⟫ ⋆
    swept 3 (fitted.done s.ok (fun i h => (i6[i], i7[i])) #v[⟨g0⟩, ⟨g1⟩, ⟨g2⟩]) (fitAll.loop13.before i6 i7 #v[⟨g0⟩, ⟨g1⟩, ⟨g2⟩]) s.local10.toNat ⋆
    plain

/-- The exit of `fitAll.loop13`: every item handled. -/
@[fsym_inv] def fitAll.loop13.post (i6 : Vector Ptr 3) (i7 : Vector (BitVec 32) 3) (g0 g1 g2 : BitVec 32) (s0 : fitAllLocals) (r : fitAllExit × fitAllLocals) : FAssn :=
  ⟪r.1 = fitAllExit.br12 ∧
      r.2.local10.toNat = 3⟫ ⋆
    sweptAll 3 (fitted.done r.2.ok (fun i h => (i6[i], i7[i])) #v[⟨g0⟩, ⟨g1⟩, ⟨g2⟩]) ⋆
    plain

end Sweep
