-- air2lean-invgen: {"contracts":["Upto.PumpStmt","Upto.SeekStmt","Upto.SendAllStmt","Upto.PumpFromStmt","Upto.PumpThenStmt","Upto.PumpAnyStmt","Upto.PumpMoreStmt","Upto.tick_spec","Upto.attempt_spec","Upto.send_spec"],"generator":{"lean":"4.34.0","modules":[["Air2Lean.InvGen","b06c3d5b71bef7b4c0f552f56823b9fce337959d56d7bfd56a3717212ffe4c7f"],["Air2Lean.InvGenBranch","d112dd8efbc64a6d0e1e25aabcff21245a651a031e92df753fec399a988bdd7f"],["Air2Lean.InvGenCalls","f19cf8d89727aff8052c11015bcf130ff2945a15071861d30c2cab00fadfded9"],["Air2Lean.InvGenConsume","9020c25450f0d7b40d1df5029457496c11237016d2263aeca15b6c3b382a09be"],["Air2Lean.InvGenContents","448ba748169bb86afb54b1ad5355045066e0d1e7b5caf5b366eff7d8f2895a68"],["Air2Lean.InvGenCount","33ccfbce3741b5a69001a87a3606f4d81d6ad2f5517fd3a95a966a35bfac3c20"],["Air2Lean.InvGenCountProtocol","31686dbae7f2574026b115022efeebb1a33313b8337804ef748810683f1e6d7b"],["Air2Lean.InvGenDigest","96b117bde5e31649cddd55a1231a07225b7080bf4f6859d29432f184129e311d"],["Air2Lean.InvGenFollow","9a735076460f6e4f75d47a4070229abb415f8d0f027ea80080676c410f97dbda"],["Air2Lean.InvGenHeap","030e78236978c2d5f7ee3845a6749fe1a5bcf143fb52e410f0000ae4055289f7"],["Air2Lean.InvGenIndexed","b3d01d1f24c985d26a358cc228b1703c216ac7d94b8bb702a6fdf7705fb8af8b"],["Air2Lean.InvGenKeep","5f700d2b948c5a26403d33893585e5295e63c0cc127986e521a659393a8a9f72"],["Air2Lean.InvGenMain","67f90f89e591b5e4a6c457785450e568f3a923408e8d82b36ed49dd67768bc92"],["Air2Lean.InvGenOffer","2f0cc2afa5eacb1be68ea92c8d154bea4f80aeba8819c43c9469d122a38c2ce5"],["Air2Lean.InvGenProtocol","ed88fd5e4c036d33a75c6b9e341847513d077f13c9d6dce99f6857292691e078"],["Air2Lean.InvGenRetry","c6790d7e6de46d842c2b503eb458d2de2f8c4e02c6c40eea82170e6ee50315ed"],["Air2Lean.InvGenState","f8d28c56ab62ff5da1eb5ecf29ababce95994260cbf98de12d4d3f24aeced846"],["Air2Lean.InvGenSwap","2693bdc6f52d10172b6aa17a4bb5364e5087bd1205f8d8308d6d80033cecac5b"],["Air2Lean.InvGenSwept","0bf02c342b7e9dfef30c83d3dd9bef09ebfa51cdac141451f766f03b85b18433"],["Air2Lean.InvGenSwitch","9e624e62b2a0e9c0aee2fc9c143c53e1e730be823e40e3629bba4cede1d97e9a"],["Air2Lean.InvGenValue","75c6ffa4cdc0dc5825e4afd5ec72d04d7662725a396503283a77ec1f9f4291c4"],["Air2Lean.InvGenWait","1db6d200bf88be0bbfd6dce45f8bf2b6f97099deb9d1fda8225308bdc8868900"],["Air2Lean.Names","ff001de88890760c80567d0faf573fc992039986507cc2e6eba9c2490f11bf61"],["Air2Lean.Revision","0abdb80bf11b8b7e1b0820755e2015f43cce91c00db65dd085b2a8afa6e65f8c"]],"revision":"a32b64d43eac7fbf6e2f75356e6025f8de7dd06fdfa1eaf83bb12e020a4cd9ab"},"inputs":[["tests/roadmap/loop-tactics/upto/variants/0.16.0/Upto/Gen.lean","8c1c649e7ca1f7c3cba9d2761b53c44a0a7efb47bad01dd8edcd50dd762a4457"],["tests/roadmap/loop-tactics/upto/UptoSpec.lean","efaeea7315906b5cb3985b603266de80401f62258736c798bf70e144b967a8e0"]],"loops":[{"credits":{"none":"the statement counts no steps"},"family":"count","fingerprint":"bfa0813fa2a4e01cd03d4b55d257ace8015e6e6fb0c500c00b93d2c8d9a3d84e","function":"pump","loop":"pump.loop5","pruned":[]},{"fingerprint":"d2c1668c7dad0a2b59741aac90a3e0ed00b6a787832aa482be85a54aca41cc12","function":"pumpAny","loop":"pumpAny.loop5","none":"the postcondition of `Upto.PumpAnyStmt` does not depend on the number of iterations `n'`"},{"fingerprint":"cc0b2d9d077d95aeeca8915ac3d45fc8a2bd25a45045e6a096c67e3af30bdc16","function":"pumpFrom","loop":"pumpFrom.loop5","none":"the count `i` starts at `(1 : BitVec (32 : Nat))`, not at 0"},{"fingerprint":"04b8dadfab394adf58cfce60af012140281fa16a165fb51d23311094114ba5f3","function":"pumpMore","loop":"pumpMore.loop5","none":"the walk of `pumpMore` with the postcondition of `Upto.PumpMoreStmt` at the count leaves `FLogic.total.T (up (pts p 4 c) ⋆ plain)\n  (do\n    let x ← StateT.run (loop (loop5 p n') again5) { i := 0#32 }\n    let e ←\n      (fun x => x.fst) <$>\n          StateT.run\n            (match x.fst with\n            | pumpMoreExit.br4 => pure pumpMoreExit.ret\n            | e => pure e)\n            x.snd\n    match e with\n      | pumpMoreExit.ret => pure ()\n      | x => throw Error.panic)\n  fun x => ex fun c' => ⟪Ran c (n'.toNat + 1) c'⟫ ⋆ up (pts p 4 c') ⋆ plain` (invariant_not_established)"},{"fingerprint":"11de7a6abfb430a23d81633e1c2fa5b94dd15330e18cf18c8d3e5920e89797c9","function":"pumpThen","loop":"pumpThen.loop5","none":"a function that does more after the loop than return"},{"credits":{"none":"the statement counts no steps"},"family":"count","fingerprint":"4c4874d25d22eb1c7ceb030e46f40fbd60ac77f1fff3cb7ab276459a71858447","function":"seek","loop":"seek.loop5","pruned":[]},{"credits":{"none":"the statement counts no steps"},"family":"count","fingerprint":"e53671e18a95ac78bd2529add94907052468494993ca49f06c0eee053f8d8758","function":"sendAll","loop":"sendAll.loop6","pruned":[]}],"module":"Upto.Gen","namespace":"Upto","output":"633f74a300edbd398b3ba7350c55b494a947c9bebe9bb7dea2a4be31ce067064","specs":["UptoSpec"],"version":3}
import Upto.Gen
import UptoSpec
import ZigLean.Sep.Core.Ghost
import ZigLean.Sep.Fsym.AutoAttr
import ZigLean.Sep.Inv.ListSeg

/-!
Generated by `air2lean-invgen` (`docs/invariant-synthesis.md`) from `Upto.Gen`: do not edit.
Untrusted: the proofs that use these definitions are checked by the kernel.
-/

set_option linter.unusedVariables false

namespace Upto
open Zig Zig Zig.FAssn

/-- The invariant of `pump.loop5`, a loop that counts `i`: the postcondition of `PumpStmt`
for as many iterations as are done. -/
@[fsym_inv] def pump.loop5.inv (p0 : Ptr) (p1 : BitVec 32) (c : BitVec 32) (s0 s : pumpLocals) : FAssn :=
  FAssn.ex fun c' : BitVec 32 =>
  ⟪s.i.toNat ≤ p1.toNat ∧
      Ran c s.i.toNat c'⟫ ⋆
    up (pts p0 4 c') ⋆
    plain

/-- The iterations of `pump.loop5` that are left. -/
@[fsym_inv] def pump.loop5.meas (p0 : Ptr) (p1 : BitVec 32) (c : BitVec 32) (s : pumpLocals) : Nat :=
  p1.toNat - s.i.toNat

/-- The exits of `pump.loop5`: the postcondition of `PumpStmt` at the value that the function returns. -/
@[fsym_inv] def pump.loop5.post (p0 : Ptr) (p1 : BitVec 32) (c : BitVec 32) (s0 : pumpLocals) (r : pumpExit × pumpLocals) : FAssn :=
  match r.1 with
  | .ret =>
    FAssn.ex fun c' : BitVec 32 =>
    ⟪Ran c p1.toNat c'⟫ ⋆
      up (pts p0 4 c') ⋆
      plain
  | .br4 =>
    FAssn.ex fun c' : BitVec 32 =>
    ⟪Ran c p1.toNat c'⟫ ⋆
      up (pts p0 4 c') ⋆
      plain
  | _ => ⟪False⟫

/-- The invariant of `seek.loop5`, a loop that counts `i`: the postcondition of `SeekStmt`
for as many iterations as are done. -/
@[fsym_inv] def seek.loop5.inv (p0 : Ptr) (p1 : BitVec 32) (c : BitVec 32) (s0 s : seekLocals) : FAssn :=
  FAssn.ex fun c' : BitVec 32 =>
  ⟪s.i.toNat ≤ p1.toNat ∧
      Sought c s.i.toNat false c'⟫ ⋆
    up (pts p0 4 c') ⋆
    plain

/-- The iterations of `seek.loop5` that are left. -/
@[fsym_inv] def seek.loop5.meas (p0 : Ptr) (p1 : BitVec 32) (c : BitVec 32) (s : seekLocals) : Nat :=
  p1.toNat - s.i.toNat

/-- The exits of `seek.loop5`: the postcondition of `SeekStmt` at the value that the function returns. -/
@[fsym_inv] def seek.loop5.post (p0 : Ptr) (p1 : BitVec 32) (c : BitVec 32) (s0 : seekLocals) (r : seekExit × seekLocals) : FAssn :=
  match r.1 with
  | .ret v =>
    FAssn.ex fun c' : BitVec 32 =>
    ⟪Sought c p1.toNat v c'⟫ ⋆
      up (pts p0 4 c') ⋆
      plain
  | .br4 =>
    FAssn.ex fun c' : BitVec 32 =>
    ⟪Sought c p1.toNat false c'⟫ ⋆
      up (pts p0 4 c') ⋆
      plain
  | _ => ⟪False⟫

/-- The invariant of `sendAll.loop6`, a loop that counts `i`: the postcondition of `SendAllStmt`
for as many iterations as are done. -/
@[fsym_inv] def sendAll.loop6.inv (p0 : Ptr) (p1 : Ptr) (p2 : Slice) (ys' : List (BitVec 32)) (c : BitVec 32) (k : Nat) (s0 s : sendAllLocals) : FAssn :=
  FAssn.ex fun c' : BitVec 32 =>
  ⟪s.i.toNat ≤ p2.len.toNat ∧
      s.i.toNat ≤ Min.min ys'.length k ∧
      Sent c (List.take s.i.toNat ys') c'⟫ ⋆
    Port p0 p1 c' s.i.toNat k ⋆
    up (arr p2.ptr ys') ⋆
    plain

/-- The iterations of `sendAll.loop6` that are left. -/
@[fsym_inv] def sendAll.loop6.meas (p0 : Ptr) (p1 : Ptr) (p2 : Slice) (ys' : List (BitVec 32)) (c : BitVec 32) (k : Nat) (s : sendAllLocals) : Nat :=
  p2.len.toNat - s.i.toNat

/-- The exits of `sendAll.loop6`: the postcondition of `SendAllStmt` at the value that the function returns. -/
@[fsym_inv] def sendAll.loop6.post (p0 : Ptr) (p1 : Ptr) (p2 : Slice) (ys' : List (BitVec 32)) (c : BitVec 32) (k : Nat) (s0 : sendAllLocals) (r : sendAllExit × sendAllLocals) : FAssn :=
  match r.1 with
  | .ret v =>
    FAssn.ex fun c' : BitVec 32 =>
    ⟪v.toNat = Min.min ys'.length k ∧
        Sent c (List.take v.toNat ys') c'⟫ ⋆
      Port p0 p1 c' v.toNat k ⋆
      up (arr p2.ptr ys') ⋆
      plain
  | .br5 =>
    FAssn.ex fun c' : BitVec 32 =>
    ⟪r.snd.i.toNat = Min.min ys'.length k ∧
        Sent c (List.take r.snd.i.toNat ys') c'⟫ ⋆
      Port p0 p1 c' r.snd.i.toNat k ⋆
      up (arr p2.ptr ys') ⋆
      plain
  | _ => ⟪False⟫

end Upto
