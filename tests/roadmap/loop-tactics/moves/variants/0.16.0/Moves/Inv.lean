-- air2lean-invgen: {"contracts":["Moves.popSum","Moves.pushSum","Moves.closes","Moves.rankSum","Moves.fillRank"],"generator":{"lean":"4.34.0","modules":[["Air2Lean.InvGen","b06c3d5b71bef7b4c0f552f56823b9fce337959d56d7bfd56a3717212ffe4c7f"],["Air2Lean.InvGenBranch","d112dd8efbc64a6d0e1e25aabcff21245a651a031e92df753fec399a988bdd7f"],["Air2Lean.InvGenCalls","f19cf8d89727aff8052c11015bcf130ff2945a15071861d30c2cab00fadfded9"],["Air2Lean.InvGenConsume","9020c25450f0d7b40d1df5029457496c11237016d2263aeca15b6c3b382a09be"],["Air2Lean.InvGenContents","448ba748169bb86afb54b1ad5355045066e0d1e7b5caf5b366eff7d8f2895a68"],["Air2Lean.InvGenCount","33ccfbce3741b5a69001a87a3606f4d81d6ad2f5517fd3a95a966a35bfac3c20"],["Air2Lean.InvGenCountProtocol","31686dbae7f2574026b115022efeebb1a33313b8337804ef748810683f1e6d7b"],["Air2Lean.InvGenDigest","96b117bde5e31649cddd55a1231a07225b7080bf4f6859d29432f184129e311d"],["Air2Lean.InvGenFollow","9a735076460f6e4f75d47a4070229abb415f8d0f027ea80080676c410f97dbda"],["Air2Lean.InvGenHeap","030e78236978c2d5f7ee3845a6749fe1a5bcf143fb52e410f0000ae4055289f7"],["Air2Lean.InvGenIndexed","b3d01d1f24c985d26a358cc228b1703c216ac7d94b8bb702a6fdf7705fb8af8b"],["Air2Lean.InvGenKeep","5f700d2b948c5a26403d33893585e5295e63c0cc127986e521a659393a8a9f72"],["Air2Lean.InvGenMain","67f90f89e591b5e4a6c457785450e568f3a923408e8d82b36ed49dd67768bc92"],["Air2Lean.InvGenOffer","2f0cc2afa5eacb1be68ea92c8d154bea4f80aeba8819c43c9469d122a38c2ce5"],["Air2Lean.InvGenProtocol","ed88fd5e4c036d33a75c6b9e341847513d077f13c9d6dce99f6857292691e078"],["Air2Lean.InvGenRetry","c6790d7e6de46d842c2b503eb458d2de2f8c4e02c6c40eea82170e6ee50315ed"],["Air2Lean.InvGenState","f8d28c56ab62ff5da1eb5ecf29ababce95994260cbf98de12d4d3f24aeced846"],["Air2Lean.InvGenSwap","2693bdc6f52d10172b6aa17a4bb5364e5087bd1205f8d8308d6d80033cecac5b"],["Air2Lean.InvGenSwept","0bf02c342b7e9dfef30c83d3dd9bef09ebfa51cdac141451f766f03b85b18433"],["Air2Lean.InvGenSwitch","9e624e62b2a0e9c0aee2fc9c143c53e1e730be823e40e3629bba4cede1d97e9a"],["Air2Lean.InvGenValue","75c6ffa4cdc0dc5825e4afd5ec72d04d7662725a396503283a77ec1f9f4291c4"],["Air2Lean.InvGenWait","1db6d200bf88be0bbfd6dce45f8bf2b6f97099deb9d1fda8225308bdc8868900"],["Air2Lean.Names","ff001de88890760c80567d0faf573fc992039986507cc2e6eba9c2490f11bf61"],["Air2Lean.Revision","0abdb80bf11b8b7e1b0820755e2015f43cce91c00db65dd085b2a8afa6e65f8c"]],"revision":"a32b64d43eac7fbf6e2f75356e6025f8de7dd06fdfa1eaf83bb12e020a4cd9ab"},"inputs":[["tests/roadmap/loop-tactics/moves/variants/0.16.0/Moves/Gen.lean","96642e831d3e41afec01c329b9d6209f3047d9d3dfb43361e182b4b5b32aa115"],["tests/roadmap/loop-tactics/moves/MovesSpec.lean","6e4b7db0859769c4ff2a5800aa197ac824fc9035227be89d17b75ab3fd376d69"]],"loops":[{"credits":{"none":"the contracts of the calls state no count of steps"},"family":"contents","fingerprint":"7cec6840635e5d35d00d46753b332a959f2dae92ff619cf9cb43795a037ba490","function":"balanced","loop":"balanced.loop18","pruned":[]},{"fingerprint":"b4e1ecd04b710e92a6e69ec71ddcbe85f7f3b79c8884e64ac05398f83dda616d","function":"blind","loop":"blind.loop10","none":"`popSum`: a pop from a structure that may be empty; `pushSum`: a parameter of the type `List (BitVec 32)`, and the loop reads no input; `rankSum`: a pop from a structure that may be empty; `fillRank`: a parameter of the type `List (BitVec 32)`, and the loop reads no input"},{"credits":{"none":"the contracts of the calls state no count of steps"},"family":"contents","fingerprint":"3827501260d6e5f1b5c88ca6dbbfcd7d48878956a380f3f080c92772d8a34474","function":"heaped","loop":"heaped.loop14","pruned":[]},{"credits":{"none":"the contracts of the calls state no count of steps"},"family":"heap","fingerprint":"3827501260d6e5f1b5c88ca6dbbfcd7d48878956a380f3f080c92772d8a34474","function":"heaped","loop":"heaped.loop49","pruned":[]},{"credits":{"none":"the contracts of the calls state no count of steps"},"family":"contents","fingerprint":"fdc4ed765927107dbfba101348530f35ca3d3a0084019b66a01578c34c892ffe","function":"ranked","loop":"ranked.loop124","pruned":[]},{"credits":{"none":"the contracts of the calls state no count of steps"},"family":"heap","fingerprint":"fdc4ed765927107dbfba101348530f35ca3d3a0084019b66a01578c34c892ffe","function":"ranked","loop":"ranked.loop154","pruned":[]},{"credits":{"none":"the contracts of the calls state no count of steps"},"family":"contents","fingerprint":"fdc4ed765927107dbfba101348530f35ca3d3a0084019b66a01578c34c892ffe","function":"ranked","loop":"ranked.loop18","pruned":[]},{"credits":{"none":"the contracts of the calls state no count of steps"},"family":"heap","fingerprint":"fdc4ed765927107dbfba101348530f35ca3d3a0084019b66a01578c34c892ffe","function":"ranked","loop":"ranked.loop52","pruned":[]},{"fingerprint":"72af8f16c8a069c172e24afa50cc6c23aa7d7d5396e7808e19b44632734056aa","function":"skewed","loop":"skewed.loop10","none":"`popSum`: not kept by an iteration: `Contents Eq (popSum (addWrap (mulWrap s.sum 33#32) ws[i17.toNat])) (listAt ws) i17.toNat r0` (postcondition_not_proved); `pushSum`: a parameter of the type `List (BitVec 32)`, and the loop reads no input; `rankSum`: not kept by an iteration: `Contents Eq (rankSum (addWrap (mulWrap s.sum 33#32) ws[i17.toNat])) (listAt ws) i17.toNat r0` (postcondition_not_proved); `fillRank`: a parameter of the type `List (BitVec 32)`, and the loop reads no input"},{"fingerprint":"3fc67efb194630d4deb8b45daef8e2d273a8912a7ce516bfd5c221789b8164d4","function":"twice","loop":"twice.loop15","none":"an iteration changes the length `top` by 2"},{"fingerprint":"34bd40c83a3a0ceae59332b89abd660fb422ae3f4d966fc4fffc70f934730dfe","function":"unload","loop":"unload.loop9","none":"a store to `p2.elem 4 ?m.105`, which is not in the structure"},{"credits":{"none":"the contracts of the calls state no count of steps"},"family":"contents","fingerprint":"141c91bef086c98fac867e44558219a0029d298bacd8fdc7876b4f369f9ef0ce","function":"unwind","loop":"unwind.loop14","pruned":[]},{"credits":{"none":"the contracts of the calls state no count of steps"},"family":"contents","fingerprint":"141c91bef086c98fac867e44558219a0029d298bacd8fdc7876b4f369f9ef0ce","function":"unwind","loop":"unwind.loop53","pruned":[]}],"module":"Moves.Gen","namespace":"Moves","output":"a3210dd69cf87c90eeb3015197069117e47801c33767ab785e44e7c6bd003feb","specs":["MovesSpec"],"version":3}
import Moves.Gen
import MovesSpec
import ZigLean.Sep.Inv.Contents
import ZigLean.Sep.Inv.Sift
import ZigLean.Sep.Core.Ghost
import ZigLean.Sep.Fsym.AutoAttr
import ZigLean.Sep.Inv.ListSeg

/-!
Generated by `air2lean-invgen` (`docs/invariant-synthesis.md`) from `Moves.Gen`: do not edit.
Untrusted: the proofs that use these definitions are checked by the kernel.
-/

set_option linter.unusedVariables false

namespace Moves
open Zig Zig Zig.FAssn

/-- The invariant of `balanced.loop18`, a loop that pushes items on and pops items of a stack in `i11`: what `closes` says of its contents is `r0`. `s0` holds the locals at loop entry. -/
@[fsym_inv] def balanced.loop18.inv (i10 : Slice) (i11 : Ptr) (A0 S0 Z0 : Nat) (K0 : BlockKind) (xs : List (BitVec 8)) (r0 : Bool) (s0 s : balancedLocals) : FAssn :=
  FAssn.ex fun depth' : BitVec 64 =>
  FAssn.ex fun i' : BitVec 64 =>
  FAssn.ex fun ws : Array Byte =>
  ⟪1 * 32 ≤ ws.size ∧
      ws.size = Z0 ∧
      i10.len.toNat = xs.length ∧
      s.i.toNat ≤ i10.len.toNat ∧
      s.depth.toNat + (i10.len.toNat - s.i.toNat) ≤ 32 ∧
      s = { s0 with depth := depth', i := i' } ∧
      HasItems (BitVec 8) ws s.depth.toNat ∧
      Contents Eq (closes (listFrom xs s.i.toNat)) (itemAt (BitVec 8) ws) s.depth.toNat r0⟫ ⋆
    up (regionIn i11 A0 S0 K0 1 ws) ⋆
    up (arr i10.ptr xs) ⋆
    unmetered

/-- The exit of `balanced.loop18`. -/
@[fsym_inv] def balanced.loop18.post (i10 : Slice) (i11 : Ptr) (A0 S0 Z0 : Nat) (K0 : BlockKind) (xs : List (BitVec 8)) (r0 : Bool) (s0 : balancedLocals) (r : balancedExit × balancedLocals) : FAssn :=
  FAssn.ex fun depth' : BitVec 64 =>
  FAssn.ex fun i' : BitVec 64 =>
  FAssn.ex fun ws : Array Byte =>
  ⟪1 * 32 ≤ ws.size ∧
      ws.size = Z0 ∧
      r.2 = { s0 with depth := depth', i := i' } ∧
      (match r.1 with
      | .ret v => Contents Eq (fun _ => v) (itemAt (BitVec 8) ws) r.snd.depth.toNat r0
      | .br17 => HasItems (BitVec 8) ws r.snd.depth.toNat ∧
      r.snd.i.toNat = i10.len.toNat ∧
      r.snd.depth.toNat ≤ 32 ∧
      Contents Eq (closes (listFrom xs r.snd.i.toNat)) (itemAt (BitVec 8) ws) r.snd.depth.toNat r0
      | _ => False)⟫ ⋆
    up (regionIn i11 A0 S0 K0 1 ws) ⋆
    up (arr i10.ptr xs) ⋆
    unmetered

/-- The measure of `balanced.loop18`: the iterations left. -/
@[fsym_inv] def balanced.loop18.meas (i10 : Slice) (i11 : Ptr) (s : balancedLocals) : Nat :=
  i10.len.toNat - s.i.toNat

/-- The invariant of `heaped.loop14`, a loop that pushes items on a heap in `i8.ptr`: what `fillRank` says of its contents is `r0`. `s0` holds the locals at loop entry. -/
@[fsym_inv] def heaped.loop14.inv (i5 : Slice) (i8 : Slice) (xs : List (BitVec 32)) (r0 : BitVec 32) (s0 s : heapedLocals) : FAssn :=
  FAssn.ex fun ws : List (BitVec 32) =>
  ⟪i8.len.toNat = ws.length ∧
      i5.len.toNat = xs.length ∧
      s.k.toNat ≤ i5.len.toNat ∧
      s.n.toNat + (i5.len.toNat - s.k.toNat) ≤ ws.length ∧
      HeapOrder (gt false) (listAt ws) s.n.toNat ∧
      Contents List.Perm (fillRank (listFrom xs s.k.toNat)) (listAt ws) s.n.toNat r0⟫ ⋆
    up (arr i8.ptr ws) ⋆
    up (arr i5.ptr xs) ⋆
    unmetered

/-- The exit of `heaped.loop14`. -/
@[fsym_inv] def heaped.loop14.post (i5 : Slice) (i8 : Slice) (xs : List (BitVec 32)) (r0 : BitVec 32) (s0 : heapedLocals) (r : heapedExit × heapedLocals) : FAssn :=
  FAssn.ex fun ws : List (BitVec 32) =>
  ⟪i8.len.toNat = ws.length ∧
      r.1 = heapedExit.br13 ∧
      HeapOrder (gt false) (listAt ws) r.snd.n.toNat ∧
      r.snd.k.toNat = i5.len.toNat ∧
      r.snd.n.toNat ≤ ws.length ∧
      Contents List.Perm (fillRank (listFrom xs r.snd.k.toNat)) (listAt ws) r.snd.n.toNat r0⟫ ⋆
    up (arr i8.ptr ws) ⋆
    up (arr i5.ptr xs) ⋆
    unmetered

/-- The measure of `heaped.loop14`: the iterations left. -/
@[fsym_inv] def heaped.loop14.meas (i5 : Slice) (i8 : Slice) (s : heapedLocals) : Nat :=
  i5.len.toNat - s.k.toNat

/-- The invariant of `heaped.loop49`, a loop that exchanges item `i` of `i8.ptr` with its parent until it is not before it. `s0` holds the locals at loop entry. -/
@[fsym_inv] def heaped.loop49.inv (i8 : Slice) (h0 : List (BitVec 32)) (s0 s : heapedLocals) : FAssn :=
  FAssn.ex fun i' : BitVec 64 =>
  FAssn.ex fun w0 : List (BitVec 32) =>
  ⟪s0.i.toNat + 1 ≤ w0.length ∧
      s0.i.toNat + 1 ≤ i8.len.toNat ∧
      s.i.toNat ≤ s0.i.toNat ∧
      w0.length = h0.length ∧
      SiftUp (gt false) (listAt h0) s0.i.toNat (listAt w0) s.i.toNat ∧
      s = { s0 with i := i' }⟫ ⋆
    up (arr i8.ptr w0) ⋆
    unmetered

/-- The exit of `heaped.loop49`: the item is in its place. -/
@[fsym_inv] def heaped.loop49.post (i8 : Slice) (h0 : List (BitVec 32)) (s0 : heapedLocals) (r : heapedExit × heapedLocals) : FAssn :=
  FAssn.ex fun i' : BitVec 64 =>
  FAssn.ex fun w0 : List (BitVec 32) =>
  ⟪r.1 = heapedExit.br48 ∧
      r.2 = { s0 with i := i' } ∧
      w0.length = h0.length ∧
      SiftedUp (gt false) (listAt h0) s0.i.toNat (listAt w0)⟫ ⋆
    up (arr i8.ptr w0) ⋆
    unmetered

/-- The measure of `heaped.loop49`: how far the index can still go. -/
@[fsym_inv] def heaped.loop49.meas (i8 : Slice) (s : heapedLocals) : Nat :=
  s.i.toNat

/-- The invariant of `ranked.loop124`, a loop that pops the items of a heap in `i11`: what `rankSum` says of its contents is `r0`. `s0` holds the locals at loop entry. -/
@[fsym_inv] def ranked.loop124.inv (i11 : Ptr) (A0 S0 Z0 : Nat) (K0 : BlockKind) (r0 : BitVec 32) (s0 s : rankedLocals) : FAssn :=
  FAssn.ex fun n' : BitVec 64 =>
  FAssn.ex fun sum' : BitVec 32 =>
  FAssn.ex fun i_air2lean1' : BitVec 64 =>
  FAssn.ex fun m' : BitVec 64 =>
  FAssn.ex fun ws : Array Byte =>
  ⟪4 * 32 ≤ ws.size ∧
      ws.size = Z0 ∧
      s.n.toNat ≤ 32 ∧
      s = { s0 with n := n', sum := sum', i_air2lean1 := i_air2lean1', m := m' } ∧
      HasItems (BitVec 32) ws s.n.toNat ∧
      HeapOrder (gt false) (itemAt (BitVec 32) ws) s.n.toNat ∧
      Contents List.Perm (rankSum s.sum) (itemAt (BitVec 32) ws) s.n.toNat r0⟫ ⋆
    up (regionIn i11 A0 S0 K0 4 ws) ⋆
    unmetered

/-- The exit of `ranked.loop124`. -/
@[fsym_inv] def ranked.loop124.post (i11 : Ptr) (A0 S0 Z0 : Nat) (K0 : BlockKind) (r0 : BitVec 32) (s0 : rankedLocals) (r : rankedExit × rankedLocals) : FAssn :=
  FAssn.ex fun n' : BitVec 64 =>
  FAssn.ex fun sum' : BitVec 32 =>
  FAssn.ex fun i_air2lean1' : BitVec 64 =>
  FAssn.ex fun m' : BitVec 64 =>
  FAssn.ex fun ws : Array Byte =>
  ⟪4 * 32 ≤ ws.size ∧
      ws.size = Z0 ∧
      r.2 = { s0 with n := n', sum := sum', i_air2lean1 := i_air2lean1', m := m' } ∧
      (match r.1 with
      | .ret v => Contents List.Perm (fun _ => v) (itemAt (BitVec 32) ws) r.snd.n.toNat r0
      | .br123 => HasItems (BitVec 32) ws r.snd.n.toNat ∧
      HeapOrder (gt false) (itemAt (BitVec 32) ws) r.snd.n.toNat ∧
      r.snd.n.toNat = 0 ∧
      Contents List.Perm (fun _ => rankSum r.snd.sum []) (itemAt (BitVec 32) ws) r.snd.n.toNat r0
      | _ => False)⟫ ⋆
    up (regionIn i11 A0 S0 K0 4 ws) ⋆
    unmetered

/-- The measure of `ranked.loop124`: the items that the structure holds. -/
@[fsym_inv] def ranked.loop124.meas (i11 : Ptr) (s : rankedLocals) : Nat :=
  s.n.toNat

/-- The invariant of `ranked.loop154`, a loop that exchanges item `i_air2lean1` of `i11` with a least child until none is before it. `s0` holds the locals at loop entry.
Nothing is said of `m`, which an iteration changes. -/
@[fsym_inv] def ranked.loop154.inv (i11 : Ptr) (A0 S0 : Nat) (K0 : BlockKind) (h0 : Array Byte) (s0 s : rankedLocals) : FAssn :=
  FAssn.ex fun i_air2lean1' : BitVec 64 =>
  FAssn.ex fun m' : BitVec 64 =>
  FAssn.ex fun w0 : Array Byte =>
  ⟪s0.n.toNat ≤ 32 ∧
      4 * 32 ≤ h0.size ∧
      HasItems (BitVec 32) h0 (s0.n.toNat) ∧
      s.i_air2lean1.toNat ≤ s0.n.toNat ∧
      w0.size = h0.size ∧
      KeepsItems (BitVec 32) h0 w0 ∧
      SiftDown (gt false) s0.n.toNat (itemAt (BitVec 32) h0) s0.i_air2lean1.toNat (itemAt (BitVec 32) w0) s.i_air2lean1.toNat ∧
      s = { s0 with i_air2lean1 := i_air2lean1', m := m' }⟫ ⋆
    up (regionIn i11 A0 S0 K0 4 w0) ⋆
    unmetered

/-- The exit of `ranked.loop154`: the item is in its place. -/
@[fsym_inv] def ranked.loop154.post (i11 : Ptr) (A0 S0 : Nat) (K0 : BlockKind) (h0 : Array Byte) (s0 : rankedLocals) (r : rankedExit × rankedLocals) : FAssn :=
  FAssn.ex fun i_air2lean1' : BitVec 64 =>
  FAssn.ex fun m' : BitVec 64 =>
  FAssn.ex fun w0 : Array Byte =>
  ⟪r.1 = rankedExit.br153 ∧
      r.2 = { s0 with i_air2lean1 := i_air2lean1', m := m' } ∧
      w0.size = h0.size ∧
      KeepsItems (BitVec 32) h0 w0 ∧
      SiftedDown (gt false) s0.n.toNat (itemAt (BitVec 32) h0) s0.i_air2lean1.toNat (itemAt (BitVec 32) w0)⟫ ⋆
    up (regionIn i11 A0 S0 K0 4 w0) ⋆
    unmetered

/-- The measure of `ranked.loop154`: how far the index can still go. -/
@[fsym_inv] def ranked.loop154.meas (i11 : Ptr) (s : rankedLocals) : Nat :=
  s.n.toNat - s.i_air2lean1.toNat

/-- The invariant of `ranked.loop18`, a loop that pushes items on a heap in `i11`: what `fillRank` says of its contents is `r0`. `s0` holds the locals at loop entry. -/
@[fsym_inv] def ranked.loop18.inv (i10 : Slice) (i11 : Ptr) (A0 S0 Z0 : Nat) (K0 : BlockKind) (xs : List (BitVec 32)) (r0 : BitVec 32) (s0 s : rankedLocals) : FAssn :=
  FAssn.ex fun n' : BitVec 64 =>
  FAssn.ex fun k' : BitVec 64 =>
  FAssn.ex fun i' : BitVec 64 =>
  FAssn.ex fun ws : Array Byte =>
  ⟪4 * 32 ≤ ws.size ∧
      ws.size = Z0 ∧
      i10.len.toNat = xs.length ∧
      s.k.toNat ≤ i10.len.toNat ∧
      s.n.toNat + (i10.len.toNat - s.k.toNat) ≤ 32 ∧
      s = { s0 with n := n', k := k', i := i' } ∧
      HasItems (BitVec 32) ws s.n.toNat ∧
      HeapOrder (gt false) (itemAt (BitVec 32) ws) s.n.toNat ∧
      Contents List.Perm (fillRank (listFrom xs s.k.toNat)) (itemAt (BitVec 32) ws) s.n.toNat r0⟫ ⋆
    up (regionIn i11 A0 S0 K0 4 ws) ⋆
    up (arr i10.ptr xs) ⋆
    unmetered

/-- The exit of `ranked.loop18`. -/
@[fsym_inv] def ranked.loop18.post (i10 : Slice) (i11 : Ptr) (A0 S0 Z0 : Nat) (K0 : BlockKind) (xs : List (BitVec 32)) (r0 : BitVec 32) (s0 : rankedLocals) (r : rankedExit × rankedLocals) : FAssn :=
  FAssn.ex fun n' : BitVec 64 =>
  FAssn.ex fun k' : BitVec 64 =>
  FAssn.ex fun i' : BitVec 64 =>
  FAssn.ex fun ws : Array Byte =>
  ⟪4 * 32 ≤ ws.size ∧
      ws.size = Z0 ∧
      r.2 = { s0 with n := n', k := k', i := i' } ∧
      r.1 = rankedExit.br17 ∧
      HasItems (BitVec 32) ws r.snd.n.toNat ∧
      HeapOrder (gt false) (itemAt (BitVec 32) ws) r.snd.n.toNat ∧
      r.snd.k.toNat = i10.len.toNat ∧
      r.snd.n.toNat ≤ 32 ∧
      Contents List.Perm (fillRank (listFrom xs r.snd.k.toNat)) (itemAt (BitVec 32) ws) r.snd.n.toNat r0⟫ ⋆
    up (regionIn i11 A0 S0 K0 4 ws) ⋆
    up (arr i10.ptr xs) ⋆
    unmetered

/-- The measure of `ranked.loop18`: the iterations left. -/
@[fsym_inv] def ranked.loop18.meas (i10 : Slice) (i11 : Ptr) (s : rankedLocals) : Nat :=
  i10.len.toNat - s.k.toNat

/-- The invariant of `ranked.loop52`, a loop that exchanges item `i` of `i11` with its parent until it is not before it. `s0` holds the locals at loop entry. -/
@[fsym_inv] def ranked.loop52.inv (i11 : Ptr) (A0 S0 : Nat) (K0 : BlockKind) (h0 : Array Byte) (s0 s : rankedLocals) : FAssn :=
  FAssn.ex fun i' : BitVec 64 =>
  FAssn.ex fun w0 : Array Byte =>
  ⟪s0.i.toNat + 1 ≤ 32 ∧
      4 * 32 ≤ h0.size ∧
      HasItems (BitVec 32) h0 (s0.i.toNat + 1) ∧
      s.i.toNat ≤ s0.i.toNat ∧
      w0.size = h0.size ∧
      KeepsItems (BitVec 32) h0 w0 ∧
      SiftUp (gt false) (itemAt (BitVec 32) h0) s0.i.toNat (itemAt (BitVec 32) w0) s.i.toNat ∧
      s = { s0 with i := i' }⟫ ⋆
    up (regionIn i11 A0 S0 K0 4 w0) ⋆
    unmetered

/-- The exit of `ranked.loop52`: the item is in its place. -/
@[fsym_inv] def ranked.loop52.post (i11 : Ptr) (A0 S0 : Nat) (K0 : BlockKind) (h0 : Array Byte) (s0 : rankedLocals) (r : rankedExit × rankedLocals) : FAssn :=
  FAssn.ex fun i' : BitVec 64 =>
  FAssn.ex fun w0 : Array Byte =>
  ⟪r.1 = rankedExit.br51 ∧
      r.2 = { s0 with i := i' } ∧
      w0.size = h0.size ∧
      KeepsItems (BitVec 32) h0 w0 ∧
      SiftedUp (gt false) (itemAt (BitVec 32) h0) s0.i.toNat (itemAt (BitVec 32) w0)⟫ ⋆
    up (regionIn i11 A0 S0 K0 4 w0) ⋆
    unmetered

/-- The measure of `ranked.loop52`: how far the index can still go. -/
@[fsym_inv] def ranked.loop52.meas (i11 : Ptr) (s : rankedLocals) : Nat :=
  s.i.toNat

/-- The invariant of `unwind.loop14`, a loop that pushes items on a stack in `i8.ptr`: what `pushSum` says of its contents is `r0`. `s0` holds the locals at loop entry. -/
@[fsym_inv] def unwind.loop14.inv (i5 : Slice) (i8 : Slice) (xs : List (BitVec 32)) (r0 : BitVec 32) (s0 s : unwindLocals) : FAssn :=
  FAssn.ex fun top' : BitVec 64 =>
  FAssn.ex fun i' : BitVec 64 =>
  FAssn.ex fun ws : List (BitVec 32) =>
  ⟪i8.len.toNat = ws.length ∧
      i5.len.toNat = xs.length ∧
      s.i.toNat ≤ i5.len.toNat ∧
      s.top.toNat + (i5.len.toNat - s.i.toNat) ≤ ws.length ∧
      s = { s0 with top := top', i := i' } ∧
      Contents Eq (pushSum (listFrom xs s.i.toNat)) (listAt ws) s.top.toNat r0⟫ ⋆
    up (arr i8.ptr ws) ⋆
    up (arr i5.ptr xs) ⋆
    plain

/-- The exit of `unwind.loop14`. -/
@[fsym_inv] def unwind.loop14.post (i5 : Slice) (i8 : Slice) (xs : List (BitVec 32)) (r0 : BitVec 32) (s0 : unwindLocals) (r : unwindExit × unwindLocals) : FAssn :=
  FAssn.ex fun top' : BitVec 64 =>
  FAssn.ex fun i' : BitVec 64 =>
  FAssn.ex fun ws : List (BitVec 32) =>
  ⟪i8.len.toNat = ws.length ∧
      r.2 = { s0 with top := top', i := i' } ∧
      r.1 = unwindExit.br13 ∧
      r.snd.i.toNat = i5.len.toNat ∧
      r.snd.top.toNat ≤ ws.length ∧
      Contents Eq (pushSum (listFrom xs r.snd.i.toNat)) (listAt ws) r.snd.top.toNat r0⟫ ⋆
    up (arr i8.ptr ws) ⋆
    up (arr i5.ptr xs) ⋆
    plain

/-- The measure of `unwind.loop14`: the iterations left. -/
@[fsym_inv] def unwind.loop14.meas (i5 : Slice) (i8 : Slice) (s : unwindLocals) : Nat :=
  i5.len.toNat - s.i.toNat

/-- The invariant of `unwind.loop53`, a loop that pops the items of a stack in `i8.ptr`: what `popSum` says of its contents is `r0`. `s0` holds the locals at loop entry. -/
@[fsym_inv] def unwind.loop53.inv (i8 : Slice) (r0 : BitVec 32) (s0 s : unwindLocals) : FAssn :=
  FAssn.ex fun top' : BitVec 64 =>
  FAssn.ex fun sum' : BitVec 32 =>
  FAssn.ex fun ws : List (BitVec 32) =>
  ⟪i8.len.toNat = ws.length ∧
      s.top.toNat ≤ ws.length ∧
      s = { s0 with top := top', sum := sum' } ∧
      Contents Eq (popSum s.sum) (listAt ws) s.top.toNat r0⟫ ⋆
    up (arr i8.ptr ws) ⋆
    plain

/-- The exit of `unwind.loop53`. -/
@[fsym_inv] def unwind.loop53.post (i8 : Slice) (r0 : BitVec 32) (s0 : unwindLocals) (r : unwindExit × unwindLocals) : FAssn :=
  FAssn.ex fun top' : BitVec 64 =>
  FAssn.ex fun sum' : BitVec 32 =>
  FAssn.ex fun ws : List (BitVec 32) =>
  ⟪i8.len.toNat = ws.length ∧
      r.2 = { s0 with top := top', sum := sum' } ∧
      r.1 = unwindExit.br52 ∧
      r.snd.top.toNat = 0 ∧
      Contents Eq (fun _ => popSum r.snd.sum []) (listAt ws) r.snd.top.toNat r0⟫ ⋆
    up (arr i8.ptr ws) ⋆
    plain

/-- The measure of `unwind.loop53`: the items that the structure holds. -/
@[fsym_inv] def unwind.loop53.meas (i8 : Slice) (s : unwindLocals) : Nat :=
  s.top.toNat

end Moves
