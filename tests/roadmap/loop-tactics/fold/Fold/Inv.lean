-- air2lean-invgen: {"generator":{"lean":"4.34.0","modules":[["Air2Lean.InvGen","b06c3d5b71bef7b4c0f552f56823b9fce337959d56d7bfd56a3717212ffe4c7f"],["Air2Lean.InvGenBranch","d112dd8efbc64a6d0e1e25aabcff21245a651a031e92df753fec399a988bdd7f"],["Air2Lean.InvGenCalls","f19cf8d89727aff8052c11015bcf130ff2945a15071861d30c2cab00fadfded9"],["Air2Lean.InvGenConsume","9020c25450f0d7b40d1df5029457496c11237016d2263aeca15b6c3b382a09be"],["Air2Lean.InvGenContents","448ba748169bb86afb54b1ad5355045066e0d1e7b5caf5b366eff7d8f2895a68"],["Air2Lean.InvGenCount","33ccfbce3741b5a69001a87a3606f4d81d6ad2f5517fd3a95a966a35bfac3c20"],["Air2Lean.InvGenCountProtocol","31686dbae7f2574026b115022efeebb1a33313b8337804ef748810683f1e6d7b"],["Air2Lean.InvGenDigest","96b117bde5e31649cddd55a1231a07225b7080bf4f6859d29432f184129e311d"],["Air2Lean.InvGenFollow","9a735076460f6e4f75d47a4070229abb415f8d0f027ea80080676c410f97dbda"],["Air2Lean.InvGenHeap","030e78236978c2d5f7ee3845a6749fe1a5bcf143fb52e410f0000ae4055289f7"],["Air2Lean.InvGenIndexed","b3d01d1f24c985d26a358cc228b1703c216ac7d94b8bb702a6fdf7705fb8af8b"],["Air2Lean.InvGenKeep","5f700d2b948c5a26403d33893585e5295e63c0cc127986e521a659393a8a9f72"],["Air2Lean.InvGenMain","67f90f89e591b5e4a6c457785450e568f3a923408e8d82b36ed49dd67768bc92"],["Air2Lean.InvGenOffer","2f0cc2afa5eacb1be68ea92c8d154bea4f80aeba8819c43c9469d122a38c2ce5"],["Air2Lean.InvGenProtocol","ed88fd5e4c036d33a75c6b9e341847513d077f13c9d6dce99f6857292691e078"],["Air2Lean.InvGenRetry","c6790d7e6de46d842c2b503eb458d2de2f8c4e02c6c40eea82170e6ee50315ed"],["Air2Lean.InvGenState","f8d28c56ab62ff5da1eb5ecf29ababce95994260cbf98de12d4d3f24aeced846"],["Air2Lean.InvGenSwap","2693bdc6f52d10172b6aa17a4bb5364e5087bd1205f8d8308d6d80033cecac5b"],["Air2Lean.InvGenSwept","0bf02c342b7e9dfef30c83d3dd9bef09ebfa51cdac141451f766f03b85b18433"],["Air2Lean.InvGenSwitch","9e624e62b2a0e9c0aee2fc9c143c53e1e730be823e40e3629bba4cede1d97e9a"],["Air2Lean.InvGenValue","75c6ffa4cdc0dc5825e4afd5ec72d04d7662725a396503283a77ec1f9f4291c4"],["Air2Lean.InvGenWait","1db6d200bf88be0bbfd6dce45f8bf2b6f97099deb9d1fda8225308bdc8868900"],["Air2Lean.Names","ff001de88890760c80567d0faf573fc992039986507cc2e6eba9c2490f11bf61"],["Air2Lean.Revision","0abdb80bf11b8b7e1b0820755e2015f43cce91c00db65dd085b2a8afa6e65f8c"]],"revision":"a32b64d43eac7fbf6e2f75356e6025f8de7dd06fdfa1eaf83bb12e020a4cd9ab"},"inputs":[["tests/roadmap/loop-tactics/fold/Fold/Gen.lean","3b83051aaabc30e44149bfaef6d5d27d02195f5b567838ac286ca360e05a2f9b"]],"loops":[{"fingerprint":"afb10a94a96ea7ea5d676c6bff93f8927bbd2d1f6981d56c3a2a43a41a61d0ed","function":"backwards","loop":"backwards.loop6","none":"a local `h` that is folded in a loop that counts down"},{"credits":{"none":"the body takes no step (`Zig.tick`): there is nothing to count"},"family":"counted","fingerprint":"26342b72672004f35c83ff86dc1ef84894ee64cee4471da00a85de02e6ce5204","function":"both","loop":"both.loop17","pruned":[{"fact":"s.local6.toNat ≤ s0.local6.toNat","residual":"cand1 p0 p1 i8 s0\n  { a := s.a ^^^ p0[s.local6.toNat] &&& p1[s.local6.toNat],\n    b := subWrap (mulWrap s.b p0[s.local6.toNat]) p1[s.local6.toNat], local6 := i36 }","walk":1}]},{"fingerprint":"326225e0cc97271f911666a8de839080b16a8720a8bc2c1c6047a131cac1e80c","function":"collatz","loop":"collatz.loop4","none":"an unsupported term: i6 &&& 1"},{"fingerprint":"8193dcbd76334f129f214767164fbb1802e04b95984889322c7f5d187c9d68b6","function":"fibonacci","loop":"fibonacci.loop8","none":"the body writes 3 locals that it reads, not one counter"},{"credits":{"none":"the body takes no step (`Zig.tick`): there is nothing to count"},"family":"counted","fingerprint":"e1c3ad4a896904405520cacedfcd239a5f6990352a6270b78902ff663c5f447a","function":"fnv","loop":"fnv.loop7","pruned":[{"fact":"s.local3.toNat ≤ s0.local3.toNat","residual":"cand1 p0 i5 s0 { h := mulWrap (s.h ^^^ i16) 16777619#32, local3 := i22 }","walk":1}]},{"credits":{"none":"the body takes no step (`Zig.tick`): there is nothing to count"},"family":"counted","fingerprint":"f9ff3f39cab2a227ea231218f2600461ff1eda5273cf1c718925068a9a5cbbc0","function":"horner","loop":"horner.loop8","pruned":[{"fact":"s.local4.toNat ≤ s0.local4.toNat","residual":"cand1 p0 p1 i6 s0 { y := (Zig.Float.mul s.y p1).add p0[s.local4.toNat], local4 := i22 }","walk":1}]},{"credits":{"none":"the body takes no step (`Zig.tick`): there is nothing to count"},"family":"counted","fingerprint":"d3192de2d9b9bc629448fade0831eb2e26125bc0e5bb442f07c4267e4e8846e5","function":"least","loop":"least.loop8","pruned":[{"fact":"s.local4.toNat ≤ s0.local4.toNat","residual":"cand1 p0 p1 i6 s0 { min := Zig.min false s.min i18, local4 := i23 }","walk":1}]},{"credits":{"none":"the body takes no step (`Zig.tick`): there is nothing to count"},"family":"counted","fingerprint":"119d6434b78f7e4945b11c0effdab9518bd54c490413f3b10557c8845f1a6ea1","function":"masked","loop":"masked.loop8","pruned":[{"fact":"s.local4.toNat ≤ s0.local4.toNat","residual":"cand1 p0 p1 i6 s0 { total := i19, local4 := i23 }","walk":1}]},{"credits":{"none":"the body takes no step (`Zig.tick`): there is nothing to count"},"family":"counted","fingerprint":"5eaae491ccbef7390bf67769f74dfaa5a494fd0a9d8a405eb3a80e81f48acf09","function":"mix","loop":"mix.loop7","pruned":[{"fact":"s.i.toNat ≤ s0.i.toNat","residual":"cand1 p0 s0 { h := mulWrap (s.h ^^^ s.i) 11400714819323198485#64, i := i18 }","walk":1}]},{"fingerprint":"7fd19f33a63d635219ae9a8be7d29312f91c494eabbdd9b7aa772bf5f25fe747","function":"product","loop":"product.loop7","none":"an unsupported lifted step: @Zig.mul"}],"module":"Fold.Gen","namespace":"Fold","output":"96b8dafd7eca77bfc6f6e8e998904b2888aaae7bd0d7395e78b4f8e870ca7e6a","version":3}
import Fold.Gen
import ZigLean.Sep.Inv.Fold
import ZigLean.Sep.Inv.TSum
import ZigLean.Sep.Core.Ghost
import ZigLean.Sep.Fsym.AutoAttr
import ZigLean.Sep.Inv.ListSeg

/-!
Generated by `air2lean-invgen` (`docs/invariant-synthesis.md`) from `Fold.Gen`: do not edit.
Untrusted: the proofs that use these definitions are checked by the kernel.
-/

set_option linter.unusedVariables false

namespace Fold
open Zig Zig Zig.FAssn

/-- The invariant of `both.loop17`, a counted loop: `local6` goes up by 1 while `local6 < i8`.
`s0` holds the locals at loop entry.
`a` is folded: `(fun u (y : BitVec 16) => y ^^^ p0[u]! &&& p1[u]!) local6 a` is its next value.
`b` is folded: `(fun u (y : BitVec 16) => Zig.subWrap (Zig.mulWrap y p0[u]!) p1[u]!) local6 b` is its next value. -/
@[fsym_inv] def both.loop17.inv (p0 : Array (BitVec 16)) (p1 : Array (BitVec 16)) (i8 : BitVec 64) (s0 : bothLocals) (s : bothLocals) : FAssn :=
  ⟪s0.local6.toNat ≤ s.local6.toNat ∧
      s.local6.toNat ≤ i8.toNat ∧
      Folded (fun u (y : BitVec 16) => y ^^^ p0[u]! &&& p1[u]!) s0.local6.toNat s0.a s.local6.toNat s.a ∧
      Folded (fun u (y : BitVec 16) => Zig.subWrap (Zig.mulWrap y p0[u]!) p1[u]!) s0.local6.toNat s0.b s.local6.toNat s.b ∧
      i8.toNat ≤ p0.size ∧
      i8.toNat ≤ p1.size⟫

/-- The measure of `both.loop17`: the iterations left. -/
@[fsym_inv] def both.loop17.meas (p0 : Array (BitVec 16)) (p1 : Array (BitVec 16)) (i8 : BitVec 64) (s : bothLocals) : Nat :=
  i8.toNat - s.local6.toNat

/-- The exit post of `both.loop17`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def both.loop17.post (p0 : Array (BitVec 16)) (p1 : Array (BitVec 16)) (i8 : BitVec 64) (s0 : bothLocals) (r : bothExit × bothLocals) : FAssn :=
  ⟪r.1 = bothExit.br16 ∧
      r.2.local6.toNat = i8.toNat ∧
      Folded (fun u (y : BitVec 16) => y ^^^ p0[u]! &&& p1[u]!) s0.local6.toNat s0.a i8.toNat r.2.a ∧
      Folded (fun u (y : BitVec 16) => Zig.subWrap (Zig.mulWrap y p0[u]!) p1[u]!) s0.local6.toNat s0.b i8.toNat r.2.b⟫

/-- The invariant of `fnv.loop7`, a counted loop: `local3` goes up by 1 while `local3 < i5`.
`s0` holds the locals at loop entry.
`h` is folded: `(fun u (y : BitVec 32) => Zig.mulWrap (y ^^^ BitVec.setWidth (32 : Nat) p0[u]!) (16777619 : BitVec (32 : Nat))) local3 h` is its next value. -/
@[fsym_inv] def fnv.loop7.inv (p0 : Array (BitVec 8)) (i5 : BitVec 64) (s0 : fnvLocals) (s : fnvLocals) : FAssn :=
  ⟪s0.local3.toNat ≤ s.local3.toNat ∧
      s.local3.toNat ≤ i5.toNat ∧
      Folded (fun u (y : BitVec 32) => Zig.mulWrap (y ^^^ BitVec.setWidth (32 : Nat) p0[u]!) (16777619 : BitVec (32 : Nat))) s0.local3.toNat s0.h s.local3.toNat s.h ∧
      i5.toNat ≤ p0.size⟫

/-- The measure of `fnv.loop7`: the iterations left. -/
@[fsym_inv] def fnv.loop7.meas (p0 : Array (BitVec 8)) (i5 : BitVec 64) (s : fnvLocals) : Nat :=
  i5.toNat - s.local3.toNat

/-- The exit post of `fnv.loop7`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def fnv.loop7.post (p0 : Array (BitVec 8)) (i5 : BitVec 64) (s0 : fnvLocals) (r : fnvExit × fnvLocals) : FAssn :=
  ⟪r.1 = fnvExit.br6 ∧
      r.2.local3.toNat = i5.toNat ∧
      Folded (fun u (y : BitVec 32) => Zig.mulWrap (y ^^^ BitVec.setWidth (32 : Nat) p0[u]!) (16777619 : BitVec (32 : Nat))) s0.local3.toNat s0.h i5.toNat r.2.h⟫

/-- The invariant of `horner.loop8`, a counted loop: `local4` goes up by 1 while `local4 < i6`.
`s0` holds the locals at loop entry.
`y` is folded: `(fun u (y : Zig.F32) => (Zig.Float.mul y p1).add p0[u]!) local4 y` is its next value. -/
@[fsym_inv] def horner.loop8.inv (p0 : Array Zig.F32) (p1 : Zig.F32) (i6 : BitVec 64) (s0 : hornerLocals) (s : hornerLocals) : FAssn :=
  ⟪s0.local4.toNat ≤ s.local4.toNat ∧
      s.local4.toNat ≤ i6.toNat ∧
      Folded (fun u (y : Zig.F32) => (Zig.Float.mul y p1).add p0[u]!) s0.local4.toNat s0.y s.local4.toNat s.y ∧
      i6.toNat ≤ p0.size⟫

/-- The measure of `horner.loop8`: the iterations left. -/
@[fsym_inv] def horner.loop8.meas (p0 : Array Zig.F32) (p1 : Zig.F32) (i6 : BitVec 64) (s : hornerLocals) : Nat :=
  i6.toNat - s.local4.toNat

/-- The exit post of `horner.loop8`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def horner.loop8.post (p0 : Array Zig.F32) (p1 : Zig.F32) (i6 : BitVec 64) (s0 : hornerLocals) (r : hornerExit × hornerLocals) : FAssn :=
  ⟪r.1 = hornerExit.br7 ∧
      r.2.local4.toNat = i6.toNat ∧
      Folded (fun u (y : Zig.F32) => (Zig.Float.mul y p1).add p0[u]!) s0.local4.toNat s0.y i6.toNat r.2.y⟫

/-- The invariant of `least.loop8`, a counted loop: `local4` goes up by 1 while `local4 < i6`.
`s0` holds the locals at loop entry.
`min` is folded: `(fun u (y : BitVec 32) => Zig.min false y (BitVec.setWidth (32 : Nat) (p0[u]! ^^^ p1))) local4 min` is its next value. -/
@[fsym_inv] def least.loop8.inv (p0 : Array (BitVec 8)) (p1 : BitVec 8) (i6 : BitVec 64) (s0 : leastLocals) (s : leastLocals) : FAssn :=
  ⟪s0.local4.toNat ≤ s.local4.toNat ∧
      s.local4.toNat ≤ i6.toNat ∧
      Folded (fun u (y : BitVec 32) => Zig.min false y (BitVec.setWidth (32 : Nat) (p0[u]! ^^^ p1))) s0.local4.toNat s0.min s.local4.toNat s.min ∧
      i6.toNat ≤ p0.size⟫

/-- The measure of `least.loop8`: the iterations left. -/
@[fsym_inv] def least.loop8.meas (p0 : Array (BitVec 8)) (p1 : BitVec 8) (i6 : BitVec 64) (s : leastLocals) : Nat :=
  i6.toNat - s.local4.toNat

/-- The exit post of `least.loop8`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def least.loop8.post (p0 : Array (BitVec 8)) (p1 : BitVec 8) (i6 : BitVec 64) (s0 : leastLocals) (r : leastExit × leastLocals) : FAssn :=
  ⟪r.1 = leastExit.br7 ∧
      r.2.local4.toNat = i6.toNat ∧
      Folded (fun u (y : BitVec 32) => Zig.min false y (BitVec.setWidth (32 : Nat) (p0[u]! ^^^ p1))) s0.local4.toNat s0.min i6.toNat r.2.min⟫

/-- The invariant of `masked.loop8`, a counted loop: `local4` goes up by 1 while `local4 < i6`.
`s0` holds the locals at loop entry.
`total` goes up by `(fun u => (p0[u]! &&& p1).toNat) local4` per iteration. -/
@[fsym_inv] def masked.loop8.inv (p0 : Array (BitVec 32)) (p1 : BitVec 32) (i6 : BitVec 64) (s0 : maskedLocals) (s : maskedLocals) : FAssn :=
  ⟪s0.local4.toNat ≤ s.local4.toNat ∧
      s.local4.toNat ≤ i6.toNat ∧
      s0.total.toNat + (tsum i6.toNat (fun u => (p0[u]! &&& p1).toNat) - tsum s0.local4.toNat (fun u => (p0[u]! &&& p1).toNat)) < 2 ^ 64 ∧
      s.total.toNat + (tsum i6.toNat (fun u => (p0[u]! &&& p1).toNat) - tsum s.local4.toNat (fun u => (p0[u]! &&& p1).toNat)) = s0.total.toNat + (tsum i6.toNat (fun u => (p0[u]! &&& p1).toNat) - tsum s0.local4.toNat (fun u => (p0[u]! &&& p1).toNat)) ∧
      i6.toNat ≤ p0.size⟫

/-- The measure of `masked.loop8`: the iterations left. -/
@[fsym_inv] def masked.loop8.meas (p0 : Array (BitVec 32)) (p1 : BitVec 32) (i6 : BitVec 64) (s : maskedLocals) : Nat :=
  i6.toNat - s.local4.toNat

/-- The exit post of `masked.loop8`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def masked.loop8.post (p0 : Array (BitVec 32)) (p1 : BitVec 32) (i6 : BitVec 64) (s0 : maskedLocals) (r : maskedExit × maskedLocals) : FAssn :=
  ⟪r.1 = maskedExit.br7 ∧
      r.2.local4.toNat = i6.toNat ∧
      r.2.total.toNat = s0.total.toNat + (tsum i6.toNat (fun u => (p0[u]! &&& p1).toNat) - tsum s0.local4.toNat (fun u => (p0[u]! &&& p1).toNat))⟫

/-- The invariant of `mix.loop7`, a counted loop: `i` goes up by 1 while `i < p0`.
`s0` holds the locals at loop entry.
`h` is folded: `(fun u (y : BitVec 64) => Zig.mulWrap (y ^^^ BitVec.ofNat (64 : Nat) u) (11400714819323198485 : BitVec (64 : Nat))) i h` is its next value. -/
@[fsym_inv] def mix.loop7.inv (p0 : BitVec 64) (s0 : mixLocals) (s : mixLocals) : FAssn :=
  ⟪s0.i.toNat ≤ s.i.toNat ∧
      s.i.toNat ≤ p0.toNat ∧
      Folded (fun u (y : BitVec 64) => Zig.mulWrap (y ^^^ BitVec.ofNat (64 : Nat) u) (11400714819323198485 : BitVec (64 : Nat))) s0.i.toNat s0.h s.i.toNat s.h⟫

/-- The measure of `mix.loop7`: the iterations left. -/
@[fsym_inv] def mix.loop7.meas (p0 : BitVec 64) (s : mixLocals) : Nat :=
  p0.toNat - s.i.toNat

/-- The exit post of `mix.loop7`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def mix.loop7.post (p0 : BitVec 64) (s0 : mixLocals) (r : mixExit × mixLocals) : FAssn :=
  ⟪r.1 = mixExit.br6 ∧
      r.2.i.toNat = p0.toNat ∧
      Folded (fun u (y : BitVec 64) => Zig.mulWrap (y ^^^ BitVec.ofNat (64 : Nat) u) (11400714819323198485 : BitVec (64 : Nat))) s0.i.toNat s0.h p0.toNat r.2.h⟫

end Fold
