-- air2lean-invgen: {"generator":{"lean":"4.34.0","modules":[["Air2Lean.InvGen","b06c3d5b71bef7b4c0f552f56823b9fce337959d56d7bfd56a3717212ffe4c7f"],["Air2Lean.InvGenBranch","d112dd8efbc64a6d0e1e25aabcff21245a651a031e92df753fec399a988bdd7f"],["Air2Lean.InvGenCalls","f19cf8d89727aff8052c11015bcf130ff2945a15071861d30c2cab00fadfded9"],["Air2Lean.InvGenConsume","9020c25450f0d7b40d1df5029457496c11237016d2263aeca15b6c3b382a09be"],["Air2Lean.InvGenContents","448ba748169bb86afb54b1ad5355045066e0d1e7b5caf5b366eff7d8f2895a68"],["Air2Lean.InvGenCount","33ccfbce3741b5a69001a87a3606f4d81d6ad2f5517fd3a95a966a35bfac3c20"],["Air2Lean.InvGenCountProtocol","31686dbae7f2574026b115022efeebb1a33313b8337804ef748810683f1e6d7b"],["Air2Lean.InvGenDigest","96b117bde5e31649cddd55a1231a07225b7080bf4f6859d29432f184129e311d"],["Air2Lean.InvGenFollow","9a735076460f6e4f75d47a4070229abb415f8d0f027ea80080676c410f97dbda"],["Air2Lean.InvGenHeap","030e78236978c2d5f7ee3845a6749fe1a5bcf143fb52e410f0000ae4055289f7"],["Air2Lean.InvGenIndexed","b3d01d1f24c985d26a358cc228b1703c216ac7d94b8bb702a6fdf7705fb8af8b"],["Air2Lean.InvGenKeep","5f700d2b948c5a26403d33893585e5295e63c0cc127986e521a659393a8a9f72"],["Air2Lean.InvGenMain","67f90f89e591b5e4a6c457785450e568f3a923408e8d82b36ed49dd67768bc92"],["Air2Lean.InvGenOffer","2f0cc2afa5eacb1be68ea92c8d154bea4f80aeba8819c43c9469d122a38c2ce5"],["Air2Lean.InvGenProtocol","ed88fd5e4c036d33a75c6b9e341847513d077f13c9d6dce99f6857292691e078"],["Air2Lean.InvGenRetry","c6790d7e6de46d842c2b503eb458d2de2f8c4e02c6c40eea82170e6ee50315ed"],["Air2Lean.InvGenState","f8d28c56ab62ff5da1eb5ecf29ababce95994260cbf98de12d4d3f24aeced846"],["Air2Lean.InvGenSwap","2693bdc6f52d10172b6aa17a4bb5364e5087bd1205f8d8308d6d80033cecac5b"],["Air2Lean.InvGenSwept","0bf02c342b7e9dfef30c83d3dd9bef09ebfa51cdac141451f766f03b85b18433"],["Air2Lean.InvGenSwitch","9e624e62b2a0e9c0aee2fc9c143c53e1e730be823e40e3629bba4cede1d97e9a"],["Air2Lean.InvGenValue","75c6ffa4cdc0dc5825e4afd5ec72d04d7662725a396503283a77ec1f9f4291c4"],["Air2Lean.InvGenWait","1db6d200bf88be0bbfd6dce45f8bf2b6f97099deb9d1fda8225308bdc8868900"],["Air2Lean.Names","ff001de88890760c80567d0faf573fc992039986507cc2e6eba9c2490f11bf61"],["Air2Lean.Revision","0abdb80bf11b8b7e1b0820755e2015f43cce91c00db65dd085b2a8afa6e65f8c"]],"revision":"a32b64d43eac7fbf6e2f75356e6025f8de7dd06fdfa1eaf83bb12e020a4cd9ab"},"inputs":[["tests/roadmap/loop-tactics/search/variants/0.16.0/Search/Gen.lean","5a8e79b28fba47065541f3f3b891615d8f6b43e2b333c9b945339132076f0853"]],"loops":[{"credits":{"count":"Min.min p2.toNat (prefixLen (fun k v => a1[k]? = some v) a0) - s.i.toNat"},"family":"prefix-bounded","fingerprint":"c0b2b362ac54c709f1eb42846f5db7eaa70b2b248de0c8829a0d10a4c878e7de","function":"cmp8","loop":"cmp8.loop6","pruned":[{"fact":"s.i.toNat ≤ s0.i.toNat","residual":"cand1 p0 p1 p2 s0 a0 a1 { i := i29 }","walk":1}]},{"credits":{"count":"Min.min i11.toNat (prefixLen (fun k v => a1[k]? = some v) a0) - s.local3.toNat"},"family":"prefix-bounded","fingerprint":"eb861c2510abdb330661354dea8209bee6524312b8bb311bb5afc54337ced9f4","function":"eql16","loop":"eql16.loop20","pruned":[{"fact":"s.local3.toNat ≤ s0.local3.toNat","residual":"cand1 i7 i10 i11 s0 a0 a1 { local3 := i36 }","walk":1}]},{"credits":{"count":"Min.min p1.toNat (prefixLen (fun _ v => v ≠ p2) a0) - s.i.toNat"},"family":"prefix-bounded","fingerprint":"05807b49c2b59186bd5e1faddee78a9d3127fa65e6852adfb2aa2c87fbfc817d","function":"find32","loop":"find32.loop6","pruned":[{"fact":"s.i.toNat ≤ s0.i.toNat","residual":"cand1 p0 p1 p2 s0 a0 { i := i21 }","walk":1}]},{"credits":{"count":"prefixLen (fun _ v => v ≠ (0 : BitVec 8)) a0 - s.i.toNat"},"family":"prefix","fingerprint":"02f3bd898e943ff9f332a2ccaba1a2de9ff89b6afe9245e4c95a2ee7c3b0819d","function":"mem_findSentinel__anon_583bd97c811c","loop":"mem_findSentinel__anon_583bd97c811c.loop4","pruned":[{"fact":"s.i.toNat ≤ s0.i.toNat","residual":"cand1 p0 s0 a0 { i := i11 }","walk":1}]},{"credits":{"count":"prefixLen (fun _ v => v ≠ (0 : BitVec 16)) a0 - s.i.toNat"},"family":"prefix","fingerprint":"b7ed257349d49d87e786662774ada684dedd05771119e70d3e7b24eb977057db","function":"mem_findSentinel__anon_7119662e8cbd","loop":"mem_findSentinel__anon_7119662e8cbd.loop4","pruned":[{"fact":"s.i.toNat ≤ s0.i.toNat","residual":"cand1 p0 s0 a0 { i := i11 }","walk":1}]},{"credits":{"count":"prefixLen (fun _ v => v ≠ (0 : BitVec 32)) a0 - s.i.toNat"},"family":"prefix","fingerprint":"793eeee6828217b6205bc52a3a0ca8ba09381e228c6677addd795e71e30a5965","function":"mem_findSentinel__anon_bffb17295bb9","loop":"mem_findSentinel__anon_bffb17295bb9.loop4","pruned":[{"fact":"s.i.toNat ≤ s0.i.toNat","residual":"cand1 p0 s0 a0 { i := i11 }","walk":1}]}],"module":"Search.Gen","namespace":"Search","output":"9f2d81bb23076c1bc34536032f7ad846eac936c041e43b091ee7068f210f6869","version":3}
import Search.Gen
import ZigLean.Sep.Inv.Prefix
import ZigLean.Sep.Mem.Arr
import ZigLean.Sep.Core.Ghost
import ZigLean.Sep.Fsym.AutoAttr
import ZigLean.Sep.Inv.ListSeg

/-!
Generated by `air2lean-invgen` (`docs/invariant-synthesis.md`) from `Search.Gen`: do not edit.
Untrusted: the proofs that use these definitions are checked by the kernel.
-/

set_option linter.unusedVariables false

namespace Search
open Zig Zig Zig.FAssn

/-- The invariant of `cmp8.loop6`, a comparison: `i` goes up by 1 below `p2.toNat` while `(fun k v => a1[k]? = some v)` holds of item `i`.
`s0` holds the locals at loop entry; the items below `i` pass the test (`prefixLen`). -/
@[fsym_inv] def cmp8.loop6.inv (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 64) (s0 : cmp8Locals) (a0 : List (BitVec 8)) (a1 : List (BitVec 8)) (s : cmp8Locals) : FAssn :=
  ⟪s0.i.toNat ≤ s.i.toNat ∧
      s.i.toNat ≤ p2.toNat ∧
      s.i.toNat ≤ prefixLen (fun k v => a1[k]? = some v) a0 ∧
      p2.toNat ≤ a0.length ∧
      p2.toNat ≤ a1.length⟫ ⋆
    up (arr p0 a0) ⋆
    up (arr p1 a1) ⋆
    plain

/-- The measure of `cmp8.loop6`: the iterations left. -/
@[fsym_inv] def cmp8.loop6.meas (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 64) (a0 : List (BitVec 8)) (a1 : List (BitVec 8)) (s : cmp8Locals) : Nat :=
  Min.min p2.toNat (prefixLen (fun k v => a1[k]? = some v) a0) - s.i.toNat

/-- The exit post of `cmp8.loop6`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def cmp8.loop6.post (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 64) (s0 : cmp8Locals) (a0 : List (BitVec 8)) (a1 : List (BitVec 8)) (r : cmp8Exit × cmp8Locals) : FAssn :=
  ⟪(match r.1 with
        | .br5 => r.2.i.toNat = p2.toNat ∧ p2.toNat ≤ prefixLen (fun k v => a1[k]? = some v) a0
        | .ret w => r.2.i.toNat = prefixLen (fun k v => a1[k]? = some v) a0 ∧ prefixLen (fun k v => a1[k]? = some v) a0 < p2.toNat ∧ w = (Zig.subWrap (BitVec.ofInt 32 (Zig.val false (a0.getD r.2.i.toNat 0))) (BitVec.ofInt 32 (Zig.val false (a1.getD r.2.i.toNat 0))))
        | _ => False)⟫ ⋆
    up (arr p0 a0) ⋆
    up (arr p1 a1) ⋆
    plain

/-- The credit-mode invariant of `cmp8.loop6` (a walk that counts its steps, `loop_exact`): `cmp8.loop6.inv` without the plain mode, at the exact count `n` of the body runs left before the last one.
`s0` holds the locals at loop entry. -/
@[fsym_inv] def cmp8.loop6.credits.inv (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 64) (s0 : cmp8Locals) (a0 : List (BitVec 8)) (a1 : List (BitVec 8)) (s : cmp8Locals) (n : Nat) : FAssn :=
  ⟪s0.i.toNat ≤ s.i.toNat ∧
      s.i.toNat ≤ p2.toNat ∧
      s.i.toNat ≤ prefixLen (fun k v => a1[k]? = some v) a0 ∧
      p2.toNat ≤ a0.length ∧
      p2.toNat ≤ a1.length ∧
      n = Min.min p2.toNat (prefixLen (fun k v => a1[k]? = some v) a0) - s.i.toNat⟫ ⋆
    up (arr p0 a0) ⋆
    up (arr p1 a1)

/-- The exit post of `cmp8.loop6.credits`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def cmp8.loop6.credits.post (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 64) (s0 : cmp8Locals) (a0 : List (BitVec 8)) (a1 : List (BitVec 8)) (r : cmp8Exit × cmp8Locals) : FAssn :=
  ⟪(match r.1 with
        | .br5 => r.2.i.toNat = p2.toNat ∧ p2.toNat ≤ prefixLen (fun k v => a1[k]? = some v) a0
        | .ret w => r.2.i.toNat = prefixLen (fun k v => a1[k]? = some v) a0 ∧ prefixLen (fun k v => a1[k]? = some v) a0 < p2.toNat ∧ w = (Zig.subWrap (BitVec.ofInt 32 (Zig.val false (a0.getD r.2.i.toNat 0))) (BitVec.ofInt 32 (Zig.val false (a1.getD r.2.i.toNat 0))))
        | _ => False)⟫ ⋆
    up (arr p0 a0) ⋆
    up (arr p1 a1)

/-- The invariant of `eql16.loop20`, a comparison: `local3` goes up by 1 below `i11.toNat` while `(fun k v => a1[k]? = some v)` holds of item `local3`.
`s0` holds the locals at loop entry; the items below `local3` pass the test (`prefixLen`). -/
@[fsym_inv] def eql16.loop20.inv (i7 : Zig.Slice) (i10 : Zig.Slice) (i11 : BitVec 64) (s0 : eql16Locals) (a0 : List (BitVec 16)) (a1 : List (BitVec 16)) (s : eql16Locals) : FAssn :=
  ⟪s0.local3.toNat ≤ s.local3.toNat ∧
      s.local3.toNat ≤ i11.toNat ∧
      s.local3.toNat ≤ prefixLen (fun k v => a1[k]? = some v) a0 ∧
      i11.toNat ≤ a0.length ∧
      i11.toNat ≤ a1.length ∧
      i11.toNat ≤ i7.len.toNat ∧
      i11.toNat ≤ i10.len.toNat⟫ ⋆
    up (arr i7.ptr a0) ⋆
    up (arr i10.ptr a1) ⋆
    plain

/-- The measure of `eql16.loop20`: the iterations left. -/
@[fsym_inv] def eql16.loop20.meas (i7 : Zig.Slice) (i10 : Zig.Slice) (i11 : BitVec 64) (a0 : List (BitVec 16)) (a1 : List (BitVec 16)) (s : eql16Locals) : Nat :=
  Min.min i11.toNat (prefixLen (fun k v => a1[k]? = some v) a0) - s.local3.toNat

/-- The exit post of `eql16.loop20`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def eql16.loop20.post (i7 : Zig.Slice) (i10 : Zig.Slice) (i11 : BitVec 64) (s0 : eql16Locals) (a0 : List (BitVec 16)) (a1 : List (BitVec 16)) (r : eql16Exit × eql16Locals) : FAssn :=
  ⟪(match r.1 with
        | .br19 => r.2.local3.toNat = i11.toNat ∧ i11.toNat ≤ prefixLen (fun k v => a1[k]? = some v) a0
        | .ret w => r.2.local3.toNat = prefixLen (fun k v => a1[k]? = some v) a0 ∧ prefixLen (fun k v => a1[k]? = some v) a0 < i11.toNat ∧ w = false
        | _ => False)⟫ ⋆
    up (arr i7.ptr a0) ⋆
    up (arr i10.ptr a1) ⋆
    plain

/-- The credit-mode invariant of `eql16.loop20` (a walk that counts its steps, `loop_exact`): `eql16.loop20.inv` without the plain mode, at the exact count `n` of the body runs left before the last one.
`s0` holds the locals at loop entry. -/
@[fsym_inv] def eql16.loop20.credits.inv (i7 : Zig.Slice) (i10 : Zig.Slice) (i11 : BitVec 64) (s0 : eql16Locals) (a0 : List (BitVec 16)) (a1 : List (BitVec 16)) (s : eql16Locals) (n : Nat) : FAssn :=
  ⟪s0.local3.toNat ≤ s.local3.toNat ∧
      s.local3.toNat ≤ i11.toNat ∧
      s.local3.toNat ≤ prefixLen (fun k v => a1[k]? = some v) a0 ∧
      i11.toNat ≤ a0.length ∧
      i11.toNat ≤ a1.length ∧
      i11.toNat ≤ i7.len.toNat ∧
      i11.toNat ≤ i10.len.toNat ∧
      n = Min.min i11.toNat (prefixLen (fun k v => a1[k]? = some v) a0) - s.local3.toNat⟫ ⋆
    up (arr i7.ptr a0) ⋆
    up (arr i10.ptr a1)

/-- The exit post of `eql16.loop20.credits`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def eql16.loop20.credits.post (i7 : Zig.Slice) (i10 : Zig.Slice) (i11 : BitVec 64) (s0 : eql16Locals) (a0 : List (BitVec 16)) (a1 : List (BitVec 16)) (r : eql16Exit × eql16Locals) : FAssn :=
  ⟪(match r.1 with
        | .br19 => r.2.local3.toNat = i11.toNat ∧ i11.toNat ≤ prefixLen (fun k v => a1[k]? = some v) a0
        | .ret w => r.2.local3.toNat = prefixLen (fun k v => a1[k]? = some v) a0 ∧ prefixLen (fun k v => a1[k]? = some v) a0 < i11.toNat ∧ w = false
        | _ => False)⟫ ⋆
    up (arr i7.ptr a0) ⋆
    up (arr i10.ptr a1)

/-- The invariant of `find32.loop6`, a comparison: `i` goes up by 1 below `p1.toNat` while `(fun _ v => v ≠ p2)` holds of item `i`.
`s0` holds the locals at loop entry; the items below `i` pass the test (`prefixLen`). -/
@[fsym_inv] def find32.loop6.inv (p0 : Zig.Ptr) (p1 : BitVec 64) (p2 : BitVec 32) (s0 : find32Locals) (a0 : List (BitVec 32)) (s : find32Locals) : FAssn :=
  ⟪s0.i.toNat ≤ s.i.toNat ∧
      s.i.toNat ≤ p1.toNat ∧
      s.i.toNat ≤ prefixLen (fun _ v => v ≠ p2) a0 ∧
      p1.toNat ≤ a0.length⟫ ⋆
    up (arr p0 a0) ⋆
    plain

/-- The measure of `find32.loop6`: the iterations left. -/
@[fsym_inv] def find32.loop6.meas (p0 : Zig.Ptr) (p1 : BitVec 64) (p2 : BitVec 32) (a0 : List (BitVec 32)) (s : find32Locals) : Nat :=
  Min.min p1.toNat (prefixLen (fun _ v => v ≠ p2) a0) - s.i.toNat

/-- The exit post of `find32.loop6`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def find32.loop6.post (p0 : Zig.Ptr) (p1 : BitVec 64) (p2 : BitVec 32) (s0 : find32Locals) (a0 : List (BitVec 32)) (r : find32Exit × find32Locals) : FAssn :=
  ⟪(match r.1 with
        | .br5 => (r.2.i.toNat = p1.toNat ∧ p1.toNat ≤ prefixLen (fun _ v => v ≠ p2) a0) ∨ (r.2.i.toNat = prefixLen (fun _ v => v ≠ p2) a0 ∧ prefixLen (fun _ v => v ≠ p2) a0 < p1.toNat)
        | _ => False)⟫ ⋆
    up (arr p0 a0) ⋆
    plain

/-- The credit-mode invariant of `find32.loop6` (a walk that counts its steps, `loop_exact`): `find32.loop6.inv` without the plain mode, at the exact count `n` of the body runs left before the last one.
`s0` holds the locals at loop entry. -/
@[fsym_inv] def find32.loop6.credits.inv (p0 : Zig.Ptr) (p1 : BitVec 64) (p2 : BitVec 32) (s0 : find32Locals) (a0 : List (BitVec 32)) (s : find32Locals) (n : Nat) : FAssn :=
  ⟪s0.i.toNat ≤ s.i.toNat ∧
      s.i.toNat ≤ p1.toNat ∧
      s.i.toNat ≤ prefixLen (fun _ v => v ≠ p2) a0 ∧
      p1.toNat ≤ a0.length ∧
      n = Min.min p1.toNat (prefixLen (fun _ v => v ≠ p2) a0) - s.i.toNat⟫ ⋆
    up (arr p0 a0)

/-- The exit post of `find32.loop6.credits`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def find32.loop6.credits.post (p0 : Zig.Ptr) (p1 : BitVec 64) (p2 : BitVec 32) (s0 : find32Locals) (a0 : List (BitVec 32)) (r : find32Exit × find32Locals) : FAssn :=
  ⟪(match r.1 with
        | .br5 => (r.2.i.toNat = p1.toNat ∧ p1.toNat ≤ prefixLen (fun _ v => v ≠ p2) a0) ∨ (r.2.i.toNat = prefixLen (fun _ v => v ≠ p2) a0 ∧ prefixLen (fun _ v => v ≠ p2) a0 < p1.toNat)
        | _ => False)⟫ ⋆
    up (arr p0 a0)

/-- The invariant of `mem_findSentinel__anon_583bd97c811c.loop4`, a search: `i` goes up by 1 while item `i` of `p0` is not `(0 : BitVec 8)`.
`s0` holds the locals at loop entry.
`a0` are the items of `p0`; those below `i` are not `(0 : BitVec 8)` (`prefixLen`). -/
@[fsym_inv] def mem_findSentinel__anon_583bd97c811c.loop4.inv (p0 : Zig.Ptr) (s0 : mem_findSentinel__anon_583bd97c811cLocals) (a0 : List (BitVec 8)) (s : mem_findSentinel__anon_583bd97c811cLocals) : FAssn :=
  ⟪s0.i.toNat ≤ s.i.toNat ∧
      s.i.toNat ≤ prefixLen (fun _ v => v ≠ (0 : BitVec 8)) a0 ∧
      prefixLen (fun _ v => v ≠ (0 : BitVec 8)) a0 < a0.length⟫ ⋆
    up (arr p0 a0) ⋆
    plain

/-- The measure of `mem_findSentinel__anon_583bd97c811c.loop4`: the iterations left. -/
@[fsym_inv] def mem_findSentinel__anon_583bd97c811c.loop4.meas (p0 : Zig.Ptr) (a0 : List (BitVec 8)) (s : mem_findSentinel__anon_583bd97c811cLocals) : Nat :=
  prefixLen (fun _ v => v ≠ (0 : BitVec 8)) a0 - s.i.toNat

/-- The exit post of `mem_findSentinel__anon_583bd97c811c.loop4`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def mem_findSentinel__anon_583bd97c811c.loop4.post (p0 : Zig.Ptr) (s0 : mem_findSentinel__anon_583bd97c811cLocals) (a0 : List (BitVec 8)) (r : mem_findSentinel__anon_583bd97c811cExit × mem_findSentinel__anon_583bd97c811cLocals) : FAssn :=
  ⟪r.1 = mem_findSentinel__anon_583bd97c811cExit.br3 ∧
      r.2.i.toNat = prefixLen (fun _ v => v ≠ (0 : BitVec 8)) a0⟫ ⋆
    up (arr p0 a0) ⋆
    plain

/-- The credit-mode invariant of `mem_findSentinel__anon_583bd97c811c.loop4` (a walk that counts its steps, `loop_exact`): `mem_findSentinel__anon_583bd97c811c.loop4.inv` without the plain mode, at the exact count `n` of the body runs left before the last one.
`s0` holds the locals at loop entry. -/
@[fsym_inv] def mem_findSentinel__anon_583bd97c811c.loop4.credits.inv (p0 : Zig.Ptr) (s0 : mem_findSentinel__anon_583bd97c811cLocals) (a0 : List (BitVec 8)) (s : mem_findSentinel__anon_583bd97c811cLocals) (n : Nat) : FAssn :=
  ⟪s0.i.toNat ≤ s.i.toNat ∧
      s.i.toNat ≤ prefixLen (fun _ v => v ≠ (0 : BitVec 8)) a0 ∧
      prefixLen (fun _ v => v ≠ (0 : BitVec 8)) a0 < a0.length ∧
      n = prefixLen (fun _ v => v ≠ (0 : BitVec 8)) a0 - s.i.toNat⟫ ⋆
    up (arr p0 a0)

/-- The exit post of `mem_findSentinel__anon_583bd97c811c.loop4.credits`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def mem_findSentinel__anon_583bd97c811c.loop4.credits.post (p0 : Zig.Ptr) (s0 : mem_findSentinel__anon_583bd97c811cLocals) (a0 : List (BitVec 8)) (r : mem_findSentinel__anon_583bd97c811cExit × mem_findSentinel__anon_583bd97c811cLocals) : FAssn :=
  ⟪r.1 = mem_findSentinel__anon_583bd97c811cExit.br3 ∧
      r.2.i.toNat = prefixLen (fun _ v => v ≠ (0 : BitVec 8)) a0⟫ ⋆
    up (arr p0 a0)

/-- The invariant of `mem_findSentinel__anon_7119662e8cbd.loop4`, a search: `i` goes up by 1 while item `i` of `p0` is not `(0 : BitVec 16)`.
`s0` holds the locals at loop entry.
`a0` are the items of `p0`; those below `i` are not `(0 : BitVec 16)` (`prefixLen`). -/
@[fsym_inv] def mem_findSentinel__anon_7119662e8cbd.loop4.inv (p0 : Zig.Ptr) (s0 : mem_findSentinel__anon_7119662e8cbdLocals) (a0 : List (BitVec 16)) (s : mem_findSentinel__anon_7119662e8cbdLocals) : FAssn :=
  ⟪s0.i.toNat ≤ s.i.toNat ∧
      s.i.toNat ≤ prefixLen (fun _ v => v ≠ (0 : BitVec 16)) a0 ∧
      prefixLen (fun _ v => v ≠ (0 : BitVec 16)) a0 < a0.length⟫ ⋆
    up (arr p0 a0) ⋆
    plain

/-- The measure of `mem_findSentinel__anon_7119662e8cbd.loop4`: the iterations left. -/
@[fsym_inv] def mem_findSentinel__anon_7119662e8cbd.loop4.meas (p0 : Zig.Ptr) (a0 : List (BitVec 16)) (s : mem_findSentinel__anon_7119662e8cbdLocals) : Nat :=
  prefixLen (fun _ v => v ≠ (0 : BitVec 16)) a0 - s.i.toNat

/-- The exit post of `mem_findSentinel__anon_7119662e8cbd.loop4`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def mem_findSentinel__anon_7119662e8cbd.loop4.post (p0 : Zig.Ptr) (s0 : mem_findSentinel__anon_7119662e8cbdLocals) (a0 : List (BitVec 16)) (r : mem_findSentinel__anon_7119662e8cbdExit × mem_findSentinel__anon_7119662e8cbdLocals) : FAssn :=
  ⟪r.1 = mem_findSentinel__anon_7119662e8cbdExit.br3 ∧
      r.2.i.toNat = prefixLen (fun _ v => v ≠ (0 : BitVec 16)) a0⟫ ⋆
    up (arr p0 a0) ⋆
    plain

/-- The credit-mode invariant of `mem_findSentinel__anon_7119662e8cbd.loop4` (a walk that counts its steps, `loop_exact`): `mem_findSentinel__anon_7119662e8cbd.loop4.inv` without the plain mode, at the exact count `n` of the body runs left before the last one.
`s0` holds the locals at loop entry. -/
@[fsym_inv] def mem_findSentinel__anon_7119662e8cbd.loop4.credits.inv (p0 : Zig.Ptr) (s0 : mem_findSentinel__anon_7119662e8cbdLocals) (a0 : List (BitVec 16)) (s : mem_findSentinel__anon_7119662e8cbdLocals) (n : Nat) : FAssn :=
  ⟪s0.i.toNat ≤ s.i.toNat ∧
      s.i.toNat ≤ prefixLen (fun _ v => v ≠ (0 : BitVec 16)) a0 ∧
      prefixLen (fun _ v => v ≠ (0 : BitVec 16)) a0 < a0.length ∧
      n = prefixLen (fun _ v => v ≠ (0 : BitVec 16)) a0 - s.i.toNat⟫ ⋆
    up (arr p0 a0)

/-- The exit post of `mem_findSentinel__anon_7119662e8cbd.loop4.credits`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def mem_findSentinel__anon_7119662e8cbd.loop4.credits.post (p0 : Zig.Ptr) (s0 : mem_findSentinel__anon_7119662e8cbdLocals) (a0 : List (BitVec 16)) (r : mem_findSentinel__anon_7119662e8cbdExit × mem_findSentinel__anon_7119662e8cbdLocals) : FAssn :=
  ⟪r.1 = mem_findSentinel__anon_7119662e8cbdExit.br3 ∧
      r.2.i.toNat = prefixLen (fun _ v => v ≠ (0 : BitVec 16)) a0⟫ ⋆
    up (arr p0 a0)

/-- The invariant of `mem_findSentinel__anon_bffb17295bb9.loop4`, a search: `i` goes up by 1 while item `i` of `p0` is not `(0 : BitVec 32)`.
`s0` holds the locals at loop entry.
`a0` are the items of `p0`; those below `i` are not `(0 : BitVec 32)` (`prefixLen`). -/
@[fsym_inv] def mem_findSentinel__anon_bffb17295bb9.loop4.inv (p0 : Zig.Ptr) (s0 : mem_findSentinel__anon_bffb17295bb9Locals) (a0 : List (BitVec 32)) (s : mem_findSentinel__anon_bffb17295bb9Locals) : FAssn :=
  ⟪s0.i.toNat ≤ s.i.toNat ∧
      s.i.toNat ≤ prefixLen (fun _ v => v ≠ (0 : BitVec 32)) a0 ∧
      prefixLen (fun _ v => v ≠ (0 : BitVec 32)) a0 < a0.length⟫ ⋆
    up (arr p0 a0) ⋆
    plain

/-- The measure of `mem_findSentinel__anon_bffb17295bb9.loop4`: the iterations left. -/
@[fsym_inv] def mem_findSentinel__anon_bffb17295bb9.loop4.meas (p0 : Zig.Ptr) (a0 : List (BitVec 32)) (s : mem_findSentinel__anon_bffb17295bb9Locals) : Nat :=
  prefixLen (fun _ v => v ≠ (0 : BitVec 32)) a0 - s.i.toNat

/-- The exit post of `mem_findSentinel__anon_bffb17295bb9.loop4`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def mem_findSentinel__anon_bffb17295bb9.loop4.post (p0 : Zig.Ptr) (s0 : mem_findSentinel__anon_bffb17295bb9Locals) (a0 : List (BitVec 32)) (r : mem_findSentinel__anon_bffb17295bb9Exit × mem_findSentinel__anon_bffb17295bb9Locals) : FAssn :=
  ⟪r.1 = mem_findSentinel__anon_bffb17295bb9Exit.br3 ∧
      r.2.i.toNat = prefixLen (fun _ v => v ≠ (0 : BitVec 32)) a0⟫ ⋆
    up (arr p0 a0) ⋆
    plain

/-- The credit-mode invariant of `mem_findSentinel__anon_bffb17295bb9.loop4` (a walk that counts its steps, `loop_exact`): `mem_findSentinel__anon_bffb17295bb9.loop4.inv` without the plain mode, at the exact count `n` of the body runs left before the last one.
`s0` holds the locals at loop entry. -/
@[fsym_inv] def mem_findSentinel__anon_bffb17295bb9.loop4.credits.inv (p0 : Zig.Ptr) (s0 : mem_findSentinel__anon_bffb17295bb9Locals) (a0 : List (BitVec 32)) (s : mem_findSentinel__anon_bffb17295bb9Locals) (n : Nat) : FAssn :=
  ⟪s0.i.toNat ≤ s.i.toNat ∧
      s.i.toNat ≤ prefixLen (fun _ v => v ≠ (0 : BitVec 32)) a0 ∧
      prefixLen (fun _ v => v ≠ (0 : BitVec 32)) a0 < a0.length ∧
      n = prefixLen (fun _ v => v ≠ (0 : BitVec 32)) a0 - s.i.toNat⟫ ⋆
    up (arr p0 a0)

/-- The exit post of `mem_findSentinel__anon_bffb17295bb9.loop4.credits`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def mem_findSentinel__anon_bffb17295bb9.loop4.credits.post (p0 : Zig.Ptr) (s0 : mem_findSentinel__anon_bffb17295bb9Locals) (a0 : List (BitVec 32)) (r : mem_findSentinel__anon_bffb17295bb9Exit × mem_findSentinel__anon_bffb17295bb9Locals) : FAssn :=
  ⟪r.1 = mem_findSentinel__anon_bffb17295bb9Exit.br3 ∧
      r.2.i.toNat = prefixLen (fun _ v => v ≠ (0 : BitVec 32)) a0⟫ ⋆
    up (arr p0 a0)

end Search
