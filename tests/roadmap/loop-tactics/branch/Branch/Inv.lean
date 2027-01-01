-- air2lean-invgen: {"generator":{"lean":"4.34.0","modules":[["Air2Lean.InvGen","b06c3d5b71bef7b4c0f552f56823b9fce337959d56d7bfd56a3717212ffe4c7f"],["Air2Lean.InvGenBranch","d112dd8efbc64a6d0e1e25aabcff21245a651a031e92df753fec399a988bdd7f"],["Air2Lean.InvGenCalls","f19cf8d89727aff8052c11015bcf130ff2945a15071861d30c2cab00fadfded9"],["Air2Lean.InvGenConsume","9020c25450f0d7b40d1df5029457496c11237016d2263aeca15b6c3b382a09be"],["Air2Lean.InvGenContents","448ba748169bb86afb54b1ad5355045066e0d1e7b5caf5b366eff7d8f2895a68"],["Air2Lean.InvGenCount","33ccfbce3741b5a69001a87a3606f4d81d6ad2f5517fd3a95a966a35bfac3c20"],["Air2Lean.InvGenCountProtocol","31686dbae7f2574026b115022efeebb1a33313b8337804ef748810683f1e6d7b"],["Air2Lean.InvGenDigest","96b117bde5e31649cddd55a1231a07225b7080bf4f6859d29432f184129e311d"],["Air2Lean.InvGenFollow","9a735076460f6e4f75d47a4070229abb415f8d0f027ea80080676c410f97dbda"],["Air2Lean.InvGenHeap","030e78236978c2d5f7ee3845a6749fe1a5bcf143fb52e410f0000ae4055289f7"],["Air2Lean.InvGenIndexed","b3d01d1f24c985d26a358cc228b1703c216ac7d94b8bb702a6fdf7705fb8af8b"],["Air2Lean.InvGenKeep","5f700d2b948c5a26403d33893585e5295e63c0cc127986e521a659393a8a9f72"],["Air2Lean.InvGenMain","67f90f89e591b5e4a6c457785450e568f3a923408e8d82b36ed49dd67768bc92"],["Air2Lean.InvGenOffer","2f0cc2afa5eacb1be68ea92c8d154bea4f80aeba8819c43c9469d122a38c2ce5"],["Air2Lean.InvGenProtocol","ed88fd5e4c036d33a75c6b9e341847513d077f13c9d6dce99f6857292691e078"],["Air2Lean.InvGenRetry","c6790d7e6de46d842c2b503eb458d2de2f8c4e02c6c40eea82170e6ee50315ed"],["Air2Lean.InvGenState","f8d28c56ab62ff5da1eb5ecf29ababce95994260cbf98de12d4d3f24aeced846"],["Air2Lean.InvGenSwap","2693bdc6f52d10172b6aa17a4bb5364e5087bd1205f8d8308d6d80033cecac5b"],["Air2Lean.InvGenSwept","0bf02c342b7e9dfef30c83d3dd9bef09ebfa51cdac141451f766f03b85b18433"],["Air2Lean.InvGenSwitch","9e624e62b2a0e9c0aee2fc9c143c53e1e730be823e40e3629bba4cede1d97e9a"],["Air2Lean.InvGenValue","75c6ffa4cdc0dc5825e4afd5ec72d04d7662725a396503283a77ec1f9f4291c4"],["Air2Lean.InvGenWait","1db6d200bf88be0bbfd6dce45f8bf2b6f97099deb9d1fda8225308bdc8868900"],["Air2Lean.Names","ff001de88890760c80567d0faf573fc992039986507cc2e6eba9c2490f11bf61"],["Air2Lean.Revision","0abdb80bf11b8b7e1b0820755e2015f43cce91c00db65dd085b2a8afa6e65f8c"]],"revision":"a32b64d43eac7fbf6e2f75356e6025f8de7dd06fdfa1eaf83bb12e020a4cd9ab"},"inputs":[["tests/roadmap/loop-tactics/branch/Branch/Gen.lean","c2ee662de5b5c8ecd2c5ac2ce986ef93e10347e6d37268f2ff7895396cbcb5c7"]],"loops":[{"credits":{"none":"the body takes no step (`Zig.tick`): there is nothing to count"},"family":"branch","fingerprint":"1bbe8985670ebe4ccb5eda752aa32d0331780a0971c4f4215e8a453e8385a3c5","function":"budget","loop":"budget.loop8","pruned":[]},{"credits":{"none":"the body takes no step (`Zig.tick`): there is nothing to count"},"family":"branch","fingerprint":"8925ebaf5dec3bf6a04fde46eed08346764dd2f61288e3608343a6a45a4a19c2","function":"digits","loop":"digits.loop7","pruned":[]},{"fingerprint":"27d5e35eac01969011b76498d2c28e95b2d669b54cd3aa7a571e1ea6862d77a8","function":"doubling","loop":"doubling.loop7","none":"a local `total` that goes up by a value of itself"},{"credits":{"none":"the body takes no step (`Zig.tick`): there is nothing to count"},"family":"branch","fingerprint":"8b3d2f048f20d324ce5f8eaeb61c7d9350a5ca6cefa997b63ef5383f0e58e0ab","function":"halves","loop":"halves.loop9","pruned":[]},{"credits":{"none":"the body takes no step (`Zig.tick`): there is nothing to count"},"family":"branch","fingerprint":"09150e348e80ced4365f6bd72c901082038e137d9de9a4e50886a7f4c60ac950","function":"invoice","loop":"invoice.loop10","pruned":[]},{"fingerprint":"b826f1736dfd91ee610b1d2f676dd5900335e3401ca3dbe3e91aa3976da28426","function":"last","loop":"last.loop7","none":"a local `d` whose new value is not itself and a sum"},{"credits":{"none":"the body takes no step (`Zig.tick`): there is nothing to count"},"family":"branch","fingerprint":"2121e734c6aca8edde6abf06ad0a30a78dde817e18284586ca959a547fd29a59","function":"lenient","loop":"lenient.loop7","pruned":[]},{"credits":{"none":"the body takes no step (`Zig.tick`): there is nothing to count"},"family":"counted","fingerprint":"978a1259aed4cb47e6cc31ac4888dc85dbabe22ec61e45f94a73adcff2280ad8","function":"ones","loop":"ones.loop6","pruned":[{"fact":"s.i.toNat ≤ s0.i.toNat","residual":"cand1 p0 s0 { n := i12, i := i15 }","walk":1}]},{"fingerprint":"154cc37152fd22bb0446c2d29bd953946491437bed3e3fcf29e18ba3a5b177d9","function":"over","loop":"over.loop8","none":"a body that writes 2 locals, not one index"},{"fingerprint":"3525d8dfe6044bf1bb2c399c41cce436a0f4352e4d286e8435920343f44dd6de","function":"unary","loop":"unary.loop7","none":"a nested loop that is not a body of `Zig.MM` over the same locals"}],"module":"Branch.Gen","namespace":"Branch","output":"68cf5a91d3cb0bf48144aba732f183a218316ca80762da1eb8e968c1fbde4dfa","version":3}
import Branch.Gen
import ZigLean.Sep.Inv.Fold
import ZigLean.Sep.Inv.Prefix
import ZigLean.Sep.Inv.TSum
import ZigLean.Sep.Core.Ghost
import ZigLean.Sep.Fsym.AutoAttr
import ZigLean.Sep.Inv.ListSeg

/-!
Generated by `air2lean-invgen` (`docs/invariant-synthesis.md`) from `Branch.Gen`: do not edit.
Untrusted: the proofs that use these definitions are checked by the kernel.
-/

set_option linter.unusedVariables false

namespace Branch
open Zig Zig Zig.FAssn

/-- The invariant of `budget.loop8`, whose iteration branches: `local4` goes up by 1 below `i6.toNat`.
`s0` holds the locals at loop entry.
`total` goes up by its term of the sum (`tsumFrom`). -/
@[fsym_inv] def budget.loop8.inv (p0 : Array (BitVec 16)) (p1 : BitVec 32) (i6 : BitVec 64) (s0 : budgetLocals) (s : budgetLocals) : FAssn :=
  ⟪s0.local4.toNat ≤ s.local4.toNat ∧
      s.local4.toNat ≤ i6.toNat ∧
      (s.local4.toNat ≤ prefixLen (fun u y => (s0.total.toNat + tsumFrom s0.local4.toNat u fun u => p0[u]!.toNat) ≤ p1.toNat) p0.toList) ∧
      (s.total.toNat = s0.total.toNat + tsumFrom s0.local4.toNat s.local4.toNat fun u => p0[u]!.toNat) ∧
      (∀ (u : Nat) (h : u < p0.size), s0.local4.toNat ≤ u → u < i6.toNat → u < prefixLen (fun u y => (s0.total.toNat + tsumFrom s0.local4.toNat u fun u => p0[u]!.toNat) ≤ p1.toNat) p0.toList → (s0.total.toNat + tsumFrom s0.local4.toNat u fun u => p0[u]!.toNat) + p0[u].toNat < 2 ^ 32) ∧
      i6.toNat ≤ p0.size⟫

/-- The measure of `budget.loop8`: the iterations left. -/
@[fsym_inv] def budget.loop8.meas (p0 : Array (BitVec 16)) (p1 : BitVec 32) (i6 : BitVec 64) (s : budgetLocals) : Nat :=
  i6.toNat - s.local4.toNat

/-- The exit post of `budget.loop8`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def budget.loop8.post (p0 : Array (BitVec 16)) (p1 : BitVec 32) (i6 : BitVec 64) (s0 : budgetLocals) (r : budgetExit × budgetLocals) : FAssn :=
  ⟪(r.snd.total.toNat = s0.total.toNat + tsumFrom s0.local4.toNat r.snd.local4.toNat fun u => p0[u]!.toNat) ∧
      (match r.1 with
        | .ret w => (r.snd.local4.toNat = prefixLen (fun u y => (s0.total.toNat + tsumFrom s0.local4.toNat u fun u => p0[u]!.toNat) ≤ p1.toNat) p0.toList) ∧ (prefixLen (fun u y => (s0.total.toNat + tsumFrom s0.local4.toNat u fun u => p0[u]!.toNat) ≤ p1.toNat) p0.toList < i6.toNat) ∧ (w = (BitVec.ofNat 32 (s0.total.toNat + tsumFrom s0.local4.toNat r.snd.local4.toNat fun u => p0[u]!.toNat)))
        | .br7 => (r.snd.local4.toNat = i6.toNat) ∧ (i6.toNat ≤ prefixLen (fun u y => (s0.total.toNat + tsumFrom s0.local4.toNat u fun u => p0[u]!.toNat) ≤ p1.toNat) p0.toList)
        | _ => False)⟫

/-- The invariant of `digits.loop7`, whose iteration branches: `local3` goes up by 1 below `i5.toNat`.
`s0` holds the locals at loop entry.
`total` goes up by its term of the sum (`tsumFrom`).
The calls that the terms and tests state in place: `digit`. -/
@[fsym_inv] def digits.loop7.inv (p0 : Array (BitVec 8)) (i5 : BitVec 64) (s0 : digitsLocals) (s : digitsLocals) : FAssn :=
  ⟪s0.local3.toNat ≤ s.local3.toNat ∧
      s.local3.toNat ≤ i5.toNat ∧
      (s.local3.toNat ≤ prefixLen (fun u y => ¬y.toNat = 95 ∧ 48 ≤ y.toNat ∧ y.toNat ≤ 57) p0.toList) ∧
      (s.total.toNat = s0.total.toNat + tsumFrom s0.local3.toNat s.local3.toNat fun u => p0[u]!.toNat - 48) ∧
      (∀ (u : Nat) (h : u < p0.size), s0.local3.toNat ≤ u → u < i5.toNat → u < prefixLen (fun u y => ¬y.toNat = 95 ∧ 48 ≤ y.toNat ∧ y.toNat ≤ 57) p0.toList → (s0.total.toNat + tsumFrom s0.local3.toNat u fun u => p0[u]!.toNat - 48) + (p0[u].toNat - 48) < 2 ^ 32) ∧
      i5.toNat ≤ p0.size⟫

/-- The measure of `digits.loop7`: the iterations left. -/
@[fsym_inv] def digits.loop7.meas (p0 : Array (BitVec 8)) (i5 : BitVec 64) (s : digitsLocals) : Nat :=
  i5.toNat - s.local3.toNat

/-- The exit post of `digits.loop7`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def digits.loop7.post (p0 : Array (BitVec 8)) (i5 : BitVec 64) (s0 : digitsLocals) (r : digitsExit × digitsLocals) : FAssn :=
  ⟪(r.snd.total.toNat = s0.total.toNat + tsumFrom s0.local3.toNat r.snd.local3.toNat fun u => p0[u]!.toNat - 48) ∧
      (match r.1 with
        | .ret w => (r.snd.local3.toNat = prefixLen (fun u y => ¬y.toNat = 95 ∧ 48 ≤ y.toNat ∧ y.toNat ≤ 57) p0.toList) ∧ (prefixLen (fun u y => ¬y.toNat = 95 ∧ 48 ≤ y.toNat ∧ y.toNat ≤ 57) p0.toList < i5.toNat) ∧ ((p0[r.snd.local3.toNat]!.toNat = 95) ∧ (w = Except.error "Separator") ∨ ((¬p0[r.snd.local3.toNat]!.toNat = 95) ∧ (p0[r.snd.local3.toNat]!.toNat < 48) ∨ (¬p0[r.snd.local3.toNat]!.toNat = 95) ∧ (48 ≤ p0[r.snd.local3.toNat]!.toNat) ∧ (57 < p0[r.snd.local3.toNat]!.toNat)) ∧ (w = Except.error "NotDigit"))
        | .br6 => (r.snd.local3.toNat = i5.toNat) ∧ (i5.toNat ≤ prefixLen (fun u y => ¬y.toNat = 95 ∧ 48 ≤ y.toNat ∧ y.toNat ≤ 57) p0.toList)
        | _ => False)⟫

/-- The invariant of `halves.loop9`, whose iteration branches: `local5` goes up by 1 below `i7.toNat`.
`s0` holds the locals at loop entry.
`low` goes up by its term of the sum (`tsumFrom`).
`high` goes up by its term of the sum (`tsumFrom`). -/
@[fsym_inv] def halves.loop9.inv (p0 : Array (BitVec 16)) (i7 : BitVec 64) (s0 : halvesLocals) (s : halvesLocals) : FAssn :=
  ⟪s0.local5.toNat ≤ s.local5.toNat ∧
      s.local5.toNat ≤ i7.toNat ∧
      (s.low.toNat = s0.low.toNat + tsumFrom s0.local5.toNat s.local5.toNat fun u => if p0[u]!.toNat < 32768 then p0[u]!.toNat else 0) ∧
      (s.high.toNat = s0.high.toNat + tsumFrom s0.local5.toNat s.local5.toNat fun u => if p0[u]!.toNat < 32768 then 0 else 1) ∧
      (∀ (u : Nat) (h : u < p0.size), s0.local5.toNat ≤ u → u < i7.toNat → ((s0.low.toNat + tsumFrom s0.local5.toNat u fun u => if p0[u]!.toNat < 32768 then p0[u]!.toNat else 0) + if p0[u].toNat < 32768 then p0[u].toNat else 0) < 2 ^ 32) ∧
      (∀ (u : Nat) (h : u < p0.size), s0.local5.toNat ≤ u → u < i7.toNat → ((s0.high.toNat + tsumFrom s0.local5.toNat u fun u => if p0[u]!.toNat < 32768 then 0 else 1) + if p0[u].toNat < 32768 then 0 else 1) < 2 ^ 32) ∧
      i7.toNat ≤ p0.size⟫

/-- The measure of `halves.loop9`: the iterations left. -/
@[fsym_inv] def halves.loop9.meas (p0 : Array (BitVec 16)) (i7 : BitVec 64) (s : halvesLocals) : Nat :=
  i7.toNat - s.local5.toNat

/-- The exit post of `halves.loop9`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def halves.loop9.post (p0 : Array (BitVec 16)) (i7 : BitVec 64) (s0 : halvesLocals) (r : halvesExit × halvesLocals) : FAssn :=
  ⟪(r.snd.low.toNat = s0.low.toNat + tsumFrom s0.local5.toNat r.snd.local5.toNat fun u => if p0[u]!.toNat < 32768 then p0[u]!.toNat else 0) ∧
      (r.snd.high.toNat = s0.high.toNat + tsumFrom s0.local5.toNat r.snd.local5.toNat fun u => if p0[u]!.toNat < 32768 then 0 else 1) ∧
      (match r.1 with
        | .br8 => r.snd.local5.toNat = i7.toNat
        | _ => False)⟫

/-- The invariant of `invoice.loop10`, whose iteration branches: `local6` goes up by 1 below `i8.toNat`.
`s0` holds the locals at loop entry.
`number` goes up by its term of the sum (`tsumFrom`).
`total` goes up by its term of the sum (`tsumFrom`).
The calls that the terms and tests state in place: `charge`. -/
@[fsym_inv] def invoice.loop10.inv (p0 : Array Branch.Order) (p1 : BitVec 16) (i8 : BitVec 64) (s0 : invoiceLocals) (s : invoiceLocals) : FAssn :=
  ⟪s0.local6.toNat ≤ s.local6.toNat ∧
      s.local6.toNat ≤ i8.toNat ∧
      (s.number.toNat = s0.number.toNat + tsumFrom s0.local6.toNat s.local6.toNat fun u => p0[u]!.count.toNat) ∧
      (s.total.toNat = s0.total.toNat + tsumFrom s0.local6.toNat s.local6.toNat fun u => if p0[u]!.gift = true then p1.toNat + (s0.number.toNat + tsumFrom s0.local6.toNat u fun u => p0[u]!.count.toNat) else p0[u]!.count.toNat * p0[u]!.price.toNat + (s0.number.toNat + tsumFrom s0.local6.toNat u fun u => p0[u]!.count.toNat)) ∧
      (∀ (u : Nat) (h : u < p0.size), s0.local6.toNat ≤ u → u < i8.toNat → (s0.number.toNat + tsumFrom s0.local6.toNat u fun u => p0[u]!.count.toNat) + p0[u].count.toNat < 2 ^ 32) ∧
      (∀ (u : Nat) (h : u < p0.size), s0.local6.toNat ≤ u → u < i8.toNat → ((s0.total.toNat + tsumFrom s0.local6.toNat u fun u => if p0[u]!.gift = true then p1.toNat + (s0.number.toNat + tsumFrom s0.local6.toNat u fun u => p0[u]!.count.toNat) else p0[u]!.count.toNat * p0[u]!.price.toNat + (s0.number.toNat + tsumFrom s0.local6.toNat u fun u => p0[u]!.count.toNat)) + if p0[u].gift = true then p1.toNat + (s0.number.toNat + tsumFrom s0.local6.toNat u fun u => p0[u]!.count.toNat) else p0[u].count.toNat * p0[u].price.toNat + (s0.number.toNat + tsumFrom s0.local6.toNat u fun u => p0[u]!.count.toNat)) < 2 ^ 64) ∧
      (∀ (u : Nat) (h : u < p0.size), p0[u].gift = true → s0.local6.toNat ≤ u → u < i8.toNat → p1.toNat + (s0.number.toNat + tsumFrom s0.local6.toNat u fun u => p0[u]!.count.toNat) < 2 ^ 32) ∧
      (∀ (u : Nat) (h : u < p0.size), p0[u].gift = false → s0.local6.toNat ≤ u → u < i8.toNat → p0[u].count.toNat * p0[u].price.toNat < 2 ^ 32) ∧
      (∀ (u : Nat) (h : u < p0.size), p0[u].gift = false → s0.local6.toNat ≤ u → u < i8.toNat → p0[u].count.toNat * p0[u].price.toNat + (s0.number.toNat + tsumFrom s0.local6.toNat u fun u => p0[u]!.count.toNat) < 2 ^ 32) ∧
      i8.toNat ≤ p0.size⟫

/-- The measure of `invoice.loop10`: the iterations left. -/
@[fsym_inv] def invoice.loop10.meas (p0 : Array Branch.Order) (p1 : BitVec 16) (i8 : BitVec 64) (s : invoiceLocals) : Nat :=
  i8.toNat - s.local6.toNat

/-- The exit post of `invoice.loop10`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def invoice.loop10.post (p0 : Array Branch.Order) (p1 : BitVec 16) (i8 : BitVec 64) (s0 : invoiceLocals) (r : invoiceExit × invoiceLocals) : FAssn :=
  ⟪(r.snd.number.toNat = s0.number.toNat + tsumFrom s0.local6.toNat r.snd.local6.toNat fun u => p0[u]!.count.toNat) ∧
      (r.snd.total.toNat = s0.total.toNat + tsumFrom s0.local6.toNat r.snd.local6.toNat fun u => if p0[u]!.gift = true then p1.toNat + (s0.number.toNat + tsumFrom s0.local6.toNat u fun u => p0[u]!.count.toNat) else p0[u]!.count.toNat * p0[u]!.price.toNat + (s0.number.toNat + tsumFrom s0.local6.toNat u fun u => p0[u]!.count.toNat)) ∧
      (match r.1 with
        | .br9 => r.snd.local6.toNat = i8.toNat
        | _ => False)⟫

/-- The invariant of `lenient.loop7`, whose iteration branches: `local3` goes up by 1 below `i5.toNat`.
`s0` holds the locals at loop entry.
`total` goes up by its term of the sum (`tsumFrom`).
The calls that the terms and tests state in place: `digit`. -/
@[fsym_inv] def lenient.loop7.inv (p0 : Array (BitVec 8)) (i5 : BitVec 64) (s0 : lenientLocals) (s : lenientLocals) : FAssn :=
  ⟪s0.local3.toNat ≤ s.local3.toNat ∧
      s.local3.toNat ≤ i5.toNat ∧
      (s.total.toNat = s0.total.toNat + tsumFrom s0.local3.toNat s.local3.toNat fun u => if p0[u]!.toNat = 95 then 1 else if p0[u]!.toNat < 48 then 1 else if 57 < p0[u]!.toNat then 1 else p0[u]!.toNat - 48) ∧
      (∀ (u : Nat) (h : u < p0.size), s0.local3.toNat ≤ u → u < i5.toNat → ((s0.total.toNat + tsumFrom s0.local3.toNat u fun u => if p0[u]!.toNat = 95 then 1 else if p0[u]!.toNat < 48 then 1 else if 57 < p0[u]!.toNat then 1 else p0[u]!.toNat - 48) + if p0[u].toNat = 95 then 1 else if p0[u].toNat < 48 then 1 else if 57 < p0[u].toNat then 1 else p0[u].toNat - 48) < 2 ^ 32) ∧
      i5.toNat ≤ p0.size⟫

/-- The measure of `lenient.loop7`: the iterations left. -/
@[fsym_inv] def lenient.loop7.meas (p0 : Array (BitVec 8)) (i5 : BitVec 64) (s : lenientLocals) : Nat :=
  i5.toNat - s.local3.toNat

/-- The exit post of `lenient.loop7`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def lenient.loop7.post (p0 : Array (BitVec 8)) (i5 : BitVec 64) (s0 : lenientLocals) (r : lenientExit × lenientLocals) : FAssn :=
  ⟪(r.snd.total.toNat = s0.total.toNat + tsumFrom s0.local3.toNat r.snd.local3.toNat fun u => if p0[u]!.toNat = 95 then 1 else if p0[u]!.toNat < 48 then 1 else if 57 < p0[u]!.toNat then 1 else p0[u]!.toNat - 48) ∧
      (match r.1 with
        | .br6 => r.snd.local3.toNat = i5.toNat
        | _ => False)⟫

/-- The invariant of `ones.loop6`, a counted loop: `i` goes up by 1 while `i < p0`.
`s0` holds the locals at loop entry.
`n` goes up by `(fun u => 1) i` per iteration. -/
@[fsym_inv] def ones.loop6.inv (p0 : BitVec 8) (s0 : onesLocals) (s : onesLocals) : FAssn :=
  ⟪s0.i.toNat ≤ s.i.toNat ∧
      s.i.toNat ≤ p0.toNat ∧
      s0.n.toNat + (tsum p0.toNat (fun u => 1) - tsum s0.i.toNat (fun u => 1)) < 2 ^ 32 ∧
      s.n.toNat + (tsum p0.toNat (fun u => 1) - tsum s.i.toNat (fun u => 1)) = s0.n.toNat + (tsum p0.toNat (fun u => 1) - tsum s0.i.toNat (fun u => 1))⟫

/-- The measure of `ones.loop6`: the iterations left. -/
@[fsym_inv] def ones.loop6.meas (p0 : BitVec 8) (s : onesLocals) : Nat :=
  p0.toNat - s.i.toNat

/-- The exit post of `ones.loop6`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def ones.loop6.post (p0 : BitVec 8) (s0 : onesLocals) (r : onesExit × onesLocals) : FAssn :=
  ⟪r.1 = onesExit.br5 ∧
      r.2.i.toNat = p0.toNat ∧
      r.2.n.toNat = s0.n.toNat + (tsum p0.toNat (fun u => 1) - tsum s0.i.toNat (fun u => 1))⟫

end Branch
