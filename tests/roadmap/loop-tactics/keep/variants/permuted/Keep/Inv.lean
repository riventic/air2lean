-- air2lean-invgen: {"contracts":["Keep.node","Keep.count","Keep.values","Keep.valuesFrom"],"generator":{"lean":"4.34.0","modules":[["Air2Lean.InvGen","b06c3d5b71bef7b4c0f552f56823b9fce337959d56d7bfd56a3717212ffe4c7f"],["Air2Lean.InvGenBranch","d112dd8efbc64a6d0e1e25aabcff21245a651a031e92df753fec399a988bdd7f"],["Air2Lean.InvGenCalls","f19cf8d89727aff8052c11015bcf130ff2945a15071861d30c2cab00fadfded9"],["Air2Lean.InvGenConsume","9020c25450f0d7b40d1df5029457496c11237016d2263aeca15b6c3b382a09be"],["Air2Lean.InvGenContents","448ba748169bb86afb54b1ad5355045066e0d1e7b5caf5b366eff7d8f2895a68"],["Air2Lean.InvGenCount","33ccfbce3741b5a69001a87a3606f4d81d6ad2f5517fd3a95a966a35bfac3c20"],["Air2Lean.InvGenCountProtocol","31686dbae7f2574026b115022efeebb1a33313b8337804ef748810683f1e6d7b"],["Air2Lean.InvGenDigest","96b117bde5e31649cddd55a1231a07225b7080bf4f6859d29432f184129e311d"],["Air2Lean.InvGenFollow","9a735076460f6e4f75d47a4070229abb415f8d0f027ea80080676c410f97dbda"],["Air2Lean.InvGenHeap","030e78236978c2d5f7ee3845a6749fe1a5bcf143fb52e410f0000ae4055289f7"],["Air2Lean.InvGenIndexed","b3d01d1f24c985d26a358cc228b1703c216ac7d94b8bb702a6fdf7705fb8af8b"],["Air2Lean.InvGenKeep","5f700d2b948c5a26403d33893585e5295e63c0cc127986e521a659393a8a9f72"],["Air2Lean.InvGenMain","67f90f89e591b5e4a6c457785450e568f3a923408e8d82b36ed49dd67768bc92"],["Air2Lean.InvGenOffer","2f0cc2afa5eacb1be68ea92c8d154bea4f80aeba8819c43c9469d122a38c2ce5"],["Air2Lean.InvGenProtocol","ed88fd5e4c036d33a75c6b9e341847513d077f13c9d6dce99f6857292691e078"],["Air2Lean.InvGenRetry","c6790d7e6de46d842c2b503eb458d2de2f8c4e02c6c40eea82170e6ee50315ed"],["Air2Lean.InvGenState","f8d28c56ab62ff5da1eb5ecf29ababce95994260cbf98de12d4d3f24aeced846"],["Air2Lean.InvGenSwap","2693bdc6f52d10172b6aa17a4bb5364e5087bd1205f8d8308d6d80033cecac5b"],["Air2Lean.InvGenSwept","0bf02c342b7e9dfef30c83d3dd9bef09ebfa51cdac141451f766f03b85b18433"],["Air2Lean.InvGenSwitch","9e624e62b2a0e9c0aee2fc9c143c53e1e730be823e40e3629bba4cede1d97e9a"],["Air2Lean.InvGenValue","75c6ffa4cdc0dc5825e4afd5ec72d04d7662725a396503283a77ec1f9f4291c4"],["Air2Lean.InvGenWait","1db6d200bf88be0bbfd6dce45f8bf2b6f97099deb9d1fda8225308bdc8868900"],["Air2Lean.Names","ff001de88890760c80567d0faf573fc992039986507cc2e6eba9c2490f11bf61"],["Air2Lean.Revision","0abdb80bf11b8b7e1b0820755e2015f43cce91c00db65dd085b2a8afa6e65f8c"]],"revision":"a32b64d43eac7fbf6e2f75356e6025f8de7dd06fdfa1eaf83bb12e020a4cd9ab"},"inputs":[["tests/roadmap/loop-tactics/keep/variants/permuted/Keep/Gen.lean","8775970114faec803b6b81b00f65d758fdd0dfad3c15ed112d4535b19e922030"],["tests/roadmap/loop-tactics/keep/KeepSpec.lean","918dcfd30d1a65eda7c734b5675850b902fdd0d5397463a14de50c41d148854b"]],"loops":[{"credits":{"count":"zs.length"},"family":"keeping-walk","fingerprint":"246aed48f377366682a4f6770eeec6093ecdeff7b261b3418e1275e0d57bcc59","function":"above","loop":"above.loop10","pruned":[{"fact":"s.sum.toNat + count zs = s0.sum.toNat + count xs","residual":"cand5 p1 (ys.reverse ++ i23 :: tail✝) s0 { kept := some p, sum := i24, it := i31 } (i23 :: ys) tail✝ tail✝.length","walk":1},{"fact":"(s.kept = none → ys.length = 0)","residual":"cand4 p1 (ys.reverse ++ i18 :: tail✝) s0 { kept := s.kept, sum := s.sum, it := i31 } (i18 :: ys) tail✝ tail✝.length","walk":1},{"fact":"s.sum.toNat + values zs = s0.sum.toNat + values xs","residual":"cand7 p1 (ys.reverse ++ i18 :: tail✝) s0 { kept := s.kept, sum := s.sum, it := i31 } (i18 :: ys) tail✝ tail✝.length","walk":1},{"fact":"s0.sum.toNat + count xs < 2 ^ 32","for":"s.sum.toNat + count zs = s0.sum.toNat + count xs","walk":1},{"fact":"s0.sum.toNat + values xs < 2 ^ 32","for":"s.sum.toNat + values zs = s0.sum.toNat + values xs","walk":1}]},{"fingerprint":"c7e4a1a1a5cafcb9c24e8336d21496d991f45b6203a9931ac5471f59e6c323e1","function":"everyOther","loop":"everyOther.loop6","none":"the cursor `it` does not go on to a pointer loaded from the node"},{"fingerprint":"75aabb5204f323f91869e0407fde450718c8937ab08c9a29ea6254a3e5cb3bdf","function":"find","loop":"find.loop7","none":"an exit at a node (`break`, `return`): the walk ends before the list does"},{"credits":{"count":"zs.length"},"family":"keeping-walk","fingerprint":"9d02e3014d9ddaba5eec60cc5c10880b2e1116e2c0da39e58b078d05c38883f9","function":"largest","loop":"largest.loop8","pruned":[]},{"credits":{"count":"zs.length"},"family":"keeping-walk","fingerprint":"aeaa7fcbdd3e53d51d6db80fc6561e0d087ac8150d40dc4a9f221fe96c261e4e","function":"last","loop":"last.loop6","pruned":[]},{"credits":{"count":"zs.length"},"family":"keeping-walk","fingerprint":"8a3d218a980e862f083c201fe04dcf4fcc608f58c2ecf9cb19b8899662098493","function":"smallest","loop":"smallest.loop14","pruned":[{"fact":"(s.best = none → ys.length = 0)","residual":"cand6 p1 (ys.reverse ++ i22 :: tail✝) s0\n  { best := s.best, best_prev := s.best_prev, best_val := s.best_val, before := some p, it := i45 } (i22 :: ys) tail✝\n  tail✝.length","walk":1}]},{"credits":{"count":"zs.length"},"family":"keeping-walk","fingerprint":"d2b067086fc9d8cc9202dafead535c79f967a41234dcd933b4091ce6c56d16e2","function":"total","loop":"total.loop9","pruned":[{"fact":"s.sum.toNat + count zs = s0.sum.toNat + count xs","residual":"cand4 (ys.reverse ++ i20 :: tail✝) s0 { n := i16, sum := i22, it := i25 } (i20 :: ys) tail✝ tail✝.length","walk":1},{"fact":"s.n.toNat + values zs = s0.n.toNat + values xs","residual":"cand6 (ys.reverse ++ i20 :: tail✝) s0 { n := i16, sum := i22, it := i25 } (i20 :: ys) tail✝ tail✝.length","walk":1},{"fact":"s0.sum.toNat + count xs < 2 ^ 64","for":"s.sum.toNat + count zs = s0.sum.toNat + count xs","walk":1},{"fact":"s0.n.toNat + values xs < 2 ^ 32","for":"s.n.toNat + values zs = s0.n.toNat + values xs","walk":1}]}],"module":"Keep.Gen","namespace":"Keep","output":"5bc3a8c91cff4feb6a2203e72a995e84846ac1a816e27d12b79aa9ab9335f93f","specs":["KeepSpec"],"version":3}
import Keep.Gen
import KeepSpec
import ZigLean.Sep.Inv.Walked
import ZigLean.Sep.Core.Ghost
import ZigLean.Sep.Fsym.AutoAttr
import ZigLean.Sep.Inv.ListSeg

/-!
Generated by `air2lean-invgen` (`docs/invariant-synthesis.md`) from `Keep.Gen`: do not edit.
Untrusted: the proofs that use these definitions are checked by the kernel.
-/

set_option linter.unusedVariables false

namespace Keep
open Zig Zig Zig.FAssn

/-- What an iteration of `above.loop10` at the node `C` does to its pointer locals, `s'` before it and `s` after. -/
def above.loop10.step (C : Zig.Ptr) (s' s : aboveLocals) : Prop :=
  (s.kept = some C ∨
    s.kept = s'.kept)

/-- The invariant of `above.loop10`, a walk of the list `xs` at `it` that keeps nodes (`kept`) and adds up its items: `ys` are
the nodes passed, last first, with `above.loop10.step` for each, and `zs` the `n` nodes left.
`s0` holds the locals at loop entry. -/
@[fsym_inv] def above.loop10.inv (p1 : BitVec 32) (xs : List (BitVec 32)) (s0 : aboveLocals) (s : aboveLocals) (n : Nat) : FAssn :=
  FAssn.ex fun ys : List (BitVec 32) => FAssn.ex fun zs : List (BitVec 32) =>
    ⟪xs = ys.reverse ++ zs ∧
      zs.length = n ∧
      Known s.kept ∧
      (s.kept = none → s.sum = 0) ∧
      s.sum.toNat + valuesFrom p1 zs = s0.sum.toNat + valuesFrom p1 xs ∧
      s0.sum.toNat + valuesFrom p1 xs < 2 ^ 32⟫ ⋆
    walked node Keep.above.loop10.step s0.it s0 s.it s ys ⋆
    listSeg node s.it none zs ⋆
    plain

/-- The exit post of `above.loop10`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def above.loop10.post (p1 : BitVec 32) (xs : List (BitVec 32)) (s0 : aboveLocals) (r : aboveExit × aboveLocals) : FAssn :=
  ⟪r.1 = aboveExit.br9 ∧
      r.2.it = none ∧
      Known r.2.kept ∧
      r.2.sum.toNat = s0.sum.toNat + valuesFrom p1 xs⟫ ⋆
    walked node Keep.above.loop10.step s0.it s0 none r.2 xs.reverse ⋆
    plain

/-- The credit-mode invariant of `above.loop10` (a walk that counts its steps, `loop_exact`): `above.loop10.inv` without the plain mode, at the exact count `n` of the body runs left before the last one.
`s0` holds the locals at loop entry. -/
@[fsym_inv] def above.loop10.credits.inv (p1 : BitVec 32) (xs : List (BitVec 32)) (s0 : aboveLocals) (s : aboveLocals) (n : Nat) : FAssn :=
  FAssn.ex fun ys : List (BitVec 32) => FAssn.ex fun zs : List (BitVec 32) =>
    ⟪xs = ys.reverse ++ zs ∧
      zs.length = n ∧
      Known s.kept ∧
      (s.kept = none → s.sum = 0) ∧
      s.sum.toNat + valuesFrom p1 zs = s0.sum.toNat + valuesFrom p1 xs ∧
      s0.sum.toNat + valuesFrom p1 xs < 2 ^ 32⟫ ⋆
    walked node Keep.above.loop10.step s0.it s0 s.it s ys ⋆
    listSeg node s.it none zs

/-- The exit post of `above.loop10.credits`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def above.loop10.credits.post (p1 : BitVec 32) (xs : List (BitVec 32)) (s0 : aboveLocals) (r : aboveExit × aboveLocals) : FAssn :=
  ⟪r.1 = aboveExit.br9 ∧
      r.2.it = none ∧
      Known r.2.kept ∧
      r.2.sum.toNat = s0.sum.toNat + valuesFrom p1 xs⟫ ⋆
    walked node Keep.above.loop10.step s0.it s0 none r.2 xs.reverse

/-- What an iteration of `largest.loop8` at the node `C` does to its pointer locals, `s'` before it and `s` after. -/
def largest.loop8.step (C : Zig.Ptr) (s' s : largestLocals) : Prop :=
  (s.best = some C ∨
    s.best = s'.best)

/-- The invariant of `largest.loop8`, a walk of the list `xs` at `it` that keeps nodes (`best`): `ys` are
the nodes passed, last first, with `largest.loop8.step` for each, and `zs` the `n` nodes left.
`s0` holds the locals at loop entry. -/
@[fsym_inv] def largest.loop8.inv (xs : List (BitVec 32)) (s0 : largestLocals) (s : largestLocals) (n : Nat) : FAssn :=
  FAssn.ex fun ys : List (BitVec 32) => FAssn.ex fun zs : List (BitVec 32) =>
    ⟪xs = ys.reverse ++ zs ∧
      zs.length = n ∧
      Known s.best ∧
      (s.best = none → s.max = 0) ∧
      (s.best = none → ys.length = 0)⟫ ⋆
    walked node Keep.largest.loop8.step s0.it s0 s.it s ys ⋆
    listSeg node s.it none zs ⋆
    plain

/-- The exit post of `largest.loop8`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def largest.loop8.post (xs : List (BitVec 32)) (s0 : largestLocals) (r : largestExit × largestLocals) : FAssn :=
  ⟪r.1 = largestExit.br7 ∧
      r.2.it = none ∧
      Known r.2.best ∧
      (r.2.best = none → xs.length = 0)⟫ ⋆
    walked node Keep.largest.loop8.step s0.it s0 none r.2 xs.reverse ⋆
    plain

/-- The credit-mode invariant of `largest.loop8` (a walk that counts its steps, `loop_exact`): `largest.loop8.inv` without the plain mode, at the exact count `n` of the body runs left before the last one.
`s0` holds the locals at loop entry. -/
@[fsym_inv] def largest.loop8.credits.inv (xs : List (BitVec 32)) (s0 : largestLocals) (s : largestLocals) (n : Nat) : FAssn :=
  FAssn.ex fun ys : List (BitVec 32) => FAssn.ex fun zs : List (BitVec 32) =>
    ⟪xs = ys.reverse ++ zs ∧
      zs.length = n ∧
      Known s.best ∧
      (s.best = none → s.max = 0) ∧
      (s.best = none → ys.length = 0)⟫ ⋆
    walked node Keep.largest.loop8.step s0.it s0 s.it s ys ⋆
    listSeg node s.it none zs

/-- The exit post of `largest.loop8.credits`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def largest.loop8.credits.post (xs : List (BitVec 32)) (s0 : largestLocals) (r : largestExit × largestLocals) : FAssn :=
  ⟪r.1 = largestExit.br7 ∧
      r.2.it = none ∧
      Known r.2.best ∧
      (r.2.best = none → xs.length = 0)⟫ ⋆
    walked node Keep.largest.loop8.step s0.it s0 none r.2 xs.reverse

/-- What an iteration of `last.loop6` at the node `C` does to its pointer locals, `s'` before it and `s` after. -/
def last.loop6.step (C : Zig.Ptr) (s' s : lastLocals) : Prop :=
  s.found = some C

/-- The invariant of `last.loop6`, a walk of the list `xs` at `it` that keeps nodes: `ys` are
the nodes passed, last first, with `last.loop6.step` for each, and `zs` the `n` nodes left.
`s0` holds the locals at loop entry. -/
@[fsym_inv] def last.loop6.inv (xs : List (BitVec 32)) (s0 : lastLocals) (s : lastLocals) (n : Nat) : FAssn :=
  FAssn.ex fun ys : List (BitVec 32) => FAssn.ex fun zs : List (BitVec 32) =>
    ⟪xs = ys.reverse ++ zs ∧
      zs.length = n ∧
      Known s.found⟫ ⋆
    walked node Keep.last.loop6.step s0.it s0 s.it s ys ⋆
    listSeg node s.it none zs ⋆
    plain

/-- The exit post of `last.loop6`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def last.loop6.post (xs : List (BitVec 32)) (s0 : lastLocals) (r : lastExit × lastLocals) : FAssn :=
  ⟪r.1 = lastExit.br5 ∧
      r.2.it = none ∧
      Known r.2.found⟫ ⋆
    walked node Keep.last.loop6.step s0.it s0 none r.2 xs.reverse ⋆
    plain

/-- The credit-mode invariant of `last.loop6` (a walk that counts its steps, `loop_exact`): `last.loop6.inv` without the plain mode, at the exact count `n` of the body runs left before the last one.
`s0` holds the locals at loop entry. -/
@[fsym_inv] def last.loop6.credits.inv (xs : List (BitVec 32)) (s0 : lastLocals) (s : lastLocals) (n : Nat) : FAssn :=
  FAssn.ex fun ys : List (BitVec 32) => FAssn.ex fun zs : List (BitVec 32) =>
    ⟪xs = ys.reverse ++ zs ∧
      zs.length = n ∧
      Known s.found⟫ ⋆
    walked node Keep.last.loop6.step s0.it s0 s.it s ys ⋆
    listSeg node s.it none zs

/-- The exit post of `last.loop6.credits`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def last.loop6.credits.post (xs : List (BitVec 32)) (s0 : lastLocals) (r : lastExit × lastLocals) : FAssn :=
  ⟪r.1 = lastExit.br5 ∧
      r.2.it = none ∧
      Known r.2.found⟫ ⋆
    walked node Keep.last.loop6.step s0.it s0 none r.2 xs.reverse

/-- What an iteration of `smallest.loop14` at the node `C` does to its pointer locals, `s'` before it and `s` after. -/
def smallest.loop14.step (C : Zig.Ptr) (s' s : smallestLocals) : Prop :=
  s.before = some C ∧ (s.best = some C ∧ s.best_prev = s'.before ∨
    s.best = s'.best ∧ s.best_prev = s'.best_prev)

/-- The invariant of `smallest.loop14`, a walk of the list `xs` at `it` that keeps nodes (`best`): `ys` are
the nodes passed, last first, with `smallest.loop14.step` for each, and `zs` the `n` nodes left.
`s0` holds the locals at loop entry. -/
@[fsym_inv] def smallest.loop14.inv (p1 : BitVec 32) (xs : List (BitVec 32)) (s0 : smallestLocals) (s : smallestLocals) (n : Nat) : FAssn :=
  FAssn.ex fun ys : List (BitVec 32) => FAssn.ex fun zs : List (BitVec 32) =>
    ⟪xs = ys.reverse ++ zs ∧
      zs.length = n ∧
      Known s.best ∧
      Known s.best_prev ∧
      Known s.before ∧
      (s.best = none → s.best_val = 4294967295)⟫ ⋆
    walked node Keep.smallest.loop14.step s0.it s0 s.it s ys ⋆
    listSeg node s.it none zs ⋆
    plain

/-- The exit post of `smallest.loop14`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def smallest.loop14.post (p1 : BitVec 32) (xs : List (BitVec 32)) (s0 : smallestLocals) (r : smallestExit × smallestLocals) : FAssn :=
  ⟪r.1 = smallestExit.br13 ∧
      r.2.it = none ∧
      Known r.2.best ∧
      Known r.2.best_prev ∧
      Known r.2.before⟫ ⋆
    walked node Keep.smallest.loop14.step s0.it s0 none r.2 xs.reverse ⋆
    plain

/-- The credit-mode invariant of `smallest.loop14` (a walk that counts its steps, `loop_exact`): `smallest.loop14.inv` without the plain mode, at the exact count `n` of the body runs left before the last one.
`s0` holds the locals at loop entry. -/
@[fsym_inv] def smallest.loop14.credits.inv (p1 : BitVec 32) (xs : List (BitVec 32)) (s0 : smallestLocals) (s : smallestLocals) (n : Nat) : FAssn :=
  FAssn.ex fun ys : List (BitVec 32) => FAssn.ex fun zs : List (BitVec 32) =>
    ⟪xs = ys.reverse ++ zs ∧
      zs.length = n ∧
      Known s.best ∧
      Known s.best_prev ∧
      Known s.before ∧
      (s.best = none → s.best_val = 4294967295)⟫ ⋆
    walked node Keep.smallest.loop14.step s0.it s0 s.it s ys ⋆
    listSeg node s.it none zs

/-- The exit post of `smallest.loop14.credits`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def smallest.loop14.credits.post (p1 : BitVec 32) (xs : List (BitVec 32)) (s0 : smallestLocals) (r : smallestExit × smallestLocals) : FAssn :=
  ⟪r.1 = smallestExit.br13 ∧
      r.2.it = none ∧
      Known r.2.best ∧
      Known r.2.best_prev ∧
      Known r.2.before⟫ ⋆
    walked node Keep.smallest.loop14.step s0.it s0 none r.2 xs.reverse

/-- The invariant of `total.loop9`, a walk of the list `xs` at `it` that adds up its items: `ys` are
the nodes passed, last first, and `zs` the `n` nodes left.
`s0` holds the locals at loop entry. -/
@[fsym_inv] def total.loop9.inv (xs : List (BitVec 32)) (s0 : totalLocals) (s : totalLocals) (n : Nat) : FAssn :=
  FAssn.ex fun ys : List (BitVec 32) => FAssn.ex fun zs : List (BitVec 32) =>
    ⟪xs = ys.reverse ++ zs ∧
      zs.length = n ∧
      s.n.toNat + count zs = s0.n.toNat + count xs ∧
      s0.n.toNat + count xs < 2 ^ 32 ∧
      s.sum.toNat + values zs = s0.sum.toNat + values xs ∧
      s0.sum.toNat + values xs < 2 ^ 64⟫ ⋆
    listSegRev node s0.it s.it ys ⋆
    listSeg node s.it none zs ⋆
    plain

/-- The exit post of `total.loop9`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def total.loop9.post (xs : List (BitVec 32)) (s0 : totalLocals) (r : totalExit × totalLocals) : FAssn :=
  ⟪r.1 = totalExit.br8 ∧
      r.2.it = none ∧
      r.2.n.toNat = s0.n.toNat + count xs ∧
      r.2.sum.toNat = s0.sum.toNat + values xs⟫ ⋆
    listSegRev node s0.it none xs.reverse ⋆
    plain

/-- The credit-mode invariant of `total.loop9` (a walk that counts its steps, `loop_exact`): `total.loop9.inv` without the plain mode, at the exact count `n` of the body runs left before the last one.
`s0` holds the locals at loop entry. -/
@[fsym_inv] def total.loop9.credits.inv (xs : List (BitVec 32)) (s0 : totalLocals) (s : totalLocals) (n : Nat) : FAssn :=
  FAssn.ex fun ys : List (BitVec 32) => FAssn.ex fun zs : List (BitVec 32) =>
    ⟪xs = ys.reverse ++ zs ∧
      zs.length = n ∧
      s.n.toNat + count zs = s0.n.toNat + count xs ∧
      s0.n.toNat + count xs < 2 ^ 32 ∧
      s.sum.toNat + values zs = s0.sum.toNat + values xs ∧
      s0.sum.toNat + values xs < 2 ^ 64⟫ ⋆
    listSegRev node s0.it s.it ys ⋆
    listSeg node s.it none zs

/-- The exit post of `total.loop9.credits`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def total.loop9.credits.post (xs : List (BitVec 32)) (s0 : totalLocals) (r : totalExit × totalLocals) : FAssn :=
  ⟪r.1 = totalExit.br8 ∧
      r.2.it = none ∧
      r.2.n.toNat = s0.n.toNat + count xs ∧
      r.2.sum.toNat = s0.sum.toNat + values xs⟫ ⋆
    listSegRev node s0.it none xs.reverse

end Keep
