import Proofs.Lists.Nodes
import Proofs.Lists.OpenInv.V0_14_1.H_6c696e7578
import Proofs.Lists.OpenInv.V0_15_2.H_6c696e7578
import Proofs.Lists.OpenInv.V0_16_0.H_6c696e7578
import Proofs.Lists.OpenInv.V0_17_1.H_6c696e7578
import ZigLean.Sep.Core.Loop
import ZigLean.Sep.Thread.ThreadLoop
import ZigLean.Sep.Fsym.AutoThread
import ZigLean.Sep.Fsym.Auto

/-!
# The linked list for each Open interface case with its own translation

The theorems of `Proofs/Lists/Linked.lean`, with the same statements, over each Open interface
case's own translation (Proofs/Lists/Open/V…/H_…/Gen.lean: the lists program of
tests/roadmap/interfaces/air/<v>/lists for Zig 0.14.1, 0.15.2, 0.16.0 and 0.17.1 on Linux, with
the public translation's allocator settings). `fsym` walks that case's own `reverse` and `sum`
from the invariants generated from that translation (Proofs/Lists/OpenInv/V…/H_….lean), over
the translation-free nodes and lists of Proofs/Lists/Nodes.lean. Each block is the public module's,
copied by
`scripts/gen-integrity.py write-instances` and checked by `scripts/gen-integrity.py instances`,
which requires one block per Open case, opening that case's translation.
-/

open Zig Zig.FAssn Zig.Auto

namespace Lists.OpenContracts.V0_14_1.H_6c696e7578.Linked

open Lists.Open.V0_14_1.H_6c696e7578
open Lists.Linked (list_nil_admit_plain)

variable {X : Ptr → FAssn}

-- BEGIN case instances
/-! ## Nodes and lists -/

/-- The struct value with the item `v` and the next pointer `q`. The program names no other field; a
field that a retranslation adds has its value in `rest`, the default. -/
abbrev nodeOf (v : BitVec 32) (q : Option Ptr) (rest : Node := default) : Node :=
  { rest with val := v, next := q }

/-- A node at `p`: the fields of the struct `Node` there, the item `v` and the next pointer `q`, and
`X p`. -/
abbrev node (X : Ptr → FAssn) (p : Ptr) (v : BitVec 32) (q : Option Ptr) : FAssn :=
  ptsFields p (nodeOf v q) ⋆ X p

/-- The segment from `hd` to `tl` holds `ys`; its last node points to `tl` (the library's list
family, `listSeg`). -/
abbrev lseg (X : Ptr → FAssn) (hd tl : Option Ptr) (ys : List (BitVec 32)) : FAssn :=
  listSeg (node X) hd tl ys

/-- The list from `hd` holds `xs`: the segment that ends at `null`. -/
abbrev list (X : Ptr → FAssn) (hd : Option Ptr) (xs : List (BitVec 32)) : FAssn := lseg X hd none xs

/-! ## `reverse` -/

/-- **`reverse`** turns the list at `hd` into the list of the items in the other order, in the
thread that owns the list, in the plain mode. It returns. -/
theorem reverse_thread (hd : Option Ptr) (xs : List (BitVec 32)) :
    FTTotalTriple (list X hd xs ⋆ plain) (reverse hd) (fun r => list X r xs.reverse ⋆ plain) := by
  unfold reverse
  fsym

/-! ## `sum` -/

/-- **The generated loop of `sum` with its exact step count**: from the list's head and a zero
total it exits with the sum after `xs.length + 1` body runs (one per node and the final null
test), paid by as many credits and returning as many receipts. The loop is walked by `fsym` from
its credit-mode invariant generated from this translation (`sum.loop6.credits.inv`), by the
counted loop rule `FTotalTriple.loop_exact`. -/
theorem sum_loop_exact {mb : Lean.Order.MonoBind (MM sumLocals)} (hd : Option Ptr)
    (xs : List (BitVec 32)) (htot : (xs.map BitVec.toNat).sum < 2 ^ 64) (s : sumLocals)
    (hs : s.s = 0) (hp : s.p = hd) :
    FTotalTriple (list X hd xs ⋆ credits (xs.length + 1))
      ((@Zig.loop (MM sumLocals) _ _ mb _ sum.loop6 sum.again6).run s)
      (fun r => (FAssn.ex fun t : sumLocals =>
        ⟪r = (.br5, t) ∧ t.s.toNat = (xs.map BitVec.toNat).sum⟫ ⋆ list X hd xs) ⋆
          spent (xs.length + 1)) := by
  obtain ⟨t, p⟩ := s
  obtain rfl : t = 0 := hs
  obtain rfl : p = hd := hp
  fsym [listSeg_snoc_upd]

/-- **`sum`** returns the sum of the list's items and leaves the list unchanged, if the sum fits
in a `u64` (in the plain mode; the loop by its registered invariant). -/
theorem sum_total (hd : Option Ptr) (xs : List (BitVec 32))
    (htot : (xs.map BitVec.toNat).sum < 2 ^ 64) :
    FTotalTriple (list X hd xs ⋆ plain) (sum hd)
      (fun r => ⟪r = BitVec.ofNat 64 (xs.map BitVec.toNat).sum⟫ ⋆ (list X hd xs ⋆ plain)) := by
  unfold sum
  fsym [listSeg_snoc_upd]

/-- **`sum` with its exact step count**: `xs.length + 1` steps (the loop's body runs), paid by as
many credits and returning as many receipts. -/
theorem sum_exact (hd : Option Ptr) (xs : List (BitVec 32))
    (htot : (xs.map BitVec.toNat).sum < 2 ^ 64) :
    FTotalTriple (list X hd xs ⋆ credits (xs.length + 1)) (sum hd)
      (fun r => (⟪r = BitVec.ofNat 64 (xs.map BitVec.toNat).sum⟫ ⋆ list X hd xs) ⋆
        spent (xs.length + 1)) := by
  unfold sum
  fsym [listSeg_snoc_upd]

/-- `reverse_thread` read in one thread. -/
theorem reverse_total (hd : Option Ptr) (xs : List (BitVec 32)) :
    FTotalTriple (list X hd xs ⋆ plain) (reverse hd) (fun r => list X r xs.reverse ⋆ plain) :=
  (reverse_thread hd xs).toFTotalTriple

theorem reverse_spec (hd : Option Ptr) (xs : List (BitVec 32)) :
    FTriple (list X hd xs ⋆ plain) (reverse hd) (fun r => list X r xs.reverse ⋆ plain) :=
  (reverse_total hd xs).toPartial

/-! ## Admissible inputs -/

nonvacuity_witness reverse_total := ⟨fun _ => emp, none, [], list_nil_admit_plain⟩
nonvacuity_witness reverse_spec := ⟨fun _ => emp, none, [], list_nil_admit_plain⟩
liveness_witness reverse_spec :=
  ⟨fun _ => emp, none, [], Witness.FLive.of_total (reverse_total none []) list_nil_admit_plain⟩
nonvacuity_witness sum_total := ⟨fun _ => emp, none, [], by decide, list_nil_admit_plain⟩
-- END case instances

end Lists.OpenContracts.V0_14_1.H_6c696e7578.Linked

namespace Lists.OpenContracts.V0_15_2.H_6c696e7578.Linked

open Lists.Open.V0_15_2.H_6c696e7578
open Lists.Linked (list_nil_admit_plain)

variable {X : Ptr → FAssn}

-- BEGIN case instances
/-! ## Nodes and lists -/

/-- The struct value with the item `v` and the next pointer `q`. The program names no other field; a
field that a retranslation adds has its value in `rest`, the default. -/
abbrev nodeOf (v : BitVec 32) (q : Option Ptr) (rest : Node := default) : Node :=
  { rest with val := v, next := q }

/-- A node at `p`: the fields of the struct `Node` there, the item `v` and the next pointer `q`, and
`X p`. -/
abbrev node (X : Ptr → FAssn) (p : Ptr) (v : BitVec 32) (q : Option Ptr) : FAssn :=
  ptsFields p (nodeOf v q) ⋆ X p

/-- The segment from `hd` to `tl` holds `ys`; its last node points to `tl` (the library's list
family, `listSeg`). -/
abbrev lseg (X : Ptr → FAssn) (hd tl : Option Ptr) (ys : List (BitVec 32)) : FAssn :=
  listSeg (node X) hd tl ys

/-- The list from `hd` holds `xs`: the segment that ends at `null`. -/
abbrev list (X : Ptr → FAssn) (hd : Option Ptr) (xs : List (BitVec 32)) : FAssn := lseg X hd none xs

/-! ## `reverse` -/

/-- **`reverse`** turns the list at `hd` into the list of the items in the other order, in the
thread that owns the list, in the plain mode. It returns. -/
theorem reverse_thread (hd : Option Ptr) (xs : List (BitVec 32)) :
    FTTotalTriple (list X hd xs ⋆ plain) (reverse hd) (fun r => list X r xs.reverse ⋆ plain) := by
  unfold reverse
  fsym

/-! ## `sum` -/

/-- **The generated loop of `sum` with its exact step count**: from the list's head and a zero
total it exits with the sum after `xs.length + 1` body runs (one per node and the final null
test), paid by as many credits and returning as many receipts. The loop is walked by `fsym` from
its credit-mode invariant generated from this translation (`sum.loop6.credits.inv`), by the
counted loop rule `FTotalTriple.loop_exact`. -/
theorem sum_loop_exact {mb : Lean.Order.MonoBind (MM sumLocals)} (hd : Option Ptr)
    (xs : List (BitVec 32)) (htot : (xs.map BitVec.toNat).sum < 2 ^ 64) (s : sumLocals)
    (hs : s.s = 0) (hp : s.p = hd) :
    FTotalTriple (list X hd xs ⋆ credits (xs.length + 1))
      ((@Zig.loop (MM sumLocals) _ _ mb _ sum.loop6 sum.again6).run s)
      (fun r => (FAssn.ex fun t : sumLocals =>
        ⟪r = (.br5, t) ∧ t.s.toNat = (xs.map BitVec.toNat).sum⟫ ⋆ list X hd xs) ⋆
          spent (xs.length + 1)) := by
  obtain ⟨t, p⟩ := s
  obtain rfl : t = 0 := hs
  obtain rfl : p = hd := hp
  fsym [listSeg_snoc_upd]

/-- **`sum`** returns the sum of the list's items and leaves the list unchanged, if the sum fits
in a `u64` (in the plain mode; the loop by its registered invariant). -/
theorem sum_total (hd : Option Ptr) (xs : List (BitVec 32))
    (htot : (xs.map BitVec.toNat).sum < 2 ^ 64) :
    FTotalTriple (list X hd xs ⋆ plain) (sum hd)
      (fun r => ⟪r = BitVec.ofNat 64 (xs.map BitVec.toNat).sum⟫ ⋆ (list X hd xs ⋆ plain)) := by
  unfold sum
  fsym [listSeg_snoc_upd]

/-- **`sum` with its exact step count**: `xs.length + 1` steps (the loop's body runs), paid by as
many credits and returning as many receipts. -/
theorem sum_exact (hd : Option Ptr) (xs : List (BitVec 32))
    (htot : (xs.map BitVec.toNat).sum < 2 ^ 64) :
    FTotalTriple (list X hd xs ⋆ credits (xs.length + 1)) (sum hd)
      (fun r => (⟪r = BitVec.ofNat 64 (xs.map BitVec.toNat).sum⟫ ⋆ list X hd xs) ⋆
        spent (xs.length + 1)) := by
  unfold sum
  fsym [listSeg_snoc_upd]

/-- `reverse_thread` read in one thread. -/
theorem reverse_total (hd : Option Ptr) (xs : List (BitVec 32)) :
    FTotalTriple (list X hd xs ⋆ plain) (reverse hd) (fun r => list X r xs.reverse ⋆ plain) :=
  (reverse_thread hd xs).toFTotalTriple

theorem reverse_spec (hd : Option Ptr) (xs : List (BitVec 32)) :
    FTriple (list X hd xs ⋆ plain) (reverse hd) (fun r => list X r xs.reverse ⋆ plain) :=
  (reverse_total hd xs).toPartial

/-! ## Admissible inputs -/

nonvacuity_witness reverse_total := ⟨fun _ => emp, none, [], list_nil_admit_plain⟩
nonvacuity_witness reverse_spec := ⟨fun _ => emp, none, [], list_nil_admit_plain⟩
liveness_witness reverse_spec :=
  ⟨fun _ => emp, none, [], Witness.FLive.of_total (reverse_total none []) list_nil_admit_plain⟩
nonvacuity_witness sum_total := ⟨fun _ => emp, none, [], by decide, list_nil_admit_plain⟩
-- END case instances

end Lists.OpenContracts.V0_15_2.H_6c696e7578.Linked

namespace Lists.OpenContracts.V0_16_0.H_6c696e7578.Linked

open Lists.Open.V0_16_0.H_6c696e7578
open Lists.Linked (list_nil_admit_plain)

variable {X : Ptr → FAssn}

-- BEGIN case instances
/-! ## Nodes and lists -/

/-- The struct value with the item `v` and the next pointer `q`. The program names no other field; a
field that a retranslation adds has its value in `rest`, the default. -/
abbrev nodeOf (v : BitVec 32) (q : Option Ptr) (rest : Node := default) : Node :=
  { rest with val := v, next := q }

/-- A node at `p`: the fields of the struct `Node` there, the item `v` and the next pointer `q`, and
`X p`. -/
abbrev node (X : Ptr → FAssn) (p : Ptr) (v : BitVec 32) (q : Option Ptr) : FAssn :=
  ptsFields p (nodeOf v q) ⋆ X p

/-- The segment from `hd` to `tl` holds `ys`; its last node points to `tl` (the library's list
family, `listSeg`). -/
abbrev lseg (X : Ptr → FAssn) (hd tl : Option Ptr) (ys : List (BitVec 32)) : FAssn :=
  listSeg (node X) hd tl ys

/-- The list from `hd` holds `xs`: the segment that ends at `null`. -/
abbrev list (X : Ptr → FAssn) (hd : Option Ptr) (xs : List (BitVec 32)) : FAssn := lseg X hd none xs

/-! ## `reverse` -/

/-- **`reverse`** turns the list at `hd` into the list of the items in the other order, in the
thread that owns the list, in the plain mode. It returns. -/
theorem reverse_thread (hd : Option Ptr) (xs : List (BitVec 32)) :
    FTTotalTriple (list X hd xs ⋆ plain) (reverse hd) (fun r => list X r xs.reverse ⋆ plain) := by
  unfold reverse
  fsym

/-! ## `sum` -/

/-- **The generated loop of `sum` with its exact step count**: from the list's head and a zero
total it exits with the sum after `xs.length + 1` body runs (one per node and the final null
test), paid by as many credits and returning as many receipts. The loop is walked by `fsym` from
its credit-mode invariant generated from this translation (`sum.loop6.credits.inv`), by the
counted loop rule `FTotalTriple.loop_exact`. -/
theorem sum_loop_exact {mb : Lean.Order.MonoBind (MM sumLocals)} (hd : Option Ptr)
    (xs : List (BitVec 32)) (htot : (xs.map BitVec.toNat).sum < 2 ^ 64) (s : sumLocals)
    (hs : s.s = 0) (hp : s.p = hd) :
    FTotalTriple (list X hd xs ⋆ credits (xs.length + 1))
      ((@Zig.loop (MM sumLocals) _ _ mb _ sum.loop6 sum.again6).run s)
      (fun r => (FAssn.ex fun t : sumLocals =>
        ⟪r = (.br5, t) ∧ t.s.toNat = (xs.map BitVec.toNat).sum⟫ ⋆ list X hd xs) ⋆
          spent (xs.length + 1)) := by
  obtain ⟨t, p⟩ := s
  obtain rfl : t = 0 := hs
  obtain rfl : p = hd := hp
  fsym [listSeg_snoc_upd]

/-- **`sum`** returns the sum of the list's items and leaves the list unchanged, if the sum fits
in a `u64` (in the plain mode; the loop by its registered invariant). -/
theorem sum_total (hd : Option Ptr) (xs : List (BitVec 32))
    (htot : (xs.map BitVec.toNat).sum < 2 ^ 64) :
    FTotalTriple (list X hd xs ⋆ plain) (sum hd)
      (fun r => ⟪r = BitVec.ofNat 64 (xs.map BitVec.toNat).sum⟫ ⋆ (list X hd xs ⋆ plain)) := by
  unfold sum
  fsym [listSeg_snoc_upd]

/-- **`sum` with its exact step count**: `xs.length + 1` steps (the loop's body runs), paid by as
many credits and returning as many receipts. -/
theorem sum_exact (hd : Option Ptr) (xs : List (BitVec 32))
    (htot : (xs.map BitVec.toNat).sum < 2 ^ 64) :
    FTotalTriple (list X hd xs ⋆ credits (xs.length + 1)) (sum hd)
      (fun r => (⟪r = BitVec.ofNat 64 (xs.map BitVec.toNat).sum⟫ ⋆ list X hd xs) ⋆
        spent (xs.length + 1)) := by
  unfold sum
  fsym [listSeg_snoc_upd]

/-- `reverse_thread` read in one thread. -/
theorem reverse_total (hd : Option Ptr) (xs : List (BitVec 32)) :
    FTotalTriple (list X hd xs ⋆ plain) (reverse hd) (fun r => list X r xs.reverse ⋆ plain) :=
  (reverse_thread hd xs).toFTotalTriple

theorem reverse_spec (hd : Option Ptr) (xs : List (BitVec 32)) :
    FTriple (list X hd xs ⋆ plain) (reverse hd) (fun r => list X r xs.reverse ⋆ plain) :=
  (reverse_total hd xs).toPartial

/-! ## Admissible inputs -/

nonvacuity_witness reverse_total := ⟨fun _ => emp, none, [], list_nil_admit_plain⟩
nonvacuity_witness reverse_spec := ⟨fun _ => emp, none, [], list_nil_admit_plain⟩
liveness_witness reverse_spec :=
  ⟨fun _ => emp, none, [], Witness.FLive.of_total (reverse_total none []) list_nil_admit_plain⟩
nonvacuity_witness sum_total := ⟨fun _ => emp, none, [], by decide, list_nil_admit_plain⟩
-- END case instances

end Lists.OpenContracts.V0_16_0.H_6c696e7578.Linked

namespace Lists.OpenContracts.V0_17_1.H_6c696e7578.Linked

open Lists.Open.V0_17_1.H_6c696e7578
open Lists.Linked (list_nil_admit_plain)

variable {X : Ptr → FAssn}

-- BEGIN case instances
/-! ## Nodes and lists -/

/-- The struct value with the item `v` and the next pointer `q`. The program names no other field; a
field that a retranslation adds has its value in `rest`, the default. -/
abbrev nodeOf (v : BitVec 32) (q : Option Ptr) (rest : Node := default) : Node :=
  { rest with val := v, next := q }

/-- A node at `p`: the fields of the struct `Node` there, the item `v` and the next pointer `q`, and
`X p`. -/
abbrev node (X : Ptr → FAssn) (p : Ptr) (v : BitVec 32) (q : Option Ptr) : FAssn :=
  ptsFields p (nodeOf v q) ⋆ X p

/-- The segment from `hd` to `tl` holds `ys`; its last node points to `tl` (the library's list
family, `listSeg`). -/
abbrev lseg (X : Ptr → FAssn) (hd tl : Option Ptr) (ys : List (BitVec 32)) : FAssn :=
  listSeg (node X) hd tl ys

/-- The list from `hd` holds `xs`: the segment that ends at `null`. -/
abbrev list (X : Ptr → FAssn) (hd : Option Ptr) (xs : List (BitVec 32)) : FAssn := lseg X hd none xs

/-! ## `reverse` -/

/-- **`reverse`** turns the list at `hd` into the list of the items in the other order, in the
thread that owns the list, in the plain mode. It returns. -/
theorem reverse_thread (hd : Option Ptr) (xs : List (BitVec 32)) :
    FTTotalTriple (list X hd xs ⋆ plain) (reverse hd) (fun r => list X r xs.reverse ⋆ plain) := by
  unfold reverse
  fsym

/-! ## `sum` -/

/-- **The generated loop of `sum` with its exact step count**: from the list's head and a zero
total it exits with the sum after `xs.length + 1` body runs (one per node and the final null
test), paid by as many credits and returning as many receipts. The loop is walked by `fsym` from
its credit-mode invariant generated from this translation (`sum.loop6.credits.inv`), by the
counted loop rule `FTotalTriple.loop_exact`. -/
theorem sum_loop_exact {mb : Lean.Order.MonoBind (MM sumLocals)} (hd : Option Ptr)
    (xs : List (BitVec 32)) (htot : (xs.map BitVec.toNat).sum < 2 ^ 64) (s : sumLocals)
    (hs : s.s = 0) (hp : s.p = hd) :
    FTotalTriple (list X hd xs ⋆ credits (xs.length + 1))
      ((@Zig.loop (MM sumLocals) _ _ mb _ sum.loop6 sum.again6).run s)
      (fun r => (FAssn.ex fun t : sumLocals =>
        ⟪r = (.br5, t) ∧ t.s.toNat = (xs.map BitVec.toNat).sum⟫ ⋆ list X hd xs) ⋆
          spent (xs.length + 1)) := by
  obtain ⟨t, p⟩ := s
  obtain rfl : t = 0 := hs
  obtain rfl : p = hd := hp
  fsym [listSeg_snoc_upd]

/-- **`sum`** returns the sum of the list's items and leaves the list unchanged, if the sum fits
in a `u64` (in the plain mode; the loop by its registered invariant). -/
theorem sum_total (hd : Option Ptr) (xs : List (BitVec 32))
    (htot : (xs.map BitVec.toNat).sum < 2 ^ 64) :
    FTotalTriple (list X hd xs ⋆ plain) (sum hd)
      (fun r => ⟪r = BitVec.ofNat 64 (xs.map BitVec.toNat).sum⟫ ⋆ (list X hd xs ⋆ plain)) := by
  unfold sum
  fsym [listSeg_snoc_upd]

/-- **`sum` with its exact step count**: `xs.length + 1` steps (the loop's body runs), paid by as
many credits and returning as many receipts. -/
theorem sum_exact (hd : Option Ptr) (xs : List (BitVec 32))
    (htot : (xs.map BitVec.toNat).sum < 2 ^ 64) :
    FTotalTriple (list X hd xs ⋆ credits (xs.length + 1)) (sum hd)
      (fun r => (⟪r = BitVec.ofNat 64 (xs.map BitVec.toNat).sum⟫ ⋆ list X hd xs) ⋆
        spent (xs.length + 1)) := by
  unfold sum
  fsym [listSeg_snoc_upd]

/-- `reverse_thread` read in one thread. -/
theorem reverse_total (hd : Option Ptr) (xs : List (BitVec 32)) :
    FTotalTriple (list X hd xs ⋆ plain) (reverse hd) (fun r => list X r xs.reverse ⋆ plain) :=
  (reverse_thread hd xs).toFTotalTriple

theorem reverse_spec (hd : Option Ptr) (xs : List (BitVec 32)) :
    FTriple (list X hd xs ⋆ plain) (reverse hd) (fun r => list X r xs.reverse ⋆ plain) :=
  (reverse_total hd xs).toPartial

/-! ## Admissible inputs -/

nonvacuity_witness reverse_total := ⟨fun _ => emp, none, [], list_nil_admit_plain⟩
nonvacuity_witness reverse_spec := ⟨fun _ => emp, none, [], list_nil_admit_plain⟩
liveness_witness reverse_spec :=
  ⟨fun _ => emp, none, [], Witness.FLive.of_total (reverse_total none []) list_nil_admit_plain⟩
nonvacuity_witness sum_total := ⟨fun _ => emp, none, [], by decide, list_nil_admit_plain⟩
-- END case instances

end Lists.OpenContracts.V0_17_1.H_6c696e7578.Linked
