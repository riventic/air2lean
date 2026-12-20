import Proofs.Lists.LinkedCode
import Proofs.Lists.OpenInv.V0_14_1.H_6c696e7578
import Proofs.Lists.OpenInv.V0_15_2.H_6c696e7578
import Proofs.Lists.OpenInv.V0_16_0.H_6c696e7578
import Proofs.Lists.OpenInv.V0_17_1.H_6c696e7578

/-!
# The linked list for each Open interface case with its own translation

The theorems of `Proofs/Lists/Linked.lean`, with the same statements, over each Open interface
case's own translation (Proofs/Lists/Open/V…/H_…/Gen.lean: the lists program of
tests/roadmap/interfaces/air/<v>/lists for Zig 0.14.1, 0.15.2, 0.16.0 and 0.17.1 on Linux, with
the public translation's allocator settings). `fsym` walks that case's own `reverse` and `sum`
from the invariants generated from that translation (Proofs/Lists/OpenInv/V…/H_….lean), and the
case is an instance of the list's code (`LinkedCode`, Proofs/Lists/LinkedCode.lean), whose
results are stated once. Each block is the public module's, copied by
`scripts/gen-integrity.py write-instances` and checked by `scripts/gen-integrity.py instances`,
which requires one block per Open case, opening that case's translation.
-/

open Zig Zig.Full Zig.Full.FAssn Zig.Full.Auto

namespace Lists.OpenContracts.V0_14_1.H_6c696e7578.Linked

open Lists.Open.V0_14_1.H_6c696e7578
open Lists.Linked (list LinkedCode list_nil_admit_plain)

variable {X : Ptr → FAssn}

-- BEGIN case instances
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

/-! ## The list's code -/

/-- This translation's `reverse` and `sum` with their walks (`LinkedCode`). -/
def code : LinkedCode where
  reverse := reverse
  sum := sum
  σ := sumLocals
  sOf s := s.s
  pOf s := s.p
  E := sumExit
  body := sum.loop6
  again := sum.again6
  done := .br5
  reverse_thread := reverse_thread
  sum_loop_exact := sum_loop_exact
  sum_total := sum_total
  sum_exact := sum_exact

/-- `reverse_thread` read in one thread. -/
theorem reverse_total (hd : Option Ptr) (xs : List (BitVec 32)) :
    FTotalTriple (list X hd xs ⋆ plain) (reverse hd) (fun r => list X r xs.reverse ⋆ plain) :=
  code.reverse_total hd xs

theorem reverse_spec (hd : Option Ptr) (xs : List (BitVec 32)) :
    FTriple (list X hd xs ⋆ plain) (reverse hd) (fun r => list X r xs.reverse ⋆ plain) :=
  code.reverse_spec hd xs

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
open Lists.Linked (list LinkedCode list_nil_admit_plain)

variable {X : Ptr → FAssn}

-- BEGIN case instances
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

/-! ## The list's code -/

/-- This translation's `reverse` and `sum` with their walks (`LinkedCode`). -/
def code : LinkedCode where
  reverse := reverse
  sum := sum
  σ := sumLocals
  sOf s := s.s
  pOf s := s.p
  E := sumExit
  body := sum.loop6
  again := sum.again6
  done := .br5
  reverse_thread := reverse_thread
  sum_loop_exact := sum_loop_exact
  sum_total := sum_total
  sum_exact := sum_exact

/-- `reverse_thread` read in one thread. -/
theorem reverse_total (hd : Option Ptr) (xs : List (BitVec 32)) :
    FTotalTriple (list X hd xs ⋆ plain) (reverse hd) (fun r => list X r xs.reverse ⋆ plain) :=
  code.reverse_total hd xs

theorem reverse_spec (hd : Option Ptr) (xs : List (BitVec 32)) :
    FTriple (list X hd xs ⋆ plain) (reverse hd) (fun r => list X r xs.reverse ⋆ plain) :=
  code.reverse_spec hd xs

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
open Lists.Linked (list LinkedCode list_nil_admit_plain)

variable {X : Ptr → FAssn}

-- BEGIN case instances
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

/-! ## The list's code -/

/-- This translation's `reverse` and `sum` with their walks (`LinkedCode`). -/
def code : LinkedCode where
  reverse := reverse
  sum := sum
  σ := sumLocals
  sOf s := s.s
  pOf s := s.p
  E := sumExit
  body := sum.loop6
  again := sum.again6
  done := .br5
  reverse_thread := reverse_thread
  sum_loop_exact := sum_loop_exact
  sum_total := sum_total
  sum_exact := sum_exact

/-- `reverse_thread` read in one thread. -/
theorem reverse_total (hd : Option Ptr) (xs : List (BitVec 32)) :
    FTotalTriple (list X hd xs ⋆ plain) (reverse hd) (fun r => list X r xs.reverse ⋆ plain) :=
  code.reverse_total hd xs

theorem reverse_spec (hd : Option Ptr) (xs : List (BitVec 32)) :
    FTriple (list X hd xs ⋆ plain) (reverse hd) (fun r => list X r xs.reverse ⋆ plain) :=
  code.reverse_spec hd xs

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
open Lists.Linked (list LinkedCode list_nil_admit_plain)

variable {X : Ptr → FAssn}

-- BEGIN case instances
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

/-! ## The list's code -/

/-- This translation's `reverse` and `sum` with their walks (`LinkedCode`). -/
def code : LinkedCode where
  reverse := reverse
  sum := sum
  σ := sumLocals
  sOf s := s.s
  pOf s := s.p
  E := sumExit
  body := sum.loop6
  again := sum.again6
  done := .br5
  reverse_thread := reverse_thread
  sum_loop_exact := sum_loop_exact
  sum_total := sum_total
  sum_exact := sum_exact

/-- `reverse_thread` read in one thread. -/
theorem reverse_total (hd : Option Ptr) (xs : List (BitVec 32)) :
    FTotalTriple (list X hd xs ⋆ plain) (reverse hd) (fun r => list X r xs.reverse ⋆ plain) :=
  code.reverse_total hd xs

theorem reverse_spec (hd : Option Ptr) (xs : List (BitVec 32)) :
    FTriple (list X hd xs ⋆ plain) (reverse hd) (fun r => list X r xs.reverse ⋆ plain) :=
  code.reverse_spec hd xs

/-! ## Admissible inputs -/

nonvacuity_witness reverse_total := ⟨fun _ => emp, none, [], list_nil_admit_plain⟩
nonvacuity_witness reverse_spec := ⟨fun _ => emp, none, [], list_nil_admit_plain⟩
liveness_witness reverse_spec :=
  ⟨fun _ => emp, none, [], Witness.FLive.of_total (reverse_total none []) list_nil_admit_plain⟩
nonvacuity_witness sum_total := ⟨fun _ => emp, none, [], by decide, list_nil_admit_plain⟩
-- END case instances

end Lists.OpenContracts.V0_17_1.H_6c696e7578.Linked
