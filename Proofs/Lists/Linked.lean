import Proofs.Lists.LinkedCode
import Proofs.Lists.OpenInv

/-!
# The linked list of `examples/lists/lists.zig` in the full-state logic

A node (`node X p v q`) owns its two fields, `next` at offset 0 and `val` at offset 8 (`pts`), and
`X p`: whatever else its owner keeps with it. The functions here never touch the rest of a node's
allocation, so they are proved for every `X`. A list that an allocator built carries the rest of
each node's grant in `X` (its padding bytes and the allocator's token), and `X := fun _ => emp` is
a list of bare fields. `lseg X hd tl ys` is the segment from `hd` to `tl` holding `ys`, and
`list X hd xs` the whole list (the segment that ends at `null`): the library list family
`listSeg` (`ZigLean/Sep/Full/ListSeg.lean`) at this node layout (`Proofs/Lists/LinkedCode.lean`).

* `reverse_thread`: `reverse` turns the list into the list of the items in the other order, and
  returns, as a step of the thread that owns the list (`FTTotalTriple`, the loop by
  `FTTotalTriple.loop_ghost_ex`), so a concurrent client lifts it into its thread
  (`CTriple.liftMem`). `reverse_total` is its reading in one thread, `reverse_spec` the partial
  form.
* `sum_total`: if the sum of the items fits in a `u64`, `sum` returns it (no overflow panic) and
  leaves the list unchanged.

The loops are walked by `fsym` from their generated invariants (`Proofs/Lists/OpenInv.lean`,
`air2lean-invgen`'s list-walk family, `@[fsym_inv]`, with the number of nodes left as a ghost
measure: `loop_ghost_ex`): the cursor's test splits the ghost list of the nodes left, and a
repetition folds the node it passed back into the invariant's lists. Each generated invariant is
stated over its own node layout (`reverse.loop6.node`: `next` and an abstract rest, so `reverse`
holds for every node with a `next` field; `sum.loop6.node`: `next`, the item and `X`), which `node`
instantiates.
`sum_exact` counts the steps: its walk pays them with credits, so `fsym` takes the loop's
generated credit-mode invariant (`sum.loop6.credits.inv`, at the exact count of the body runs
left) and the counted loop rule `FTotalTriple.loop_exact`. The program is `Proofs/Lists/Open.lean`, the translation in which the `Allocator`
parameter is an open interface; `push` and `freeAll`, which allocate and free nodes through it,
are proved for every allocator in `Proofs/Lists/Alloc.lean`, with `X` the rest of each node's
grant.

The walks make this translation an instance of the list's code (`code : LinkedCode`), whose
results (`reverse_total`, `reverse_spec`, and the step bounds of `Proofs/Lists/Bounded.lean`) are
stated once in `Proofs/Lists/LinkedCode.lean`; each Open interface case is another instance, over
its own translation (`Proofs/Lists/LinkedCases.lean`).
-/

namespace Lists.Linked
open Zig Zig.Full Zig.Full.FAssn Zig.Full.Auto Lists.Open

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

end Lists.Linked
