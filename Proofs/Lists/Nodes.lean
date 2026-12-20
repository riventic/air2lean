import ZigLean
import ZigLean.Sep.Full.Ghost
import ZigLean.Sep.Full.ListSeg
import ZigLean.Sep.Full.Loop
import ZigLean.Sep.Full.ThreadLoop
import ZigLean.Sep.Full.AutoThread
import ZigLean.Sep.Full.Auto
import ZigLean.Sep.Full.Cost

/-!
# The nodes and lists of `examples/lists/lists.zig`, for every translation

The list's nodes and lists (`node`, `lseg`, `list`) and the empty list as an admissible input.
This module names no translation, so the theorems of `Proofs/Lists/Linked.lean` and
`Proofs/Lists/Bounded.lean` are stated over it both for the public translation
(Proofs/Lists/Open.lean) and for each Open interface case (Proofs/Lists/LinkedCases.lean,
BoundedCases.lean, over Proofs/Lists/Open/V…/H_…/Gen.lean).
-/

namespace Lists.Linked
open Zig Zig.Full Zig.Full.FAssn

variable (X : Ptr → FAssn)

/-- A node at `p` with the item `v` and the next pointer `q`, and `X p`: the library's node
layout (`ZigLean/Sep/Full/ListSeg.lean`: `next`, the item, the rest), reducible, so that its
lists are those of the generated invariants (`Proofs/Lists/OpenInv.lean`). -/
abbrev node (p : Ptr) (v : BitVec 32) (q : Option Ptr) : FAssn :=
  up (pts p 8 q) ⋆ (up (pts (p.add 8) 4 v) ⋆ X p)

/-- The segment from `hd` to `tl` holds `ys`; its last node points to `tl` (the library's list
family, `listSeg`). -/
abbrev lseg (hd tl : Option Ptr) (ys : List (BitVec 32)) : FAssn := listSeg (node X) hd tl ys

/-- The list from `hd` holds `xs`: the segment that ends at `null`. -/
abbrev list (hd : Option Ptr) (xs : List (BitVec 32)) : FAssn := lseg X hd none xs

variable {X}

/-! ## Admissible inputs -/

/-- The empty list owns nothing: an admissible input of every list claim. -/
theorem list_nil_admit : Witness.FAdmit (list X none []) :=
  Witness.FAdmit.of_mem ⟨rfl, by funext ⟨b, o⟩; simp [Mem.fheap, Mem.heap, FHeap.empty], rfl, rfl⟩
    Witness.fseq_default

/-- The empty list in the plain mode. -/
theorem list_nil_admit_plain : Witness.FAdmit (list X none [] ⋆ plain) :=
  Witness.FAdmit.of_mem_plain ⟨rfl, by funext ⟨b, o⟩; simp [Mem.fheap, Mem.heap, FHeap.empty], rfl, rfl⟩
    Witness.fseq_default

end Lists.Linked
