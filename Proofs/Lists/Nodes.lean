import ZigLean.Sep.Inv.ListSeg
import ZigLean.Sep.Core.Cost

/-!
# The empty list as an admissible input, for every node

The lists of `examples/lists/lists.zig` are the library's (`listSeg`,
`ZigLean/Sep/Inv/ListSeg.lean`) over a node that each translation states by its own type `Node`
(`node`, `Proofs/Lists/Linked.lean`). What needs no node is here once: this module names no
translation.
-/

namespace Lists.Linked
open Zig Zig.FAssn

variable {N : Ptr → BitVec 32 → Option Ptr → FAssn}

/-- The empty list owns nothing: an admissible input of every list claim. -/
theorem list_nil_admit : Witness.FAdmit (listSeg N none none []) :=
  Witness.FAdmit.of_mem ⟨rfl, by funext ⟨b, o⟩; simp [Mem.fheap, Mem.heap, FHeap.empty], rfl, rfl⟩
    Witness.fseq_default

/-- The empty list in the plain mode. -/
theorem list_nil_admit_plain : Witness.FAdmit (listSeg N none none [] ⋆ plain) :=
  Witness.FAdmit.of_mem_plain ⟨rfl, by funext ⟨b, o⟩; simp [Mem.fheap, Mem.heap, FHeap.empty], rfl, rfl⟩
    Witness.fseq_default

end Lists.Linked
