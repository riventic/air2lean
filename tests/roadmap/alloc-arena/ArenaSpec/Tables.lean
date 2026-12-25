import AllocArena.ArenaLinux
import AllocArena.Walk

/-!
# `ArenaSpec`: the child's tables and what a list walk gives back

The module's allocators (`tables`) and the contract of the call that gives a node of the arena's lists back
to the child (`give_back`, `Core.free_node` at these tables): the inputs of `air2lean-invgen` for the
walks `loop19` of `deinit` and `loop78` of `reset` (`scripts/invgen.py`, `FIRST_CONTRACTS`), whose
generated invariants are `ArenaSpec/WalkInv.lean`. The
blocks between the `case instances` markers are the public text that
`scripts/gen-integrity.py write-instances` derives onto the other translations.
-/

namespace AllocArena.ArenaSpec

open Zig Zig.Region Zig.FAssn AllocArena.Core AllocArena.ArenaLinux

-- BEGIN case instances source tables
/-- The alignment argument of the generated entries, from its log2. -/
def al (k : Nat) : mem_Alignment := ⟨BitVec.ofNat 6 k⟩

/-- The module's allocators (`std.heap.page_allocator`, `ArenaAllocator`, `FixedBufferAllocator`):
the entries that an indirect call through the child's vtable can reach. -/
def tables : AllocTables Tgt where
  alloc := [(⟨some 3, 0⟩, fun a => heap_PageAllocator_alloc a.1 a.2.1 (al a.2.2.1) a.2.2.2),
    (⟨some 8, 0⟩, fun a => heap_ArenaAllocator_alloc a.1 a.2.1 (al a.2.2.1) a.2.2.2),
    (⟨some 12, 0⟩, fun a => ConcM.liftMem (heap_FixedBufferAllocator_alloc a.1 a.2.1 (al a.2.2.1) a.2.2.2))]
  resize := [(⟨some 4, 0⟩, fun a => heap_PageAllocator_resize a.1 a.2.1 (al a.2.2.1) a.2.2.2.1 a.2.2.2.2),
    (⟨some 9, 0⟩, fun a => heap_ArenaAllocator_resize a.1 a.2.1 (al a.2.2.1) a.2.2.2.1 a.2.2.2.2),
    (⟨some 13, 0⟩, fun a => ConcM.liftMem (heap_FixedBufferAllocator_resize a.1 a.2.1 (al a.2.2.1) a.2.2.2.1 a.2.2.2.2))]
  remap := [(⟨some 5, 0⟩, fun a => heap_PageAllocator_remap a.1 a.2.1 (al a.2.2.1) a.2.2.2.1 a.2.2.2.2),
    (⟨some 10, 0⟩, fun a => heap_ArenaAllocator_remap a.1 a.2.1 (al a.2.2.1) a.2.2.2.1 a.2.2.2.2),
    (⟨some 14, 0⟩, fun a => ConcM.liftMem (heap_FixedBufferAllocator_remap a.1 a.2.1 (al a.2.2.1) a.2.2.2.1 a.2.2.2.2))]
  free := [(⟨some 6, 0⟩, fun a => heap_PageAllocator_free a.1 a.2.1 (al a.2.2.1) a.2.2.2),
    (⟨some 11, 0⟩, fun a => heap_ArenaAllocator_free a.1 a.2.1 (al a.2.2.1) a.2.2.2),
    (⟨some 15, 0⟩, fun a => ConcM.liftMem (heap_FixedBufferAllocator_free a.1 a.2.1 (al a.2.2.1) a.2.2.2))]
-- END case instances

-- BEGIN case instances source walk
/-- A node of a list goes back to the child that the arena's vtable selects (`Core.free_node`). -/
theorem give_back (CI : ChildAlloc) (h : CAllocSpec (CVTable.dispatch tables CI.fns) CI.cctx CI.toFAllocInv)
    (s : Slice) (nd : ChildNode) (q : Option Ptr) (ra : BitVec 64) (hs : s.len.toNat = nd.sz) :
    CTriple (listed CI s.ptr nd q ⋆ (CI.cown ⋆ vtR CI.vtp CI.fns.toList))
      ((CVTable.dispatch tables CI.fns).free CI.cctx s 3 ra)
      (fun _ => CI.cown ⋆ vtR CI.vtp CI.fns.toList) :=
  free_node h s nd q ra hs
-- END case instances

end AllocArena.ArenaSpec
