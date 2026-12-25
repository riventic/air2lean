import AllocArena.ArenaFixedLinux
import AllocArena.Walk

/-!
# `ArenaSpecFixed`: the child's tables and what a list walk gives back

`ArenaSpec/Tables.lean` over the patched arena's translation: its own `tables` (the patched module
numbers its functions differently, so the vtable ids differ), the rest generated
(`scripts/gen-integrity.py write-instances`): the inputs of `air2lean-invgen` for
`ArenaSpecFixed/WalkInv.lean`.
-/

namespace AllocArena.ArenaSpecFixed

open Zig Zig.Region Zig.FAssn AllocArena.Core AllocArena.ArenaFixedLinux

-- BEGIN case instances source tables
/-- The alignment argument of the generated entries, from its log2. -/
def al (k : Nat) : mem_Alignment := ⟨BitVec.ofNat 6 k⟩

/-- The module's allocators: the entries that an indirect call through the child's vtable can
reach, by this module's ids. -/
def tables : AllocTables Tgt where
  alloc := [(⟨some 3, 0⟩, fun a => heap_PageAllocator_alloc a.1 a.2.1 (al a.2.2.1) a.2.2.2),
    (⟨some 8, 0⟩, fun a => ConcM.liftMem (heap_FixedBufferAllocator_alloc a.1 a.2.1 (al a.2.2.1) a.2.2.2)),
    (⟨some 13, 0⟩, fun a => heap_ArenaAllocator_alloc a.1 a.2.1 (al a.2.2.1) a.2.2.2)]
  resize := [(⟨some 4, 0⟩, fun a => heap_PageAllocator_resize a.1 a.2.1 (al a.2.2.1) a.2.2.2.1 a.2.2.2.2),
    (⟨some 9, 0⟩, fun a => ConcM.liftMem (heap_FixedBufferAllocator_resize a.1 a.2.1 (al a.2.2.1) a.2.2.2.1 a.2.2.2.2)),
    (⟨some 14, 0⟩, fun a => heap_ArenaAllocator_resize a.1 a.2.1 (al a.2.2.1) a.2.2.2.1 a.2.2.2.2)]
  remap := [(⟨some 5, 0⟩, fun a => heap_PageAllocator_remap a.1 a.2.1 (al a.2.2.1) a.2.2.2.1 a.2.2.2.2),
    (⟨some 10, 0⟩, fun a => ConcM.liftMem (heap_FixedBufferAllocator_remap a.1 a.2.1 (al a.2.2.1) a.2.2.2.1 a.2.2.2.2)),
    (⟨some 15, 0⟩, fun a => heap_ArenaAllocator_remap a.1 a.2.1 (al a.2.2.1) a.2.2.2.1 a.2.2.2.2)]
  free := [(⟨some 6, 0⟩, fun a => heap_PageAllocator_free a.1 a.2.1 (al a.2.2.1) a.2.2.2),
    (⟨some 11, 0⟩, fun a => ConcM.liftMem (heap_FixedBufferAllocator_free a.1 a.2.1 (al a.2.2.1) a.2.2.2)),
    (⟨some 16, 0⟩, fun a => heap_ArenaAllocator_free a.1 a.2.1 (al a.2.2.1) a.2.2.2)]
-- END case instances

-- BEGIN case instances from walk
/-- A node of a list goes back to the child that the arena's vtable selects (`Core.free_node`). -/
theorem give_back (CI : ChildAlloc) (h : CAllocSpec (CVTable.dispatch tables CI.fns) CI.cctx CI.toFAllocInv)
    (s : Slice) (nd : ChildNode) (q : Option Ptr) (ra : BitVec 64) (hs : s.len.toNat = nd.sz) :
    CTriple (listed CI s.ptr nd q ⋆ (CI.cown ⋆ vtR CI.vtp CI.fns.toList))
      ((CVTable.dispatch tables CI.fns).free CI.cctx s 3 ra)
      (fun _ => CI.cown ⋆ vtR CI.vtp CI.fns.toList) :=
  free_node h s nd q ra hs
-- END case instances

end AllocArena.ArenaSpecFixed
