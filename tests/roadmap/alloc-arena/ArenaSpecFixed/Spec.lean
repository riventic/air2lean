import ArenaSpecFixed.AllocCt
import ArenaSpecFixed.Entries
import ArenaSpecFixed.Walk

/-!
# `ArenaSpecFixed`: the patched arena is an instance of the allocator contract

`cAllocSpec`: the patched arena's four entries meet `CAllocSpec` as it stands, over every child allocator that
does (`Code.cAllocSpec` from the walks), also where a call reaches them through the arena's vtable
(`cAllocSpec_dispatch`, so an arena can be the child of another one); `fallocSpec` is the one-thread reading.
`cAllocSpec.creation` is its creation.
-/

namespace AllocArena.ArenaSpecFixed

open Zig Zig.FAssn AllocArena.Core AllocArena.ArenaFixedLinux

/-- The patched arena's four entries. -/
def vt : CVTable Tgt where
  alloc c n k ra := heap_ArenaAllocator_alloc c n (al k) ra
  resize c s k n ra := heap_ArenaAllocator_resize c s (al k) n ra
  remap c s k n ra := heap_ArenaAllocator_remap c s (al k) n ra
  free c s k ra := heap_ArenaAllocator_free c s (al k) ra

/-- The arena's vtable, by this module's ids (`tables`). -/
def fns : VTableFns := ⟨⟨some 13, 0⟩, ⟨some 14, 0⟩, ⟨some 15, 0⟩, ⟨some 16, 0⟩⟩

section

variable (CI : ChildAlloc) (h : CAllocSpec (CVTable.dispatch tables CI.fns) CI.cctx CI.toFAllocInv)
  (γ e : Nat) (ctx : Ptr)
include h

/-- **The patched `ArenaAllocator` meets the allocator contract over every child that meets it.** -/
theorem cAllocSpec : CAllocSpec vt ctx (Code.specInv CI γ e ctx) :=
  Code.cAllocSpec alloc_ct resize_ct remap_ct free_ct CI h γ e ctx

/-- The same through the arena's vtable. -/
theorem cAllocSpec_dispatch : CAllocSpec (CVTable.dispatch tables fns) ctx (Code.specInv CI γ e ctx) :=
  .dispatch (impl := vt) ⟨rfl, rfl, rfl, rfl⟩ (cAllocSpec CI h γ e ctx)

/-- **`FAllocSpec`**: the entries read in one thread, at every depth. -/
theorem fallocSpec (fuel : Nat) : FAllocSpec FLogic.partial (vt.solo fuel) ctx (Code.specInv CI γ e ctx) :=
  (cAllocSpec CI h γ e ctx).solo fuel

end

/-- **Creation of the instance**: `creation`'s precondition next to the plain mode, over a child that takes what the
arena asks for to serve one byte. -/
theorem cAllocSpec.creation (CI : ChildAlloc) (ctx : Ptr) (hfit : CI.FitsUpTo (need 1 0) 3) :
    FTotalTriple ((mem CI ctx none none ⋆ (CI.cown ⋆ vtR CI.vtp CI.fns.toList)) ⋆ plain) (heap_ArenaAllocator_allocator ctx)
      (fun _ => FAssn.ex fun γ => FAssn.ex fun e => (Code.specInv CI γ e ctx).creationPost) :=
  FTotalTriple.eupd_post (ArenaSpecFixed.creation CI ctx).frame fun _ => EUpd.ex fun γ => EUpd.ex fun e =>
    EUpd.trans (Code.creationPost_spec CI γ e ctx hfit) (EUpd.of_imp fun _ h => ⟨γ, e, h⟩)

-- The precondition holds at a program's start.
nonvacuity_witness cAllocSpec.creation :=
  ⟨Admission.child, ⟨some 1, 0⟩, fun _ _ => trivial, Admission.creation_start_plain.toFAdmit⟩

end AllocArena.ArenaSpecFixed

#print axioms AllocArena.ArenaSpecFixed.cAllocSpec_dispatch
#print axioms AllocArena.ArenaSpecFixed.fallocSpec
