import AllocArena.Code
import ArenaSpec.WalkInv
import ZigLean.Sep.Fsym.AutoAll

/-!
# `ArenaSpec`: the walks over a list's nodes

`loop19` of `deinit` gives every node of a list back to the child, `loop78` of `reset` every node but the last
one, and `countListCapacity` adds up a list's buffer sizes (`count_spec`). Each contract is over the capacity
of the list (`NodeLayout.ChainC`) and follows from the loop's generated invariant (`ArenaSpec/WalkInv.lean`). The blocks between the `case instances` markers are the
public text that `scripts/gen-integrity.py write-instances` derives onto the other translations.
-/

namespace AllocArena.ArenaSpec

open Zig Zig.Region Zig.FAssn AllocArena.Core AllocArena.ArenaLinux

-- BEGIN case instances source walks
/-- The child allocator read back from its bytes in the arena struct. -/
theorem child_decode (CI : ChildAlloc) : Enc.decode CI.bytes = pure (⟨CI.cctx, CI.vtp⟩ : mem_Allocator) := by
  simp only [Enc.decode, Enc.Parts.decode, ChildAlloc.decodeAt0, ChildAlloc.decodeAt8]; rfl

section Walks

variable (CI : ChildAlloc) (h : CAllocSpec (CVTable.dispatch tables CI.fns) CI.cctx CI.toFAllocInv)

include h in
/-- The inner loop gives every node of a list back to the child, by its generated invariant
(`ArenaSpec/WalkInv.lean`). -/
theorem loop19_ct (st : heap_ArenaAllocator_State) (s : heap_ArenaAllocator_deinitLocals) :
    CTriple (Tgt := Tgt)
      ((FAssn.ex fun ns => node.Chain CI ns s.it) ⋆ (CI.cown ⋆ vtR CI.vtp CI.fns.toList ⋆ plain))
      ((Zig.loop (heap_ArenaAllocator_deinit.loop19 ⟨⟨CI.cctx, CI.vtp⟩, st⟩)
        heap_ArenaAllocator_deinit.again19).run s)
      (fun r => ⟪r.1 = .br18 ∧ r.2.it = none ∧ r.2.local1 = s.local1⟫ ⋆
        (CI.cown ⋆ vtR CI.vtp CI.fns.toList ⋆ plain)) := by
  simp only [NodeLayout.chain_seg]
  fsym [@give_back]

include h in
/-- `loop78` gives every node of a list of capacity `c` back to the child but the last one (`br77`), which
is at most as large as the list; at an empty list it exits by `br68`. It leaves the other locals as it
found them. The loop's invariant is generated (`ArenaSpec/WalkInv.lean`). -/
theorem loop78_ct (ctx : Ptr) (Ac Sc : Nat) (Kc : BlockKind) (c : Nat) (s : heap_ArenaAllocator_resetLocals) :
    CTriple (Tgt := Tgt) (node.ChainC CI s.it c ⋆ (Cm CI ctx Ac Sc Kc ⋆ plain))
      ((Zig.loop (heap_ArenaAllocator_reset.loop78 ctx) heap_ArenaAllocator_reset.again78).run s)
      (fun r => match r.1 with
        | .br77 N => ⟪r.2.it = none ∧ r.2.ok = s.ok ∧ r.2.local55 = s.local55⟫ ⋆
            (Last CI N c ⋆ (Cm CI ctx Ac Sc Kc ⋆ plain))
        | .br68 => ⟪s.it = none ∧ c = 0 ∧ r.2.it = none ∧ r.2.ok = s.ok ∧ r.2.local55 = s.local55⟫ ⋆
            (Cm CI ctx Ac Sc Kc ⋆ plain)
        | _ => ⟪False⟫) := by
  have hd := child_decode CI
  have hw (ns : List ChildNode) : CTriple (Tgt := Tgt)
      (listSeg (node.WholeAt CI) s.it none ns ⋆ (Cm CI ctx Ac Sc Kc ⋆ plain))
      ((Zig.loop (heap_ArenaAllocator_reset.loop78 ctx) heap_ArenaAllocator_reset.again78).run s)
      (heap_ArenaAllocator_reset.loop78.post ctx CI Ac Sc Kc CI.bytes ns s) := by
    fsym [@give_back]
  simp only [NodeLayout.ChainC, NodeLayout.chain_seg]
  fsym [hw]
  · have h := NodeLayout.cap_left (Y := node) ‹[_] <:+ _›
    rw [NodeLayout.cap_cons, NodeLayout.cap_nil] at h
    have : node.hdr = 24 := rfl
    omega
  · rw [List.length_eq_zero_iff.mp (show ns.length = 0 by assumption)]; rfl

end Walks

/-- `countListCapacity` adds up a list's buffer sizes, by its generated invariant (`ArenaSpec/WalkInv.lean`). -/
theorem count_spec : CountCt heap_ArenaAllocator_countListCapacity := fun CI ns x => by
  simp only [NodeLayout.chain_seg]
  fsym [heap_ArenaAllocator_countListCapacity, @listSeg_of_passed]

-- END case instances

end AllocArena.ArenaSpec
