import AllocArena.Code
import ArenaSpec.WalkInv
import ZigLean.Sep.Fsym.AutoAll

/-!
# `ArenaSpec`: the child's tables and `reset`'s `loop78`

The module's allocators (`tables`), the child read back from the arena struct (`child_decode`),
`loop78` of `reset`'s retaining modes and `loop66`'s invariant and exit (`Inv66`, `Exit66`): what
the two heavy walks of `loop66`'s body need (`ArenaSpec/Loop66C0.lean`, `ArenaSpec/Loop66C1.lean`,
which build in parallel). `ArenaSpec.lean` imports them; its module doc describes the proofs. The
blocks between the `case instances` markers are the public text that
`scripts/gen-integrity.py write-instances` derives onto the other translations.
-/

namespace AllocArena.ArenaSpec

open Zig Zig.Region Zig.FAssn AllocArena.Core AllocArena.ArenaLinux

-- BEGIN case instances source retain
/-- The child allocator read back from its bytes in the arena struct. -/
theorem child_decode (CI : ChildAlloc) : Enc.decode CI.bytes = pure (⟨CI.cctx, CI.vtp⟩ : mem_Allocator) := by
  simp only [Enc.decode, Enc.Parts.decode, ChildAlloc.decodeAt0, ChildAlloc.decodeAt8]; rfl

/-! ## `reset`'s retaining modes

`retain_capacity` and `retain_with_limit` sum each list's buffer sizes (`count_spec`), then
`loop66` handles the two lists in turn: `loop78` gives every node of a list back to the child but
the last one, which the arena keeps (`Last`, `AllocArena/Core.lean`), resized to the list's share
of the limit (`std.mem.alignBackward(24 + limit, 2)` bytes): given back if that is just the header,
kept as it is if it has that size, else shrunk or grown in place by the child
(`CAllocSpec.resize_upTo`, the walk splitting on its released bytes' `if`), else replaced by a new node of that size
(`CAllocSpec.alloc_upTo`, the old one given back; the new node's header words are stored over the
granted bytes: `region_storePacked_wpts`, `region_store_wpts`, `region_storeAll`), else kept as
it is (the result `ok` false). Each kept node is a whole node with `end_index` `0` and no next node
(`Kept`); the walk folds it from the node's parts, whatever path made it. The child takes every
request up to `2 ^ 63` bytes (`FAllocInv.FitsUpTo`, the hypothesis `hfit`): a kept node holds at
most a list's buffer sizes and a header (`count_spec`). A kept node holds at most its list's
capacity, and while `ok` its list's share rounded down to even (`KeptAt`). The kept nodes are the
arena at the next epoch, with their buffer sizes as its capacities (`node_keep`). -/

section Retain

variable (CI : ChildAlloc) (h : CAllocSpec (CVTable.dispatch tables CI.fns) CI.cctx CI.toFAllocInv)
  (ctx : Ptr) (Ac Sc : Nat) (Kc : BlockKind)

include h in
/-- `loop78` gives every node of a list of capacity `c` back to the child but the last one (`br77`), which
is at most as large as the list; at an empty list it exits by `br68`. It leaves the other locals as it
found them. The loop's invariant is generated (`ArenaSpec/WalkInv.lean`). -/
theorem loop78_ct (c : Nat) (s : heap_ArenaAllocator_resetLocals) :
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
  refine CTriple.pre (CTriple.ex fun ns => CTriple.lift fun hc => (hw ns).post fun r res hr => ?_)
    (P := FAssn.ex fun ns => ⟪node.cap ns = c⟫ ⋆ (listSeg (node.WholeAt CI) s.it none ns ⋆ (Cm CI ctx Ac Sc Kc ⋆ plain)))
    fun _ h => by simpa only [sep_ex_eq, sep_assoc_eq] using h
  subst hc
  obtain ⟨e, s'⟩ := r
  cases e
  case br77 N =>
    obtain ⟨z, hr⟩ := sep_ex.mp hr
    obtain ⟨⟨hz, hs⟩, hr⟩ := sep_lift.mp (sep_assoc hr)
    exact sep_lift.mpr ⟨hs, of_eq (by unfold Cm; ac_rfl) (sep_mono_left (fun _ => NodeLayout.whole_left hz) hr)⟩
  case br68 =>
    obtain ⟨⟨h1, h2, h3, hs⟩, hr⟩ := sep_lift.mp hr
    exact sep_lift.mpr ⟨⟨h3, by rw [List.length_eq_zero_iff.mp h2]; rfl, h1, hs⟩, of_eq (by unfold Cm; ac_rfl) hr⟩
  all_goals exact ((sep_lift.mp hr).1).elim

/-- `loop66`'s invariant: the lists before index `local55` are handled (`Lst`: the list of nodes
`nsu` or `nsf`, asked to keep `v0` or `v1`, the kept node's capacity tied to the result `ok`). -/
def Inv66 (pu pf : Ptr) (xu xf : Option Ptr) (cu cf : Nat) (v0 v1 : Nat)
    (s : heap_ArenaAllocator_resetLocals) : FAssn :=
  ⟪s.local55.toNat ≤ 2⟫ ⋆ (Lst CI (decide (0 < s.local55.toNat)) s.ok v0 cu pu xu ⋆
    Lst CI (decide (1 < s.local55.toNat)) s.ok v1 cf pf xf ⋆ Cm CI ctx Ac Sc Kc ⋆ plain)

/-- `loop66`'s exit: both lists handled, with the result `ok` of the locals `s'`. -/
def Exit66 (pu pf : Ptr) (cu cf : Nat) (v0 v1 : Nat)
    (r : heap_ArenaAllocator_resetExit × heap_ArenaAllocator_resetLocals) : FAssn :=
  FAssn.ex fun s' : heap_ArenaAllocator_resetLocals =>
    ⟪r = (.br65, s')⟫ ⋆ (KeptAt CI s'.ok v0 cu pu ⋆
      KeptAt CI s'.ok v1 cf pf ⋆ Cm CI ctx Ac Sc Kc ⋆ plain)

end Retain
-- END case instances

end AllocArena.ArenaSpec
