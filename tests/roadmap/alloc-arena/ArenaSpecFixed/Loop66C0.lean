import ArenaSpecFixed.Retain

/-!
# `ArenaSpecFixed`: `loop66`'s body for the first list

`ArenaSpec/Loop66C0.lean` over the patched arena's translation (generated block,
`scripts/gen-integrity.py write-instances`), in its own module so that it builds in parallel with
`ArenaSpecFixed/Loop66C1.lean`.
-/

namespace AllocArena.ArenaSpecFixed

open Zig Zig.Region Zig.Full Zig.Full.FAssn AllocArena.Core AllocArena.ArenaFixedLinux

-- BEGIN case instances from loop66c0
section Retain

variable (CI : Child) (h : CAllocSpec (CVTable.dispatch tables CI.fns) CI.cctx CI.toFAllocInv)
  (ctx : Ptr) (Ac Sc : Nat) (Kc : BlockKind)

attribute [local fsym_facts] MemFacts.region_end

include h in
set_option maxHeartbeats 4450000 in
/-- One run of `loop66`'s body for the first list (`limits[0]`, `v0`). The limit is split before
the walk: a node of just a header (`v0 < 2`, the node goes back) or a kept node (ledger
#undecided-eq-branch-cost). -/
theorem loop66_c0 (hfit : CI.FitsUpTo (2 ^ 63) 3) (pu pf : Ptr) (xu xf : Option Ptr)
    (nsu nsf : List NodeV) (v0 v1 : BitVec 64) (hv0 : v0.toNat + 24 ≤ 2 ^ 63)
    (hu : v0.toNat ≤ capOf nsu) (ok : Bool) (it : Option Ptr) :
    CTriple (Tgt := Tgt) (Inv66 CI ctx Ac Sc Kc pu pf xu xf nsu nsf v0.toNat v1.toNat ⟨ok, 0, it⟩)
      ((heap_ArenaAllocator_reset.loop66 ctx #v[pu, pf] #v[v0, v1]).run ⟨ok, 0, it⟩)
      (fun r => if heap_ArenaAllocator_reset.again66 r.1 then
          Inv66 CI ctx Ac Sc Kc pu pf xu xf nsu nsf v0.toNat v1.toNat r.2
        else Exit66 CI ctx Ac Sc Kc pu pf nsu nsf v0.toNat v1.toNat r) := by
  have hd := child_decode CI
  unfold heap_ArenaAllocator_reset.loop66
  by_cases hsm : v0.toNat < 2 <;>
    fsym [loop78_ct CI h ctx Ac Sc Kc (capOf nsu) ok, CAllocSpec.free' h,
      CAllocSpec.alloc_upTo h hfit, CAllocSpec.resize_upTo h hfit, Child.cown_refund,
      FTotalTriple.region_storePacked_wpts, FTotalTriple.region_store_wpts,
      FTotalTriple.region_storeAll]

end Retain
-- END case instances

end AllocArena.ArenaSpecFixed
