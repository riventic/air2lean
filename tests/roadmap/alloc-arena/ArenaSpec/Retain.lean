import ArenaSpec.Walk

/-!
# `ArenaSpec`: `loop66`'s invariant

`reset`'s retaining modes: `loop66`'s invariant and exit (`Inv66`, `Exit66`), what the two heavy walks of
`loop66`'s body need (`ArenaSpec/Loop66C0.lean`, `ArenaSpec/Loop66C1.lean`, which build in parallel) besides
the walks that give nodes back (`ArenaSpec/Walk.lean`). `ArenaSpec.lean` imports them; its module doc
describes the proofs. The blocks between the `case instances` markers are the public text that
`scripts/gen-integrity.py write-instances` derives onto the other translations.
-/

namespace AllocArena.ArenaSpec

open Zig Zig.Region Zig.FAssn AllocArena.Core AllocArena.ArenaLinux

-- BEGIN case instances source retain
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
