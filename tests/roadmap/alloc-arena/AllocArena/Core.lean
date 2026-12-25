import AllocArena.Inv

/-!
# The translated `ArenaAllocator`: the invariant that its specification is over

`std.heap.ArenaAllocator` is a bump allocator over the nodes of a child allocator. Its invariant is
generated (`AllocArena/Inv.lean`, `air2lean-invgen`): the library's node family
(`ZigLean/Sep/Inv/NodeBump.lean`: the invariant, its ledger, the grants' ghost updates, the ghost part of
`reset`) at the layout of the arena's node struct and its struct's memory. The generated definitions name
only offsets, no type of the translation they were read off, so one instance serves every translation of
the arena (`AllocArena/Code.lean`).
-/

namespace AllocArena.Core

open Zig Zig.FAssn

/-- `ArenaAllocator.Node` (generated). -/
abbrev node : NodeLayout := ArenaLinux.heap_ArenaAllocator_Node.layout

/-- The arena struct at `ctx` with the list heads `u` and `f` (generated). -/
abbrev mem (CI : ChildAlloc) (ctx : Ptr) : Option Ptr → Option Ptr → FAssn := ArenaLinux.heap_ArenaAllocator.mem CI ctx

/-- The arena's invariant at epoch `e` of the ledger `γ`, over the child `CI` (generated). -/
abbrev inv (CI : ChildAlloc) (γ e : Nat) (ctx : Ptr) : FAllocInv := ArenaLinux.heap_ArenaAllocator.inv CI ctx γ e

/-- The arena's state whose lists have the capacities `cu` and `cf` (what `countListCapacity` returns). -/
abbrev ownC (CI : ChildAlloc) (γ e : Nat) (ctx : Ptr) (cu cf : Nat) : FAssn := nodeOwnC node CI (mem CI ctx) γ e cu cf

/-! ## `reset`'s retaining modes: what the loops keep

The shapes of `loop66`'s invariant (`ArenaSpec/Retain.lean`) and of `loop78`'s contract
(`ArenaSpec/Walk.lean`), one per translation's locals. -/

/-- A list's last node, a whole node of at most `c` buffer bytes. -/
def Last (CI : ChildAlloc) (N : Ptr) (c : Nat) : FAssn :=
  FAssn.ex fun sz : Nat => FAssn.ex fun i : BitVec 64 => ⟪sz ≤ 24 + c⟫ ⋆ node.Whole CI sz i none N

/-- The head word `p` of a handled list of capacity `c`: what was kept (`NodeLayout.Kept`), of at most
`c` buffer bytes; while `ok`, of exactly the asked `v` rounded down to even. -/
def KeptAt (CI : ChildAlloc) (ok : Bool) (v c : Nat) (p : Ptr) : FAssn :=
  FAssn.ex fun x : Option Ptr => FAssn.ex fun sz : Nat =>
    ⟪(ok = true → sz = 24 + v - v % 2) ∧ sz ≤ 24 + c⟫ ⋆ (aptsE p x ⋆ node.Kept CI sz x)

/-- A list of `loop66` with the head word `p`: handled (`KeptAt`), or still whole from `x`. -/
def Lst (CI : ChildAlloc) (done ok : Bool) (v c : Nat) (p : Ptr) (x : Option Ptr) : FAssn :=
  if done then KeptAt CI ok v c p else aptsE p x ⋆ node.ChainC CI x c

/-- What `loop66` leaves alone or uses for the child's calls: the child's bytes in the struct at `ctx`
and its state. -/
def Cm (CI : ChildAlloc) (ctx : Ptr) (A S : Nat) (K : BlockKind) : FAssn :=
  up (regionIn ctx A S K 8 CI.bytes) ⋆ (CI.cown ⋆ vtR CI.vtp CI.fns.toList)

end AllocArena.Core
