import AllocArena.Inv
import ZigLean.Sep.Inv.Swept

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

The shapes of `loop66`'s invariant (`ArenaSpec/RetainInv.lean`) and of `loop78`'s contract
(`ArenaSpec/Walk.lean`), one per translation's locals. -/

/-- A list's last node, a whole node of at most `c` buffer bytes. -/
def Last (CI : ChildAlloc) (N : Ptr) (c : Nat) : FAssn :=
  FAssn.ex fun sz : Nat => FAssn.ex fun i : BitVec 64 => ⟪sz ≤ 24 + c⟫ ⋆ node.Whole CI sz i none N

/-- The head word `p` of a handled list of capacity `c`: what was kept (`NodeLayout.Kept`), of at most
`c` buffer bytes; while `ok`, of exactly the asked `v` rounded down to even. -/
def KeptAt (CI : ChildAlloc) (ok : Bool) (v c : Nat) (p : Ptr) : FAssn :=
  FAssn.ex fun x : Option Ptr => FAssn.ex fun sz : Nat =>
    ⟪(ok = true → sz = 24 + v - v % 2) ∧ sz ≤ 24 + c⟫ ⋆ (aptsE p x ⋆ node.Kept CI sz x)

/-- What `loop66` leaves alone or uses for the child's calls: the child's bytes in the struct at `ctx`
and its state. -/
def Cm (CI : ChildAlloc) (ctx : Ptr) (A S : Nat) (K : BlockKind) : FAssn :=
  up (regionIn ctx A S K 8 CI.bytes) ⋆ (CI.cown ⋆ vtR CI.vtp CI.fns.toList)

/-- **What `reset`'s retaining modes make of a list**: the specification from which the invariant of
`loop66` is generated (`ArenaSpec*/RetainInv.lean`). An item is a list's head word and the capacity `v` asked
of it; the list has the capacity `c`, at least `v`. The result `ok` may only fall. The loop uses the child
read back from the struct at `ctx` (`Cm`) for every list. -/
def retained (CI : ChildAlloc) (ctx : Ptr) (A S : Nat) (K : BlockKind) : ItemSpec Bool (Ptr × BitVec 64) Nat where
  before a c := FAssn.ex fun x : Option Ptr =>
    ⟪a.2.toNat ≤ c ∧ a.2.toNat + 24 ≤ 2 ^ 63⟫ ⋆ (aptsE a.1 x ⋆ node.ChainC CI x c)
  after ok a c := KeptAt CI ok a.2.toNat c a.1
  weaker ok ok' := ok' = true → ok = true
  weakens h _ _ := EUpd.of_imp fun _ ⟨x, sz, hr⟩ =>
    ⟨x, sz, sep_mono_left (fun _ hf => ⟨⟨fun e => hf.1.1 (h e), hf.1.2⟩, hf.2⟩) hr⟩
  frame := Cm CI ctx A S K

/-- The child takes every request of the retaining modes (`FAllocInv.FitsUpTo`). -/
abbrev Room (CI : ChildAlloc) : Prop := CI.FitsUpTo (2 ^ 63) 3

end AllocArena.Core
