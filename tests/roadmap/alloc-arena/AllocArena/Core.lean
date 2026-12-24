import ZigLean.Sep.Inv.NodeBump
import ZigLean.Sep.Fsym.AutoAttr

/-!
# The translated `ArenaAllocator`: the instance of the node family that its specification is over

`std.heap.ArenaAllocator` is a bump allocator over the nodes of a child allocator: the library's
family (`ZigLean/Sep/Inv/NodeBump.lean`: the invariant, its ledger, the grants' ghost updates, the ghost
part of `reset`) at the arena's node (`node`: `Node` is `size`, `end_index`, `next`, 24 bytes) and
struct (`mem`: the child allocator at 0, `used_list` at 16, `free_list` at 24). Nothing here mentions a
generated definition, so one instance serves every translation (`AllocArena/Code.lean`).
-/

namespace AllocArena.Core

open Zig Zig.FAssn

/-- `ArenaAllocator.Node`: the lock-free words `size` and `end_index`, then the link `next`. A node's
size is even (the `resizing` bit of its `size` word is clear). -/
abbrev node : NodeLayout where
  hdr := 24
  link := 16
  lg := 3
  unit := 2
  words N sz i := wpts N (BitVec.ofNat 64 sz) ⋆ wpts (N.add 8) i

instance : node.Lawful where
  link := rfl
  hdr := rfl
  words := fun {N b sz i} hb r h => by
    obtain ⟨_, _, -, -, h1, -⟩ := id h
    have h0 := (facts_wpts.1 h1).2
    refine (OwnsList.of_eq ((OwnsList.wpts hb).sep (OwnsList.wpts (p := N.add 8) hb)) ?_) r h
    rw [show (N.add 8).off.toNat = N.off.toNat + 8 by simp only [Ptr.add]; omega, locRange_append]

/-- The arena struct at `ctx` with the list heads `u` and `f`: the child allocator's bytes (never
written) and the two heads, lock-free words. -/
def mem (CI : ChildAlloc) (ctx : Ptr) (u f : Option Ptr) : FAssn :=
  (FAssn.ex fun A : Nat => FAssn.ex fun S : Nat => FAssn.ex fun K : BlockKind => up (regionIn ctx A S K 8 CI.bytes)) ⋆
    (aptsE (ctx.add 16) u ⋆ aptsE (ctx.add 24) f)

/-- The arena's invariant at epoch `e` of the ledger `γ`, over the child `CI`. -/
abbrev inv (CI : ChildAlloc) (γ e : Nat) (ctx : Ptr) : FAllocInv := nodeInv node CI (mem CI ctx) γ e

/-- The arena's state whose lists have the capacities `cu` and `cf` (what `countListCapacity` returns). -/
abbrev ownC (CI : ChildAlloc) (γ e : Nat) (ctx : Ptr) (cu cf : Nat) : FAssn := nodeOwnC node CI (mem CI ctx) γ e cu cf

/-! ## `reset`'s retaining modes: what the loops keep

The shapes of the invariants of `loop66` and `loop78` (`ArenaSpec/Retain.lean`), one per translation's
locals. -/

/-- A list's last node, a whole node of at most `c` buffer bytes. -/
def Last (CI : ChildAlloc) (N : Ptr) (c : Nat) : FAssn :=
  FAssn.ex fun nd : ChildNode => ⟪node.cap [nd] ≤ c⟫ ⋆ node.Chain CI [nd] (some N)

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
