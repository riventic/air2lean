import ArenaSpecFixed.Retain
import ArenaSpecFixed.SearchSpec
import ZigLean.Sep.Atomic.AtomicBits

/-!
# `ArenaSpecFixed`: `alloc`'s pure helpers and the state between its parts
-/

namespace AllocArena.ArenaSpecFixed

open Zig Zig.Region Zig.FAssn AllocArena.Core AllocArena.ArenaFixedLinux

/-- The size of a node for `m` bytes: rounded down to even. -/
def SizePost (m : Nat) : Option (BitVec 64) → FAssn
  | none => ⟪2 ^ 64 ≤ m⟫
  | some r => ⟪r.toNat = m - m % 2⟫

theorem nodeSizeFor_spec (a n : BitVec 64) :
    FTotalTriple emp (StateT.lift (heap_ArenaAllocator_nodeSizeFor a n) : MemM _) (SizePost (a.toNat + n.toNat + 1)) := by
  unfold heap_ArenaAllocator_nodeSizeFor
  fsym

/-- The body of a function cut at a bind of its locals. -/
theorem cut {σ α β : Type} {P : FAssn} {x : CM Tgt σ α} {f : α → CM Tgt σ β} {s : σ} {S : β × σ → FAssn}
    (Q : α × σ → FAssn) (hx : CTriple P (x.run s) Q) (hf : ∀ r, CTriple (Q r) ((f r.1).run r.2) S) :
    CTriple P ((x >>= f).run s) S := by
  rw [StateT.run_bind]; exact CTriple.bind hx hf

section Alloc

variable (CI : ChildAlloc) (γ e : Nat) (ctx : Ptr)

/-- **`tryPushNode`** of a node at `N` whose link holds the head `u`: in one thread the head is still `u`, so it
succeeds. It reads the node's header word and the head's, which tell that they are two nodes. -/
theorem tryPush_ct (cu : Nat) (u f : Option Ptr) (N : Ptr) (v : BitVec 64) (A S : Nat) (K : BlockKind) :
    CTriple (Tgt := Tgt) (mem CI ctx u f ⋆ (node.Used CI γ e cu u ⋆ (wpts N v ⋆
        up (regionIn (N.add 16) A S K 8 (Enc.encode u))))) (heap_ArenaAllocator_tryPushNode ctx N)
      (fun r => ⟪r = .success⟫ ⋆ (mem CI ctx (some N) f ⋆ (node.Used CI γ e cu u ⋆ (wpts N v ⋆
        up (regionIn (N.add 16) A S K 8 (Enc.encode u)))))) := by
  unfold heap_ArenaAllocator_tryPushNode
  rcases u with _ | H <;> fsym

/-- What the walk of the free list leaves alone: the child, the used nodes, the caller's fee. -/
def Rest (φ : Frac) (u : Option Ptr) : FAssn :=
  (CI.cown ⋆ vtR CI.vtp CI.fns.toList) ⋆ ((FAssn.ex fun cu : Nat => node.Used CI γ e cu u ⋆ epFee γ e φ) ⋆ plain)

/-- The arena with the list heads `u` and `f`, and the caller's fee. -/
def At (φ : Frac) (u f : Option Ptr) : FAssn :=
  FAssn.ex fun cf : Nat => mem CI ctx u f ⋆ (node.ChainC CI f cf ⋆ Rest CI γ e φ u)

/-- The state between the parts of the body: the first node is in the locals with its capacity. -/
def Mid (φ : Frac) (s : heap_ArenaAllocator_allocLocals) : FAssn :=
  FAssn.ex fun f : Option Ptr => ⟪s.cur_new_node = none ∧ s.local34.toNat + 24 ≤ 2 ^ 63⟫ ⋆ At CI γ e ctx φ s.local33 f

/-- What a part of the body leaves: `alloc`'s result, or the state for the next part, which starts at the exit `nx`
(`none` at the end of the body). -/
def Part (nx : Option heap_ArenaAllocator_allocExit) (len k : Nat) (φ : Frac) :
    heap_ArenaAllocator_allocExit × heap_ArenaAllocator_allocLocals → FAssn
  | (.ret v, _) => (inv CI γ e ctx).allocPost len k φ v ⋆ plain
  | (x, s) => ⟪nx = some x⟫ ⋆ Mid CI γ e ctx φ s

end Alloc

end AllocArena.ArenaSpecFixed
