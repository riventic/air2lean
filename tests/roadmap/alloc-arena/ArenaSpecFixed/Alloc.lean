import ArenaSpecFixed.Retain

/-!
# `ArenaSpecFixed`: `alloc`'s walk
-/

namespace AllocArena.ArenaSpecFixed

open Zig Zig.Region Zig.FAssn AllocArena.Core AllocArena.ArenaFixedLinux

/-- A live block's part lies below `2 ^ 63` in the address space. -/
theorem live_end {b : BlockId} {A l k : Nat} {P : FAssn} (ha : AddrOf b A P) (hl : Live b l 0 P) (hr : Reaches b k P) :
    MemFacts P (A + k ≤ 2 ^ 63) := fun m r rF hh hp hs => by
  obtain ⟨b1, h1, rfl⟩ := ha m r rF hh hp
  obtain ⟨b2, h2, hlive, -⟩ := hl m r rF hh hp
  obtain ⟨b3, h3, hk⟩ := hr m r rF hh hp
  cases h1.symm.trans h2
  cases h1.symm.trans h3
  have := hs.2.2.2 b b1 h1 hlive
  omega

/-- The size of a node for `m` bytes: rounded down to even. -/
def SizePost (m : Nat) : Option (BitVec 64) → FAssn
  | none => ⟪2 ^ 64 ≤ m⟫
  | some r => ⟪r.toNat = m - m % 2⟫

set_option trace.fsym.total true in
theorem nodeSizeFor_spec (a n : BitVec 64) :
    FTotalTriple emp (StateT.lift (heap_ArenaAllocator_nodeSizeFor a n) : MemM _) (SizePost (a.toNat + n.toNat + 1)) := by
  unfold heap_ArenaAllocator_nodeSizeFor
  fsym

set_option trace.fsym.total true in
theorem alignedIndex_spec {P : FAssn} {b : BlockId} {A l : Nat} (p : Ptr) (i : BitVec 64) (k : Nat) (hk : k < 64)
    (hb : p.block = some b) (h0 : 0 ≤ p.off) (ha : AddrOf b A P) (hl : Live b l 0 P)
    (hr : Reaches b (p.off.toNat + i.toNat) P) :
    FTotalTriple P (heap_ArenaAllocator_alignedIndex p i ⟨BitVec.ofNat 6 k⟩)
      (fun r => ⟪i.toNat ≤ r.toNat ∧ r.toNat < i.toNat + 2 ^ k ∧ (A + p.off.toNat + r.toNat) % 2 ^ k = 0⟫ ⋆ P) := by
  refine MemFacts.pre FLogic.total (live_end ha hl hr) fun hA => ?_
  unfold heap_ArenaAllocator_alignedIndex
  fsym

end AllocArena.ArenaSpecFixed
