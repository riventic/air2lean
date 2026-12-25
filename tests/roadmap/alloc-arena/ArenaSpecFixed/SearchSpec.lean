import AllocArena.ArenaFixedLinux
import AllocArena.Code
import ZigLean.Sep.Fsym.AutoAll
import ZigLean.Sep.Atomic.AtomicBits

/-!
# `ArenaSpecFixed`: what the search of `alloc`'s free list is about

The inputs of `air2lean-invgen` for the search (`scripts/invgen.py`, `FIRST_CONTRACTS`): the nodes of the list,
the contract of the function that the search calls at each node, and what `alloc` knows of the request there. The
generated invariant is `ArenaSpecFixed/SearchInv.lean`.
-/

namespace AllocArena.ArenaSpecFixed

open Zig Zig.Region Zig.FAssn AllocArena.Core AllocArena.ArenaFixedLinux

/-- A live block's part lies below `2 ^ 63` in the address space. -/
theorem live_end {b : BlockId} {A l k₀ k : Nat} {P : FAssn} (ha : AddrOf b A P) (hl : Live b l k₀ P) (hr : Reaches b k P) :
    MemFacts P (A + k ≤ 2 ^ 63) := fun m r rF hh hp hs => by
  obtain ⟨b1, h1, rfl⟩ := ha m r rF hh hp
  obtain ⟨b2, h2, hlive, -⟩ := hl m r rF hh hp
  obtain ⟨b3, h3, hk⟩ := hr m r rF hh hp
  cases h1.symm.trans h2
  cases h1.symm.trans h3
  have := hs.2.2.2 b b1 h1 hlive
  omega

theorem alignedIndex_spec {P : FAssn} {b : BlockId} {A l k₀ m : Nat} (p : Ptr) (i : BitVec 64) (k : Nat) (hk : k < 64)
    (hb : p.block = some b) (h0 : 0 ≤ p.off) (ha : AddrOf b A P) (hl : Live b l k₀ P)
    (hr : Reaches b m P) (hm : p.off.toNat + i.toNat ≤ m) :
    FTTotalTriple P (heap_ArenaAllocator_alignedIndex p i ⟨BitVec.ofNat 6 k⟩)
      (fun r => ⟪i.toNat ≤ r.toNat ∧ r.toNat < i.toNat + 2 ^ k ∧ (A + p.off.toNat + r.toNat) % 2 ^ k = 0⟫ ⋆ P) := by
  refine FTTotalTriple.eupd (live_end ha hl hr).eupd (FTTotalTriple.lift fun hA => ?_)
  have h2 : 2 ^ k ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
  unfold heap_ArenaAllocator_alignedIndex
  fsym [FTTotalTriple.ptrAddr_of hb ha]

/-- `alignedIndex` at any alignment (`alignedIndex_spec`). -/
theorem alignedIndex_of {P : FAssn} {b : BlockId} {A l k₀ m : Nat} (p : Ptr) (i : BitVec 64) (a : mem_Alignment)
    (hb : p.block = some b) (h0 : 0 ≤ p.off) (ha : AddrOf b A P) (hl : Live b l k₀ P)
    (hr : Reaches b m P) (hm : p.off.toNat + i.toNat ≤ m) :
    FTTotalTriple P (heap_ArenaAllocator_alignedIndex p i a)
      (fun r => ⟪i.toNat ≤ r.toNat ∧ r.toNat < i.toNat + 2 ^ a.bits.toNat ∧
        (A + p.off.toNat + r.toNat) % 2 ^ a.bits.toNat = 0⟫ ⋆ P) := by
  have h := alignedIndex_spec p i a.bits.toNat (by omega) hb h0 ha hl hr hm
  rwa [show BitVec.ofNat 6 a.bits.toNat = a.bits by simp] at h

/-- The nodes of the list that the search walks: whole nodes over the child allocator. -/
abbrev listed (CI : ChildAlloc) : Ptr → ChildNode → Option Ptr → FAssn := node.WholeAt CI

/-- The request `p1` at the alignment `p2` lies within the address space, with the padding. -/
def Fits (p1 : BitVec 64) (p2 : mem_Alignment) : Prop := p1.toNat + 2 ^ p2.bits.toNat < 2 ^ 64

/-- **`alloc`'s statement** (`AllocCt`, proved as `alloc_ct`), over the child's tables. The generator reads the
state at the top of `alloc`'s loop off it. -/
abbrev AllocStmt (tables : AllocTables Tgt) : Prop :=
  AllocCt tables fun ctx len k ra => heap_ArenaAllocator_alloc ctx len ⟨BitVec.ofNat 6 k⟩ ra

end AllocArena.ArenaSpecFixed
