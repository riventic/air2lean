import PageSpec
import AllocTranslated.PageLinux
import ZigLean.Sep.Alloc.AllocBridge
import ZigLean.Sep.Core.Deadline

/-!
# The translated `PageAllocator`'s entries as concurrent functions

In `page.zig` concurrent functions reach `resize`, `remap` and `free`, and each has a step on
shared state (`munmap`, `mremap`), so they are `Zig.ConcM` functions like `alloc`, with a stop
before each such step (`concFunctions`, `Zig.callSharedC`). `cvt` is that vtable.

The statements are those of `PageSpec.lean`, over the same invariant, as `CTriple`s with a deadline
(`Zig.ConcM.deadline`): while the entry runs, other threads can move at each stop, and whatever they
do, it returns after at most one stop.
-/

namespace AllocTranslated.PageConc

open Zig Zig.FAssn AllocTranslated.PageLinux AllocTranslated.PageSpec

/-- The translated vtable: the four entries, all concurrent functions. -/
def cvt : CVTable Tgt where
  alloc c len k ra := heap_PageAllocator_alloc c len ⟨BitVec.ofNat 6 k⟩ ra
  resize c s k n ra := heap_PageAllocator_resize c s ⟨BitVec.ofNat 6 k⟩ n ra
  remap c s k n ra := heap_PageAllocator_remap c s ⟨BitVec.ofNat 6 k⟩ n ra
  free c s k ra := heap_PageAllocator_free c s ⟨BitVec.ofNat 6 k⟩ ra

variable {own : FAssn}

/-- **`free`** of a granted region ends the grant's block (`PageSpec.free_dead_spec`), after at most
one stop. -/
theorem free_total (c : Ptr) (s : Slice) (k : Nat) (ra : BitVec 64) (φ : Frac) (bs : Array Byte)
    (hs : s.len.toNat = bs.size) (hpos : 0 < bs.size) :
    CTriple (own ⋆ (inv own).granted s.ptr k φ bs) ((cvt.free c s k ra).deadline 1)
      (fun _ => (own ⋆ (inv own).fee φ) ⋆ (inv own).freed s.ptr) := by
  show CTriple _ _ (fun _ => (own ⋆ (inv own).fee φ) ⋆ PageTok.deadOf s.ptr)
  unfold PageTok.deadOf
  fsym [FTotalTriple.munmapWhole_dead]

/-- **`resize`** (`PageSpec.resize_spec`): in place, or `false` and nothing changed,
after at most one stop. -/
theorem resize_total (c : Ptr) (s : Slice) (k : Nat) (n ra : BitVec 64) (A S : Nat) (K : BlockKind)
    (q q' φ : Frac) (tl : Array Byte) (hk : k < 64) (hn : 0 < n.toNat)
    (hfit : (inv own).fits n.toNat k) (hpos : 0 < s.len.toNat) (hq : q'.val ≤ q.val)
    (hqq : n.toNat < s.len.toNat → q' = q) :
    CTriple (own ⋆ ((inv own).held s.ptr s.len.toNat k A S K q q' φ ⋆
      (inv own).relBytes s.ptr A S K n.toNat s.len.toNat tl))
      ((cvt.resize c s k n ra).deadline 1)
      ((inv own).rresizePost s.ptr k s.len.toNat n.toNat A S K q q' φ tl) := by
  fsym

set_option maxHeartbeats 400000 in
/-- **`remap`** (`PageSpec.remap_spec`): in place, moved, or `null` and nothing changed,
after at most one stop. -/
theorem remap_total (c : Ptr) (s : Slice) (k : Nat) (n ra : BitVec 64) (φ : Frac) (bs : Array Byte)
    (hk : k < 64) (hn : 0 < n.toNat) (hfit : (inv own).fits n.toNat k) (hlen : s.len.toNat = bs.size)
    (hpos : 0 < bs.size) :
    CTriple (own ⋆ (inv own).granted s.ptr k φ bs) ((cvt.remap c s k n ra).deadline 1)
      ((inv own).remapPost s.ptr k φ bs n.toNat) := by
  fsym

end AllocTranslated.PageConc
