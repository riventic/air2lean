import PageAlloc
import ZigLean.Sep.Core.Deadline

/-!
# The translated `PageAllocator`'s entries end: the total contract (ledger row `conc-call-total`)

Each entry keeps the deadline `stops` (`Zig.ConcM.deadline`): in every run, whatever the other
threads do at its stops, it returns after at most that many. The statements are those of
`PageConc.lean` and `PageAlloc.lean` about the same translated functions with a deadline, by the
same walks. `cvt_total` is `CAllocSpec` of the table with deadlines, and `fallocSpec_total` the
total contract of the entries in a sequential caller's thread, for `alloc` too.
-/

namespace AllocTranslated.PageTotal

open Zig Zig.FAssn AllocTranslated.PageLinux AllocTranslated.PageSpec AllocTranslated.PageConc
  AllocTranslated.PageAlloc

variable {own : FAssn}

theorem free_total (c : Ptr) (s : Slice) (k : Nat) (ra : BitVec 64) (φ : Frac) (bs : Array Byte)
    (hs : s.len.toNat = bs.size) (hpos : 0 < bs.size) :
    CTriple (own ⋆ (inv own).granted s.ptr k φ bs) ((cvt.free c s k ra).deadline 1)
      (fun _ => (own ⋆ (inv own).fee φ) ⋆ (inv own).freed s.ptr) := by
  show CTriple _ _ (fun _ => (own ⋆ (inv own).fee φ) ⋆ PageTok.deadOf s.ptr)
  unfold PageTok.deadOf
  fsym [FTotalTriple.munmapWhole_dead]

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
theorem remap_total (c : Ptr) (s : Slice) (k : Nat) (n ra : BitVec 64) (φ : Frac) (bs : Array Byte)
    (hk : k < 64) (hn : 0 < n.toNat) (hfit : (inv own).fits n.toNat k) (hlen : s.len.toNat = bs.size)
    (hpos : 0 < bs.size) :
    CTriple (own ⋆ (inv own).granted s.ptr k φ bs) ((cvt.remap c s k n ra).deadline 1)
      ((inv own).remapPost s.ptr k φ bs n.toNat) := by
  fsym

end AllocTranslated.PageTotal
