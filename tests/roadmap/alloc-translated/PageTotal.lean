import PageAlloc
import ZigLean.Sep.Core.Deadline

/-!
# The translated `PageAllocator`'s entries end: the total contract (ledger row `conc-call-total`)

Each entry keeps a deadline (`Zig.ConcM.deadline`; five stops for `alloc`, one for the others): in
every run, whatever the other threads do at its stops, it returns after at most that many. The statements are those of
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

set_option maxHeartbeats 7150000 in
/-- **`alloc`**: at most five stops, the hint's load, `mmap`, the `munmap`s of the prefix and of the
tail, and the `cmpxchg` of the hint. -/
theorem alloc_total (c : Ptr) (len : BitVec 64) (k : Nat) (ra : BitVec 64) (φ : Frac)
    (hlen : 0 < len.toNat) (hk : k < 64) (hfit : ainv.fits len.toNat k) :
    CTriple (Tgt := Tgt) (ainv.own ⋆ ainv.fee φ)
      ((heap_PageAllocator_alloc c len ⟨BitVec.ofNat 6 k⟩ ra).deadline 5)
      (ainv.allocPost len.toNat k φ) := by
  unfold heap_PageAllocator_alloc
  fsym

/-- The four entries, each with a deadline of five stops. -/
def cvtTotal : CVTable Tgt := cvt.deadline 5

/-- **The page allocator's total contract among other threads**: `CAllocSpec` of the entries with a
deadline. -/
theorem cvt_total (c : Ptr) : CAllocSpec cvtTotal c ainv :=
  CAllocSpec.of_ctriples
    (fun len k ra φ hlen hk hfit => alloc_total c len k ra φ hlen hk hfit)
    (fun s k n ra A S K q q' φ tl hk hn hfit hpos hq hqq =>
      (resize_total (own := PageAlloc.own) c s k n ra A S K q q' φ tl hk hn hfit hpos hq hqq).deadline_mono
        (by decide))
    (fun s k n ra φ bs hk hn hfit hlen hpos =>
      (remap_total (own := PageAlloc.own) c s k n ra φ bs hk hn hfit hlen hpos).deadline_mono (by decide))
    (fun s k ra φ bs _ hlen hpos =>
      (free_total (own := PageAlloc.own) c s k ra φ bs hlen hpos).deadline_mono (by decide))

/-- **The page allocator is totally correct for a sequential caller**, `alloc` included: every entry
returns (`PageAlloc.fallocSpec` states it partially). -/
theorem fallocSpec_total (c : Ptr) : FAllocSpec FLogic.total PageAlloc.vt c ainv :=
  (cvt_total c).solo_total (by decide)

end AllocTranslated.PageTotal

#print axioms AllocTranslated.PageTotal.cvt_total
#print axioms AllocTranslated.PageTotal.fallocSpec_total
