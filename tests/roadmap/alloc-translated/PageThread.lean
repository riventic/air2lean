import PageAlloc
import ZigLean.Sep.Alloc.AllocBridge
import ZigLean.Sep.Fsym.AutoThread
import ZigLean.Sep.Fsym.AutoAll

/-!
# The translated `PageAllocator`'s entries as thread triples (L4, fsym-engine ledger #72)

An environment of an open `std.mem.Allocator` (`docs/interfaces.md`) runs the translated
`PageAllocator` in the thread that calls it, while other threads run.

* `cAllocSpec_total`: the four concurrent entries (`PageConc.cvt`), each with a deadline of five
  stops, give `CAllocSpec` in every program (`cAllocSpec`: without the deadline):
  the page allocator as an environment, for every program's `Tgt` (`CVTable.retarget`). Other
  threads can move before each mapping call and at `alloc`'s atomic ops. Its `free` ends the
  grant's block (`FAllocInv.freed` of `PageTok.pinv`: `deadOf`, from
  `FTotalTriple.munmapWhole_dead`).
* `fthread_alloc`: the reading of `alloc` in the caller's thread (`Sched.soloRun`) is a step of the
  thread (`CTriple.deadline_soloThread` of `PageAlloc.alloc_total`).
* `fthread_free`, `fthread_resize`, `fthread_remap`: the thread triples of the `Zig.MemM` entries of
  a sequential program (`PageSpec.vt`), by the invariant and `fsym`'s thread backend, which runs
  each sequential mapping rule in the thread with its locality provider (`ZigLean/Sep/Os/Mmap.lean`),
  splitting on `mremap`'s growth-or-shrink condition as the sequential walk does. All four are total.
-/

namespace AllocTranslated.PageThread

open Zig Zig.FAssn AllocTranslated.PageLinux AllocTranslated.PageSpec
  AllocTranslated.PageAlloc

theorem fthread_alloc (c : Ptr) (len : BitVec 64) (k : Nat) (ra : BitVec 64) (φ : Frac)
    (hlen : 0 < len.toNat) (hk : k < 64) (hfit : ainv.fits len.toNat k) :
    FTTotalTriple (ainv.own ⋆ ainv.fee φ) (PageAlloc.vt.alloc c len k ra) (ainv.allocPost len.toNat k φ) :=
  (alloc_total c len k ra φ hlen hk hfit).deadline_soloThread (by decide)

variable {own : FAssn}

theorem fthread_free (c : Ptr) (s : Slice) (k : Nat) (ra : BitVec 64) (φ : Frac) (bs : Array Byte)
    (hs : s.len.toNat = bs.size) (hpos : 0 < bs.size) :
    FTTotalTriple (own ⋆ (inv own).granted s.ptr k φ bs) (PageSpec.vt.free c s k ra)
      (fun _ => (own ⋆ (inv own).fee φ) ⋆ (inv own).freed s.ptr) := by
  show FTTotalTriple _ _ (fun _ => (own ⋆ (inv own).fee φ) ⋆ PageTok.deadOf s.ptr)
  unfold PageTok.deadOf
  fsym [FTotalTriple.munmapWhole_dead]

theorem fthread_resize (c : Ptr) (s : Slice) (k : Nat) (n ra : BitVec 64) (A S : Nat) (K : BlockKind)
    (q q' φ : Frac) (tl : Array Byte) (hk : k < 64) (hn : 0 < n.toNat)
    (hfit : (inv own).fits n.toNat k) (hpos : 0 < s.len.toNat) (hq : q'.val ≤ q.val)
    (hqq : n.toNat < s.len.toNat → q' = q) :
    FTTotalTriple (own ⋆ ((inv own).held s.ptr s.len.toNat k A S K q q' φ ⋆
      (inv own).relBytes s.ptr A S K n.toNat s.len.toNat tl))
      (PageSpec.vt.resize c s k n ra) ((inv own).rresizePost s.ptr k s.len.toNat n.toNat A S K q q' φ tl) := by
  fsym

-- (180k-200k heartbeats before #699; its second arithmetic pass on failed rule premises adds about
-- 10%: engine ledger row #second-pass-speculative-cost, whose deletion plan removes this option)
set_option maxHeartbeats 300000 in
theorem fthread_remap (c : Ptr) (s : Slice) (k : Nat) (n ra : BitVec 64) (φ : Frac) (bs : Array Byte)
    (hk : k < 64) (hn : 0 < n.toNat) (hfit : (inv own).fits n.toNat k) (hlen : s.len.toNat = bs.size)
    (hpos : 0 < bs.size) :
    FTTotalTriple (own ⋆ (inv own).granted s.ptr k φ bs) (PageSpec.vt.remap c s k n ra)
      ((inv own).remapPost s.ptr k φ bs n.toNat) := by
  fsym

/-- `page.zig` starts no task, so its entries have no spawn target to map. -/
def noTgt {Tgt : Type} : PageLinux.Tgt → Tgt := nofun

/-- **The translated `PageAllocator` meets the total concurrent allocator contract**
(`CAllocSpec` of the entries with a deadline) in every program that runs its entries, for every
alignment. The entries are the translated concurrent functions, with a stop before each step on
shared state; each returns after at most five stops. -/
theorem cAllocSpec_total (c : Ptr) {Tgt : Type} :
    CAllocSpec ((PageConc.cvt.retarget noTgt : CVTable Tgt).deadline 5) c ainv :=
  (PageAlloc.cvt_total c).retarget_deadline noTgt

/-- The contract without the deadline. -/
theorem cAllocSpec (c : Ptr) {Tgt : Type} :
    CAllocSpec (PageConc.cvt.retarget noTgt : CVTable Tgt) c ainv :=
  (cAllocSpec_total c).of_deadline

end AllocTranslated.PageThread
