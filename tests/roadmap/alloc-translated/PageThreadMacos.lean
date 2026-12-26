import PageAllocMacos
import ZigLean.Sep.Alloc.AllocBridge
import ZigLean.Sep.Fsym.AutoThread
import ZigLean.Sep.Fsym.AutoAll

/-!
# The translated `PageAllocator`'s entries as thread triples on aarch64-macos

The macOS counterpart of `PageThread.lean`: the same statements over
`AllocTranslated/PageMacos.lean` (16 KiB pages), from the generated code and the OS mapping model
only (premise OSM-01: libc's `mmap`/`munmap` are `Os.mmap`/`Os.munmap` at `Os.Target.macos`; there
is no `mremap`). The allocator's only shared state is the hint word, an atomic, so no thread or
lock primitive of the OS is reached: the premises are those of `PageAllocMacos.fallocSpec`.

* `fthread_alloc`: the in-thread reading of the concurrent `alloc` (`CTriple.deadline_soloThread`
  of `PageAllocMacos.alloc_total`).
* `fthread_free`, `fthread_resize`, `fthread_remap`: the entries of a sequential program
  (`PageSpecMacos.vt`), by the invariant and `fsym`'s thread backend.
* `cAllocSpec_total`: `CAllocSpec` of the four concurrent entries (`PageConcMacos.cvt`), each with a
  deadline of five stops (`cAllocSpec`: without it), the page
  allocator as an environment of an open `std.mem.Allocator` (`docs/interfaces.md`), for every
  program's `Tgt`; every alignment, as `PageAllocMacos.fallocSpec`. Its
  `free` ends the grant's block.
* `cAllocSpec.creation`: the state from the start memory's null hint word.
-/

namespace AllocTranslated.PageThreadMacos

open Zig Zig.FAssn AllocTranslated.PageMacos AllocTranslated.PageSpecMacos
  AllocTranslated.PageAllocMacos Zig.Witness

theorem fthread_alloc (c : Ptr) (len : BitVec 64) (k : Nat) (ra : BitVec 64) (φ : Frac)
    (hlen : 0 < len.toNat) (hk : k < 64) (hfit : ainv.fits len.toNat k) :
    FTTotalTriple (ainv.own ⋆ ainv.fee φ) (PageAllocMacos.vt.alloc c len k ra)
      (ainv.allocPost len.toNat k φ) :=
  (alloc_total c len k ra φ hlen hk hfit).deadline_soloThread (by decide)

variable {own : FAssn}

theorem fthread_free (c : Ptr) (s : Slice) (k : Nat) (ra : BitVec 64) (φ : Frac) (bs : Array Byte)
    (hs : s.len.toNat = bs.size) (hpos : 0 < bs.size) :
    FTTotalTriple (own ⋆ (inv own).granted s.ptr k φ bs) (PageSpecMacos.vt.free c s k ra)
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
      (PageSpecMacos.vt.resize c s k n ra)
      ((inv own).rresizePost s.ptr k s.len.toNat n.toNat A S K q q' φ tl) := by
  fsym

theorem fthread_remap (c : Ptr) (s : Slice) (k : Nat) (n ra : BitVec 64) (φ : Frac) (bs : Array Byte)
    (hk : k < 64) (hn : 0 < n.toNat) (hfit : (inv own).fits n.toNat k) (hlen : s.len.toNat = bs.size)
    (hpos : 0 < bs.size) :
    FTTotalTriple (own ⋆ (inv own).granted s.ptr k φ bs) (PageSpecMacos.vt.remap c s k n ra)
      ((inv own).remapPost s.ptr k φ bs n.toNat) := by
  fsym

/-- `page.zig` starts no task, so its entries have no spawn target to map. -/
def noTgt {Tgt : Type} : PageMacos.Tgt → Tgt := nofun

/-- **The translated `PageAllocator` meets the total concurrent allocator contract on aarch64-macos**
(`CAllocSpec` of the entries with a deadline) in every program that runs its entries, for every
alignment. The entries are the translated concurrent functions, with a stop before each step on
shared state; each returns after at most five stops. -/
theorem cAllocSpec_total (c : Ptr) {Tgt : Type} :
    CAllocSpec ((PageConcMacos.cvt.retarget noTgt : CVTable Tgt).deadline 5) c ainv :=
  (PageAllocMacos.cvt_total c).retarget_deadline noTgt

/-- The contract without the deadline. -/
theorem cAllocSpec (c : Ptr) {Tgt : Type} :
    CAllocSpec (PageConcMacos.cvt.retarget noTgt : CVTable Tgt) c ainv :=
  (cAllocSpec_total c).of_deadline

/-- Both the context pointer and the caller's target type are visible contract arguments. -/
def cAllocSpec.creationParameters : FAllocCreationParameters := ⟨[0, 1], []⟩

/-- The concurrent contract has the same initialized state, for every caller's target type. -/
theorem cAllocSpec.creation (c : Ptr) {Tgt : Type} :
    FTotalTriple (aptsE PageAllocMacos.hint (none : Option Ptr)) (pure ())
      (fun _ => PageAllocMacos.ainv.creationPost) :=
  PageAllocMacos.fallocSpec.creation c

nonvacuity_witness cAllocSpec.creation :=
  ⟨(⟨none, 0⟩ : Ptr), Unit,
    PageAllocMacos.fallocSpec.creation_admission ⟨none, 0⟩ .fresh #[]⟩

end AllocTranslated.PageThreadMacos
