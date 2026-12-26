import PageConcMacos
import ZigLean.Sep.Core.WitnessStart

/-!
# The translated `PageAllocator` on aarch64-macos against `FAllocSpec`, `alloc` included

The macOS counterpart of `PageAlloc.lean`: `fallocSpec`, the translated
`std.heap.PageAllocator` (`AllocTranslated/PageMacos.lean`, aarch64-macos, 16 KiB pages) satisfies
`FAllocSpec FLogic.total vt c ainv`, from the generated code and the OS mapping model only
(premise OSM-01: on macOS `posix.mmap`/`munmap` are libc's, modelled by the same `Os.mmap`/
`Os.munmap` at `Os.Target.macos`; there is no `mremap`). No model of the allocator is used.

* **The allocator state** is the one of x86_64-linux at this target's page size
  (`PageTok.hown`): the hint word `addr_hint` as a pointer-valued atomic points-to and, for a
  non-null hint, the knowledge of its block's address, page-aligned. **`alloc` is proved by the
  invariant and `fsym`** (`alloc_total`, the `CTriple` backend), as on x86_64-linux; `resize`,
  `remap` and `free` frame the state (`PageSpecMacos.lean`).
* **The call.** `alloc` is a concurrent function (its hint is an atomic); the vtable entry is its
  call in the caller's thread, each atomic op's oracle choice `0` (`Sched.soloRun`).
* **Every alignment** (`ainv = inv own`), as on x86_64-linux (`PageAlloc.lean`): above a page,
  `map` unmaps the pages before the aligned address and behind the granted ones.
* **Total correctness** (`cvt_total`): in every run, whatever the other threads do at its stops, an
  entry returns after at most five of them.
* **Creation** (`fallocSpec.creation`, `docs/claim-strength.md`): the null hint word that the
  translated program initializes (`PageMacos.mem0`, global 0) establishes the state, for every
  placement and arbitrary input stream (`fallocSpec.creation_admission`).
-/

namespace AllocTranslated.PageAllocMacos

open Zig Zig.Region AllocTranslated.PageMacos AllocTranslated.PageSpecMacos Zig.FAssn
  AllocTranslated.PageConcMacos
  Zig.Witness

/-- `PageAllocator`'s hint word `addr_hint` (`PageTok.hint`: global block 0). -/
abbrev hint : Ptr := PageTok.hint

/-- The allocator state (`PageTok.hown` at 16 KiB pages). -/
def own : FAssn := PageTok.hown P

/-- The page allocator's invariant for every entry. -/
def ainv : FAllocInv := inv own

set_option maxHeartbeats 7100000 in
/-- **`alloc`** as a concurrent function: the invariant and the general symbolic executor
(`fsym`'s `CTriple` backend), down to the oracle's picks at the owned hint word, the atomic
thread rules and the OS mapping rules (`FTotalTriple.mmapC`, `munmapPrefixR`, `munmapTailR`,
OSM-01). The walk has eight branches with the mapping's prefix and tail `munmap`s in a symbolic
`2 ^ k`: 5653554 (thousand) heartbeats measured, the budget 1.25 times that
(`docs/perf-budgets.md`). It returns after at most five stops: the hint's load, `mmap`, the
`munmap`s of the prefix and of the tail, and the `cmpxchg` of the hint. -/
theorem alloc_total (c : Ptr) (len : BitVec 64) (k : Nat) (ra : BitVec 64) (φ : Frac)
    (hlen : 0 < len.toNat) (hk : k < 64) (hfit : ainv.fits len.toNat k) :
    CTriple (Tgt := Tgt) (ainv.own ⋆ ainv.fee φ)
      ((heap_PageAllocator_alloc c len ⟨BitVec.ofNat 6 k⟩ ra).deadline 5)
      (ainv.allocPost len.toNat k φ) := by
  unfold heap_PageAllocator_alloc
  fsym

/-- **The translated `PageAllocator` meets the total concurrent allocator contract on aarch64-macos**
(`CAllocSpec` of the entries with a deadline), for every alignment, from the generated code and
OSM-01 only. Every entry stops before each step on shared state, and returns after at most five
stops whatever the other threads do there. -/
theorem cvt_total (c : Ptr) : CAllocSpec (cvt.deadline 5) c ainv :=
  CAllocSpec.of_ctriples
    (fun len k ra φ hlen hk hfit => alloc_total c len k ra φ hlen hk hfit)
    (fun s k n ra A S K q q' φ tl hk hn hfit hpos hq hqq =>
      (resize_total (own := own) c s k n ra A S K q q' φ tl hk hn hfit hpos hq hqq).deadline_mono
        (by decide))
    (fun s k n ra φ bs hk hn hfit hlen hpos =>
      (remap_total (own := own) c s k n ra φ bs hk hn hfit hlen hpos).deadline_mono (by decide))
    (fun s k ra φ bs _ hlen hpos =>
      (free_total (own := own) c s k ra φ bs hlen hpos).deadline_mono (by decide))

/-- The contract without the deadline. -/
theorem cvt_spec (c : Ptr) : CAllocSpec cvt c ainv := (cvt_total c).of_deadline

/-- The translated vtable, each entry called in the caller's thread (`Sched.soloRun`): the
reading of a call that no other thread interrupts. -/
def vt : RawVTable := cvt.solo 16

/-- **The translated `PageAllocator` satisfies `FAllocSpec` on aarch64-macos**, `alloc` included: every
entry returns. For every alignment `ainv` accepts, from the generated code and OSM-01 only. -/
theorem fallocSpec (c : Ptr) : FAllocSpec FLogic.total vt c ainv :=
  (cvt_total c).solo_total (by decide)

/-! ## Creation from the initialized hint word -/

/-- The context pointer is a visible contract argument; the state is the global hint word. -/
def fallocSpec.creationParameters : FAllocCreationParameters := ⟨[0], []⟩

/-- The null hint initialized by the translated program establishes the allocator state, an
available positive fee and a positive accepted request. -/
theorem fallocSpec.creation (_c : Ptr) :
    FTotalTriple (aptsE hint (none : Option Ptr)) (pure ())
      (fun _ => ainv.creationPost) := by
  fsym [ainv.creationPost_intro Frac.one (by decide)
    (by
      refine ⟨(1 : BitVec 64), 0, by decide, by decide, ?_⟩
      change 1 + 2 ^ 0 + P ≤ 2 ^ 64
      decide)]

/-- The exact null hint required by creation, in the actual generated start memory. -/
theorem fallocSpec.creation_input_at (_c : Ptr) (σ : Placement)
    (arbitrary : Array (BitVec 64)) :
    FAdmit.At (PageMacos.mem0 σ arbitrary) (aptsE hint (none : Option Ptr)) := by
  apply FAdmit.At.global_aptsE (σ := σ) (gs := _) (j := 0)
    (bs := Enc.encode (none : Option Ptr)) (a := 8) (K := .global) (v := (none : Option Ptr))
  · rfl
  · rfl
  · exact MemAuth.Keep.of_blocks rfl rfl rfl rfl
  · simp [BlockKind.mappedLo]
  · rfl
  · decide
  · decide
  · decide
  · exact LawfulEnc.size_encode _
  · exact LawfulEnc.decode_encode _

/-- The creation precondition is admissible for every placement and arbitrary input stream. -/
theorem fallocSpec.creation_admission (c : Ptr) (σ : Placement)
    (arbitrary : Array (BitVec 64)) : FAdmit (aptsE hint (none : Option Ptr)) := by
  refine FAdmit.iff_at.mpr ⟨PageMacos.mem0 σ arbitrary, ?_,
    fallocSpec.creation_input_at c σ arbitrary⟩
  refine Mem.FSeq.congrMem (Mem.init_fseq σ _ ?_) rfl rfl ?_
  · decide +kernel
  · exact singleThread_empty rfl (by change 0 < 1; decide)

nonvacuity_witness fallocSpec.creation :=
  ⟨(⟨none, 0⟩ : Ptr), fallocSpec.creation_admission ⟨none, 0⟩ .fresh #[]⟩

end AllocTranslated.PageAllocMacos
