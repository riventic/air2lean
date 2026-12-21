import PageThread

/-!
# The translated `PageAllocator`'s `remap` for every alignment (x86_64-linux, Zig 0.16.0 and later)

`PageSpec.remap_spec` is the `remap` field of `FAllocSpec FLogic.total vt ctx (inv own)`
(`ZigLean/Sep/Full/AllocSpec.lean`), and `PageThread.fthread_remap` its thread triple. They need the
check `alignment.toByteUnits() > page_size` that Zig 0.16.0 added to
`std.heap.PageAllocator.realloc`. Without it (0.14.1, 0.15.2) `mremap` may move a block of a larger
alignment to an address that is a multiple of the page size only, and the statements are false
(`PageRemapOld.lean`): those versions have `PageSpec.remap_page_spec` and
`PageThread.fthread_remap_page`, for alignments up to a page.
-/

namespace AllocTranslated

open Zig Zig.Full Zig.Full.FAssn AllocTranslated.PageLinux AllocTranslated.PageSpec

variable {own : FAssn}

/-- **`remap`**: in place, moved (`mremap` may move), or `null` and nothing changed. -/
theorem PageSpec.remap_spec (c : Ptr) (s : Slice) (k : Nat) (n ra : BitVec 64) (φ : Frac)
    (bs : Array Byte) (hk : k < 64) (hn : 0 < n.toNat) (hfit : (inv own).fits n.toNat k)
    (hlen : s.len.toNat = bs.size) (hpos : 0 < bs.size) :
    FTotalTriple (own ⋆ (inv own).granted s.ptr k φ bs) (PageSpec.vt.remap c s k n ra)
      ((inv own).remapPost s.ptr k φ bs n.toNat) := by
  fsym

-- (the budget of `PageThread.fthread_remap_page`: engine ledger row #second-pass-speculative-cost,
-- whose deletion plan removes this option)
set_option maxHeartbeats 300000 in
/-- `remap` as a step of a thread. -/
theorem PageThread.fthread_remap (c : Ptr) (s : Slice) (k : Nat) (n ra : BitVec 64) (φ : Frac)
    (bs : Array Byte) (hk : k < 64) (hn : 0 < n.toNat) (hfit : (inv own).fits n.toNat k)
    (hlen : s.len.toNat = bs.size) (hpos : 0 < bs.size) :
    FTTotalTriple (own ⋆ (inv own).granted s.ptr k φ bs) (PageSpec.vt.remap c s k n ra)
      ((inv own).remapPost s.ptr k φ bs n.toNat) := by
  fsym

end AllocTranslated
