import PageAlloc

/-!
# The tail `munmap` of the translated `PageAllocator.alloc` (x86_64-linux, Zig 0.16.0 and later)

A kernel-checked run of an alignment above a page (O5, `docs/alloc-page.md`). It has its own module
because the kernel does not evaluate the 0.14.1 and 0.15.2 code of this path in 8 GiB, so
`check.sh` leaves it out of their check trees. No claim is made there for such alignments
(`PageAlloc.ainv.fits`).
-/

namespace AllocTranslated.PageAlloc

open Zig AllocTranslated.PageLinux

/-- At the end of the address space, `alloc(1, align 8192)` maps two pages ending exactly at
`addrLimit = 2 ^ 47`; the address is already aligned, so it unmaps the second page
(`TotalTriple.munmapTail`; a wrong range would be `.illegal`) and returns the first. -/
theorem alloc_edge : (((vt.alloc ⟨none, 0⟩ 1 13 0).run (placedAt (2 ^ 47 - 8192))).run.map
    fun r =>
    match r with
    | .ok (some p, m) => match m.blocks[first]? with
      | some blk => decide (p.off = 0 ∧ blk.addr = 2 ^ 47 - 8192 ∧ blk.live)
      | none => false
    | _ => false) = some true := by
  decide +kernel

end AllocTranslated.PageAlloc
