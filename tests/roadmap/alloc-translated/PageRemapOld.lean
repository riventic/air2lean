import PageLinuxOld
import ZigLean.Sep.Core.Conc

/-!
# `remap` of an over-aligned block returns a misaligned one (Zig 0.14.1 and 0.15.2, x86_64-linux)

`std.heap.PageAllocator.realloc` ignores the alignment before Zig 0.16.0 and calls `mremap` with
`MAYMOVE`, which the kernel answers with any page-aligned address. So `PageSpec.remap_spec`
is false for these versions with an invariant that grants every alignment, and `PageAlign.maxAlign` is
a page for them. `PageLinuxOld` is the translation of one of them:
`check.sh` makes it and checks this file over both (`scripts/theorem_universe.py gate`). Zig 0.16.0
returns `null` for an alignment above a page.
-/

namespace AllocTranslated.PageRemapOld

open Zig AllocTranslated.PageLinux

/-- One mapping of a page at 8192, a multiple of 8192; the kernel moves a growth to 28672, a
multiple of 4096 only. -/
def m : Mem :=
  { blocks := #[{ bytes := #[.int 0], align := 4096, kind := .mapped 0, live := true, addr := 8192 }]
    place := { propose := fun b => if b == 1 then some 28672 else none }
    allocPolicy := { os := { mremapMoves := fun _ _ => true } } }

/-- `remap` of the block with alignment 8192 (`2 ^ 13`) returns a block at 28672. -/
theorem remap_misaligned :
    (((Sched.soloRun 16 (heap_PageAllocator_remap ⟨none, 0⟩ ⟨⟨some 0, 0⟩, 1⟩ ⟨BitVec.ofNat 6 13⟩
      5000 0)).run m).run.map fun r => match r with
      | .ok (some p, m') => match p.block with
        | some b => match m'.blocks[b]? with
          | some blk => decide (p.off = 0 ∧ blk.live ∧ blk.addr % 8192 ≠ 0)
          | none => false
        | none => false
      | _ => false) = some true := by
  decide +kernel

end AllocTranslated.PageRemapOld
