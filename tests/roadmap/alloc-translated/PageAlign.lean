import ZigLean.Sep.Fsym.AutoRules

/-!
# The largest alignment of the translated `PageAllocator`'s grants (x86_64-linux), by Zig version

From Zig 0.16.0 on, `std.heap.PageAllocator.realloc` returns `null` instead of moving a block whose
alignment is above a page, and every alignment that `FAllocSpec` allows (`k < 64`) is granted. In
0.14.1 and 0.15.2 it ignores the alignment, so `remap` may return a misaligned block above a page
(`PageRemapOld.remap_misaligned`), and the allocator meets `FAllocSpec` up to a page only.

`maxAlign` is the one place that says so: `PageSpec.inv` reads it, and every proof is one text for
all versions. This is the value for 0.16.0 and later; `check.sh` puts 4096 here in the check trees
of the older versions. A value too large for the translated code is a proof that fails
(`PageSpec.remap_spec`), not a false claim.
-/

namespace AllocTranslated.PageAlign

/-- The largest alignment that `PageSpec.inv` grants. -/
@[fsym_arith] def maxAlign : Nat := 2 ^ 63

end AllocTranslated.PageAlign
