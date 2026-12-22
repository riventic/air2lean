# Draft upstream bug: `PageAllocator.remap` moves an over-aligned block to a misaligned address (Zig 0.14.1, 0.15.2)

Status: draft, not filed. Fixed upstream in Zig 0.16.0. Target: ziglang/zig
(`lib/std/heap/PageAllocator.zig`, `realloc`), as a backport to the 0.14 and 0.15 lines.

`remap` calls `realloc(memory, new_len, true)`, which has no alignment parameter. On a target with
`mremap` it asks for `MAYMOVE`, and the kernel answers with any page-aligned address. For an
alignment above the page size the returned pointer need not have that alignment, although
`Allocator.remap` and `Allocator.realloc` cast it to the slice's aligned pointer type.

Zig 0.16.0 passes the alignment to `realloc` and returns `null` for it:

```zig
if (alignment.toByteUnits() > page_size) return null;
```

## Reproducer

```zig
const std = @import("std");
pub fn main() void {
    const a = std.heap.page_allocator;
    const al: std.mem.Alignment = .fromByteUnits(1 << 16);
    var moved: usize = 0;
    var bad: usize = 0;
    var i: usize = 0;
    while (i < 64) : (i += 1) {
        const m = a.rawAlloc(4096, al, 0) orelse return;
        // Take the next page, so that the growth has to move.
        _ = std.posix.mmap(@alignCast(m + 4096), 4096, 3, .{ .TYPE = .PRIVATE, .ANONYMOUS = true }, -1, 0) catch {};
        const r = a.rawRemap(m[0..4096], al, 4096 * 3, 0) orelse continue;
        if (r != m) moved += 1;
        if (@intFromPtr(r) % (1 << 16) != 0) bad += 1;
    }
    std.debug.print("moved {d} misaligned {d}\n", .{ moved, bad });
}
```

Observed with stock Zig 0.15.2 (`ReleaseSafe`, x86_64-linux, kernel 7.0): `moved 64 misaligned 64`.
Expected: `remap` returns `null`, or a block at a multiple of 65536.

In this repository `PageRemapOld.remap_misaligned` (`tests/roadmap/alloc-translated`) is the
counterexample over the translated 0.14.1 and 0.15.2 code. `PageSpec.remap_spec` proves
`remap` up to `PageAlign.maxAlign`: a page for these versions, every alignment from 0.16.0 on.
