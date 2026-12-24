//! M02: a growth that the kernel moves although there is room in place. `page_grow(81920, 10, 49152)`
//! cuts a block of twenty pages to one, so the pages behind it are free, then grows it to twelve.
//! Linux grows it in place (`expected-linux.txt`: 13); its interface (`MREMAP_MAYMOVE`) also allows a
//! move, and QEMU's user-mode kernel interface always makes one. moves.sh runs this binary there.
const std = @import("std");
const page = @import("page.zig");

pub fn main() void {
    std.debug.print("page_grow_moves remap ok {d} realloc ok {d}\n", .{ page.page_grow(81920, 10, 49152, 0), page.page_grow(81920, 10, 49152, 1) });
}
