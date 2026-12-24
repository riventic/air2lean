//! The native run of `try_widths.zig` (check.sh --native): exit code 0 when every check holds. Built
//! with libc and without `std`'s start code, which does not compile under a small `--error-limit`.
const std = @import("std");
const widths = @import("try_widths.zig");

pub const panic = std.debug.no_panic;

pub export fn main() c_int {
    widths.check(@sizeOf(anyerror)) catch return 1;
    // The limit of this build is the one that check.sh gave: 1000 (two bytes) or 100000 (four).
    return if (@bitSizeOf(anyerror) == 10 or @bitSizeOf(anyerror) == 17) 0 else 2;
}
