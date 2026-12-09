//! L07 native probe of the panicking cases of `opt_pointers.zig`: one process per case, chosen by
//! the module `opt_case` (`pub const case: u8`, written by `check.sh --native`). Each must stop
//! with Zig's safety panic; `check.sh` prints `<case> panic` for it.
const std = @import("std");
const op = @import("opt_pointers.zig");
const case = @import("opt_case").case;

noinline fn id(comptime T: type, v: T) T {
    return v;
}

pub fn main() void {
    switch (case) {
        // `@ptrFromInt` of a misaligned address to `?*u32`.
        0 => std.mem.doNotOptimizeAway(op.optFromAddr(id(usize, 0x1001))),
        // `@ptrCast` of a null `?*u32` to `*u32`.
        1 => std.mem.doNotOptimizeAway(op.optUnwrap(id(?*u32, null))),
        // `@ptrCast(@alignCast(p))` of a null `?*u8`, and of a misaligned one.
        2 => std.mem.doNotOptimizeAway(op.optAlignUnwrap(id(?*u8, null))),
        3 => std.mem.doNotOptimizeAway(op.optAlignUnwrap(@ptrFromInt(id(usize, 0x1001)))),
        else => unreachable,
    }
}
