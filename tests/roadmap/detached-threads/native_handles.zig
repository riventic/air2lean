//! C07: the native side of `handles.zig` (`README.md`, "Handle moves"). Prints each export's
//! result for `v = 5`: every one joins its worker exactly once and returns `5`.
const std = @import("std");
const handles = @import("handles.zig");

pub fn main() void {
    std.debug.print("joinByArg {d}\n", .{handles.joinByArg(5)});
    std.debug.print("joinByShared {d}\n", .{handles.joinByShared(5)});
    std.debug.print("joinReturned {d}\n", .{handles.joinReturned(5)});
}
