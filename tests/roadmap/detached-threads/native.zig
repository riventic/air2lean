//! C07: the native side of `detachGlobal` (`README.md`, "Native run"). Prints the result of
//! `detachGlobal(5)`, which the model proves to be 7 on every schedule (`Detached/Global.lean`).
//! The detached worker may still run when `main` returns; the process exit ends it.
const std = @import("std");
const detached = @import("detached.zig");

pub fn main() void {
    std.debug.print("detachGlobal {d}\n", .{detached.detachGlobal(5)});
}
