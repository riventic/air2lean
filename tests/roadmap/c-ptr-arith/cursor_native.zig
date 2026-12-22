//! Native reference for `CPtrArith/Eval.lean`: `cursor.c`'s `entry` through `zig translate-c`
//! (`cursor.zig`), and the same C function compiled by `zig cc` (`-lc`-free object `cursor.o`,
//! linked by check.sh as `entry_c`).
const std = @import("std");
const p = @import("cursor.zig");

extern fn entry_c(a: c_uint, b: c_uint) c_uint;

pub fn main() void {
    const cases = [_][2]c_uint{ .{ 0, 0 }, .{ 1, 2 }, .{ 57, 3 }, .{ 4294967295, 7 }, .{ 305419896, 2863311530 } };
    for (cases) |c| std.debug.print("entry {d} {d} {d} {d}\n", .{ c[0], c[1], p.entry(c[0], c[1]), entry_c(c[0], c[1]) });
}
