//! Native reference for Eval.lean: `strfns.c`'s `entry` (`strfns.zig`) at the cases of
//! expected.txt, compiled by stock Zig 0.17.1 with `-lc -fcompiler-rt -target x86_64-linux-musl`
//! (Zig's libc and compiler_rt, whose definitions the translation runs) and run on x86_64-linux.
const std = @import("std");
const p = @import("strfns.zig");

pub fn main() void {
    const cases = [_][2]c_uint{ .{ 0, 0 }, .{ 1, 3 }, .{ 2, 7 }, .{ 3, 25 }, .{ 5, 1 }, .{ 11, 0 }, .{ 15, 24 } };
    for (cases) |c| std.debug.print("entry {d} {d} {d}\n", .{ c[0], c[1], p.entry(c[0], c[1]) });
}
