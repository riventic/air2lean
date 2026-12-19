//! Native rows for `movelen.zig` (stock Zig 0.15.2 or later; x86_64-linux, Debug and
//! ReleaseSafe: `native/copyparent/<version>-<mode>.txt`, after `copyparent_native.zig`'s rows).
//! As there: each unequal `@memmove` with runtime safety off returns (the model: `.illegal`),
//! each legal one writes `7 9` to bytes 2 and 3 of `7 9 11 13` (2311), and the last row, the safe
//! `@memmove` of unequal operands, panics.
const std = @import("std");
const movelen = @import("movelen.zig");

fn row(name: []const u8, v: u64) void {
    std.debug.print("{s} {d}\n", .{ name, v });
}

var buf = [4]u8{ 7, 9, 11, 13 };

/// `move(args)` on a fresh `buf` of `7 9 11 13`, then bytes 2 and 3 as a little-endian `u16`.
fn moved(name: []const u8, comptime move: anytype, args: anytype) void {
    buf = .{ 7, 9, 11, 13 };
    @call(.never_inline, move, args);
    row(name, std.mem.readInt(u16, buf[2..4], .little));
}

noinline fn safeMove(d: []u8, s: []const u8) void {
    @memmove(d, s);
}

pub fn main() void {
    var one: usize = 1;
    var two: usize = 2;
    _ = .{ &one, &two };
    moved("moveSlices-unequal", movelen.moveSlices, .{ buf[2..4], buf[0..one] });
    moved("moveSlices", movelen.moveSlices, .{ buf[2..4], buf[0..two] });
    moved("moveToArray-unequal", movelen.moveToArray, .{ buf[2..4], buf[0..one] });
    moved("moveToArray", movelen.moveToArray, .{ buf[2..4], buf[0..two] });
    moved("moveFromArray-unequal", movelen.moveFromArray, .{ buf[2 .. 2 + one], buf[0..2] });
    moved("moveFromArray", movelen.moveFromArray, .{ buf[2 .. 2 + two], buf[0..2] });
    moved("moveToMany", movelen.moveToMany, .{ @as([*]u8, buf[2..4]), buf[0..two] });
    // Runtime safety on: Sema's length check panics (the process ends here).
    moved("safeMove", safeMove, .{ buf[2..4], buf[0..one] });
}
