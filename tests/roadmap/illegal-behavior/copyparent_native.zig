//! Native rows for `parents.zig` and `copylen.zig` (stock Zig, every supported version;
//! x86_64-linux, Debug and ReleaseSafe: `native/copyparent/<version>-<mode>.txt`; `@memmove`:
//! `move_native.zig`). Each unchecked case runs to its end: no safety check catches a field
//! pointer that is not into its parent, or unequal copy lengths with runtime safety off, so a
//! native build returns a value where Zig defines illegal behaviour, and the model must say
//! `.illegal` (the value printed is not defined). Each legal copy (equal lengths, `s[0..2]`)
//! writes `7 9` to bytes 2 and 3 of `7 9 11 13` (2311 as a little-endian `u16`), as the model
//! does. The last row is the safe `@memcpy` of unequal operands: Sema's length check panics.
const std = @import("std");
const parents = @import("parents.zig");
const copylen = @import("copylen.zig");

fn row(name: []const u8, v: u64) void {
    std.debug.print("{s} {d}\n", .{ name, v });
}

var buf = [4]u8{ 7, 9, 11, 13 };

/// `copy(args)` on a fresh `buf` of `7 9 11 13`, then bytes 2 and 3 as a little-endian `u16`.
fn copied(name: []const u8, comptime copy: anytype, args: anytype) void {
    buf = .{ 7, 9, 11, 13 };
    @call(.never_inline, copy, args);
    row(name, std.mem.readInt(u16, buf[2..4], .little));
}

noinline fn safeCopy(d: []u8, s: []const u8) void {
    @memcpy(d, s);
}

pub fn main() void {
    // A lone `u64`: no parent around it.
    var y: u64 = 1;
    row("bareParent", @intFromPtr(parents.bareParent(&y)) -% @intFromPtr(&y));
    row("taggedParent", @intFromPtr(parents.taggedParent(&y)) -% @intFromPtr(&y));
    row("structParent", @intFromPtr(&y) -% @intFromPtr(parents.structParent(&y)));

    // Lengths known at run time only: into `buf[2..]` from `buf[0..]`.
    var one: usize = 1;
    var two: usize = 2;
    var four: usize = 4;
    _ = .{ &one, &two, &four };
    copied("copySlices-unequal", copylen.copySlices, .{ buf[2..4], buf[0..one] });
    copied("copySlices", copylen.copySlices, .{ buf[2..4], buf[0..two] });
    copied("copyToArray-unequal", copylen.copyToArray, .{ buf[2..4], buf[0..one] });
    copied("copyToArray", copylen.copyToArray, .{ buf[2..4], buf[0..two] });
    copied("copyFromArray-unequal", copylen.copyFromArray, .{ buf[2 .. 2 + one], buf[0..2] });
    copied("copyFromArray", copylen.copyFromArray, .{ buf[2 .. 2 + two], buf[0..2] });
    copied("copyPrefix", copylen.copyPrefix, .{ buf[2..4], buf[0..four] });
    copied("copyToMany", copylen.copyToMany, .{ @as([*]u8, buf[2..4]), buf[0..two] });
    // Runtime safety on: Sema's length check panics (the process ends here).
    copied("safeCopy", safeCopy, .{ buf[2..4], buf[0..one] });
}
