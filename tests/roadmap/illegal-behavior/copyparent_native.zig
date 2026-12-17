//! Native rows for `parents.zig`, `copylen.zig` and `movelen.zig` (stock Zig 0.15.2 or later,
//! Debug and ReleaseSafe; `native/copyparent.txt`). Each unchecked case runs to its end: no
//! safety check catches a field pointer that is not into its parent, or unequal copy lengths
//! with runtime safety off, so a native build returns a value where Zig defines illegal
//! behaviour, and the model must say `.illegal`. The last row is the safe `@memmove` of the
//! same operands: Sema's length check panics.
const std = @import("std");
const parents = @import("parents.zig");
const copylen = @import("copylen.zig");
const movelen = @import("movelen.zig");

fn row(name: []const u8, v: u64) void {
    std.debug.print("{s} {d}\n", .{ name, v });
}

noinline fn safeMove(d: []u8, s: []const u8) void {
    @memmove(d, s);
}

pub fn main() void {
    // A lone `u32`/`u64`: no parent around it.
    var x: u32 = 1;
    var y: u64 = 1;
    row("bareParent", @intFromPtr(parents.bareParent(&x)) -% @intFromPtr(&x));
    row("taggedParent", @intFromPtr(parents.taggedParent(&x)) -% @intFromPtr(&x));
    row("tupleParent", @intFromPtr(&y) -% @intFromPtr(parents.tupleParent(&y)));
    row("structParent", @intFromPtr(&y) -% @intFromPtr(parents.structParent(&y)));

    // Two bytes into a destination of two from a source of one, inside one buffer of four.
    var buf = [4]u8{ 7, 9, 0, 0 };
    var len: usize = 1;
    _ = &len;
    copylen.copyToArray(buf[2..4], buf[0..len]);
    row("copyToArray", std.mem.readInt(u16, buf[2..4], .little));
    buf = .{ 7, 9, 0, 0 };
    movelen.moveSlices(buf[2..4], buf[0..len]);
    row("moveSlices", std.mem.readInt(u16, buf[2..4], .little));
    buf = .{ 7, 9, 0, 0 };
    movelen.moveToArray(buf[2..4], buf[0..len]);
    row("moveToArray", std.mem.readInt(u16, buf[2..4], .little));
    buf = .{ 7, 9, 0, 0 };
    safeMove(buf[2..4], buf[0..len]);
    row("safeMove", std.mem.readInt(u16, buf[2..4], .little));
}
