//! Native reference for `Eval.lean`: every root of `signed.zig` at each place `k` and count `d` whose
//! result lies in the array (for `step` also one past its end), one line per root. Leaving the array
//! is illegal behaviour that nothing checks, so those cases have no native row.
const std = @import("std");
const c = @import("signed.zig");

const Row = struct { name: []const u8, f: *const fn (usize, isize) u32, end: isize };
const rows = [_]Row{
    .{ .name = "read8", .f = c.read8, .end = 7 },     .{ .name = "read16", .f = c.read16, .end = 7 },
    .{ .name = "read32", .f = c.read32, .end = 7 },   .{ .name = "read64", .f = c.read64, .end = 7 },
    .{ .name = "read96", .f = c.read96, .end = 7 },   .{ .name = "read128", .f = c.read128, .end = 7 },
    .{ .name = "write8", .f = c.write8, .end = 7 },   .{ .name = "write16", .f = c.write16, .end = 7 },
    .{ .name = "write32", .f = c.write32, .end = 7 }, .{ .name = "write64", .f = c.write64, .end = 7 },
    .{ .name = "write96", .f = c.write96, .end = 7 }, .{ .name = "write128", .f = c.write128, .end = 7 },
    .{ .name = "step8", .f = c.step8, .end = 8 },     .{ .name = "step16", .f = c.step16, .end = 8 },
    .{ .name = "step32", .f = c.step32, .end = 8 },   .{ .name = "step64", .f = c.step64, .end = 8 },
    .{ .name = "step96", .f = c.step96, .end = 8 },   .{ .name = "step128", .f = c.step128, .end = 8 },
};

const Fixed = struct { name: []const u8, f: *const fn (usize) u32 };
const fixed = [_]Fixed{
    .{ .name = "fixed8", .f = c.fixed8 },
    .{ .name = "fixed32", .f = c.fixed32 },
    .{ .name = "fixed96", .f = c.fixed96 },
};

pub fn main() void {
    const print = std.debug.print;
    for (rows) |r| {
        print("{s}:", .{r.name});
        for ([_]usize{ 0, 3, 7 }) |k| {
            var place: isize = 0;
            while (place <= r.end) : (place += 1) print(" {d}", .{r.f(k, place - @as(isize, @intCast(k)))});
        }
        print("\n", .{});
    }
    for (fixed) |r| {
        print("{s}:", .{r.name});
        for (1..7) |k| print(" {d}", .{r.f(k)});
        print("\n", .{});
    }
    print("many32: {d} {d}\n", .{ c.many32(2, 0), c.many32(2, 5) });
}
