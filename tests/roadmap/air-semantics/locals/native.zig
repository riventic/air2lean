//! The results of locals.zig on the machine, one line `function arguments -> result` per call (rows.txt): the interpreter
//! gives the same ones (`conformance.py --targets`).
const std = @import("std");
const locals = @import("locals.zig");

const words = [_]u32{ 0, 1, 9, 0x8000_0001, 0xffff_ffff };

fn row(comptime name: []const u8, args: anytype) void {
    const f = @field(locals, name);
    const result = @call(.never_inline, f, args);
    std.debug.print("{s}", .{name});
    inline for (args) |a| std.debug.print(" {d}", .{int(a)});
    std.debug.print(" -> {d}\n", .{int(result)});
}
fn int(x: anytype) if (@TypeOf(x) == bool) u1 else @TypeOf(x) {
    return if (@TypeOf(x) == bool) @intFromBool(x) else x;
}

pub fn main() void {
    for (words) |x| {
        for (words) |y| {
            row("constWhole", .{ x, y });
            row("constField", .{ x, @as(u16, @truncate(y)) });
            row("constPart", .{ @as(u16, @truncate(x)), @as(u16, @truncate(y)) });
            row("constThenWrite", .{ x, y });
            row("constWritten", .{ x, y });
            row("packedSet", .{ x, @as(u12, @truncate(y)) });
            row("packedConst", .{ @as(u12, @truncate(x)), @as(i16, @bitCast(@as(u16, @truncate(y)))) });
            row("packedNested", .{ @as(u64, x) << 32 | y, @as(u12, @truncate(x)), @as(u27, @truncate(y)) });
            row("packedOdd", .{ @as(u24, @truncate(x)), @as(u9, @truncate(y)) });
        }
        row("constOptional", .{ x, true });
        row("constOptional", .{ x, false });
        row("constPassed", .{x});
    }
    for ([_]u8{ 0, 3, 8 }) |n| {
        row("lenCase", .{ n, false });
        row("lenCase", .{ n, true });
    }
}
