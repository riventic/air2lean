//! Native rows of `sentinels.zig` (`native/sentinels.txt`): each function at every index up to
//! and including its sentinel, as `name a i value` on stderr. `check.sh` reruns it with a stock
//! Zig of any supported version (`AIR2LEAN_ZIG`) and compares with the file; `SentinelCases.lean`
//! checks each version's translation against the same rows.
const std = @import("std");
const s = @import("sentinels");

fn row(name: []const u8, a: anytype, i: usize, v: anytype) void {
    std.debug.print("{s} {any} {d} {any}\n", .{ name, a, i, v });
}

pub fn main() void {
    for ([_]i32{ 5, -9 }) |a| for (0..3) |i| row("int32", a, i, s.int32(a, i));
    for ([_]u8{ 0, 255 }) |a| for (0..4) |i| row("byte", a, i, s.byte(a, i));
    for ([_]i8{ 3, -128 }) |a| for (0..2) |i| row("signedByte", a, i, s.signedByte(a, i));
    for ([_]u48{ 1, 0xFFFF_FFFF_FFFF }) |a| for (0..3) |i| row("wide", a, i, s.wide(a, i));
    for ([_]f64{ 2.0, -0.5 }) |a| for (0..3) |i|
        row("float64", @as(u64, @bitCast(a)), i, @as(u64, @bitCast(s.float64(a, i))));
    for ([_]f32{ 2.0, 1e30 }) |a| for (0..2) |i|
        row("float32", @as(u32, @bitCast(a)), i, @as(u32, @bitCast(s.float32(a, i))));
    for ([_]bool{ false, true }) |a| for (0..3) |i| row("boolean", a, i, s.boolean(a, i));
    for ([_]s.Color{ .red, .green }) |a| for (0..2) |i|
        row("color", @intFromEnum(a), i, @intFromEnum(s.color(a, i)));
    for ([_]i16{ 4, -300 }) |a| for (0..4) |i| row("splat", a, i, s.splat(a, i));
}
