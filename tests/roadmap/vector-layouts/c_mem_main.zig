//! The native side of `c_mem.zig`: prints its functions' results for the inputs that
//! `CChecks.lean` checks on the translations (`strided_mem_checks.py c`). Built with the C
//! backend (`strided.sh --native`: `-ofmt=c`, then `zig cc`); the output must equal
//! `c-mem-x86_64-linux.txt`.
const std = @import("std");
const m = @import("c_mem.zig");

pub fn main() void {
    const p = std.debug.print;
    for ([_][2]u8{ .{ 0, 0 }, .{ 1, 0xff }, .{ 0x5a, 0xa5 } }) |t|
        p("u8Pair {d} {d} {d}\n", .{ t[0], t[1], m.u8Pair(t[0], t[1]) });
    for ([_]u32{ 0, 0xdeadbeef }) |a| p("u32Second {d} {d}\n", .{ a, m.u32Second(a) });
    for ([_]f64{ 0.0, 1.5, -3.0e100 }) |x| p("f80Image {d} {d}\n", .{ @as(u64, @bitCast(x)), m.f80Image(x) });
    for ([_]f64{ 0.0, 1.5, -3.0e100 }) |x| p("f64Second {d} {d}\n", .{ @as(u64, @bitCast(x)), m.f64Second(x) });
    for ([_]u8{ 0, 0x15, 0xff }) |a| p("bool5Pair {d} {d}\n", .{ a, m.bool5Pair(a) });
    for ([_]u64{ 0, 0x0100_0001_0001_0100, 0x0101_0101_0101_0101 }) |x| p("boolLoad {d} {d}\n", .{ x, m.boolLoad(x) });
    for ([_]u64{ 0, 0xffff_ffff_ffff, 0x1234_5678_9abc }) |x| p("u16Load {d} {d}\n", .{ x, m.u16Load(x) });
    for ([_][2]u16{ .{ 0, 0 }, .{ 0x1ff, 0xabcd } }) |t| p("fields {d} {d} {d}\n", .{ t[0], t[1], m.fields(t[0], t[1]) });
}
