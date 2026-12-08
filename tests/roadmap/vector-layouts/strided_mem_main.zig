//! The native side of `strided_mem.zig`: prints its functions' results for the inputs that
//! `StridedMem/Checks.lean` checks on the translations (`strided_mem_checks.py`). Built with the
//! self-hosted x86_64 backend (`strided.sh --native`); the output must equal
//! `strided-mem-x86_64-linux.txt`.
const std = @import("std");
const m = @import("strided_mem.zig");

pub fn main() void {
    const p = std.debug.print;
    for ([_][3]u16{ .{ 0, 0, 0 }, .{ 0x1ff, 0x100, 0x0ab }, .{ 0xffff, 0x1234, 0x8001 } }) |t|
        p("u9Image {d} {d} {d} {d}\n", .{ t[0], t[1], t[2], m.u9Image(t[0], t[1], t[2]) });
    for ([_][2]i16{ .{ 0, 0 }, .{ -1, 255 }, .{ -256, 0x7fff } }) |t|
        p("i9Image {d} {d} {d}\n", .{ t[0], t[1], m.i9Image(t[0], t[1]) });
    for ([_][2]i32{ .{ 0, 0 }, .{ -1, 0x7fffff }, .{ -0x800000, 0x12345678 } }) |t|
        p("i24Image {d} {d} {d}\n", .{ t[0], t[1], m.i24Image(t[0], t[1]) });
    for ([_][2]u8{ .{ 0, 0 }, .{ 1, 0xff } }) |t|
        p("u8Pair {d} {d} {d}\n", .{ t[0], t[1], m.u8Pair(t[0], t[1]) });
    for ([_]u32{ 0, 0xdeadbeef }) |a| p("u32Last {d} {d}\n", .{ a, m.u32Last(a) });
    for ([_]f64{ 0.0, 1.5, -3.0e100 }) |x| p("f80Image {d} {d}\n", .{ @as(u64, @bitCast(x)), m.f80Image(x) });
    for ([_]u64{ 0, 0x8000_0000_0000_0001, 0xdead_beef_0123_4567 }) |lo|
        for ([_]u8{ 0, 0x21 }) |hi| p("bool70 {d} {d} {d}\n", .{ lo, hi, m.bool70(lo, hi) });
    for ([_]u64{ 0, 0xffff_ffff_ffff, 0x1234_5678_9abc }) |x| p("u24Load {d} {d}\n", .{ x, m.u24Load(x) });
    for ([_][2]u16{ .{ 0, 0 }, .{ 0x1ff, 0xabcd } }) |t| p("fields {d} {d} {d}\n", .{ t[0], t[1], m.fields(t[0], t[1]) });
}
