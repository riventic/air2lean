//! The native side of `strided_lanes.zig`: prints its functions' results for the inputs that
//! `StridedLanesChecks.lean` checks on the translations (`strided_mem_checks.py lanes`). Built
//! with the self-hosted x86_64 backend (`strided.sh --native`); the output must equal
//! `strided-lanes-x86_64-linux.txt`.
const std = @import("std");
const m = @import("strided_lanes.zig");

pub fn main() void {
    const p = std.debug.print;
    for ([_][3]u16{ .{ 0, 0, 0 }, .{ 0x1ff, 0x100, 0x0ab }, .{ 0xffff, 0x1234, 0x8001 } }) |t|
        p("u9Lanes {d} {d} {d} {d}\n", .{ t[0], t[1], t[2], m.u9Lanes(t[0], t[1], t[2]) });
    for ([_][2]i16{ .{ 0, 0 }, .{ -1, 255 }, .{ -256, 0x7fff } }) |t|
        p("i9Lanes {d} {d} {d}\n", .{ t[0], t[1], m.i9Lanes(t[0], t[1]) });
    for ([_][2]i32{ .{ 0, 0 }, .{ -1, 0x7fffff }, .{ -0x800000, 0x12345678 } }) |t|
        p("i24Lanes {d} {d} {d}\n", .{ t[0], t[1], m.i24Lanes(t[0], t[1]) });
    for ([_][2]u32{ .{ 0, 0 }, .{ 0xffffff, 0x123456 }, .{ 0xdeadbeef, 0x01020304 } }) |t|
        p("u24Lanes {d} {d} {d}\n", .{ t[0], t[1], m.u24Lanes(t[0], t[1]) });
    for ([_][2]u8{ .{ 0, 0 }, .{ 1, 0xff }, .{ 0xfe, 3 } }) |t|
        p("u1Lanes {d} {d} {d}\n", .{ t[0], t[1], m.u1Lanes(t[0], t[1]) });
    for ([_][2]u8{ .{ 0, 0 }, .{ 0xfd, 0x80 } }) |t|
        p("u8Lanes {d} {d} {d}\n", .{ t[0], t[1], m.u8Lanes(t[0], t[1]) });
    for ([_][2]i16{ .{ 0, 0 }, .{ -1, -300 }, .{ 0x7fff, -0x8000 } }) |t|
        p("i16Lanes {d} {d} {d}\n", .{ t[0], t[1], m.i16Lanes(t[0], t[1]) });
    for ([_][2]u32{ .{ 0, 0 }, .{ 0xdeadbeef, 0x01234567 } }) |t|
        p("u32Lanes {d} {d} {d}\n", .{ t[0], t[1], m.u32Lanes(t[0], t[1]) });
    for ([_][2]u64{ .{ 0, 0 }, .{ 0xdeadbeef01234567, 0xffff_ffff_ffff_ffff } }) |t|
        p("u64Lanes {d} {d} {d}\n", .{ t[0], t[1], m.u64Lanes(t[0], t[1]) });
    for ([_][2]u64{ .{ 0, 0 }, .{ 0xdeadbeef01234567, 0x8000_0000_0000_0001 } }) |t|
        p("u65Lanes {d} {d} {d}\n", .{ t[0], t[1], m.u65Lanes(t[0], t[1]) });
    for ([_][2]u64{ .{ 0, 0 }, .{ 0xdeadbeef01234567, 0x8000_0000_0000_0001 } }) |t|
        p("u128Lanes {d} {d} {d}\n", .{ t[0], t[1], m.u128Lanes(t[0], t[1]) });
    for ([_][2]u16{ .{ 0, 0 }, .{ 0x3c00, 0xb800 }, .{ 0x7c00, 0x0001 } }) |t|
        p("f16Lanes {d} {d} {d}\n", .{ t[0], t[1], m.f16Lanes(t[0], t[1]) });
    for ([_][2]u32{ .{ 0, 0 }, .{ 0x3f800000, 0xbf000000 }, .{ 0x7f800000, 0x00000001 } }) |t|
        p("f32Lanes {d} {d} {d}\n", .{ t[0], t[1], m.f32Lanes(t[0], t[1]) });
    for ([_][2]u64{ .{ 0, 0 }, .{ 0x3ff0000000000000, 0xbfe0000000000000 }, .{ 0x7ff0000000000000, 1 } }) |t|
        p("f64Lanes {d} {d} {d}\n", .{ t[0], t[1], m.f64Lanes(t[0], t[1]) });
    for ([_][2]f64{ .{ 0.0, 0.0 }, .{ 1.5, -0.5 }, .{ -3.0e100, 7.0 } }) |t|
        p("f80Lanes {d} {d} {d}\n", .{ @as(u64, @bitCast(t[0])), @as(u64, @bitCast(t[1])), m.f80Lanes(t[0], t[1]) });
    for ([_][2]f64{ .{ 0.0, 0.0 }, .{ 1.5, -0.5 }, .{ -3.0e100, 7.0 } }) |t|
        p("f128Lanes {d} {d} {d}\n", .{ @as(u64, @bitCast(t[0])), @as(u64, @bitCast(t[1])), m.f128Lanes(t[0], t[1]) });
    for ([_][2]bool{ .{ false, false }, .{ true, true }, .{ true, false } }) |t|
        p("bool5Lanes {d} {d} {d}\n", .{ @intFromBool(t[0]), @intFromBool(t[1]), m.bool5Lanes(t[0], t[1]) });
    for ([_][2]bool{ .{ false, false }, .{ true, true }, .{ false, true } }) |t|
        p("bool17Lanes {d} {d} {d}\n", .{ @intFromBool(t[0]), @intFromBool(t[1]), m.bool17Lanes(t[0], t[1]) });
    for ([_]u64{ 0, 0xff_ffff_ffff, 0x12_3456_789a }) |a|
        for ([_]bool{ false, true }) |b|
            p("bool40Lanes {d} {d} {d}\n", .{ a, @intFromBool(b), m.bool40Lanes(a, b) });
    for ([_]u32{ 0, 0xabcdef, 0xffffffff }) |a| p("globalLane {d} {d}\n", .{ a, m.globalLane(a) });
}
