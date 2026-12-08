//! The native side of `strided_runtime.zig` (Zig 0.15.2, the self-hosted x86_64 backend): prints
//! its functions' results for the inputs that `StridedRuntimeChecks.lean` checks on the
//! translation (`strided_mem_checks.py runtime`). The output must equal
//! `strided-runtime-x86_64-linux.txt`.
const std = @import("std");
const m = @import("strided_runtime.zig");

pub fn main() void {
    const p = std.debug.print;
    for ([_]usize{ 0, 1, 3 }) |i| for ([_]u16{ 0, 0x1ff, 0xabcd }) |x|
        p("u9At {d} {d} {d}\n", .{ i, x, m.u9At(i, x) });
    for ([_]usize{ 0, 1, 2 }) |i| for ([_]i32{ 0, -1, 0x7fffff }) |x|
        p("i24At {d} {d} {d}\n", .{ i, x, m.i24At(i, x) });
    for ([_]usize{ 0, 1 }) |i| for ([_]f64{ 0.0, -0.5, 3.0e100 }) |x|
        p("f80At {d} {d} {d}\n", .{ i, @as(u64, @bitCast(x)), m.f80At(i, x) });
    for ([_]usize{ 0, 1, 11 }) |i| for ([_]bool{ false, true }) |x|
        p("boolAt {d} {d} {d}\n", .{ i, @intFromBool(x), m.boolAt(i, x) });
}
