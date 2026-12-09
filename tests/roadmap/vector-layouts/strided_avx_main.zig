//! The native side of `strided_avx.zig`: prints its functions' results for the inputs that
//! `StridedAvxChecks.lean` checks on the translations (`strided_mem_checks.py avx`). Built with
//! the self-hosted x86_64 backend at each CPU of `strided.sh --native`; the output must equal
//! `strided-avx-x86_64-linux-<cpu>.txt`.
const std = @import("std");
const m = @import("strided_avx.zig");

pub fn main() void {
    const p = std.debug.print;
    for ([_]f64{ 0.0, 1.5, -3.0e100 }) |x| p("f80x5Second {d} {d}\n", .{ @as(u64, @bitCast(x)), m.f80x5Second(x) });
    for ([_]u64{ 0, 0xdead_beef_0123_4567 }) |a| p("u64x5Second {d} {d}\n", .{ a, m.u64x5Second(a) });
    for ([_]u64{ 0, 0xffff_0000_1234_5678 }) |lo| p("bool300Second {d} {d}\n", .{ lo, m.bool300Second(lo) });
    for ([_]u64{ 0, 0x8000_0000_0000_0001 }) |lo| p("bool520Second {d} {d}\n", .{ lo, m.bool520Second(lo) });
    for ([_]u64{ 0, 0xdead_beef_0123_4567 }) |a| p("u64x5Lanes {d} {d}\n", .{ a, m.u64x5Lanes(a) });
    for ([_]f64{ 0.0, -3.0e100 }) |x| p("f80x5Lanes {d} {d}\n", .{ @as(u64, @bitCast(x)), m.f80x5Lanes(x) });
    for ([_]u64{ 0, 1, 2, 3 }) |lo| p("bool300Lanes {d} {d}\n", .{ lo, m.bool300Lanes(lo) });
}
