//! F02 probe (docs/research/F02.md §Result relation): one binary gives two results for one operand
//! without any constant folding, because LLVM has more than two ways to compute a transcendental
//! call. All operands below are run-time values.
//!
//! * `@exp2(@floatFromInt(n))` becomes `ldexpf(1, n)` in an optimized build; `@exp2(x)` is `exp2f`.
//! * `@sin(x)` next to `@cos(x)` becomes `sincosf` (macOS: `__sincosf_stret` of libSystem) in an
//!   optimized build on aarch64; `@sin(x)` alone is `sinf`.
//! * The same join happens in a Debug build of an aarch64 function that GlobalISel cannot select
//!   (here: it has a `*|`), so Debug code is not one function per operation either.
//!
//! Each line counts the operands on which the two differ (with -lc on Linux). Recorded, all others 0:
//!   aarch64-macos 0.15.2, 0.16.0, 0.17.1 ReleaseSafe: sin 276957, sin-debug 276957
//!   aarch64-macos 0.15.2 Debug: sin-debug 276957; 0.16.0 and 0.17.1 Debug: sin-debug 492
//!   aarch64-linux-gnu and x86_64-linux-gnu 0.14.1 ReleaseSafe: exp2 23 (n=-149: 0x00000001, 0x00000000)
//! Run without a difference: aarch64-linux-gnu, aarch64-linux-musl and x86_64-linux-gnu at every
//! version and in both modes, except the row above. 0.14.1 does not link on the macOS used.
//! A ReleaseSafe build for Linux without -lc does not link: compiler_rt has no `ldexpf`.
const std = @import("std");

noinline fn exp2Int(n: i32) f32 {
    return @exp2(@as(f32, @floatFromInt(n)));
}

noinline fn exp2Float(x: f32) f32 {
    return @exp2(x);
}

noinline fn sinCos(x: f32) [2]f32 {
    return .{ @sin(x), @cos(x) };
}

noinline fn sinCosSat(x: f32, n: *i32) [2]f32 {
    n.* = n.* *| 3;
    const s = @sin(x);
    const c = @cos(x);
    return .{ s, c };
}

noinline fn sinOnly(x: f32) f32 {
    return @sin(x);
}

const Diff = struct {
    n: u32 = 0,
    at: u32 = 0,
    a: u32 = 0,
    b: u32 = 0,

    fn add(d: *Diff, at: u32, a: f32, b: f32) void {
        const x: u32 = @bitCast(a);
        const y: u32 = @bitCast(b);
        if (x == y) return;
        if (d.n == 0) d.* = .{ .at = at, .a = x, .b = y };
        d.n += 1;
    }

    fn print(d: Diff, name: []const u8) void {
        std.debug.print("{s}: {d} differ, first at 0x{x:0>8}: 0x{x:0>8}, 0x{x:0>8}\n", .{ name, d.n, d.at, d.a, d.b });
    }
};

pub fn main() void {
    var exp2: Diff = .{};
    var n: i32 = -160;
    while (n < 130) : (n += 1) exp2.add(@bitCast(n), exp2Int(n), exp2Float(@floatFromInt(n)));
    var sin: Diff = .{};
    var sat: Diff = .{};
    var k: i32 = 1;
    var bits: u32 = 0x3a000000;
    while (bits < 0x46000000) : (bits += 37) {
        const x: f32 = @bitCast(bits);
        sin.add(bits, sinCos(x)[0], sinOnly(x));
        sat.add(bits, sinCosSat(x, &k)[0], sinOnly(x));
    }
    exp2.print("exp2");
    sin.print("sin");
    sat.print("sin-debug");
}
