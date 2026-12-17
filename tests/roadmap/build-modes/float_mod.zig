//! T06: float `@mod` natively, on every float width, as a scalar and as vector lanes. Prints one
//! line per case, `<f16|f32|f64|f80|f128> <scalar|vector> <a bits> <b bits> <result bits>` (hex;
//! a NaN result prints `nan`). Built with `-fno-llvm` it shows the self-hosted x86_64 backend's
//! lowering (`Zig.Float.modAddOnceRt`), with `-fllvm` the LLVM one (`Zig.Float.modRt`);
//! float_mod.py compares both with float_mod.expected and renders FloatMod.lean, whose `decide`
//! examples check the model on the same rows (docs/build-modes.md §stage2_x86_64).
const std = @import("std");

fn Bits(comptime T: type) type {
    return switch (T) {
        f16 => u16,
        f32 => u32,
        f64 => u64,
        f80 => u80,
        f128 => u128,
        else => unreachable,
    };
}

/// The inputs, as `(a, b)` pairs of one format: the rounding case (`r + b` rounds to `b`), a
/// negative or infinite divisor, signed zeros, exact remainders and NaN results.
fn cases(comptime T: type) [16][2]T {
    const inf = std.math.inf(T);
    const tiny: T = @bitCast(@as(Bits(T), 1)); // the smallest positive subnormal
    return .{
        .{ -tiny, 1.0 },  .{ tiny, -1.0 },  .{ -5.5, 2.0 }, .{ 5.5, -2.0 },
        .{ -1.0, inf },   .{ 1.0, -inf },   .{ -0.0, 1.0 }, .{ 0.0, -1.0 },
        .{ -3.0, -2.0 },  .{ -4.0, 2.0 },   .{ 4.0, -2.0 }, .{ -7.25, 0.5 },
        .{ 1.0, 0.0 },    .{ inf, 1.0 },    .{ -1e-3, 3.0 }, .{ 2.5, 1.0 },
    };
}

noinline fn modScalar(comptime T: type, a: T, b: T) T {
    return @mod(a, b);
}

noinline fn modVector(comptime T: type, a: @Vector(4, T), b: @Vector(4, T)) @Vector(4, T) {
    return @mod(a, b);
}

fn show(comptime T: type, kind: []const u8, a: T, b: T, r: T) void {
    const B = Bits(T);
    if (std.math.isNan(r)) {
        std.debug.print("{s} {s} {x} {x} nan\n", .{ @typeName(T), kind, @as(B, @bitCast(a)), @as(B, @bitCast(b)) });
    } else {
        std.debug.print("{s} {s} {x} {x} {x}\n", .{ @typeName(T), kind, @as(B, @bitCast(a)), @as(B, @bitCast(b)), @as(B, @bitCast(r)) });
    }
}

fn run(comptime T: type) void {
    // Loaded through volatile pointers: the operands are runtime values, never folded.
    const all = cases(T);
    for (all) |pair| {
        const a = @as(*const volatile T, &pair[0]).*;
        const b = @as(*const volatile T, &pair[1]).*;
        show(T, "scalar", a, b, modScalar(T, a, b));
    }
    var i: usize = 0;
    while (i < all.len) : (i += 4) {
        var va: @Vector(4, T) = undefined;
        var vb: @Vector(4, T) = undefined;
        inline for (0..4) |lane| {
            va[lane] = @as(*const volatile T, &all[i + lane][0]).*;
            vb[lane] = @as(*const volatile T, &all[i + lane][1]).*;
        }
        const vr = modVector(T, va, vb);
        inline for (0..4) |lane| show(T, "vector", va[lane], vb[lane], vr[lane]);
    }
}

pub fn main() void {
    run(f16);
    run(f32);
    run(f64);
    run(f80);
    run(f128);
}
