//! L09: `@bitCast` between `@Vector(n, bool)` and `uN` above 64 lanes (the LLVM backend): lane `i`
//! is bit `i` of the integer at every lane count (`Zig.BitCast.ofBools`/`toBools` from Zig 0.17.1,
//! the bit-packed memory image `Vec.packedEnc` through `Zig.reprCast` up to 0.16.0). Each function
//! builds lanes (or an integer) from two words, casts, and returns a checksum that weighs lane or
//! bit `i` by `(i + 1)^2`, so a lane at another bit changes it. `probe_bool_casts.zig` prints the
//! results natively; `ModelBoolCasts.lean` kernel-checks them on the translation of every version.
//! Lanes are built and summed with vector operations (`@select`, `@reduce`), not loops: the
//! translation has no runtime loop, so `decide +kernel` evaluates it. The self-hosted x86_64
//! backend does not compile these casts (0.14.1/0.15.2: encoder errors; 0.16.0/0.17.1: "TODO
//! airAggregateInitBoolVec over 8 bytes"): LLVM only.
const std = @import("std");

fn Bits(comptime n: usize) type {
    return std.math.IntFittingRange(0, (1 << n) - 1);
}

/// Per-lane constants: the weight `(i + 1)^2`, the bit `(37 * i) % 64` that lane `i` reads, whether
/// it reads `b` (`i / 64` odd), and whether it is flipped (`i % 5 == 0`).
fn Lanes(comptime n: usize) type {
    return struct {
        const weights: @Vector(n, u64) = init(u64, struct {
            fn f(i: usize) u64 {
                return (i + 1) * (i + 1);
            }
        }.f);
        const shifts: @Vector(n, u6) = init(u6, struct {
            fn f(i: usize) u6 {
                return (37 * i) % 64;
            }
        }.f);
        const fromB: @Vector(n, bool) = init(bool, struct {
            fn f(i: usize) bool {
                return (i / 64) % 2 == 1;
            }
        }.f);
        const flips: @Vector(n, bool) = init(bool, struct {
            fn f(i: usize) bool {
                return i % 5 == 0;
            }
        }.f);

        fn init(comptime T: type, comptime f: fn (usize) T) @Vector(n, T) {
            @setEvalBranchQuota(1_000_000);
            var a: [n]T = undefined;
            for (&a, 0..) |*x, i| x.* = f(i);
            return a;
        }
    };
}

/// Lane `i`: bit `(37 * i) % 64` of `a` (`i / 64` even) or `b` (odd), flipped when `i % 5 == 0`.
fn toInt(comptime n: usize, a: u64, b: u64) u64 {
    const L = Lanes(n);
    const words = @select(u64, L.fromB, @as(@Vector(n, u64), @splat(b)), @as(@Vector(n, u64), @splat(a)));
    const one: @Vector(n, u64) = @splat(1);
    const set = (words >> L.shifts) & one == one;
    const v: @Vector(n, bool) = set != L.flips;
    const x: Bits(n) = @bitCast(v);
    // The checksum of `x`'s set bits, a 64-bit word at a time: bit `j` of word `k` is bit `64k + j`.
    var h: u64 = 0;
    inline for (0..(n + 63) / 64) |k| {
        const word: u64 = @truncate(x >> (64 * k));
        const bit = (@as(@Vector(64, u64), @splat(word)) >> std.simd.iota(u6, 64)) & @as(@Vector(64, u64), @splat(1));
        h +%= @reduce(.Add, bit * wordWeights(k));
    }
    return h;
}

/// The weights of bits `64k` to `64k + 63`.
fn wordWeights(comptime k: usize) @Vector(64, u64) {
    var a: [64]u64 = undefined;
    for (&a, 0..) |*x, j| x.* = (64 * k + j + 1) * (64 * k + j + 1);
    return a;
}

/// The integer of `a` and `b` alternating in 64-bit words as lanes: the checksum of the set lanes.
fn fromInt(comptime n: usize, a: u64, b: u64) u64 {
    var x: Bits(n) = 0;
    inline for (0..(n + 63) / 64) |k| {
        const w: Bits(n) = if (k % 2 == 0) a else b;
        x |= w << (64 * k);
    }
    const v: @Vector(n, bool) = @bitCast(x);
    return @reduce(.Add, @select(u64, v, Lanes(n).weights, @as(@Vector(n, u64), @splat(0))));
}

pub export fn toInt65(a: u64, b: u64) u64 {
    return toInt(65, a, b);
}
pub export fn toInt129(a: u64, b: u64) u64 {
    return toInt(129, a, b);
}
pub export fn toInt257(a: u64, b: u64) u64 {
    return toInt(257, a, b);
}
pub export fn fromInt65(a: u64, b: u64) u64 {
    return fromInt(65, a, b);
}
pub export fn fromInt129(a: u64, b: u64) u64 {
    return fromInt(129, a, b);
}
pub export fn fromInt257(a: u64, b: u64) u64 {
    return fromInt(257, a, b);
}
