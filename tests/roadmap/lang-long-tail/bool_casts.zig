//! L09: `@bitCast` between `@Vector(n, bool)` and `uN` above 64 lanes (the LLVM backend): lane `i`
//! is bit `i` of the integer at every lane count (`Zig.BitCast.ofBools`/`toBools` from Zig 0.17.1,
//! the bit-packed memory image `Vec.packedEnc` through `Zig.reprCast` up to 0.16.0). Each function
//! builds lanes (or an integer) from two words, casts, and returns a checksum that weighs lane or
//! bit `i` by `(i + 1)^2`, so a lane at another bit changes it. `probe_bool_casts.zig` prints the
//! results natively; `ModelBoolCasts.lean` checks them on the translation of every version, and
//! `ChecksBoolCasts.lean` kernel-checks the 65- and 129-lane ones. The self-hosted x86_64 backend does not compile these casts (0.14.1/0.15.2: encoder
//! errors; 0.16.0/0.17.1: "TODO airAggregateInitBoolVec over 8 bytes"): LLVM only.
const std = @import("std");

fn Bits(comptime n: usize) type {
    return std.math.IntFittingRange(0, (1 << n) - 1);
}

/// Lane `i`: bit `(37 * i) % 64` of `a` (`i / 64` even) or `b` (odd), flipped when `i % 5 == 0`.
fn pattern(comptime n: usize, a: u64, b: u64) [n]bool {
    var lanes: [n]bool = undefined;
    for (&lanes, 0..) |*l, i| {
        const w = if ((i / 64) % 2 == 0) a else b;
        const bit = (w >> @intCast((37 * i) % 64)) & 1 == 1;
        l.* = bit != (i % 5 == 0);
    }
    return lanes;
}

fn weight(i: usize) u64 {
    const k: u64 = i + 1;
    return k *% k;
}

/// The lanes of `pattern` as an integer: the checksum of its set bits.
fn toInt(comptime n: usize, a: u64, b: u64) u64 {
    const v: @Vector(n, bool) = pattern(n, a, b);
    const x: Bits(n) = @bitCast(v);
    var h: u64 = 0;
    for (0..n) |i| {
        if ((x >> @intCast(i)) & 1 == 1) h +%= weight(i);
    }
    return h;
}

/// The integer of `a` and `b` alternating in 64-bit words as lanes: the checksum of the set lanes.
fn fromInt(comptime n: usize, a: u64, b: u64) u64 {
    var x: Bits(n) = 0;
    var k: usize = 0;
    while (k < n) : (k += 64) {
        const w: Bits(n) = if ((k / 64) % 2 == 0) a else b;
        x |= w << @intCast(k);
    }
    const v: @Vector(n, bool) = @bitCast(x);
    // Read through pointers, as `toInt`'s lanes are written: every loop is then a memory loop
    // (`Zig.MemM`) over a lane array in memory, the same shape at every lane count and version.
    var lanes: [n]bool = v;
    var h: u64 = 0;
    for (&lanes, 0..) |*l, i| {
        if (l.*) h +%= weight(i);
    }
    return h;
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
