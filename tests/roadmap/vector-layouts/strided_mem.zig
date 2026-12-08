//! L09 element-stride vectors in memory, translated: the self-hosted x86_64 backend
//! (`-fno-llvm -target x86_64-linux -mcpu=baseline`) keeps an integer or float lane at its ABI
//! stride and pads the vector to 16 bytes; a `bool` vector is bit-packed
//! (`ZigLean/VecStride.lean`). Each function stores a vector and reads the bytes of its image,
//! or stores bytes and loads them as a vector. The bytes are those of a one-item array or a
//! struct holding the vector (a `@ptrCast` of a vector pointer itself is illegal behaviour in the
//! model), and each vector is coerced from an array and stored whole (a vector initializer stores
//! lane by lane through lane pointers, which are outside the subset at this stride).
//! `strided_mem_main.zig` prints the results natively; `StridedMem/Checks.lean` checks the same
//! results on the translation of every version.

/// Bytes `bytes[0..n]` as a little-endian integer.
fn word(comptime n: usize, bytes: *const [n]u8) u64 {
    var r: u64 = 0;
    inline for (0..n) |k| r |= @as(u64, bytes[k]) << (8 * k);
    return r;
}

/// Three `u9` lanes at a 2-byte stride: bytes 0..5 (a store writes each lane zero-extended).
pub export fn u9Image(a: u16, b: u16, c: u16) u64 {
    const lanes = [3]u9{ @truncate(a), @truncate(b), @truncate(c) };
    const x: @Vector(3, u9) = lanes;
    var v: [1]@Vector(3, u9) = .{x};
    const bytes: *const [16]u8 = @ptrCast(&v);
    return word(6, bytes[0..6]);
}

/// Two `i9` lanes: bytes 0..3 (sign-extended to 16 bits).
pub export fn i9Image(a: i16, b: i16) u32 {
    const lanes = [2]i9{ @truncate(a), @truncate(b) };
    const x: @Vector(2, i9) = lanes;
    var v: [1]@Vector(2, i9) = .{x};
    const bytes: *const [16]u8 = @ptrCast(&v);
    return @truncate(word(4, bytes[0..4]));
}

/// Two `i24` lanes at a 4-byte stride: bytes 0..7 (sign-extended to 32 bits).
pub export fn i24Image(a: i32, b: i32) u64 {
    const lanes = [2]i24{ @truncate(a), @truncate(b) };
    const x: @Vector(2, i24) = lanes;
    var v: [1]@Vector(2, i24) = .{x};
    const bytes: *const [16]u8 = @ptrCast(&v);
    return word(8, bytes[0..8]);
}

/// Two `u8` lanes: a 16-byte vector, lanes at bytes 0 and 1.
pub export fn u8Pair(a: u8, b: u8) u16 {
    const lanes = [2]u8{ a, b };
    const x: @Vector(2, u8) = lanes;
    var v: [1]@Vector(2, u8) = .{x};
    const bytes: *const [16]u8 = @ptrCast(&v);
    return @as(u16, bytes[0]) | @as(u16, bytes[1]) << 8;
}

/// Eight `u32` lanes: 32 bytes at alignment 16, lane 7 at byte 28.
pub export fn u32Last(a: u32) u32 {
    const lanes = [8]u32{ a, a +% 1, a +% 2, a +% 3, a +% 4, a +% 5, a +% 6, a ^ 0xffff_ffff };
    const x: @Vector(8, u32) = lanes;
    var v: [1]@Vector(8, u32) = .{x};
    const bytes: *const [32]u8 = @ptrCast(&v);
    return @truncate(word(4, bytes[28..32]));
}

/// Two `f80` lanes at a 16-byte stride: the significand of lane 1 (bytes 16..23).
pub export fn f80Image(x: f64) u64 {
    const lanes = [2]f80{ 1.0, @floatCast(x) };
    const y: @Vector(2, f80) = lanes;
    var v: [1]@Vector(2, f80) = .{y};
    const bytes: *const [32]u8 = @ptrCast(&v);
    return word(8, bytes[16..24]);
}

/// Seventy `bool` lanes, bit-packed (16 bytes at alignment 16): the bytes of `lo` and the six
/// bits of `hi` loaded as a vector, stored again as a whole, and its bytes 0..7 read, with lanes
/// 64 and 69 of the loaded vector added.
pub export fn bool70(lo: u64, hi: u8) u64 {
    var buf: [16]u8 align(16) = @splat(0);
    inline for (0..8) |k| buf[k] = @truncate(lo >> (8 * k));
    buf[8] = hi & 0x3f;
    const v = @as(*const [1]@Vector(70, bool), @ptrCast(&buf))[0];
    var w: [1]@Vector(70, bool) = .{v};
    const bytes: *const [16]u8 = @ptrCast(&w);
    const lanes: [70]bool = v;
    return word(8, bytes[0..8]) +% (@as(u64, @intFromBool(lanes[64])) << 1 | @intFromBool(lanes[69]));
}

/// Bytes stored, then loaded as three `u24` lanes (the padding byte of each lane is 0).
pub export fn u24Load(x: u64) u32 {
    var buf: [16]u8 align(16) = @splat(0);
    buf[0] = @truncate(x);
    buf[1] = @truncate(x >> 8);
    buf[2] = @truncate(x >> 16);
    buf[4] = @truncate(x >> 24);
    buf[5] = @truncate(x >> 32);
    buf[6] = @truncate(x >> 40);
    buf[8] = 0x5a;
    const w: [3]u24 = @as(*const [1]@Vector(3, u24), @ptrCast(&buf))[0];
    return (w[0] ^ w[1]) +% w[2];
}

const Field = struct { tag: u8, v: @Vector(3, u9) };

/// A vector field of a struct and the second of an array of two vectors (16 bytes each).
pub export fn fields(a: u16, b: u16) u64 {
    const xl = [3]u9{ @truncate(a), @truncate(b), 1 };
    const yl = [2]u24{ a, @as(u24, b) << 8 };
    const x: @Vector(3, u9) = xl;
    const y: @Vector(2, u24) = yl;
    var s: Field = .{ .tag = 7, .v = x };
    var arr: [2]@Vector(2, u24) = .{ @splat(1), y };
    const sb: *const [@sizeOf(Field)]u8 = @ptrCast(&s);
    const ab: *const [32]u8 = @ptrCast(&arr);
    const o = @offsetOf(Field, "v");
    return word(4, sb[o .. o + 4]) | word(4, ab[16..20]) << 32;
}
