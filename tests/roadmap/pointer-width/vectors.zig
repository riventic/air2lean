//! T02: vectors in memory at both pointer widths. Each function stores a vector (in a one-item
//! array, a struct field or an array of two) and reads bytes of its image, or stores bytes and
//! loads them as a vector, or writes a lane through a comptime lane pointer. The LLVM backend lays
//! a vector out the same on wasm32 and on the 64-bit targets (L09's probe under Node's WASI,
//! `tests/roadmap/vector-layouts/README.md`); what changes with the width is the size of
//! `usize`/`isize` lanes and the offsets of a vector next to a pointer-sized field.
//! `vectors_native.zig` prints each case; `PointerWidth/Vectors/*/*/Lines.lean` prints the
//! model's lines.

/// Bytes `bytes[0..n]` as a little-endian integer.
fn word(comptime n: usize, bytes: *const [n]u8) u64 {
    var r: u64 = 0;
    inline for (0..n) |k| r |= @as(u64, bytes[k]) << (8 * k);
    return r;
}

/// Three `usize` lanes: bytes 4..8 are lane 1 on wasm32 and the high half of lane 0 on x86_64.
pub fn usizeLanes(a: usize, b: usize) u64 {
    const x: @Vector(3, usize) = .{ a, b, a ^ b };
    var v: [1]@Vector(3, usize) = .{x};
    const bytes: *const [@sizeOf(@Vector(3, usize))]u8 = @ptrCast(&v);
    return word(4, bytes[4..8]) | @as(u64, @sizeOf(@Vector(3, usize))) << 32;
}

/// `isize` lanes stored, negated through memory: lane 1 of the loaded vector, sign-extended.
pub fn isizeNeg(a: isize, b: isize) i64 {
    var v: [1]@Vector(2, isize) = .{.{ a, b }};
    const w = -%v[0];
    v[0] = w;
    const lanes: [2]isize = v[0];
    return lanes[1];
}

/// Three `u9` lanes, bit-packed: bytes 0..3 of the image (byte 3 holds padding bits, undefined
/// in the model).
pub fn u9Image(a: u16, b: u16, c: u16) u64 {
    const lanes = [3]u9{ @truncate(a), @truncate(b), @truncate(c) };
    const x: @Vector(3, u9) = lanes;
    var v: [1]@Vector(3, u9) = .{x};
    const bytes: *const [@sizeOf(@Vector(3, u9))]u8 = @ptrCast(&v);
    return word(3, bytes[0..3]);
}

/// Bytes stored, then loaded as two bit-packed `u24` lanes (bytes 0..5).
pub fn u24Load(x: u64) u32 {
    var buf: [8]u8 align(8) = @splat(0);
    inline for (0..6) |k| buf[k] = @truncate(x >> (8 * k));
    buf[6] = 0x5a;
    const w: [2]u24 = @as(*const [1]@Vector(2, u24), @ptrCast(&buf))[0];
    return w[0] ^ w[1];
}

/// Sixteen `bool` lanes loaded from two bytes, lane 3 flipped through a lane pointer, stored.
pub fn boolFlip(x: u16) u16 {
    var buf: [2]u8 align(2) = .{ @truncate(x), @truncate(x >> 8) };
    const p: *[1]@Vector(16, bool) = @ptrCast(&buf);
    const lane = &p[0][3];
    lane.* = !lane.*;
    return @as(u16, buf[0]) | @as(u16, buf[1]) << 8;
}

/// A store through a comptime lane pointer into a `u9` vector: bytes 0..3 of the image.
pub fn u9Put(a: u16, b: u16) u64 {
    var v: [1]@Vector(3, u9) = .{@splat(@truncate(a))};
    const lane = &v[0][1];
    lane.* = @truncate(b);
    const bytes: *const [@sizeOf(@Vector(3, u9))]u8 = @ptrCast(&v);
    return word(3, bytes[0..3]);
}

const Tagged = struct { n: usize, v: @Vector(3, u16) };

/// A vector after a `usize` field: its offset is the width's (4 or 8); bytes there and the size.
pub fn afterUsize(n: usize, a: u16) u64 {
    var s: Tagged = .{ .n = n, .v = .{ a, a +% 1, a +% 2 } };
    const bytes: *const [@sizeOf(Tagged)]u8 = @ptrCast(&s);
    const o = @offsetOf(Tagged, "v");
    return word(4, bytes[o..][0..4]) | @as(u64, o) << 32 | @as(u64, @sizeOf(Tagged)) << 40;
}

/// Two `@Vector(3, u8)` in an array: each takes 4 bytes; byte 4 is the second's lane 0.
pub fn u8x3Pair(a: u8, b: u8) u32 {
    var arr: [2]@Vector(3, u8) = .{ @splat(a), .{ b, a, b } };
    const bytes: *const [8]u8 = @ptrCast(&arr);
    return @truncate(word(3, bytes[4..7]));
}

/// Three `f32` lanes: lane 2's bits at byte 8.
pub fn f32Lane(x: f32) u32 {
    var v: [1]@Vector(3, f32) = .{.{ 1.0, -x, x * 2.0 }};
    const bytes: *const [@sizeOf(@Vector(3, f32))]u8 = @ptrCast(&v);
    return @truncate(word(4, bytes[8..12]));
}

comptime {
    _ = &usizeLanes;
    _ = &isizeNeg;
    _ = &u9Image;
    _ = &u24Load;
    _ = &boolFlip;
    _ = &u9Put;
    _ = &afterUsize;
    _ = &u8x3Pair;
    _ = &f32Lane;
}
