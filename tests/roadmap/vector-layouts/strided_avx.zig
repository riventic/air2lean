//! L09 element-stride vectors whose alignment the CPU sets, translated: with the self-hosted
//! x86_64 backend a vector of more than 16 bytes is 32-byte aligned with AVX and one of more
//! than 32 bytes 64-byte aligned with AVX-512F; a `bool` vector of more than 128 lanes is
//! 32-byte aligned with AVX (AVX2 in Zig 0.14.1) and one of more than 256 lanes 64-byte aligned
//! with AVX-512F (`ZigLean/Vec.lean`'s `x86VecAlign`, `x86BoolVecAlign`). Each function stores
//! an array of two vectors, reads bytes of the second at the vector's size (the alignment
//! rounds it up) and adds that size, so the result depends on the CPU.
//! `strided_avx_main.zig` prints the results natively at each CPU; `StridedAvxChecks.lean`
//! checks the same results on the translation of each CPU's export.

/// Bytes `bytes[0..n]` as a little-endian integer.
fn word(comptime n: usize, bytes: *const [n]u8) u64 {
    var r: u64 = 0;
    inline for (0..n) |k| r |= @as(u64, bytes[k]) << (8 * k);
    return r;
}

/// Two vectors of five `f80` lanes (80 bytes of lanes): the significand of lane 4 of the second
/// plus the vector size (80 at the baseline CPU, 96 with AVX, 128 with AVX-512F).
pub export fn f80x5Second(x: f64) u64 {
    const xl = [5]f80{ 1.0, 2.0, 3.0, 4.0, 5.0 };
    const yl = [5]f80{ -1.0, -2.0, -3.0, -4.0, @floatCast(x) };
    const a: @Vector(5, f80) = xl;
    const b: @Vector(5, f80) = yl;
    var arr: [2]@Vector(5, f80) = .{ a, b };
    const size = @sizeOf(@Vector(5, f80));
    const ab: *const [2 * size]u8 = @ptrCast(&arr);
    return word(8, ab[size + 64 .. size + 72]) +% size;
}

/// Two vectors of five `u64` lanes (40 bytes): lane 3 of the second plus the vector size (48 at
/// the baseline CPU, 64 with AVX).
pub export fn u64x5Second(a: u64) u64 {
    const xl = [5]u64{ 1, 2, 3, 4, 5 };
    const yl = [5]u64{ a, a +% 1, a ^ 0xff, a << 1, a >> 1 };
    const x: @Vector(5, u64) = xl;
    const y: @Vector(5, u64) = yl;
    var arr: [2]@Vector(5, u64) = .{ x, y };
    const size = @sizeOf(@Vector(5, u64));
    const ab: *const [2 * size]u8 = @ptrCast(&arr);
    return word(8, ab[size + 24 .. size + 32]) +% size;
}

/// Two vectors of three hundred `bool` lanes (38 bytes, the last 4 bits padding), the second
/// loaded from bytes whose first eight are `lo`: bytes 0..7 and 32..36 of the second plus the
/// vector size (48 at the baseline CPU and in Zig 0.14.1 without AVX2, 64 with the `bool` rule's
/// AVX or AVX-512F).
pub export fn bool300Second(lo: u64) u64 {
    var buf: [64]u8 align(64) = @splat(0x3c);
    inline for (0..8) |k| buf[k] = @truncate(lo >> (8 * k));
    buf[37] = 0x0f;
    const v = @as(*const [1]@Vector(300, bool), @ptrCast(&buf))[0];
    var arr: [2]@Vector(300, bool) = .{ @splat(true), v };
    const size = @sizeOf(@Vector(300, bool));
    const ab: *const [2 * size]u8 = @ptrCast(&arr);
    return (word(8, ab[size .. size + 8]) ^ word(5, ab[size + 32 .. size + 37])) +% size;
}

/// Two vectors of 520 `bool` lanes (65 bytes), the second loaded from bytes whose first eight
/// are `lo`: bytes 0..7 and 64 of the second plus the vector size (80 at the baseline CPU, 96
/// with the `bool` rule's AVX, 128 with AVX-512F).
pub export fn bool520Second(lo: u64) u64 {
    var buf: [128]u8 align(64) = @splat(0x69);
    inline for (0..8) |k| buf[k] = @truncate(lo >> (8 * k));
    const v = @as(*const [1]@Vector(520, bool), @ptrCast(&buf))[0];
    var arr: [2]@Vector(520, bool) = .{ @splat(false), v };
    const size = @sizeOf(@Vector(520, bool));
    const ab: *const [2 * size]u8 = @ptrCast(&arr);
    return (word(8, ab[size .. size + 8]) ^ @as(u64, ab[size + 64]) << 56) +% size;
}

/// Stores through lane pointers `&v[i]` into two vectors of five `u64` lanes: lane 3 of the
/// second (at byte `size + 24`) and lane 4 of the first, read back as bytes and as lanes, plus the
/// vector size.
pub export fn u64x5Lanes(a: u64) u64 {
    var arr: [2]@Vector(5, u64) = .{ @splat(7), @splat(9) };
    const p = &arr[1][3];
    p.* = a;
    const q = &arr[0][4];
    q.* +%= a;
    const size = @sizeOf(@Vector(5, u64));
    const ab: *const [2 * size]u8 = @ptrCast(&arr);
    return word(8, ab[size + 24 .. size + 32]) +% word(8, ab[32..40]) +% arr[1][3] +% p.* +% size;
}

/// A store through the lane pointer of lane 4 of the second of two vectors of five `f80` lanes:
/// its significand (at byte `size + 64`) plus the vector size.
pub export fn f80x5Lanes(x: f64) u64 {
    var arr: [2]@Vector(5, f80) = .{ @splat(1.0), @splat(2.0) };
    const p = &arr[1][4];
    p.* = x;
    const size = @sizeOf(@Vector(5, f80));
    const ab: *const [2 * size]u8 = @ptrCast(&arr);
    return word(8, ab[size + 64 .. size + 72]) +% size;
}

/// Stores through the lane pointers of lanes 3 and 299 of the second of two vectors of three
/// hundred `bool` lanes (bits of the vector's bytes): bytes 0..7 and 32..36 of the second, lane
/// 299 read back through the vector and its lane pointer, plus the vector size. (Byte 37 holds
/// lanes 296..299 and four padding bits, which the model leaves undefined: it is not read.)
pub export fn bool300Lanes(lo: u64) u64 {
    var arr: [2]@Vector(300, bool) = .{ @splat(false), @splat(true) };
    const p = &arr[1][299];
    p.* = lo & 1 != 0;
    const q = &arr[1][3];
    q.* = lo & 2 != 0;
    const size = @sizeOf(@Vector(300, bool));
    const ab: *const [2 * size]u8 = @ptrCast(&arr);
    return (word(8, ab[size .. size + 8]) ^ word(5, ab[size + 32 .. size + 37]) ^
        @as(u64, @intFromBool(arr[1][299])) << 40 ^ @as(u64, @intFromBool(p.*)) << 41) +% size;
}
