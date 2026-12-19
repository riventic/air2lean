//! L09 vectors in memory with the C backend (`-ofmt=c -target x86_64-linux`), translated: every
//! vector is the array `[n]T` (`Zig.VecStride.array`): a lane at its ABI stride, the lane's
//! alignment, no padding after the lanes, and a `bool` lane in a byte of its own (0 or 1). Each
//! function stores a vector and reads the bytes of its image, or stores bytes and loads them as a
//! vector. The bytes are those of an array or a struct holding the vector (a `@ptrCast` of a
//! vector pointer itself is illegal behaviour in the model), and each vector is coerced from an
//! array and stored whole (a lane pointer of this backend is outside the subset). Integer lanes
//! fill their ABI size: one with padding bits (`u9`) is rejected for this backend. `c_mem_main.zig`
//! prints the results natively; `CChecks.lean` checks the same results on the translation of
//! every version.

/// Bytes `bytes[0..n]` as a little-endian integer.
fn word(comptime n: usize, bytes: *const [n]u8) u64 {
    var r: u64 = 0;
    inline for (0..n) |k| r |= @as(u64, bytes[k]) << (8 * k);
    return r;
}

/// Two vectors of three `u8` lanes: 3 bytes each, the second at byte 3 (LLVM: 4).
pub export fn u8Pair(a: u8, b: u8) u64 {
    const x: @Vector(3, u8) = [3]u8{ a, b, a ^ b };
    const y: @Vector(3, u8) = [3]u8{ b, 1, a };
    var v: [2]@Vector(3, u8) = .{ x, y };
    const bytes: *const [6]u8 = @ptrCast(&v);
    return word(6, bytes);
}

/// Two vectors of three `u32` lanes: 12 bytes at alignment 4, the second at byte 12 (LLVM and the
/// self-hosted x86_64 backend: 16); its lanes 1 and 2.
pub export fn u32Second(a: u32) u64 {
    const x: @Vector(3, u32) = [3]u32{ a, a +% 1, a +% 2 };
    const y: @Vector(3, u32) = [3]u32{ a ^ 0xffff_ffff, a >> 3, 7 };
    var v: [2]@Vector(3, u32) = .{ x, y };
    const bytes: *const [24]u8 = @ptrCast(&v);
    return word(8, bytes[16..24]);
}

/// Two `f80` lanes at a 16-byte stride: the significand of lane 1 (bytes 16..23).
pub export fn f80Image(x: f64) u64 {
    const lanes = [2]f80{ 1.0, @floatCast(x) };
    const y: @Vector(2, f80) = lanes;
    var v: [1]@Vector(2, f80) = .{y};
    const bytes: *const [32]u8 = @ptrCast(&v);
    return word(8, bytes[16..24]);
}

/// Three `f64` lanes, two vectors: the second's lane 0 at byte 24 (LLVM: 32).
pub export fn f64Second(x: f64) u64 {
    const a: @Vector(3, f64) = [3]f64{ 1.0, x, -x };
    const b: @Vector(3, f64) = [3]f64{ x * 2.0, 0.5, x };
    var v: [2]@Vector(3, f64) = .{ a, b };
    const bytes: *const [48]u8 = @ptrCast(&v);
    return word(8, bytes[24..32]);
}

/// Five `bool` lanes from the low bits of `a`, then their negation: two vectors of five bytes,
/// each 0 or 1; bytes 2..9.
pub export fn bool5Pair(a: u8) u64 {
    var lanes: [5]bool = undefined;
    var negated: [5]bool = undefined;
    inline for (0..5) |i| {
        lanes[i] = (a >> i) & 1 == 1;
        negated[i] = !lanes[i];
    }
    const x: @Vector(5, bool) = lanes;
    const y: @Vector(5, bool) = negated;
    var v: [2]@Vector(5, bool) = .{ x, y };
    const bytes: *const [10]u8 = @ptrCast(&v);
    return word(8, bytes[2..10]);
}

/// Bytes stored (lane `i` the bit `8 * i` of `x`), then loaded as eight `bool` lanes: the lanes
/// as the bits of the result.
pub export fn boolLoad(x: u64) u8 {
    var buf: [8]u8 = undefined;
    inline for (0..8) |k| buf[k] = @truncate((x >> (8 * k)) & 1);
    const v = @as(*const [1]@Vector(8, bool), @ptrCast(&buf))[0];
    const lanes: [8]bool = v;
    var r: u8 = 0;
    inline for (0..8) |i| r |= @as(u8, @intFromBool(lanes[i])) << i;
    return r;
}

/// Bytes stored, then loaded as three `u16` lanes at a 2-byte stride.
pub export fn u16Load(x: u64) u16 {
    var buf: [6]u8 align(2) = undefined;
    inline for (0..6) |k| buf[k] = @truncate(x >> (8 * k));
    const w: [3]u16 = @as(*const [1]@Vector(3, u16), @ptrCast(&buf))[0];
    return (w[0] ^ w[1]) +% w[2];
}

const Field = struct { tag: u8, v: @Vector(3, u16) };

/// A vector field of a struct (6 bytes at alignment 2; LLVM: 8 and 8): its first 4 bytes, its
/// offset and the struct's size.
pub export fn fields(a: u16, b: u16) u64 {
    const x: @Vector(3, u16) = [3]u16{ a, b, 1 };
    var s: Field = .{ .tag = 7, .v = x };
    const sb: *const [@sizeOf(Field)]u8 = @ptrCast(&s);
    const o = @offsetOf(Field, "v");
    return word(4, sb[o .. o + 4]) | @as(u64, o) << 32 | @as(u64, @sizeOf(Field)) << 40;
}
