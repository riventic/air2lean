//! L09 lane pointers at the element stride, translated: the self-hosted x86_64 backend
//! (`-fno-llvm -target x86_64-linux -mcpu=baseline`) keeps lane `i` of an integer or float
//! vector at byte `i * @sizeOf(T)` and a `bool` lane at bit `i` (`ZigLean/VecStride.lean`). A
//! lane pointer `&v[i]` is the vector's address with the lane in its type; a load or store
//! through it reads or writes the lane's cell. Each function initializes a vector lane by lane
//! (`v[0] = .{ ... }`: Sema stores each lane through its lane pointer), stores a lane through a
//! lane pointer passed to a function, loads one back the same way and returns the loaded lane
//! with defined bytes of the vector's image. `strided_lanes_main.zig` prints the results
//! natively; `StridedLanesChecks.lean` checks the same results on the translation of every
//! version.

/// Bytes `bytes[0..n]` as a little-endian integer.
fn word(comptime n: usize, bytes: *const [n]u8) u64 {
    var r: u64 = 0;
    inline for (0..n) |k| r |= @as(u64, bytes[k]) << (8 * k);
    return r;
}

/// A store through a lane pointer it is passed.
noinline fn put(p: anytype, x: anytype) void {
    p.* = x;
}

/// A load through a lane pointer it is passed.
noinline fn get(p: anytype) @TypeOf(p.*) {
    return p.*;
}

/// Three `u9` lanes at a 2-byte stride: lane 1 stored, lane 2 loaded; bytes 0..5 and the lane.
pub export fn u9Lanes(a: u16, b: u16, c: u16) u64 {
    var v: [1]@Vector(3, u9) = undefined;
    v[0] = .{ @truncate(a), @truncate(b), 0x1a5 };
    put(&v[0][1], @as(u9, @truncate(c)));
    const bytes: *const [16]u8 = @ptrCast(&v);
    return word(6, bytes[0..6]) | @as(u64, get(&v[0][2])) << 48;
}

/// Three `i9` lanes, each stored sign-extended to 16 bits: lane 2 stored, lane 0 loaded.
pub export fn i9Lanes(a: i16, b: i16) u64 {
    var v: [1]@Vector(3, i9) = undefined;
    v[0] = .{ @truncate(a), -3, 100 };
    put(&v[0][2], @as(i9, @truncate(b)));
    const bytes: *const [16]u8 = @ptrCast(&v);
    return word(6, bytes[0..6]) ^ @as(u64, @as(u16, @bitCast(@as(i16, get(&v[0][0]))))) << 48;
}

/// Two `i24` lanes at a 4-byte stride (sign-extended): lane 1 stored, lane 1 loaded.
pub export fn i24Lanes(a: i32, b: i32) u64 {
    var v: [1]@Vector(2, i24) = undefined;
    v[0] = .{ @truncate(a), 0x12345 };
    put(&v[0][1], @as(i24, @truncate(b)));
    const bytes: *const [16]u8 = @ptrCast(&v);
    return word(8, bytes[0..8]) +% @as(u64, @as(u32, @bitCast(@as(i32, get(&v[0][1])))));
}

/// Three `u24` lanes, zero-extended: lane 0 stored, lane 2 loaded, and the address of lane 2's
/// pointer relative to lane 0's (0: a lane pointer is the vector's address).
pub export fn u24Lanes(a: u32, b: u32) u64 {
    var v: [1]@Vector(3, u24) = undefined;
    v[0] = .{ 1, 2, @truncate(b) };
    put(&v[0][0], @as(u24, @truncate(a)));
    const bytes: *const [16]u8 = @ptrCast(&v);
    const off: u64 = @intFromPtr(&v[0][2]) -% @intFromPtr(&v[0][0]);
    return word(8, bytes[0..8]) ^ @as(u64, get(&v[0][2])) << 32 ^ off << 60;
}

/// Nine `u1` lanes, one byte each: lane 8 stored, lane 8 loaded.
pub export fn u1Lanes(a: u8, b: u8) u64 {
    var v: [1]@Vector(9, u1) = undefined;
    v[0] = .{ @truncate(a), 0, 1, 0, 1, 0, 1, 0, 0 };
    put(&v[0][8], @as(u1, @truncate(b)));
    const bytes: *const [16]u8 = @ptrCast(&v);
    return word(8, bytes[0..8]) ^ @as(u64, bytes[8]) << 56 ^ @as(u64, get(&v[0][8])) << 48;
}

/// Five `u8` lanes (a lane pointer type in Zig 0.17.1, a plain `*u8` before): lane 3 stored.
pub export fn u8Lanes(a: u8, b: u8) u64 {
    var v: [1]@Vector(5, u8) = undefined;
    v[0] = .{ a, a +% 1, a +% 2, a +% 3, a +% 4 };
    put(&v[0][3], b);
    const bytes: *const [16]u8 = @ptrCast(&v);
    return word(5, bytes[0..5]) | @as(u64, get(&v[0][4])) << 40;
}

/// Three `i16` lanes: lane 1 stored, lane 1 loaded.
pub export fn i16Lanes(a: i16, b: i16) u64 {
    var v: [1]@Vector(3, i16) = undefined;
    v[0] = .{ a, 7, -7 };
    put(&v[0][1], b);
    const bytes: *const [16]u8 = @ptrCast(&v);
    return word(6, bytes[0..6]) ^ @as(u64, @as(u16, @bitCast(get(&v[0][1])))) << 48;
}

/// Eight `u32` lanes (32 bytes): lane 7 stored at byte 28, lane 6 loaded.
pub export fn u32Lanes(a: u32, b: u32) u64 {
    var v: [1]@Vector(8, u32) = undefined;
    v[0] = .{ a, 1, 2, 3, 4, 5, a ^ 0xffff, 7 };
    put(&v[0][7], b);
    const bytes: *const [32]u8 = @ptrCast(&v);
    return word(4, bytes[28..32]) | @as(u64, get(&v[0][6])) << 32;
}

/// Three `u64` lanes: lane 2 stored at byte 16, lane 2 loaded plus lane 0.
pub export fn u64Lanes(a: u64, b: u64) u64 {
    var v: [1]@Vector(3, u64) = undefined;
    v[0] = .{ a, 0x55, 0x66 };
    put(&v[0][2], b);
    const bytes: *const [32]u8 = @ptrCast(&v);
    return word(8, bytes[16..24]) ^ (get(&v[0][2]) +% get(&v[0][0]));
}

/// Two `u65` lanes at a 16-byte stride (zero-extended to 128 bits): lane 1 stored with bit 64
/// set, lane 1 loaded; bytes 16..23 and the lane's bit 64 and its extension byte 24.
pub export fn u65Lanes(a: u64, b: u64) u64 {
    var v: [1]@Vector(2, u65) = undefined;
    v[0] = .{ a, 3 };
    put(&v[0][1], @as(u65, b) | 1 << 64);
    const bytes: *const [32]u8 = @ptrCast(&v);
    const lane = get(&v[0][1]);
    return word(8, bytes[16..24]) ^ @as(u64, bytes[24]) << 56 ^ @as(u64, @truncate(lane >> 1));
}

/// Two `u128` lanes: lane 1 stored, lane 1 loaded; its high and low halves.
pub export fn u128Lanes(a: u64, b: u64) u64 {
    var v: [1]@Vector(2, u128) = undefined;
    v[0] = .{ a, 9 };
    put(&v[0][1], @as(u128, b) << 64 | a);
    const bytes: *const [32]u8 = @ptrCast(&v);
    const lane = get(&v[0][1]);
    return word(8, bytes[24..32]) ^ @as(u64, @truncate(lane)) ^ @as(u64, @truncate(lane >> 64)) << 1;
}

/// Three `f16` lanes: lane 1 stored, lane 2 loaded (bits).
pub export fn f16Lanes(a: u16, b: u16) u64 {
    var v: [1]@Vector(3, f16) = undefined;
    v[0] = .{ @bitCast(a), 1.0, -2.0 };
    put(&v[0][1], @as(f16, @bitCast(b)));
    const bytes: *const [16]u8 = @ptrCast(&v);
    return word(6, bytes[0..6]) | @as(u64, @as(u16, @bitCast(get(&v[0][2])))) << 48;
}

/// Three `f32` lanes: lane 2 stored, lane 2 loaded (bits).
pub export fn f32Lanes(a: u32, b: u32) u64 {
    var v: [1]@Vector(3, f32) = undefined;
    v[0] = .{ @bitCast(a), 1.5, 0.25 };
    put(&v[0][2], @as(f32, @bitCast(b)));
    const bytes: *const [16]u8 = @ptrCast(&v);
    return word(4, bytes[8..12]) | @as(u64, @as(u32, @bitCast(get(&v[0][0])))) << 32;
}

/// Two `f64` lanes: lane 1 stored, lane 1 loaded (bits).
pub export fn f64Lanes(a: u64, b: u64) u64 {
    var v: [1]@Vector(2, f64) = undefined;
    v[0] = .{ @bitCast(a), 2.0 };
    put(&v[0][1], @as(f64, @bitCast(b)));
    const bytes: *const [16]u8 = @ptrCast(&v);
    return word(8, bytes[8..16]) ^ bits64(get(&v[0][0]));
}

/// An `f64`'s bits, as a function result (the translation of `x ^ @bitCast(f)` in one
/// expression does not elaborate: its operands' types `BitVec 64` and `BitVec f64.width` differ
/// to instance search).
noinline fn bits64(x: f64) u64 {
    return @bitCast(x);
}

/// Two `f80` lanes at a 16-byte stride: lane 1 stored, lane 1 loaded; the significand of lane 1
/// (bytes 16..23) and the loaded lane's sign and exponent.
pub export fn f80Lanes(x: f64, y: f64) u64 {
    var v: [1]@Vector(2, f80) = undefined;
    v[0] = .{ @floatCast(x), 1.0 };
    put(&v[0][1], @as(f80, @floatCast(y)));
    const bytes: *const [32]u8 = @ptrCast(&v);
    const lane: u80 = @bitCast(get(&v[0][1]));
    return word(8, bytes[16..24]) ^ @as(u64, @as(u16, @truncate(lane >> 64))) << 48;
}

/// Two `f128` lanes: lane 0 stored, lane 0 loaded; the high eight bytes of lane 0.
pub export fn f128Lanes(x: f64, y: f64) u64 {
    var v: [1]@Vector(2, f128) = undefined;
    v[0] = .{ @floatCast(x), -1.0 };
    put(&v[0][0], @as(f128, @floatCast(y)));
    const bytes: *const [32]u8 = @ptrCast(&v);
    const lane: u128 = @bitCast(get(&v[0][0]));
    return word(8, bytes[8..16]) ^ @as(u64, @truncate(lane >> 64)) << 1;
}

/// The lanes of a `bool` vector as the bits of an integer, each read through its lane pointer
/// (the bits of a `bool` vector's last byte past its lanes are undefined: no byte read).
fn laneBits(comptime n: usize, v: *const @Vector(n, bool)) u64 {
    var r: u64 = 0;
    inline for (0..n) |k| r |= @as(u64, @intFromBool(get(&v[k]))) << k;
    return r;
}

/// Five `bool` lanes, bit-packed in one byte: lane 3 stored, lane 3 loaded; the five lanes.
pub export fn bool5Lanes(a: bool, b: bool) u64 {
    var v: [1]@Vector(5, bool) = undefined;
    v[0] = .{ a, true, false, true, false };
    put(&v[0][3], b);
    return laneBits(5, &v[0]) | @as(u64, @intFromBool(get(&v[0][3]))) << 8;
}

/// Seventeen `bool` lanes (four bytes): lane 16 stored, lane 16 and lane 0 loaded; the bytes of
/// lanes 0..15 and the seventeen lanes.
pub export fn bool17Lanes(a: bool, b: bool) u64 {
    var v: [1]@Vector(17, bool) = undefined;
    v[0] = .{ a, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false };
    put(&v[0][16], b);
    const bytes: *const [4]u8 = @ptrCast(&v);
    return word(2, bytes[0..2]) | laneBits(17, &v[0]) << 16 |
        @as(u64, @intFromBool(get(&v[0][16]))) << 40 | @as(u64, @intFromBool(get(&v[0][0]))) << 41;
}

/// Forty `bool` lanes (eight bytes), each stored through its lane pointer: lane 33 stored and
/// loaded; the forty lane bits.
pub export fn bool40Lanes(a: u64, b: bool) u64 {
    var v: [1]@Vector(40, bool) = undefined;
    v[0] = @splat(false);
    inline for (0..40) |k| v[0][k] = (a >> k) & 1 == 1;
    put(&v[0][33], b);
    const bytes: *const [8]u8 = @ptrCast(&v);
    return word(5, bytes[0..5]) | @as(u64, @intFromBool(get(&v[0][33]))) << 40;
}

var global: [1]@Vector(3, u24) = .{.{ 0x111111, 0x222222, 0x333333 }};
/// A comptime lane pointer into a global vector: a constant, the vector's address.
const global_lane = &global[0][2];

/// Lane 2 of a global vector stored and loaded through a constant lane pointer; lanes 1 and 2.
pub export fn globalLane(a: u32) u64 {
    put(global_lane, @as(u24, @truncate(a)));
    const bytes: *const [16]u8 = @ptrCast(&global);
    return word(8, bytes[4..12]) ^ @as(u64, get(global_lane)) << 40;
}
