//! T03: the target's alignment caps. s390x aligns an integer above 64 bits to 8 bytes at every
//! Zig version (x86_64 and mips64 from 0.15: 16; mips64 0.14.1: 8), `f128` and `c_longdouble`
//! to 8 (mips64, x86_64: 16), and from Zig 0.17 a vector of 16 bytes or more to 8 (before: its
//! size). The ABI size of an integer is its byte count rounded up to that alignment, so a `u136`
//! takes 24 bytes there and 32 on x86_64. Each function puts such a value in memory, alone or in
//! an aggregate whose layout the cap moves, and reads it back or reads its bytes, so a wrong
//! offset, size or byte order shows as a wrong value. Exported for s390x-linux, mips64-linux and
//! x86_64-linux at every supported Zig version (exports.json); `test` runs natively (check.sh
//! --native).
const std = @import("std");
const builtin = @import("builtin");
const big = builtin.cpu.arch.endian() == .big;

/// An `auto` struct: `b` at 8 when `u128` aligns to 8, else at 16.
pub const SU = struct { a: u8, b: u128 };
/// An `extern` struct (the C layout): `f` at 8 when `f128` aligns to 8.
pub const SF = extern struct { a: u8, f: f128 };
pub const TU = union(enum) { a: u136, b: u8 };
/// (A backing integer with padding bytes, `u136`, is rejected at big endian from Zig 0.17:
/// `reject.zig`'s `paddedPacked`.)
pub const PS = packed struct(u128) { lo: u64, hi: u64 };
pub const En = enum(u128) { a = 1, b = 1 << 100, _ };
pub const V4 = @Vector(4, u32);
pub const V3 = @Vector(3, u64);
/// A vector field: at 8 when vectors align to 8 (s390x from 0.17), else at 16 or 32.
pub const SV = struct { a: u8, v: V4 };
pub const E = error{Bad};

/// The bytes of a `u128` in memory: big-endian on s390x and mips64.
pub fn u128Bytes(x: u128) [16]u8 {
    var v = x;
    return @as(*const [16]u8, @ptrCast(&v)).*;
}

/// An `i128` from its bytes in memory.
pub fn i128FromBytes(b: [16]u8) i128 {
    var v: i128 = 0;
    @as(*[16]u8, @ptrCast(&v)).* = b;
    return v;
}

/// The value bytes of a `u136` (17 of its 24 or 32), the most significant first at big endian.
/// Zig 0.17 stores it as the whole ABI integer, zero-extended (`Zig.intEncExt`): at big endian
/// the padding comes first. Up to 0.16 the value bytes come first and the padding is undefined.
const valueOff = if (big and builtin.zig_version.minor >= 17) @sizeOf(u136) - 17 else 0;
pub fn u136Bytes(x: u136) [17]u8 {
    var v = x;
    const p: *const [@sizeOf(u136)]u8 = @ptrCast(&v);
    return p[valueOff..][0..17].*;
}

/// The bytes of an `f128`.
pub fn f128Bytes(x: f128) [16]u8 {
    var v = x;
    return @as(*const [16]u8, @ptrCast(&v)).*;
}

/// A `c_longdouble` through memory (`f128` on s390x and mips64, `f80` on x86_64).
pub fn longDouble(x: c_longdouble) c_longdouble {
    var v = x;
    const p: *const c_longdouble = &v;
    return p.*;
}

/// The byte at offset 8 of an `extern` struct `{ u8, f128 }`: the first byte of `f` where
/// `f128` aligns to 8, zeroed padding where it aligns to 16.
pub fn externByte8(f: f128) u8 {
    var s: SF = undefined;
    const bytes: *[@sizeOf(SF)]u8 = @ptrCast(&s);
    @memset(bytes, 0);
    s.f = f;
    return bytes[8];
}

/// Each aggregate below is item 1 of an array in memory, read through a pointer in another
/// function: its stride is the compiler's size, the model's encoding must agree.
pub fn arrayAt(p: *const [3]u136) u136 {
    return p[1];
}

pub fn arrayItem(x: u136) u136 {
    var a = [3]u136{ 1, x, 3 };
    return arrayAt(&a);
}

pub fn structAt(p: *const [2]SU) u128 {
    return p[1].b +% p[1].a;
}

pub fn structField(a: u8, b: u128) u128 {
    var s = [2]SU{ .{ .a = 1, .b = 2 }, .{ .a = a, .b = b } };
    return structAt(&s);
}

pub fn optionalAt(p: *const [2]?u128) u128 {
    return p[1] orelse 7;
}

pub fn optional(x: u128, some: bool) u128 {
    var a = [2]?u128{ 5, if (some) x else null };
    return optionalAt(&a);
}

pub fn errorUnionAt(p: *const [2]E!u128) u128 {
    return p[1] catch 9;
}

pub fn errorUnion(x: u128, ok: bool) u128 {
    var a = [2]E!u128{ 5, if (ok) x else error.Bad };
    return errorUnionAt(&a);
}

/// A tagged union of a `u136` (tag after the payload, size 32 or 48).
pub fn taggedUnionAt(p: *const [2]TU) u136 {
    return switch (p[1]) {
        .a => |v| v,
        .b => |v| v,
    };
}

pub fn taggedUnion(x: u136) u136 {
    var a = [2]TU{ .{ .b = 1 }, .{ .a = x } };
    return taggedUnionAt(&a);
}

/// A packed struct backed by `u128` and an `enum(u128)`.
pub fn packedAt(p: *const [2]PS) u64 {
    return p[1].hi;
}

pub fn packedHi(x: u128) u64 {
    var a = [2]PS{ @bitCast(@as(u128, 1)), @bitCast(x) };
    return packedAt(&a);
}

pub fn enumAt(p: *const [2]En) u128 {
    return @intFromEnum(p[1]);
}

pub fn enumTag(x: u128) u128 {
    var a = [2]En{ .a, @enumFromInt(x) };
    return enumAt(&a);
}

/// A 16-byte and a 32-byte vector, a lane read back, and a vector field of an `auto` struct.
pub fn vectorAt(p: *const [2]V4) u32 {
    return p[1][2];
}

pub fn vectorLane(x: V4) u32 {
    var a = [2]V4{ @splat(0), x };
    return vectorAt(&a);
}

pub fn wideVectorAt(p: *const [2]V3) u64 {
    return p[1][1];
}

pub fn wideVectorLane(x: V3) u64 {
    var a = [2]V3{ @splat(0), x };
    return wideVectorAt(&a);
}

pub fn vectorFieldAt(p: *const [2]SV) u32 {
    return p[1].v[3] +% p[1].a;
}

pub fn vectorField(a: u8, x: V4) u32 {
    var s = [2]SV{ .{ .a = 0, .v = @splat(0) }, .{ .a = a, .v = x } };
    return vectorFieldAt(&s);
}

/// Where integers align to 8 a `u192` fills its 24 bytes, so `[2]u192` and `@Vector(2, u192)`
/// have their items and lanes at the same byte stride, and up to Zig 0.16 `@bitCast` between them
/// reinterprets memory (from 0.17 it is lane by lane). Where `u192` takes 32 bytes the two differ
/// in bit size and the cast does not compile: the function exists where `u192` fills its size
/// (s390x; mips64 at 0.14.1).
const u192Fills = @sizeOf(u192) * 8 == 192;
pub fn u192Lanes(x: u192, y: u192) u192 {
    var a = [2]u192{ x, y };
    _ = &a;
    const v: @Vector(2, u192) = @bitCast(a);
    const b: [2]u192 = @bitCast(v);
    return v[1] -% b[0];
}

const u128v: u128 = 0x0102030405060708090a0b0c0d0e0f10;
const u136v: u136 = 0x11_0102030405060708090a0b0c0d0e0f10;

fn reversed(comptime n: usize, b: [n]u8) [n]u8 {
    var r: [n]u8 = undefined;
    for (0..n) |i| r[i] = b[n - 1 - i];
    return r;
}

test "alignment caps" {
    const le128 = [16]u8{ 0x10, 0x0f, 0x0e, 0x0d, 0x0c, 0x0b, 0x0a, 0x09, 0x08, 0x07, 0x06, 0x05, 0x04, 0x03, 0x02, 0x01 };
    const be128 = reversed(16, le128);
    try std.testing.expectEqual(if (big) be128 else le128, u128Bytes(u128v));
    try std.testing.expectEqual(@as(i128, @bitCast(u128v)), i128FromBytes(if (big) be128 else le128));
    const le136 = le128 ++ [1]u8{0x11};
    try std.testing.expectEqual(if (big) reversed(17, le136) else le136, u136Bytes(u136v));
    // 1.5: sign 0, exponent 0x3fff, fraction 0x8000…
    const be_f128 = [16]u8{ 0x3f, 0xff, 0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 };
    try std.testing.expectEqual(if (big) be_f128 else reversed(16, be_f128), f128Bytes(1.5));
    try std.testing.expectEqual(@as(c_longdouble, -2.5), longDouble(-2.5));
    try std.testing.expectEqual(u128v +% 3, structField(3, u128v));
    try std.testing.expectEqual(@as(u8, if (@alignOf(f128) == 8) (if (big) 0x3f else 0) else 0), externByte8(1.5));
    try std.testing.expectEqual(u136v, arrayItem(u136v));
    try std.testing.expectEqual(u128v, optional(u128v, true));
    try std.testing.expectEqual(@as(u128, 7), optional(u128v, false));
    try std.testing.expectEqual(u128v, errorUnion(u128v, true));
    try std.testing.expectEqual(@as(u128, 9), errorUnion(u128v, false));
    try std.testing.expectEqual(u136v, taggedUnion(u136v));
    try std.testing.expectEqual(@as(u64, 0x0102030405060708), packedHi(u128v));
    try std.testing.expectEqual(u128v, enumTag(u128v));
    try std.testing.expectEqual(@as(u32, 3), vectorLane(.{ 1, 2, 3, 4 }));
    try std.testing.expectEqual(@as(u64, 0x0102030405060708), wideVectorLane(.{ 1, 0x0102030405060708, 3 }));
    try std.testing.expectEqual(@as(u32, 9), vectorField(5, .{ 1, 2, 3, 4 }));
    if (u192Fills) try std.testing.expectEqual(u192y -% u192x, u192Lanes(u192x, u192y));
}

const u192x: u192 = 0x0102030405060708_090a0b0c0d0e0f10_1112131415161718;
const u192y: u192 = 0xa1a2a3a4a5a6a7a8_b1b2b3b4b5b6b7b8_c1c2c3c4c5c6c7c8;

comptime {
    _ = &u128Bytes;
    _ = &i128FromBytes;
    _ = &u136Bytes;
    _ = &f128Bytes;
    _ = &longDouble;
    _ = &externByte8;
    _ = &arrayAt;
    _ = &arrayItem;
    _ = &structAt;
    _ = &structField;
    _ = &optionalAt;
    _ = &optional;
    _ = &errorUnionAt;
    _ = &errorUnion;
    _ = &taggedUnionAt;
    _ = &taggedUnion;
    _ = &packedAt;
    _ = &packedHi;
    _ = &enumAt;
    _ = &enumTag;
    _ = &vectorAt;
    _ = &vectorLane;
    _ = &wideVectorAt;
    _ = &wideVectorLane;
    _ = &vectorFieldAt;
    _ = &vectorField;
    if (u192Fills) _ = &u192Lanes;
}
