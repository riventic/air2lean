//! T03: packed unions and packed structs with a float field at both byte orders. A packed
//! union is its backing integer in memory, every field at its low bits; a packed struct with a
//! float field is its backing integer too, with a NaN's bits undetermined. Both are stored at
//! the profile's order. Exported for s390x-linux, mips64-linux and x86_64-linux
//! (exports.json); `test` runs natively (check.sh --native).
const std = @import("std");

pub const Halves = packed struct { lo: u8, hi: u8 };
pub const U = packed union { a: u16, b: i16, h: f16, s: Halves };
pub const N = packed union { a: u12, b: i12 };
pub const S = packed struct { h: f16, x: u8, y: u8 };
pub const SU = packed struct { u: U, z: u8, w: u8 };

/// The memory bytes of a union initialized through its integer field.
pub fn unionBytes(x: u16) [2]u8 {
    var u: U = .{ .a = x };
    const p: *const [2]u8 = @ptrCast(&u);
    return p.*;
}

/// A union whose bytes are stored as an array, read through its signed field.
pub fn unionFromBytes(b: [2]u8) i16 {
    var u: U = undefined;
    const p: *[2]u8 = @ptrCast(&u);
    p.* = b;
    return u.b;
}

/// The low half of a union through a packed struct field: the low bits at both orders.
pub fn unionLow(x: u16) u8 {
    const u: U = .{ .a = x };
    return u.s.lo;
}

/// The low half of a union in memory written through a bit-pointer.
pub fn unionWriteLow(x: u16, y: u8) u16 {
    var u: U = .{ .a = x };
    u.s.lo = y;
    return u.a;
}

/// Byte `i` of a 12-bit union: the partly used byte (its high bits are padding) comes first at
/// big endian, the low byte at index 1.
pub fn nibbleByte(x: u12, i: usize) u8 {
    var u: N = .{ .a = x };
    const p: *const [2]u8 = @ptrCast(&u);
    return p[i];
}

/// The bytes of a union initialized through its float field.
pub fn halfBytes(h: f16) [2]u8 {
    var u: U = .{ .h = h };
    const p: *const [2]u8 = @ptrCast(&u);
    return p.*;
}

/// The bytes of a packed struct with a float field.
pub fn structBytes(h: f16, x: u8, y: u8) [4]u8 {
    var s: S = .{ .h = h, .x = x, .y = y };
    const p: *const [4]u8 = @ptrCast(&s);
    return p.*;
}

/// A packed struct with a float field whose bytes are stored as an array, read at a field.
pub fn structFromBytes(b: [4]u8) u8 {
    var s: S = undefined;
    const p: *[4]u8 = @ptrCast(&s);
    p.* = b;
    return s.x;
}

/// Byte `i` of a packed struct with a float field stored whole (its memory image: a NaN's
/// bytes are undefined, the other fields' are not).
pub fn structStore(s: S, i: usize) u8 {
    var v = s;
    const p: *const [4]u8 = @ptrCast(&v);
    return p[i];
}

/// Byte `i` of a packed struct holding a packed union, stored whole.
pub fn nestedStore(s: SU, i: usize) u8 {
    var v = s;
    const p: *const [4]u8 = @ptrCast(&v);
    return p[i];
}

/// The bytes of a packed struct holding a packed union.
pub fn nestedBytes(x: u16, z: u8) [4]u8 {
    var s: SU = .{ .u = .{ .a = x }, .z = z, .w = 0x77 };
    const p: *const [4]u8 = @ptrCast(&s);
    return p.*;
}

comptime {
    _ = &unionBytes;
    _ = &unionFromBytes;
    _ = &unionLow;
    _ = &unionWriteLow;
    _ = &nibbleByte;
    _ = &halfBytes;
    _ = &structBytes;
    _ = &structFromBytes;
    _ = &nestedBytes;
    _ = &structStore;
    _ = &nestedStore;
}

test "packed bits" {
    const big = @import("builtin").cpu.arch.endian() == .big;
    const expectEqual = std.testing.expectEqual;
    try expectEqual(if (big) [2]u8{ 0x12, 0x34 } else [2]u8{ 0x34, 0x12 }, unionBytes(0x1234));
    try expectEqual(@as(i16, if (big) 0x1234 else 0x3412), unionFromBytes(.{ 0x12, 0x34 }));
    try expectEqual(@as(u8, 0x34), unionLow(0x1234));
    try expectEqual(@as(u16, 0x12ab), unionWriteLow(0x1234, 0xab));
    try expectEqual(@as(u8, 0xbc), nibbleByte(0xabc, if (big) 1 else 0));
    try expectEqual(if (big) [2]u8{ 0x3c, 0x00 } else [2]u8{ 0x00, 0x3c }, halfBytes(1.0));
    try expectEqual(if (big) [4]u8{ 0x78, 0x56, 0x3c, 0x00 } else [4]u8{ 0x00, 0x3c, 0x56, 0x78 }, structBytes(1.0, 0x56, 0x78));
    try expectEqual(@as(u8, if (big) 0x22 else 0x33), structFromBytes(.{ 0x11, 0x22, 0x33, 0x44 }));
    try expectEqual(if (big) [4]u8{ 0x77, 0x56, 0x12, 0x34 } else [4]u8{ 0x34, 0x12, 0x56, 0x77 }, nestedBytes(0x1234, 0x56));
    const s: S = .{ .h = 1.0, .x = 0x56, .y = 0x78 };
    try expectEqual(@as(u8, 0x56), structStore(s, if (big) 1 else 2));
    try expectEqual(@as(u8, 0x3c), structStore(s, if (big) 2 else 1));
    const su: SU = .{ .u = .{ .a = 0x1234 }, .z = 0x56, .w = 0x77 };
    try expectEqual(@as(u8, 0x34), nestedStore(su, if (big) 3 else 0));
    try expectEqual(@as(u8, 0x56), nestedStore(su, if (big) 1 else 2));
}
