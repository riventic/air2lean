//! T03: vectors in memory at both byte orders. A vector in memory is the integer of its packed
//! lanes, lane 0 the most significant at big endian (the least significant at little endian),
//! stored at the profile's order; `&v[i]` is a bit-pointer into that integer. Each function stores
//! a vector whole and reads a lane through its pointer, or writes a lane through its pointer and
//! loads the vector whole, so a lane at the wrong bits shows as a wrong lane. Lanes of `u9`,
//! `i9`, `u12`, `u4`, `u1`, `u24` and `bool` (bit-packed) and of `u16` (whole bytes). Exported for
//! s390x-linux, mips64-linux and x86_64-linux (exports.json); `test` runs natively
//! (check.sh --native).
const std = @import("std");
pub const V9 = @Vector(4, u9);
pub const VI9 = @Vector(2, i9);
pub const V12 = @Vector(3, u12);
pub const V4 = @Vector(4, u4);
pub const V1 = @Vector(8, u1);
pub const V24 = @Vector(2, u24);
pub const B5 = @Vector(5, bool);
pub const B16 = @Vector(16, bool);
pub const V16 = @Vector(3, u16);

pub fn u9Lane(x: V9) u9 {
    var v: V9 = x;
    const p = &v[2];
    return p.*;
}

pub fn u9SetLane(x: V9, y: u9) V9 {
    var v: V9 = x;
    const p = &v[1];
    p.* = y;
    return v;
}

pub fn i9Lane(x: VI9) i9 {
    var v: VI9 = x;
    const p = &v[0];
    return p.*;
}

pub fn i9SetLane(x: VI9, y: i9) VI9 {
    var v: VI9 = x;
    const p = &v[1];
    p.* = y;
    return v;
}

pub fn u12Lane(x: V12) u12 {
    var v: V12 = x;
    const p = &v[0];
    return p.*;
}

pub fn u12SetLane(x: V12, y: u12) V12 {
    var v: V12 = x;
    const p = &v[2];
    p.* = y;
    return v;
}

pub fn u4Lane(x: V4) u4 {
    var v: V4 = x;
    const p = &v[3];
    return p.*;
}

pub fn u4SetLane(x: V4, y: u4) V4 {
    var v: V4 = x;
    const p = &v[0];
    p.* = y;
    return v;
}

pub fn u1SetLane(x: V1, y: u1) V1 {
    var v: V1 = x;
    const p = &v[6];
    p.* = y;
    return v;
}

pub fn u24Lane(x: V24) u24 {
    var v: V24 = x;
    const p = &v[1];
    return p.*;
}

pub fn boolLane(x: B5) bool {
    var v: B5 = x;
    const p = &v[3];
    return p.*;
}

pub fn boolSetLane(x: B16, y: bool) B16 {
    var v: B16 = x;
    const p = &v[15];
    p.* = y;
    return v;
}

pub fn u16SetLane(x: V16, y: u16) V16 {
    var v: V16 = x;
    const p = &v[0];
    p.* = y;
    return v;
}

/// The second vector of an array of two: the lane at the element stride plus its bits.
pub fn arrayLane(x: V12, y: V12) u12 {
    var a: [2]V12 = .{ x, y };
    const p = &a[1][1];
    return p.*;
}

/// An undefined vector filled lane by lane, lane 0 first (the lowest bits at little endian, the
/// highest at big endian).
pub fn buildUp(a: u9, b: u9, c: u9, d: u9) V9 {
    var v: V9 = undefined;
    const p0 = &v[0];
    p0.* = a;
    const p1 = &v[1];
    p1.* = b;
    const p2 = &v[2];
    p2.* = c;
    const p3 = &v[3];
    p3.* = d;
    return v;
}

/// A vector initialized from runtime lanes.
pub fn buildInit(a: u9, b: u9, c: u9, d: u9) V9 {
    var v: V9 = .{ a, b, c, d };
    _ = &v;
    return v;
}

/// The last lane written first (the highest bits at little endian, the lowest at big endian).
pub fn buildDown(a: u9, b: u9, c: u9, d: u9) V9 {
    var v: V9 = undefined;
    const p3 = &v[3];
    p3.* = d;
    const p2 = &v[2];
    p2.* = c;
    const p1 = &v[1];
    p1.* = b;
    const p0 = &v[0];
    p0.* = a;
    return v;
}

comptime {
    _ = &u9Lane;
    _ = &u9SetLane;
    _ = &i9Lane;
    _ = &i9SetLane;
    _ = &u12Lane;
    _ = &u12SetLane;
    _ = &u4Lane;
    _ = &u4SetLane;
    _ = &u1SetLane;
    _ = &u24Lane;
    _ = &boolLane;
    _ = &boolSetLane;
    _ = &u16SetLane;
    _ = &arrayLane;
    _ = &buildUp;
    _ = &buildInit;
    _ = &buildDown;
}

const v9: V9 = .{ 0x1ff, 0, 0x0aa, 1 };
const v12: V12 = .{ 0xabc, 0x123, 0xfff };

test "lanes through their pointers" {
    try std.testing.expectEqual(@as(u9, 0x0aa), u9Lane(v9));
    try std.testing.expectEqual(V9{ 0x1ff, 0x155, 0x0aa, 1 }, u9SetLane(v9, 0x155));
    try std.testing.expectEqual(@as(i9, -1), i9Lane(.{ -1, 1 }));
    try std.testing.expectEqual(VI9{ -1, -256 }, i9SetLane(.{ -1, 1 }, -256));
    try std.testing.expectEqual(@as(u12, 0xabc), u12Lane(v12));
    try std.testing.expectEqual(V12{ 0xabc, 0x123, 0x555 }, u12SetLane(v12, 0x555));
    try std.testing.expectEqual(@as(u4, 4), u4Lane(.{ 1, 2, 3, 4 }));
    try std.testing.expectEqual(V4{ 0xf, 2, 3, 4 }, u4SetLane(.{ 1, 2, 3, 4 }, 0xf));
    try std.testing.expectEqual(V1{ 1, 0, 1, 0, 0, 0, 1, 1 }, u1SetLane(.{ 1, 0, 1, 0, 0, 0, 0, 1 }, 1));
    try std.testing.expectEqual(@as(u24, 0x123456), u24Lane(.{ 0xabcdef, 0x123456 }));
    try std.testing.expectEqual(true, boolLane(.{ true, false, true, true, false }));
    var b16: B16 = @splat(true);
    b16[15] = false;
    try std.testing.expectEqual(b16, boolSetLane(@splat(true), false));
    try std.testing.expectEqual(V16{ 0xbeef, 0x8000, 3 }, u16SetLane(.{ 1, 0x8000, 3 }, 0xbeef));
    try std.testing.expectEqual(@as(u12, 0x456), arrayLane(v12, .{ 0x111, 0x456, 0x789 }));
    try std.testing.expectEqual(V9{ 1, 2, 0x100, 0x1ff }, buildUp(1, 2, 0x100, 0x1ff));
    try std.testing.expectEqual(V9{ 1, 2, 0x100, 0x1ff }, buildInit(1, 2, 0x100, 0x1ff));
    try std.testing.expectEqual(V9{ 1, 2, 0x100, 0x1ff }, buildDown(1, 2, 0x100, 0x1ff));
}
