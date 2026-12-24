//! T03: packed structs and packed unions whose backing integer has padding bytes (`u24` in 4
//! bytes, `u17` in 4, `u40` in 8) at both byte orders. Zig 0.17 stores one as its whole ABI integer,
//! so at big endian the padding comes first and the value bytes last; up to 0.16 a store writes the
//! value bytes first and leaves the padding undefined. Exported for s390x-linux, mips64-linux and
//! x86_64-linux (exports.json); `test` runs natively (check.sh --native).
const std = @import("std");
const builtin = @import("builtin");
const big = builtin.cpu.arch.endian() == .big;
/// The backing integer is stored extended (Zig 0.17, LLVM).
const extended = builtin.zig_version.minor >= 17;

pub const P24 = packed struct(u24) { a: u8, b: u16 };
pub const P17 = packed struct(u17) { lo: u8, hi: u8, top: u1 };
pub const P40 = packed struct(u40) { a: u8, b: u32 };
pub const I24 = packed struct(i24) { a: u8, b: i16 };
pub const F24 = packed struct(u24) { h: f16, x: u8 };
pub const U24 = packed union { a: u24, b: i24, s: P24 };
/// Byte `i` of a `u24`-backed struct in memory: the padding, then `b`'s bytes, then `a`.
pub fn structByte(x: u24, i: usize) u8 {
    var s: P24 = @bitCast(x);
    const b: *const [4]u8 = @ptrCast(&s);
    return b[i];
}

/// Byte `i` of a `u17`-backed struct: byte 1 holds the top bit and 7 padding bits.
pub fn structByte17(x: u17, i: usize) u8 {
    var s: P17 = @bitCast(x);
    const b: *const [4]u8 = @ptrCast(&s);
    return b[i];
}

/// Byte `i` of a `u40`-backed struct: three padding bytes.
pub fn structByte40(x: u40, i: usize) u8 {
    var s: P40 = @bitCast(x);
    const b: *const [8]u8 = @ptrCast(&s);
    return b[i];
}

/// Byte `i` of an `i24`-backed struct: the padding is the sign extension.
pub fn signedByte(x: i24, i: usize) u8 {
    var s: I24 = @bitCast(x);
    const b: *const [4]u8 = @ptrCast(&s);
    return b[i];
}

/// Byte `i` of a struct with a float field, stored whole.
pub fn floatByte(s: F24, i: usize) u8 {
    var v = s;
    const b: *const [4]u8 = @ptrCast(&v);
    return b[i];
}

/// A struct whose bytes are stored as an array.
pub fn structFromBytes(b: [4]u8) u24 {
    var s: P24 = undefined;
    const p: *[4]u8 = @ptrCast(&s);
    p.* = b;
    return @bitCast(s);
}

/// The upper field read through its bit-pointer (a 3-byte host, accessed as a `u32`).
pub fn readField(x: u24) u16 {
    var s: P24 = @bitCast(x);
    const p = &s.b;
    return p.*;
}

/// The lower field written through its bit-pointer: byte `i` afterwards.
pub fn writeFieldByte(x: u24, a: u8, i: usize) u8 {
    var s: P24 = @bitCast(x);
    const p = &s.a;
    p.* = a;
    const b: *const [4]u8 = @ptrCast(&s);
    return b[i];
}

/// Byte `i` of a union initialized through its unsigned field.
pub fn unionByte(x: u24, i: usize) u8 {
    var u: U24 = .{ .a = x };
    const b: *const [4]u8 = @ptrCast(&u);
    return b[i];
}

/// A union whose bytes are stored as an array, read through its signed field.
pub fn unionFromBytes(b: [4]u8) i24 {
    var u: U24 = undefined;
    const p: *[4]u8 = @ptrCast(&u);
    p.* = b;
    return u.b;
}

/// The union's struct field: its low 8 bits.
pub fn unionLow(x: u24) u8 {
    const u: U24 = .{ .a = x };
    return u.s.a;
}

/// Byte `i` of a copy of a union with the bytes `b`: a copy writes the value and its own padding,
/// not the padding of `b`.
pub fn unionCopyByte(b: [4]u8, i: usize) u8 {
    var u: U24 = undefined;
    const p: *[4]u8 = @ptrCast(&u);
    p.* = b;
    const c = u;
    var v = c;
    const q: *const [4]u8 = @ptrCast(&v);
    return q[i];
}

/// Byte `i` of a copy of an aggregate of packed structs: natively a `memcpy`, which keeps the
/// padding of `b`.
pub fn aggregateCopyByte(b: [8]u8, i: usize) u8 {
    var w: [2]P24 = undefined;
    const p: *[8]u8 = @ptrCast(&w);
    p.* = b;
    const c = w;
    var v = c;
    const q: *const [8]u8 = @ptrCast(&v);
    return q[i];
}

/// Byte `i` of an array of packed structs.
pub fn arrayByte(x: u24, y: u24, i: usize) u8 {
    var s: [2]P24 = .{ @bitCast(x), @bitCast(y) };
    const b: *const [8]u8 = @ptrCast(&s);
    return b[i];
}

comptime {
    _ = &structByte;
    _ = &structByte17;
    _ = &structByte40;
    _ = &signedByte;
    _ = &floatByte;
    _ = &structFromBytes;
    _ = &readField;
    _ = &writeFieldByte;
    _ = &unionByte;
    _ = &unionFromBytes;
    _ = &unionLow;
    _ = &unionCopyByte;
    _ = &aggregateCopyByte;
    _ = &arrayByte;
}

/// The memory image in `n` bytes of the value bytes `value` (most significant first) with the
/// padding bytes `pad`: before the value where the integer is stored extended at big endian.
fn image(comptime n: usize, value: anytype, pad: u8) [n]u8 {
    var bytes: [n]u8 = @splat(pad);
    const first = if (big and extended) n - value.len else 0;
    for (0..value.len) |i| bytes[first + i] = value[if (big) i else value.len - 1 - i];
    return bytes;
}

/// `f(args, i)` for each byte `i` is `image(n, value, pad)`. A padding byte is compared only where
/// a store defines it (`extended`).
fn expectImage(comptime n: usize, f: anytype, args: anytype, value: anytype, pad: u8) !void {
    const padding = image(n, @as([value.len]u8, @splat(0)), 1);
    for (image(n, value, pad), padding, 0..) |want, padded, i| {
        if (padded == 0 or extended) try std.testing.expectEqual(want, @call(.never_inline, f, args ++ .{i}));
    }
}

test "padded packed" {
    const expectEqual = std.testing.expectEqual;
    const V3 = [3]u8;
    try expectImage(4, structByte, .{@as(u24, 0x2bcdef)}, V3{ 0x2b, 0xcd, 0xef }, 0);
    // The top value bit set: the padding is the extension by the backing integer's signedness,
    // `00` for `u24`, `ff` for `i24` (undefined in the model).
    try expectImage(4, structByte, .{@as(u24, 0xabcdef)}, V3{ 0xab, 0xcd, 0xef }, 0);
    try expectImage(4, signedByte, .{@as(i24, -2)}, V3{ 0xff, 0xff, 0xfe }, 0xff);
    try expectImage(4, signedByte, .{@as(i24, 0x123456)}, V3{ 0x12, 0x34, 0x56 }, 0);
    try expectImage(8, structByte40, .{@as(u40, 0x1234567890)}, [5]u8{ 0x12, 0x34, 0x56, 0x78, 0x90 }, 0);
    try expectImage(4, floatByte, .{F24{ .h = 1.0, .x = 0x56 }}, V3{ 0x56, 0x3c, 0x00 }, 0);
    // The top byte of a `u17` holds padding bits, which only an extended store defines.
    if (extended) {
        try expectImage(4, structByte17, .{@as(u17, 0x0abcd)}, V3{ 0, 0xab, 0xcd }, 0);
        try expectImage(4, structByte17, .{@as(u17, 0x1abcd)}, V3{ 1, 0xab, 0xcd }, 0);
    }
    const bytes = image(4, V3{ 0x12, 0x34, 0x56 }, 0);
    try expectEqual(@as(u24, 0x123456), structFromBytes(bytes));
    try expectEqual(@as(u16, 0x2bcd), readField(0x2bcdef));
    try expectImage(4, writeFieldByte, .{ @as(u24, 0x2bcdef), @as(u8, 0x11) }, V3{ 0x2b, 0xcd, 0x11 }, 0);
    try expectImage(4, unionByte, .{@as(u24, 0x2bcdef)}, V3{ 0x2b, 0xcd, 0xef }, 0);
    try expectEqual(@as(i24, 0x123456), unionFromBytes(bytes));
    try expectEqual(@as(u8, 0xef), unionLow(0x2bcdef));
    try expectImage(4, unionCopyByte, .{image(4, V3{ 0x12, 0x34, 0x56 }, 0x77)}, V3{ 0x12, 0x34, 0x56 }, 0);
    // An aggregate's copy keeps the padding (`.unspecified` in the model).
    const x = image(4, V3{ 0x12, 0x34, 0x56 }, 0x77);
    const y = image(4, V3{ 0x65, 0x43, 0x21 }, 0);
    try expectEqual(@as(u8, 0x77), aggregateCopyByte(x ++ y, std.mem.indexOfScalar(u8, &x, 0x77).?));
    for (y, 0..) |want, i| {
        if (want != 0) try expectEqual(want, arrayByte(0x123456, 0x654321, 4 + i));
    }
}
