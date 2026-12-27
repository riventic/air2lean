//! T03: `f80` in memory. Where `long double` is not `f80` (s390x, mips64), Zig up to 0.16 lays an
//! `f80` out as a `u80` (`Type.abiAlignment`: `intAbiAlignment(80)`): its 10 value bytes at the
//! target's byte order, then 6 padding bytes, aligned as the target aligns integers (8 on s390x,
//! and on mips64 at Zig 0.14.1; 16 elsewhere). Zig 0.17 stores the 64-bit mantissa word, then the
//! 16-bit sign and exponent word, each at the target's order, aligned to 8 (`valueBytes`). The
//! native probes behind this (Debug and ReleaseSafe, stock 0.14.1-0.17.1 under qemu) are in the
//! PR that added this file. Each function puts an `f80` in memory,
//! alone or in an aggregate, and reads it back or reads its value bytes, so a wrong offset,
//! size or byte order shows as a wrong value. Only the memory and sign-bit ops (`@bitCast`, `-x`,
//! `@abs`) are exported: the other `f80` ops are compiler_rt soft float there and stay rejected at
//! big endian. Exported for s390x-linux, mips64-linux and x86_64-linux (exports.json); `test`
//! runs natively (check.sh --native).
const std = @import("std");
const builtin = @import("builtin");
const big = builtin.cpu.arch.endian() == .big;

/// 24 bytes where `f80` aligns to 8, else 32 (Zig 0.17 rejects an `f80` in an `extern` struct).
pub const SA = struct { a: u8, f: f80 };

/// The value bytes of an `f80` in memory: the first 10 of its 16.
pub fn f80Bytes(x: f80) [10]u8 {
    var v = x;
    return @as(*const [10]u8, @ptrCast(&v)).*;
}

/// An `f80` from its value bytes in memory (the padding bytes are not read).
pub fn f80FromBytes(b: [10]u8) u80 {
    var v: f80 = 0;
    @as(*[10]u8, @ptrCast(&v)).* = b;
    return @bitCast(v);
}

/// An `f80` from its bits, through memory.
pub fn f80OfBits(x: u80) f80 {
    var v: f80 = @bitCast(x);
    const p: *const f80 = &v;
    return p.*;
}

/// The sign-bit ops: `-x` flips the sign bit, `@abs` clears it.
pub fn negBits(x: u80) u80 {
    return @bitCast(-@as(f80, @bitCast(x)));
}

pub fn absBits(x: u80) u80 {
    return @bitCast(@abs(@as(f80, @bitCast(x))));
}

/// Each aggregate below is item 1 of an array in memory, read through a pointer in another
/// function: its stride is the compiler's size, the model's encoding must agree.
pub fn arrayAt(p: *const [3]f80) u80 {
    return @bitCast(p[1]);
}

pub fn arrayItem(x: u80) u80 {
    var a = [3]f80{ 1.0, @bitCast(x), -2.5 };
    return arrayAt(&a);
}

pub fn structAt(p: *const [2]SA) u80 {
    return @as(u80, @bitCast(p[1].f)) +% p[1].a;
}

pub fn structField(a: u8, x: u80) u80 {
    var s = [2]SA{ .{ .a = 1, .f = 2.0 }, .{ .a = a, .f = @bitCast(x) } };
    return structAt(&s);
}

pub fn optionalAt(p: *const [2]?f80) u80 {
    return @bitCast(p[1] orelse 4.0);
}

pub fn optional(x: u80, some: bool) u80 {
    var a = [2]?f80{ 5.0, if (some) @as(f80, @bitCast(x)) else null };
    return optionalAt(&a);
}

/// 1.0 + 2^-63: sign 0, exponent 0x3fff, mantissa 0x8000_0000_0000_0001.
const one: u80 = 0x3fff_8000_0000_0000_0001;
/// -2.5 * 2^100 with a low mantissa byte: every byte differs.
const other: u80 = 0xc063_a1b2_c3d4_e5f6_0718;
/// 4.0.
const four: u80 = 0x4001_8000_0000_0000_0000;

/// The value bytes of `x` in memory at the target's order: up to Zig 0.16 one `u80`; from 0.17,
/// where `long double` is not `f80`, the 64-bit mantissa word, then the 16-bit sign and exponent
/// word (the same bytes at little endian).
fn valueBytes(x: u80) [10]u8 {
    const endian: std.builtin.Endian = if (big) .big else .little;
    var r: [10]u8 = undefined;
    if (builtin.zig_version.minor >= 17 and @typeInfo(c_longdouble).float.bits != 80) {
        std.mem.writeInt(u64, r[0..8], @truncate(x), endian);
        std.mem.writeInt(u16, r[8..10], @truncate(x >> 64), endian);
    } else std.mem.writeInt(u80, &r, x, endian);
    return r;
}

/// A NaN constant with a payload: quiet, every word distinct.
const nan: u80 = 0x7fff_c000_0000_0001_0203;
var nan_global: f80 = @bitCast(nan);
var nan_struct: SA = .{ .a = 1, .f = @bitCast(nan) };

/// The value bytes of a NaN constant that a store writes.
pub fn nanStore() [10]u8 {
    var v: f80 = 0;
    const p = &v;
    p.* = @bitCast(nan);
    return @as(*const [10]u8, @ptrCast(p)).*;
}

/// The value bytes of a NaN constant in a global's initial value: the value itself and a field.
pub fn nanGlobal() [10]u8 {
    return @as(*const [10]u8, @ptrCast(&nan_global)).*;
}
pub fn nanField() [10]u8 {
    return @as(*const [10]u8, @ptrCast(&nan_struct.f)).*;
}

/// The value bytes of item 1 of an array that `@memset` fills with a NaN constant.
pub fn nanMemset() [10]u8 {
    var a = [3]f80{ 1.0, 2.0, 3.0 };
    const s: []f80 = &a;
    @memset(s, @as(f80, @bitCast(nan)));
    return @as(*const [10]u8, @ptrCast(&a[1])).*;
}

test "f80 in memory" {
    try std.testing.expectEqual(valueBytes(one), f80Bytes(@bitCast(one)));
    try std.testing.expectEqual(valueBytes(other), f80Bytes(@bitCast(other)));
    try std.testing.expectEqual(other, f80FromBytes(valueBytes(other)));
    try std.testing.expectEqual(other, @as(u80, @bitCast(f80OfBits(other))));
    try std.testing.expectEqual(other ^ (1 << 79), negBits(other));
    try std.testing.expectEqual(other & ~@as(u80, 1 << 79), absBits(other));
    try std.testing.expectEqual(other, arrayItem(other));
    try std.testing.expectEqual(other +% 7, structField(7, other));
    try std.testing.expectEqual(other, optional(other, true));
    try std.testing.expectEqual(four, optional(other, false));
    for ([_][10]u8{ nanStore(), nanGlobal(), nanField(), nanMemset() }) |b|
        try std.testing.expectEqual(valueBytes(nan), b);
}

comptime {
    _ = &f80Bytes;
    _ = &f80FromBytes;
    _ = &f80OfBits;
    _ = &negBits;
    _ = &absBits;
    _ = &arrayAt;
    _ = &arrayItem;
    _ = &structAt;
    _ = &structField;
    _ = &optionalAt;
    _ = &optional;
    _ = &nanStore;
    _ = &nanGlobal;
    _ = &nanField;
    _ = &nanMemset;
}
