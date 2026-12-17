//! T03: the bytes of aggregates in memory at both byte orders. An optional, a tagged union and an
//! auto-layout struct are stored and read back byte by byte through a pointer cast. A payload's
//! bytes take the target's byte order and sit where the compiler's layout puts them (the exported
//! offsets); a flag or a tag is its own integer. A padding byte and a null optional's payload are
//! not read (undefined in the model). An error union's bytes are outside the model on every
//! profile (its error code is symbolic storage: `reject.zig` `errorUnionByte`). The endian-aware
//! test runs natively on s390x, mips64 and x86_64 (`check.sh --native`).
const std = @import("std");
const builtin = @import("builtin");

pub const U = union(enum) { a: u32, b: u16 };
pub const A = struct { a: u8, b: u32, c: u16 };

/// Byte `i` of a `?u32` (the payload, then the flag byte).
pub fn optionalByte(x: u32, some: bool, i: usize) u8 {
    var v: ?u32 = if (some) x else null;
    const b: *const [@sizeOf(?u32)]u8 = @ptrCast(&v);
    return b[i];
}

/// Byte `i` of a `?u64`.
pub fn optional64Byte(x: u64, i: usize) u8 {
    var v: ?u64 = x;
    const b: *const [@sizeOf(?u64)]u8 = @ptrCast(&v);
    return b[i];
}

/// Byte `i` of a tagged union holding `.a` or `.b` (the payload, then the tag byte).
pub fn unionByte(x: u32, a: bool, i: usize) u8 {
    var v: U = if (a) .{ .a = x } else .{ .b = @truncate(x) };
    const b: *const [@sizeOf(U)]u8 = @ptrCast(&v);
    return b[i];
}

/// Byte `k` of field `b` (`which` 1) or `c` (2) or `a` (otherwise) of an auto-layout struct, at the
/// field's offset (the compiler's field order).
pub fn structByte(a: u8, b: u32, c: u16, which: u8, k: usize) u8 {
    var v: A = .{ .a = a, .b = b, .c = c };
    const bytes: *const [@sizeOf(A)]u8 = @ptrCast(&v);
    const off: usize = switch (which) {
        1 => @offsetOf(A, "b"),
        2 => @offsetOf(A, "c"),
        else => @offsetOf(A, "a"),
    };
    return bytes[off + k];
}

/// Byte `i` of a `?A` (the struct, then the flag byte).
pub fn optionalStructByte(a: u8, b: u32, c: u16, i: usize) u8 {
    var v: ?A = .{ .a = a, .b = b, .c = c };
    const bytes: *const [@sizeOf(?A)]u8 = @ptrCast(&v);
    return bytes[i];
}

/// A `?u32` read from stored bytes.
pub fn optionalFromBytes(b0: u8, b1: u8, b2: u8, b3: u8, flag: u8) u32 {
    var bytes: [@sizeOf(?u32)]u8 align(@alignOf(?u32)) = .{ b0, b1, b2, b3, flag, 0, 0, 0 };
    const p: *const ?u32 = @ptrCast(&bytes);
    return p.* orelse 7;
}

/// A tagged union read from stored bytes: its `.a` payload, or 9 for `.b`.
pub fn unionFromBytes(b0: u8, b1: u8, b2: u8, b3: u8, tag: u8) u32 {
    var bytes: [@sizeOf(U)]u8 align(@alignOf(U)) = .{ b0, b1, b2, b3, tag, 0, 0, 0 };
    const p: *const U = @ptrCast(&bytes);
    return switch (p.*) {
        .a => |x| x,
        .b => 9,
    };
}

test "aggregate bytes" {
    const big = builtin.cpu.arch.endian() == .big;
    const w32: [4]u8 = if (big) .{ 1, 2, 3, 4 } else .{ 4, 3, 2, 1 };
    const w64: [8]u8 = if (big) .{ 1, 2, 3, 4, 5, 6, 7, 8 } else .{ 8, 7, 6, 5, 4, 3, 2, 1 };
    const w16: [2]u8 = if (big) .{ 1, 2 } else .{ 2, 1 };
    const c16: [2]u8 = if (big) .{ 5, 6 } else .{ 6, 5 };
    for (0..4) |k| {
        try std.testing.expectEqual(w32[k], optionalByte(0x01020304, true, k));
        try std.testing.expectEqual(w32[k], unionByte(0x01020304, true, k));
        try std.testing.expectEqual(w32[k], structByte(0x11, 0x01020304, 0x0506, 1, k));
    }
    for (0..8) |k| try std.testing.expectEqual(w64[k], optional64Byte(0x0102030405060708, k));
    for (0..2) |k| {
        try std.testing.expectEqual(w16[k], unionByte(0x0102, false, k));
        try std.testing.expectEqual(c16[k], structByte(0x11, 0x01020304, 0x0506, 2, k));
    }
    try std.testing.expectEqual(@as(u8, 0x11), structByte(0x11, 0x01020304, 0x0506, 0, 0));
    // The flag and the tag after the 4-byte payload.
    try std.testing.expectEqual(@as(u8, 1), optionalByte(0x01020304, true, 4));
    try std.testing.expectEqual(@as(u8, 0), optionalByte(0x01020304, false, 4));
    try std.testing.expectEqual(@as(u8, 1), optional64Byte(0x0102030405060708, 8));
    try std.testing.expectEqual(@as(u8, 0), unionByte(0x01020304, true, 4));
    try std.testing.expectEqual(@as(u8, 1), unionByte(0x0102, false, 4));
    try std.testing.expectEqual(@as(u8, 1), optionalStructByte(0x11, 0x01020304, 0x0506, @sizeOf(A)));
    for (0..4) |k| try std.testing.expectEqual(w32[k],
        optionalStructByte(0x11, 0x01020304, 0x0506, @offsetOf(A, "b") + k));
    try std.testing.expectEqual(@as(u32, 0x01020304), optionalFromBytes(w32[0], w32[1], w32[2], w32[3], 1));
    try std.testing.expectEqual(@as(u32, 7), optionalFromBytes(w32[0], w32[1], w32[2], w32[3], 0));
    try std.testing.expectEqual(@as(u32, 0x01020304), unionFromBytes(w32[0], w32[1], w32[2], w32[3], 0));
    try std.testing.expectEqual(@as(u32, 9), unionFromBytes(w32[0], w32[1], w32[2], w32[3], 1));
}

comptime {
    _ = &optionalByte;
    _ = &optional64Byte;
    _ = &unionByte;
    _ = &structByte;
    _ = &optionalStructByte;
    _ = &optionalFromBytes;
    _ = &unionFromBytes;
}
