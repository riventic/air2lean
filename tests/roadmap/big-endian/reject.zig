//! T03: s390x-linux operations outside the qualified big-endian model. Each function's export
//! must be rejected by the translator (`test_cli.py`).
const std = @import("std");

/// Byte `i` of a vector in memory: a pointer cast between a vector and another pointee is
/// illegal behaviour (a vector has no defined byte layout; docs/illegal-behavior.md), rejected
/// for every profile. The vector is stored whole, so that the cast is the first rejection.
pub fn vecByte(x: @Vector(2, u16), i: usize) u8 {
    var v = x;
    const bytes: *const [4]u8 = @ptrCast(&v);
    return bytes[i];
}

/// A vector whose memory bytes were stored as an array: the same illegal cast.
pub fn vecFromBytes(x: @Vector(2, u32), b: [8]u8) u32 {
    var v = x;
    const bytes: *[8]u8 = @ptrCast(&v);
    bytes.* = b;
    return @reduce(.Add, v);
}

/// Byte `i` of an error union in memory: its error code is symbolic storage (`Byte.errFrag`), and
/// exposing it as bytes needs finalized error ordinals, rejected for every profile (`agg_bytes.zig`
/// reads the other aggregates' bytes).
pub fn errorUnionByte(x: u32, i: usize) u8 {
    var v: error{Bad}!u32 = x;
    const b: *const [@sizeOf(error{Bad}!u32)]u8 = @ptrCast(&v);
    return b[i];
}

/// A big-endian atomic op on a representation that is neither at most one byte nor a whole
/// number of bytes (`ZigLean/Conc/Endian.lean` conjugates by a byte swap).
pub fn atomicU12(p: *u12) u12 {
    return @atomicLoad(u12, p, .seq_cst);
}

pub fn f80Add(a: f80, b: f80) f80 {
    return a + b;
}

/// A packed struct whose backing integer has a padding byte (`u24` in 4 bytes): Zig 0.17 stores it
/// as the zero-extended `u32`, so at big endian the padding byte comes first, where the model's
/// packed encoding puts the value bytes (docs/architecture-audit/big-endian-packed-padding.md).
/// Up to 0.16 the value bytes come first: translated (`test_cli.py` checks both).
pub const P24 = packed struct(u24) { a: u8, b: u16 };
pub fn paddedPacked(x: u24) u8 {
    var s: P24 = @bitCast(x);
    const b: *const [4]u8 = @ptrCast(&s);
    return b[0];
}

comptime {
    _ = &atomicU12;
    _ = &vecByte;
    _ = &vecFromBytes;
    _ = &errorUnionByte;
    _ = &f80Add;
    _ = &paddedPacked;
}
