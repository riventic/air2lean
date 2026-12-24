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

/// An RMW on an integer of more than one byte that does not fill its ABI integer: natively an op on
/// that integer, whose carry reaches the padding (a load and a store are modelled, `paddedCells`
/// of `concurrency.zig`).
pub fn atomicU12(p: *u12) u12 {
    return @atomicRmw(u12, p, .Add, 1, .seq_cst);
}

/// The same at a whole number of bytes.
pub fn atomicU24(p: *u24) u24 {
    return @atomicRmw(u24, p, .Add, 1, .seq_cst);
}

const P24 = packed struct(u24) { a: u8, b: u16 };

/// A load of a packed struct with padding bytes: the op accesses the `u32` cell, whose last three
/// bytes hold the value (`00 11 22 33` loads `0x112233` on s390x at every version).
pub fn atomicP24(p: *P24) P24 {
    return @atomicLoad(P24, p, .seq_cst);
}

pub fn f80Add(a: f80, b: f80) f80 {
    return a + b;
}

comptime {
    _ = &atomicU12;
    _ = &atomicU24;
    _ = &atomicP24;
    _ = &vecByte;
    _ = &vecFromBytes;
    _ = &errorUnionByte;
    _ = &f80Add;
}
