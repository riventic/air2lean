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

/// A 16-byte vector in memory. From Zig 0.17.1 s390x's baseline CPU (`arch11`) has the vector
/// facility, whose ABI aligns it to 8 bytes; the model aligns it to its size
/// (`Zig.packedVecLayout`): a layout mismatch, rejected. Up to 0.16.0 (`arch8`) it is 16-byte
/// aligned: translated (`test_cli.py` checks both).
pub fn wideVec(x: @Vector(4, u32)) u32 {
    var v = x;
    _ = &v;
    return v[2];
}

/// A big-endian atomic op on a representation that is neither at most one byte nor a whole
/// number of bytes (`ZigLean/Conc/Endian.lean` conjugates by a byte swap).
pub fn atomicU12(p: *u12) u12 {
    return @atomicLoad(u12, p, .seq_cst);
}

pub fn f80Add(a: f80, b: f80) f80 {
    return a + b;
}

/// `u128` is 8-byte aligned on s390x, 16 in the model: a layout mismatch of the `u128` in
/// memory. (A by-value `@bitCast` puts it in memory up to 0.16 only: 0.17's is logical.)
pub fn u128Bytes(x: u128) [16]u8 {
    var v = x;
    const bytes: *const [16]u8 = @ptrCast(&v);
    return bytes.*;
}

comptime {
    _ = &atomicU12;
    _ = &vecByte;
    _ = &vecFromBytes;
    _ = &errorUnionByte;
    _ = &wideVec;
    _ = &f80Add;
    _ = &u128Bytes;
}
