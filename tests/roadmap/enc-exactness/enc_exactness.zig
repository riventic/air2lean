//! Encode/decode exactness (docs/architecture-audit/enc-exactness.md): integers with padding bits
//! read from bytes that a store of that type did not write, and written then read as bytes. Zig
//! 0.17.1 stores such an integer zero- or sign-extended to its ABI size and loads it with
//! `trunc nuw`/`trunc nsw` (poison unless the padding is that extension); up to 0.16.0 a store
//! leaves the padding unspecified and a load ignores it. `native.zig` prints each case.
const std = @import("std");

var w16: u16 = 0;
var w32: u32 = 0;

const E24 = enum(u24) { a = 5, b = 0x80_0000, _ };

/// The bytes of the `u16` `x` read as an `i10`: 0x0200 has the sign bit set and zero padding.
pub fn i10ZeroPad(x: u16) i16 {
    w16 = x;
    return @as(*const i10, @ptrCast(&w16)).*;
}

/// The bytes of the `u32` `x` read as a `u24`: 0x01000005 has a padding bit set.
pub fn u24SetPad(x: u32) u32 {
    w32 = x;
    return @as(*const u24, @ptrCast(&w32)).*;
}

/// The bytes of the `u32` `x` read as an `i24`: 0x00800000 has the sign bit set and zero padding.
pub fn i24ZeroPad(x: u32) i32 {
    w32 = x;
    return @as(*const i24, @ptrCast(&w32)).*;
}

/// The bytes of the `u32` `x` read as an `enum(u24)`.
pub fn e24SetPad(x: u32) u32 {
    w32 = x;
    return @intFromEnum(@as(*const E24, @ptrCast(&w32)).*);
}

/// An `i10` stored over 0xffff and read back as the `u16` of its bytes.
pub fn i10StoreBytes(v: i10) u16 {
    w16 = 0xffff;
    @as(*i10, @ptrCast(&w16)).* = v;
    return w16;
}

/// A `u24` stored over 0xffffffff and read back as the `u32` of its bytes.
pub fn u24StoreBytes(v: u24) u32 {
    w32 = 0xffff_ffff;
    @as(*u24, @ptrCast(&w32)).* = v;
    return w32;
}

/// An `i24` stored and read back as an `i24`: exact at every version.
pub fn i24RoundTrip(v: i24) i32 {
    @as(*i24, @ptrCast(&w32)).* = v;
    return @as(*const i24, @ptrCast(&w32)).*;
}

/// The bytes of a `bool` read as a `u8`.
pub fn boolByte(b: bool) u8 {
    w16 = 0xffff;
    @as(*bool, @ptrCast(&w16)).* = b;
    return @truncate(w16);
}

// A `bool` load up to 0.16.0 is `load i1`, which LLVM's LangRef defines only on a byte that a
// `store i1` wrote (docs/architecture-audit/enc-exactness.md, row `bool`; premise TRU-07).
var w8: u8 = 0;
var flag: bool = false;

/// The byte `x` of a `u8` store read as a `bool`: bit 0 for 0 and 1 (TRU-07).
pub fn boolOfU8(x: u8) u8 {
    w8 = x;
    return @intFromBool(@as(*const bool, @ptrCast(&w8)).*);
}

/// The byte `x` of an atomic `u8` store read as a `bool` with a plain load.
pub fn boolOfAtomicU8(x: u8) u8 {
    @atomicStore(u8, &w8, x, .release);
    return @intFromBool(@as(*const bool, @ptrCast(&w8)).*);
}

/// A byte of a `@memset` to `x` read as a `bool`.
pub fn boolOfMemset(x: u8) u8 {
    var buf: [4]u8 = undefined;
    @memset(&buf, x);
    return @intFromBool(@as(*const bool, @ptrCast(&buf[2])).*);
}

/// A `bool` stored and read back: `store i1` then `load i1`, exact at every version.
pub fn boolRoundTrip(b: bool) u8 {
    flag = b;
    return @intFromBool(flag);
}

/// A `bool` stored atomically (`store atomic i8` of the zero extension) read with a plain load.
pub fn boolOfAtomicBool(b: bool) u8 {
    @atomicStore(bool, &flag, b, .release);
    return @intFromBool(flag);
}

pub const Bit0 = packed struct(u8) { b: bool, rest: u7 };

/// Bit 0 of a byte that is otherwise `undefined` (Zig fills it with 0xaa in safe modes), written by
/// a bit-pointer store and read as a `bool`: `load i1` of 0xaa or 0xab is no `bool`
/// (`native.zig` runs it with volatile accesses, which the translator rejects).
pub fn boolOfBitStore(b: bool) u8 {
    var p: Bit0 = undefined;
    p.b = b;
    return @intFromBool(@as(*const bool, @ptrCast(&p)).*);
}

comptime {
    _ = &boolOfU8;
    _ = &boolOfAtomicU8;
    _ = &boolOfMemset;
    _ = &boolRoundTrip;
    _ = &boolOfAtomicBool;
    _ = &boolOfBitStore;
    _ = &i10ZeroPad;
    _ = &u24SetPad;
    _ = &i24ZeroPad;
    _ = &e24SetPad;
    _ = &i10StoreBytes;
    _ = &u24StoreBytes;
    _ = &i24RoundTrip;
    _ = &boolByte;
}
