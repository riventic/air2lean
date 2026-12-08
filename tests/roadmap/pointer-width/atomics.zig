//! T02: atomic ops at both pointer widths. Each function works on a global word (an atomic op on
//! a local that does not escape is outside the translator's subset) and returns what native code
//! and the model must agree on: `usize`/`isize` RMWs and `cmpxchg` wrap at the target's width,
//! the stored word has the target's size, and the 8/16/32-bit, enum, `bool`, packed-struct and
//! `std.atomic.Value` ops are the same on both. `atomics_native.zig` prints each case;
//! `PointerWidth/Atomics/*/*/Diff.lean` prints the model's lines.
const std = @import("std");

var wu: usize = 0;
var wi: isize = 0;
var w8: u8 = 0;
var w16: u16 = 0;
var w32: u32 = 0;
var w32s: i32 = 0;
const E = enum(u8) { a, b, c };
var we: E = .a;
var wb: bool = false;
const P = packed struct(u16) { lo: u4, hi: u12 };
var wp: P = .{ .lo = 0, .hi = 0 };
var av: std.atomic.Value(usize) = .init(0);

/// `usize` add: wraps at `2^bits`.
pub fn usizeAdd(x: usize, y: usize) usize {
    @atomicStore(usize, &wu, x, .seq_cst);
    _ = @atomicRmw(usize, &wu, .Add, y, .seq_cst);
    return @atomicLoad(usize, &wu, .seq_cst);
}

/// `usize` sub below zero: `2^bits - y + x`.
pub fn usizeSub(x: usize, y: usize) usize {
    @atomicStore(usize, &wu, x, .release);
    const old = @atomicRmw(usize, &wu, .Sub, y, .acq_rel);
    return old ^ @atomicLoad(usize, &wu, .acquire);
}

/// Signed `isize` max and min: the result's sign is the width's top bit.
pub fn isizeMaxMin(x: isize, y: isize, z: isize) isize {
    @atomicStore(isize, &wi, x, .monotonic);
    _ = @atomicRmw(isize, &wi, .Max, y, .monotonic);
    _ = @atomicRmw(isize, &wi, .Min, z, .monotonic);
    return @atomicLoad(isize, &wi, .monotonic);
}

/// A strong `cmpxchg` that succeeds, then one that fails and returns the current word.
pub fn usizeCas(x: usize, n: usize) usize {
    @atomicStore(usize, &wu, x, .seq_cst);
    if (@cmpxchgStrong(usize, &wu, x, n, .seq_cst, .seq_cst)) |_| return 1;
    return @cmpxchgStrong(usize, &wu, x, x, .seq_cst, .monotonic) orelse 2;
}

/// A weak `cmpxchg` whose expected value differs from the word (`x + 1`, wrapping): it fails,
/// spuriously or not, and returns the word.
pub fn usizeCasWeak(x: usize, n: usize) usize {
    @atomicStore(usize, &wu, x, .seq_cst);
    return @cmpxchgWeak(usize, &wu, x +% 1, n, .acq_rel, .monotonic) orelse 0;
}

/// The stored word's size and its byte 0 after an atomic store.
pub fn usizeBytes(x: usize) usize {
    @atomicStore(usize, &wu, x, .seq_cst);
    const b: *const [@sizeOf(usize)]u8 = @ptrCast(&wu);
    return @as(usize, @sizeOf(usize)) * 256 + b[0];
}

/// `std.atomic.Value(usize)`: `fetchAdd` wraps, `fetchSub` returns the old value.
pub fn valueFetch(x: usize, y: usize) usize {
    av.store(x, .seq_cst);
    _ = av.fetchAdd(y, .monotonic);
    return av.fetchSub(1, .release) +% av.load(.acquire);
}

/// 8-bit `.Nand`.
pub fn u8Nand(x: u8, y: u8) u8 {
    @atomicStore(u8, &w8, x, .seq_cst);
    _ = @atomicRmw(u8, &w8, .Nand, y, .seq_cst);
    return @atomicLoad(u8, &w8, .monotonic);
}

/// 16-bit `.Xor`, `.Or` and `.And`.
pub fn u16Bits(x: u16, y: u16) u16 {
    @atomicStore(u16, &w16, x, .seq_cst);
    _ = @atomicRmw(u16, &w16, .Xor, y, .seq_cst);
    _ = @atomicRmw(u16, &w16, .Or, 0x0101, .seq_cst);
    _ = @atomicRmw(u16, &w16, .And, 0x7FF7, .seq_cst);
    return @atomicLoad(u16, &w16, .seq_cst);
}

/// Unsigned 32-bit `.Max` and `.Xchg`: the old values combined.
pub fn u32MaxXchg(x: u32, y: u32) u32 {
    @atomicStore(u32, &w32, x, .seq_cst);
    const a = @atomicRmw(u32, &w32, .Max, y, .seq_cst);
    const b = @atomicRmw(u32, &w32, .Xchg, 7, .seq_cst);
    return a ^ b ^ @atomicLoad(u32, &w32, .seq_cst);
}

/// Signed 32-bit `.Min` (a negative operand is the smaller one).
pub fn i32Min(x: i32, y: i32) i32 {
    @atomicStore(i32, &w32s, x, .seq_cst);
    _ = @atomicRmw(i32, &w32s, .Min, y, .seq_cst);
    return @atomicLoad(i32, &w32s, .seq_cst);
}

/// An enum: `.Xchg`, then a `cmpxchg` on its tag.
pub fn enumOps() u8 {
    @atomicStore(E, &we, .b, .seq_cst);
    const old = @atomicRmw(E, &we, .Xchg, .c, .seq_cst);
    const failed = @cmpxchgStrong(E, &we, .c, .a, .seq_cst, .seq_cst);
    return @as(u8, @intFromEnum(old)) * 16 + @intFromEnum(@atomicLoad(E, &we, .seq_cst)) +
        @as(u8, if (failed == null) 0 else 128);
}

/// A `bool`: store, `.Xchg`, load.
pub fn boolOps(x: bool) u8 {
    @atomicStore(bool, &wb, x, .seq_cst);
    const old = @atomicRmw(bool, &wb, .Xchg, !x, .seq_cst);
    return @as(u8, @intFromBool(old)) * 2 + @intFromBool(@atomicLoad(bool, &wb, .seq_cst));
}

/// A packed struct: an atomic store of its bits, read back as fields.
pub fn packedOps(lo: u4, hi: u12) u16 {
    @atomicStore(P, &wp, .{ .lo = lo, .hi = hi }, .seq_cst);
    const v = @atomicLoad(P, &wp, .seq_cst);
    return @as(u16, v.hi) * 16 + v.lo;
}

comptime {
    _ = &usizeAdd;
    _ = &usizeSub;
    _ = &isizeMaxMin;
    _ = &usizeCas;
    _ = &usizeCasWeak;
    _ = &usizeBytes;
    _ = &valueFetch;
    _ = &u8Nand;
    _ = &u16Bits;
    _ = &u32MaxXchg;
    _ = &i32Min;
    _ = &enumOps;
    _ = &boolOps;
    _ = &packedOps;
}
