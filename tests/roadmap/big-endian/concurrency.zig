//! T03: atomics, futexes, threads and the allocator model on a big-endian target. Every function
//! observes byte order: atomic values are read back through their bytes, and bytes written
//! plainly are read atomically. `concurrency_native.zig` prints each case; `BigEndian/Conc/*/*/Diff.lean` prints
//! the model's lines.
const std = @import("std");

// The single-threaded cases work on globals: an atomic op on a local that does not escape is
// outside the translator's subset (the local is a Lean value).
var w32: u32 = 0;
var w16: u16 = 0;
var w64: u64 = 0;
var wi: i32 = 0;

/// An atomic store, then the bytes of the word.
pub fn storeThenBytes(x: u32) u32 {
    @atomicStore(u32, &w32, x, .seq_cst);
    const b: *const [4]u8 = @ptrCast(&w32);
    return @as(u32, b[0]) << 24 | @as(u32, b[1]) << 16 | @as(u32, b[2]) << 8 | b[3];
}

/// Bytes written plainly, then an atomic load of the word.
pub fn bytesThenLoad(b0: u8, b1: u8, b2: u8, b3: u8) u32 {
    const b: *[4]u8 = @ptrCast(&w32);
    b.* = .{ b0, b1, b2, b3 };
    return @atomicLoad(u32, &w32, .seq_cst);
}

/// An RMW add whose carry crosses a byte, then byte 0 of the word.
pub fn rmwCarryByte0(x: u16, y: u16) u8 {
    w16 = x;
    _ = @atomicRmw(u16, &w16, .Add, y, .seq_cst);
    const b: *const [2]u8 = @ptrCast(&w16);
    return b[0];
}

/// A `cmpxchg` on a 64-bit word: the expected value compares by value, not by bytes.
pub fn casSwap(x: u64, y: u64) u64 {
    w64 = x;
    const failed = @cmpxchgStrong(u64, &w64, x, y, .seq_cst, .seq_cst);
    return if (failed == null) w64 else 0;
}

/// A signed `Max` RMW on a 32-bit word.
pub fn rmwMax(x: i32, y: i32) i32 {
    wi = x;
    _ = @atomicRmw(i32, &wi, .Max, y, .seq_cst);
    return wi;
}

fn adder(c: *u32, n: u32) void {
    var i: u32 = 0;
    while (i < n) : (i += 1) _ = @atomicRmw(u32, c, .Add, 0x0101, .seq_cst);
}

/// Two threads add to one counter; the result's high byte is read through the bytes.
pub fn threadsAdd(n: u32) !u32 {
    var c: u32 = 0x00FF_0000;
    const t1 = try std.Thread.spawn(.{}, adder, .{ &c, n });
    const t2 = try std.Thread.spawn(.{}, adder, .{ &c, n });
    t1.join();
    t2.join();
    const b: *const [4]u8 = @ptrCast(&c);
    return @as(u32, b[0]) << 24 | (@atomicLoad(u32, &c, .seq_cst) & 0x00FF_FFFF);
}

/// `std.Thread.Futex` (Zig 0.14.1, 0.15.2; 0.16.0 moved futexes to `std.Io`).
pub const has_futex = @hasDecl(std.Thread, "Futex");
const Futex = if (has_futex) std.Thread.Futex else void;

/// A futex wait whose expected value is the word's bytes in the other order: the kernel
/// compares values, so the wait returns at once (a byte-order mistake would sleep forever).
pub fn futexNoSleep() u32 {
    var word = std.atomic.Value(u32).init(0x0102_0304);
    Futex.wait(&word, 0x0403_0201);
    return word.load(.monotonic);
}

/// A timed futex wait at a word that holds the expected value, with a 1 ns timeout: the kernel
/// reads the `timespec` at the target's byte order and returns `ETIMEDOUT` (145 on mips, 110
/// elsewhere), which std reports as `error.Timeout`; a spurious return retries, at most 64 times.
/// Under a byte-order mistake the word would not match or the `timespec` would be invalid, so
/// every wait would return at once and the loop would end with `0`; under a wrong `ETIMEDOUT` std
/// would not see the timeout.
pub fn futexTimedOut() u32 {
    var word = std.atomic.Value(u32).init(0x0102_0304);
    for (0..64) |_| {
        Futex.timedWait(&word, 0x0102_0304, 1) catch return word.load(.monotonic);
    }
    return 0;
}

/// The allocator model: a heap word, written atomically, read through its bytes.
pub fn heapWord(a: std.mem.Allocator, x: u32) !u32 {
    const p = try a.create(u32);
    defer a.destroy(p);
    @atomicStore(u32, p, x, .seq_cst);
    const b: *const [4]u8 = @ptrCast(p);
    return @as(u32, b[0]) << 24 | @as(u32, b[3]);
}

// `unordered` loads and stores of every kind of value (C10).
pub const Mode = enum(u16) { off = 0x0102, on = 0x0304, _ };
const Pair = packed struct(u32) { lo: u12, hi: u20 };
var w8: u8 = 0;
var w24: u24 = 0;
var wb: bool = false;
var we: Mode = .off;
var wp: Pair = .{ .lo = 0, .hi = 0 };
var wq: *u32 = &w32;
var wo: ?*u32 = null;

/// `unordered` stores of 8, 16, 24 and 64 bits, each loaded again; byte 0 of the widest word on top.
pub fn unorderedWidths(x: u64) u64 {
    @atomicStore(u8, &w8, @truncate(x), .unordered);
    @atomicStore(u16, &w16, @truncate(x), .unordered);
    @atomicStore(u24, &w24, @truncate(x), .unordered);
    @atomicStore(u64, &w64, x, .unordered);
    const b: *const [8]u8 = @ptrCast(&w64);
    const sum = @atomicLoad(u8, &w8, .unordered) +% @as(u64, @atomicLoad(u16, &w16, .unordered)) +%
        @atomicLoad(u24, &w24, .unordered) +% @atomicLoad(u64, &w64, .unordered);
    return @as(u64, b[0]) << 56 ^ sum;
}

/// Atomics on integers with padding bits access their ABI integer: a load takes the low 24 bits of
/// the word, and a store of a `u24` or an `i12` writes the value zero- or sign-extended (byte 1 of
/// the `u32` cell and byte 0 of the `u16` cell on top; no padding byte is read at little endian).
pub fn paddedCells(x: u32) u32 {
    const c: *u24 = @ptrCast(&w32);
    const s: *i12 = @ptrCast(&w16);
    w32 = x;
    const loaded = @atomicLoad(u24, c, .seq_cst);
    @atomicStore(u24, c, loaded +% 0x010203, .seq_cst);
    @atomicStore(i12, s, @truncate(@as(i32, @bitCast(x))), .unordered);
    const b: *const [4]u8 = @ptrCast(&w32);
    const h: *const [2]u8 = @ptrCast(&w16);
    return @as(u32, b[1]) << 24 | @as(u32, h[0]) << 16 | (loaded & 0xFFFF);
}

/// Bytes written plainly, then an `unordered` load of the signed word.
pub fn unorderedSigned(b0: u8, b1: u8, b2: u8, b3: u8) i32 {
    const b: *[4]u8 = @ptrCast(&wi);
    b.* = .{ b0, b1, b2, b3 };
    return @atomicLoad(i32, &wi, .unordered);
}

pub fn unorderedBool(x: bool) bool {
    @atomicStore(bool, &wb, x, .unordered);
    return @atomicLoad(bool, &wb, .unordered);
}

/// An enum, stored `unordered`: byte 0 of its cell, then the tag loaded again.
pub fn unorderedEnum(x: Mode) u32 {
    @atomicStore(Mode, &we, x, .unordered);
    const b: *const [2]u8 = @ptrCast(&we);
    return @as(u32, b[0]) << 16 | @intFromEnum(@atomicLoad(Mode, &we, .unordered));
}

/// A packed struct, stored `unordered`: byte 0 of its cell, then its fields loaded again.
pub fn unorderedPacked(lo: u12, hi: u20) u32 {
    @atomicStore(Pair, &wp, .{ .lo = lo, .hi = hi }, .unordered);
    const b: *const [4]u8 = @ptrCast(&wp);
    const v = @atomicLoad(Pair, &wp, .unordered);
    return @as(u32, b[0]) << 24 | (v.lo +% (v.hi & 0xFFF));
}

/// A pointer and an optional pointer (null if `none`), stored `unordered`; the loaded ones reach the
/// pointee. The stores come first: a store after a load of another cell is load buffering (ORD-02).
pub fn unorderedPointers(x: u32, none: bool) u32 {
    w32 = x;
    @atomicStore(*u32, &wq, &w32, .unordered);
    @atomicStore(?*u32, &wo, if (none) null else &w32, .unordered);
    const p = @atomicLoad(*u32, &wq, .unordered);
    const o = @atomicLoad(?*u32, &wo, .unordered) orelse return 1;
    p.* +%= 1;
    return o.*;
}

fn writer(c: *u32, x: u32) void {
    @atomicStore(u32, c, x, .unordered);
    @atomicStore(u32, c, x +% 1, .unordered);
}

/// The join makes the thread's last `unordered` store happen before the `unordered` load.
pub fn unorderedJoin(x: u32) !u32 {
    var c: u32 = 0;
    const t = try std.Thread.spawn(.{}, writer, .{ &c, x });
    t.join();
    return @atomicLoad(u32, &c, .unordered);
}

comptime {
    _ = &unorderedWidths;
    _ = &paddedCells;
    _ = &unorderedSigned;
    _ = &unorderedBool;
    _ = &unorderedEnum;
    _ = &unorderedPacked;
    _ = &unorderedPointers;
    _ = &unorderedJoin;
    _ = &storeThenBytes;
    _ = &bytesThenLoad;
    _ = &rmwCarryByte0;
    _ = &casSwap;
    _ = &rmwMax;
    _ = &threadsAdd;
    if (has_futex) _ = &futexNoSleep;
    if (has_futex) _ = &futexTimedOut;
    _ = &heapWord;
}
