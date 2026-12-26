//! Constructs that Zig's self-hosted x86_64 backend compiles differently from the language
//! (docs/architecture-audit/2026-12-21-stage2-padding-and-shl-sat.md). `stage2_rules.py` checks that
//! the translator rejects each `bad` function under a stage2_x86_64 profile and accepts it under
//! stage2_llvm, and that it accepts each `ok` function under both. `main` prints what the
//! compiled program computes; the audit records its output per version and backend.
const std = @import("std");

const P24 = packed struct(u24) { a: u8, b: u16 };
const U24 = packed union { x: u24, s: P24 };
const U32 = packed union { x: u32, y: u32 };
const E24 = enum(u24) { a, _ };
const S8 = packed struct(i8) { x: i8 };

var cell: u24 = 0;
var cell32: u32 = 0;
var word: u32 = 0;
var small: S8 = .{ .x = 0 };

pub noinline fn badShlImm(a: i64) i64 {
    return a <<| 32;
}

pub noinline fn badShl(a: u8, k: u8) u8 {
    return a <<| k;
}

/// The RMW and the load of the cell are in different functions: only the cell's type shows that
/// the load can get a carry of the RMW in its padding.
pub noinline fn badRmw(v: u24) void {
    _ = @atomicRmw(u24, &cell, .Add, v, .seq_cst);
}

pub noinline fn badLoad() u32 {
    return @atomicLoad(u24, &cell, .seq_cst);
}

pub noinline fn badLoadEnum() u32 {
    return @intFromEnum(@atomicLoad(E24, @as(*const E24, @ptrCast(&word)), .seq_cst));
}

/// A union with every field stored, copied: its padding is still that of `undefined`.
pub noinline fn badUnionCopy(a: u8) U24 {
    var u: U24 = undefined;
    u.s.a = a;
    u.s.b = 0;
    const c = u;
    return c;
}

pub noinline fn badUnionField(u: U24) u32 {
    return u.x;
}

pub noinline fn badUnionPtr(u: *const U24) u32 {
    return u.x;
}

pub noinline fn badUnionCast(u: U24) u32 {
    return @as(u24, @bitCast(u));
}

/// No padding: the backend orders the cell by its signed backing integer, LLVM by its bits.
pub noinline fn badPackedMax(v: S8) void {
    _ = @atomicRmw(S8, &small, .Max, v, .seq_cst);
}

pub noinline fn badPackedMin(v: S8) void {
    _ = @atomicRmw(S8, &small, .Min, v, .seq_cst);
}

pub noinline fn okPackedAdd(v: S8) void {
    _ = @atomicRmw(S8, &small, .Add, v, .seq_cst);
}

pub noinline fn okRmw(v: u32) u32 {
    _ = @atomicRmw(u32, &cell32, .Add, v, .seq_cst);
    return @atomicLoad(u32, &cell32, .seq_cst);
}

pub noinline fn okStore(v: u24) void {
    @atomicStore(u24, &cell, v, .seq_cst);
}

pub noinline fn okUnion(a: u32) u32 {
    const u: U32 = .{ .y = a };
    return u.x;
}

pub noinline fn okShl(a: u32, k: u5) u32 {
    return a << k;
}

pub fn main() void {
    const p = std.debug.print;
    var five: u8 = 5;
    var one: i64 = 1;
    _ = .{ &five, &one };
    p("shl 0x{x}\n", .{badShlImm(one)});
    p("shl8 0x{x}\n", .{badShl(five, 7)});
    okStore(0xffffff);
    badRmw(1);
    p("rmw 0x{x}\n", .{badLoad()});
    word = 0x01000005;
    p("enum 0x{x}\n", .{badLoadEnum()});
    const u = badUnionCopy(five);
    p("field 0x{x}\n", .{badUnionField(u)});
    p("ptr 0x{x}\n", .{badUnionPtr(&u)});
    p("cast 0x{x}\n", .{badUnionCast(u)});
    okPackedAdd(.{ .x = -1 });
    badPackedMax(.{ .x = 1 });
    p("max {}\n", .{small.x});
    small = .{ .x = -1 };
    badPackedMin(.{ .x = 1 });
    p("min {}\n", .{small.x});
    p("ok 0x{x} 0x{x} 0x{x}\n", .{ okRmw(5), okUnion(5), okShl(5, 3) });
}
