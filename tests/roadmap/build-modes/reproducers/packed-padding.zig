//! Constructs that the self-hosted x86_64 backend of Zig 0.14.1 or the C backend compile differently
//! from the language (docs/architecture-audit/2026-12-21-packed-struct-padding-0141-and-c.md).
//! `stage2_rules.py` checks which functions the translator rejects per backend and version. `main`
//! prints what the compiled program computes; the audit records it.
const std = @import("std");

const P24 = packed struct(u24) { a: u8, b: u16 };
const P32 = packed struct(u32) { a: u16, b: u16 };

/// Every field of a struct that started `undefined` is stored: the padding is not.
pub noinline fn structEq(a: u8, b: u16) bool {
    var p: P24 = undefined;
    p.a = a;
    p.b = b;
    const c = p;
    return c == P24{ .a = a, .b = b };
}

/// The struct is read from bytes whose padding is set.
pub noinline fn structEqPtr(p: *const P24) bool {
    return p.* == P24{ .a = 5, .b = 0 };
}

pub noinline fn structCast(p: *const P24) u32 {
    return @as(u24, @bitCast(p.*));
}

pub noinline fn structEq32(a: u16, b: u16) bool {
    var p: P32 = undefined;
    p.a = a;
    p.b = b;
    const c = p;
    return c == P32{ .a = a, .b = b };
}

pub noinline fn mulSat24(a: u24, b: u24) u32 {
    return a *| b;
}

pub noinline fn mulSatI7(a: i7, b: i7) i32 {
    return a *| b;
}

pub noinline fn mulSat32(a: u32, b: u32) u32 {
    return a *| b;
}

pub noinline fn addSat24(a: u24, b: u24) u32 {
    return a +| b;
}

pub noinline fn reverseI72(a: i72) bool {
    return @bitReverse(a) < 0;
}

pub noinline fn swapI72(a: i72) bool {
    return @byteSwap(a) < 0;
}

pub noinline fn reverseU72(a: u72) bool {
    return @bitReverse(a) > 1;
}

pub noinline fn reverseI64(a: i64) bool {
    return @bitReverse(a) < 0;
}

pub noinline fn reverseI128(a: i128) bool {
    return @bitReverse(a) < 0;
}

pub fn main() void {
    const p = std.debug.print;
    var word: u32 = 0x01000005;
    var one: i64 = 1;
    _ = .{ &word, &one };
    p("structEq {} {} {}\n", .{ structEq(1, 2), structEqPtr(@ptrCast(&word)), structEq32(1, 2) });
    p("structCast 0x{x}\n", .{structCast(@ptrCast(&word))});
    p("mulSat 0x{x} {d} 0x{x}\n", .{ mulSat24(0xffffff, 2), mulSatI7(63, 2), mulSat32(0xffffffff, 2) });
    p("addSat 0x{x}\n", .{addSat24(0xffffff, 2)});
    p("reverse {} {} {} {}\n", .{ reverseI72(one), reverseU72(@intCast(one)), reverseI64(one), reverseI128(one) });
    p("swap {}\n", .{swapI72(one << 7)});
}
