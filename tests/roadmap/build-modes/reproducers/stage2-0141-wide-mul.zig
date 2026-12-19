//! Zig 0.14.1's self-hosted x86_64 backend multiplies integers wider than 64 bits wrongly
//! (docs/architecture-audit/2026-12-17-stage2-0141-u128-mul-overflow.md). Run on x86_64-linux:
//!   zig run -OReleaseSafe -fllvm    -mcpu=baseline stage2-0141-wide-mul.zig
//!   zig run -OReleaseSafe -fno-llvm -mcpu=baseline stage2-0141-wide-mul.zig
//! LLVM (and 0.15.2 with either backend) prints
//!   mulOv=0x80000000000000000000000000000000,0 wrap=0x0 parse=0x80000000000000000000000000000000
//!   mulOvU128=0 parseU128=0x80000000000000000000000000000000
//! 0.14.1 -fno-llvm prints
//!   mulOv=0x80000000000000000000000000000000,1 wrap=0x10000000000000000000000000 parse=error.Overflow
//!   mulOvU128=1 parseU128=0x0
//! The translator rejects each function on a 0.14.1 stage2_x86_64 profile (`Dialect.intMulLowered`).
const std = @import("std");

/// `@mulWithOverflow` on u128: 2^123 * 16 = 2^127 fits, yet the overflow bit is 1.
noinline fn mulOvU128(a: u128, b: u128) u1 {
    const r = @mulWithOverflow(a, b);
    return r[1];
}

/// `*%` on u100: 2^99 * 2 wraps to 0, yet the result keeps bit 100.
noinline fn mulWrapU100(a: u100, b: u100) u100 {
    return a *% b;
}

/// std code is translated with the program: `parseInt(u128, ...)` multiplies by the radix with
/// `std.math.mul`, an `@mulWithOverflow` on u128, and returns error.Overflow for "8000...0".
noinline fn parseU128(s: []const u8) u128 {
    return std.fmt.parseInt(u128, s, 16) catch 0;
}

pub fn main() void {
    var a: u128 = 1 << 123;
    var b: u128 = 16;
    _ = .{ &a, &b };
    const ov = @mulWithOverflow(a, b);
    var c: u100 = 1 << 99;
    _ = &c;
    const w = mulWrapU100(c, 2);
    const s = "80000000000000000000000000000000";
    if (std.fmt.parseInt(u128, s, 16)) |p| {
        std.debug.print("mulOv=0x{x},{d} wrap=0x{x} parse=0x{x}\n", .{ ov[0], ov[1], w, p });
    } else |e| {
        std.debug.print("mulOv=0x{x},{d} wrap=0x{x} parse=error.{s}\n", .{ ov[0], ov[1], w, @errorName(e) });
    }
    std.debug.print("mulOvU128={d} parseU128=0x{x}\n", .{ mulOvU128(a, b), parseU128(s) });
}
