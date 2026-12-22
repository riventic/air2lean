//! Zig 0.14.1, self-hosted x86_64 backend (`-fno-llvm`, x86_64-linux, `-mcpu=baseline`), Debug
//! and ReleaseSafe. The binary differs from the model, so the translator rejects both functions on
//! the stage2_x86_64 profile (`Dialect.masksPackedStruct`, `Dialect.mulSatLowered`):
//!
//!   eqP(1, 2)             model true      binary false      (0.15.2: true)
//!   mulSat(0xffffff, 2)   model 0xffffff  binary 0x1fffffe  (0.15.2: 0xffffff)
//!
//! `eqP` compares the padding byte of the `u24` backing integer; `mulSat` leaves the result
//! unsaturated in the padding bits. So 0.14.1 `stage2_x86_64` AIR is not qualified.

const std = @import("std");

const P = packed struct(u24) { a: u8, b: u16 };

pub fn eqP(x: u8, y: u16) bool {
    var p: P = undefined;
    p.a = x;
    p.b = y;
    return p == P{ .a = x, .b = y };
}

pub fn mulSat(a: u24, b: u24) u32 {
    return a *| b;
}

pub fn main() void {
    var x: u8 = 1;
    var y: u16 = 2;
    var a: u24 = 0xffffff;
    var b: u24 = 2;
    std.mem.doNotOptimizeAway(&x);
    std.mem.doNotOptimizeAway(&y);
    std.mem.doNotOptimizeAway(&a);
    std.mem.doNotOptimizeAway(&b);
    std.debug.print("eqP={} mulSat=0x{x}\n", .{ eqP(x, y), mulSat(a, b) });
}
