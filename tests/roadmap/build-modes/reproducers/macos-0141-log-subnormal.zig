//! aarch64-macos at Zig 0.14.1: the native binary links libSystem's `log`, but the differential
//! test's libm oracle is compiler_rt's `log` of that Zig version, whose f64 subnormal scaling
//! reads the unscaled bits (fixed in 0.15.2). The two disagree on every f64 subnormal tried:
//!
//!   x = 0x0000000000000001  native (libSystem, correct) 0xc0874385446d71c3, oracle 0xc0875427f6acad6f
//!   x = 0x000fffffffffffff  native (libSystem, correct) 0xc086232bdd7abcd2, oracle 0xc0874e9c65eceee0
//!
//! On x86_64-linux and aarch64-linux the binary links that compiler_rt routine and agrees with the
//! oracle. The model states no value for `@log` (`Zig.Float.libm` is opaque per profile key,
//! premise MTH-02), so this is a mismatch of the test oracle, not of a modelled value.
//! `floatops.op64` inputs 6903, 6905, 6989 and 6991 (selector 23).
//!
//! `zig build-exe -OReleaseSafe -mcpu=baseline` (also Debug), then run.

const std = @import("std");

pub fn main() void {
    const inputs = [_]u64{ 0x0000000000000001, 0x000fffffffffffff };
    for (inputs) |bits| {
        var b: u64 = bits;
        std.mem.doNotOptimizeAway(&b);
        const x: f64 = @bitCast(b);
        const l: u64 = @bitCast(@log(x));
        std.debug.print("x={x:0>16} log={x:0>16}\n", .{ bits, l });
    }
}
