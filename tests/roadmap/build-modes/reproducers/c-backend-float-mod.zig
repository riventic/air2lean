//! The C backend's float `@mod` is not the LLVM lowering the model stated for it
//! (docs/architecture-audit/2026-12-17-backend-optin-llvm-semantics.md). zig.h's `zig_mod_f64` is
//! `a - @divFloor(a, b) * b`, rounded twice. Zig 0.17.1, aarch64-macos:
//!   zig run -OReleaseSafe c-backend-float-mod.zig
//!     7e37e43c8800759c 401c000000000000 3ff0000000000000   (@mod(1e300, 7.0) = 1.0)
//!   zig build-exe -ofmt=c -OReleaseSafe -femit-bin=m.c c-backend-float-mod.zig
//!   zig cc -O1 -I "$(dirname "$(command -v zig)")/lib" m.c -o m -lm && ./m
//!     7e37e43c8800759c 401c000000000000 0                  (0.0)
const std = @import("std");

noinline fn modF64(a: f64, b: f64) f64 {
    return @mod(a, b);
}

pub fn main() void {
    const cases = [_][2]f64{ .{ 1e300, 7.0 }, .{ 1e20, 0.1 }, .{ -1e17, 3.0 } };
    for (cases) |c| {
        const a = @as(*const volatile f64, &c[0]).*;
        const b = @as(*const volatile f64, &c[1]).*;
        const r = modF64(a, b);
        std.debug.print("{x} {x} {x}\n", .{ @as(u64, @bitCast(a)), @as(u64, @bitCast(b)), @as(u64, @bitCast(r)) });
    }
}
