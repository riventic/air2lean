//! `f80` arithmetic where the target's lowering of it is not modelled (`Dialect.f80Arith`,
//! docs/architecture-audit/2026-12-17-f80-arithmetic-unmodelled-targets.md). On wasm32 every
//! `f80` op but `@bitCast`, `-x` and `@abs` is compiler_rt soft float, which reads an unnormal as a
//! number (`lt(1, 1 << 63)` is 1 natively, where the x87 reference rules read a NaN: 0) and
//! divides without correct rounding (`div(maxInt(u64), 1 << 63)` has the low word
//! `0xffff_ffff_ffff_fffe`, where the reference rules round to `…ffff`). x86_64 with the CPU
//! feature `soft_float` calls the same routines (`__ltxf2`, `__divxf3`) under LLVM. The translator
//! rejects `lt`, `div` and `narrow` on wasm32 and on x86_64 `+soft_float`, and accepts them on
//! x86_64-linux; `negBits` (sign-bit ops only) and `widen` (an exact widening) are accepted on
//! every target. Exported for wasm32-freestanding, wasm32-wasi, x86_64-linux and x86_64-linux
//! `-mcpu=baseline+soft_float` (exports.json).

/// The `f80` of sign and exponent `0x3fff` (or `exp`) and the 64-bit mantissa word `m`.
fn of(m: u64, exp: u16) f80 {
    return @bitCast(@as(u80, m) | (@as(u80, exp) << 64));
}

/// `x < y` on two `f80` of exponent `0x3fff`: an unnormal (`m < 1 << 63`) is a number to compiler_rt.
pub fn lt(a: u64, b: u64) bool {
    return of(a, 0x3fff) < of(b, 0x3fff);
}

/// The mantissa word of a quotient near the top of the `f80` range: `__divxf3`'s rounding.
pub fn div(a: u64, b: u64) u64 {
    return @truncate(@as(u80, @bitCast(of(a, 0x7ffe) / of(b, 0x3fff))));
}

/// Sign-bit ops only: `@bitCast`, `-x`, `@abs`, `@bitCast`.
pub fn negBits(a: u64) u80 {
    return @bitCast(-@abs(of(a, 0x3fff)));
}

/// The exact widening of an `f64` (`__extenddfxf2`, or the x87 load): admitted on every target.
pub fn widen(a: u64) u80 {
    return @bitCast(@as(f80, @as(f64, @bitCast(a))));
}

/// The rounding narrowing of an `f128` (`__trunctfxf2`): rejected where `f80` is soft float.
pub fn narrow(a: u128) u80 {
    return @bitCast(@as(f80, @floatCast(@as(f128, @bitCast(a)))));
}

comptime {
    _ = &lt;
    _ = &div;
    _ = &negBits;
    _ = &widen;
    _ = &narrow;
}
