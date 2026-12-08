//! Probe (docs/architecture-audit/2026-12-08-libm-fold.md, second case): in --float-semantics
//! compiler-rt mode the model of an f64 `@mulAdd` on x86_64 baseline is compiler_rt's `fma`
//! (`Float.fmaRt`), which Zig 0.16.0 returns as NaN for fma(0.25, 0.25, 2^1023). LLVM folds the
//! call whose operands it can propagate exactly (2^1023).
//! Recorded (Zig 0.16.0, -OReleaseSafe -mcpu=baseline, x86_64-linux in Docker):
//!   fmaNan=false runtime-arg=true
//! The model (translation of `fmaNan` with --float-semantics compiler-rt) returns true.
const std = @import("std");

var seed: f64 = 0.25;

pub export fn fmaNan() bool {
    var v: f64 = 0.25;
    _ = &v;
    const r = @mulAdd(f64, v, v, 0x1p1023);
    return r != r;
}

noinline fn fmaNanRt(x: f64) bool {
    const r = @mulAdd(f64, x, x, 0x1p1023);
    return r != r;
}

pub fn main() void {
    const p: *volatile f64 = &seed;
    std.debug.print("fmaNan={} runtime-arg={}\n", .{ fmaNan(), fmaNanRt(p.*) });
}
