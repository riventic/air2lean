//! F02 probe (docs/architecture-audit/2026-12-08-libm-fold.md): one `@log` of one f32 value has
//! two results in one -OReleaseSafe binary. LLVM folds the call whose argument it can propagate
//! with the compiler host's `(float)log((double)c)`; the other call runs the target's `logf`.
//! `same` is the translated function (exported with the patched compiler; `pub export`), `main`
//! runs it on a run-time copy of the constant and prints both results.
//! Recorded with this file (-OReleaseSafe): 0.17.1 aarch64-macos, 0.14.1 and 0.17.1 x86_64-linux
//! (Docker):
//!   same=false runtime=0xbfe249a4 folded=0xbfe249a3
//! `same` alone also gave `false` on 0.14.1-0.17.1 x86_64-linux and aarch64-linux (Docker) and on
//! 0.16.0 aarch64-macos.
//! Debug prints `same=true` (no folding).
const std = @import("std");

var seed: u32 = 0x3e2ecae1;

/// Each call is one `Zig.Float.libmCall .log`; the model once made both one function of the value.
pub export fn same(x: f32) bool {
    var v: f32 = @bitCast(@as(u32, 0x3e2ecae1));
    _ = &v;
    const a: u32 = @bitCast(@log(x));
    const b: u32 = @bitCast(@log(v));
    return a == b;
}

/// The same through one AIR call site: `lg` is one AIR function that LLVM inlines twice.
fn lg(x: f32) f32 {
    return @log(x);
}

noinline fn viaOneSite(x: f32) [2]u32 {
    var v: f32 = @bitCast(@as(u32, 0x3e2ecae1));
    _ = &v;
    return .{ @bitCast(lg(x)), @bitCast(lg(v)) };
}

pub fn main() void {
    const p: *volatile u32 = &seed;
    const x: f32 = @bitCast(p.*);
    const r = viaOneSite(x);
    std.debug.print("same={} runtime=0x{x:0>8} folded=0x{x:0>8}\n", .{ same(x), r[0], r[1] });
}
