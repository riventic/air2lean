# Draft upstream bug: compiler_rt's `fma` returns the addend unrounded when it is a power of two (0.17.1)

Status: draft, not filed (a row for the issue #131 table). Target: ziglang/zig
(`lib/compiler_rt/fma.zig`, `fma_f64` and `fma_f128`). Observed natively with stock Zig 0.17.1: `f64`
on x86_64-linux at `-mcpu=baseline`, `f128` there, at `-mcpu=haswell` and on aarch64-macos.
0.14.1, 0.15.2 and 0.16.0 give the correct result. air2lean's `compiler-rt` mode reproduces both
versions (`Zig.Float.fmaRt017`, `Zig.Float.fmaRt`; `tests/roadmap/compiler-rt-floats`).

## Summary

0.17.1 added an early return for an addend far larger than the product:

```zig
var spread = ex + ey - ez;
if (spread < -53) return z;   // fma_f128: -113
```

`frexp` gives `|z| = |zs| * 2^ez` with `|zs|` in `[0.5, 1)` and `|x * y| < 2^(ex + ey)`. When `|z|` is
a power of two (`|zs| = 0.5`), the floats just below `|z|` are `2^(ez - 54)` apart, so a product of the
other sign larger than `2^(ez - 55)` changes the rounded sum. At `spread == -54` the product can be
anything below `2^(ez - 54)`, so `z` is then up to one unit in the last place off.

## Reproducer

```zig
const std = @import("std");

noinline fn fma(comptime T: type, x: T, y: T, z: T) T {
    return @mulAdd(T, x, y, z);
}

pub fn main() void {
    var z: f64 = -0x1p55;
    var z128: f128 = -0x1p115;
    const r = fma(f64, 1.5, 1.5, @as(*volatile f64, &z).*);
    const r128 = fma(f128, 1.5, 1.5, @as(*volatile f128, &z128).*);
    std.debug.print("{x} {x}\n", .{ @as(u64, @bitCast(r)), @as(u128, @bitCast(r128)) });
}
```

```
$ zig build-exe -OReleaseSafe -target x86_64-linux -mcpu=baseline fma.zig
0.16.0: c35fffffffffffff c071ffffffffffffffffffffffffffff
0.17.1: c360000000000000 c0720000000000000000000000000000
```

## Expected

The 0.16.0 line. The exact `f64` sum is `-(2^55 - 2.25)`; its neighbours are `-2^55` and
`-(2^55 - 4)`, and the second is nearer.

## Suggested fix

Return early one exponent later: `spread < -54` and `spread < -114`. There `|x * y| < 2^(ez - 55)`,
below half a unit on either side of `z`. The general path handles `spread == -54`: 0.16.0 used it.

## Issue #131 row

| Version | Area | Bug | Draft |
|---|---|---|---|
| 0.17.1 | compiler_rt `fma`, `fmaq` | an addend that is a power of two is returned although the product changes the rounded sum | `docs/upstream/compiler-rt-fma-power-of-two-addend.md` |
