# Draft upstream bug: compiler_rt's `f80` and `f128` `@sin`, `@cos` and `@tan` lose half their digits at large operands (0.16.0, 0.17.1)

Status: draft, not filed (a row for the issue #131 table). Target: ziglang/zig
(`lib/compiler_rt/rem_pio2l.zig`, `rem_pio2l`). Observed natively with stock Zig 0.16.0 and 0.17.1 on
aarch64-macos. 0.14.1 and 0.15.2 compute both formats in `f64`, so they have other errors. air2lean
finds it with `tests/roadmap/libm-contract/bounds.py`; it claims no bound for these functions.

## Summary

Operands from about `2^25` (`f80`) and `2^45` (`f128`) take the path of `rem_pio2_large`, which
returns the reduced operand as `ty: [ny]f64`. The path adds the parts in `f64`:

```zig
var w: f64 = ty[1];
if (impl.ny == 3) {
    w += ty[2];
}
const r = ty[0] + w;
w -= r - ty[0];
```

musl's `__rem_pio2l.c`, from which the file is ported, has `long double r, w`. With `f64` the head
`y[0]` keeps 53 bits and the tail `y[1]` is as large as `2^-53 * |y[0]|`. The kernels (`__sinl`, `__cosl`,
`__tanl`) take the tail to first order only, because they expect it below the last place of `y[0]`.
The results are off by up to about 75 units in the last place (`f80` `@sin`), 180 (`f80` `@tan`),
4 * 10^16 (`f128` `@sin`) and 9 * 10^16 (`f128` `@tan`), so an `f128` result has about 60 correct bits.

## Reproducer

```zig
const std = @import("std");

pub fn main() void {
    var x: f80 = 0x1.5920931ecc52fp36;
    var y: f128 = 0x1.95ad8a8f1e5b948f158692p58;
    const a: *volatile f80 = &x;
    const b: *volatile f128 = &y;
    std.debug.print("{x}\n{x}\n", .{ @as(u80, @bitCast(@sin(a.*))), @as(u128, @bitCast(@sin(b.*))) });
}
```

```
$ zig run -fllvm sin.zig
0.16.0, 0.17.1: bffec515980dc08a0106 bffc8927988835bce132cc94d6df6c2c
```

## Expected

`bffec515980dc08a00ff` and `bffc8927988835bce132dd388318584c`, the floats nearest to the exact values
(multi-precision reference of `tests/roadmap/libm-contract/native.py`).

## Suggested fix

`var w: T = ty[1];`. Then `r` is a `T` too. With this one change to the library of 0.17.1 the
reproducer prints the expected values.

## Issue #131 row

| Version | Area | Bug | Draft |
|---|---|---|---|
| 0.16.0, 0.17.1 | compiler_rt `rem_pio2l` | `f80` and `f128` `@sin`, `@cos`, `@tan` of large operands reduce in `f64` and lose up to half the digits | `docs/upstream/compiler-rt-extended-trig-reduction.md` |
