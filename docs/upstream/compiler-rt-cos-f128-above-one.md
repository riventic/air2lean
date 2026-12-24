# Draft upstream bug: compiler_rt's `f128` `@cos` is above 1 at operands between `2^-113` and `2^-112` (0.16.0, 0.17.1)

Status: draft, not filed (a row for the issue #131 table). Target: ziglang/zig
(`lib/compiler_rt/cos.zig`, `cosq` in 0.16.0 and `cos_f128` in 0.17.1). Observed natively with stock Zig 0.16.0 and 0.17.1. 0.14.1 and 0.15.2
compute the function in `f64`. air2lean finds it with `tests/roadmap/libm-contract/mono.py`.

## Summary

For a small operand the routine returns `1.0 + x`:

```zig
if (se < 0x3fff - math.floatMantissaBits(f128)) {
    // raise inexact if x!=0
    return 1.0 + x;
}
```

musl's `cosl.c`, from which the file is ported, has `if (ux.i.se < 0x3fff - LDBL_MANT_DIG)`.
`LDBL_MANT_DIG` is 113 there, the precision with the leading bit, but `math.floatMantissaBits(f128)` is 112, without it.
So the branch also takes the operands with the exponent `-113`. Above `2^-113`, half a unit in the last place
of 1, the sum rounds up to `1 + 2^-112`. The exact cosine is below 1, so the result is not one of its two
neighbours, and the function rises where the cosine falls.

## Reproducer

```zig
const std = @import("std");

pub fn main() void {
    var x: f128 = @bitCast(@as(u128, 0x3f8e0000000000000000000000000001)); // the float after 2^-113
    const p: *volatile f128 = &x;
    std.debug.print("{x}\n", .{@as(u128, @bitCast(@cos(p.*)))});
}
```

```
$ zig run -fllvm cos.zig
0.16.0, 0.17.1: 3fff0000000000000000000000000001
```

## Expected

`3fff0000000000000000000000000000`, that is 1. (`LibmClient.cos_f128_above_one` and
`LibmClient.cos_f128_not_mono` prove from this result that the routine is neither faithful nor monotone.)

## Suggested fix

`math.floatFractionalBits(f128) + 1`, or 113, in place of `math.floatMantissaBits(f128)`.

## Issue #131 row

| Version | Area | Bug | Draft |
|---|---|---|---|
| 0.16.0, 0.17.1 | compiler_rt | `f128` `@cos` gives `1 + 2^-112` at operands between `2^-113` and `2^-112` | `docs/upstream/compiler-rt-cos-f128-above-one.md` |
