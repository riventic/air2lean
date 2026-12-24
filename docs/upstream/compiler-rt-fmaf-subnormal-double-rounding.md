# Draft upstream bug: compiler_rt's `fmaf` rounds a subnormal result twice (0.14.1–0.17.1)

Status: draft, not filed (a row for the issue #131 table). Target: ziglang/zig
(`lib/compiler_rt/fma.zig`, `fma_f32`). Observed natively with stock Zig 0.14.1, 0.15.2, 0.16.0 and
0.17.1 on x86_64-linux at `-mcpu=baseline`, and on wasm32, which has no fused instruction. air2lean's
`compiler-rt` mode reproduces it (`Zig.Float.fmaRt`, `Zig.Float.fmaRt017`;
`tests/roadmap/wasm-correspondence`, the `cases` of `f32_fma`).

## Summary

`fma_f32` computes `x * y + z` in `f64` and rounds the sum to `f32`. The sum can need more than 53
bits, so it is rounded twice. 0.17.1 corrects the case where the `f64` sum lies at an `f32` midpoint:

```zig
if ((u & 0x1FFFFFFF) != 0x10000000 or e == 0x7FF or (xy_z - xy == z and xy_z - z == xy)) {
    return @floatCast(xy_z);
}
```

The mask is the midpoint of a normal result, whose last place is bit 29 of the `f64`. A subnormal
`f32` has fewer significant bits: its midpoint is a higher bit, the test does not see it, and
`@floatCast` rounds the tie to even although the exact sum lies on one side of it. Before 0.17.1 a
normal result has the same error.

## Reproducer

```zig
const std = @import("std");

noinline fn fma(x: f32, y: f32, z: f32) f32 {
    return @mulAdd(f32, x, y, z);
}

pub fn main() void {
    var z: f32 = @bitCast(@as(u32, 0x00400001));
    const x: f32 = @bitCast(@as(u32, 0x1a000001)); // 2^-75 * (1 + 2^-23)
    const y: f32 = @bitCast(@as(u32, 0x19fffffe)); // 2^-75 * (1 - 2^-23)
    const r = fma(x, y, @as(*volatile f32, &z).*);
    std.debug.print("{x:0>8}\n", .{@as(u32, @bitCast(r))});
}
```

```
$ zig build-exe -OReleaseSafe -target x86_64-linux -mcpu=baseline fmaf.zig    # 0.17.1
00400002
$ zig build-exe -OReleaseSafe -target x86_64-linux -mcpu=haswell fmaf.zig     # vfmadd
00400001
```

## Expected

`00400001`. The product is `2^-150 * (1 - 2^-46)`, just below half of the last place `2^-149`, so the
nearest `f32` to the sum is `z`. The `f64` sum is the midpoint `z + 2^-150`, and the tie goes to the
even `00400002`.

## Suggested fix

Test the midpoint at the last place of the result: for an `f64` exponent below `0x3ff - 126`, the
mask and the midpoint move up by the difference. The correction by one `f64` unit then decides the
second rounding as in the normal case.

## Issue #131 row

| Version | Area | Bug | Draft |
|---|---|---|---|
| 0.14.1–0.17.1 | compiler_rt `fmaf` | a subnormal result is rounded twice, one unit in the last place off | `docs/upstream/compiler-rt-fmaf-subnormal-double-rounding.md` |
