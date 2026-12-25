# Draft upstream bug: compiler_rt's `f64` `@log2` and `@log10` are wrong in the seventh decimal at subnormal operands (0.14.1 to 0.17.1)

Status: draft, not filed (a row for the issue #131 table). Target: ziglang/zig (`log2_f64` in
`lib/compiler_rt/log2.zig` and `log10_f64` in `lib/compiler_rt/log10.zig`; `log` in `lib/compiler_rt/log.zig` up to
0.15.2). Observed natively with stock Zig 0.14.1, 0.15.2, 0.16.0 and 0.17.1. air2lean finds it with
`tests/roadmap/libm-contract/bounds.py`.

## Summary

Both functions scale a subnormal operand by `2^54` and take the high word of the product, but the low word of the
operand before the scaling:

```zig
var ix: u64 = @bitCast(x);
...
    // subnormal, scale x
    k -= 54;
    x *= 0x1.0p54;
    hx = @intCast(@as(u64, @bitCast(x)) >> 32);
...
ix = (@as(u64, hx) << 32) | (ix & 0xFFFFFFFF); // `ix` is still the operand before the scaling
x = @bitCast(ix);
```

musl's `log2.c` and `log10.c`, from which the files are ported, write the product back to the union (`u.f = x;`) before they
read either word. So the low 32 bits of the significand are wrong, and the result is off by up to `2^-20 / ln 2`, or `10^-6`:
about 5 million units in the last place. The `f32` functions have one word and are right.

0.14.1 and 0.15.2 have the same lines in `@log` for `f64`. 0.16.0 has another algorithm there. 0.14.1's `@log` has a
second error, in the exponent, at such operands.

## Reproducer

```zig
const std = @import("std");

pub fn main() void {
    var bits: u64 = 0x4ff5281570; // subnormal, about 2^-1035.68
    const p: *volatile u64 = &bits;
    const x: f64 = @bitCast(p.*);
    std.debug.print("{x} {x} {x}\n", .{
        @as(u64, @bitCast(@log2(x))), @as(u64, @bitCast(@log10(x))), @as(u64, @bitCast(@log(x))),
    });
}
```

```
$ zig build-exe -target aarch64-linux -fllvm log2.zig && ./log2
0.14.1: c0902eb720810ee9 c0737c5389e7bc0f c0875427ceb27d48
0.15.2: c0902eb720810ee9 c0737c5389e7bc0f c0866f05ddc4fd4a
0.16.0: c0902eb720810ee9 c0737c5389e7bc0f c0866f05de24f585
0.17.1: c0902eb720810ee9 c0737c5389e7bc0f c0866f05de24f585
```

## Expected

`c0902eb720c64925 c0737c538a3b17c1 c0866f05de24f585`. (`LibmClient.log2_f64_subnormal` and `LibmClient.log10_f64_subnormal`
prove from the first two results that the routines are not faithful.)

## Suggested fix

`ix = @bitCast(x); hx = @intCast(ix >> 32);` after the scaling.

## Issue #131 row

| Version | Area | Bug | Draft |
|---|---|---|---|
| 0.14.1 to 0.17.1 | compiler_rt | `f64` `@log2` and `@log10` (up to 0.15.2 also `@log`) use the unscaled low word of a subnormal operand: an error up to `10^-6` | `docs/upstream/compiler-rt-log-f64-subnormal.md` |
