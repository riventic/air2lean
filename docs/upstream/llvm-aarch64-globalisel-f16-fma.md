# aarch64 without `fullfp16`: an unoptimized `f16` `@mulAdd` rounds twice (LLVM GlobalISel)

> **DRAFT. Not filed upstream.** Filing requires the maintainer's decision. Found while comparing Zig
> 0.17.1 Debug builds with the model for T06 ([docs/aarch64-abi.md](../aarch64-abi.md#muladd-and-other-cpus)).
> Whether LLVM already tracks or has fixed this was not looked up. Do that before filing.

## Summary

`@mulAdd(f16, a, b, c)` becomes `llvm.fma.f16`, which LLVM's language reference defines as the C
`fma`: one rounding, of the exact `a * b + c`. An aarch64 CPU without `fullfp16` has no `f16` `fmadd`,
so LLVM widens the operands, uses the wider `fmadd` and rounds the result to `f16`. The width decides
whether that is right:

- **`f64`** is right. The exact sum fits in an `f64` unless the product is less than 2^-31 times the
  addend, and then the product is too small to change the rounded `f16`.
- **`f32`** is wrong. The sum of an `f16` product (22 bits) and an `f16` can need more than 24 bits, so
  it is rounded to `f32` and then again to `f16`. When the first rounding lands on the middle between two
  `f16` values, the second one can go the wrong way.

In the LLVM that Zig 0.17.1 ships, SelectionDAG uses `f64` and GlobalISel uses `f32`. aarch64 uses
GlobalISel without optimization (Zig's Debug mode), and falls back to SelectionDAG for a function that
it cannot select. So the result of one operation depends on the optimization level and, in one Debug
binary, on what else is in the function.

Zig 0.14.1 to 0.16.0 use `f32` in every mode: `fmadd s` in both Debug and ReleaseSafe.

## Reproducer

`tests/roadmap/mul-add-lowering/f16_debug.zig`, built with stock Zig 0.17.1
(`zig build-exe -ODebug -fllvm -target aarch64-linux-musl -mcpu=baseline`) and run natively on
aarch64-linux:

```zig
noinline fn plain(a: f16, b: f16, c: f16) f16 {
    return @mulAdd(f16, a, b, c);
}

noinline fn besideShlSat(a: f16, b: f16, c: f16, other: *u32) f16 {
    other.* = other.* <<| 5; // GlobalISel does not select this
    return @mulAdd(f16, a, b, c);
}
```

| `a` `b` `c` (bits) | `plain`, Debug | `besideShlSat`, Debug | both, ReleaseSafe |
| --- | --- | --- | --- |
| `c290` `c47c` `0ffe` | `4b5c` | `4b5b` | `4b5b` |
| `bf80` `74e8` `154e` | `f89a` | `f899` | `f899` |
| `ee40` `b848` `0643` | `6ab0` | `6ab1` | `6ab1` |
| `3e00` `3c01` `8001` | `3e02` | `3e01` | `3e01` |

The last row by hand: `1.5 * (1 + 2^-10) - 2^-24` is just below the middle of `3e01` and `3e02`, so the
result is `3e01`. As an `f32` the sum rounds to that middle, and the tie goes to the even `3e02`.

The code of `plain` is `fcvt s; fcvt s; fcvt s; fmadd s; fcvt h` in Debug, and
`fcvt d; fcvt d; fcvt d; fmadd d; fcvt h` in ReleaseSafe.

## Expected

The `f16` fused result in every mode: GlobalISel widens a scalar `f16` `G_FMA` to `f64`, as
SelectionDAG does. The vector form has the same problem: GlobalISel uses `fmla .4s`.

## Effect on air2lean

The model has no value for an `f16` `@mulAdd` in such a Debug build where the two routes differ
(`Dialect.f16MulAddPerFunction`, `Zig.Float.fmaF16Either`).
