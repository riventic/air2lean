# LLVM: a `select` without fast-math flags takes `nsz` and `nnan` from its `fcmp`, so it returns the other zero

> **DRAFT. Not filed upstream.** Filing requires the maintainer's decision. Found while
> checking flagged compares for F03 ([docs/research/F03.md](../research/F03.md)).
> Whether LLVM already tracks or has fixed this was not looked up. Do that before filing.

## Summary

`nsz` on an `fcmp` says that the sign of a zero **operand of the compare** is insignificant. The compare gives
the same result for both zeros, so the flag allows nothing there. A `select` without `nsz` has to return the arm
that the condition selects, bit for bit. Several folds read the flags of the compare as if the select had
them, and return the zero of the other sign. With `nnan` alone, and no `nsz` anywhere, the x86 and AArch64
back ends do it too: `olt` becomes `SETLT` ("don't care"), which the minimum and maximum folds accept without a
test for zeros.

## Reproducer

```llvm
define double @pos(double %x) {
  %c = fcmp nsz ogt double %x, 0.000000e+00
  %r = select i1 %c, double %x, double -0.000000e+00
  ret double %r
}
define double @zero(double %x) {
  %c = fcmp nsz oeq double %x, 0.000000e+00
  %r = select i1 %c, double -0.000000e+00, double %x
  ret double %r
}
define double @min(double %x, double %y) {
  %c = fcmp nnan olt double %x, %y
  %r = select i1 %c, double %x, double %y
  ret double %r
}
define double @minle(double %x, double %y) {
  %c = fcmp nnan ole double %x, %y
  %r = select i1 %c, double %x, double %y
  ret double %r
}
```

Compiled with `zig cc -O2 -c f.ll` (the Clang and LLVM of each Zig release) and called from C:

| Call | Required | aarch64: 19.1.7 | 20.1.2 | 21.1.0 | 22.1.8 | x86_64: all four |
|---|---|---|---|---|---|---|
| `pos(+0.0)` | `-0.0` | **`+0.0`** | **`+0.0`** | `-0.0` | `-0.0` | `-0.0` |
| `zero(+0.0)` | `-0.0` | `-0.0` | `-0.0` | `-0.0` | **`+0.0`** | `-0.0` |
| `min(-0.0, +0.0)` | `+0.0` | **`-0.0`** | **`-0.0`** | **`-0.0`** | **`-0.0`** | `+0.0` |
| `minle(-0.0, +0.0)` | `-0.0` | `-0.0` | `-0.0` | `-0.0` | `-0.0` | **`+0.0`** |
| `minle(+0.0, -0.0)` | `+0.0` | `+0.0` | `+0.0` | `+0.0` | `+0.0` | **`-0.0`** |

`pos` with `nnan nsz` returns `+0.0` on x86_64 with 19.1.7 as well.

## Where

The table of places and lines is in E6 of
[docs/architecture-audit/2026-12-08-f03-envelope.md](../architecture-audit/2026-12-08-f03-envelope.md).
`InstCombineSelect.cpp` has the comment "FIXME: The FMF should propagate from the select, not the fcmp".
LLVM 21 stopped taking `nsz` in `ValueTracking` and `InstCombine`; the DAG combiner, the AArch64 `SELECT_CC`
folds and the `nnan` case remain in 22.1.8.

## Impact on air2lean

None on translated programs: the translator rejects every flagged operation. The fast-math model is
`.illegal` for a flagged compare of two values that can both be a zero (`Float.fastCmp`). If LLVM fixes all of
these places, the guard can go for the versions that have the fix.
