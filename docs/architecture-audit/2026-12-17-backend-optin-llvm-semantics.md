# Backend opt-in gave every backend the LLVM lowering (2026-12-17)

**Severity: low** (reachable only under `--allow-unqualified-build-mode`, which the generated header
records; no qualified claim was affected).

## Finding

`BuildProfile.collect` admitted any string as `profile.backend`, and under
`--allow-unqualified-build-mode` the translator gave a profile of any backend the meaning the model
states for the LLVM backend wherever no lowering selector of `Dialect` named that backend. A float
`@mod` was one such operation: `Emit.lean` emitted `Zig.Float.mod` (`a < 0 ? rem(rem(a, b) + b, b) :
rem(a, b)`, the LLVM lowering) for every backend except `stage2_x86_64`, which was rejected.

**Counterexample (native run).** The C backend's `@mod` is zig.h's
`zig_mod_f64(a, b) = a - zig_floor_f64(a / b) * b`, rounded twice. Zig 0.17.1, aarch64-macos,
[`c-backend-float-mod.zig`](../../tests/roadmap/build-modes/reproducers/c-backend-float-mod.zig):

| `a` | `b` | LLVM build (= the model's `Zig.Float.mod`) | C backend build |
| --- | --- | --- | --- |
| `1e300` (`0x7e37e43c8800759c`) | `7.0` | `1.0` (`0x3ff0000000000000`) | `0.0` |
| `1e20` | `0.1` | `0x3fb5ba7da6f389f0` | `0.0` |
| `-1e17` | `3.0` | `2.0` | `0.0` |

A `stage2_c` profile with such a `@mod`, translated with the opt-in, stated the left value where the
binary computes the right one.

The self-hosted x86_64 backend computes a third lowering (`r = fmod(a, b)`, plus `b` once when
`r`'s sign bit differs from `b`'s and `r` is not a zero; docs/build-modes.md §stage2_x86_64).

## Fix

One selector per backend-specific lowering, matched exhaustively on the backend:

- `Dialect.backendKind` reads the profile's backend as a `Backend` (`llvm`, `x86_64`, `c`, `wasm`,
  `unrecorded`, `legacy`); `BuildProfile.collect` rejects a backend string that is not one of Zig's
  code generators (`Target.zigBackends`, `std.builtin.CompilerBackend` of 0.14.1–0.17.1) by name.
- Every lowering selector (`floatModLowering?`, `mulAddLowering?`, `intPadding`,
  `packedVectorLanes`, `stridedVectorLanes`, `misplacesEuPayload`, `signExtendsNarrowUnionFields`,
  …) matches on `Backend` exhaustively, so a new kind must be answered by each, and returns `none`
  (or its fail-closed value) for a backend without evidence. `Check` rejects the operation then:
  `CheckCtx.checkFloatMod` (float `@mod`), `checkMulAdd` (`@mulAdd` at any width on an unrecorded
  backend; before, only `f16` from 0.17.1), `checkPaddedStorage`, the vector layout checks,
  `checkLlvmPayloadConstant` (now also for an unrecorded backend) and `checkStage2Backend` (a
  signed packed-union field narrower than a register; before, only on `stage2_x86_64`).
- The float `@mod` lowering is `Dialect.floatModLowering?`: `.select` (LLVM, legacy), `.addOnce`
  (`stage2_x86_64`, `Zig.Float.modAddOnce`), `none` otherwise.

Tests: `tests/roadmap/build-modes/stage2_rules.py` (`test_float_mod_lowering_per_backend`,
`test_float_mod_rejected_without_a_lowering`, `test_unknown_backend_rejected`,
`test_rejected_on_stage2_accepted_on_llvm`); mutants `stage2-mod-emitted-as-llvm`,
`float-mod-any-backend`, `narrow-union-field-any-backend` (`tests/roadmap/build-modes/mutations.py`).

## What stays open

An operation with no selector is one whose meaning the model takes from Zig's language semantics,
the same for every backend. Where a backend's code generator departs from those semantics for an
operation without a selector, only that backend's native runs show it; the self-hosted x86_64
backend has them (docs/build-modes.md), the C, wasm and other backends do not, so their translations
stay unqualified.
