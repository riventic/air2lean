# Zig 0.14.1 self-hosted x86_64: integer multiplication wider than 64 bits

Date: 2026-12-17. Requirement: T06 (build-mode and backend qualification). Severity: high for
a `stage2_x86_64` profile at Zig 0.14.1, which the translator admitted under
`--allow-unqualified-build-mode`; no other profile is affected.

## Finding

Zig 0.14.1's self-hosted x86_64 backend (`-fno-llvm`) multiplies integers of 65 to 128 bits
differently from Zig's semantics, and so from the model:

- `@mulWithOverflow` on `u128` sets the overflow bit when a 64-bit partial product lies in
  `[2^63, 2^64)`, even though the product fits.
- `@mulWithOverflow` on `u65`–`u127` and `i65`–`i127` tests overflow only at 128 bits: an
  overflowing product reports no overflow.
- `*%` on `u65`–`u127` keeps the bits above the width.
- `i128` is right. `*|` above 64 bits compiles only on `i128` (`airMulSat`: `__muloti4` and a
  saturation fix-up); other widths fail with `TODO implement airMulSat`. It was not probed.

A no-throw theorem was therefore not sound for such a binary:

- A program that branches on the overflow bit, or that calls `std.fmt.parseInt(u128, …)`
  (`std.math.mul`, an `@mulWithOverflow` on `u128`), takes a branch the model does not take.
- A checked `*` that the model proves overflow-free panics natively.
- `*%` returns a value outside the type.

### Native rows

The rows below come from x86_64 Linux hardware (`p0`), at `-OReleaseSafe -mcpu=baseline`.
Debug gives the same rows. The model's values are kernel-checked in
`tests/roadmap/build-modes/WideMul0141.lean`.

| # | Operation | Native 0.14.1 `-fno-llvm` | Model, LLVM, 0.15.2 (both backends) |
| --- | --- | --- | --- |
| 1 | `@mulWithOverflow(@as(u128, 1 << 123), 16)` | `0x8000…0`, overflow 1 | `(BitVec.ofNat 128 (2^127), 0)` |
| 2 | `@mulWithOverflow(@as(u128, 2^124 - 1), 16)` | `0xffff…f0`, overflow 1 | `(2^128 - 16, 0)` |
| 3 | `@mulWithOverflow(@as(u128, 1 << 62), 1 << 65)` | `0x8000…0`, overflow 1 | `(2^127, 0)` |
| 4 | `@as(u100, 1 << 99) *% 2` | `0x10000000000000000000000000` | `0` |
| 5 | `std.fmt.parseInt(u128, "8000…0", 16)` | `error.Overflow` | `0x8000…0` |

A wider probe
([`stage2-0141-wide-mul-probe.zig`](../../tests/roadmap/build-modes/reproducers/stage2-0141-wide-mul-probe.zig))
compared 13132 operand pairs per backend:

- Widths: 65, 72, 96, 100, 127 and 128 bits, both signednesses.
- Operands: powers of two, all-ones runs and a mixed word.
- Operations: `@mulWithOverflow` and `*%`.
- Result at 0.14.1: 3074 disagreements, at every width except `i128` (Debug and ReleaseSafe
  identical).
- Result at 0.15.2: no disagreement.

The reproducer is
[`stage2-0141-wide-mul.zig`](../../tests/roadmap/build-modes/reproducers/stage2-0141-wide-mul.zig).
The diff harness met it too: the 0.14.1 stage2 build of `tests/diff/floatops` stopped on its own
`parseInt(u128, …)` of an `f128` operand (`harness panic outside a child: unwrapError`).

## Cause

The lowering is `src/arch/x86_64/CodeGen.zig`, `airMulWithOverflow`, at 0.14.1. It handles a
result of 65 to 128 bits whose operand width is above 64 bits as follows.

- **Unsigned:**
  - It forms the 128-bit product from `mul` (low × low) and two `imul` partial products (high ×
    low). It takes their overflow from `imul`'s `OF`, which is the *signed* 64-bit overflow, so
    a partial product in `[2^63, 2^64)` counts as one (rows 1–3).
  - It never compares the product with the result width, so `u65`–`u127` neither truncate nor
    overflow below 128 bits (row 4).
- **Signed:** it calls compiler_rt's `__muloti4` on `i128` and takes its overflow flag, which is
  right only at 128 bits.

`mul_wrap` of these widths goes through the same register-pair product without truncation
(`airMulDivBinOp`). On ELF, `mul` and `mul_safe` take the new instruction-selection path
(`use_old` is COFF only), and `reduce` with `.Mul` its own lowering; this audit did not analyse
either. Results above 128 bits take another path (a limb loop for unsigned) that it did not
analyse either. Zig 0.15.2 replaced the lowering, and the probe finds it right.

## Decision (fail closed)

`Dialect.intMulLowered bits` is the backend's multiplication table:

- It is false for the self-hosted x86_64 backend at 0.14.1 and any width above 64 bits.
- `CheckCtx.checkIntMul` rejects such a `mul`/`mul_safe`/`mul_wrap`/`mul_sat`/`mul_with_overflow`
  or `reduce` with `.Mul`, scalar or vector lane, with a named diagnostic.
- This rejects `i128`, which is right, and the unanalysed lowerings (`mul`/`mul_safe` on ELF,
  `mul_sat`, `reduce`, widths above 128). That is a conservative over-approximation, allowed
  because the model then says nothing.
- Because std code is translated with the program, `std.fmt.parseInt(u128, …)` is rejected too.

Tests are in `tests/roadmap/build-modes/stage2_rules.py` (`test_wide_mul_rejected_at_0141`). They
use the exports of the reproducer at 0.14.1 (rejected) and at 0.15.2 (accepted). The mutant
`wide-mul-0141-admitted` drops the rejection and is killed by that test.

Upstream draft: [docs/upstream/x86_64-stage2-0.14.1-u128-mul-overflow.md](../upstream/x86_64-stage2-0.14.1-u128-mul-overflow.md)
(fixed in 0.15.2; recorded for the issue #131 table, not filed).
