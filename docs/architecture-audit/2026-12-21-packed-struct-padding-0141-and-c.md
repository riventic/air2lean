# Packed struct padding, `*|` and signed byte swaps on the 0.14.1 self-hosted and the C backend

Status: fixed (fail closed: rejected). Scope: `stage2_x86_64` at Zig 0.14.1 and `stage2_c` at every
version. Both are translated only with `--allow-unqualified-build-mode`; under it the translator
gave these constructs the language's result, which the program does not compute. The LLVM backend is
right on every input below at 0.14.1, 0.15.2, 0.16.0 and 0.17.1, and the self-hosted x86_64 backend
from 0.15.2.

Reproducer: `tests/roadmap/build-modes/reproducers/packed-padding.zig`, run natively on
x86_64-linux; Debug and ReleaseSafe agree.

| Input | Model and LLVM | x86_64 0.14.1 | C 0.14.1, 0.15.2 | C 0.16.0 | C 0.17.1 |
|---|---|---|---|---|---|
| `==` on a `packed struct(u24)` that started `undefined`, every field stored | `true` | `false` | `false` | `true` | `true` |
| `==` on one read from the bytes `0x01000005`, with the struct of `5` | `true` | `false` | `false` | `false` | `false` |
| `@bitCast` of that one to `u24` | `5` | `5` | `0x1000005` | `0x1000005` | `5` |
| `@as(u24, 0xffffff) *\| 2` | `0xffffff` | `0x1fffffe` | right | right | right |
| `@as(i7, 63) *\| 2` | `63` | `126` | right | right | right |
| `@bitReverse(@as(i72, 1)) < 0` | `true` | right | `false` | `false` | right |
| `@byteSwap(@as(i72, 0x80)) < 0` | `true` | right | `false` | `false` | right |

## Rules

- **Packed struct values.** `Dialect.masksPackedStruct` is false for 0.14.1 `stage2_x86_64` and for
  every backend other than LLVM and `stage2_x86_64`. `CheckCtx.checkPaddedPackedStruct` rejects every
  instruction that yields or takes a value of a packed struct whose backing integer has padding bits.
  Whether the padding is dirty depends on the value's history, so the rule is on the type. A pointer
  to a field stays accepted: it reads the field out of the host integer.
- **`*|`.** `airMulSat` (`src/arch/x86_64/CodeGen.zig`, 0.14.1) computes the limits from the bit size
  of the register, so exactly the register widths are right: `Dialect.mulSatLowered` accepts 8, 16,
  32 and 64 bits (above 64 bits `intMulLowered` rejects already). `airAddSat` and `airSubSat` use the
  type's own limits.
- **Signed `@byteSwap` and `@bitReverse`.** `zig_byte_swap_i128` and `zig_bit_reverse_i128`
  (`stage1/zig.h`, up to 0.16.0) reinterpret the unsigned result, so a signed result of 65 to 127
  bits is not sign-extended: `Dialect.permuteSignExtended`. `i128` has no bits to extend; unsigned
  types and widths up to 64 bits are right.

`test_packed_padding_rejected` (`tests/roadmap/build-modes/stage2_rules.py`) checks, per backend and
version, which of the reproducer's 13 functions are rejected, and that all are accepted when the
same AIR names `stage2_llvm`.

No run of either backend is recorded at these versions (`assurance/build-mode-runs`).
