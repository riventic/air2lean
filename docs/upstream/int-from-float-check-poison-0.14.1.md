# Draft upstream note: Zig 0.14.1's `@intFromFloat` safety check reads a poison value

Status: draft, **not filed**. Found by the Q01 fuzzer (`lang`/`ext` profiles, 2026-12-09 campaign
on Zig 0.14.1; docs/fuzzing.md). Zig 0.14.1 only, LLVM backend. **Fixed upstream in 0.15**: Sema
emits `int_from_float_safe`, whose check comes before the conversion (docs/floats.md).

## Summary

With runtime safety on, `@intFromFloat(x)` of a float whose integer part does not fit the result
type is meant to panic with `integerPartOutOfBounds`. Zig 0.14.1's Sema converts first and checks
the round trip afterwards (`zirIntFromFloat`, `src/Sema.zig`):

```zig
const result = try block.addTyOp(.int_from_float, dest_ty, operand);
if (block.wantSafety()) {
    const back = try block.addTyOp(.float_from_int, operand_ty, result);
    const diff = try block.addBinOp(.sub, operand, back);
    const ok = (diff < 1.0) and (diff > -1.0);
    try sema.addSafetyCheck(block, src, ok, .integer_part_out_of_bounds);
}
```

The LLVM backend lowers `int_from_float` to `fptosi`/`fptoui`, which give `poison` for an
out-of-range operand. The check then branches on a value derived from `poison`, so the optimizer
may assume the conversion was in range and delete the check, as with `@shrExact`
([shr-exact-check-poison.md](shr-exact-check-poison.md)).

## Observed (x86_64-linux, `-OReleaseSafe`)

On the Q01 harness, an out-of-range `@intFromFloat` in a 0.14.1 build panics with the right check
on some programs, panics later with another check on others (`divideByZero`,
`reachedUnreachable`, `incorrectAlignment`, `shlOverflow`), and segfaults on others (ext seed 3,
lang seed 45): the program goes on with the converted garbage. Every later version panics with
`integerPartOutOfBounds` on the same programs.

## Effect on air2lean

None on soundness: the model gives `.illegal` for 0.14.1's `int_from_float` of an out-of-range
value (docs/floats.md), the strongest outcome. The fuzzer's reference treats the case as
unchecked illegal behaviour on 0.14.1 (`zig_gen.py` `LEGACY_CHECKS`).
