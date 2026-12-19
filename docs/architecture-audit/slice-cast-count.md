# A slice of a cast array pointer counted the array's items (2026-12-17)

Found by a Q01 differential probe (lane q01-fuzz2) with the fixed-buffer arena of the generated
lang programs (`docs/fuzzing.md`). This is a wrong model: `.illegal` for a legal program. It was
reachable on `main`, where `Air2Lean/Emit.lean` had the same rule.

## Counterexample

```zig
var buf: [64]u128 = undefined;

fn bytes(n: usize) []u8 {
    const base: *[64]u128 = &buf;
    return @as([*]u8, @ptrCast(base))[0..n];   // n = 1024: all 1024 bytes of buf
}
```

- Native, Zig 0.17.1 ReleaseSafe: `bytes(1024)` returns the slice. Nothing checks the slicing of a
  many-item pointer, and every byte is in `buf`.
- Model: `Zig.checkSliceEnd (64 : BitVec 64) 0 1024 0`, so `.illegal`.

Lang seed 252 with its arena buffer sliced to a run-time `n` reproduces it. The native harness
gives `panic integerOverflow` for every input with `n = 1024`, and the translation gives
`fail Zig.Error.illegal` for each of them. With a constant `[0..1024]`, Sema folds the slice and
the case agrees.

## Cause

`.slice` in `Air2Lean/Emit.lean` checks a slicing against the source's item count. Sema lowers
slicing of an array pointer `*[n]T` to a `bitcast` to `[*]T`, so for a `bitcast` base the rule
took the item count of the cast's operand. A `@ptrCast` is the same `bitcast`, but to items of
another type, and the array's count (64 `u128`) is not a count of those items (`u8`).

## Fix

`FCtx.castItemCount?` handles the four cases:
- items of the same type: the array's count, as before;
- items of another type: the whole items of the result that fit in the array's bytes (1024 here),
  without a sentinel;
- an unknown size: no check;
- a pointer to anything but an array or a vector: no count, as before (a `BufNode` header
  followed by the rest of its allocation).

The check stays conservative in the other direction. A `*[4]u8` cast to `[*]u32` counts one item,
so slicing it past 4 bytes is `.illegal`, as an access there would be.

## Soundness

The model said `.illegal` where native code is defined, which is the conservative side: a proof
had to show the program free of illegal behaviour, so a false alarm made it unprovable, not
wrongly proved.

## Regression

`tests/roadmap/illegal-behavior`:
- `ib.zig` `sliceCastArray` takes `*[4]u32` as `[*]const u8`;
- `Cases.lean` checks that `0..16` is legal and that `0..17` is `.illegal`.
