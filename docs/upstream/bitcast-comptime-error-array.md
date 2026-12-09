# Draft upstream bug: a comptime `@bitCast` of an array of errors crashes the compiler (Zig 0.14.1, 0.15.2)

Status: draft, not filed. Target: ziglang/zig (Sema's comptime `bitCast`: `Value.writeToMemory` /
`writeToPackedMemory` / `readFromPackedMemory` of an error set, error union or optional error).
Found while probing `tests/roadmap/packed-casts/error_items.zig` (L07, error storage as
representation-cast items).

## Reproducer

```zig
const E = error{ A, B };
pub export fn f() u32 {
    const a: [2]E = .{ error.A, error.B };
    return @bitCast(a);
}
```

`zig build-obj -fno-emit-bin -OReleaseSafe errs.zig` with the release tarballs (aarch64-macos):

| Operand (comptime-known) | 0.14.1, 0.15.2 | 0.16.0, 0.17.1 |
| --- | --- | --- |
| `[2]E` → `u32` | the compiler dies with SIGTRAP (exit 133), no message | compile error `cannot @bitCast from '[2]error{A,B}'` |
| `[2]E!u16` → `u64` | SIGTRAP (exit 133) | compile error |
| `[2]?E` → `u32` | `panic: TODO implement writeToPackedMemory for more types` (exit 134) | compile error |
| `u32` → `[2]E` (`comptime @bitCast`) | `panic: TODO implement readFromPackedMemory for more types` (exit 134) | compile error |

The same casts of runtime operands compile and run: each error is its `u16` code, `?E`'s null is
code 0, `E!T` is the code and the payload at the error-union offsets
(`tests/roadmap/packed-casts/error_items.zig`, `native.zig`). So Sema accepts the casts (it checks
only the outer types, which 0.16.0 fixed) but its comptime evaluator has no rule for error storage
in memory.

## Effect on air2lean

None on the model: Sema folds a comptime-known cast, so no AIR of it reaches the translator (the
exporter cannot even run), and the translated runtime casts are checked against native output.
`error_items.zig` and `native.zig` pass every operand at run time.
