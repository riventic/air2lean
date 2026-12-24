# Self-hosted backends: constant errors at an `--error-limit` whose code is not 2 bytes

Status: fixed (fail closed: rejected). Scope: every backend but LLVM, at an error width of 1–8 or
17–32 bits. The LLVM backend is right on every input below, at 0.14.1, 0.15.2, 0.16.0 and 0.17.1.

`--error-limit` selects the size of an error code: 1 byte up to 255, 2 bytes up to 65535, 4 bytes
above. The translator accepted every width on every backend and laid out errors at the selected
size. The self-hosted backends compute that layout too, but write the bytes of a *constant* error
as 2 bytes at every width, so the binary reads a constant `7` of type `E!u8` as an error.

## Source

`src/codegen.zig`, `generateSymbol`, writes a constant's bytes for every self-hosted backend. The
cases `.err` and `.error_union` hold the code in a `u16` and write it with
`writeInt(u16, err_val, endian)`, at 0.14.1 (line 258), 0.15.2 (386), 0.16.0 (371) and 0.17.1 (386).
Nothing pads the write to the size of the type:

- at 4 bytes, everything after the code moves down by 2 bytes and the constant is 2 bytes short;
- at 1 byte, everything after the code moves up by 1 byte.

## Observations

`tests/roadmap/build-modes/reproducers/stage2-error-width.zig` on x86_64-linux in ReleaseSafe (Debug
agrees where std compiles at that limit). The columns are `callRet`, `constantLocal(false)`,
`constantLocal(true)`, `constantGlobal(0)`; then `constantOptional(0)`, `(1)`, `(2)`; then
`runtimeRet(7)`, `runtimeRet(200)`, `okPlain(7)`, with 99 for an error.

| Backend | `--error-limit` | Versions | Output |
|---|---|---|---|
| model, LLVM | every one below | all four | `7 7 99 7 \| 0 1 2 \| 7 99 8` |
| `stage2_x86_64` | 1000, 65534 | all four | `7 7 99 7 \| 0 1 2 \| 7 99 8` |
| `stage2_x86_64` | 255 | all four | `7 7 99 7 \| 0 1 0 \| 7 99 8` |
| `stage2_x86_64` | 65536, 100000 | 0.14.1, 0.15.2, 0.17.1 | `99 99 99 99 \| 0 2 2 \| 7 99 8` |
| `stage2_x86_64` | 65536, 100000 | 0.16.0 | `99 99 99 99 \| 0 2 0 \| 7 99 8` |

`runtimeRet`, whose error values are not in memory as constants, is right at every limit.

## Rule

`Dialect.errorWidthLowered`: a backend other than LLVM lowers errors as the model does only where a
code is 2 bytes. Elsewhere `checkErrorWidth` rejects every function whose type table has an error
set (the table of an error union has its set). The rule does not look for a constant: whether the compiler puts a value in
memory with `generateSymbol` is a decision of its code generator that AIR does not show, and a
constant can be in a global that the function only loads from. It therefore also rejects functions
that the backend compiles correctly, such as `runtimeRet`. The C and wasm backends have no native
run at these widths and are rejected with the same message.

An `--error-limit` from 256 to 65535, which includes the default, is not affected.

## Effect on committed results

No golden, run record, theorem or claim about a self-hosted backend has another error width: the
exports at 2, 8, 17 and 32 bits (`tests/roadmap/error-width`) are LLVM's.
`tests/roadmap/build-modes/stage2-air-error-width/bits{8,10,17}/<version>` holds the self-hosted
exports of the reproducer, and `test_error_width_rejected`
(`tests/roadmap/build-modes/stage2_rules.py`) checks both sides of the rule on them.
