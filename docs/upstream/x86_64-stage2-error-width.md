# Draft upstream bug: constant errors are written as 2 bytes at every `--error-limit` on the self-hosted backends

Status: draft, not filed (a row for the issue #131 table). Target: ziglang/zig (`src/codegen.zig`,
`generateSymbol`, used by the self-hosted backends). Observed natively on x86_64 Linux,
ReleaseSafe, `-fno-llvm`; the LLVM backend of the same compilers is right. air2lean rejects error
types on these backends where a code is not 2 bytes (`Dialect.errorWidthLowered`)
([audit](../architecture-audit/2026-12-24-stage2-error-width.md)).

## Summary

`--error-limit` above 65535 makes an error code 4 bytes, and one below 256 makes it 1 byte.
`generateSymbol` writes the code of a constant error or error union with
`writeInt(u16, err_val, endian)` in both cases, without padding it to the size of the type. The
payload and everything after it are then at the wrong offset, so a constant success value reads as
an error.

## Reproducer

```zig
const std = @import("std");
pub const panic = std.debug.no_panic; // std's default panic does not compile at this limit
extern fn printf(format: [*:0]const u8, ...) c_int;

noinline fn f() error{Bad}!u8 {
    return 7;
}

pub export fn main() c_int {
    _ = printf("%d\n", @as(c_int, f() catch 99));
    return 0;
}
```

```
$ zig build-exe -lc -OReleaseSafe -fllvm    --error-limit 100000 e.zig && ./e
7
$ zig build-exe -lc -OReleaseSafe -fno-llvm --error-limit 100000 e.zig && ./e
99
```

## Expected

`7`. `generateSymbol` should write the code with the ABI size of `anyerror`.

## Issue #131 row

| Version | Area | Bug | Draft |
|---|---|---|---|
| 0.14.1–0.17.1 | self-hosted `generateSymbol` | A constant error is written as 2 bytes at every `--error-limit`, so a constant `E!T` reads wrongly below 256 and above 65535 | `docs/upstream/x86_64-stage2-error-width.md` |
