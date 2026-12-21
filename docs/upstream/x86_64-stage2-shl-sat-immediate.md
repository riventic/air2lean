# Draft upstream bug: `<<|` by a comptime-known amount saturates wrongly on the self-hosted x86_64 backend

Status: draft, not filed (a row for the issue #131 table). Target: ziglang/zig (self-hosted x86_64
backend, `-fno-llvm`; `src/codegen/x86_64/CodeGen.zig`, `.shl_sat`; `src/arch/x86_64` in 0.15.2). Observed natively on x86_64 Linux, Debug and ReleaseSafe,
`-mcpu=baseline`; the LLVM backend of the same compilers is right. air2lean rejects every `<<|` on this backend (`CheckCtx.checkShlSat`)
([audit](../architecture-audit/2026-12-21-stage2-padding-and-shl-sat.md)).

## Summary

For a signed operand of 33 to 64 bits and an amount that is an immediate, the generated overflow
test gives the wrong answer in both directions: a result that fits saturates, and a result that
overflows is returned unsaturated, out of the type's range. The lowering is the same text in 0.15.2,
0.16.0 and 0.17.1. A runtime amount uses another pattern and is right in our probes.

## Reproducer

```zig
const std = @import("std");

noinline fn shl32(a: i64) i64 {
    return a <<| 32;
}

noinline fn shl1(a: i33) i64 {
    return a <<| 1;
}

pub fn main() void {
    var a: i64 = 1;
    var b: i33 = std.math.maxInt(i33);
    _ = .{ &a, &b };
    std.debug.print("0x{x} 0x{x}\n", .{ shl32(a), shl1(b) });
}
```

```
$ zig run -fllvm    -mcpu=baseline shl.zig      # 0.15.2, 0.16.0, 0.17.1
0x100000000 0xffffffff
$ zig run -fno-llvm -mcpu=baseline shl.zig
0x7fffffffffffffff 0x1fffffffe
```

## Expected

`0x100000000 0xffffffff`: `1 << 32` fits `i64`, and `maxInt(i33) <<| 1` is `maxInt(i33)`.

## Issue #131 row

| Version | Area | Bug | Draft |
|---|---|---|---|
| 0.15.2–0.17.1 | x86_64 stage2 `.shl_sat` | `<<\|` by an immediate on a signed 33–64-bit integer saturates in range and misses overflows | `docs/upstream/x86_64-stage2-shl-sat-immediate.md` |
