# Draft upstream bug: an atomic load or RMW of an integer with padding bits returns the padding on the self-hosted x86_64 backend

Status: draft, not filed (a row for the issue #131 table). Target: ziglang/zig (self-hosted x86_64
backend, `-fno-llvm`; `airAtomicLoad`, `atomicOp`). Observed natively on x86_64 Linux, Debug and ReleaseSafe,
`-mcpu=baseline`; the LLVM backend of the same compilers is right. air2lean rejects atomic loads and RMWs on such a cell on this backend (`CheckCtx.checkPaddedAtomic`)
([audit](../architecture-audit/2026-12-21-stage2-padding-and-shl-sat.md)).

## Summary

A `u24` atomic is done on its 4-byte cell. `@atomicRmw(.Add)` carries into the fourth byte (`.Sub`
borrows, `.Nand` sets it), and neither the stored cell nor the result of a later `@atomicLoad` or
RMW is truncated to 24 bits. The program then holds a `u24` larger than `maxInt(u24)`.

## Reproducer

```zig
const std = @import("std");

var cell: u24 = 0xffffff;

pub fn main() void {
    _ = @atomicRmw(u24, &cell, .Add, 1, .seq_cst);
    const v: u32 = @atomicLoad(u24, &cell, .seq_cst);
    std.debug.print("0x{x}\n", .{v});
}
```

```
$ zig run -fllvm    -mcpu=baseline atomic.zig   # 0.14.1, 0.15.2, 0.16.0, 0.17.1
0x0
$ zig run -fno-llvm -mcpu=baseline atomic.zig
0x1000000
```

## Expected

`0x0`: `@atomicRmw(.Add)` wraps.

## Issue #131 row

| Version | Area | Bug | Draft |
|---|---|---|---|
| 0.14.1–0.17.1 | x86_64 stage2 atomics | `@atomicLoad`/`@atomicRmw` of an integer with padding bits returns the padding (`u24` `0x1000000`) | `docs/upstream/x86_64-stage2-padded-atomics.md` |
