# Draft upstream bug: `@atomicRmw` `.Max`/`.Min` on a packed struct orders by a different signedness per backend

Status: draft, not filed (a row for the issue #131 table). Target: ziglang/zig (`atomicOp` of the
self-hosted x86_64 backend, `airAtomicRmw` of the LLVM backend, or Sema). Observed with x86_64-linux
binaries under Rosetta, Debug and ReleaseSafe, `-mcpu=baseline`. air2lean rejects both ops on a
packed struct unless the backend is LLVM (`CheckCtx.checkPackedMinMax`)
([audit](../architecture-audit/2026-12-24-stage2-packed-rmw-minmax.md)).

## Summary

Sema allows only `.Xchg` on an enum or a `bool`, but every RMW op on a packed struct. For
`.Max`/`.Min` on a `packed struct(i8)` the LLVM backend emits `umax`/`umin` (`Type.isSignedInt` is
false for a struct), and the self-hosted x86_64 backend compares by the signed backing integer
(`Type.intInfo`). The same program gives two results.

## Reproducer

```zig
const std = @import("std");

const S = packed struct(i8) { x: i8 };
var cell: S = .{ .x = -1 };

pub fn main() void {
    _ = @atomicRmw(S, &cell, .Max, .{ .x = 1 }, .seq_cst);
    std.debug.print("{}\n", .{cell.x});
}
```

```
$ zig run -fllvm    -mcpu=baseline rmw.zig   # 0.14.1, 0.15.2, 0.16.0, 0.17.1
-1
$ zig run -fno-llvm -mcpu=baseline rmw.zig
1
```

## Expected

One result. Sema could reject `.Max` and `.Min` on a packed struct, as it does on an enum (a packed
struct has no order in the language: `<` on it is a compile error), or both backends could use the
backing integer's signedness.

## Issue #131 row

| Version | Area | Bug | Draft |
|---|---|---|---|
| 0.14.1–0.17.1 | packed struct atomics | `@atomicRmw` `.Max`/`.Min` on `packed struct(iN)` is unsigned with LLVM, signed with the self-hosted x86_64 backend | `docs/upstream/x86_64-stage2-packed-rmw-minmax.md` |
