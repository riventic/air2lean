# Draft upstream bug: a packed union with padding bits returns its padding on the self-hosted x86_64 backend

Status: draft, not filed (a row for the issue #131 table). Target: ziglang/zig (self-hosted x86_64
backend, `-fno-llvm`; the packed-union cases of `src/Air/Legalize.zig` and `CodeGen.zig`). Observed natively on x86_64 Linux, Debug and ReleaseSafe,
`-mcpu=baseline`; the LLVM backend of the same compilers is right. air2lean rejects values and field pointers of such unions on this backend (`CheckCtx.checkPaddedUnion`)
([audit](../architecture-audit/2026-12-21-stage2-padding-and-shl-sat.md)).

## Summary

A `packed union` of `u24` fields has a fourth byte of padding. If the union started `undefined` and
its fields were stored through a nested packed struct, the padding is still `0xaa`. A field read
through a pointer returns the whole cell at 0.14.1 to 0.17.1; from 0.16.0 so do a field read of a
union value and `@bitCast` to `u24`.

## Reproducer

```zig
const std = @import("std");

const S = packed struct(u24) { a: u8, b: u16 };
const U = packed union { x: u24, s: S };

noinline fn make(a: u8) U {
    var u: U = undefined;
    u.s.a = a;
    u.s.b = 0;
    const c = u;
    return c;
}

noinline fn value(u: U) u32 {
    return u.x;
}

noinline fn pointer(u: *const U) u32 {
    return u.x;
}

pub fn main() void {
    var five: u8 = 5;
    _ = &five;
    const u = make(five);
    std.debug.print("0x{x} 0x{x}\n", .{ value(u), pointer(&u) });
}
```

```
$ zig run -fllvm    -mcpu=baseline union.zig    # 0.14.1, 0.15.2, 0.16.0, 0.17.1
0x5 0x5
$ zig run -fno-llvm -mcpu=baseline union.zig    # 0.14.1, 0.15.2
0x5 0xaa000005
$ zig run -fno-llvm -mcpu=baseline union.zig    # 0.16.0, 0.17.1
0xaa000005 0xaa000005
```

## Expected

`0x5 0x5`: every bit of the 24-bit union was stored.

## Issue #131 row

| Version | Area | Bug | Draft |
|---|---|---|---|
| 0.14.1–0.17.1 | x86_64 stage2 packed unions | a field of a packed union with padding bits is read with its padding (through a pointer; from 0.16.0 also as a value and by `@bitCast`) | `docs/upstream/x86_64-stage2-packed-union-padding.md` |
