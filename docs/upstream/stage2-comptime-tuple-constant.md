# Draft upstream bug: self-hosted backends misplace the fields of a constant tuple with a comptime field

Status: draft, not filed (a row for the issue #131 table). Target: ziglang/zig (`src/codegen.zig`
`generateSymbol`, 0.14.1 and 0.15.2; right from 0.16.0). Observed natively on x86_64 Linux with the
self-hosted x86_64 backend, the default of a 0.15.2 Debug build; the LLVM backend of the same
compilers is right. air2lean rejects such a constant on every backend that shares the function
(`Dialect.misplacesComptimeTuple`).

## Summary

After each runtime field of a constant tuple, `generateSymbol` pads up to
`structFieldOffset(index + 1)`. If field `index + 1` is a comptime field, `structFieldOffset`
returns the running offset without any alignment. The next runtime field is then written right
after the previous one, not at its own offset. If the comptime field is the last one, the tail
padding is missing too, so the items of a constant array are not `@sizeOf` apart. Code that reads the
constant uses the right offsets.

## Reproducer

```zig
const std = @import("std");

const T = struct { u8, comptime u32 = 5, u16 };
const U = struct { u32, u8, comptime u8 = 1 };
var items: [2]T = .{ .{ 1, 5, 2 }, .{ 3, 5, 4 } };
var tail: [2]U = .{ .{ 1, 2, 1 }, .{ 3, 4, 1 } };

pub fn main() void {
    std.debug.print("{d} {d}\n", .{ items[0][2], items[1][2] });
    std.debug.print("{d} {d}\n", .{ tail[1][0], tail[1][1] });
}
```

```
$ zig run -fllvm    tuple.zig   # 0.14.1, 0.15.2; both backends of 0.16.0 and 0.17.1
2 4
3 4
$ zig run -fno-llvm tuple.zig   # 0.15.2 (0.14.1: 0 0, then 1024 40)
0 0
1347748864 84
```

## Expected

`2 4` and `3 4`.

## Issue #131 row

| Version | Area | Bug | Draft |
|---|---|---|---|
| 0.14.1, 0.15.2 | self-hosted `generateSymbol` | the runtime fields of a constant tuple with a comptime field are written at wrong offsets | `docs/upstream/stage2-comptime-tuple-constant.md` |
