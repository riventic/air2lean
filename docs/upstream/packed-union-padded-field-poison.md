# Draft upstream bug: a packed-union field with padding bits is poison after a write through a field of the other signedness (0.17)

Status: draft, not filed (a row for the issue #131 table). Target: ziglang/zig
(`src/codegen/llvm/FuncGen.zig` `load`/`store`, 0.17.1). Observed natively on x86_64-linux with
`-fllvm` in Debug. air2lean's model gives the read no value (`Memory.paddedRawField`,
[enc-exactness audit](../architecture-audit/enc-exactness.md), BUG-4).

## Summary

The fields of a `packed union` share the bits of one backing integer, so a `u24` field read after an
`i24` field was written is the same 24 bits. From 0.17 `FuncGen.store` sign- or zero-extends an
integer with padding bits to its ABI size by the signedness of the accessed type, and
`FuncGen.load` truncates it with `trunc nsw` or `trunc nuw`. A field pointer of a packed union has
the field's own type, so the store of `-1` through the `i24` field writes `0xffffffff` and the
`u24` load is `trunc nuw i32 0xffffffff to i24`: poison. A load of the whole union uses a plain
`trunc` and is right, and so is every width without padding bits (8, 16, 32, 64, 128).

## Reproducer

```zig
const std = @import("std");

const U = packed union { x: u24, i: i24 };

noinline fn read(i: i24) u32 {
    const u: U = .{ .i = i };
    return u.x;
}

pub fn main() void {
    var i: i24 = -1;
    _ = &i;
    std.debug.print("0x{x}\n", .{read(i)});
}
```

```
$ zig run -fllvm -ODebug -target x86_64-linux union.zig        # 0.17.1
0xffffffff
$ zig run -fllvm -ODebug -target x86_64-linux union.zig        # 0.14.1, 0.15.2, 0.16.0
0xffffff
```

0.17.1 prints `0xffffff` in ReleaseSafe and on aarch64: the result of the poison value depends on
the mode and the target.

## Expected

`0xffffff`. A `u24` can never hold `0xffffffff`.

## Issue #131 row

| Version | Area | Bug | Draft |
|---|---|---|---|
| 0.17.1 | LLVM `FuncGen.load`/`store` | packed-union field with padding bits read after a write of the other signedness: `trunc nuw`/`nsw` of the other extension (poison) | `docs/upstream/packed-union-padded-field-poison.md` |
