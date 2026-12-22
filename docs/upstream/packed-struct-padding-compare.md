# Draft upstream bug: a packed struct with padding bits is compared with its padding (C backend, 0.14.1 self-hosted x86_64)

Status: draft, not filed (a row for the issue #131 table). Target: ziglang/zig (C backend at 0.14.1 to 0.17.1; self-hosted x86_64 backend at 0.14.1). Observed
natively on x86_64 Linux, Debug and ReleaseSafe; the LLVM backend of the same compilers is right.
air2lean rejects the construct on this backend
([audit](../architecture-audit/2026-12-21-packed-struct-padding-0141-and-c.md)).

## Summary

`==` on a `packed struct(u24)` compares the whole 4-byte integer, so two structs with equal fields
are unequal if their padding differs. The C backend up to 0.16.0 also returns the padding from
`@bitCast` to `u24`. In ordinary code the padding differs when a struct starts `undefined` and its
fields are stored one by one (C 0.14.1 and 0.15.2, x86_64 0.14.1).

## Reproducer

```zig
const std = @import("std");

const P = packed struct(u24) { a: u8, b: u16 };

noinline fn eq(p: *const P) bool {
    return p.* == P{ .a = 5, .b = 0 };
}

noinline fn cast(p: *const P) u32 {
    return @as(u24, @bitCast(p.*));
}

pub fn main() void {
    var word: u32 = 0x01000005; // the fourth byte is padding of P
    _ = &word;
    std.debug.print("{} 0x{x}\n", .{ eq(@ptrCast(&word)), cast(@ptrCast(&word)) });
}
```

```
$ zig build-exe -fllvm ...                # 0.14.1, 0.15.2, 0.16.0, 0.17.1
true 0x5
$ zig build-exe -fno-llvm ...             # 0.14.1
false 0x5
$ zig build-exe -ofmt=c ... && zig cc ... # 0.14.1, 0.15.2, 0.16.0
false 0x1000005
$ zig build-exe -ofmt=c ... && zig cc ... # 0.17.1
false 0x5
```

## Expected

`true 0x5`: padding bits are not part of the value.

## Issue #131 row

| Version | Area | Bug | Draft |
|---|---|---|---|
| 0.14.1–0.17.1 (C), 0.14.1 (x86_64 stage2) | packed struct values | `==` on a packed struct with padding bits compares the padding; C up to 0.16.0 returns it from `@bitCast` | `docs/upstream/packed-struct-padding-compare.md` |
