# Draft upstream bug: `@byteSwap` and `@bitReverse` of a signed 65 to 127-bit integer lose the sign in the C backend

Status: draft, not filed (a row for the issue #131 table). Target: ziglang/zig (C backend, `stage1/zig.h` `zig_byte_swap_i128`, `zig_bit_reverse_i128`, 0.14.1 to 0.16.0; right in 0.17.1). Observed
natively on x86_64 Linux, Debug and ReleaseSafe; the LLVM backend of the same compilers is right.
air2lean rejects the construct on this backend
([audit](../architecture-audit/2026-12-21-packed-struct-padding-0141-and-c.md)).

## Summary

Both helpers reinterpret the unsigned result as `zig_i128` without a sign extension from the type's
width, so a negative result reads as a large positive one.

## Reproducer

```zig
const std = @import("std");

noinline fn negative(a: i72) bool {
    return @bitReverse(a) < 0;
}

pub fn main() void {
    var a: i72 = 1;
    _ = &a;
    std.debug.print("{}\n", .{negative(a)});
}
```

```
$ zig build-exe -fllvm ...                # 0.14.1, 0.15.2, 0.16.0, 0.17.1
true
$ zig build-exe -ofmt=c ... && zig cc ... # 0.14.1, 0.15.2, 0.16.0
false
```

## Expected

`true`: the reversed `1` has only the sign bit set.

## Issue #131 row

| Version | Area | Bug | Draft |
|---|---|---|---|
| 0.14.1–0.16.0 | C backend `zig.h` | `@byteSwap`/`@bitReverse` of a signed 65–127-bit integer is not sign-extended | `docs/upstream/c-backend-signed-byte-swap.md` |
