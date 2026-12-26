# Draft upstream bug: std's aarch64 SHA-256 rounds lack the early-clobber on their outputs

Status: draft, not filed (a row for the issue #131 table). Target: ziglang/zig
(`lib/std/crypto/sha2.zig`, the aarch64 path of `Sha2x32.round`). Found by the footprint rule of the
instruction model (A02, `Zig.Isa.Block.check`), which rejects a block that reads an input after it
wrote an output that may be in the same register (`staleRead`).

## Summary

The block of the rounds writes `%[x]` with its second instruction and reads the input `%[w]` with its
third, but declares the output `"=w"`, not `"=&w"`:

```zig
asm volatile (
    \\mov.4s v0, %[x]
    \\sha256h.4s %[x], %[y], %[w]
    \\sha256h2.4s %[y], v0, %[w]
    : [x] "=w" (x),
      [y] "=w" (y),
    : [_] "0" (x),
      [_] "1" (y),
      [w] "w" (w),
    : .{ .v0 = true });
```

An output without `&` tells the compiler that every input is read before any output is written, so
`w` may be in the register of `x` when both hold the same value. `sha256h2` then reads the new `x`
instead of `w`. The message-schedule block above it had the same fault up to 0.15.2 (`[w0_3] "=w"`) and
has `"=&w"` since 0.16.0.

In `round` itself `w` is a sum of the message schedule and a round constant, and the compiler cannot know that it
equals the state. So we have no wrong digest, only a block that does not say what it does.

## Reproducer

The block with one value for `x` and `w`, on aarch64-macos (Apple M-series), `-OReleaseFast`:

```zig
const std = @import("std");
const V = @Vector(4, u32);
noinline fn rounds(x0: V, y0: V) [2]V {
    const w = x0;
    var x = x0;
    var y = y0;
    asm volatile (
        \\mov.4s v0, %[x]
        \\sha256h.4s %[x], %[y], %[w]
        \\sha256h2.4s %[y], v0, %[w]
        : [x] "=w" (x),
          [y] "=w" (y),
        : [_] "0" (x),
          [_] "1" (y),
          [w] "w" (w),
        : .{ .v0 = true });
    return .{ x, y };
}
pub fn main() void {
    var x: V = .{ 1, 2, 3, 4 };
    var y: V = .{ 5, 6, 7, 8 };
    _ = .{ &x, &y };
    std.debug.print("{any}\n", .{rounds(x, y)});
}
```

```
Actual ("=w"):    y = { 2917966262, 2760743792, 916142879, 1249665170 }
Expected ("=&w"): y = { 1571330125, 4091530394, 1311858065, 346030739 }
```

The emitted code is `mov.16b v0, v2; sha256h.4s q2, q1, v2; sha256h2.4s q1, q0, v2`: `w` and `x` are both `v2`.

## Fix

`[x] "=&w" (x)`. `y` is written by the last instruction, so its constraint is right.

## Affected versions

The block is the same in 0.14.1, 0.15.2, 0.16.0 and 0.17.1. The wrong result was observed with 0.16.0
and 0.17.1; 0.14.1 emits the same registers. air2lean rejects the block.
