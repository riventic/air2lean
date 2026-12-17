# Draft upstream bug: a tuple's size is not a multiple of its alignment when a zero-bit field is more aligned (Zig 0.16.0, 0.17.1)

Status: draft, not filed (a row for issue #131). Target: ziglang/zig (`Type.abiAlignment` and
`Type.abiSize` of a `tuple_type`). Found while establishing the tuple rule for L07 (tuples in
memory, `docs/aggregate-casts.md` §Tuples in memory).

## Reproducer

```zig
const std = @import("std");
const T = struct { u8, [0]u64 };
pub fn main() void {
    var a: [2]T = undefined;
    std.debug.print("size={d} align={d} stride={d}\n", .{
        @sizeOf(T), @alignOf(T), @intFromPtr(&a[1]) - @intFromPtr(&a[0]) });
}
```

`zig run` on aarch64-macos, 0.16.0 and 0.17.1: `size=1 align=8 stride=1`.

## Cause

`abiAlignment` of a tuple takes the largest alignment of every non-comptime field, zero-bit fields
included (`[0]u64`: 8). `abiSize` is `structFieldOffset(fields.len)`, which skips zero-bit fields
and rounds the end up to the largest alignment of the fields *with* runtime bits (here 1). So
`@sizeOf(T)` is not a multiple of `@alignOf(T)`, and the items of `[2]T` are 1 byte apart: the
second item violates the alignment its type claims (a `*T` to it is misaligned).

An `auto` or `extern` struct of the same fields has size 8. Before 0.16 a zero-bit tuple field
is a comptime field (its export marks it so).

A compiler built with safety checks (air2lean's patched 0.16.0) also stops at `reached
unreachable code` on a global of this type that is stored and loaded (`var g: T = ...; g = .{ a,
.{} }; return g[0];`); a release compiler builds it. 0.17.1 builds it either way.

## Effect on air2lean

None on the model: the translator rejects a tuple in memory whose size is not a multiple of its
alignment (`Air2Lean/Check.lean`'s `tupleLayoutError?`), so it never models such an array. The
0.16.0 and 0.17.1 exports of `tests/roadmap/tuple-memory/zero_align.zig` are the regression
(`check.sh`).
