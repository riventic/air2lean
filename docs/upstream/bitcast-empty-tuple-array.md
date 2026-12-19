# Draft upstream bug: `@bitCast` of an array of empty tuples reaches `unreachable` in Sema (Zig 0.14.1, 0.15.2)

Status: draft, not filed. Target: ziglang/zig (Sema `zirBitcast` / `bitCast` of a zero-bit array
whose items are empty tuples). Found while exporting `tests/roadmap/packed-casts/tuple_items.zig`
(L07, tuples as representation-cast items).

## Reproducer

```zig
pub const Empty = struct {};
pub export fn emptiesToInt(a: *const [4]Empty) u8 {
    const x: u0 = @bitCast(a.*);
    return x;
}
```

`zig build-obj -fno-emit-bin -OReleaseSafe empty.zig`:

| Compiler | Result |
| --- | --- |
| 0.14.1, 0.15.2 built from source in Debug (the project's patched exporters, `zig-patch/build.sh`) | `panic: reached unreachable code` while analyzing the `@bitCast` |
| 0.14.1, 0.15.2 release tarballs (ReleaseFast) | no error (the assertion is compiled out) |
| 0.16.0, 0.17.1 | compile error `cannot @bitCast from '[4]…'` (Sema checks the items) |

So a release compiler continues past a violated Sema invariant. Every zero-bit `@bitCast` is
folded by Sema, so the compiled program has no cast; what it relies on after the assertion is
not known.

## Effect on air2lean

None on the model: the patched exporter cannot export such a function, so the translator never
sees it, and `tuple_items.zig` has no empty-tuple case. A zero-bit cast of `void` items is covered
by `void_casts.zig`.
