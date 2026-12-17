# Draft upstream bug: `compiler_rt`'s `memcpy` and `memmove` `@ptrCast` bytes to vectors, which the langref calls illegal behaviour (Zig 0.17.1)

Status: draft, not filed (row for issue #131). Target: ziglang/zig, `lib/compiler_rt/memcpy.zig`
and `lib/compiler_rt/memmove.zig`, or the langref's §Vectors "Relationship with Arrays". Found by
lane x01-libc while translating `compiler_rt` for the C front end (X01, `libc_string`).

## The inconsistency

The langref (Zig 0.17.1, `doc/langref.html.in`, §Vectors, "Relationship with Arrays"):

> Arrays have well-defined byte layout, but vectors do not, making `@ptrCast` between them
> Illegal Behavior.

`compiler_rt`'s `memcpy` is `memcpyFast` in every mode but ReleaseSmall (and the stage2 aarch64
backend). Its element type is `compiler_rt.PreferredLoadStoreElement`, `@Vector(n, u8)` whenever
`std.simd.suggestVectorLength(u8)` is a power of two (16 on x86_64 baseline), and it casts byte
pointers to pointers of that vector:

```zig
// lib/compiler_rt/memcpy.zig, copyFixedLength (inlined into memcpyFast)
const d: [*]align(1) T = @ptrCast(dest); // T = Element = @Vector(16, u8)
const s: [*]align(1) const T = @ptrCast(src);
// copyForwards
copyBlocksAlignedSource(@ptrCast(d), @ptrCast(@alignCast(s)), n);
```

`memmove.zig` does the same (`const s: [*]align(1) const Element = @ptrCast(src + n);`, line 199,
and line 152). So every C or Zig program that calls `memcpy` or `memmove` on such a target runs
code that the language reference calls illegal behaviour. No safety check catches it.

## Per version

| Zig | `memcpyFast`'s vector `@ptrCast` (`copyFixedLength`, `copyBlocks` caller) | selected unless | langref sentence |
|---|---|---|---|
| 0.14.1 | yes (`lib/compiler_rt/memcpy.zig:166`, element from `common.zig`) | `.ReleaseSmall` | absent (no statement on vector byte layout) |
| 0.15.2 | yes (`memcpy.zig:166`, `common.zig`) | `.ReleaseSmall` or the stage2 aarch64 backend | absent |
| 0.16.0 | yes (`memcpy.zig:166`) | `.ReleaseSmall` or the stage2 aarch64 backend | present (`langref.html.in:1983`) |
| 0.17.1 | yes (`memcpy.zig:158`, element from `compiler_rt.zig:205`) | `.small` or the stage2 aarch64 backend | present (`langref.html.in:1987`) |

In 0.14.1 and 0.15.2 the byte layout of a vector is simply unspecified; from 0.16.0 on the langref
names the cast illegal behaviour. The X01 route uses 0.17.1 only.

## Reproducer

Any program that calls the symbol, compiled so that `compiler_rt` is analysed in a safe mode:

```sh
zig build-obj -OReleaseSafe -fcompiler-rt -target x86_64-linux-musl -mcpu=baseline -lc prog.zig
```

with `prog.zig` calling `extern fn memcpy(...)`. Natively the copy is correct (LLVM gives
`<16 x i8>` the array's layout). air2lean's checker rejects `compiler_rt.memcpy.memcpyFast` with
"a pointer cast between a vector and another pointee type is illegal behaviour (a vector has no
defined byte layout)" (`Air2Lean/Check.lean`; `docs/illegal-behavior.md` row 36).

## Possible fixes

* `compiler_rt`: load and store `[n]u8` arrays and coerce them to and from the vector (a
  `@bitCast`, which the langref defines), as `std.mem.findScalarPos` already does; or
* the langref: define the byte layout of `@Vector(n, T)` for byte-sized lanes `T` (the layout
  every backend uses) and make `@ptrCast` between such a vector and `[n]T` defined.

## Effect on air2lean

The model follows the langref: the cast stays rejected, never read as an array (fail closed).
The C corpus file `libc_string` calls `memcpy`, so it is rejected by the named gate
`RT-VECTOR-PTRCAST` (`docs/c-frontend.md` §Gates) until upstream decides.
