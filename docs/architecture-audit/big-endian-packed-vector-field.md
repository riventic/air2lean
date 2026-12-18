# Big endian: a vector field of a packed struct (soundness, 2026-12-09)

**Finding.** Zig 0.14.1 and 0.15.2 accept a vector field in a `packed struct` (0.16.0 and later
reject it). On a big-endian profile (s390x-linux, mips64-linux) `main` d11396c2c translated such a
struct with whole-byte lanes: `checkBigEndian` rejected only non-byte, `bool` and pointer lanes.
The field's bits are `Zig.Packed (Vec α n)` (`ZigLean/PackedRepr.lean`): lane 0 in the low bits,
the little-endian LLVM layout. Natively lane 0 is in the field's high bits at big endian.

**Counterexample** (stock and patched Zig 0.14.1, `-OReleaseSafe`, s390x-linux-musl under qemu):

```zig
pub const P = packed struct { v: @Vector(2, u8), x: u16 };
pub fn lane0(k: u32) u8 {
    const r: P = @bitCast(k);
    return r.v[0];
}
```

`lane0(0x0a0b0c0d)` is `0x0c` natively (mips64 too; x86_64 `0x0d`). The translation of the patched
0.14.1 export evaluates `(P.lane0 0x0a0b0c0d).run = some (.ok 0x0d)`: a wrong value, not
`.unspecified`. Stored whole, `.{ .v = .{ 1, 2 }, .x = 0x0304 }` is `0x03040102` natively on
s390x/mips64 with 0.14.1, and `0x03040000` with 0.15.2 (the lanes are lost; LE gives `0x03040201`
on both).

**Fix.** `checkBigEndian` rejects a packed struct or packed union with a vector field
("a vector field of a packed struct or union"; `tests/roadmap/big-endian/test_cli.py`). A model at
big endian would need the reversed-lane `Packed` instance for 0.14.1 and evidence that 0.15.2's
lost lanes are a compiler bug, not a layout; that is left rejected (fail closed). Little-endian
profiles are unchanged. Vectors in memory (not packed fields) are a separate layout, the one
`tests/roadmap/big-endian/vector_lanes.zig` checks.
