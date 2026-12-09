# Big endian: a packed backing integer with padding bytes at Zig 0.17 (soundness, 2026-12-09)

**Finding.** From Zig 0.17 the LLVM backend stores an integer with padding bits as its whole ABI
integer, zero- or sign-extended, and the model follows for `uN`/`iN` and enum tags
(`Zig.intEncExt`, `docs/architecture-audit/enc-exactness.md`): at big endian the padding comes
first. A packed struct or a packed union is stored the same way: its backing integer, zero-extended
to the ABI size. The model's packed encodings (`Zig.Enc.encode (Zig.Packed.toBits v)` under the
big-endian instances, `Zig.Packed.encodeOf .big`, `Zig.PackedU.leBytes .big`) put the
`(w + 7) / 8` value bytes first and the padding after, as Zig ≤0.16 does. Where the backing
integer has a whole padding byte (`u24` in 4 bytes, `u40`, `u136` in 24 on s390x) the two differ
at big endian: the translations of `main` (2975555b6) and of PR #1053 admitted such a packed type
on s390x-linux and mips64-linux from Zig 0.17.1. Little endian is unaffected (the padding comes
last either way, the model's is undefined).

**Counterexample** (patched Zig 0.17.1 export, `-OReleaseSafe -target s390x-linux`; native: stock
Zig 0.17.1, s390x-linux-musl under qemu):

```zig
const P24 = packed struct(u24) { a: u8, b: u16 };
pub fn pkByte0(x: u24) u8 {
    var s: P24 = @bitCast(x);
    const b: *const [4]u8 = @ptrCast(&s);
    return b[0];
}
```

Natively `pkByte0(0xabcdef)` is `0x00` (the bytes are `00 ab cd ef`); the translation evaluates
`((pkByte0 0xabcdef).run' (mem0 .fresh)).run = some (.ok 0xab)` (`decide +kernel`): a wrong
defined value. A `packed union { a: u24, b: i24 }` stores `00 ab cd ef` and a packed struct with a
float field `{ f: f16, x: u8 }` = `{ 1.5, 0xab }` stores `00 ab 3e 00` natively; the model puts
the value bytes first in both. Zig 0.16.0 stores `ab cd ef ??` (value first), as the model.

**Fix.** `checkBigEndian` rejects, where the dialect stores integers extended
(`Dialect.intPadding = .extended`: Zig 0.17.1), a packed struct or union whose backing integer is
narrower than its ABI size by a whole byte ("a packed struct or union whose backing integer has
padding bytes, stored extended (Zig 0.17)"); `tests/roadmap/big-endian/reject.zig`'s
`paddedPacked`, checked by `test_cli.py` (rejected on 0.17.1, translated on 0.16.0). No existing
big-endian fixture has such a type. Supporting them needs the packed encodings to take the
dialect's extension as `Zig.intEncExt` does: the backing integer's dictionary
`Zig.intEncExt o false w c` for a packed struct, and the whole ABI bytes reversed
(`PackedU.leBytes` over the size, not the value bytes) for a packed union, with the undetermined
bits of a float field kept undefined; left for a later change.
