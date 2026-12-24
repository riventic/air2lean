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

**First fix (2026-12-09).** `checkBigEndian` rejected such a type from Zig 0.17.

**Model (2026-12-24, T03).** The types are modelled (`Dialect.packedExt`, `ZigLean/PackedExt.lean`)
and the rejection is gone. `tests/roadmap/big-endian/padded_packed.zig` has the cases, native on
s390x and mips64 at every version, with theorems on each translation
(`BigEndian.PaddedPacked.<version>.Proofs`). What the measurements gave, and where they differ from
the plan above:

- *The extension follows the backing integer's signedness.* `packed struct(i24)` holding `-2` is
  `ff ff ff fe`, not `00 ff ff fe`, so `Zig.intEncExt o false w c` would have been a wrong defined
  value. The export gives the backing integer's bits and not its signedness. The two extensions
  agree exactly where the top value bit is 0, so the model writes the padding as zeros where that
  bit is a determined 0 and leaves it undefined otherwise (`Zig.Packed.extMask`).
- *A load does not ignore the padding.* Native code copies an aggregate with `memcpy`, so a padding
  byte written through a pointer survives a copy (`0x77` did). A decode therefore needs the
  padding that a store writes (`Zig.Packed.padOk`), else it is `.unspecified`: a value held in
  Lean has no other padding to give back.
- *A bit-pointer reaches its host through the whole ABI integer* (`load i32`, `trunc nuw` to the
  `u24` host), so the host's value bytes are its last ones (`Zig.loadBitsExt`, `storeBitsExt`,
  `storeUndefBitsExt`), and a nonzero padding is `.unspecified` there.

`ZigLean/PackedExtLemmas.lean` states the rules for every width and size: `backingEncExt_lawful`,
`Packed.decode_encodeExt`, `Packed.padOk_encodeExt`, `readHostExt_writeHostExt_same` and
`_disjoint`, `PackedU.bits_ofBits_ext`. The model over-approximates (`.unspecified`, never a wrong
value) for a value whose top bit is set: its padding bytes, and a bit-pointer into it. Recording the
backing integer's signedness in the export would make both exact.

**Two more wrong defined values, found while measuring and fixed in the same change:**

- *A copy of a padded packed union carried its padding* (every version, both orders). The generated
  `Enc` stored the bytes it had loaded, so `0x77` in the padding of the source was `0x77` in the
  copy; natively the copy is a store of the backing integer (`00` on 0.17.1, unspecified before).
  Such a union now encodes its bits (`Zig.Packed.encodeOf`, `encodeExt`), in the emitter and in the
  AIR interpreter (`Air2Lean/Sem.lean`, `paddedUnionEnc`).
- *An atomic op on a `u24` took the first three bytes of its cell* (every version, big endian).
  Natively it accesses the `u32` cell, whose last three bytes hold the value: the cell
  `00 11 22 33` loads `0x112233`. An integer load or store is now emitted on the ABI integer
  (`atomicCell?`; `paddedCells` of `concurrency.zig`); an RMW, a `cmpxchg`, and an atomic op on a
  padded enum or packed struct are rejected.

**Open.** At little endian from Zig 0.17 (and for a local at either order) a bit-pointer into a host
whose padding is not zero, such as a negative `packed struct(i24)`, is poison in LLVM IR (`trunc
nuw`), where the model reads the value. 50 shapes compiled with 0.17.1 gave no differing native
result.
