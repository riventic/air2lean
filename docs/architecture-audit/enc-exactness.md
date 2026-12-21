# Encode/decode exactness of the memory model

Status: audit complete; BUG-1 and BUG-2 fixed (branch `codex/enc-exactness-2`); BUG-3 fixed
(branch `claude/enc-exactness-2`); row `bool` up to 0.16 closed (§`bool` up to 0.16, premise
TRU-07, PR #1270). No row open.

Rule: every value <-> bytes pair is either exact (`decode (encode v) = v`, and `encode` writes only
bits the compiler determines) or explicitly unspecified (`.unspecified`, or `.illegal` as a
documented over-approximation). The model never writes a canonical value the compiler does not
guarantee, and never decodes a value from bits that native code treats as poison.

## Verdicts

Evidence: compiler source (`src/codegen/llvm.zig`, 0.17.0 `src/codegen/llvm/FuncGen.zig`
`load`/`store`), native probes `tests/roadmap/enc-exactness/` (x86_64-linux-musl in Docker
`linux/amd64`, aarch64-linux-musl in `linux/arm64`, aarch64-macos on the host; ReleaseSafe and
Debug; 0.14.1, 0.15.2, 0.16.0, 0.17.0).

| Pair | Where | Verdict |
|---|---|---|
| `uN`/`iN`, `N = 8 * intSize N` | `Enc (BitVec n)` | exact |
| `uN`/`iN` with padding bits, ≤0.16 LLVM | `Enc (BitVec n)`/`intEncOf` | exact: `loadTruncate` loads the ABI integer and truncates (padding ignored); `store iN` leaves the padding unspecified (model: undefined; observed: a `u24` store leaves byte 3 untouched) |
| same, 0.17.0 LLVM, and the self-hosted x86_64 backend (Debug x86_64 from 0.15.2) | was `Enc (BitVec n)` | **BUG-1, fixed** (§BUG-1) |
| `bool` | `Enc Bool`, `boolEncLoose` | 0.17.0: exact (`store` zext `i8`, `load i8` + `trunc nuw`). ≤0.16 LLVM: closed (§`bool` up to 0.16): `store i1` writes `Byte.mask 1` (bits 1–7 unspecified), `load i1` reads it, `0x00`/`0x01` by premise TRU-07, nothing else |
| out-of-range `bool`/exhaustive enum byte | `Enc Bool`, enum instances | `.illegal` (Zig: illegal behaviour) |
| floats (non-NaN) | `Enc (Float fmt)` | exact; NaN bits undefined (`Float.detMask`, `nan-bits.md`); `f80` bytes 10–15 padding undefined |
| `*T` | `Enc Ptr` | exact (symbolic `ptrFrag`); integer reads expose the address at load (MM-11) |
| `?*T`, `[*c]T`, `*allowzero T` | `Enc (Option Ptr)`, `nullablePtrEnc` | exact (null = 8 zero bytes) |
| `?T` | `Enc (Option α)` | exact; null payload undefined; flag ≠ 0/1 is `.illegal` (over-approximation: native tests `≠ 0`) |
| `[]T`, `?[]T` | `Enc Slice`, `Enc (Option Slice)` | exact; null length undefined |
| `[n]T`, `@Vector(n, T)` | `Enc (Vector α n)`, `Vec.packedEnc` | exact (items' rules; vector lanes bit-packed, padding undefined) |
| `E`, `?E`, `E!T` (all widths) | `errBytes`, `ErrWidth.lean` | exact (symbolic `errFrag`); numeric views of error storage are rejected by `Check.lean`. A `?E` and an `E!void` in memory at a padded error width on 0.17.1 LLVM: **BUG-3, fixed** (rejected, §BUG-3) |
| `extern union`, `packed union` | `Raw`, `PackedU` | exact (bytes / defined-bit masks) |
| packed struct | `Packed`, `Packed.encodeOf` | exact (backing integer; 0.17.0 load is a plain `trunc`) |
| `std.mem.Allocator`, `std.Io`, `std.Thread` | `Alloc.lean`, `Call.lean`, `Thread.lean` | **BUG-2, fixed**: the model wrote bytes the target does not have (16 zero bytes; the thread number as a `u64`); `model-handle-bytes.md` |

## BUG-1: integers with padding bits on 0.17.0 and the self-hosted x86_64 backend

Zig 0.17.0 (LLVM) stores a `uN`/`iN` whose bit width is not its ABI size zero- or sign-extended
to the whole ABI integer (`FuncGen.store`) and loads it with `trunc nuw`/`trunc nsw`
(`FuncGen.load`): poison unless the padding bits are that extension. The self-hosted x86_64
backend (Debug on x86_64 from 0.15.2) stores the extension too and loads the whole ABI integer.
The model used the ≤0.16 encoding at every version (padding undefined at a store, ignored at a
load), so it read a value where native code has none.

Counterexample (`tests/roadmap/enc-exactness/enc_exactness.zig`):

```zig
var w16: u16 = 0;
pub fn i10ZeroPad(x: u16) i16 {
    w16 = x;
    return @as(*const i10, @ptrCast(&w16)).*;
}
```

`i10ZeroPad(0x0200)`: the old 0.17.0 model returned `-512` (sign bit 9 set, padding ignored).
Native: `512` on 0.17.0 ReleaseSafe aarch64 and on Debug x86_64 0.15.2–0.17.0 (the self-hosted
backend reads the whole `u16`), `-512` on 0.17.0 ReleaseSafe x86_64 (`trunc nsw` poison, folded
differently per target). The same holds for `u24` with a set padding bit (`u24SetPad(0x01000005)`:
old model `5`, Debug x86_64 `0x1000005`) and an `enum(u24)` tag.

Fix: `Zig.intEncExt o signed n` (`ZigLean/Endian.lean`): a store writes the extension of the
whole ABI integer, a load needs every bit defined and the padding equal to the extension of the
value bits, else `.unspecified`. `intEncExt_decode_encode` (`ZigLean/EndianLemmas.lean`) is its
round trip. The translator binds it wherever such an integer is stored or loaded
(`Dialect.intExtOrder?`: from 0.17.0, and on a `stage2_x86_64` profile at every version;
`emitStorageEnc` for scalars, optionals, arrays, error unions and futures; the enum instances for
an `enum(uN)` tag). Up to 0.16.0 with LLVM the encoding stays `intEncOf`.

The encoding is chosen per backend, three-valued (`Dialect.intPadding`): `loose` (LLVM up to
0.16.0: `intEncOf`), `extended` (LLVM from 0.17.0, self-hosted x86_64: `intEncExt`) and `unknown`
(a legacy schema-11 profile, whose backend is `unverified`, and any other backend). No encoding
is sound for `unknown`: `intEncOf` is wrong where the backend reads the whole ABI integer (the
counterexample above), `intEncExt` is wrong where it writes undefined padding (LLVM ≤ 0.16 then
reads a value the model calls `.unspecified`, and a store's padding bytes differ). So
`Check.checkPaddedStorage` rejects, on an `unknown` backend, every pointer to a storage type that
holds such an integer (fail closed; a bit-pointer accesses its whole host integer and is exempt).
Counterexample of the old behaviour: `enc_exactness.i10ZeroPad` under `--profile legacy-abi64-le`
was translated with the LLVM ≤ 0.16 encoding; a Debug x86_64 build of the same source returns
`512`, the model `-512`. Now it is rejected (`check.sh`: the fixture relabelled legacy and as
`stage2_aarch64`, every version). The committed fixtures that were schema-11 with such integers
(the `layout` goldens, `bitops/qualified`, `packed-fields`, `padded-atomics`, `flow-time`) were
refreshed to schema-12 exports or LLVM profiles; their normalized AIR and translations are
unchanged.

## `bool` up to 0.16

Zig 0.14.1, 0.15.2 and 0.16.0 with LLVM store a `bool` with `store i1` and load it with
`load i1` (`FuncGen.store`, `loadTruncate`: `bool` is not `isAbiInt`); atomics widen it to `i8`
(`getAtomicAbiType`: `store atomic i8` of the zero extension, `load atomic i8` and `trunc`).
LangRef leaves bits 1 to 7 of a `store i1` unspecified and defines a `load i1` only on a byte a
`store i1` wrote. Zig 0.17.1 stores the zero extension as `i8` and loads `i8` with `trunc nuw`.
The model wrote `.int 1` at every version and read any byte `0x00`/`0x01` as a `bool`.

**Store side** (`Zig.boolEncLoose`, `ZigLean/Endian.lean`, bound by `Emit.emitStorageEnc` and
`Sem.boolEnc` wherever the dialect does not store integers extended: LLVM up to 0.16.0 and an
unknown backend). A `bool` store writes `Byte.mask 1 b`: bit 0 defined, so a `u8` read of it is
`.unspecified` (`boolEncLoose_byte_unspecified`; `boolByte` is `unspecified` up to 0.16 and `0x1`
from 0.17). `Byte.ofDefBits` writes the same defined bit as `.part 1`, so `.mask 1` marks the byte
of a `store i1` and nothing else.

**Load side** (maintainer decision 2026-12-20: a narrow premise, not strict modelling, which would
read std's atomic `bool` flags that std reads with plain loads as no value). A `bool` load reads
`.mask 1 b` (LangRef: the byte of a `store i1`), and the byte `0x00`/`0x01` of any other store by
premise [TRU-07](../premises.md#tru-07). A byte with a bit above bit 0 set is `.illegal`; every other
byte is `.unspecified` (`boolEncLoose_decode_eq_pure`, `ZigLean/EndianLemmas.lean`).

Counterexample to the first draft (#1270 before the premise), which read every `.part m` byte
with `m ≥ 1` whose defined bits are 0 or 1:

```zig
pub const Bit0 = packed struct(u8) { b: bool, rest: u7 };
pub fn boolOfBitStore(b: bool) u8 {
    var p: Bit0 = undefined;   // 0xaa in safe modes
    p.b = b;                   // bit-pointer store: the model's byte is `.part 1 b`
    return @intFromBool(@as(*const bool, @ptrCast(&p)).*);
}
```

The draft model returned `0` for `boolOfBitStore(false)`. Native ReleaseSafe code of 0.14.1,
0.15.2 and 0.16.0 on x86_64-linux, aarch64-linux and aarch64-macos returns `0xaa`: `load i1`
widens to a byte load and LLVM asserts the bits above bit 0 zero (`AssertZext`), so the junk bits
of `undefined` flow into `@intFromBool`. The model now reads `.part 1` as `.unspecified`
(`boolOfBitStore_unspecified`, row `row_bool_loose_part`). The same assertion is why TRU-07 covers
only `0x00` and `0x01`.

Native rows (`tests/roadmap/enc-exactness`, `check.sh --native`, three targets, ReleaseSafe and
Debug, four versions): `boolOfU8` (0 and 1), `boolOfAtomicU8`, `boolOfMemset`, `boolRoundTrip` and
`boolOfAtomicBool` read bit 0 everywhere; `boolOfBitStore` as above. The model's lines match
every ReleaseSafe row. Mutants (ba) (a load reads bit 0 of any defined byte) and (bb) (a load
reads `.part` bytes, the draft) of `scripts/mutate.sh` are killed by these proofs.

Residual (fail closed, as before this change): an atomic `bool` store writes the bytes of a `u1`
(`Byte.part 1`, `atomicStoreAt`'s `intBytes`), where native code writes the zero extension, so a
plain `bool` load after it is `.unspecified` (`boolOfAtomicBool`). Atomic messages that carry the
native zero extension would make that load read by TRU-07.

## BUG-3: `?E` and `E!void` in memory at a padded error width, 0.17.1 LLVM

Reproduced on the current pins (2026-12-20). With an `--error-limit` whose error integer has padding
bits (`errorSetBits` not 8, 16 or 32), Zig 0.17.1's LLVM backend lowers a `?E` and an `E!T` whose
`T` has no runtime bits to the error integer itself (`Object.lowerType`) and stores and loads it as
an integer with padding bits, with the extension taken from `Type.intInfo`, which is `unreachable`
for an optional or error-union type (`FuncGen.store`/`FuncGen.load`). The stock release compilers
emit `sext` and `trunc nsw` (IR of 0.17.1, Debug and ReleaseSafe), while an `E` is stored `zext` and
loaded `trunc nuw`. The model stored both symbolically (`optionalErrorEncW`) and read the stored
error back through either type.

Counterexample (`tests/roadmap/enc-exactness/opt_error.zig`, `--error-limit 63`, `error.E39` has
code 40, top bit set): `sameOptAndErr(error.E39)` stores the error as a `?E` and as an `E` and
compares them through `*E`. The model (all versions) returns `true`; native 0.17.1 ReleaseSafe
returns `false` on x86_64-linux, aarch64-linux and aarch64-macos (LLVM folds
`icmp eq (trunc nuw a), (trunc nuw b)` to a comparison of the bytes `0xe8` and `0x28`). Debug
(LLVM, and the self-hosted x86_64 backend) and every mode of 0.14.1–0.16.0 return `true`
(`expected/opt-error-*.txt`). A wider probe (600 errors, `--error-limit 1023`) shows the bytes:
a `?E` store of code `0x272` writes `0xfe72`, an `E` store `0x0272`, and on x86_64 ReleaseSafe a
`?E` payload read through `*E` also compares unequal to the error. The compiler code is undefined
behaviour of the compiler, so no encoding models it: other compiler builds may emit anything.

Fix (fail closed): `Dialect.errIntReprUndefined` (LLVM from 0.17) and `Check.checkErrIntStorage`
reject, at a padded error width, every type of a function that holds such a value in memory
(`storesErrIntRepr`: a pointer to it, an aggregate with one inside). A `?E` outside memory stays,
and so do the widths 8, 16 and 32 and every other backend and version. `check.sh` checks the
rejection on 0.17.1, the translation of the same AIR relabelled to the self-hosted x86_64 backend,
and on 0.14.1–0.16.0 the translations with kernel-checked results (`OptErrorModel.lean`) equal to
the native outputs; `error-width`'s 0.17.1 exports at 2, 10 and 17 bits are rejected and the rest of
those programs is still executed. Upstream draft:
[optional-error-padded-store.md](../upstream/optional-error-padded-store.md) (row for #131). The
native byte images of `error-width` (`native/expected-mismatches-0.17.1.txt`, `enc some_eq_plain`)
are the same compiler behaviour, recorded before; they are now evidence for the rejection, not an
accepted mismatch of a translated program.

## Regression rows

`tests/roadmap/enc-exactness/` (`README.md`): `Rows.lean`, one kernel-checked row per value kind
(exact round trip, undetermined bits `.unspecified`); `check.sh`, the fixture translated for all
four versions, its kernel-checked results (`Model.lean`) and its model lines against the recorded
native outputs of the three targets, including the model-handle row `allocatorWordIsZero` of
`model-handle-bytes.md`.
