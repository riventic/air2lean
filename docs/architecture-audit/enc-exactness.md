# Encode/decode exactness of the memory model

Status: audit complete; BUG-1 and BUG-2 fixed (branch `codex/enc-exactness-2`); BUG-3 fixed
(branch `claude/enc-exactness-2`); one row OPEN: `bool` up to 0.16 (§Open: `bool` up to 0.16, a
draft fix on branch `claude/enc-bool-padding`).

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
| `bool` | `Enc Bool` | 0.17.0: exact (`store` zext `i8`). ≤0.16: `store i1`, bits 1–7 unspecified by LangRef, observed 0 on every target: OPEN (§Open: `bool` up to 0.16) |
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

## Open: `bool` up to 0.16

Reproduced on the current pins (2026-12-20). Zig 0.14.1–0.16.0's LLVM backend stores a `bool`
with `store i1` and loads it with `load i1` (`bool` is not `isAbiInt`; IR of
`boolByte` in `tests/roadmap/enc-exactness/enc_exactness.zig`); an atomic store is
`store atomic i8` of the zero extension. 0.17.1 stores the zero extension as `i8` and loads with
`trunc nuw` (exact). LLVM LangRef leaves bits 1–7 of a `store i1` unspecified, and a `load i1` of
bytes that no `store i1` wrote is undefined. Every LLVM code generator in use zeroes bits 1–7
(SelectionDAG legalization zero-extends in register, GlobalISel and x86 FastISel mask with 1), and
`boolByte` reads `0x01` on every target and mode (`expected/*.txt`). That is an observed byte, not a
guaranteed one: the model writes `.int 1` at every version, and `Model.lean`'s `boolByte_true`
states it for 0.14.1–0.16.0 too.

Failure scenario: a ≤0.16 program that reads a stored `bool` through a `u8` view gets `1` from the
model, while LangRef allows any value with bit 0 set (an LLVM version whose legalizer keeps the
register's upper bits writes them). No current code generator does it, so there is no native
counterexample.

Draft fix (no premise; branch `claude/enc-bool-padding`): `Zig.boolEncLoose`, the storage
dictionary of a `bool` where the dialect does not store integers extended (LLVM ≤0.16, unknown
backends): it writes `.part 1` (bit 0 defined), so an integer read is `.unspecified`, and it reads
`.int 0/1` and a `.part` byte with bit value 0 or 1. It regenerates the ≤0.16 translations that hold
a `bool` in memory and the proofs over them, so it waits for a regen batch. Open for the
maintainer: the load side. A `load i1` of a byte written by an atomic store, a `u8` store or a
`memset` is undefined by LangRef; modelling that strictly makes such reads `.unspecified` (atomic
`bool` flags read by a plain load in `std`), the alternative is a premise that a `load i1` reads bit
0 of a byte whose upper bits are 0.

## Regression rows

`tests/roadmap/enc-exactness/` (`README.md`): `Rows.lean`, one kernel-checked row per value kind
(exact round trip, undetermined bits `.unspecified`); `check.sh`, the fixture translated for all
four versions, its kernel-checked results (`Model.lean`) and its model lines against the recorded
native outputs of both targets, including the model-handle row `allocatorWordIsZero` of
`model-handle-bytes.md`.
