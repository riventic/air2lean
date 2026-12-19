# Packed representations and logical casts (L07, L08)

One mechanism serves packed fields, bit-pointers and Zig 0.17's logical `@bitCast`: the class
`Zig.Packed α n`, a type's `n`-bit logical representation (`ZigLean/Packed.lean`), with the
instances of `ZigLean/PackedRepr.lean` for floats, packed unions, arrays and vectors.

- A packed struct or union field can be an integer, `bool`, float, enum, packed struct, packed
  union, or (Zig 0.14.1 and 0.15.2 only) a vector of these (`packedBits`).
- `Packed.mask` gives the determined bits of a value. A NaN has none, because the model's
  canonical NaN stands for every NaN. Undefined bits of a packed union's bytes are not
  determined either.
- Wherever bits become observable, an undetermined bit is undefined and never the model's
  choice:
  - `Packed.toBits?` (`@bitCast`) throws `.unspecified`;
  - a bit-pointer store (`storeBits`) leaves the field undefined;
  - a packed struct's memory image (`Packed.encodeOf`) has undefined bits there.
- A Zig 0.17 `@bitCast` of any type with a logical bit representation is
  `Packed.toBits?` followed by `Packed.ofBits?`. This covers nested arrays, arrays and vectors of
  floats, enums, packed structs and packed unions, and packed unions themselves. An enum item
  without a name is `.illegal`: Zig 0.17 checks only a scalar enum result.
- Up to 0.16, a packed struct or union and another packable scalar of the same bit size
  (`packedScalarCast`) cast through the same class. A packed union in an array or `extern`
  representation cast is its bytes (`Zig.reprCast`).
- `Packed.bitCast_roundtrip` states the round-trip condition. The source's bits must all be
  determined and must give the source back. The destination must take every bit pattern as
  itself.

| File | Role |
|---|---|
| `packed_casts.zig` | Packed-union and float fields through bit-pointers; packed unions, floats, float arrays and vectors in `@bitCast`. Compiles with the same results on 0.14.1, 0.15.2, 0.16.0 and 0.17.1 |
| `logical017.zig` | 0.17 logical casts: nested arrays, arrays and vectors of floats, enums, packed structs and unions, packed union ↔ `[4]u4`. Each is a compile error or a different memory reinterpretation before 0.17 |
| `vector_fields.zig` | A vector as a packed-struct field (0.14.1 and 0.15.2; 0.16 made it a compile error) |
| `auto_items.zig` | 0.14.1 and 0.15.2 check only the outer types of a `@bitCast`. An array of `auto` structs or tagged unions is then a memory reinterpretation with the compiler's layout (`ZigVersion.bitCastAutoItems`) |
| `sentinel_arrays.zig` | A sentinel-terminated array in a memory cast (0.14.1, 0.15.2, 0.16.0): `@bitSizeOf` counts the sentinel, which is one more item of the source's bytes and of the result. `sentInit`: 0.14.1 does not store the sentinel of an array initialized at run time, so its byte is undefined there |
| `void_casts.zig`, `void017.zig` | Zero-bit casts: `[4]void`, `[0]u8` and `u0` in every version; `void` itself in 0.17. Sema folds them, so their exports hold no `bitcast` |
| `packed_eq.zig`, `packed_eq016.zig` | `==` and `!=` of packed structs (every version), of packed unions and `switch` on a packed struct (0.16.0, 0.17.1): the backing integers are compared (`Zig.Packed.eq?`). A NaN field makes the result `.unspecified` (native x86_64 makes a NaN with the sign set, aarch64 without), +0 and −0 differ, a packed union's padding bits are not compared ([audit](../../../docs/architecture-audit/2026-12-08-packed-eq-nan.md)) |
| `packed_const016.zig` | Packed-union constants as operands (0.16.0, 0.17.1): of `==`, `!=`, `switch` items and a call. The export prints them from the backing integer, `@bitCast(@as(uW, k))` or `@bitCast(@as(iW, k))`, and on 0.17 with an explicit backing integer `@fromBackingInt(k)`. Widths 3, 12 (signed backing), 16, 32 (a float field) and 128 bits. `native016.zig` prints its lines, because its syntax is an error before 0.16 |
| `zero_bits.zig` | Constants with zero-bit fields (`u0`, `void`, `enum(u0)`, `[3]u0`) in packed, ordinary and `extern` structs (0.15.2, 0.16.0, 0.17.1). The export writes such a field as `undef`, but the field has one value and no bits, so the constant is defined (`Json.lean`'s `zeroBitVal?`). 0.14.1 is not exported (Scope) |
| `air-handwritten/<version>/void_cast/` | The `bitcast` of zero-bit types as an instruction (0.16.0 memory cast, 0.17.1 logical cast), written by hand because no compiler emits it; retained translations `PackedCasts/<version>/VoidCast.lean`, results in `ModelVoidCast.lean` |
| `air-handwritten/0.15.2/reject_padded/` | `opt_items.intToU24s` as a legacy (schema 11) export without its profile: a representation cast of a padded integer on a profile that names no backend is rejected |
| `reject_lanes.zig` | Rejected: a lane pointer into a vector field of a packed struct, which 0.14.1 and 0.15.2 miscompile ([upstream draft](../../../docs/upstream/packed-vector-lane-ptr.md)) |
| `reject_sentinel.zig` | Rejected on 0.17.1: a sentinel-terminated array in a logical cast. Comptime evaluation, the LLVM backend and the self-hosted x86_64 backend give three different results ([upstream draft](../../../docs/upstream/bitcast-sentinel-array.md)) |
| `opt_items.zig` | 0.14.1 and 0.15.2: an array of non-pointer optionals is a memory reinterpretation too. Each item is its payload, a flag byte at the payload's size, then padding (`Enc (Option α)`). Payloads covered: integers (`u0`, `u12`, `u24`, `i8`, `u8`, `u16`, `u64`, `u128`), `bool`, every float width, an enum, arrays, optionals, `extern`, packed and `auto` structs and a vector. Exported for the LLVM backend (`air/<version>/opt_items`) and for the self-hosted x86_64 backend (`opt_items_x64`) |
| `tuple_items.zig` | 0.14.1 and 0.15.2: an array of tuples is a memory reinterpretation too, each field at the exporter's offset, padding undefined (`Zig.Enc.tupleCons`, `ZigLean/Mem/Tuple.lean`). Covered: padding between and after fields, a tuple field of a tuple, arrays, `bool`, an enum, a float, `extern` and packed structs as fields, a one-field tuple, optional tuples, a tuple field of an `auto` struct item |
| `error_items.zig` | 0.14.1 and 0.15.2: an array of error storage is a memory reinterpretation too. Each error is the error integer holding its code in the compilation's numbering, which the exporter writes beside the AIR (`error-table.air2lean`); `?E`'s null is code 0, `E!T` is the code and the payload at the error-union offsets, `?(E!T)` has a flag after the error union (`ZigLean/Mem/ErrRepr.lean`). Covered: error sets, `anyerror`, `?E`, `E!void`, `E!u16`, `E!S` (an `auto` struct), `?(E!u8)`, nested arrays. Code 0 in an error set, a code without an error and the code of an error outside the item's set are `.unspecified` (natively a corrupt value; `ModelErr.lean`). The codes differ between compilations and build modes, so `native.zig` builds its inputs from its own codes and maps results back to names (`ixs`), and `ModelErr.lean` does the same with the exported table |
| `tuple_fields.zig` | 0.14.1 and 0.15.2: a tuple below an item is decoded by the cast's own encodings field by field, so a tuple field may be whatever an item may be. Covered: an error set, `anyerror`, `?E`, `E!u8` and `?(E!u8)` as tuple fields, `?u8` (a flag byte other than 0 or 1 is `.unspecified`), an `auto` struct and a tagged union as tuple fields, and an error in a tuple field of a tuple, of an optional tuple and of an error union's payload tuple. Codes as for `error_items.zig` (`ModelTupleFields.lean`) |
| `struct_fields.zig` | 0.14.1 and 0.15.2: an `auto` struct below an item is decoded by the cast's own encodings field by field (`Zig.Enc.record`, the struct's registered instance with the cast's field dictionaries, at the compiler's field order), so a struct field may be whatever an item may be. Covered: an error set, `anyerror`, `?E`, `E!u8` and `?(E!u8)` as struct fields, `?u8`, a tuple holding an error or an optional, a nested struct holding an error, a tagged union beside an error; a struct holding an error as a tuple field, an optional payload and an error union payload; a tagged union item whose payload is an `auto` struct. Codes as for `error_items.zig` (`ModelStructFields.lean`; `instEnc_record`: the registered instance is `Zig.Enc.record` at the fields' storage dictionaries) |
| `union_payloads.zig` | 0.14.1 and 0.15.2: a tagged union below an item is decoded by the cast's own encodings (`Zig.Enc.tagged`: the tag, then the active field's payload, at the compiler's offsets; the union's registered instance at its arms `encArms` with the cast's payload dictionaries), so a payload may be whatever an item may be. Covered: an error set, `anyerror`, `?E`, `E!u8`, `?(E!u8)` and `?u8` (beside a `void` field) as payloads, an `auto` struct holding an error as a payload, and a union holding an error as an `auto` struct's and a tuple's field; `u16`-tagged unions (tag at 0, no padding) and default-tagged ones (payload first). The file's only error-bearing casts are below union payloads: the exporter writes the error table for them (`holdsErrors`). Codes as for `error_items.zig` (`ModelUnionPayloads.lean`; `instEnc_tagged`) |
| `reject_items.zig` | Rejected on 0.14.1 and 0.15.2 (compile errors from 0.16.0): optional pointers in items and struct fields (pointer bytes carry provenance), and a tuple with a comptime field |
| `reject_errwidth.zig` | Rejected on 0.14.1 and 0.15.2: error items in a cast exported with `--error-limit 1000`, whose `u10` error integer has padding bits (which a load reads is the backend's) |
| `reject_ptrfield.zig` | Rejected on 0.14.1 and 0.15.2 (a compile error from 0.16.0): a pointer field in a packed struct, which has no bits in the model (Scope) |
| `reject_parentptr.zig` | Rejected: `@fieldParentPtr` to a packed struct, from a bit-pointer or a byte pointer. The LLVM backend computes another address on every supported version ([upstream draft](../../../docs/upstream/field-parent-ptr-packed.md)); exported for 0.14.1 and 0.17.1 |
| `reject/expected.txt` | Every function of the rejected sources with the text its diagnostic must contain; each is translated alone |
| `expected/wrong.txt` | Results of wrong models (the sentinel left out of the bits, the sentinel forced to the type's, `void` with bits, bytes swapped, an optional item's flag byte elsewhere, a tuple item's fields packed, reordered or reversed, packed `==` as structural or float equality). The comparison with the model's lines and with the native output must reject each one |
| `compile-errors/` | Casts that Sema rejects, with `expected.txt` per version. An `auto` struct, tuple or tagged union fails on every version. Arrays of `auto` structs and tagged unions fail from 0.16.0, and an `extern` struct from 0.17.0 |
| `air/<version>/<source>/` | Patched-compiler exports (x86_64-linux, baseline, ReleaseSafe), declared in `exports.json` and pinned by `exports.lock.json` (`scripts/fixture-exports.py`) |
| `PackedCasts/<version>/<Source>.lean` | Their retained translations (`<version>` as a name: `V0_17_1`; `<Source>` one of `PackedCasts`, `Logical017`, `VectorFields`, `AutoItems`, `OptItems`, `OptItemsX64`, `TupleItems`, `ErrorItems`, `TupleFields`, `StructFields`, `SentinelArrays`, `VoidCasts`, `Void017`, `PackedEq`, `PackedEq016`, `ZeroBits`, `PackedConst016`) |
| `PackedCasts/<version>/{Model,ModelLogical,ModelVector,ModelAuto,ModelOpt,ModelTuple,ModelErr,ModelTupleFields,ModelStructFields,ModelSentinel,ModelVoid,ModelVoid017,ModelEq,ModelEq016,ModelZero,ModelConst016}.lean` | Kernel-checked results (`decide +kernel`) of the translations, then `main` prints `native.zig`'s lines (`native016.zig`'s from 0.16) (`ModelOptX64.lean`: theorems only). Each is written for the newest version of its source; the older versions' modules are that one with the version renamed (`scripts/fixtures.py instance ... --write` after an edit) |
| `PackedCasts/Show.lean` | The models' formatting of results as `native.zig` prints them |
| `native.zig`, `expected/<version>.txt` | The native program and its output (stock Zig, x86_64-linux-musl ReleaseSafe and Debug print the same) |

```sh
lake build ZigLean Air2Lean air2lean
bash tests/roadmap/packed-casts/check.sh                       # every version: translate, compare, prove, model = observed, rejection
AIR2LEAN_ZIG_NATIVE=<stock zig V> bash tests/roadmap/packed-casts/check.sh --native V
AIR2LEAN_ZIG_NATIVE=<stock zig V> bash tests/roadmap/packed-casts/check.sh --compile-errors V
python3 -B scripts/fixture-exports.py verify packed-casts   # fresh exports equal air/ (export: rewrite)
```

`--native` runs in Docker `linux/amd64`. Set `AIR2LEAN_X86_64_RUN` to change the runner; empty
runs on the host. A model line `unspecified` (a NaN's bits, tagged-union padding, the sentinel
0.14.1 leaves unwritten) matches any native value. Every other line must be equal, and each
wrong model of `expected/wrong.txt` must fail the comparison.

## Scope

- **Pointer fields.** Allowed in 0.14.1 and 0.15.2 packed structs and rejected: the model's
  pointers carry provenance, not bits. Zig 0.16 made them a compile error ("pointers cannot be
  directly bitpacked"). `reject_ptrfield.zig` asserts the diagnostic (`reject/expected.txt`).
- **Partly undefined packed values.** A packed struct whose host has an undefined bit loads as
  `.unspecified`. 0.14.1 and 0.15.2 read a field by loading the whole struct, so each fixture
  function defines its host first.
- **Sentinel of a cast result.** Up to 0.16 the last item of a `[n:s]T` made by a cast is the
  source's bits and is not checked against `s`, in the compilers and in the model. 0.14.1 and
  0.15.2 fold a comptime index `n` of such an array to `s` in Sema; the AIR then has the
  constant, and the model follows the AIR. The export has no sentinel value for an array type,
  so the model could not check it.
- **Rejected by name** (`reject/expected.txt`): a sentinel-terminated array in a 0.17 cast
  (upstream bug); an array of error sets or error unions (symbolic error storage) or of
  optionals of these or of pointers in a 0.14.1 or 0.15.2 cast, and a tuple item's field that an
  `auto` struct item's field could not be; a representation cast of an integer with padding bits on a profile that names
  neither the LLVM nor the self-hosted x86_64 backend; a sentinel
  array and a vector in a ≤0.16 cast; a pointer field in a 0.14.1 or 0.15.2 packed struct.
- **Optional items (0.14.1, 0.15.2).** A flag byte other than 0 or 1 is `.unspecified` in the
  model (`Zig.Enc.optionRepr`, the cast's own dictionary; `opt_intToU8sBadFlag`,
  `intToU8s_badFlag`). Native code reads any nonzero flag as non-null and goes on with a value,
  which the model does not choose; it is not illegal behaviour, so a proof has to exclude it.
  An optional field of an `auto` struct item is rejected. A null item's payload bytes and the
  padding are undefined, so a cast of them to an integer is `.unspecified`. A payload with
  padding bits (`u24`) is read with the profile's storage encoding. LLVM ignores the padding
  byte. The self-hosted x86_64 backend reads it as part of the value: a `?u24` made from the
  bytes `56 34 12 77` compares unequal to `0x123456` in a 0.15.2 Debug x86_64 build. The model
  of its export (`opt_items_x64`, `Zig.intEncExt`) says `.unspecified` there.
- **Not modelled** (fail closed): on a big-endian target, a packed union with a field narrower
  than the union (up to 0.15.2) and a byte pointer into a packed struct (`checkBigEndian`; this
  fixture is little endian only, `tests/roadmap/big-endian` has the big-endian rows); on 0.14.1,
  a constant literal that names a zero-bit field (`.z = 0`): its AIR keeps a dead field pointer
  into a non-pointer value or a reference to an instruction it dropped ("access through a value
  that is not a pointer", "unknown instruction ref 4"; `scripts/validate-air.py` rejects the
  export too, so `zero_bits.zig` is not exported for 0.14.1). A zero-bit field left to its
  default translates.
- **NaN bits.** A NaN's bits are never the model's choice: stored to memory and read as an
  integer, in a packed field, or compared through a packed `==` or `switch`, they are
  `.unspecified` ([floats.md](../../../docs/floats.md#nan-in-memory)). A `switch` case with several
  items compares all of them, so a NaN item makes the case `.unspecified` even after a matching
  item (an over-approximation).
