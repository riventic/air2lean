# Aggregate representation casts and optional pointers (L07)

Up to Zig 0.16.0, `@bitCast` of an array, `extern` struct or `extern` union reinterprets the
value's **in-memory representation**, padding included. Zig 0.17.0 changed `@bitCast` to the
logical bit order and made `extern` struct and union casts compile errors. The representation
casts below apply to AIR with `zig_version` 0.14.1, 0.15.2 or 0.16.0 only (`ZigVersion.bitCast` is `.memory`,
`reprCastApplies` in `Air2Lean/Check.lean`). Any other version, and a checker context without a version, rejects
them. The optional-pointer rules are pointer casts, not `@bitCast`s, and apply to every Zig
version (a context without a version rejects them too).

## Representation casts

A `bitcast` whose two types differ and that has an array, `extern` struct or
`extern` union on either side translates to `Zig.reprCast T x` (`ZigLean/Mem/Repr.lean`). A
packed struct or union and another packed struct or union, a float or a `bool` of the same bit
size cast through their bits (`packedScalarCast`, `Zig.Packed.bitCast`) in every version:

1. Encode `x` with its `Zig.Enc` instance. Struct padding, the padding after a `uN` in its ABI
   slot (`u24` in 4 bytes), and the bits above a `uN` with `N % 8 ≠ 0` are undefined
   (`Byte.undef`, `Byte.part`).
2. Pad that image with undefined bytes to `T`'s size and decode `T` from it.

A destination part that needs an undefined bit throws `.unspecified`. Zig leaves those bits
open, and the model does not choose a value. A struct or array is a Lean value, so if any field
or item would hold an undefined bit, the whole cast throws. An `extern` union keeps its bytes,
so its undefined bytes throw only when a field read needs them.

The checker accepts the cast when both sides are an integer, float, `bool`, packed struct,
array, `extern` struct, `extern` union or vector, every part has a guaranteed in-memory layout,
and both sides have the same 0.16.0 `@bitSizeOf` (`reprBitSize`). For an array, the size is
`(len-1)·8·@sizeOf(E) + @bitSizeOf(E)`; for an `extern` type, the ABI size in bits; for a
vector, `len·@bitSizeOf(lane)`. A vector's memory image is its bit-packed lanes
(`Vec.packedEnc`, L09), as Zig 0.16.0's LLVM `bitCast` reinterprets it; `ZigLean/VecCast.lean`
proves vector → integer is `Vec.packBits`, integer → vector splits the lanes, and the round trip.
`[n]T` ↔ `@Vector(n, T)` is not a representation cast: lane `i` is item `i` for every item type
(0.16.0 copies a padded item such as `u24` lane by lane), so it is translated lane-wise
(`vectorLaneCast?`). An array and a vector of other item types are a representation cast only
when the source's items fill whole bytes (otherwise 0.16.0 copies item by item into lanes of
another type). A packed union is its bytes (its backing integer).

A sentinel-terminated array `[n:s]T` is `n + 1` items, in the type's bit size
(`lenIncludingSentinel`), in memory and in the model's value (`Vector T (n+1)`), so its cast is
the same reinterpretation: the sentinel is the last item of the source's image, and the last item
of a result is the source's bits. The cast does not check them against the type's sentinel, as
the compilers do not (0.16.0 reads the item back from memory; 0.14.1 and 0.15.2 read it from
memory at a runtime index, and Sema folds a comptime index `len` to the sentinel, which the AIR
then has as a constant). A sentinel array and a vector are rejected: up to 0.15.2 the LLVM
`bitCast` copies the items without the sentinel. `void` has no bits (an array of `void` and `u0`;
Sema folds these casts). `tests/roadmap/packed-casts`: `sentinel_arrays.zig`, `void_casts.zig`.

The checker rejects casts that involve these parts at any depth, each with its own diagnostic
(`reprBitSize`): an `auto` struct or a tagged union (no guaranteed layout, which Sema also
rejects at the outer type in every version, `tests/roadmap/packed-casts/compile-errors`), a slice,
a tuple, error storage, an optional, or a pointer or optional pointer. One exception follows Sema:
Zig 0.14.1 and 0.15.2 check only the outer types, so an *array item* may be an `auto` struct or a
tagged union (`ZigVersion.bitCastAutoItems`); its memory image is the exporter's layout, padding
undefined and the tag included (`tests/roadmap/packed-casts/auto_items.zig`). So may a tuple
(below). So may a
non-pointer optional (`opt_items.zig`): its payload (any such item), a flag byte at the payload's
size, then padding, the flag's offset pinned by the exporter's layouts. It is decoded with the
cast's own dictionary (`Zig.Enc.optionRepr`): a flag byte other than 0 or 1 is `.unspecified`.
Native code reads any nonzero flag as non-null and goes on, and nothing in Zig makes that
illegal behaviour, so the model must not say `.illegal`, which a partial-correctness proof may
drop (`Error.nativeStops`); the core `Enc (Option α)` still does, for an optional loaded from
memory (`docs/architecture-audit/2026-11-26-optional-flag-illegal.md`). The rule covers an
optional array item and such an item's optional payload; an optional field of an `auto` struct
item is rejected. The bytes are decoded with the profile's storage encodings
(`Dialect.intPadding`): the self-hosted x86_64 backend reads a `u24` payload's padding byte as
part of the value, so on its profile a padding byte that is not the extension is `.unspecified`.
On a backend whose padding encoding the model does not have (the C or wasm backend, a legacy
profile) a padded integer in a repr cast is
rejected, fail closed as `checkPaddedStorage` does for a padded integer in memory; before, such
a cast was decoded with LLVM's encoding whatever the backend
(`tests/roadmap/aggregate-casts/check.sh`). An optional pointer item, which those two
versions accept too, stays rejected by name (`reject_items.zig`).

So is error storage a memory reinterpretation (`error_items.zig`): an error set (`anyerror`
too), `?E`, `E!T` or `?(E!T)` as an item, an optional item's payload or an error union item's
payload. There an error's bytes are the error integer holding its code in the compilation's
numbering (`ZigLean/Mem/ErrRepr.lean`: `Zig.errorCodeEnc`, `optionalErrorCodeEnc`,
`errorUnionCodeEnc`, at the target's byte order: `tests/roadmap/big-endian/err_casts.zig`), not the
symbolic bytes the model stores elsewhere, so the cast needs that
numbering: the patched exporter writes `error-table.air2lean` for such a cast
(`docs/air-json.md` §Error table) and the translator rejects it without one. `?E` has no flag
(null is code 0); `E!T` is the code and the payload at the error-union offsets (code 0: the
payload); `?(E!T)` has its flag after the error union. Natively the cast checks no code: code 0 in
an error set, a code without an error and the code of an error outside the item's set go on as a
corrupt value (`==` is false, `@intFromError` returns the code, a later `switch` panics "switch on
corrupt value"), so the model says `.unspecified` there, not `.illegal` (as for an optional's
flag). The cast decodes every item, so such a code in an item the program never reads still
makes the result `.unspecified` (a conservative over-approximation, `ModelErr.intToGrid_unreadCorrupt`). An error integer with padding bits (`--error-limit 1000`: a `u10`) is rejected, since which
of them a load reads is the backend's (`reject_errwidth.zig`). So is error storage as a tuple
field, an `auto` struct field or a tagged union's payload of any of these (below). A
comptime-known operand crashes the 0.14.1 and 0.15.2 compilers
([upstream draft](upstream/bitcast-comptime-error-array.md)); the fixture's operands are runtime
values.

A tuple below an item is a memory reinterpretation too (`tuple_items.zig`): an item, an optional
item's payload, a field of a tuple or `auto` struct item. Its bits are its ABI size and its image
is the exporter's layout, each field at its offset (the tuple rule, [Tuples in
memory](#tuples-in-memory)) and the padding undefined: `Zig.Enc.tupleCons`/`tupleLast`
(`ZigLean/Mem/Tuple.lean`) build the dictionary of the right-nested Lean product from the last
field to the first, and `modelLayout` checks each field's layout against its type's. A tuple is no container of its own
there: the cast's own dictionaries decode its fields (`emitStorageEnc` threads `reprOpt` into
`tupleCons`), so a tuple field takes whatever an item takes (`tuple_fields.zig`): error storage
over the compilation's numbering (the exporter writes `error-table.air2lean` for an error in a
tuple field of an item too), a non-pointer optional with the cast's flag rule, an `auto` struct or
a tagged union, also below a tagged union's payload (`Zig.Enc.tagged`, below). A field
is decoded with the profile's storage encoding, as an optional's payload is: an integer field with padding bits (`struct { u24, u8 }`, `struct { i12, u8 }`) ignores
them on the LLVM backend and reads them as part of the value on the self-hosted x86_64 backend,
whose model says `.unspecified` unless they are the extension (`tuple_items_x64`,
`ModelTupleX64.lean`). The LLVM model is conservative for the bits above an `iN`/`uN` in its last
byte: it decodes the field only when they are zero and says `.unspecified` otherwise (natively
LLVM ignores them; `ModelTuple.intToOdd10_upper`). Elsewhere in memory a tuple is stored by the
same dictionary ([Tuples in memory](#tuples-in-memory)). An array of empty tuples
cannot be exported: the Debug-built 0.14.1 and 0.15.2 compilers reach `unreachable` in Sema on
its cast ([upstream draft](upstream/bitcast-empty-tuple-array.md)).

An `auto` struct below an item is decoded the same way (`struct_fields.zig`): the cast binds
`Zig.Enc.record` (`ZigLean/Mem/Tuple.lean`), the struct's registered instance with the cast's own
field dictionaries, each field at the exporter's offset (the compiler orders the fields by
alignment). The registered instance (`emitEnc`) is `Zig.Enc.record` at the fields' storage
dictionaries (`ModelStructFields.instEnc_record`), so the two dictionaries of a struct
differ only in the field dictionaries the cast chooses. A struct field thus takes whatever an item
takes: error storage over the compilation's numbering (the exporter follows struct fields for
`error-table.air2lean` too), a non-pointer optional with the cast's flag rule, a tuple, a nested
struct; and such a struct may be a tuple field, an optional payload or an error union payload. A
struct that holds an `anyerror` has no registered instance (it is in memory only as a cast
operand); one that holds a tuple has one, with the tuple's dictionary at that field.

A tagged union below an item is decoded the same way (`union_payloads.zig`): the cast binds
`Zig.Enc.tagged` (`ZigLean/Mem/Tuple.lean`: the tag at its offset, then the payload of the field the
tag names, by the union's arms), at the union's arms `U.encArms` applied to the cast's own payload
dictionaries. Every tagged union's registered instance is emitted as `Zig.Enc.tagged` at the same
arms applied to its payloads' storage dictionaries (`emitEnc`; `ModelUnionPayloads.instEnc_tagged`),
so the two dictionaries of a union differ only in those arguments. A payload thus takes whatever an
item takes: error storage over the compilation's numbering (the exporter's error-table trigger
follows tagged union payloads), a non-pointer optional with the cast's flag rule, a tuple, an `auto`
struct holding them. A union whose payload has no registered dictionary (a struct holding
an `anyerror`) has its arms only. An `extern` container's fields keep its registered instance
(`inField`), where error storage and optionals stay rejected.

Pointer-bearing repr casts are rejected (fail closed): the model's pointer bytes carry provenance and are not integer bits, so it could not
give Zig's address there. It also rejects casts whose bit sizes differ. Enums, pointers and
optionals on the outer side are rejected as before.

## Tuples in memory

A tuple is in memory like any other value at every version: a load, a store, a field pointer, a
field of a struct, a union payload, an array item, an optional or error union payload
(`tests/roadmap/tuple-memory`). Its storage dictionary is `Zig.Enc.tupleCons`/`tupleLast` at the
exporter's offsets, bound at each access (`emitStorageEnc`); a container that holds a tuple
stores it with that dictionary at the tuple's field.

**One rule at every version.** Zig 0.14.1 to 0.17.1 lay out a tuple by the same code
(`Type.structFieldOffset` of a `tuple_type`): unlike an `auto` struct, the fields stay in
declaration order, each at its predecessor's end rounded up to its type's ABI alignment, and the
size is the last end rounded up to the tuple's alignment. `struct { u8, u32, u8 }` is 12 bytes at
offsets 0, 4, 8, where the `auto` struct of the same fields is 8 bytes at 4, 0, 5. The checker
compares the exporter's offsets and size with this rule (`tupleLayoutError?`) and rejects a
disagreement. Native probes confirm it on x86_64, aarch64, s390x (big endian) and x86 (32-bit)
Linux at all four versions and on aarch64-macos at 0.16.0 and 0.17.1; the target's ABI alignment
of each field type is what varies (`u64` is 4-aligned on x86, `u128` 8-aligned on s390x).

**Comptime fields.** A `comptime` field of a tuple or an `auto` struct has no runtime storage. Every
backend skips it in the layout and in an `aggregate_init`, and Sema folds each read of it, so no
instruction reads or addresses one. The decoder drops these fields before anything else reads the
file (`ComptimeFields.erase`): the type is its runtime fields, `aggregate_init` and constants lose
the comptime items, and field indices count runtime fields. An instruction that reads or addresses
a comptime field is rejected. `tuple_fields.zig` has them between and after runtime fields, alone, in
a struct, below other tuples and in an `anytype` literal. A pointer to a comptime field
(`&t[0]`) is a pointer constant of its own (`comptime_field`) and stays rejected. So does a constant
tuple with a comptime field on a self-hosted backend up to 0.15.2, which writes it at wrong offsets
([upstream draft](upstream/stage2-comptime-tuple-constant.md)).

**What differs by version** is only which fields have storage, and each field type's own
encoding:
- Before 0.16 a tuple field of a type with one value (`void`, `u0`) is a comptime field
  (`@offsetOf` of it is a compile error). From 0.16.0 it is a runtime field at offset 0. So the
  model's value of `struct { u8, void, u16 }` has a `Unit` component from 0.16.0 on and none before
  (`zero_bit.zig`). The rule does not compare a zero-bit field's offset.
- A field's type keeps its own deltas: a `u24`'s padding byte (zero at 0.17.1, undefined before),
  `f80`'s alignment.

A tuple whose size is not a multiple of its alignment is rejected. From 0.16.0 a zero-bit field's
alignment counts for the tuple's alignment but not for its size, so `struct { u8, [0]u64 }` has size
1 and alignment 8, and the items of an array of it are 1 byte apart
([upstream draft](upstream/tuple-size-alignment.md)). Before 0.16.0 the `[0]u64` is a comptime
field and the tuple is its `u8`.

The dictionary is lawful by `ZigLean/Mem/TupleLaws.lean`: each level by one Boolean check of its
field against the ranges after it (`Enc.tupleCons_lawful_of`, `Enc.tupleCons_readsOnly`). A
proof of a whole-tuple load or store takes that `LawfulEnc` as an instance, and `fsym` walks it
with the dictionary bound locally. A load or store through a field pointer of a tuple's `pts` is
walked by `fsym` as a struct's field is ([proof-automation.md](proof-automation.md#fields)): the
bytes of a tuple hold each field at its offset (`Enc.tupleCons_decode_extract`), and a field
written there gives the tuple with that field replaced (`Enc.tupleCons_decode_write`).

## In-memory coercions

`return f();` from `E1!T` into `E2!T`, where `E2` has every error of `E1`, is an in-memory coercion
(`Sema.coerceInMemoryAllowed`): the value is unchanged. The rule is recursive and the same at
every version: an error set into a larger one, a pointer into one with fewer rights (`[]T` into
`[]const T`, a weaker alignment), and error unions, optionals, arrays and tuples of such pairs. Up to
0.16.0 the AIR has a `bitcast`. 0.17.1 has an `error_cast` where only the error set changes, and
otherwise a stack slot that is stored at one type and loaded at the other.

The model has one Lean value for both types (an error is its name), so the cast is its operand
(`coercesInMemory`, `inMemoryCoercion?` in `Air2Lean/Air/Op.lean`). Through the stack slot the
error's code is decoded over the larger set. A cast into a set that lacks an error of the source
is not a coercion and stays rejected for an error union, an optional and an aggregate; for a plain
error set it is `Zig.errorIn`. The rule needs a decided representation of both types
(`decidedValueTy`): everything that the value holds has a known type, size and alignment and valid
error names. Otherwise the cast is rejected, also between two ids of one type
(`tests/roadmap/error-storage/Qualifier.lean`). `tests/roadmap/tuple-memory/tuple_fields.zig` has each form at every
version.

In a proof, `fsym` walks the stores and loads of such values with the rules of
`ZigLean/Sep/Mem/ReadsBack.lean`: `Enc.ReadsBack enc d v` says that the dictionary `d` reads `v` from
the bytes that `enc` wrote, and its pure lemmas cover error sets, optional errors, error unions of every
error width, optionals, tuples and structs, and tagged unions (`Enc.ReadsBack.tagged`, `Mem/Tagged.lean`)
by their active field, nested in any way. A payload needs no `LawfulEnc`: std's `Io.File.writeStreaming`
keeps an `Io.Cancelable!Io.Operation.Result` in a stack slot, whose payload is a tagged union of error
unions. Two shapes have no lemma, so a walk through their stack slot stops at the load: an array of
errors, and an optional whose payload is a struct or a tagged union (the payload's rules read it out of
the optional's bytes by `PrefixDecode`, which generated structs and unions do not have).

## Round trips: stated condition

`ZigLean/ReprCast.lean` (proof-only, not in the `ZigLean` umbrella):

- `reprCast_roundtrip`: if `Enc.encode y = Enc.encode x`, so that `x`'s bytes are exactly a
  `y` with no padding of either type and every byte defined, then `reprCast β x = pure y` and
  `reprCast α y = pure x`. This needs `LawfulEnc` of both types. The module provides
  `lawfulEnc_bitVec` (every width) and `lawfulEnc_vector` (arrays of lawful items).
  `reprCast_self` covers casting a value to its own type.
- Tuples (`ZigLean/ReprCastTuple.lean`, proof-only too, over `ZigLean/Mem/TupleLaws.lean`): `Enc.tupleLast_lawful` and
  `Enc.tupleCons_lawful` make a tuple's dictionary lawful
  when each field's is, each field lies inside the tuple and the fields do not overlap. The last
  is `Enc.Ignores` (the later fields do not read the bytes of an earlier one), which
  `Enc.tupleLast_ignores` and `Enc.tupleCons_ignores` discharge from the offsets alone. A tuple
  with padding is lawful too (its padding is undefined in the image and read by no field); only
  the round trip with an integer needs no padding, as for every other type
  (`reprCast_tuples_u64`: `[2]struct { u8, u8, u16 } ↔ u64`).
- `intOfBytes_undef`, `reprCast_int_undef`: an integer that needs an undefined byte throws
  `.unspecified`.
- Concrete cases: `[4]u8 ↔ u32` round-trips. `[2]u24 → u56` throws because it needs item 0's
  padding byte. `u56 → [2]u24` drops byte 3 into padding, so casting back throws.

No round trip is claimed without the condition.

## Optional pointers

`?*T` (single, non-C, non-allowzero pointee pointer) is `Option Zig.Ptr`, and null is `none`.
Its 8 bytes are zero (`optPtr_encode_null`). A wrapped pointer has the pointer's own bytes
(`optPtr_encode_wrap`).

| Zig | Model | Null rule |
|---|---|---|
| `*T` → `?*T` (`@ptrCast`, coercion) | `optPtrWrap p = some p` (Lean coercion), any version | never null (`optPtrWrap_ne_null`) |
| `@ptrCast(?*T)` → `*U` | `Zig.optPtrUnwrap` | null throws `.illegal` (`optPtrUnwrap_null`); safe builds check before the cast (ordinary AIR, `.panic` first) |
| `@intFromPtr(?*T)` | `Zig.optPtrAddr` | null is 0 (`optPtrAddr_null`) |
| `@ptrFromInt(n)` to `?*T` | `Zig.optPtrFromAddr` | 0 is null (`optPtrFromAddr_zero`); `n ≠ 0` is `optPtrWrap <$> ptrFromAddr n` |

`optPtrUnwrap_eq_pure`: unwrapping succeeds exactly on a wrapped pointer, so `?*T → *T → ?*T`
round-trips only for a non-null operand. A C/allowzero pointer converts to and from an
ordinary optional single/many pointer only through the explicit null mapping of
[null-pointers.md](null-pointers.md) (`Zig.ptrToOptional`/`Zig.ptrOfOptional`, checked before
these rules). Casts between optional pointers and slices or other integers, and between a
C/allowzero pointer and an optional slice, stay rejected.

The three rules hold for every Zig version. Sema rejects a `@bitCast` to or from an optional
pointer in 0.16.0 and in 0.17.1 ("cannot @bitCast from '?*u32'"), so such a `bitcast` in AIR is
always `@ptrCast`, `@intFromPtr` or `@ptrFromInt`, which 0.17.0's redefinition of `@bitCast` does
not touch. 0.17.1 writes the same instructions with their own tags (`ptr_cast`, `int_from_ptr`,
`ptr_from_int`; `Air2Lean/Air/Canon.lean` renames them to `bitcast`): for
`@intFromPtr(p)`, `@ptrFromInt(n)`, `@ptrCast(p)` and `@ptrCast(@alignCast(p))` on `?*T` the two
versions' AIR differs in these tag names only. `opt_pointers.zig` (the four conversions and
`@ptrCast(@alignCast(p))` from `?*u8`) is exported by every supported version
(`tests/roadmap/aggregate-casts/air-opt/<version>`), and the four exports translate to the same
text apart from the profile header (`AggregateCasts/OptPointers.lean`, the 0.17.1 one). Its
theorems (`AggregateCasts/OptProofs.lean`: the null rules, the misaligned `@ptrFromInt` and
`@alignCast` panics, unwrap of a nonzero address) therefore hold for every version, and its model
lines (`OptModel.lean`) equal the native x86_64-linux output of every version, ReleaseSafe and
Debug (`opt_probe.zig` runs the exported functions themselves; `opt_panic.zig` runs each
panicking case in its own process; `check.sh --native-opt VERSION`). The translated
`std.heap.PageAllocator` (`tests/roadmap/alloc-translated`: `map` takes `@intFromPtr` of the
`?[*]u8` hint and `@ptrFromInt`s the derived hint) uses the same rules on 0.17.1.

## Evidence

`tests/roadmap/aggregate-casts/` (`check.sh`):

- `air/<version>`: exports of `aggregate_casts.zig` (the probe's casts) by patched 0.16.0, 0.15.2
  and 0.14.1 compilers (x86_64-linux, ReleaseSafe), pinned by `exports.lock.json`.
  `AggregateCasts/Gen.lean` is the 0.16.0 translation, compared byte for byte; the other two
  translate to the same text apart from the profile header. The compiler also emits the
  `@ptrFromInt` alignment check and the `?*T` unwrap null check; `air-fast/0.16.0` (ReleaseFast,
  no safety checks) translates too.
- `AggregateCasts/Proofs.lean`, checked by kernel evaluation and `rfl`:
  - round trips without padding (`[4]u8 ↔ u32`, `extern struct {u32, u32} ↔ u64`, and the
    generic theorem instantiated);
  - padding results that throw `.unspecified` (`Padded → [8]u8`, `[2]u24 → u56`, an `extern`
    union built from a narrower field);
  - padding bytes dropped (`[8]u8 → Padded`), and the failed round trips;
  - the `extern` union field reads;
  - the optional-pointer null rules for every memory state, the misaligned `@ptrFromInt` panic, and
    wrap/unwrap for a pointer with a nonzero address.
- `Model.lean`: compares the model's result bytes with `probe.zig`'s output from stock Zig 0.16.0
  on aarch64-macos (`aarch64-macos-ReleaseSafe.txt`; Debug and ReleaseFast print the same; no
  qualified claim for those modes, [build-modes.md](build-modes.md)).
  Every defined byte agrees. A model padding byte (`--`) matches any native byte, which was
  `00` in this run but is unspecified. The three casts the model leaves `.unspecified` are only
  recorded.
- `Checker.lean`: every accepted cast is accepted for 0.14.1, 0.15.2 and 0.16.0 and rejected
  for no version; 0.17.1 rejects the representation casts and accepts the optional-pointer
  casts. It also checks the layout, bit-size and optional-pointer rejections.

The native probe covers only the listed values on one host. Packed unions, floats and float
arrays and vectors in casts, and arrays of `auto` structs and tagged unions (0.14.1, 0.15.2), are
exported for every version in `tests/roadmap/packed-casts`, with kernel-checked results and native
x86_64-linux outputs; casts of `auto` structs, tuples and tagged unions are compile errors there.
Sentinel arrays and arrays of `void` are exported there too (0.14.1-0.16.0), arrays of
optionals and of tuples (0.14.1, 0.15.2) with kernel-checked results and native outputs, and
arrays of error storage (0.14.1, 0.15.2) with kernel-checked results and native outputs of both
x86_64 backends (0.15.2's Debug build uses the self-hosted one). Vector casts are
exported for 0.14.1-0.17.1 in `tests/roadmap/lang-long-tail` (`vector_casts.zig`, with
`std.mem.eql`'s `mem.eqlBytes`), with native probes of every version.
