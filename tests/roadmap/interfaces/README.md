# Open interfaces (EXT-05)

Calls through an interface value that the caller passes in (docs/interfaces.md). The programs:

- `lists`: `examples/lists/lists.zig` (`push`, `reverse`, `freeAll`, `sum`, `evens`), whose
  `std.mem.Allocator` parameter can be any allocator;
- `mix` (`mix.zig`): `make` takes an allocator, `withFba` passes the program's own
  `FixedBufferAllocator`, so one dispatch has both a closure arm and the environment arm;
- `pair` (`pair.zig`): a struct without padding, made by `create` (`make`), used through its fields
  (`swap`) and given back by `destroy` (`take`), and the three in one function (`first`);
- `rnd` (`rnd.zig`): `roll` reads a byte from a caller-supplied `std.Random` (the second
  interface);
- `callbacks`: E02's `callbacks.zig`, from `tests/roadmap/callbacks` (exports and the
  per-version registries of the foreign `ext_visit`), with the `interfaces` entry of
  `registry-callbacks-0.17.1.json` (that fixture's 0.17.1 registry plus the entry; `check.sh`
  checks the models agree) merged in: a bare callback type opened;
- `sentinel`: M04's `tests/roadmap/sentinel-realloc/source.zig` (`make`, `append`, `resize`,
  `release` of a `[:0]u8`), whose `std.mem.Allocator` parameter can be any allocator;
- `wide` (`wide.zig`): the same four operations on a `[:0]T` of an item type wider than a byte
  (`Buf(T)` at `u16`, `u32` and `u64`): `(len + 1) * @sizeOf(T)` bytes at `@alignOf(T)`;
- `kinds` (`kinds.zig`): the same four operations for other item kinds, `Buf(T, A, z)` at a
  non-zero sentinel (`[:0xff]u8`), an optional pointer item (`[:null]?*u8`), a float item
  (`[:0]f32`) and an over-aligned slice (`[:0]align(16) u16`, made by `allocWithOptions`), and
  `copy`, a sentinel copy of a slice (`dupeSentinel`, `dupeZ` before Zig 0.17); and the
  integer-like items without padding bits that `wide` does not cover: `[:-1]i8`,
  `[:minInt]i16`, `[:minInt]i32`, `[:maxInt]i64`, `[:-1]i128`, `[:0]u128` and an
  exhaustive `enum(u8)` with the sentinel `.end`; and three integers with padding bits:
  `[:maxInt]u7`, `[:maxInt]u24` and `[:-1]i48`, and `[:false]bool`;
- `scalars` (`scalars.zig`): the same four operations for the remaining scalar item kinds: a float
  with padding bytes (`[:1]f80`), a packed struct and a non-exhaustive enum;
- `grow` (`grow.zig`): growth of the sentinel slice itself, `Buf(T)` at `u8` and `u32`: `append`
  and `resize` (`realloc` of the `[:0]T`), `move` (`remap`) and `fit` (the in-place `resize`).
  Zig 0.16.0 rejects these calls at compile time, so `grow` has no 0.16.0 export;
- `raw` (`raw.zig`): the lower-level entry points as a client calls them: `rawAlloc`,
  `rawResize`, `rawRemap` and `rawFree` at alignment 4, and the in-place `resize` of a `[]u32`.

`registry-alloc.json` opens `mem.Allocator.VTable` and `registry-random.json` opens `Random`
(the `interfaces` array of docs/external-models.md, premise EXT-05). `air/<version>/<program>`
are the patched-compiler exports for Zig 0.17.1, 0.16.0, 0.15.2 and 0.14.1, cut to the call
closure of each program's roots. `exports.json` declares them and `exports.lock.json` pins the
sources, the exporter and every file (`scripts/fixture-exports.py`,
[docs/coverage.md](../../../docs/coverage.md#fixture-exports)).

`check.sh` translates every program on every version, elaborates each translation, keeps the
0.17.1 translations byte for byte (`lists` as `Proofs/Lists/Open.lean`, the program of the
list proofs; the others as `Interfaces/{Mix,Pair,Rnd,Callbacks,Sentinel,Wide,Kinds,Scalars,Grow,Raw}.lean`), and runs
`test_cli.py`:
an unused entry, a type opened twice, a struct without function-pointer fields, a non-EXT-05
premise and `--proof-api` are rejected; without the registry every call keeps the closed
`.illegal` arm. It then checks the proofs (`fsym`, only the standard axioms), over the
0.17.1 translations and where the list says so over the older ones:

- `Proofs/Lists/Alloc.lean` (built with the `Proofs` library, not here): `push` and `freeAll` of
  `lists` for every allocator, from `CAllocSpec` of the environment's allocator at the vtable
  (`CVTable.env`);
- `MixSpec.lean`: `allocBytesAligned`, `create` and `make` of `mix` for every allocator, from
  `CAllocSpec` of the dispatch (`CVTable.dispatch`): one rule for the call whose arms are the
  FixedBufferAllocator and the environment;
- `ClosureCX.lean`: the dispatch through the FixedBufferAllocator's vtable is its translated
  code whatever the environment, and the counterexample to the unsound alternative: lifting the
  environment's contract to a vtable of the program would prove a double-issuing closure
  allocator correct;
- `PairSpec.lean`: `make`, `swap`, `take` and `first` of `pair` for every allocator, from
  `CAllocSpec` of the environment's allocator: a pair is its fields (`ptsFields`) and the rest of
  its grant (`FAllocInv.fieldsRest`), which has no byte, and `destroy` takes both. The rest of
  another pair's grant, or none, is rejected. Also checked over the 0.16.0, 0.15.2 and 0.14.1
  translations;
- `RndSpec.lean`: `roll` returns 1 to 6 for every `std.Random` whose fill function meets the
  library's `std.Random` contract (`FnSpec` with `randomFillPre`/`randomFillPost`): the same
  `Table`/`EnvFn` mechanism with the second interface's contract;
- `CallbacksSpec.lean`: E02's `callbacks.zig` (`tests/roadmap/callbacks`, its exports and
  per-version registries) with the callback type `Visitor` opened:
  `evaluate` for every callback from the contract (`FnSpec` with `visitPre`/`visitPost`) of the
  function the call runs,
  and `sumVisit`'s dispatch meeting it by its translated code;
- `SentinelSpec.lean`: `make`, `append`, `resize` and `release` of `sentinel` for every
  allocator, from `CAllocSpec` of the environment's allocator (`CVTable.env`), through the
  generated `allocSentinel`, `realloc`/`reallocAdvanced` and `free` wrappers: a sentinel buffer
  of `len` items is a grant of `len + 1` bytes with the sentinel last, on success and on
  `error.OutOfMemory` (M04). It is also checked over the 0.16.0, 0.15.2 and 0.14.1 translations;
- `WideSpec.lean`: the same for `wide` (`make16_spec` … `release64_spec`). Also checked over the
  0.16.0, 0.15.2 and 0.14.1 translations;
- `KindsSpec.lean`: the same for the four item kinds of `kinds` (`makeFf_spec` …
  `releaseOver_spec`: the sentinels `0xff`, `null` and `+0.0`, and the grant at alignment 16),
  and `copy_spec`: the copy's grant holds the source's bytes and the sentinel after them. Also
  checked over the 0.16.0, 0.15.2 and 0.14.1 translations. A float has no `LawfulEnc` instance
  (a NaN's bytes are undefined), so its walk takes the value-wise region rules of
  `ZigLean/Sep/Alloc/Region.lean` (§Items of any encoding); the sentinel `+0.0` reads back because
  it is not a NaN;
- `KindsIntSpec.lean`: the same for the integer-like items of `kinds` (`makeS8_spec` …
  `releaseBool_spec`: signed integers of 8 to 128 bits, `u128` at alignment 16, an
  `enum(u8)`, `bool`). Also checked over the 0.16.0, 0.15.2 and 0.14.1 translations. The
  integers and the enum are stored alike on every version. A `bool` is not (0.17.1 `store i8`;
  older `store i1`, `Zig.boolEncLoose`): its statement takes the encoding that the translation
  names (`boolEnc`, `--name-bool-enc`), and `check.sh` requires it to fail over the other one,
  exactly at the three theorems that state stored bytes;
- `ScalarsSpec.lean`: the same for the three item kinds of `scalars` (`makeExt80_spec` …
  `releaseOpen_spec`): `[:1]f80` (10 of 16 bytes hold the value), a `packed struct(u32)` with a
  signed field, and a non-exhaustive `enum(u16)` with an unnamed sentinel. Also checked over the
  0.16.0, 0.15.2 and 0.14.1 translations;
- `KindsPadExtSpec.lean` and `KindsPadLooseSpec.lean`: the same for the integers with padding
  bits of `kinds` (`makeU7_spec` … `releaseI48_spec`), one statement per encoding
  (`Dialect.intPadding`): Zig 0.17.1 stores the padding as the extension of the value
  (`Zig.intEncExt`; `KindsPadExtSpec`, with the axioms), 0.16.0, 0.15.2 and 0.14.1 leave it
  unspecified (`Zig.intEncOf`: undefined bits, so the statement holds for every value of the
  padding; `KindsPadLooseSpec`). `check.sh` requires each to fail over the other encoding's
  translations, exactly at the nine theorems that state stored bytes. The stated bytes are the
  native ones: `Interfaces/KindsPadBytes.lean` prints them by the translator's version rule, and
  `check.sh` compares them with `expected/<version>-x86_64-linux.txt`, the output of
  `native/padded.zig` (`check.sh --native VERSION`, x86_64-linux-musl ReleaseSafe in Docker),
  where an undefined bit matches either value (natively the older versions leave the allocator's
  `0xaa` in the padding);
- `GrowSpec.lean`: growth of the sentinel slice itself (`grow`), over the 0.17.1 translation:
  `append{8,32}_grant` and `resize{8,32}_grant` (`realloc`, a nonempty slice), `move{8,32}_grant`
  (`remap`: the new grant with the sentinel, or `null` and the old grant) and `fit{8,32}_grant`
  (the in-place `resize`, the contract's `resize` entry: `true` and the grant at the same
  pointer, or `false` and the old grant). `realloc{8,32}_empty` state a leak of Zig 0.17's std:
  `realloc` of an empty sentinel slice allocates anew and leaves the old one-item grant
  (`docs/upstream/realloc-empty-sentinel-leak.md`). The std of Zig 0.15.2 and 0.14.1 hands the
  allocator `len * sz` bytes of the `(len + 1) * sz`-byte grant, which is outside `CAllocSpec`:
  `GrowNeg.lean` refutes the eight statements of `append`, `resize`, `move` and `fit` over both
  translations (`¬ ∀ …`: one allocator that meets the contract, on which the client's code runs
  into `.illegal`);
- `RawSpec.lean`: the raw entry points of `raw` (`take_spec`, `fit_spec`, `move_spec`,
  `give_spec`, `refit_spec`): the contract's preconditions (`0 < len`, the grant at the call's
  alignment and at its own length) are the client's premises, and its postconditions the
  client's. Also checked over the 0.16.0, 0.15.2 and 0.14.1 translations. `RawNeg.lean` refutes,
  over all four translations, the same statements without one precondition each: a length that may
  be 0, a length that is not the grant's, a grant at another alignment. The witness of both
  negative files is the strict allocator of `ZigLean/Sep/Iface/AllocStrict.lean`, which meets
  `CAllocSpec` and answers a call outside it with `.illegal`.

The sentinel statements are generic (`ZigLean/Sep/Alloc/SentinelBuf.lean`): `made`, `appended`
and `resized` are stated once for every item size `sz`, log2 alignment `k` and sentinel bytes (a
buffer of `len` items is a grant of `(len + 1) * sz` bytes at alignment `2 ^ k`, the sentinel
item last), and `append_grant` and `resize_grant` are proved once from the shape of an instance's
code (`appendedAt`, `resizedAt`: the reallocated grant with the item and the sentinel written at
their byte offsets) and the size of its encoding. `SentinelSpec` is the instance `sz = 1`,
`k = 0`; `WideSpec` has `u16`, `u32` and `u64`; `KindsSpec` has `sz = 1, k = 0` with the sentinel
`0xff`, `sz = 8, k = 3` (`?*u8`, `null`), `sz = 4, k = 2` (`f32`) and `sz = 2, k = 4`
(`align(16) u16`); `KindsIntSpec` has `sz = 1, 2, 4, 8, 16` at `k = 0, 1, 2, 3, 4` (signed and
`u128`) and `sz = 1, k = 0` (`enum(u8)`, `bool`); `ScalarsSpec` has `sz = 16, 4, 2` at `k = 4, 2, 1`
(`f80`, the packed struct, the non-exhaustive enum); `KindsPadExtSpec` and `KindsPadLooseSpec` have
`sz = 1, 4, 8` at `k = 0, 2, 3` (`u7`, `u24`, `i48`), whose sentinel bytes are the version's
encoding of the sentinel. An instance supplies the walk of its own copy of the generated code and the
size of its encoding, nothing else. `copy_grant` is the same for a sentinel copy, and
`move_grant` and `fit_grant` for `remap` and the in-place `resize` of a sentinel slice (`moved`,
`fitted`; instances in `GrowSpec`).

`check.sh` also runs the designated mutants of the translated allocator wrappers
(`tests/roadmap/callbacks/mutants.py`, root `sentinel`): the unchanged `SentinelSpec`,
`WideSpec`, `GrowSpec`, `RawSpec`, `KindsSpec` and `KindsIntSpec` reject each one. The
`KindsIntSpec` mutants break what an integer-like instance adds: a signed sentinel
(`kindsint-s8-sentinel-is-zero`), the 16-byte alignment of `u128`/`i128`
(`kindsint-u128-alignment-is-eight`) and an enum tag (`kindsint-enum-sentinel-is-a`).

Re-export (needs the patched compilers): `scripts/fixture-exports.py export interfaces` (the lock
hashes every `.zig` file of the fixture, `native/padded.zig` too).

Native evidence for the padded items (needs Docker and a stock Zig of the version):
`AIR2LEAN_ZIG_NATIVE=<zig VERSION> bash tests/roadmap/interfaces/check.sh --native VERSION`.
