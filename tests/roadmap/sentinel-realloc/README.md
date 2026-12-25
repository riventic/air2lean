# M04 sentinel reallocation

## Scope

Zig 0.16.0 rejects `realloc` of a sentinel slice at compile time (`destination pointer
requires '0' sentinel`; `reallocAdvanced` returns `@TypeOf(old_mem)` from an unsentinelled
byte slice). A `[:s]u8` client therefore reallocates the absorbed `len + 1`-byte buffer and
stores the sentinel at the new length (`source.zig`). This change admits:

* `mem.Allocator.realloc` (E04 table row, Zig 0.16.0 only) for alignment-1 nonsentinel `[]u8`,
  emitted as `Zig.Allocator.realloc a s n`. It mirrors `reallocAdvanced`: empty `s` allocates,
  `n = 0` frees, otherwise `n` bytes are allocated, the `min` prefix representation is copied
  and the old block is poisoned and freed (the model's remap fails, premise ALC-03).
  Other item types, alignments, sentinel-typed calls and other Zig versions are rejected.

The `std` model has no sentinel reallocation of its own and no raw vtable interface: the
hand-written `Zig.Allocator.reallocSentinel`, `vtableAlloc`, `vtableResize`, `vtableRemap` and
`vtableFree` (premise ALC-06) are deleted (`docs/allocator-model.md`, removal plan). No translated
program reached them: the client composition is `source.zig`'s own code, and the raw calls are
`inline` vtable dispatch that only `--allocator-model translated` translates.

## Proofs

The sentinel invariant is proved over the translated code, for every allocator:
`Interfaces.SentinelSpec` (`tests/roadmap/interfaces`) takes `source.zig` in the open
translation (`--allocator-model translated`, the allocator from the environment, EXT-05) and
walks `make`, `append`, `resize` and `release` and the generated `std.mem.Allocator` wrappers
with `fsym`, from `CAllocSpec` of the environment's allocator alone, on Zig 0.17.1, 0.16.0,
0.15.2 and 0.14.1: success is a buffer of the new length (`len + 1` bytes granted, the sentinel
byte counted) with the retained bytes and the sentinel at its end, `error.OutOfMemory` leaves the
old grant unchanged, and `release` returns the whole grant. The raw vtable contracts are the four
fields of `FAllocSpec`, proved for each translated allocator; a raw call through them is proved
for every allocator in `Interfaces.RawSpec`, and refuted without one of its preconditions
(`Interfaces/RawNeg.lean`). The hand-written model's proof
layer (`ZigLean/Sep/{SentinelRealloc,RawAlloc}.lean`) is retired
([alloc-spec.md](../../../docs/alloc-spec.md#retired-claims)); `Check.lean`, `Pipeline.lean` and the
fresh export in `check.sh` keep testing the `std` model that `--allocator-model std` still emits.

## Checks

Local results on aarch64-macos (this branch):

| Check | Result |
|---|---|
| `lake env lean --run tests/roadmap/sentinel-realloc/Check.lean` | grow, failed grow, payload-only realloc |
| `lake env lean --run tests/roadmap/sentinel-realloc/Pipeline.lean` | 1 emission, 6 rejections |
| `native.zig` ReleaseSafe on aarch64-macos, stock Zig 0.17.1, 0.16.0, 0.15.2 and 0.14.1, vs `expected.txt` | 9/9 identical rows each |
| the open translation (`Interfaces/Sentinel.lean` and those of the older versions) over the translated `TestAllocator` (`SentinelRealloc/Observations.lean`), the same four versions, vs `expected.txt` | 9/9 identical rows each |
| direct `realloc` of `[:0]u8` under shipping Zig 0.16.0 | compile error, as expected |
| origin/main vs branch translator on 95 retained AIR inputs | byte-identical |

`check.sh` is the ROOT/CI gate. It runs the shipping Zig 0.16.0 natively and the four versions'
translations, and needs the patched Zig 0.16.0 exporter for the fresh source export that tests the
`std` model's rows:

```sh
AIR2LEAN_SENTINEL_ZIG_AIR=/abs/patched-0.16.0/zig \
AIR2LEAN_SENTINEL_ZIG_NATIVE=/abs/shipping-0.16.0/zig \
bash tests/roadmap/sentinel-realloc/check.sh
```

Both sides of the comparison run the same allocator, the harness's `TestAllocator`: natively
compiled, and translated down to `mmap` (`tests/diff/TestAllocator.lean`). Its `remap` always fails,
so the comparison covers the allocate/copy/free path. `Check.lean` checks the `std` model's memory
after that path (the grown byte is undefined, the old block is dead, a failed allocation changes
nothing); in-place and moved growth are proved for every allocator (`Interfaces.SentinelSpec`,
above). Sampled native agreement is correspondence evidence,
not a preservation theorem. No other target or element type is qualified; general
(non-byte) realloc, `resize` recognition, allocator identity and address reuse remain out of scope.
