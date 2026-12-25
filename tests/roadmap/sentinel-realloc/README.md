# M04 sentinel reallocation

## Scope

Zig 0.16.0 rejects `realloc` of a sentinel slice at compile time (`destination pointer
requires '0' sentinel`; `reallocAdvanced` returns `@TypeOf(old_mem)` from an unsentinelled
byte slice). A `[:s]u8` client therefore reallocates the absorbed `len + 1`-byte buffer and
stores the sentinel at the new length (`source.zig`). `realloc` is translated std code: its vtable
calls go to the allocator of the environment.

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
(`Interfaces/RawNeg.lean`).

## Checks

Local results on aarch64-macos (this branch):

| Check | Result |
|---|---|
| `native.zig` ReleaseSafe on aarch64-macos, stock Zig 0.17.1, 0.16.0, 0.15.2 and 0.14.1, vs `expected.txt` | 9/9 identical rows each |
| the open translation (`Interfaces/Sentinel.lean` and those of the older versions) over the translated `TestAllocator` (`SentinelRealloc/Observations.lean`), the same four versions, vs `expected.txt` | 9/9 identical rows each |
| the memory after the same runs (`memory`, `SentinelRealloc/Observations.lean`), each version | a growth copies the old items and their sentinel and writes only the new sentinel, a read of the old block is `.illegal`, a failed growth keeps the old bytes, `free` and `realloc` of the payload without its sentinel panic |
| direct `realloc` of `[:0]u8` under shipping Zig 0.16.0 | compile error, as expected |

`check.sh` is the ROOT/CI gate. It runs the shipping Zig 0.16.0 natively and the four versions'
translations. The exports are those of `tests/roadmap/interfaces`
(`python3 -B scripts/fixture-exports.py verify interfaces`):

```sh
AIR2LEAN_SENTINEL_ZIG_NATIVE=/abs/shipping-0.16.0/zig \
bash tests/roadmap/sentinel-realloc/check.sh
```

Both sides of the comparison run the same allocator, the harness's `TestAllocator`: natively
compiled, and translated down to `mmap` (`tests/diff/TestAllocator.lean`). Its `remap` always fails,
so the comparison covers the allocate/copy/free path; in-place and moved growth are proved for
every allocator (`Interfaces.SentinelSpec`, above). Sampled native agreement is correspondence evidence,
not a preservation theorem. No other target or element type is qualified; general
(non-byte) realloc is in `tests/roadmap/interfaces` (`WideSpec`, `KindsSpec`, `GrowSpec`).
