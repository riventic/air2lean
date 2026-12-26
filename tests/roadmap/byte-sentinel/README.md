# M04 byte sentinel allocation

`source.zig` calls `std.mem.Allocator.allocSentinel(u8, n, s)` for `s = 0` and `s = 42`, with an
allocator from the environment. It is translated with the std code it calls
(`ByteSentinel/Gen.lean`, `exports.json`) on Zig 0.17.1, 0.16.0, 0.15.2 and 0.14.1: std computes
`n + 1`, allocates that count, stores the sentinel at `n` and slices back to length `n`. A
maximum-`usize` length panics in ReleaseSafe before any allocation. `free` of the sentinel slice
releases all `n + 1` bytes.

The proofs are over the translated code for every allocator: the `allocSentinel` wrapper's contract
over `FAllocSpec` (`allocSentinel_spec`, `tests/roadmap/alloc-fba`) and
`Interfaces.SentinelSpec.make_spec`/`release_spec` (`tests/roadmap/interfaces`): `n + 1` granted
bytes with the sentinel at `n`, or `OutOfMemory` and the fee back; `release` returns the whole
grant. Their mutants (a request without the sentinel's byte, a store at offset 0) are in
`tests/roadmap/callbacks/mutants.py` (`sentinel-alloc-omits-extra-byte`,
`sentinel-stored-at-item-0`).

`check.sh` runs:

* The sentinel's value in the export. The pointer type of a sentinel slice carries the exact
  comptime byte as `sentinel_byte` (decimal text, `docs/air-json.md`) from Zig 0.16.0 on, and only
  the flag before. `Pipeline.lean` checks what the translator makes of it: `ptr[a..b :s]` tests
  exactly that byte (0, 42 and 255), a missing byte is rejected instead of being read as 0, and
  a byte out of range, in another notation or without the flag is rejected. The capture types of a
  spawned thread compare the byte as well: equal bytes only, and a missing one only with a missing
  one. External model signatures do the same (`tests/roadmap/models`).
* The observations. `ByteSentinel/Observations.lean` runs the translation over the harness's own
  `TestAllocator`, translated down to `mmap` (`tests/diff/TestAllocator.lean`), the allocator that
  `native.zig` compiles. The lines of all four versions equal `expected.txt`, and so does the native
  run (stock 0.16.0 in the gate; the other three once on aarch64-macos, 2026-12-25). The 13
  observations cover zero and nonzero sentinels, payloads of 0, 1 and 8 bytes, repeated failures, a
  request cap that only the sentinel's byte crosses, full-block cleanup and writable payloads.
* The overflow (`overflow.zig`): an integer-overflow panic with no allocator attempt. In the
  translation it runs in the closed environment, where a call of the allocator is `.illegal`, not a
  panic.

```sh
python3 -B tests/roadmap/byte-sentinel/static.py
AIR2LEAN_SENTINEL_ZIG_NATIVE=/absolute/path/to/shipping-0.16.0/zig \
AIR2LEAN_SENTINEL_TRANSLATOR="$PWD/.lake/build/bin/air2lean" \
bash tests/roadmap/byte-sentinel/check.sh
python3 -B scripts/fixture-exports.py verify byte-sentinel   # the patched compilers reproduce the exports
```

Agreement with sampled native runs is correspondence evidence, not a preservation theorem.
