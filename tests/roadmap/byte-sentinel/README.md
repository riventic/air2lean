# M04 bounded byte sentinel allocation

This change admits only Zig 0.16.0 `std.mem.Allocator.allocSentinel(u8, n, s)` returning
an alignment-1 mutable sentinel slice on the existing 64-bit little-endian memory ABI.
The pointer type carries the actual comptime sentinel; the Zig 0.16.0 exporter writes it as
`sentinel_byte`, decimal text in 0..255. Presence without value is rejected rather than
interpreted as zero. Wider element types, other Zig versions, sentinel remap, missing
metadata, const results, packed-pointer host/offset metadata and incompatible alignment remain rejected.
Normalized clients must also provide a sentinel in 0..255; JSON validation cannot substitute
for the public model signature checks. Older exporter versions retain their prior raw output. This closes a
bounded part of M04, not lower-level allocator APIs, growth or general sentinel remap.

The pristine 0.16.0 allocator implementation calls `allocWithOptionsRetAddr`, computes
`n + 1`, allocates that count, stores at `n`, and slices back to length `n`. Consequently
ReleaseSafe maximum-usize addition panics before allocation. Other nonzero requests
consume one allocation-policy decision and can return OutOfMemory. An empty payload
still requires one byte; it can fail. The model uses the ordinary checked `store`, so
out-of-block writes or omitted extra bytes do not silently succeed. Free of a sentinel
slice covers its whole n+1-byte block, including the poison write; freeing only its
payload is illegal.

`Check.lean` runs these rules of the `std` model in the kernel (bytes, sentinel, release,
cap failure, overflow panic, a short block, a payload-only free). The proofs are over the
translated code for every allocator, not over this model: the generated `allocSentinel`
wrapper's contract over `FAllocSpec` (`allocSentinel_spec`, `tests/roadmap/alloc-fba`) and
`Interfaces.SentinelSpec.make_spec`/`release_spec` (`tests/roadmap/interfaces`): `n + 1`
granted bytes, the sentinel at `n`, or `OutOfMemory` and the fee back; `free` of the sentinel
slice returns all `n + 1` bytes. The model's proof layer `ZigLean/Sep/Sentinel.lean` is
retired ([alloc-spec.md](../../../docs/alloc-spec.md#retired-claims)).

The serialized qualification recipe is:

```sh
python3 -B tests/roadmap/byte-sentinel/static.py
AIR2LEAN_SENTINEL_ZIG_AIR=/absolute/path/to/fresh-patched-0.16.0/zig \
AIR2LEAN_SENTINEL_ZIG_NATIVE=/absolute/path/to/shipping-0.16.0/zig \
AIR2LEAN_SENTINEL_TRANSLATOR="$PWD/.lake/build/bin/air2lean" \
bash tests/roadmap/byte-sentinel/check.sh
```

The AIR compiler must be rebuilt with this exporter adaptation. An existing exporter
binary is insufficient. The gate checks fresh source-derived metadata and calls and elaborates
the emitted code of the `std` model.

The native observations do not run over that model. `ByteSentinel/Gen.lean` is the open translation
of `source.zig` (`--allocator-model translated`, the allocator from the environment; `exports.json`),
and `ByteSentinel/Observations.lean` runs it over the harness's own `TestAllocator`, translated down
to `mmap` (`tests/diff/TestAllocator.lean`), the allocator that `native.zig` compiles. The lines of
Zig 0.17.1, 0.16.0, 0.15.2 and 0.14.1 equal `expected.txt`, and so does the native run (stock
0.16.0 in the gate; the other three once on aarch64-macos, 2026-12-25).
Its 13 observations cover zero/nonzero sentinel, empty/one/eight-byte payloads, repeated
failures, the extra byte crossing a request cap, full-block cleanup and writable payloads.
Overflow is a separate explicit integer-overflow panic observation with zero allocator
attempts: in the model it runs in the closed environment, where a call of the allocator is
`.illegal`, not a panic. Synthetic pipeline checks cover 0/42/255 emission, ten parsed negative cases, and three
normalized negative cases that deliberately bypass JSON. Spawned pointer compatibility
requires equal explicit byte sentinels, rejects mixed known/missing values, and keeps the
prior presence-only comparison only when both legacy values are missing. Public capture
checks test the same boundary. External model signature fixtures also mutate only the
known byte (0 to 42 or missing); both binding checks and generated reports retain that
distinction. Missing-byte signature shapes keep their prior serialized form.
Two kernel mutants omit the extra byte or move the sentinel store to offset zero;
the existing strict bitops diagnostic classifier requires every located error to be a
complete false `decide` proposition before counting detection. A portable mixed
false-proposition/heartbeat regression prevents a partial refutation masking resource
failure. The mutation driver elaborates its standalone baseline exactly once. Neither compilation
failure nor a resource kill qualifies. Kernel Check also rejects a store into an omitted
extra byte and a payload-only free. No native_decide is used in the new kernel regressions.

ROOT qualification passed the kernel allocation/framing lemmas, all five baseline
assertions, both strict kernel mutants, the fresh source metadata/emission checks and
all 13 native/generated observations (then over the `std` model). The separate ReleaseSafe overflow observation
confirmed a panic before any allocation attempt. Registry and actual external-model CLI
tests passed for sentinel 0 versus 42 and missing metadata. Seven portable checks pass.
The qualified patched Zig 0.16.0 exporter cache key is
`13fa3296f9e768a7b6a65bdb188eb8cc88ab31ea14f2d22cc3b9eca3da1e22d2`.

Fresh Linux/baseline ReleaseSafe exports of `slices.sumZ` and `slices.subZ` passed
the strict profile and receipt checks. Each adds exactly the exported byte 0 to one
pointer type. Their CI-normalized AIR is byte-identical to the previous goldens after
removing only that new field, and their emitted executable bodies are unchanged.
The exact fresh raw exports retain schema 12 profiles and the current compiler identity;
raw bytes also differ from the older schema 11 files for those recorded metadata reasons.
Complete fresh `slices` and `lists` programs (22 raw inputs each) also passed strict
baseline profiles, receipt binding, full normalized-object comparison and unchanged
generated-body comparison. Five further exact raw exports add byte metadata in
`colorName`, `failName`, `dupeZLen`, allocator `dupeZ` and `dupeSentinel`. Together with
the original pair, seven actual raw goldens are retained in Zig 0.16.0 overlays only.
The effective Linux overlay scan covers 251 raw files and finds no remaining byte
sentinel pointer without explicit metadata. Shared and older-version goldens are unchanged.
The ordinary Linux Zig 0.16.0 slices/lists check passed fresh AIR/golden comparison,
the full generated-source guard and both generated-module builds (37 build jobs).
That run used `AIR2LEAN_DIFF=0`; the separate 13-row native qualification above remains
the differential evidence for this feature. Final parent composition/full CI remain pending.

Sampled native
agreement is correspondence evidence, not a preservation theorem or proof of native
allocation success. The model's existing fresh-address, single-allocator and policy
assumptions remain in force. No other target, Zig version or optimization mode is qualified
by this recipe.
