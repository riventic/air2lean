# Translated `ArenaAllocator` (allocator milestone 2)

`arena.zig` uses `std.heap.ArenaAllocator` (Zig 0.16.0, lock-free) over a `FixedBufferAllocator`
and over `page_allocator`, through `std.mem.Allocator`. In translated mode
([allocator-model.md](../../../docs/allocator-model.md)) everything it reaches is translated from
its AIR: the arena, its child allocators, the `mem.Allocator` wrappers and the vtable calls. Only
`posix.mmap`, `munmap` and `mremap` are trusted (OSM-01). Design, obstructions and what is
proved: [alloc-arena.md](../../../docs/alloc-arena.md).

| File | Content |
|---|---|
| `air/0.16.0/arena-<os>/` | Zig 0.16.0 AIR, x86_64-linux and aarch64-macos, `ReleaseSafe`: the closure of the exported `arena.*` functions, cut at the panic handlers and at the OS rows |
| `air/0.16.0/arena-fixed-linux/` | the same clients over the patched arena as a local Zig module, x86_64-linux |
| `provenance.json`, `provenance.py` | source, compiler and per-file hashes, plus the shared source preparation for the patched client |
| `AllocArena/Arena{Linux,Macos,FixedLinux}.lean` | the retained translations; `check.sh` requires the fresh ones to be byte-identical |
| `AllocArena/Eval.lean` | `#guard`s: on the one-thread schedule the clients equal the native results (`expected.txt`, `expected-fixed.txt`), except `arena_oom_free` on the stock arena: O-E from real runs, illegal where native code has undefined behaviour; `arena_fit` is the regression of a request that fits a node although its reservation does not |
| `native.zig`, `expected.txt`, `expected-fixed.txt` | the native runs with stock Zig 0.16.0 over the stock and patched arenas (independent of the page size) |
| `ArenaObstruction.lean` | kernel-checked: O-A, a foreign `free` on an empty arena panics (`arena_foreign_free`); O-E, `free` in the state a failed `alloc` leaves is `.illegal` (`arena_oob_free`), and no `FAllocSpec` invariant of the stock arena holds after `init` (`not_fallocSpec_arena`: the client `alloc(8)`, `alloc(4096)`, `free` composed from the spec's triples, its run computed by the kernel after `unfold` of the arena's `partial_fixpoint` group and loops) |
| `HeaderTagCX.lean` | kernel-checked: a fresh node (plain bytes, as the child grants them) over a stale 16-byte atomic location, after the header's plain stores, has no `apts` size word (`no_header_apts_triple`; `TagSat` fails), only a `wpts` one (`header_wpts`) |
| `HeaderMixCX.lean` | kernel-checked: a `wpts` header word has a thread rule after reuse (MM-21): in a `FixedBufferAllocator` buffer with a stale 16-byte location over the end of another thread's grant and the node's `size` word, the word's atomic load retires the location and reads the word (`size_load_reads`), and the typed load's `wpts` thread rule holds there (`size_load_rule`); with `HeaderTagCX`, the basis of `reset`'s retaining modes ([alloc-arena.md](../../../docs/alloc-arena.md)) |
| `AllocArena/Core.lean` | the invariant `inv CI γ e ctx`, generic over the module: the library's bump allocator over the nodes of a child ([NodeBump.lean](../../../ZigLean/Sep/Inv/NodeBump.lean)) at the arena's node and struct, and the shapes of the retaining modes' loop invariants. The ledger, the ghost updates and the facts `fsym` uses are the library's |
| `AllocArena/Code.lean` | the specification once for every translation: the contract of each walk (`FreeCt`, `ResizeCt`, `RemapCt`, `CountCt`, `DeinitCt`, `ResetFreeAllCt`, `ResetRetainCt`, `ResetLimitCt`) and the theorems below, from the contracts, for every translation (`Code.free_spec`, …) |
| `ArenaSpec.lean`, `ArenaSpecMacos.lean`, `ArenaSpecFixed.lean` (each with `Entries`, `Retain`, `Loop66C0`, `Loop66C1` modules in the directory of its name, which build in parallel) | each translation's walks (`free_ct`, `resize_ct`, …), which discharge the contracts; the walks of `ArenaSpecMacos*` and `ArenaSpecFixed*` are `ArenaSpec*`'s derived onto their translation by `scripts/gen-integrity.py write-instances` (checked by its `instances`), except the patched arena's own `free`, `resize` and `tables` blocks. `free`, `resize` and `remap` against `FAllocSpec` (`Code.free_spec`, `resize_spec`, `remap_spec`) for the stock arena (x86_64-linux, aarch64-macos) and the patched one, each entry walked by `fsym` alone; O-A excluded by ghost tokens that name their regions, O-F by live-block disjointness; `deinit` (`deinit_ct`), `reset(.free_all)` and the retaining modes against the reset contract (`reset_free_all_spec`, `reset_retain_capacity_spec`, `reset_retain_with_limit_spec`: both retaining modes end in the arena at the next epoch with no grant and state the capacity they keep, over `ownC` (the arena with used-list capacity `cu` and free-list capacity `cf`): `retain_capacity` keeps `cu` and `cf` when it returns `true`, `retain_with_limit` each list's share of the limit rounded down to even (`Code.RetainPost`), both at most `cu` and `cf`; the internal `loop66_ct` gives every node back except at most one per list), and `countListCapacity` (`count_spec`), walked by `fsym`; M01 (allocator identity, `ArenaSpec.lean`): a slice the arena takes back lies in one of its nodes (`node_granted`), and `reset(.free_all)` keeps every other resource (`reset_free_all_frame`) |
| `mutant.sh` | an `alloc` that reserves nothing is rejected by `AllocArena/Eval.lean` (`arena_three` sees overlapping allocations) |
| `upstream/oob_gep.zig` | the reproducer of O-E ([draft note](../../../docs/upstream/arena-oob-gep.md)): `free` after a failed `alloc` forms an out-of-bounds `inbounds` pointer |
| `upstream/arena-fix.patch` | the proposed fix (not filed): `free` and `resize` do not form `buf_ptr + end_index` past the buffer (racing `alloc`s), `alloc` gives a reservation that does not fit back and takes a place that fits in its resize path, and sizes that overflow `usize` fail instead of panicking |
| `test_cli.py` | std mode rejects the same AIR; a cyclic type graph with error storage and an `unordered` load of a `bool` stay rejected |

The Lean files are the library `AllocArena` of the proof-fixture package
(`tests/roadmap/lakefile.toml`); `check.sh` builds it, and the modules it imports, with Lake
([build-cache.md](../../../docs/build-cache.md#proof-fixtures)).

```sh
lake build air2lean
bash tests/roadmap/alloc-arena/check.sh
AIR2LEAN_NATIVE_ZIG=/path/to/zig-0.16.0/zig bash tests/roadmap/alloc-arena/check.sh   # also the native run
```

For Zig 0.16.0, use the repository exporter and the command in `provenance.json` in this
directory for the two stock targets. Use empty output directories. For the patch, run
`python3 -B provenance.py --prepare-fixed <Zig lib directory> <new directory>` and run the
export command there for x86_64-linux, appending `,heap_ArenaAllocator.` to the filter.
The helper checks the release hash, applies `upstream/arena-fix.patch` to a copy of
`std/heap/ArenaAllocator.zig` and redirects the client's constructors to that local module.
The native check uses the same helper. Editing the installed standard library would mark
all its modules `std@modified` and invalidate the trusted models.

From the repository root, run `python3 -B scripts/fixture-exports.py closure <dir> 'arena.*'`
on each export. Replace the three corresponding AIR directories, run this fixture's
`provenance.py <patched zig-unlocked> <stock zig>` and regenerate the translations.
