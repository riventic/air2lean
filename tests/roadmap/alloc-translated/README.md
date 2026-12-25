# Translated allocators (`--allocator-model translated`, P1)

`page.zig` and `fba.zig` use `std.heap.page_allocator` and `std.heap.FixedBufferAllocator`
through `std.mem.Allocator`: `alloc`/`free`, `create`/`destroy`, `resize` and (for the fixed
buffer) `reset`; `arena.zig` grows a block of a `std.heap.ArenaAllocator` over a fixed buffer
(M02, below). In translated mode ([allocator-model.md](../../../docs/allocator-model.md))
everything they reach is translated from its AIR: the `mem.Allocator` wrappers, the vtable
calls (indirect calls), `FixedBufferAllocator` and `PageAllocator`. Only `posix.mmap`,
`munmap` and `mremap` are trusted calls of the page-mapping model `ZigLean/Os/Mmap.lean`
(premise OSM-01).

| File | Content |
|---|---|
| `air/{0.16.0,0.17.1}/<prog>-<os>/` | Zig 0.16.0 and 0.17.1 AIR of the three programs, x86_64-linux and aarch64-macos, `ReleaseSafe`: the call/function-value closure of the exported functions, cut at the panic handlers and at `posix.mmap`/`munmap`/`mremap` |
| `exports.json`, `exports.lock.json` | how the AIR is exported, and its pin (`scripts/fixture-exports.py`; the exporter is this repository's `zig-patch`) |
| `AllocTranslated/{Page,Fba,Arena}{Linux,Macos}.lean` | the retained translations (Zig 0.17.1's); `check.sh` requires the fresh ones to be byte-identical, and builds, audits and runs the same library over the 0.16.0 translations in a check tree (`scripts/check-tree.py`) |
| `AllocTranslated/Eval.lean` | `#guard`s: the `FixedBufferAllocator` clients evaluate to the native results on both targets, also with other `@returnAddress` values; the page clients (`page_sum`, `page_create`, `page_resize`) evaluate through the page-mapping model to the native results of their target's page size (on the schedule of the oracle `fun _ => 0`), a zero-length allocation returns without a mapping, and a failing mapping takes the `OutOfMemory` path; the page allocator under allocation policies (M03: failure lists, index and size oracles, a cap, a list policy and its oracle form), with several failures in one run; the growths by `remap` and `realloc` (M02, below) |
| `AllocTranslated/Large.lean` | the compiled runner of the requests above 1 MiB (M03, below) |
| `native.zig`, `expected.txt`, `expected-linux.txt` | the native run of the same functions with a stock Zig 0.16.0 or 0.17.1 on aarch64-macos (16 KiB pages) and on x86_64-linux (4 KiB pages: `page_resize(10, 5000)` is `false`, `resize` never calls `mremap` on a stack-grows-down target); `check.sh` picks the file by the host's page size |
| `PageTok.lean` | the page allocator's token and invariant for a page size `P` (`ptok`, `pinv`), and the allocator state of `alloc`, the hint word with the knowledge of its target (`hown P`): one text for both targets |
| `PageAlign.lean`, `PageRemapOld.lean` | x86_64-linux: the largest alignment the allocator grants, by Zig version (`maxAlign`: every alignment from 0.16.0 on, a page for 0.14.1 and 0.15.2), and the kernel-checked run of those two that returns a misaligned block (`remap_misaligned`, [draft report](../../../docs/upstream/page-remap-misaligned.md)) |
| `PageSpec.lean`, `PageSpecMacos.lean` | `free`, `resize` and `remap` against `FAllocSpec`, total, on x86_64-linux and aarch64-macos |
| `PageAlloc.lean`, `PageAllocMacos.lean` | `alloc` (`alloc_total`, a `CTriple` with a deadline of five stops, by the invariant and `fsym`) and the whole vtable, `cvt_total : CAllocSpec (cvt.deadline 5)` for a caller among other threads and `fallocSpec : FAllocSpec FLogic.total` for a sequential one, for every alignment, on x86_64-linux and aarch64-macos; the creation triple from the null hint word (`fallocSpec.creation`) and its admission in the start memory (`fallocSpec.creation_admission`: in `PageCreation.lean` for x86_64-linux, in `PageAllocMacos.lean` for aarch64-macos) ([alloc-page.md](../../../docs/alloc-page.md)) |
| `PageEdge.lean` | x86_64-linux, from Zig 0.16.0 on: the kernel-checked run of `alloc` for an alignment above a page whose mapping ends at the end of the address space (`PageAlloc.alloc_edge`) |
| `PageThread.lean`, `PageThreadMacos.lean` | x86_64-linux and aarch64-macos (`PageThreadMacos`, with its creation triple `cAllocSpec.creation`; the Linux one is in `PageCreation.lean`): `alloc` (its in-thread reading, `CTriple.deadline_soloThread`), `free`, `resize` and `remap` as total thread triples (`FTTotalTriple`), `fallocSpec`'s statements, and `cAllocSpec_total`: the page allocator as an environment of an open `std.mem.Allocator` (`CAllocSpec` of the entries with a deadline; `cAllocSpec` without it) |
| `ListsPage.lean` | the memory-safety tutorial's refuted clients: the page allocator as the environment of `Proofs/Lists/Open.lean`'s allocator parameter (`page_spec`), the precondition of the tutorial client's properties (`Proofs/Lists/Client.lean`: `NoIllegal`, `NoLeak`) held in the program's start memory (`start`), and kernel-evaluated runs from it in which a double free and a read after free throw `.illegal` and a missing free leaves a node no resource of the precondition owns (`controls`), also when the freed page's address is reused (`reuse_happens`); the right client is the library's `buildThenFree` of one item |
| `PageObstruction.lean` | kernel-checked counterexamples behind the retired heap-only `AllocSpec` obstruction: the same live heap with or without a dead block's address gives different `alloc` outcomes; mixed-size and ambiguous-hint regressions ([alloc-page.md](../../../docs/alloc-page.md)) |
| `air/{0.14.1,0.15.2}/page-<os>/` | the page clients of the two older versions. `check.sh` checks, over both, the x86_64-linux proofs of `PageSpec`, `PageAlloc`, `PageThread`, `PageCreation` and `ListsPage` and the aarch64-macos proofs of `PageSpecMacos` ([alloc-page.md](../../../docs/alloc-page.md#zig-0141-and-0152)) |
| `test_cli.py` | std mode rejects the same AIR. The CLI checks flag spelling, the `mmap` protection representation by Zig version and rejection of a translated `posix.mmap`, a missing `OutOfMemory`, a weak pointer compare-exchange, a null or misaligned integer pointer and a non-`usize` `@returnAddress`. |

The Lean files are the library `AllocTranslated` of the proof-fixture package
(`tests/roadmap/lakefile.toml`); `check.sh` builds it, and the modules it imports, with Lake
([build-cache.md](../../../docs/build-cache.md#proof-fixtures)).

```sh
lake build air2lean
bash tests/roadmap/alloc-translated/check.sh
AIR2LEAN_NATIVE_ZIG=/path/to/zig-0.17.1/zig bash tests/roadmap/alloc-translated/check.sh   # also the native run
```

The AIR (`air/{0.16.0,0.17.1}/{page,fba,arena}-{linux,macos}`) is the export of `exports.json`, pinned
by `exports.lock.json`: `python3 -B scripts/fixture-exports.py export alloc-translated`
re-exports it, then translate again (the command is in `check.sh`).

## Growth by `remap` and `realloc` against the native run (M02)

`page.zig`'s `page_grow`, `page_grow_blocked` and `page_grow_stale` grow a block through
`Allocator.remap` (`how = 0`) or `Allocator.realloc` (`how = 1`) and return what they observe as
one word: 1 the call returned a block, 2 it is at another address, 4 the kept bytes are the old
ones, 8 the block's last byte is writable, 16 a neighbouring live block kept its bytes. A failed
call gives 4 alone (the old block is live with its bytes; it is written and freed afterwards).
`native.zig` prints the words of the native run, and `Eval.lean`'s `growLinux` and `growMacos`
print the model's words in the same format. `check.sh` compares the model's lines with the
`page_grow` lines of `expected-linux.txt` and `expected.txt` on every host, and the native run
with the file of the host's page size: the model and the native run of a target are compared
with the same file.

| Call | x86_64-linux (`mremap`) | aarch64-macos (no `mremap`) |
|---|---|---|
| `page_grow(81920, 10, 49152)`: the pages behind the block are free | `remap` 13, `realloc` 13: grown in place | `remap` 4: fails, old block unchanged; `realloc` 15: new mapping, copy, old one freed |
| `page_grow(10, 10, 20)`: within the page | 13, 13 | 13, 13 |
| `page_grow(49152, 49152, 10)`: a shrink | 13, 13 (`mremap`) | 13, 13 (tail `munmap`) |
| `page_grow(10, 10, 2^47)`: more than the address space | 4, 4: `mremap` (and `realloc`'s `mmap`) fail, old block unchanged | 4, 4 |
| `page_grow_blocked(10)`: one byte into a live neighbour's pages | 31, 31: moved, neighbour unchanged | `remap` 20: fails; `realloc` 31 |
| `page_grow_stale(10)`: the old address read after the move | fault, fault | `remap` 0 (no move); `realloc` fault |
| `page_grow_enomem`: `page_grow(10, 10, 49152)` with no memory left after the block's mapping | 4, 4: `mremap` and `realloc`'s `mmap` fail with `ENOMEM`, old block unchanged | no line (no `mremap`, no enforced `RLIMIT_AS`) |

The native runs: stock Zig 0.16.0 and 0.17.1 `ReleaseSafe` (the same output), x86_64-linux
natively (Linux 6.6, 4 KiB pages) and aarch64-macos (16 KiB pages). The model's lines are those of
both versions' translations (`check.sh` runs them over the 0.16.0 ones in its check tree), each
run with an 8 MiB main-thread stack reserve (`Eval.stackBytes`): natively no mapping meets the
stack, and without the reserve a stack block of 0.17.1's `realloc` wrapper lies right behind the
block, so the model's `mremap` would move it where the kernel grows it in place. A native fault (`SIGSEGV`/`SIGBUS` of the child process that
reads the stale address) is the model's `.illegal`. A growth that fails for lack of memory is
forced natively on Linux: a child process of `native.zig` limits its address space to what it has
plus one page (`RLIMIT_AS`, from `/proc/self/statm`) and calls `page_grow`; the model's line
(`Eval.enomemLine`) denies every attempt after the block's own mapping. Where the kernel has a
choice the model has
an oracle, and `Eval.lean` also runs the choices the Linux kernel did not take: a move with room in
place (`mremapMoves`, 15), and on x86_64-linux `realloc`'s copying path
after a denied `mremap` whose new mapping succeeds (15). The comparison is of these calls only; the claim for every call is
the proof (`PageSpec.remap_spec`, `resize_spec`; the `realloc` wrapper's contract is proved for
every allocator that meets `FAllocSpec` in `alloc-fba` and `interfaces`, not for this program's
instance of it). Under Rosetta the native run is refused: Rosetta aborts on the `2^47`-byte
growth where a kernel returns `ENOMEM`.

A move with room in place has a native run too: QEMU's user-mode `mremap` moves every `MAYMOVE`
growth. `moves.sh ZIG` runs the stock binary of `moves.zig` under `qemu-x86_64` (Zig 0.16.0 and 0.17.1:
`remap` 15, `realloc` 15) and compares it with `expected-linux-moves.txt`, and `check.sh` compares the
model's line (`Eval.growMoves`) with the same file.

### The fixed buffer

`fba.zig`'s `fba_grow(n, m, how, behind)` grows a block of `n` bytes of a 256-byte
`FixedBufferAllocator` to `m` bytes the same two ways, with an 8-byte block allocated behind it
when `behind` holds. Its word has the bits above (16: the block behind kept its bytes) plus the
buffer's `end_index` afterwards from bit 8 on, so the capacity a growth uses up is compared too.
The word is 32 alone when one of the two first allocations fails (no compared call does).
`Eval.lean`'s `fbaGrowLinux` and `fbaGrowMacos` print the model's `fba_grow` line, `check.sh`
compares it with both files; the line is the same on every target (no page size enters).

| Call `fba_grow(n, m, behind)` | `remap` | `realloc` |
|---|---|---|
| `(10, 20, false)`: the last allocation | 13, end 20: grown in place | 13, end 20 |
| `(100, 10, false)`: a shrink | 13, end 10: the end moves back | 13, end 10 |
| `(10, 20, true)`: a block behind it | 20, end 18: fails, old block and the one behind unchanged | 31, end 38: moved (new block at 18, copy), the old one freed but not reclaimed |
| `(10, 300, false)`: past the buffer | 4, end 10: fails | 4, end 10: `OutOfMemory`, old block unchanged |
| `(10, 250, true)`: behind another block, past the buffer | 20, end 18 | 20, end 18 |

Native: stock Zig 0.16.0 and 0.17.1 `ReleaseSafe` on aarch64-macos and x86_64-linux (the same
line). The model's line is that of both versions' translations, each run from the program's start
memory, the five calls one after another as natively.

### The arena

`arena.zig`'s `arena_grow(n, m, how, behind)` grows a block of a `std.heap.ArenaAllocator` over a
4096-byte `FixedBufferAllocator` child the same two ways (the arena's `resize`, `remap` and the
`realloc` wrapper's copying path, its `alloc` of a new node from the child included), with the
bits above and the child's `end_index` (the bytes the arena's nodes take) from bit 8 on. The buffer
is a `[256]u128`, so its type is 16-aligned and the padding before the first node is the same in
every placement, natively and in the model (the AIR export does not record a declared
`align(16)`: [fuzzing.md](../../../docs/fuzzing.md)). `Eval.lean`'s `arenaGrowLinux` and
`arenaGrowMacos` print the model's `arena_grow` line, `check.sh` compares it with both files.

| Call `arena_grow(n, m, behind)` | `remap` | `realloc` |
|---|---|---|
| `(10, 12, false)`: the node's last allocation | 13, end 76: grown in place | 13, end 76 |
| `(100, 10, false)`: a shrink | 13, end 212 | 13, end 212 |
| `(10, 12, true)`: a block behind it | 20, end 76: fails, both blocks unchanged | 31, end 76: moved within the node, copied |
| `(10, 200, false)`: past the node | 4, end 76: fails | 15, end 434: moved to a new node from the child |
| `(10, 5000, false)`: past the child's buffer | 4, end 76: fails | 4, end 76: `OutOfMemory`, old block unchanged |
| `(10, 2000, true)`: behind another block, into a new node | 20, end 76 | 31, end 4042 |

Native: stock Zig 0.16.0 and 0.17.1 `ReleaseSafe` on aarch64-macos and x86_64-linux (the same
line). The model's line is that of both versions' translations (`ArenaLinux`, `ArenaMacos`; the
arena's code is the same in both), on the schedule of the oracle `fun _ => 0`. The arena's
`resize` and `remap` are proved against `FAllocSpec` over the Zig 0.16.0 translation in
`tests/roadmap/alloc-arena` (`Code.resize_spec`, `remap_spec`); over these 0.17.1
translations they are run, not proved.

## Requests above 1 MiB against the native run (M03)

`page_sum(1048577)` and `page_sum(4194304)`: one byte above the model's old fixed request cap of
1 MiB, and 4 MiB, each block set, read byte by byte and freed. `native.zig` prints the native
results as the line `page_large`. The model's line comes from `AllocTranslated/Large.lean` under
the default policy (`{}`: no cap), over the translated `PageAllocator` down to
`Zig.Os.mmap`/`munmap`, and both are compared with the same line of `expected-linux.txt` and
`expected.txt` (`page_large ok 1048577 4194304` on both targets).

`Large.lean` is the root of the executable `alloc-translated-large`
(`tests/roadmap/lakefile.toml`), because Lean's interpreter (`#eval`, `fixtures.py run`) does not
run these sizes: it keeps a frame for every iteration of a `Zig.loop` in the concurrent monad
("deep recursion was detected" for 1 MiB, where 100,000 bytes still run; with a larger thread
stack more than 12 GB of memory). Compiled, the loop's next round is a tail call: the two requests
run in about 8 s and 1.5 GB on the dev Mac, also in a 512 KiB stack. No model definition differs
between the two; only the runner does.

An executable that imports `ZigLean` links the float library's archive, which a stock Zig
builds (`scripts/diff.sh --build-only`). So `check.sh` runs the compiled lines only with
`AIR2LEAN_NATIVE_ZIG`, in check trees (the 0.17.1 and the 0.16.0 translations; the checkout gets
neither the archive nor the executable). It also runs the same requests under the differential
harness's policy, the old cap (`alloc-translated-large OS capped`), and requires the line
`page_large ok 0 0`: with a cap in the default policy the fixture would fail.

That is also checked on the model itself. `mutant-cap.sh` (M03's designated mutant
`default-policy-capped`, `assurance/mutation-map.json`) makes the old cap the default of
`AllocPolicy.maxBytes` in a copy of `ZigLean/Mem/Basic.lean`, builds the runner over it in a
check tree (the retained 0.17.1 translations) and requires that its lines are `page_large ok 0 0`
and not the expected ones. `check.sh` runs it after the comparisons above.
