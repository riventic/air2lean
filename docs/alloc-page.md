# `std.heap.PageAllocator` against `AllocSpec` (phase P4b): findings

Status: the translated `PageAllocator` (one proof text over the versions' translations,
`tests/roadmap/alloc-translated/check.sh`: Zig 0.17.1 and 0.16.0, and on x86_64-linux also 0.15.2
and 0.14.1, "Zig 0.14.1 and 0.15.2" below; x86_64-linux and aarch64-macos, from
`posix.mmap`/`munmap`/`mremap` only, premise [OSM-01](premises.md#osm-01)) does **not** satisfy
`AllocSpec` ([alloc-spec.md](alloc-spec.md)) as it is stated, in any sound logic and for any invariant
that holds at program start. This is a limit of the specification's logic, not a bug of the
allocator or of the OS model: the native program is fine. This page records the obstructions,
their kernel-checked evidence, two upstream Zig bugs, the native comparison, and the status with
the full-state logic: the whole vtable is proved against `FAllocSpec` on x86_64-linux and
aarch64-macos (`free`/`resize`/`remap` total; `alloc` partial, for every alignment: the open
point is below, "Open: total correctness of `alloc`"). O5, the model's unbounded fallback address, is
fixed in the OS model: no mapping ends above the target's user address space.

## The obstructions

`AllocSpec` states each vtable entry as a `Triple` (or `TotalTriple`). A triple quantifies over
every sequential memory whose heap (`Mem.heap`, the live bytes) splits into the precondition's
part and a frame. Everything in `Mem` outside the live bytes is unconstrained.

| | what the allocator reads | why no assertion constrains it | evidence |
|---|---|---|---|
| O3 | the atomic location of `addr_hint` (`@atomicLoad(.unordered)`, `@cmpxchgStrong`) | atomic locations are `Mem.atomics`, not heap cells; a location of another size at the same bytes made `locIdx` throw `.unspecified`. Resolved in the model: an overlapping location whose accesses all happened before is retired (`retireAt`); only racing mixed sizes are `.unspecified` | `alloc_odd` (regression: no error) |
| O1 | `@intFromPtr(addr_hint)` after the hinted mapping was unmapped, and the `@ptrFromInt` alignment check of the derived hint | a dead block's address is not in the heap; a memory with the same heap and the block's metadata missing gives `.illegal` (a misaligned block, `.panic`, is not mechanised) | `hinted_heap`, `alloc_hintedLost`, `alloc_hinted` |
| O2 | the size of the mapping, in `free` (`munmap(ptr[0..alignForward(len)])`) and `resize`/`remap` (tail `munmap`, `mremap` of the whole mapping) | `granted I p k bs = region p (2^k) bs ∗ I.tok p n k` hides the block of the region; when `len` is a page multiple the mapping has no tail for the token to own, so no token pins the mapping's size: with a larger mapping whose extra pages are in the frame, `free` is a legal prefix `munmap` that changes the frame's cells | argument below (not mechanised) |

The theorems are in `tests/roadmap/alloc-translated/PageObstruction.lean` (checked by
`check.sh`, axioms `propext`, `Classical.choice`, `Quot.sound`):

* `vt` is assembled from the translated entry functions (not read from the generated vtable
  global); `alloc` (a `ConcM` function: it reaches sync ops at the atomics) is the scheduler's run
  of one thread (fuel 16, oracle `0`).
* O3 is resolved in the model (regression `alloc_odd`): `odd` has `mem0`'s heap and a 4-byte
  atomic location at `addr_hint`. `alloc(1, align 1)` from it used to throw `.unspecified`
  (`not_allocSpec_at_start`, `alloc_no_triple_at_start`). The mixed-size policy now retires a
  location whose accesses all happened before (`retireAt`, `docs/weak-cas.md`), so it succeeds.
* O1: `hinted` is the state after `alloc` then `free` (the `#guard`s
  check that the real run reaches this shape and that `alloc` succeeds from it); `hintedLost` has
  the same heap and no block 6; `alloc` from it throws `.illegal`. Both have no atomic location,
  so O1 holds independently of O3.

The former `alloc_no_triple_after_free` theorem stated that, for every sound heap-only `Logic L`,
every context `c`, return address `ra`, precondition `P` and postcondition `Q`, if `hinted.heap`
splits disjointly as `hP ∪ hF` with `P hP`, then `¬ L.T P (vt.alloc c 1 0 ra) Q`. Its argument was exactly
the checked counterexample above: `hintedLost` has the same live heap and is sequential, but the
allocation gives `.illegal`, which a sound triple excludes. The theorem about the legacy
judgment is retired with that judgment's clients. The memory equality and both allocation
outcomes remain kernel-checked in `PageObstruction.lean`; the executable guards connecting
`hinted` to the real translated `alloc`/`free` run are retained. The replacement specification
is `FAllocSpec`: `PageAlloc.own` keeps
the missing address as `known`, so the bad memory does not satisfy its precondition.

O2 in detail: let `m` be `mem0` plus an 8 KiB mapping (block 6), the precondition own the first
4 KiB as `region` with a token on the empty heap, the frame own the second 4 KiB. `free(⟨p, 4096⟩)`
computes `munmap(p[0..4096])`, which `unmapCase` admits as a prefix trim; the block's kind becomes
`.mapped 4096`, so the frame's cells change and no post-heap `hQ ∪ hF` exists. A token that owns
memory outside the mapping does not help; one that requires cells beyond the grant does not
hold after a real whole-page `alloc`.

## Upstream Zig bugs (both `ReleaseSafe` panics, native on x86_64-linux and aarch64-macos)

* `PageAllocator.map`: `page_aligned_len + max_drop_len` overflows for
  `n = maxInt(usize) - pageSize() - 2` with an alignment of `2 * pageSize()`; the guard
  `n >= maxInt(usize) - page_size` does not cover the alignment. `rawAlloc` panics
  "integer overflow" instead of returning `null`.
* `PageAllocator.realloc`: `mem.alignForward(usize, new_len, page_size)` overflows for
  `new_len > maxInt(usize) - (page_size - 1)`; `resize(s, maxInt(usize))` panics.

`AllocSpec.alloc` (every `len > 0`, `k < 64`) and `resize`/`remap` (every `n > 0`) are therefore
also unsatisfiable at those sizes; a fixed spec needs the bounds as preconditions (`alignedAlloc`
passes any comptime alignment, so the `alloc` overflow is reachable through the wrappers, and
`resize` passes any length). Not filed upstream (needs the user).

## Native comparison (stock Zig 0.16.0 and 0.17.1, `ReleaseSafe`: the same output)

| | aarch64-macos (16 KiB pages) | x86_64-linux (4 KiB pages, Docker `linux/amd64`) | model |
|---|---|---|---|
| `page_resize(10,20)`, `(10,5000)`, `(8192,10)`, `(10,20000)` | 1 1 1 0 | 1 0 1 0 | same per target (`Eval.lean`; the Linux guards stop at `(8192,10)`) |
| `remap` 10→5000, 8192→10, 10→20000 | 1 1 0 | 1 1 1 (`mremap` may move) | — (one-off runs; the compared `remap`/`realloc` calls are below) |
| aligned alloc of 64 KiB / 1 MiB alignment, `resize` | aligned, `false` | aligned, `false` | — |
| `page_sum(0,10,10000)`, `page_create(7)` | 0 10 10000, 7 | same | same |

P2's claim holds natively: on x86_64-linux `resize` never calls `mremap` (stacks grow down and a
`resize` may not move), so `page_resize(10, 5000)` is `false`. `expected.txt` was the macOS run
only; `check.sh` now picks `expected-linux.txt` on 4 KiB-page hosts (the output depends on the
page size only), and CI runs the comparison. `native.zig` prints the first three `page_resize`
cases; the `(10,20000)`, `remap` and aligned-alloc rows are from one-off native runs.

### Growth by `remap` and `realloc` (M02)

The proved paths and their native comparison. Every row holds for Zig 0.16.0 and 0.17.1 (both
versions' proofs, model lines and native runs); the model's lines
(`Eval.lean` `growLinux`, `growMacos`) and the native run's lines are compared with the same
file per target (`expected-linux.txt`, `expected.txt`;
[the fixture's README](../tests/roadmap/alloc-translated/README.md) has the calls and words).
The native x86_64-linux run is on a Linux 6.6 kernel, not under Rosetta: Rosetta aborts on the
`2^47`-byte `mremap`.

| Path | Proved | Compared with the native run |
|---|---|---|
| `resize` within the page, a shrink (tail `munmap`), a growth past the page that fails | `PageSpec.resize_spec`, `PageSpecMacos.resize_spec` | both targets (`page_resize`) |
| `remap` grows in place (x86_64-linux: `mremap` with the pages behind free) | `PageSpec.remap_spec` (`FTotalTriple.mremapMove'`) | x86_64-linux: `page_grow`, in place, old bytes kept |
| `remap` moves (x86_64-linux: `mremap` under `MAYMOVE`, no room in place) | `PageSpec.remap_spec` | x86_64-linux: `page_grow_blocked`, moved, old bytes kept, the neighbour unchanged; the old address faults (`page_grow_stale`) |
| `remap` fails, the old block unchanged | `PageSpec.remap_spec`, `PageSpecMacos.remap_spec` | x86_64-linux: a `2^47`-byte growth, and a growth the kernel fails for lack of memory (`page_grow_enomem`, below); aarch64-macos: every growth past the page |
| `remap` shrinks | `PageSpec.remap_spec` (`mremapShrinkR`), `PageSpecMacos.remap_spec` (`munmapTailR`) | both targets |
| `realloc` (the `mem.Allocator` wrapper: `remap`, else a new block, copy, free) | the wrapper for every allocator that meets the contract: `realloc_spec`, `reallocAdvanced_spec` (`AllocFba/Wrappers.lean`, `Interfaces/SentinelSpec.lean`, [alloc-spec.md](alloc-spec.md)); the instance of the wrapper in `page.zig`'s translation has no theorem of its own | both targets; the copying path natively on aarch64-macos only (on x86_64-linux `mremap` moves instead; the model runs that path with a denied `mremap`) |

A `mremap` that fails for lack of memory (`ENOMEM`) is forced natively on Linux
(`native.zig`'s `enomem`): a child process reads its mapped page count from `/proc/self/statm`,
sets `RLIMIT_AS` to one page more and calls `page_grow(10, 10, 49152, how)`. The block's own
mapping takes the page; the growth to twelve pages by `mremap`, and the new mapping `realloc`
then asks for, fail. Both calls return 4: no block, the old one live with its bytes. The model's
line (`Eval.enomemLine`, printed by `growLinux`) is the same run under the failure oracle
`fails := fun i _ => i ≥ 1` (attempt 0 is the block's `mmap`), and both are compared with the
`page_grow_enomem` line of `expected-linux.txt`. The line is Linux-only: macOS has no `mremap`
and does not enforce `RLIMIT_AS`.

A move although there is room in place, which `MREMAP_MAYMOVE` allows and Linux never makes, runs
under QEMU's user mode, whose `mremap` moves every growth: `moves.sh` runs the stock-Zig binary of
`moves.zig` there. `page_grow(81920, 10, 49152)` frees the pages behind the block before it grows, so
there is room by construction (Linux grows it in place: 13). Both `remap` and `realloc` give 15, moved
with the bytes kept, as the model's line does under its oracle `mremapMoves` (`Eval.growMoves`,
`expected-linux-moves.txt`).

Not compared natively: alignments above a page. The model's lines are run
with an 8 MiB main-thread stack reserve (`Eval.stackBytes`, premise STK-02): with the fresh
placement alone, a stack block of 0.17.1's `realloc` wrapper lies right behind the mapping, and
the model's `mremap` moves the block where the kernel, whose stack is elsewhere, grows it in place.
Both are outcomes the proofs cover; the reserve gives the native layout.

The fixed buffer's growths are compared the same way (`fba.zig`'s `fba_grow`, `Eval.lean`'s
`fbaGrowLinux`, `fbaGrowMacos`; [the README](../tests/roadmap/alloc-translated/README.md#the-fixed-buffer)):
`remap` and `realloc` grow the last allocation in place, a shrink moves the end back, behind
another block `remap` fails and `realloc` moves, and past the buffer both fail with the old block
unchanged; every word includes the buffer's end index. Its proof is `FBA.fallocSpec`
(`tests/roadmap/alloc-fba`, Zig 0.16.0 and 0.17.1), the `realloc` wrapper's is the one above.

## Status with the full-state logic (`codex/alloc-p4b-page`)

The full-state separation logic (`ZigLean/Sep`, [sep-full-state.md](sep-full-state.md))
restates the specification as `FAllocSpec` (`ZigLean/Sep/Alloc/AllocSpec.lean`): the same entries,
pre- and postconditions, over assertions that can own atomic layouts (`apts`, O3) and keep block
knowledge after `free` (`known`, O1).

| | status | where |
|---|---|---|
| O2 | fixed: the page allocator's token owns the rest of the grant's last page and pins the mapping (`.mapped p.off`, `S = p.off + alignUp n P`); with block extents it also holds the mapping's extent authority with the fraction that the grant's share leaves (`PageTok.ptok`), and the claim on the mapping from the grant's end on (byte-range claims) | `PageTok.lean` |
| `free`, `resize`, `remap` | proved: `free_spec`, `resize_spec`, `remap_spec` are the `FAllocSpec FLogic.total` fields for every allocator state `own`, from the generated code and OSM-01 only; x86_64-linux and aarch64-macos (no `mremap`: `remap` stays in place). They are about the `Zig.MemM` entries of a sequential program (`seq.zig`) | `tests/roadmap/alloc-translated/PageSpec.lean`, `PageSpecMacos.lean` |
| `free`, `resize`, `remap` reached by concurrent code | proved, partial: `free_ct`, `resize_ct`, `remap_ct`, the same pre- and postconditions as `CTriple`s of the `Zig.ConcM` entries, with a stop before each `munmap` and `mremap` ([audit](architecture-audit/2026-12-24-shared-state-scheduling-points.md)) | `tests/roadmap/alloc-translated/PageConc.lean`, `PageConcMacos.lean` |
| block extents | each entry collects the mapping's whole extent (the token's authority and the grant's share, `EUpd.unlend`), runs the full-state OS rules on it (`FTotalTriple.munmapWhole'`, `munmapTailR`, `mremapShrinkR`, `mremapMove'`, `ZigLean/Sep/Os/Mmap.lean`) and lends half of the new extent to the new grant. `PageSpec.inv_legacy` (the legacy reading of the invariant, for the removed wrapper contracts) is gone: a legacy grant has no extent share | `tests/roadmap/alloc-translated/PageSpec.lean`, `ZigLean/Sep/Os/Mmap.lean` |
| size bounds | `fits n k := n + 2^k + P ≤ 2^64`; the token keeps `n + P ≤ 2^64` | `PageSpec.legacy` |
| O1, O3 | resolved: the allocator state owns the hint word (`aptsE`) and knows its target's page-aligned address (`known`); one state for every page size | `PageTok.hown` (`PageAlloc.own`, `PageAllocMacos.own`) |
| O4 | fixed in the memory model: an ambiguous `@ptrFromInt` gives a pointer without provenance | below |
| `alloc` | proved for every alignment (`ainv` is `PageSpec.inv own`: `fits n k := n + 2^k + P ≤ 2^64`; for Zig 0.14.1 and 0.15.2 up to a page, `PageAlign.maxAlign`, below), partial correctness: `PageAlloc.fallocSpec` and `PageAllocMacos.fallocSpec` are the whole `FAllocSpec FLogic.partial`, each with its creation triple from the start memory's null hint word | `tests/roadmap/alloc-translated/PageAlloc.lean`, `PageAllocMacos.lean` |
| the concurrent contract | proved on both targets: `cvt_spec : CAllocSpec cvt c ainv` over the four concurrent entries, and `cAllocSpec`, the same in every program that runs them (`CVTable.retarget`): the allocator as an environment of an open `std.mem.Allocator` ([interfaces.md](interfaces.md)), with its creation triple; every alignment, partial correctness. The hint word, an atomic, is the allocator's only shared memory: no lock or thread primitive of the OS is reached, and the premises are those of `fallocSpec`. The reading of a call in one thread keeps thread triples (`fthread_*`) | `tests/roadmap/alloc-translated/PageAlloc.lean`, `PageThread.lean` (and `PageCreation.lean`), `PageAllocMacos.lean`, `PageThreadMacos.lean` |
| `alloc`, total | open: no judgment of the framework states it | below |
| O5 | fixed in the OS model (OSM-01): `mmap` fails with `ENOMEM` above `Os.Target.addrLimit`; `alloc` is proved for alignments above a page too | below |

### O4: an ambiguous `@ptrFromInt` (fixed)

`alloc` turns the derived hint address back into a pointer (`@ptrFromInt`, `Zig.ptrFromAddr`)
before it passes it to `mmap`. Both modelled targets grow the stack down, so the address is
`((@intFromPtr(hint) -% page_aligned_len) & ~(alignment - 1)) -% max_drop_len`, below the last
mapping. Under the default `.strict` provenance mode, `ptrFromAddr` used to throw `.unspecified`
when two or more blocks' ranges `[addr, addr + size]` contained the address (dead blocks count).
No precondition could rule this out: the covering blocks belong to the frame or are dead, and
`Mem.Seq` (and `FSeq`) allows such layouts (M05 address reuse, any placement oracle that allows
adjacent blocks).

The fix is in the memory model (`ZigLean/Mem/Basic.lean`, approved by the user): an ambiguous
recovery returns the provenance-free pointer `⟨none, n⟩`. `ptrAddr` of it is still `n`, and every
access through it is `.illegal` ([address-reuse.md](address-reuse.md)). This is a conservative
over-approximation; natively the hint goes only to `mmap`, which may ignore it.
`PageObstruction.alloc_hintedAmb` is the regression: from `hinted` plus one dead 8-byte block
that ends at the derived address 4096 (where global block 0 starts), `alloc(1, align 1)` now
returns a mapping.

### `alloc`

`PageAlloc.lean` (x86_64-linux) and `PageAllocMacos.lean` (aarch64-macos, where `posix.mmap` and
`munmap` are libc's, the same `Os.mmap`/`Os.munmap` of OSM-01 at `Os.Target.macos`) prove
`alloc` from the generated code, with one proof text each: the invariant and `fsym`. The
allocator state is the same on both targets, `PageTok.hown P` for the page size `P`: the hint
word as a pointer-valued atomic points-to (`aptsE`) and, for a non-null hint, `known b A` of its
block with `A + off` page-aligned. `alloc` reads the hint (`FTriple.atomicLoadUnorderedEnc`),
takes its address (`FTriple.ptrAddr`: the hinted mapping may be unmapped), passes the page check
of the derived address, recovers a pointer (`FTriple.ptrFromAddr`), maps `alignUp len P` bytes
(`FTotalTriple.mmap'`, which gives the new mapping's full extent), and publishes the new
mapping with a `cmpxchg` that succeeds (`FTriple.cmpxchgPtr`) and a `known` taken from owning
it (`known_of_region`). `fsym` walks the generated code (`alloc_ct`); the caller gets the first
`len` bytes with the token.

`alloc` is a concurrent function. The vtable entry is its call in the caller's thread, each
atomic op's oracle choice `0` (`Sched.soloRun`; `CTriple`, `ZigLean/Sep/Core/Conc.lean`).
`alloc_threadFree` shows it stops only at the two oracle picks and before each mapping call
(`Zig.callSharedC`), which one thread answers itself, so the one-thread scheduler run
is the same reading (`alloc_run`, `Sched.run_eq_seqRun`). The scheduler's run itself is not an
`FAllocSpec` entry: it runs as thread `0` from any memory and ends the thread
(`checkJoinedByChild`), which fails in an `FSeq` memory with another current thread or an
unjoined child, whatever the allocator does.

### Open: total correctness of `alloc`

`free`, `resize` and `remap` are `FTotalTriple`s in a sequential program. Where concurrent code
reaches them they are concurrent functions, and what follows holds for them as for `alloc`, except
that they have no atomic op. `alloc` is not total, and no proof inside the
current framework can make it one:

* `alloc` is a `ConcM` function (its two atomic ops stop at an oracle pick). The framework's
  judgment for a `ConcM` call is `CTriple`, which is partial correctness by definition: a run
  tree that is `leaf none` (no result at this depth) satisfies `CTriple.Run`
  (`ZigLean/Sep/Core/Conc.lean`). There is no total judgment for a `ConcM` call.
* The vtable entry is the `MemM` program `Sched.soloRun 16 (heap_PageAllocator_alloc …)`. Its
  total statement `FTotalTriple (ainv.own ⋆ ainv.fee φ) (vt.alloc c len k ra) (ainv.allocPost
  len.toNat k φ)` is well-formed, but `fsym` has no rule and no backend for the in-thread
  reading: it stops with `fsym: no rule for the command Sched.soloRun 16
  (heap_PageAllocator_alloc c len { bits := BitVec.ofNat 6 k } ra)`. No library equation moves
  `soloRun` through a bind: the depth left for the rest of a bind is the depth at which the
  first part's run ended, so `soloRun n (x >>= f)` is not a `MemM` bind of `soloRun n x`.
* The atomic rules of the hint word (`FTTriple.atomicLoadUnorderedEnc`, `FTTriple.cmpxchgPtr`,
  `ZigLean/Sep/Atomic/AtomicPtr.lean`) are partial too: they are proved by `FTTriple.of_step`,
  which leaves the run without a result unconstrained.

What a proof needs is a decision on the framework (a total reading of a `ConcM` call with the
depth as a resource, and `fsym`'s walk of it), then the two atomic rules as total rules; the
invariant and the statement above stay as they are. Engine ledger row `conc-call-total`.

### O5: alignments above a page (fixed in the model; proved)

For `2^k > P`, `map` asks for `2^k - P` extra bytes, and `std.mem.alignPointer` adds
`2^k - 1` to the mapping's address with an overflow check. A placement proposal is taken only
if the mapping's pages end at or below 2^64 (`Mem.placeOk`), and then the check cannot overflow.
But the fallback address after every block (`Mem.top`, when the proposal is not valid) is a
`Nat` without a bound. From a memory whose last block ends just below `2^64 - 4096`,
`alloc(1, align 8192)` maps two pages at `2^64 - 4096`, the check overflows, `alignPointer`
returned `null` and `map` panicked (`PageAlloc.alloc_high`, kernel-checked before the fix).
So before the fix no invariant that such a memory satisfies admitted `k ≥ 13`. Natively the
kernel never maps that high.

The fix is in the OS model (OSM-01, user-approved): an `mmap` or `mremap` move or growth whose
mapping would end above the target's user address space (`Os.Target.addrLimit`: `2^47` on
x86_64-linux, `MACH_VM_MAX_ADDRESS = 0x7FFFFE000000` on aarch64-macos), at a proposed address or
at the fallback `Mem.top`, fails with `ENOMEM`, and `TotalTriple.mmap` gives the bound
`A + alignUp len P ≤ addrLimit` ([os-mmap.md](os-mmap.md)). With it `alignPointer`'s check
`A + 2^k - 1 < 2^64` always passes: the aligned pointer is `alignUp A 2^k - A` bytes in, and
`map` unmaps those bytes and the pages above the granted ones.

**The proof covers every `k`** (engine ledger row `page-alloc-large-align`, closed):
`PageAlloc.alloc_ct` and `PageAllocMacos.alloc_ct` are walked by `fsym` under the unrestricted
`fits` of `PageSpec.inv`. A hand-walked proof over the legacy judgment had covered every
alignment (`PageAlloc.alignPointer_gen`, `munmap_drop`, `munmap_rest`); it was removed when
`alloc` moved to the invariant and `fsym` (2026-10-12), and from then until this row
`ainv.fits` required `k ≤ 12` (`k ≤ 14` on aarch64-macos). What the walk uses, all general:

* the region form of the prefix `munmap`, `FTotalTriple.munmapPrefixR` (`@[fsym]`,
  `ZigLean/Sep/Os/Mmap.lean`, next to `munmapTailR`): the first pages' region and the extent
  in, the extent with the mapping's live start moved past them out. Its thread form comes from
  the existing provider `ThreadLocal.munmap_of`;
* power-of-two facts of the arithmetic solver (`extraFacts`, `ZigLean/Sep/Fsym/AutoArith.lean`):
  exponent bounds from `c < 2 ^ x` and `c ≤ 2 ^ x`, a literal page `L = 2 ^ c` dividing `2 ^ x`
  and `z % 2 ^ x % L = z % L` when `c ≤ x`, a multiple of `L` staying one modulo `2 ^ x` and
  `(2 ^ x - L) % L = 0` (the hint's `@ptrFromInt` check before the order of `2 ^ k` and the
  page is known), and `Os.Target.addrLimit` unfolded (the overflow of `alignPointer`'s check is
  refuted from `mmap`'s bound);
* the planner realigns a region at an address the program computed (`up_region_realign`), and
  relabels a kind `.mapped lo` whatever its start;
* `mmap`'s claim covers `[0, 2^65)` (`FTotalTriple.mmapC`), so that the grant's token after a
  prefix `munmap` (live start `d > 0`) finds its claim `[d + n, d + 2^64)`
  ([sep-full-state.md](sep-full-state.md) §Byte-range claims).

`PageAlloc.alloc_high` is now the regression: from the same memory the
`mmap` fails and `alloc` returns `null`. `PageAlloc.alloc_top` runs the prefix `munmap` on a
mapping that a placement proposal puts three pages below `2^47`, `PageAlloc.alloc_edge` the tail
`munmap` on an aligned mapping that ends exactly at `2^47`. Still open: the model never
places a later mapping into the unmapped prefix while the rest is live, which the kernel may do
([os-mmap.md](os-mmap.md)).

### Zig 0.14.1 and 0.15.2

On x86_64-linux, `realloc` differs from Zig 0.16.0's in two ways:

- **It passes the unrounded length to `mremap`**, also for `resize` (without `MAYMOVE`). Later
  calls round the length up, so after 8192 to 4095 bytes a `resize` to 4096 returns `true` without
  a system call and the caller uses byte 4095. The kernel maps whole pages, and so does the model:
  the page tail stays live and goes to the token ([os-mmap.md](os-mmap.md#the-page-tail)).
- **It ignores the alignment.** `remap` of a block aligned above a page may return a misaligned
  one. This is a bug of those versions
  ([draft](upstream/page-remap-misaligned.md)), so `PageSpec.remap_spec` is false for them with an
  invariant that grants every alignment:
  `PageRemapOld.remap_misaligned` is the kernel-checked run. The invariant therefore grants
  alignments up to `PageAlign.maxAlign` (`PageSpec.inv`): every alignment from 0.16.0 on
  (`2 ^ 63`, the largest that `FAllocSpec` asks for), a page for these two. That definition is
  the only difference; `check.sh` replaces it in their check trees.

`check.sh` builds the page allocator's x86_64-linux proofs up to the clients of `ListsPage.lean`
over both versions, with the same proof text.

### Negative checks

`tests/roadmap/alloc-translated/mutants.py` mutates the translated `realloc` three ways, each of
which runs without an error of its own, and rechecks `PageSpec.lean`, which then fails:

- the tail `munmap` is deleted (a shrink that leaks the cut pages): the size-pinning token
  rejects it (`resize_spec`);
- a failed `mremap` unmaps the old mapping before `realloc` returns `null`: the failure case of
  `remapPost` keeps the grant (`remap_spec`);
- `mremap` is asked for the old page count: the returned block does not have the new length
  (`remap_spec`).

The last two are M02's designated mutants (failure cleanup, layout) over the translated
allocator.
