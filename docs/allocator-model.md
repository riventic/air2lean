# Allocator model: `std` or `translated`

`air2lean --allocator-model std|translated` (also `--allocator-model=…`, and in
`--diagnostics-json` mode) selects how `std.mem.Allocator` is translated. The default is
`translated`. `std`, the hand-written model, has to be asked for; it is deleted when its last user
is gone ([below](#users-of-l4)). In the default mode a program that calls an allocator function whose
AIR is not in the export is rejected (`has no AIR file and no model`).

| | `std` | `translated` (default) |
|---|---|---|
| `std.mem.Allocator` | the model's `Zig.Allocator` (`Ty.allocator`, no fields) | the ordinary struct `{ptr: *anyopaque, vtable: *const VTable}` |
| `mem.Allocator.alloc`/`free`/`create`/… | built-in `StdModels` rows ([std-models.md](std-models.md)) | translated from their AIR, like user code |
| vtable calls (`a.vtable.alloc(…)`) | not reached | ordinary indirect calls through a function pointer ([generated-code.md](generated-code.md#casts-layout-and-function-pointers)) |
| allocator implementations (`std.heap.*`) | not translated | translated from their AIR |
| trusted boundary | the allocator model (ALC-01…05, ALC-09) | `posix.mmap`/`munmap`/`mremap` only (OSM-01) |

The `translated` mode is the base of the allocator proofs that derive every allocator,
user-written ones included, from the operating system's page mapping instead of from a
hand-written model per allocator. The [OS boundary](os-mmap.md) is qualified for Zig 0.14.1,
0.15.2, 0.16.0 and 0.17.1. Each version requires a reviewed `posix.zig` source and its
corresponding call signature.

## The trusted OS boundary

`posix.mmap`, `posix.munmap` and `posix.mremap` are built-in rows of `Air2Lean/StdModels.lean`
that are active only in translated mode. A call is checked against the exact signature, the same in 0.16.0
and 0.17.1 (`Check.lean`'s `checkOsCall`; [std-models.md](std-models.md#zig-0171-audit)) and emitted as a call of `ZigLean/Os/Mmap.lean`:

```lean
Zig.Os.mmap   : Target → Option Ptr → BitVec 64 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 64 → MemM (Except ErrName Slice)
Zig.Os.munmap : Target → Slice → MemM Unit
Zig.Os.mremap : Target → Option Ptr → BitVec 64 → BitVec 64 → BitVec 32 → Option Ptr → MemM (Except ErrName Slice)
```

`Target` (`linux`, `macos`) comes from the profile's target triple; the page size is
`Target.pageSize` (4096, 16384) and every page pointer must have that alignment. The packed
`prot`/`flags` structs are passed as their bits (`Zig.Packed.toBits`) in the OS's own layout.
The model may return only `error.OutOfMemory`; the checker requires every call site's error
set to admit it. `mremap` is Linux-only (`std.posix.MREMAP` is `void` on macOS). The call graph
is cut there, above the syscall (Linux) and libc (macOS) layers, so their inline assembly and
`extern` functions are never translated. A translated AIR file named `posix.mmap` is rejected
as a conflict with the built-in row. The definitions are the page-mapping model of premise
[OSM-01](premises.md#osm-01) ([os-mmap.md](os-mmap.md)); its separation-logic rules are in
`ZigLean/Sep/Os/Mmap.lean`.

## What translated mode admits

Each admission below is limited to `--allocator-model translated`; std mode keeps the
original rejection. The `-- air2lean-profile:` header of a module records `"allocator_model"` as
`"translated"` or `"std"` when the flag was given. A header without the field is the default,
`translated`: its trust base is OSM-01, not the allocator model.

- **`@returnAddress()`** (`ret_addr`, marked unsupported by the exporter) is
  `Zig.returnAddress`: the next value of the explicit oracle `Mem.arbitrary` (query `k` gives
  `arbitrary[k]`, `0` past the end). A theorem over every initial memory therefore covers every
  sequence of return addresses. Allocators only pass the value along. The result must be a
  `usize`. The generated program-start memory of a program that reads the oracle takes its words as
  a parameter ([generated-code.md](generated-code.md#globals)).
- **Integer pointer constants** (`@ptrFromInt(c)` at comptime, the exporter's
  `{"unsupported": "int", "off": c}`): a pointer without a block, `⟨none, c⟩`, so every access
  through it is `.illegal`. This is the zero-length allocation sentinel of
  `mem.Allocator.allocBytesWithAlignment` (`alignment.backward(maxInt(usize))`). Only a
  single/many-item, non-volatile, non-sentinel pointer with a nonzero address its alignment
  divides is admitted; every other integer pointer constant is rejected.
- **An `undefined` single/many-item pointer operand** (`std.heap.page_allocator` is
  `.{ .ptr = undefined, .vtable = … }`) is `Zig.undefPtr`: a pointer without a block and
  without an address (its offset is negative, from the same oracle; `Zig.Ptr.isUndef`). A copy, a
  cast, an offset or a store of it carries it. An operation whose result depends on its address or on
  whether it is null (`@intFromPtr`, a comparison, a null test of a `?*T` or `[*c]T`, a pointer
  compare-exchange, a futex key) is `.unspecified`: each use of an `undefined` pointer may see another
  address, and native code goes on with some value. `.illegal` would be wrong there, since a partial
  concurrent proof may drop an illegal run
  ([audit](architecture-audit/2026-12-24-undefined-pointer-observation.md)). An access through it is
  `.illegal`. A direct `undefined` operand of an atomic is rejected. Other `undefined` operands: [generated-code.md](generated-code.md).
- **Pointer-valued atomics** (`PageAllocator`'s address hint) are the thread model's pointer
  atomics, the same in both modes (`ZigLean/Mem/AtomicPtr.lean`, C09): messages keep the
  pointer's bytes and provenance, and a compare-exchange compares identities (`.unspecified`
  when identity and address disagree). A function with an atomic op is concurrent
  (`Zig.ConcM`), and so is every caller, through the vtable included.

Two general fixes reached by the allocator code apply in both modes and change no committed
translation: a function type counts as error-free storage (a vtable of function pointers is a
plain global alias), and a field pointer into a tuple-typed local uses the `Prod` projections
(`snd`, `fst`).

Opaque pointer casts (`*anyopaque`, and `*H` of a declared `opaque {}`:
[opaque pointers](../tests/roadmap/opaque-pointers/README.md)) are admitted in both modes and for
every pointee: erasing `*T` to an opaque pointer, a cast between two opaque pointees, and
recovering `*T` from one (an allocator's `ctx`, `Io.userdata`). The pointer keeps its block and
offset, and a read through the recovered pointer of bytes another type wrote is `.unspecified`
(`ZigLean/Mem/ForeignBytes.lean`,
[audit](architecture-audit/2026-12-17-error-storage-cast-rules.md)). A pointer recovered from an
integer still requires an error-free pointee.

## Exporter requirement

Earlier 0.16.0 exporters wrote `heap.*.vtable` without its initializer and
`mem.Allocator.VTable` as `no_fields` in some files, which the translator rejects
(`global has no initial value`, `inconsistent shared type 'mem.Allocator'`). The current
exporter resolves both (`Compat.ensureNavVal`, `Compat.ensureLayout` in
`zig-patch/air-json/json.zig`, [air-json.md](air-json.md)); the regression fixtures were
exported with it (`exports.lock.json` of `alloc-fba` and `alloc-translated`, `provenance.json` of
`alloc-arena`).

## Regression and scope

[`tests/roadmap/alloc-translated`](../tests/roadmap/alloc-translated/README.md) translates
`page_allocator` and `FixedBufferAllocator` clients (alloc, free, create, destroy, resize,
reset) for x86_64-linux and aarch64-macos, elaborates them, evaluates the
`FixedBufferAllocator` clients against the native results, and checks the negative cases.

`std.heap.ArenaAllocator` (allocator milestone 2, [alloc-arena.md](alloc-arena.md),
[`tests/roadmap/alloc-arena`](../tests/roadmap/alloc-arena/README.md)) needs two more
admissions, also translated mode only: pointer casts whose pointee graph is cyclic but provably
free of error storage (`Node` and its bytes), and `*anyopaque` fields in such a graph (the arena's
`child_allocator.ptr`).

## Removing the hand-written allocator models (plan)

Allocator milestone 1 proves the translated `FixedBufferAllocator` (`tests/roadmap/alloc-fba`,
`FBA.fallocSpec`, and a client through the generated wrappers, `Client.client_spec`) and the
translated `PageAllocator`
(`tests/roadmap/alloc-translated`: `free`/`resize`/`remap` on x86_64-linux and aarch64-macos,
`alloc` on both targets for every alignment, partial correctness) against the generic
specification ([alloc-spec.md](alloc-spec.md), [alloc-page.md](alloc-page.md)), from their Zig
code down to `posix.mmap`/`munmap`/`mremap` (OSM-01). The `std` mode still carries the
hand-written models below except L1, L2 and L3, which steps 1, 2 and 4 deleted. Each step removes one only after
the translated mode covers every claim that rests on it, so no theorem disappears without a
translated replacement or a register entry (`ROADMAP.md`, `remaining-acceptance.md`).

| Legacy model | Where | Premise | Users |
|---|---|---|---|
| L1 fixed buffer: `OwnedPolicy.fixedBuffer`, `OwnedAlloc.used`/`starts` | deleted (step 1) | ALC-07 narrowed to the arena | none |
| L2 arena and identities: `OwnedPolicy.arena`, `AllocRef.owned`, `BlockKind.owned`, `Mem.allocators` | deleted (step 2) | ALC-07 deleted | none |
| L3 remap/realloc policy variants: `AllocPolicy.byteRemap` (`ByteRemapMode.fail`/`inPlace`/`move`), sentinel realloc | deleted (step 4). `Allocator.remap` (fails) and `Allocator.realloc` (allocate, copy, free) stay with L4 | ALC-03 and ALC-05 narrowed to those two | none |
| L4 the std allocator: `Zig.Allocator`, the `mem.Allocator.*` rows of `Air2Lean/StdModels.lean`, with their 32-bit forms (`allocOf`, `freeOf`) | `ZigLean/Mem/Alloc.lean`, `ZigLean/Mem/Width.lean` (`Sep/Alloc.lean` and `Sep/Sentinel.lean` are retired; the raw vtable interface and ALC-06 are deleted) | ALC-01, ALC-02, ALC-04, ALC-09 | [the list below](#users-of-l4) |

Steps, one PR each, in this order:

1. **FBA client port and L1** (done). The generated wrappers' contracts are stated
   over `FAllocSpec` directly (`tests/roadmap/alloc-fba/AllocFba/Wrappers.lean`, walked by
   `fsym`), and the client is proved through them on `FBA.fallocSpec` (`Client.client_spec`; the
   legacy bridge and client are deleted, L6). `OwnedPolicy.fixedBuffer`, `FixedBuffer.init`,
   `fixedBufferNext`, `OwnedAlloc.used`, `OwnedAlloc.starts`, their `Owned.lean` cases
   (`giveBack`) and the fixed-buffer case of `tests/roadmap/allocator-identity` (`fixed-buffer-lifo`,
   an executable regression with no theorem) are deleted, and ALC-07 is narrowed to the arena (no
   theorem listed ALC-07, so no claim changes). The hand-written fixed buffer had no other user;
   the translated `FixedBufferAllocator` (`tests/roadmap/alloc-fba`, `tests/roadmap/alloc-translated`)
   replaces it, and audit finding MM-10 (fixed-buffer blocks did not alias their buffer) goes with
   it.
2. **Translated `ArenaAllocator` and L2** (done). The arena is translated with its child
   allocator ([alloc-arena.md](alloc-arena.md)); `free`, `resize`, `remap`, `deinit` and `reset`
   are proved against `FAllocSpec` and the reset contract, and M01's theorems are stated over it
   (`node_granted`, `reset_free_all_frame`; natively `foreign_free_panics`). The model's
   proof layer (`ZigLean/Sep/Owned.lean`, `ZigLean/Sep/ArenaClient.lean`) was retired before
   ([alloc-spec.md](alloc-spec.md), "Retired claims"), so no theorem rested on L2: `ZigLean/Mem/Owned.lean`
   (`AllocRef`, the arena operations), `OwnedPolicy`, `OwnedAlloc`, `AllocId`, `BlockKind.owned`,
   `Mem.allocators`, premise ALC-07 and the executable regressions of the model
   (`tests/roadmap/allocator-identity`, the arena case of `tests/roadmap/address-reuse/Check.lean`)
   are deleted. The translated arena's own regressions run against the native results
   (`AllocArena/Eval.lean`: a reset arena allocates again, `arena_reset`; a free after a failed
   `alloc` is `.illegal`, O-E); its address reuse after a reset is its child's (the
   `FixedBufferAllocator`'s end index, `mmap`'s placement). Open for M01, not for this step: the
   session client, which waits for a proved arena `alloc` (the stock arena meets `FAllocSpec`'s
   `alloc` for no child; the patched arena's is proved with `plain` on both sides, `alloc_spec`).
3. **Client contract over `FAllocSpec`** (prerequisite of L3 and L4). A function that takes a
   `std.mem.Allocator` is proved for every allocator that satisfies `FAllocSpec` (in place of
   ALC-09, "the caller's allocator behaves as the std model"); `FAllocSpec.toLegacy`, which gave
   the legacy-logic wrappers, left with the legacy layer (`ZigLean/Sep/Alloc/AllocSpec.lean`,
   "No embedding of the legacy logic"). Re-prove the std-mode allocation corpora (`Proofs/Lists`,
   `Proofs/Slices`, sentinel and realloc fixtures) in translated mode against it.
   `--allocator-model translated` is the default for every Zig version: `posix.zig` is reviewed
   for all four (done with G2).
4. **Remap and realloc behaviour from code** (L3). With step 3, `resize`/`remap`/`realloc`
   behaviour comes from the translated allocator (`PageAllocator`'s `mremap`, the fixed buffer's
   last-allocation growth), so delete `AllocPolicy.byteRemap`, `ByteRemapMode`, the byte remap
   and sentinel realloc models and ALC-03/ALC-05; port `tests/roadmap/resize-remap` and
   `tests/roadmap/sentinel-realloc` to translated mode. The policy variants and
   `tests/roadmap/resize-remap` are gone. The translated allocators cover in-place growth,
   moves and failure ([retired claims](alloc-spec.md#retired-claims), the `Sep/Remap` row).
   M02's designated mutants exercise the translated `PageAllocator.realloc`.
   `Allocator.remap` and `Allocator.realloc` retire with L4 in step 5.
5. **The std allocator** (L4). Delete `Zig.Allocator`, the
   `mem.Allocator.*` std-model rows, `--allocator-model std` for allocators and ALC-01, ALC-03,
   ALC-04, ALC-05, ALC-09 (ALC-02, the failure policy, stays for the OS primitives: OSM-02
   implies it). Done ahead of the rest, as no translated program and no theorem reached
   them: the model's raw vtable interface (`vtableAlloc`, `vtableResize`, `vtableRemap`,
   `vtableFree`, `rawBlock`, `rawInPlace`, `rawAlignOk`), `Allocator.reallocSentinel`, their
   executable checks in `tests/roadmap/sentinel-realloc` and premise ALC-06 are deleted; the
   raw calls are proved through `FAllocSpec` for every allocator (`Interfaces.RawSpec`, negative
   cases `Interfaces/RawNeg.lean`) and the sentinel reallocation in `Interfaces.SentinelSpec`.
   The failure decision (`failAt`, `failures`, `maxBytes`, the oracle
   `fails`, `budget`, `Mem.allocs`) stays only as the OS-level decision of `mmap`/`mremap`
   (`Mem.mapDenied`, OSM-01); `tests/roadmap/allocation-policy` has moved to it (its twenty
   cases and the lists clients under 200 generated policies run over the translated page
   allocator, natively denied by the kernel; the model's own checks `Check.lean` and `Oracle.lean`
   are retired).
   `BlockKind.heap`, `poisonFree` and the failure decision stay: libc's `malloc` (OSM-02,
   `ZigLean/Os/Malloc.lean`), the runtime records of futures (`Conc/Future.lean`) and their rules
   use them.

### Users of L4

Every translated program that has a `std.mem.Allocator` and is translated in std mode, and every
file that names an L4 definition. A group leaves L4 as one PR.

| Group | Users | Translated replacement |
|---|---|---|
| G1 claims about code that calls the std allocator | `tests/roadmap/try-pointers/lifetimes`: `freeOnError`, `readDangling`. `tests/roadmap/enc-exactness`: `allocatorWord`. `tests/roadmap/pointer-width`: `zeros` | done, for the four versions. `HeapUnion.lean` (every allocator) and `HeapPage.lean` (the translated `PageAllocator`; no triple of `readDangling` holds for every allocator). `Model.lean`. `Proofs.lean` (`zeros_overflow_*` for every allocator, wasm32 and x86_64; the open vtable is translated at 32 bits) |
| G2 programs with the type only (`Thread.SpawnConfig.allocator`, `Io.Threaded.allocator`): no allocator call | `Proofs/{Atomics,Threads,Threadsync,Sync}` with their goldens and other versions, and the certificates of nine example programs. `tests/roadmap`: `address-reuse` (Host), `callbacks` (Async), `cond-cancel`, `cond-late`, `cond-timed`, `cond-timeout`, `detached-threads`, `env-boundaries` (`EnvThr*`), `error-tracing`, `event-reuse`, `event-timed`, `io-clock`, `io-open` (IoFutex), `lang-long-tail` (TlsPointers), `sc-order` (StoreBuffer), `spawn-failure`, `thread-locals`, `thread-rwlock`, `thread-tuples`, `two-locks` | done: `translated` is the default mode. The bodies are the same in both modes and one structure field changes its type; in `error-tracing` the return address comes from the oracle instead of being undefined bytes. No theorem lists ALC-09 any more |
| G3 the lists example in std mode | `Proofs/Lists/Gen.lean`, `Proofs/Lists/Gen/`, `tests/golden/*/lists`, `tests/diff/Diff.lean`, `allocation-policy/Oracle.lean` | done, for the three versions of the example. `Proofs/Lists/Gen` is the open translation of every function of the example, and the lists differential runs it over the translated `TestAllocator` ([allocation-policy.md](allocation-policy.md#native-differential)) |
| G4a programs over the std allocator | none left: `byte-sentinel`, `sentinel-realloc`, `big-endian`'s `heapWord` and `pointer-atomics`' `publishRead` | done for `byte-sentinel` and `sentinel-realloc`: `sentinel-realloc/source.zig` is proved for every allocator (`Interfaces.SentinelSpec`), and the native observations of both run over the translated `TestAllocator` (`tests/diff/TestAllocator.lean`), for the four versions. Done for `big-endian`'s `heapWord` (`heap_word.zig`, the four versions, s390x, mips64 and x86_64): the open translation is proved for every allocator on x86_64 (`BigEndian.HeapWord.<V>.heapWord_spec`), and on all three targets the program over the translated `FixedBufferAllocator` (`heap_word_run.zig`) gives the native lines. No theorem is stated over the two big-endian translations, because ORD-06 covers no memory model of theirs. Done for `publishRead` (`pointer-atomics/publish.zig`, the four versions): proved for every allocator and every schedule on x86_64 (`Publish.<V>.publishRead_spec`, `publishRead_safe`), and run over the translated `FixedBufferAllocator` (`publish_run.zig`). `scripts/mutate.sh` and `scripts/review-checks.sh` have no allocator case of the model left |
| G4b tests of the model itself | none left. Moved: `opaque-pointers` (`handle_fields.zig`), `pointer-width/reject.zig` (`copyOf`), `enc-exactness/EncExactness/Rows.lean`, `models/StdModels.lean`, `architecture-audit/models`, `address-reuse/Check.lean`, `tests/review/Memory.lean`, `byte-sentinel/Pipeline.lean`, the memory checks of `sentinel-realloc`. Deleted: `byte-sentinel/{Check.lean,mutations.py}`, `sentinel-realloc/{Check,Pipeline}.lean`, the std-mode export of both programs, the cases `alloc` and `free` of `address-reuse/Schedules.lean`, the allocator probes of `model-inclusion` | done. The fields of a handle are rejected on `std.Thread`, and the same uses of an `Allocator`'s fields translate. `Allocator.dupe` without its code is rejected at 32 bits. The handle and registry rows use `Io`, `Io.Group` and `Thread`. The audit's probes give the native values over the translated fixed buffer, page and arena allocators. Reuse, use after free and double free run on `malloc`/`free` and `mmap`/`munmap`, and so do the lost results without a scheduling point. The exact sentinel byte and its rejections are checked on `p[a..b :s]`; the bytes after a growth, the dead old block and a release without the sentinel run over the translated `TestAllocator`; the two sentinel mutants have their translated twins in `callbacks/mutants.py` |
| G5 the definitions | `ZigLean/Mem/Alloc.lean`: `Allocator`, its `Enc` instance and its operations, `zeroAllocPtr`, `allocBytes`. `ZigLean/Mem/{Width,WidthLemmas}.lean`: `allocatorEnc`, `encAllocator`, `zeroAllocPtrOf`, `allocBytesOf`, `Allocator.*Of` and their lemmas. `Emit.lean`'s allocator calls, `Ty.allocator`, the `mem.Allocator.*` rows, `--allocator-model std` with the tests that compare the modes (below) and the certificates' mode argument, ALC-01, ALC-03, ALC-04, ALC-05, ALC-09, STD-01 | deleted last. `rawAlloc`, `rawFree`, `poisonFree`, `Mem.allocDenied` and the rest of these files stay: libc's `malloc` and `free` and `mmap` use them |

Only the tests that compare the two modes ask for `std`: the `test_cli.py` of the rules that differ
between them (`const-bases`, `diagnostics`, `error-tracing`, `input-validation`, `undef-operands`,
`alloc-arena`, `alloc-translated`), `global-init/check.sh`, `dependency-closure`, the loops over
both modes of `opaque-pointers`, the scopes of the table's rows (`models/StdModels.lean`,
`tests/review/Emitter.lean`) and `tests/usability/workflow.py`. They go with the flag in G5. The certificates
(`AirCert.lean`) are stated for the mode of their program, now `AllocatorModel.translated`.

Each step regenerates the premise index, coverage and the theorem inventory, and records the
removed CI steps and the translated replacements in the register.
