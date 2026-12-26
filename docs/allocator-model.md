# Allocators: translated down to the OS

No std allocator is modelled by hand. `std.mem.Allocator` and every allocator behind it are
translated from their Zig code like user code, and the trusted boundary is the operating system's
page mapping (and the C heap on macOS).

| Zig | Translation |
|---|---|
| `std.mem.Allocator` | the ordinary struct `{ptr: *anyopaque, vtable: *const VTable}` |
| `mem.Allocator.alloc`/`free`/`create`/… | translated from their AIR, like user code |
| vtable calls (`a.vtable.alloc(…)`) | ordinary indirect calls through a function pointer ([generated-code.md](generated-code.md#casts-layout-and-function-pointers)); an open interface calls the environment ([interfaces.md](interfaces.md)) |
| allocator implementations (`std.heap.*`, the program's own) | translated from their AIR |
| trusted boundary | `posix.mmap`/`munmap`/`mremap` (OSM-01); macOS `malloc`/`free` (OSM-02) |

A program that calls an allocator function whose AIR is not in the export is rejected
(`has no AIR file and no model`): add the code of the allocator to the export filter. A function that
takes an allocator is proved once, for every allocator that satisfies `FAllocSpec`
([alloc-spec.md](alloc-spec.md)); each implementation proves that contract from its own code. The
[OS boundary](os-mmap.md) is qualified for Zig 0.14.1, 0.15.2, 0.16.0 and 0.17.1. Each version
requires a reviewed `posix.zig` source and its corresponding call signature.

## The trusted OS boundary

`posix.mmap`, `posix.munmap` and `posix.mremap` are built-in rows of `Air2Lean/StdModels.lean`.
A call is checked against the exact signature, the same in 0.16.0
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

## What allocator code needs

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
  atomics (`ZigLean/Mem/AtomicPtr.lean`, C09): messages keep the
  pointer's bytes and provenance, and a compare-exchange compares identities (`.unspecified`
  when identity and address disagree). A function with an atomic op is concurrent
  (`Zig.ConcM`), and so is every caller, through the vtable included.
- **Error-free storage.** A function type counts as error-free storage (a vtable of function
  pointers is a plain global alias), and so do a cyclic pointee graph without error storage
  (the arena's `Node` and its bytes) and an `*anyopaque` field in one (its `child_allocator.ptr`).
- **Opaque pointer casts** (`*anyopaque`, and `*H` of a declared `opaque {}`:
  [opaque pointers](../tests/roadmap/opaque-pointers/README.md)) are admitted for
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

| Allocator | Fixture |
|---|---|
| `std.heap.FixedBufferAllocator` | [`tests/roadmap/alloc-fba`](../tests/roadmap/alloc-fba/README.md) (`FBA.fallocSpec`, `Client.client_spec`) |
| `std.heap.page_allocator` | [`tests/roadmap/alloc-translated`](../tests/roadmap/alloc-translated/README.md), [alloc-page.md](alloc-page.md): x86_64-linux and aarch64-macos, with the native comparison and the negative cases |
| `std.heap.ArenaAllocator` | [`tests/roadmap/alloc-arena`](../tests/roadmap/alloc-arena/README.md), [alloc-arena.md](alloc-arena.md) |

The failure decision (`failAt`, `failures`, `maxBytes`, the oracle `fails`, `budget`, `Mem.allocs`)
is the decision of the OS primitives ([allocation-policy.md](allocation-policy.md)). `rawAlloc`,
`rawFree`, `poisonFree` and `BlockKind.heap` (`ZigLean/Mem/Alloc.lean`) are the blocks of libc's
`malloc` (`ZigLean/Os/Malloc.lean`) and of the runtime records of futures (`Conc/Future.lean`); no
allocator call is translated to them.

## The removed hand-written models

Each model left after the translated code covered every claim that rested on it.

| Model | Premises deleted | Replacement |
|---|---|---|
| L1 fixed buffer (`OwnedPolicy.fixedBuffer`) | (ALC-07 narrowed) | the translated `FixedBufferAllocator`; audit finding MM-10 (fixed-buffer blocks did not alias their buffer) went with it |
| L2 arena and allocator identities (`OwnedPolicy.arena`, `BlockKind.owned`, `Mem.allocators`) | ALC-07 | the translated `ArenaAllocator` (`node_granted`, `reset_free_all_frame`; natively `foreign_free_panics`) |
| L3 remap and realloc policies (`AllocPolicy.byteRemap`), the sentinel realloc and raw vtable models | ALC-06 | `PageAllocator`'s `mremap`, the fixed buffer's last-allocation growth; `Interfaces.RawSpec` and `Interfaces.SentinelSpec` for every allocator ([retired claims](alloc-spec.md#retired-claims)) |
| L4 the std allocator (`Zig.Allocator`, the `mem.Allocator.*` rows of `Air2Lean/StdModels.lean`, `Ty.allocator`, the flag `--allocator-model`) | ALC-01, ALC-03, ALC-04, ALC-05, ALC-09, STD-01 | below |

What replaced the users of L4:

| Users | Replacement |
|---|---|
| Claims about code that calls an allocator: `try-pointers/lifetimes`, `enc-exactness`, `pointer-width` | proved for every allocator, for the four versions (`HeapUnion.lean`, `Model.lean`, `zeros_overflow_*`); `readDangling` over the translated `PageAllocator` (`HeapPage.lean`), as no triple of it holds for every allocator |
| Programs with the type only (`Thread.SpawnConfig.allocator`, `Io.Threaded.allocator`) | the same bodies; one structure field changes its type |
| `examples/lists` | `Proofs/Lists/Gen` is the open translation of every function of the example, and the differential runs it over the translated `TestAllocator` ([allocation-policy.md](allocation-policy.md#native-differential)) |
| `byte-sentinel`, `sentinel-realloc` | `Interfaces.SentinelSpec` for every allocator; the native observations run over the translated `TestAllocator` |
| `big-endian`'s `heapWord` | proved for every allocator on x86_64 (`BigEndian.HeapWord.<V>.heapWord_spec`); on s390x, mips64 and x86_64 the program over the translated `FixedBufferAllocator` gives the native lines. No theorem is stated over the two big-endian translations, because ORD-06 covers no memory model of theirs |
| `pointer-atomics`' `publishRead` | proved for every allocator and every schedule on x86_64 (`Publish.<V>.publishRead_spec`, `publishRead_safe`), and run over the translated `FixedBufferAllocator` |
| Tests of the model itself | reuse, use after free, double free and the lost results without a scheduling point run on `malloc`/`free` and `mmap`/`munmap`; the sentinel's byte and rejections on `p[a..b :s]`; the two sentinel mutants have translated twins in `callbacks/mutants.py` |
| Tests that compared the two modes | the translated half stays. `--allocator-model` is an unknown option (`alloc-translated/test_cli.py`) |
