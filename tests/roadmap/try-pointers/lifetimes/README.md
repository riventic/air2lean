# Pointer-try lifetimes and concurrent aliases (L04)

`try_lifetimes.zig` adds two cases to the alias and cleanup cases of `../try_pointers.zig` and
`../try_aliases.zig`: unions whose lifetime ends, and unions that threads share.

- **`freeOnError`.** The union lives on the heap (`Allocator.create`). The pointer try captures
  the error code, and then the `errdefer` frees the union. The error path still returns the
  original error, and no heap block stays live.
- **`readDangling`.** A payload pointer outlives its union, because `defer` freed the union.
  The read through it is a use after free, which the model reports as `.illegal`. This is
  illegal behaviour and is not run natively.
- **`concurrentReads`.** Two threads each take the payload pointer of the same union and read
  through it.
- **`concurrentWrites`.** Two threads write through the payload pointers of two different
  unions.
- **`racingAliases`.** One thread writes through the payload pointer while another reads it.
  This is a data race (`.illegal`, under every schedule) and is not run natively.

The concurrent functions are proved on every schedule, for every value, with the fork/join
protocol `FJ.proto` (`ZigLean/Sep/Sync/ForkJoin.lean`). `concurrentWrites_every` and
`concurrentReads_{ok,error}_every` give the result of every run that ends and exclude every error
other than a stack overflow, when spawns are available (`env.spawn`). `concurrent_complete` checks
one ending schedule of each. The join of the second reader gathers both read shares, so
`main` owns the union again. The race has no such proof: `racingAliases_rejected` checks that
the same walk fails on it, because the first spawn took the union out of `main`'s part.

`freeOnError` and `danglingPayload` are also translated with the allocator as an open interface
(`--allocator-model translated`, `air-heap/`). `HeapUnion.lean` proves them for **every** allocator
that meets `CAllocSpec`: `create` and `destroy` view the union as its bytes
(`ZigLean/Sep/Alloc/TryRegion.lean`: a union stored in a region of bytes has its code there, and a
payload write through one pointer is read through another).
These casts need the compilation's error numbering (`error-table.air2lean`), and `check.sh`
requires the translator to reject the same export without it. `HeapPage.lean` runs `freeOnError` and
`readDangling` over one allocator that meets the contract, the translated page allocator. The run of
`readDangling` there is `.illegal`, so no triple of it holds for every allocator.

`try_payloads.zig` repeats the alias and cleanup functions of `../try_pointers.zig` and
`../try_aliases.zig` for every payload shape, because those are one-byte only (`u8`):

- **Payloads.** `u16`, `u32`, `u64` and the struct `Pair` (`extern struct { a: u32, b: u16 }`).
- **Error sets.** The declared set `Failure` (the finite-domain operations) and `anyerror` (the
  operations without a domain; `writeAliasAny`, `cleanupAny`).
- **Functions.** `writeAlias*` (two pointer-try results of one union; in `writeAliasSigned` the
  first is cast to `*i16`), `cleanup*` (`defer` and
  `errdefer`, with distinct counters and with one counter for both) and `resetOnError*` (the
  `errdefer` overwrites the whole union), and `payloadBytes32`/`payloadHalves64` (the payload
  at another element type: `*u32` as `*[4]u8`, `*u64` as `*[2]u32`; one element written, another
  read), and `unionPayloadByte`/`unionClearCode`/`unionCodeByte` (the whole union as `*[4]u8`: a
  payload byte written, the code bytes cleared, a code byte read).

`try_widths.zig` repeats the shapes under `--error-limit 1000` and `100000`, where the error code
is 10 and 17 bits wide (2 and 4 bytes). `Bits10.lean` and `Bits17.lean` prove them, reads by a
share and by a thread included, with `ZigLean/Sep/Mem/TryWidth.lean`: the rules of `Try.lean` and
`TryPayload.lean` for every width from 1 to 32 bits. `Bits17.lean` is `Bits10.lean` with the width
renamed. `try_widths_main.zig` runs the checks natively.

The rules are the general ones of `ZigLean/Sep/Mem/Try.lean`, `Typed.lean`, `TryPayload.lean` and
`EncViews.lean`. No rule was added
for a payload type: each `_owned` theorem of `Payloads.lean` is `fsym` on each shape of the
union. `payloadBytes32` and `payloadHalves64` have kernel-checked native values besides.
`mutations.py` holds five mutants of the 0.17.1 translations. `payloadBytes32` writes byte 2
instead of byte 1, or byte 4, a byte of the error code; `unionClearCode` stores 1 in the first code
byte (each rejected by the kernel-checked values). The `errdefer` of `freeOnError` does not free
(`freeOnError_spec`). The second writer of `concurrentWrites` gets the first union
(`concurrentWrites_every`).

| File | Role |
|---|---|
| `air/<version>/`, `air-heap/<version>/`, `air-payloads/<version>/`, `air-width/<version>/bits{10,17}/` | Patched-compiler exports of `try_lifetimes.zig` (`air-heap`: the heap functions with the allocator's), `try_payloads.zig` and `try_widths.zig` for 0.14.1, 0.15.2, 0.16.0 and 0.17.1 (x86_64-linux, baseline, ReleaseSafe), declared in `../exports.json` and pinned by `../exports.lock.json` (`scripts/fixture-exports.py`) |
| `TryLifetimes/<version>/PayloadsGen.lean` | The retained translations of `air-payloads/<version>/`. They are identical apart from the profile header and the namespace |
| `TryLifetimes/<version>/Payloads.lean` | Written for 0.17.1 and renamed for the older versions, as `Lifetimes.lean`. Total full-state triples (`FTotalTriple`) for every function and payload shape, for both outcomes of the union. Its `main` runs the same functions on concrete memories and compares them with the values that the native tests assert |
| `TryLifetimes/<version>/Gen.lean` | Their retained translations (`<version>` as a name: `V0_17_1`). They are identical apart from the profile header and the namespace, except that 0.14.1 has one extra `unwrapPayload` read in `writer` |
| `TryLifetimes/<version>/Lifetimes.lean` | Written for 0.17.1; the older versions' modules are that one with the version renamed (`scripts/fixtures.py instance ... --write` after an edit). The thread steps by `fsym`: `readPayload` on a read share and `writePayload` on an owned union, the spawn targets `reader` and `writer`, and a result location (`errunion_payload_ptr_set`, then the payload write) by a thread that owns the union. The every-schedule theorems of the concurrent functions. Then 32 scheduler oracles for each concurrent case: the native results, and `.illegal` for the race |
| `TryLifetimes/<version>/HeapGen.lean`, `HeapUnion.lean` | The translation of `air-heap/<version>/` and its proofs over every allocator |
| `TryLifetimes/<version>/HeapPage.lean` | `freeOnError` and `readDangling` run over the translated `std.heap.PageAllocator` (`../../alloc-translated/ListsPage.lean`): the results, with no mapping left live, and `readDangling_unsafe` |
| `TryLifetimes/<version>/Bits{10,17}Gen.lean`, `Bits{10,17}.lean` | The translations of `air-width/<version>/` and their proofs |

`check.sh --native VERSION` runs the tests of `try_pointers.zig`, `try_aliases.zig` (the alias
fixture), `try_lifetimes.zig` and `try_payloads.zig` on x86_64-linux-musl, ReleaseSafe and Debug,
and the checks of `try_widths.zig` under both error limits (ReleaseSafe, LLVM), in Docker
`linux/amd64`. They pass with stock 0.14.1, 0.15.2, 0.16.0 and 0.17.1.

## What is not covered

- **A code byte of an error, read as a number.** With the error numbering the translator admits
  the union as bytes, and `unionCodeByte` reads a code byte. If the union holds a payload the byte
  is 0. If it holds an error the model says `.unspecified` where native code reads a byte of the
  code. Two overlapping, unequal unions made by such a cast have the same limit.
- **A union in granted bytes of another shape.** The rules of `TryRegion.lean` are for a declared
  error set and the default 16-bit code. An `anyerror` union, or one under another `--error-limit`,
  has the rules of an owned union only (`Try.lean`, `TryWidth.lean`).
- **The self-hosted x86_64 backend under another `--error-limit`.** It writes constant error unions
  with a 16-bit code whatever the width, so `try_widths.zig` runs natively with LLVM only.

```sh
lake build ZigLean Air2Lean air2lean
bash tests/roadmap/try-pointers/lifetimes/check.sh
AIR2LEAN_ZIG_NATIVE=<stock zig V> bash tests/roadmap/try-pointers/lifetimes/check.sh --native V
python3 -B scripts/fixture-exports.py verify try-pointers   # fresh exports equal air/ (export: rewrite)
```

The exports of `try_pointers.zig` and `try_aliases.zig` for every version are in
`../air-fresh/<version>` and `../aliases/air-fresh/<version>`. They translate body-identically to
the retained modules (`../compiler-qualification.json`, `versions`).
