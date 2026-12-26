# Std functions: translated or modelled

Which std functions air2lean translates from their Zig source and which it models by hand, per
Zig version: version qualification, caller-supplied allocators and `Io`, the allocator and thread
models, spurious wakeups and cancelation, and the ledger of hand models still to retire
("Retiring the hand models"). It starts with how golden cases of every version are enrolled.

## Side-by-side golden cases

Every example family (`examples/<family>/<family>.zig`) is a case family: its whole supported
golden stream, including older versions, is checked case by case, without selecting individual
version/host cases. `gen-integrity.py` derives one additional exact retranslation rule per
golden case.
The existing AIR overlay composer and translator emit each case with a distinct
`--namespace`, unchanged source prefix and its own full profile, ABI types, encoder
and constants. No source wrapper or proof import is inserted into a Gen module.
The current public module and declarations remain unchanged.
Namespaced cases require a complete, consistent schema-12 profile of the actual
Zig version; a mixed-profile input fails instead of being downgraded to legacy AIR.

Case outputs are `Proofs/<Family>/Gen/V<version>/H_<host-UTF8-hex>/Gen.lean`;
the host encoding is injective. The generated `Proofs/<Family>/Cases.lean` imports
every expected case unconditionally. The full build and `check.sh` check all
cases and build their modules even when the native example/version/host selection
is different. Existing `check`, `write`, `attest` and `certify` use the same Case
rules; the ordinary regeneration `gen` step creates the files and import aggregate.

Coverage is golden-derived (`gen-integrity.py case-coverage`). Missing, extra, changed or
profile-mismatched modules and missing aggregate imports fail. The proofs are checked case by
case too: the theorem inventory (`scripts/theorem-inventory.py`) requires, for every listed
theorem and every golden translation other than the public one, its case theorem with the public
statement over that case's own module (`derived_case`), and checks the Open interface cases of
each module of `gen-integrity.py` `OPEN_INSTANCES` (`open_case_errors`). No proof module is
built against another translation in place of its own, and no proof is gated on a translation:
the transition and the `when_defined` gate are deleted (engine-ledger row `case-family-enrollment`,
closed). The family paragraphs below record how each family became a case family.

Basic's four existing Linux cases are 0.17.1, 0.16.0, 0.15.2 and 0.14.1. Each
version-local AIR directory retains a complete actual export with its own full
Linux profile; the shared historical AIR and public `Basic` module are unchanged.
The same Case pipeline generates all four disjoint modules and their unconditional
`Proofs.Basic.Cases` import aggregate. `Proofs.Basic.ClampCases` supplies the same
`FTotalTriple` for each case's `clampAdd`: every pair of 16-bit inputs returns their
sum saturated at 65535 while preserving any frame. The proofs use `fsym` and the
existing width-generic saturating-add rule; Full returning-input witnesses cover
every input with empty resources. Other Basic functional contracts,
profile-plus-Gen contract receipts, their wrong-version negative control and
version-gate retirement remain open.

Errors, Floats, Options, Pointers and Recursion are enrolled the same way, each with
its four Linux cases (0.17.1, 0.16.0, 0.15.2 and 0.14.1): 20 complete x86_64-linux
exports. Each of the 20 case modules differs from its family's public module only in
the namespace and the profile record, so the families' theorems stay stated and proved
once, over the public module: `scripts/check.sh` with `AIR2LEAN_CI=1` fails when a
version's fresh translation is not that module, and the theorem inventory names it as
the translation of all four versions and derives no case theorem. A case whose
translation starts to differ needs per-case instances of a generic proof in the same
change, as Sync has.

Vectors is enrolled the same way with its three Linux cases (0.17.1, 0.16.0 and 0.15.2),
under the same rule: its three case modules differ from the public module only in the
namespace and the profile record. So is Iogroup with its two Linux cases (0.17.1 and 0.16.0):
the theorems of `Proofs/Iogroup/Counter.lean` stay proved once, over the public module.

Slices and Threads are enrolled with their three Linux cases (0.17.1, 0.16.0 and 0.15.2;
complete x86_64-linux exports in `tests/golden/<version>/slices/air` and, because Threads'
AIR differs per host OS, `tests/golden/<version>/threads/air-linux`). The Threads case modules
have the public body. Slices' 0.15.2 case has its own `sentinelArr`
(`tests/golden/0.15.2/slices/Gen.lean`), so `Proofs/Slices/SepCases.lean` proves the theorems
of `Proofs/Slices/Sep.lean` over that case's module, with the same statements:
`Proofs/Slices/Reverse.lean` states the `reverse` loop's invariant and proof once over the
loop's code (`Slices.Reverse.loop`), the public translation and the case instantiate it, and
`fsym` walks each translation's own code. The theorem inventory derives the case theorems.

Floatconv is enrolled with its nine cases (0.17.1, 0.16.0 and 0.15.2 on Linux, macOS and
aarch64-linux; the Linux exports are complete x86_64-linux exports in
`tests/golden/<version>/floatconv/air-linux`). The Linux case modules have the public body;
the macOS and aarch64-linux ones differ in `f80ToF64`. Its theorems are about `toByte` and
`bits32`, and `Proofs/Floatconv/Conv.lean` states and proves them once over the code of the two
functions (`Conv.ToByte`, `Conv.Bits32`), naming no translation. `Proofs/Floatconv/Proofs.lean`
proves the two code facts for the public translation and `Proofs/Floatconv/ConvCases.lean` for
each of the six cases with their own translation.

Variants is enrolled with its four Linux cases (0.17.1, 0.16.0, 0.15.2 and 0.14.1; complete
x86_64-linux exports in `tests/golden/<version>/variants/air-linux`). The 0.14.1 case has its
own `scale` (`tests/golden/0.14.1/variants/Gen.lean`: the payload fields of `rect` are written
before the retag). The theorems of `Proofs/Variants/Proofs.lean` name no definition over the
module's generated types: `next`, `codeOf`, `severity`, `area`, `scale` (`area` and `scale` one
per field of `Shape`, over the payload as `BitVec`s) and the loops `advance` and `totalArea`
(the item's area and definedness spelled as a `match` on `Shape`'s constructors) are
`FTotalTriple`s walked by `fsym`, and the rest evaluate a function on each value. So
`Proofs/Variants/ProofsCases.lean` states them again with the same text over the 0.14.1 case
module (its block is the public case instance block, `VERBATIM_INSTANCES`), and `fsym` walks that
case's own functions. The `@[fsym_inv]` invariants of the loops name a translation's own loop
bodies, so each case states them in its namespace outside the block (ledger #pure-loop-invgen).

Floatops is enrolled with twelve cases: 0.14.1, 0.15.2, 0.16.0 and 0.17.1 on macOS, x86_64-linux
(complete baseline-CPU exports in `tests/golden/<version>/floatops/air-linux`) and aarch64-linux.
The other eleven case translations differ from the public one (0.16.0, x86_64-linux) in `op16` …
`op128` (0.14.1 and 0.15.2 also in `divExact64`). `Proofs/Floatops/Ops.lean` states the theorems once over the code of these
functions and the target and profile (`Floatops.Code`); `Proofs/Floatops/Proofs.lean` proves
`Code` for the public translation and `Proofs/Floatops/ProofsCases.lean` for each case, with its
own target, `f128` profile and `@mulAdd` profile.

Lists is enrolled with its three Linux cases (0.17.1, 0.16.0 and 0.15.2; x86_64-linux exports in
`tests/golden/<version>/lists/air`, cut to what the example reaches: `examples/lists/closure`).
The 0.15.2 and 0.17.1 case modules differ from the public module `Proofs/Lists/Gen.lean` (the
0.16.0 translation). All are open translations (`examples/lists/translate.args`): the allocator
is the class `Lists.Ext`. The Lists proofs are over `Proofs/Lists/Open.lean`, the open translation
of the functions they need; `tests/roadmap/gen-integrity` requires each of its definitions to be
the golden's of the same version, so the lists differential runs the code of the proofs. `append` and the `append` loop are stated
once over the code structure `ArrayListCode` (`Proofs/Lists/AppendCode.lean`) with instances for
the public translation and the 0.15.2, 0.16.0 and 0.17.1 Linux Open cases
(`Proofs/Lists/{Append,Policy}Cases.lean`); the other Lists proofs (Linked, Bounded, AllocNode,
Alloc, Client, Container) have case theorems over each Open case's own translation in the same
way (`Proofs/Lists/*Cases.lean`, engine-ledger row `lists-open-cases`, closed). Layout is not enrolled
(row `layout-types-case`), and Threadsync, though enrolled, has no per-case proofs yet
(row `threadsync-code-cases`).

`Proofs/Sync/MutexCases.lean` supplies mutex instances for the three enrolled Sync
profiles: 0.17.1 Linux, then 0.16.0 Linux and Darwin. Each profile's generated
state type, encoder, locals, exits and functions supply code correspondence to the
existing `IoMutexCode` interface. Its general proof establishes `MutexImpl` once;
clients use that contract's rules through `fsym`, as in `Proofs/Sync/Mutex.lean`.
The three instances have disjoint `Sync.CaseContracts` namespaces, import every
case unconditionally and retain their own ABI facts. No generated body or public
`Sync.ioMutex` symbol changes. `Proofs/Sync/CondCases.lean` supplies the condition facet
the same way: each profile's `Io.Condition` code is an `IoCondCode` instance
(`ZigLean/Sep/Std/IoCond.lean`) with that profile's mutex, whose general proof establishes
`CondImpl` once for 0.16.0's wait through `waitInner` and 0.17.1's inlined one.
`Proofs/Sync/SemCases.lean` and `Proofs/Sync/RwLockCases.lean` supply the semaphore and
reader/writer lock facets over them: `IoSemCode` (`ZigLean/Sep/Std/IoSem.lean`) proves
`SemImpl` once over any `MutexImpl` and `CondImpl`, `IoRwLockCode` proves `RwLockImpl` once over
any `MutexImpl` and `SemImpl`, and each profile instantiates both with its own mutex, condition
and semaphore. With it Sync's
version-gated proof is retired: the public `Proofs/Sync/Cond.lean` is the public
translation's instance, and `scripts/check.sh` builds a case family's proofs against its
committed public module (its other cases are their own modules with per-case instances). The
Sync clients that walk their own code (`Handoff`, `SemCounter`, the `RwLock` fixtures) are checked
against the public translation and, for the 0.17.1 case, by per-case walks with the same
statements over that case's contracts (`Proofs/Sync/{Event,Handoff,SemCounter,RwLockFixture}Cases.lean`);
the `Mailbox` model client is proved once and instantiated per translation
(`Proofs/Sync/MailboxCases.lean`). Other
families, full-profile plus Gen receipt matching, the wrong-version receipt control and
contract coverage remain open. The
generation/debug-ID evidence does not establish those later obligations or native
behavior, and a report/profile hash does not authenticate a producer invocation.

Asm is enrolled like the enroll-only families above, with its three Linux (x86_64) cases
(0.17.1, 0.16.0 and 0.15.2): its three case modules differ from the public module only in
the namespace and the profile record, so its theorems stay stated and proved once, over the
public module.

A std function that an example calls is one of these:

| Kind | How | Where |
|---|---|---|
| Translated | Its AIR is written and translated like user code, so the diff test checks it too. | its name prefix in `examples/<ex>/filter` |
| Modelled | Not translated. A call to it is a call to a Lean model. Only for the Zig versions its row lists. | `Air2Lean/StdModels.lean` (`stdModels`), `ZigLean/Mem/Alloc.lean` |
| Panic handler | A noreturn call: a `Zig.Error` constructor. | `panicErrorFor?` (`docs/generated-code.md` §Panics) |

`Check.lean` rejects a call to a function that has no AIR file and no model.

A model or panic handler matches only a function of the `std` module, and the special std
types (`mem.Allocator`, `Thread`, `Io`) only std types: the translator looks them up by a
module-qualified key ([AIR JSON §Identity](air-json.md#identity)). A user `Thread.zig` with a
`spawn` is user code (`root:Thread.spawn`), never the `Thread.spawn` model.

### Opaque std handles

An opaque type has one model, whoever declares it (`Ty.opaque`, `opaqueTy` in
`Air2Lean/Air/Op.lean`): the primitive `anyopaque`, a type of the program, and one of std, among
them the C handles `c.FILE`, `c.DIR` and the pointee of `c.pthread_t`, on every target and Zig
version. Only a single-item pointer to it is a value, an ordinary `Zig.Ptr`
([opaque pointers](../tests/roadmap/opaque-pointers/README.md)). No list of names decides it.

A hand-written model keeps its own record behind the handle that the std type shows:
`Io.Future(T).any_future: ?*Io.AnyFuture` is the record of `Zig.Future`
(`ZigLean/Conc/Future.lean`), and `Thread`'s native handle (a `pthread_t`) is the model's thread
id. Those records are model handle bytes (below), so no pointer to an opaque type can have one as
its value: a load of the field as a pointer (`f.any_future != null`, `t.impl.handle` in memory)
is `.unspecified`, and a field of the handle's value is rejected. A libc call that makes or takes
such a handle (`pthread_self`) is an extern call and needs a binding.

`std.Io` itself is such a handle in the default `--io-model std` (`Ty.io`, with the `Io.*` rows
STD-05, STD-08 and STD-09). `--io-model translated` turns every `Io.*` row off: `Io` is the std
struct, an open interface with per-slot contracts ([interfaces.md](interfaces.md#stdio); the
deletion plan of the rows is engine-ledger row `io-open-interface`).

A handle type itself (`mem.Allocator` under `--allocator-model std`, `Thread`, `Io`,
`Io.Group`, `Io.Future(T)`) is one whole value in the model, without the native fields. A field
of such a value (`a.ptr`, `io.vtable`, `g.state` of a copy, `f.result`, a literal
`Allocator{ … }`) has no translation, so the
checker rejects it (`valueFields?` in `Air2Lean/Check.lean`: only a struct, a union and a tuple
have fields as values); before, it was accepted and the generated Lean did not compile. A field's
address in memory (`&a.vtable`) is translated, and a load through it reads what the handle's
decoder gives ([model handle bytes](architecture-audit/model-handle-bytes.md)). Cases:
[opaque pointers](../tests/roadmap/opaque-pointers/README.md#fields-of-a-std-model-handle).

**Model-owned bytes.** The checker's boundary covers a typed use of a handle only; a pointer
cast, pointer arithmetic from a neighbouring field or an integer address reaches the same bytes
without naming the type. So the bytes that a hand model owns inside the program's memory are
model handle bytes (`Byte.handle`, [model handle bytes](architecture-audit/model-handle-bytes.md);
[audit 2026-11-26](architecture-audit/2026-11-26-std-model-handles.md), option E): only the
handle's own decoder reads them, and every other view is `.unspecified`, never a value.

- `Io.Group` is the handle type `Zig.IoGroup` (`Ty.ioGroup`): natively `Io.Threaded` stores its
  record in `token` and uses `state`; the model keeps the tasks in `Mem.groups`, makes
  std's accesses to both, and keeps in `token` only the task that was added last, if any
  ([table](architecture-audit/2026-12-24-cancel-scheduling-points.md#the-operations-access-the-groups-bytes)). Its only constant is `Io.Group.init`. So `g.token.load(.monotonic) != null`,
  `g.state` and `@as(*const [2]usize, @ptrCast(&g))[0]` translate and are `.unspecified`.
- `Io.Future(T)`'s `any_future` word is the handle `.future task` (`Zig.Future.taskBytes`), not
  the bytes of a pointer to the model's record, so the record's address is never a value of the
  program.
- The lock word of `Thread.Mutex.DarwinImpl` (0.14.1, 0.15.2, macOS; OSL-01) is the handle
  `.unfairLock` (`Zig.unfairHeld`) while the lock is in use (natively the owner's thread port,
  which OSL-01 does not promise), and the integer `0` while it is free. Only the lock's own
  operations read the handle; a program read of a word in use is `.unspecified`
  (`tests/roadmap/sep-full/UnfairWordCX.lean`).

Cases: `tests/roadmap/opaque-pointers/group_handles.zig`, `future_handles.zig` (check.sh).

## Version qualification

Every modelled row of `stdModels` lists the Zig versions it is qualified for, each with the
std file that defines the symbol and that file's SHA-256 at review (`StdReview`). A version
that is not listed is rejected (`<symbol> qualified Zig <versions>; no reviewed std source for
Zig <version>`), so a new Zig release (0.17 changes `Allocator.create` and grows `Io`) never
inherits a model silently. Qualifying a version means reading that version's definition
against the model and adding its hash; a review that covers only some targets says so
(`StdReview.targets`), and the others are rejected with its reason; `tests/roadmap/models/test_std_sources.py` recomputes
every hash from the std sources that are present.

| Rows | std file | Zig versions |
|---|---|---|
| `mem.Allocator.create`, `destroy`, `alloc`, `alignedAlloc`, `free`, `dupe`, `remap` | `mem/Allocator.zig` | 0.14.1, 0.15.2, 0.16.0 |
| `mem.Allocator.allocSentinel`, `realloc` | `mem/Allocator.zig` | 0.16.0 |
| `Thread.spawn`, `join` | `Thread.zig` | 0.14.1, 0.15.2, 0.16.0, 0.17.1 |
| `Thread.detach` | `Thread.zig` | 0.16.0, 0.17.1; 0.14.1, 0.15.2 only where std uses pthreads |
| OS rows `os.linux.sched_yield`, `clock_gettime`; libc `sched_yield`, `__error`, `__errno_location`, `sched_getaffinity`, `clock_gettime` | `os/linux.zig`; `c.zig` | 0.14.1, 0.15.2, 0.16.0, 0.17.1 |
| OS rows `os.linux.futex_4arg` (0.15.2 on), `os.linux.futex_wait` (0.14.1); libc `__ulock_wait2`, `__ulock_wait` | `os/linux.zig`; `c/darwin.zig` | 0.14.1, 0.15.2, 0.16.0, 0.17.1 |
| `Io.futexWait`, `futexWaitUncancelable`, `futexWake`, `Io.Group.async`, `concurrent`, `await`, `cancel` | `Io.zig` | 0.16.0 |
| `Thread.Futex.wait`, `wake` | `Thread/Futex.zig` | 0.14.1, 0.15.2 |
| `Thread.Mutex.DarwinImpl.lock`, `unlock`, `tryLock` | `Thread/Mutex.zig` | 0.14.1, 0.15.2 |

Between the reviewed versions the allocator wrappers differ only in alignment types
(`?u29` → `?Alignment`), sentinel absorption and result-type spelling; spawn and join are
unchanged. `std.Thread.spinLoopHint` is not a declaration in any reviewed version,
so its historical boundary name is now a rejected row.

## Caller-supplied allocator and Io

A parameter of type `std.mem.Allocator` or `std.Io` is an interface in Zig: the caller picks
the implementation. The translation replaces it by the one model (`Zig.Allocator`,
`Zig.Io`), so a theorem about the function is a theorem about callers that pass an allocator
or `Io` that behaves as that model. The generated code records this caller obligation: the
line before each `def` whose parameter contains an `Allocator` or an `Io` (directly, or through
a pointer, slice, optional, error union, struct, union or tuple) is

```lean
-- air2lean-premises: {"ALC-09":[0]}
def push (p0 : Zig.Allocator) (p1 : Option (Zig.Ptr)) (p2 : BitVec 32) : Zig.MemM (Except Zig.ErrName (Zig.Ptr)) := do
```

with the indices of those parameters. `scripts/premises.py` adds the premise
([ALC-09](premises.md#alc-09), [IOM-01](premises.md#iom-01)) to every theorem that reaches the
definition, in the source index and in the kernel-graph `compiled` derivation. Nothing else in
the generated code changes.

The model's outcomes do not include every real std implementation. For the allocator
examples, `tests/roadmap/model-inclusion` runs the same functions natively with
`std.heap.page_allocator`, `FixedBufferAllocator`, `ArenaAllocator` and `DebugAllocator`,
and the `Io` examples with `Io.Threaded` (multi- and single-threaded), and requires each native
result to be one of the model's outcomes over the allocation policies (or schedules; a native
hang must be a model deadlock). No known divergence of the
[models audit](architecture-audit/models.md#divergences-native-vs-model) is left; `expected.json`
would list one with reason and link. Any other native result outside the model fails the gate, and
so does a known divergence that no longer diverges. The model runs in the environment (`Zig.Env`)
that describes the implementation: `Io.Threaded` with `spawn = available`, the single-threaded one
with `fallible` (`difftest --spawn`). `global_single_threaded` has no concurrency, so its
`Group.concurrent` returns `error.ConcurrencyUnavailable` (D-IO-CONCURRENT), which no `available`
environment gives: a theorem with the hypothesis `env.spawn = .available` does not hold for that
`Io`. `expected.json` lists the rows that need `fallible` for this reason, and the gate checks that
they are exactly those that fail under `available`. The model outcomes are a subset of the
policies (no failure, with and without the harness's 1 MiB request cap, and each of the first
four attempts failing) and schedules, so an inclusion is real. `evidence.json` records each row
(example, implementation, function): runs, included, the native results, and its status.
`validate` also fails when the evidence lacks a function of the examples. The gate runs in the
`macos/0.16.0` CI row and, as every such step, in the full build on a Mac.

```sh
bash tests/roadmap/model-inclusion/check.sh      # builds the difftest, writes evidence.json
python3 -B tests/roadmap/model-inclusion/inclusion.py validate   # preflight and CI: no toolchain
```

## `examples/<ex>/filter`

One name prefix per line. `scripts/check.sh` writes the AIR of every function whose name starts with `<ex>.` or with one of these prefixes (`ZIG_AIR_JSON_FILTER`, a comma list). A prefix names the instance: `array_list.Aligned(u32,null).` translates the `ArrayListUnmanaged(u32)` methods, and not the instances that std's own debug code uses. `examples/<ex>/filter-<version>` adds prefixes for one Zig version only: 0.17.1's `ArrayListUnmanaged` calls `debug.SafetyLock` (its new `pointer_stability` field), which 0.16.0's std debug code also has but the 0.16.0 translation does not call.

`examples/<ex>/closure`, if present, narrows that export: one root per line (a function name, or a name prefix ending in `*`), and only the functions the roots reach stay in it, without the error table, whose numbers differ by host (a program that needs it is then rejected; `keep_example_closure` in `scripts/fixture-exports.py`; `check.sh`, `run-translations.py` and the fixture exports all use it). `examples/lists/closure` names the example's own functions, so the open translation does not carry std functions that match a prefix but that no example function calls.

## Allocator model

This section is `--allocator-model std`, which has to be asked for and will be deleted. In the
default, `translated`, the allocator rows below are inactive: `mem.Allocator` and the allocators are
translated from their AIR down to `posix.mmap`/`munmap`/`mremap`
([allocator-model.md](allocator-model.md)).

`std.mem.Allocator` is `Zig.Allocator` (a structure without fields; 16 bytes in memory). The model is one allocator, with its state in `Zig.Mem`. Its state has no race footprint: in concurrent code the allocator is assumed thread-safe (premise [ALC-10](premises.md#alc-10), carried by every concurrent theorem); a non-thread-safe allocator shared by unordered threads is outside the model.

| Rule | |
|---|---|
| Blocks | Each allocation is a new block of kind `.heap`, with undefined bytes. |
| Failure | Allocation number `Mem.failAt` (from 0, counted in `Mem.allocs`), indices in `Mem.allocPolicy.failures`, requests above `Mem.allocPolicy.maxBytes`, requests the oracle `Mem.allocPolicy.fails` (attempt index, bytes) rejects, and requests that would exceed the live-heap `Mem.allocPolicy.budget` fail. The default has no failures and no fixed cap (`Zig.unboundedAllocBytes`); the differential harness selects the legacy 1 MiB cap (`AllocPolicy.harness`, `Zig.maxAllocBytes`) explicitly. The function returns `error.OutOfMemory`. An allocation of 0 bytes is no allocation: its pointer has no block (`Zig.zeroAllocPtr`). |
| `remap` | Fails for nonzero-size items and changes nothing (premise [ALC-03](premises.md#alc-03)). The selectable byte-remap policies are deleted ([allocator-model.md](allocator-model.md), removal plan, step 4): a remap that grows in place, moves or shrinks comes from an allocator's translated code. Length 0 frees the slice; nonempty zero-size items can change length without allocating. `resize` is outside the recognized allocator boundary. |
| Free | For a nonzero byte count, the pointer must be the start of a live `.heap` block and the length must cover the entire block. Anything else (a double free, a free of a global or of a stack block) throws `.illegal`. `free` records the std slice poison write before freeing, including sentinel bytes, so it races with an unjoined concurrent read. `destroy` uses raw free without that poison write. Zero-byte frees do nothing. |

| Zig (`mem.Allocator.<fn>__anon_<n>`) | Lean |
|---|---|
| `create(T)` | `Zig.Allocator.create a size align` |
| `destroy(p)` | `Zig.Allocator.destroy a size p` |
| `alloc(T, n)`, `alignedAlloc(T, a, n)` | `Zig.Allocator.alloc a size align n` |
| `allocSentinel(u8, n, s)` (0.16.0 and 0.17.1) | `Zig.Allocator.allocSentinel a n s`; explicit exported `sentinel_byte` required |
| `free(s)` | `Zig.Allocator.free a size s`; `Zig.Allocator.freeSentinel a size s` for a `[:s]T` (`len + 1` items, the sentinel too) |
| `dupe(T, s)` | `Zig.Allocator.dupe a size align srcAlign s` |
| `remap(s, n)` | `Zig.Allocator.remap a size s n` |
| `realloc(s, n)` (0.16.0 only) | `Zig.Allocator.realloc a s n`; alignment-1 nonsentinel `[]u8` only |

`size` and `align` come from the call's result or argument type. `dupeZ` (and in 0.16.0 `dupeSentinel`, which it calls) is translated from its AIR (`examples/lists/filter`): it calls `alloc`. `allocSentinel(u8, n, s)` is admitted on Zig 0.16.0 and 0.17.1 when its result is a mutable byte sentinel slice with alignment 1, no packed-pointer host/offset metadata, and an explicit `sentinel_byte` in 0..255. Normalized API callers receive the same guards. The 0.16.0 and 0.17.1 exporters write that comptime value from the result pointer type as decimal text; older exports without it are rejected. It allocates `n + 1` bytes, stores `s` at checked offset `n`, and returns length `n`. The payload remains undefined and owned. Even `n = 0` allocates one byte and consumes an allocation-policy decision. ReleaseSafe `usize` addition overflow panics before allocation, matching `allocWithOptionsRetAddr`; ordinary cap/trace failures return `OutOfMemory`. Wider element types and other compiler versions remain rejected. [Byte sentinel scope and gate](../tests/roadmap/byte-sentinel/README.md) records the passed bounded kernel, fresh-source, 13-row native and overflow qualification (whose model side is the translated `TestAllocator`, not this model), together with the passed ordinary slices/lists generated-source checks and remaining parent-composition/full CI checks. `realloc(s, n)` is admitted on Zig 0.16.0 for alignment-1 nonsentinel byte slices: it allocates `n` bytes, copies the retained prefix representation, poisons and frees the old block; failure leaves `s` unchanged. Zig 0.16.0 rejects `realloc` of a sentinel slice at compile time, so a `[:s]u8` client reallocates its absorbed `len + 1`-byte buffer and stores the sentinel at the new length in its own code (`tests/roadmap/sentinel-realloc/source.zig`); a sentinel-typed realloc call is rejected. The raw vtable calls (`rawAlloc`, `rawResize`, `rawRemap`, `rawFree`) are `inline` and remain unrecognized in this mode, and the model has no raw interface (the hand-written `vtableAlloc` … and premise ALC-06 are deleted); under `--allocator-model translated` they are vtable calls whose contract is `FAllocSpec`. The sentinel invariant of the absorbed-buffer pattern is proved for every allocator over the translated wrappers (`Interfaces.SentinelSpec`, [alloc-spec.md](alloc-spec.md#retired-claims)). [Sentinel reallocation scope and gate](../tests/roadmap/sentinel-realloc/README.md). Every other function of `std.mem.Allocator` is outside the subset. A `remap` of a slice with a sentinel is outside the subset.

The name of a generic instance has a number that differs between compiles (`mem.Allocator.dupeZ__anon_16959`). The translator names an instance by its content-addressed `instance_key` ([AIR JSON §Instances](air-json.md#instances)), so the Lean name is `mem_Allocator_dupeZ__anon_ad013b83a643` in every program, version and host; an instance without a key (a legacy export) gets a stable number by first use (`Air2Lean/Air/Anon.lean`, `mem_Allocator_dupeZ__anon_1`). A std model matches the generic name, whatever the suffix. A golden file of an instance is named `<name>__anon_N.json`.

`Mem.allocPolicy` is an explicit environment parameter: `maxBytes` bounds each request,
not total live bytes, and `failures` lists zero-based attempted nonzero allocations that
fail. An attempt advances `allocs` even when its size exceeds the cap. Duplicate failure
indices have no extra effect; indices beyond a finite run are unused. Every finite prefix
of an arbitrary failure trace can be selected, including several or all attempts failing.
Zero-byte allocation does not consume a decision. The model's default fresh-address policy
(address reuse is a separate opt-in parameter, [address-reuse.md](address-reuse.md)),
allocator identity, and the failure-only remap are unchanged. Raising this cap
does not establish that native malloc has resources or the same address behavior.

`rawAlloc_run`, `create_run` and separation triples quantify over arbitrary `Mem`, including
every policy. The finite-policy client theorems `releaseAttempt_run`/`releaseAttempts_run` are
retired with the legacy logic; their replacements quantify over every allocator that meets
`FAllocSpec` ([allocation-policy.md](allocation-policy.md), [alloc-spec.md](alloc-spec.md#retired-claims)).
[The policy report](allocation-policy-report.json) records the selected local profile and
remaining qualification/review gates.

The diff test runs each function with `TestAllocator` (`tests/diff/lists/test_allocator.zig`) on both sides: natively compiled, in the model translated ([allocation-policy.md](allocation-policy.md#native-differential)), so not over this model. It is not a std allocator; see [Caller-supplied allocator and Io](#caller-supplied-allocator-and-io) for the real-allocator check. Its first argument is the allocation that fails (legacy null/index), or
`{"fail_at": null, "failures": [0, 2], "max_bytes": 2097152}`, with an optional failure
oracle over (attempt, bytes) and a live-byte budget (`oracle`, `budget`;
[allocation-policy.md](allocation-policy.md#native-differential)). Missing object fields
use legacy defaults. Policy integers in the test transport are nonnegative signed-64-bit
JSON integers. The exact input policy is
part of the differential evidence; each result line has the number of live allocations after the call (`docs/generated-code.md` §Protocol).

The model has no successful `remap`, `resize` or in-place `realloc`. Growth in place, a moved
block and the failure that keeps the old block are proved from allocator code under
`--allocator-model translated` ([alloc-spec.md](alloc-spec.md#retired-claims), the `Sep/Remap`
row).

## Thread model

`std.Thread.spawn`/`.join` are modelled, like the allocator. A function that reaches a sync op (an atomic op, `Thread.spawn`, `Thread.join`), or that has a step on shared state and is reached by concurrent code, is a concurrent function: it returns `Zig.ConcM Tgt α` (`ZigLean/Conc/`, `docs/generated-code.md` §Atomics and threads). Its run is a tree: it ends with a result, or it stops at a sync op and goes on from the scheduler's response. The scheduler (`Zig.Sched.run env dispatch fuel o main m0`, `ZigLean/Conc/Sched.lean`) runs all threads; they take turns only at sync ops. The environment `env : Zig.Env` is an explicit argument of every run and every concurrent theorem, with no default: `env.spawn` says whether thread assignment can fail (`available`, or `fallible`: `Thread.spawn` returns a declared error, `Group.concurrent` returns `ConcurrencyUnavailable`, and `Group.async` runs the task in the caller, within the per-caller budget `Mem.spawnLimit`), and `env.io` says which `Io` runs `Group.async` (`threaded cpus`: `Io.Threaded` with `async_limit = cpus - 1`; `any`: any implementation). A proof states the environments it covers (`Proto.spawnFails`, `run_sound`'s hypothesis). Plain code between two sync ops runs without a stop: a data race there is `.illegal`, so its order cannot change a result. An allocation, a free, a page mapping and a device event also depend on what other threads do, and no race check covers them: a concurrent function runs each after a stop (`Zig.callSharedC`, [audit](architecture-audit/2026-12-24-shared-state-scheduling-points.md)). Audited `std.atomic.spinLoopHint` instructions and the `sched_yield` under the translated `Thread.yield` (OSY-01) are scheduler opportunities with no fairness or progress guarantee (`docs/progress-hints.md`). `Thread.detach` is modelled (below, §Detached threads and join handles). `Io.futexWaitTimeout` is outside the subset and rejected at translation time (`Air2Lean/StdModels.lean`'s `stdModels`), with the reason in the error message.

| Rule | |
|---|---|
| Schedule | At each turn the oracle `o` picks one of the threads that can go on (`o i` modulo the number of options, so every `o` is a schedule). A partial-correctness spec constrains each completed result for every `o` and every `fuel`; a safety proof additionally excludes errors. Neither establishes termination or fairness. Out of fuel is `none`, as a loop that does not end. |
| `spawn(config, f, args)` | A sync op: a new thread with the target `Tgt.f args` (the program's spawn-target type, `docs/generated-code.md`), forked from the caller. It starts at its first turn with `dispatch`. In an `available` environment assignment succeeds; a `fallible` environment returns any declared spawn error (`Env.spawn`). The opt-in translation `--spawn-policy fallible` adds an explicit oracle over the declared spawn errors, honours the per-caller thread budget `Mem.spawnLimit`, and accepts only audited stack requests with a null allocator ([scope](spawn-failure.md)). `args` (the `.{...}` tuple) may have zero or multiple fields; every field is copied into the target in source order. The number and types must match the worker runtime parameters (`Check.lean`). |
| `join(handle)` | Two steps. The call consumes the handle at once, without a stop (`Thread.claim`): the spawn must have happened before, and nobody may have joined, detached or started to join the thread; a self-join is `.illegal`. Then the sync op waits: it can go on only when the thread ended, and it takes the join edge. A join that closes a circle of waiting joins is `.illegal`. When `main` ends, a handle that nobody consumed is `.illegal`, unless a detached thread still runs (`Sched.State.leaks`). |
| `detach(handle)` | Every version; on 0.15.2 and 0.14.1 only macOS and Linux with libc (STD-03). No stop (`Zig.detachC`). The owner gives up the handle: the thread runs on, and no join of it is owed or allowed; a later join or detach throws `.illegal`. No happens-before edge. |
| Atomic op | A `pick` of the oracle (another thread can run first; the choice below), then the op in `MemM`. |
| RC11 approximation | An atomic location (`Zig.ALoc`) keeps its writes (`Zig.Msg`) in modification order; the block's bytes are the last one's. A read reads any message that is not older than one that happened before it (its clock is `≤` the reader's) or that the thread read or wrote before (`Mem.seen`); option 0 is the newest. A write goes to any place after those messages, not between an RMW and the message it read; option 0 is the end. An RMW, and a successful `cmpxchg`, reads a message with no RMW after it yet and goes right after it. A plain write to an atomic location becomes a message at the next atomic op. The limits below describe additional outcomes the approximation admits. |
| Happens-before | A vector clock per thread (`Zig.VClock`). `spawn` bumps the parent's clock and gives the child a copy; `join` merges the joined thread's clock into the caller's. An acquire read (`acquire`, `acq_rel`, `seq_cst`) adopts the message's release clock (`Msg.relClock`): the writer's clock for a release write, joined along the RMWs after it (the release sequence), empty for a relaxed write. Two accesses are concurrent when neither clock is `≤` the other. |
| Footprint | Every access (`Mem.footprint`) is a byte range, a kind (plain read/write, atomic read/write) and the clock at that time. A failed `cmpxchg` records only an atomic read; a successful one records the read and write, while remaining one scheduler operation. |
| Race check | Two concurrent accesses to the same bytes, at least one a write and at least one plain (not atomic), is a data race: `.illegal`. Two atomic accesses never race: the schedule orders them. While only the main thread can run (`Mem.solo`: it is current and every spawned thread is joined; a detached or exited `released` thread does not count, [audit note](architecture-audit/2026-12-08-detached-solo-race.md)), no recorded access is concurrent with a new one, so `raceCheck` skips the scan of the footprint (MM-14, `docs/architecture-audit/memory-model.md`). Outcomes are unchanged (`raceCheck_eq_raceAt` for single-thread memories; the concurrent proofs and runtime gates check the rest); a single-thread run is linear instead of quadratic in its accesses. The footprint itself still grows with every access, and freed blocks stay in `Mem.blocks` (block ids are array indices). |

`ConcM.tryCatch` handles errors in a thread's computation. Across a sync boundary, its handler resumes from the shared memory returned by the scheduler, preserving other threads' intervening writes. Errors raised by the scheduler itself during spawn, join, wait, wake or the thread-end check terminate the run before the continuation and bypass that handler.

The orderings: `monotonic` is relaxed; `unordered` (loads and stores only, as in Zig) neither uses nor changes the thread's own view of the location and never synchronizes, so it has no read-read coherence (ORD-08, `ZigLean/Mem/Unordered.lean`). `seq_cst` is `acq_rel` with an SC order (ORD-07, [research/C10.md](research/C10.md#the-sc-order-2026-12-22)): the scheduler's order of the `seq_cst` operations, for the threads that depend on others only by edges which that order respects. A `seq_cst` read of such a thread does not miss an earlier `seq_cst` write, and its `seq_cst` store goes after one. A thread that reads another's message with a weaker order, or learns something from the kernel, the host, a device, a clock or a reused address, leaves the SC order for good (`Mem.scOff`), and `seq_cst` is `acq_rel` for it. On the litmus tests of `tests/roadmap/sc-order` no RC11 outcome is lost, and one test has an outcome more. `cmpxchg_weak` adds matching-value read-only failure choices; `cmpxchg_strong` retains success on a matching selected value. Failure uses the failure order, creates no message or RMW write, and may repeat forever. See `docs/weak-cas.md` for the qualified scope. **Mixed-size policy**: an atomic location is one `(block, offset, size)`; an atomic access that overlaps it with another offset or size retires it and starts a new location with the block's bytes when every access to the bytes they share happened before (memory reused for another object; LLVM's model is per byte, MM-21), and throws `.unspecified` before it reads or writes a message when one is concurrent (racing mixed-size atomics have no meaning in LLVM); plain accesses of any size are unaffected (`docs/weak-cas.md`).

**Memory-model adequacy** (premise [ORD-06](premises.md#ord-06), carried by every theorem that reaches the scheduler or the atomics model): the compiled program's behaviours on the target are among the model's outcomes. The argument per target (DRF-SC for plain accesses, the RC11 mappings to x86-TSO and ARMv8 for atomics) and its evidence are the `memory_model` record of `assurance/premises.json` ([research/C12.md](research/C12.md)); `scripts/premises.py` and `scripts/claims.py` fail a concurrency claim that omits it, and one about a translation whose recorded target has no entry in that record (s390x-linux, mips64-linux, wasm32).

**Trusted assumption** (premise [ORD-02](premises.md#ord-02), carried by every theorem with atomics): the compiled code has no load buffering, as RC11 requires (the model has no promises). LLVM does not promise this for relaxed atomics; no example depends on it. The translator rejects the load-buffering shape it can see: a read without acquire (a load, an RMW, a `cmpxchg`), then a store, RMW or `cmpxchg` without release to another address (field and element pointers compared by base and index) on a straight-line path (no acquire-release or sequentially consistent RMW, call or branch between; an acquire or a release alone does not order them, and a `seq_cst` load or store is only one of them; an inlined block is straight-line), unless `--assume-no-lb` assumes ORD-02 (`checkLoadBuffering`, `Air2Lean/Check.lean`; also `scripts/translate.sh --assume-no-lb`). The check is not complete (a call or a branch ends it), so ORD-02 stays a premise. An atomic op's pointee is an integer, an enum, a `bool` or a packed struct (`Io.Condition`'s state): such an op is the integer op on its bits (`Zig.Packed`; `Zig.atomicLoadAs`, `atomicStoreAs`, `atomicRmwAs`, `cmpxchgAs`), and a loaded tag value without a name of an exhaustive enum is `.illegal`. A single or many pointer pointee (`*T`, `[*]T`, `?*T`; C09, [pointer-atomics.md](pointer-atomics.md)) is a pointer op (`Zig.atomicLoadPtrAt`, `atomicStorePtrAt`, `atomicXchgPtrAt`, `cmpxchgPtrAt`, `cmpxchgWeakPtrAt`): its messages hold the pointer's bytes, which keep its block, and `cmpxchg` compares identities (block and offset); a different pointer at the same address is `.unspecified`, never a success. Only `.Xchg` is an RMW on a pointer. A `usize` from `@intFromPtr` stays an integer atomic. Float atomics, slice, C and allowzero pointer pointees are rejected, each with its reason. A `cmpxchg` (strong or weak) or an RMW `.Max`/`.Min` on an integer representation with padding bits (bit width other than `8 * @sizeOf`: `u24`, `u31`, `i40`, `enum(u24)`, a packed struct backed by `u40`) is rejected (`PADDED_ATOMIC`): Zig lowers it to an op on the whole ABI cell (`cmpxchg ptr, i64` for `u40`, on x86_64 and aarch64), so padding bits that a plain `iN` store left untouched, an RMW carry or a sign extension made nonzero make it fail (or keep the old value) natively where the model, whose padding is undefined, compares only the value bits. A signed `.Max`/`.Min` is wrong natively even when the padding is zero: LLVM gets the sign-extended operand but the cell's raw bytes, so a negative cell orders as a large unsigned value (a negative `i24`/`i40` cell and a positive operand: `.Max` keeps the negative cell, `.Min` takes the operand), where the model, correctly, compares signed value bits. Zig 0.17.1 passes a probe that fills its cells with plain stores only because those stores now write the whole ABI cell, sign-extended; a cell whose padding is zero (bytes written otherwise) or an RMW `.Add` carry into the padding still breaks `cmpxchg` and `.Max`/`.Min` there. Probe evidence and the upstream bug draft: [upstream/padded-rmw-minmax.md](upstream/padded-rmw-minmax.md). Loads, stores, `.Xchg` and the arithmetic/bitwise RMWs mask or only write the padding, and stay supported. A 16-byte `cmpxchg` for an aarch64 CPU with `outline_atomics` and without `lse` is rejected too (`OUTLINE_ATOMIC`, [diagnostics.md](diagnostics.md)).

**Futex and `std.Io` (0.16.0).** `std.Io` is the model's `Zig.Io` (its `userdata` and `vtable` are not translated). The std sync primitives `Io.Mutex`, `Io.Condition`, `Io.Event`, `Io.Semaphore` (a mutex and a condition) and `Io.RwLock` (atomics on a `usize`, a mutex and a semaphore) are translated from their std code (`examples/<ex>/filter`); the futex under them is the model: `Io.futexWait`, `Io.futexWaitUncancelable` and `Io.futexWake` are sync ops (`Zig.futexWaitC`, `futexWaitCancelableC`, `futexWakeC`, `ZigLean/Conc/Call.lean`). A wait whose `u32` at the address is the expected value waits until a wake at the address; else it goes on. The kernel's compare is an atomic read of the word (`recordAccess … .atomicRead` in `Thread.futexWait`): a plain write that races with it is `.illegal`. A wake of up to `n` waiters wakes the ones that the scheduler's oracle picks (`Thread.wakeSet`, `Sched.State.chooseWake`): neither Linux nor darwin promises an order. The futex queue is in `Mem` (`Mem.waiters`, `Mem.woken`; `Thread.futexWait`, `Thread.futexWake`), as the thread table is. A wake gives no happens-before edge (the std code reads the value again with an acquire). A wait that would sleep may instead return spuriously (§Spurious wakeups and cancelation); `Io.futexWait` is also a cancelation point. `Io.futexWaitTimeout` is outside the model (it has no clock). If no thread can go on and one has not ended, the run is `Zig.Error.deadlock`. The example `sync` runs on 0.16.0 only (`examples/sync/zig-versions`).

The restricted `rwLockSnapshotPair` client holds one shared acquisition across two counter loads, releases and joins the writer before reclamation ([contract scope](rwlock-contracts.md)). Its all-fuel/all-oracle result and strict-safety theorems (`snapshotPair_spec`, `snapshotPair_safe`) are in `Proofs/Sync/RwLockFixture.lean`, over the contract `RwLockImpl`; three compiled finite regressions passed for successful completion, sentinel preservation and missing-join rejection. The local Zig 0.16.0 Linux AIR/golden and translation checks passed. Native/model differential checks matched all 20 snapshot inputs and all 100 Sync inputs, with `fail_match=0`, `unspecified=0`, `capped=0` and `mismatch=0`. These bounded observations do not establish compiler correctness, general source/model correspondence, fairness or termination. The complete targeted Zig 0.16.0 Linux Sync pipeline passed, including the fresh golden/translation and native/model checks and the retained feature-prefix whole `Proofs` umbrella build. Validation of the current Outcome/public composition and final CI remains pending.

**`Io.Group` (0.16.0).** A task of a group that gets its own thread is a thread of the model (example `iogroup`), which the group records (`Mem.groups`, by the group's address); `Group.await` joins each task of the group in the order of its spawn (`Zig.groupAwaitC`). `Group.async(g, io, f, args)` promises no thread: std says the task is "not guaranteed to run until `await` or `cancel`", and `Io.Threaded` runs it in the caller once `async_limit` (default CPU count − 1) tasks are busy, always under `single_threaded`, and on allocation or `Thread.spawn` failure. So the environment picks `Group.async`'s execution (`Zig.groupAsyncWithPolicyC`, `SyncOp.asyncChoice`, `Zig.asyncOptions`) among three: under `env.io = any` all three, under `threaded cpus` a thread always and the caller once `cpus - 1` tasks may be busy (the model counts every thread but `main`, joined or not, an upper bound: `Mem.busyBound`), never deferred. The three executions are a new thread (`Zig.groupAsyncC`), the caller at once (eager; the task's captured call in the caller's `ConcM`), and deferred until the group's `await`/`cancel` (`Zig.groupDeferC`: a thread that waits at its `gate` while the group records it, `SyncOp.spawnGated`, `Mem.isGated`; its clock is the spawner's at `async`, so the model omits the edge from the awaiter, which only adds outcomes). A proof must cover every execution; a caller that waits for its task before `await` deadlocks under eager or deferred execution, as natively. The environment's choice stands for `Io.Threaded`'s own decision; a translation of `Io.Threaded` from its AIR, with only the OS primitives trusted, can replace it later. In an `available` environment `Group.concurrent` assignment succeeds; in a `fallible` one it can return `ConcurrencyUnavailable`, and a failed thread assignment of `async` runs the task in the caller ([scope and proof rules](spawn-failure.md)). `Group.cancel` requests cancelation of each task and joins it (§Spurious wakeups and cancelation). A task's args tuple supports the same zero and multiple fields as `Thread.spawn`. Any thread may await or cancel a group once the spawn of each of its tasks happened before (§Join right of a thread handle). A group has at most one awaiter: from the take of the tasks to the end of an `await` or a `cancel`, another one and a new task are `.illegal` (`Thread.groupTake`, `groupAdd`, `groupDone`). std asserts the first; for the second the model is stricter, as std allows a new task while another one still runs ([cases](architecture-audit/2026-12-24-cancel-scheduling-points.md#the-group-has-one-awaiter)). The operations access the group's 16 bytes as std does, so two uses of a group by two threads need a happens-before edge, unless both only add tasks or find no task. A task leaves its group at its end (`Zig.ConcM.groupTask`), whether or not anybody awaits it. Each operation reads the token: a group that is no group value (`undefined`, integers) is `.unspecified`, and one whose token does not fit its tasks (a copy of a group with tasks, or a group that was reset while it had some) is `.illegal` ([cases](architecture-audit/2026-12-24-cancel-scheduling-points.md#the-value-of-the-group)). Group support is not general async support: `Io.async`, `Future(T).await`/`.cancel` and `Io.checkCancel` are a separate 0.16.0/0.17.1 model with their own rejections ([futures.md](futures.md)).

**Shared reads and join-before-free.** `ZigLean/Conc/Share.lean` is a reusable contract over the footprint and clocks above. It adds no semantics. A region `R` is read-shared (`ReadShared`) when each access in it is a read that happened before some thread (a read share), or happened before every thread. Any number of threads can then read it without a race (`ReadShared.noRace_read`, `ReadShared.read`). A spawn hands the child a share (`ReadShared.fork`). After every reader is joined, its share is back, and the joiner owns the region alone (`ReadShared.reclaim`, `RegionOwned`). Only with that ownership does `std`'s poisoning `free` pass the race check (`RegionOwned.noRace`). With a read share outstanding, the poison write races and the free throws `.illegal` (`outstanding_races`, `poisonFree_outstanding`). A read after the free is a use after free (`access_freed`). Every `free` (a frame exit, `rawFree`) is a write of all the block's bytes for the race check (`Mem.freeRaces`): it throws `.illegal` if an access by another thread to the block did not happen before it (by the access's clock, by its thread's clock, or because the thread is a joined child of the freeing thread), in every schedule, also when an unordered (relaxed) handshake keeps the access before the free. The check records nothing; a later access to the dead block is `.illegal`. A proof of a free shows that it races with nothing (`free_noErr`; after the joins `Mem.ClocksLe`, `freeRaces_of_joined`). The client `groupCounter` (`Proofs/Iogroup/Counter.lean`) uses the contract for `io`, which its three tasks read-share. `groupCounter_safe` excludes races and use after free under every schedule. `groupCounter_reclaim` shows that `main` frees the block only with every task joined and every access to `io` before its clock. Kernel two-reader free checks and runtime early-free mutations of the generated client are in `tests/roadmap/shared-reclamation/Runtime.lean`. No fractional permissions, epoch/RCU, hazard-pointer or general reclamation scheme is claimed.

**Detached threads and join handles (C07).** `Thread.detach` consumes the handle (`Zig.Thread.detach`, `ZigLean/Mem/Thread.lean`): `std` makes any later use of it undefined ("Once called, this consumes the Thread object"), so a join or a second detach throws `.illegal`. The detached thread keeps running independently of its parent: the parent may end, and its frame's stack blocks die (`free` at the frame's exit), while the thread runs. Every access to a dead block, by any thread, throws `.illegal` (`frame_exit_kills`, `ZigLean/Conc/Detach.lean`), so a detached thread cannot read or write stack data that is gone; a proof grants a detached thread only values or regions that it owns and frees itself (`Proofs/Models/Detach/Worker.lean`). After `main`'s end the detached threads that still run take any number of turns until the process exits (`Sched.tail`, premise THR-10), so an access that one makes only after that point is found too (`freed_at_end_illegal`). The end of a block (a frame exit, `free`) is a write of all its bytes for the race check (audit #3), and a detach gives no join edge (`ThreadRec.released`), so a detached thread's access to its creator's stack data that the frame exit does not happen after is `.illegal` too (`stack_read_before_exit`). The right to join or detach belongs to the handle, not to a thread: any thread that the spawn happened before may use it, once (next section). So a translated thread that receives a handle as a spawn argument or loads it from a global joins it as native code does (`tests/roadmap/detached-threads/handles.zig`). A strict-safety proof orders its joins by a protocol rank (`Proto.rank`, default the thread id), so a later thread can join an earlier one (`Proofs/Models/Detach/Transfer.lean`). Run-level witnesses are in `tests/roadmap/detached-threads/`. The versions and targets that `Thread.detach` is qualified for are in the next section.

**`std.Thread` sync primitives (0.15.2).** `Thread.Mutex`, `Thread.Condition`, `Thread.ResetEvent` and `Thread.WaitGroup` are translated from their std code (example `threadsync`, 0.15.2 only). The OS boundary under them is the model:

- `Thread.Futex.wait` and `wake` are translated. The wait is `LinuxImpl.wait` over `futex_4arg` (it pushes its 16-byte `timespec` on the stack also without a timeout) or `DarwinImpl.wait` over `__ulock_wait2` (OSF-01); the wake is `LinuxImpl.wake` over `futex_3arg` or `DarwinImpl.wake`, a loop of `__ulock_wake` that repeats on `EINTR` (OSF-02). `LinuxWaitCode`/`DarwinWaitCode` (one `FutexWaitCode`) and `LinuxWakeCode`/`DarwinWakeCode` (`ZigLean/Sep/Std/ThreadFutex.lean`) reduce them to the OS wait and wake once, at each program's instance (`Proofs/Threadsync/Futex.lean`); the caller's steps on its own stack part are `FLock.PartStep`s (`Fits.wp_liftPartLive`). `Io.futexWait` (0.16.0, 0.17.1) is still the futex sync op (STD-05).
- `Thread.Mutex` is other std code on each OS, so its translation differs by OS (`tests/golden/0.15.2/threadsync/Gen-darwin.lean`; `docs/generated-code.md`). On Linux it is `FutexImpl` (atomics and `Thread.Futex`). On macOS it is `DarwinImpl`, one C call of `os_unfair_lock_lock`/`unlock`/`trylock` each; the exporter does not name an `extern` function, so `Thread.Mutex.DarwinImpl.lock`/`unlock`/`tryLock` are the stop points. Their model is the lock's contract, premise OSL-01, built from the model's ops (`Zig.osUnfairLockC`, `ZigLean/Conc/Call.lean`; `ZigLean/Mem/Thread.lean` §`os_unfair_lock`): the word holds the opaque handle bytes `unfairHeld` while the lock is in use and `0` while it is free; the lock is an acquire RMW `0` → `unfairHeld`, and a thread that finds the lock in use checks recursion (the holder locking again is `.illegal`) and sleeps at the word (`SyncOp.unfairWait`); the unlock checks the owner, then is a release RMW `unfairHeld` → `0` (as the C function is a release `cmpxchg` of the owner to 0) and a wake. The owner check (`Thread.mutexOwnerCheck`, below) is `.illegal` for an unlock by another thread, a double unlock or an unlock of a never-locked lock, which the C library answers by terminating the process. `ZigLean/Sep/Std/ThreadMutex.lean` (`DarwinMutexCode`) proves the mutex contract from this model, and `Proofs/Threadsync/MutexCases.lean` instantiates it (`docs/proofs.md`).
- **Mutex owner check.** An unlock of `Thread.Mutex` runs `Thread.mutexOwnerCheck` first: `.illegal` unless the unlocking thread made the most recent successful acquire of the mutex word. The holder is ghost state derived from the word's modification order (`ALoc.holder`): the writer (`Msg.writer`) of the first write that is not 0 after the newest write of 0. A waiter's write over a held word (`FutexImpl`'s `xchg` of the contended value) keeps the holder, so a contended mutex still unlocks; an unlock (a write of 0) clears it. The check runs before `os_unfair_lock_unlock` (above) and, put there by the translator (`Air2Lean.ownerCheckedUnlocks`: `Zig.mutexOwnerCheck p0`), at the start of the translated `Thread.Mutex.FutexImpl.unlock` (0.14.1, 0.15.2): std makes an unlock from another thread undefined behavior (its doc comment; the Debug `DebugImpl` asserts it with `Thread.getCurrentId`, ReleaseSafe does not check it). `Io.Mutex` (0.16.0, 0.17.1) gets no check: it names no owner and its doc states no such rule, so an unlock of a held `Io.Mutex` by another thread is legal and the model runs it as std does; an unlock of an unlocked `Io.Mutex` reaches std's `unreachable` (`Zig.Error.unreachable`). The proofs of the holder's unlock of `Thread.Mutex` discharge the check from the lock's invariant (`FLock.Inv`, `w.ownerCheck`; `Proofs/Threadsync/ThreadMutex.lean`); `tests/review/MutexOwner.lean` runs the translated code.
- `Thread.Futex.Deadline` is translated (`Thread.Condition` and `ResetEvent` wait through it), and so are its clock (`time.Timer`, `time.Instant`, down to `clock_gettime`, OSK-01) and its timed wait (`Thread.Futex.timedWait`, down to the timed futex wait, OSF-01), reached only with a timeout. The definitions that reach the clock take the OS environment (`[Zig.Os.HasEnv]`, §Retiring the hand models).
- **Waits with a timeout (0.14.1 and 0.15.2, Linux and macOS).** `FutexTimedCode` (`ZigLean/Sep/Std/ThreadFutexTimed.lean`), `TimerCode` (`ThreadTimer.lean`) and `ThreadDeadlineCode` (`ThreadDeadline.lean`) are the contracts of the timed futex wait, of `Timer.start` and `Timer.read`, and of `Deadline` with a timeout; `Thread.ResetEvent.timedWait` meets `EventTimedImpl` on them (`ThreadEventTimed.lean`) and `Thread.Condition.timedWait` meets `CondTimedImpl` (`ThreadCondTimed.lean`). `Timer.read` computes the elapsed nanoseconds in a `u64` with checked arithmetic, and no premise bounds the distance of two clock readings by `2^64` nanoseconds, so these contracts carry the hypothesis `Os.ElapsedFits` on the clock's range. It is no premise: a theorem that carries it is conditional on it, and `Timer.since_overflow` is the panic without it.
- **`Thread.RwLock` and `Thread.Semaphore` (0.14.1 and 0.15.2, x86_64-linux and aarch64-linux, without libc).** They are translated std code, the same code as `Io.RwLock` and `Io.Semaphore` over `Thread.Mutex` and `Thread.Condition`, and the contracts of the `Io` objects serve: `IoRwLockCode.impl` (`RwLockImpl`: `lock`, `unlock`, `lockShared`, `unlockShared`) and `IoSemCode.impl` (`SemImpl`: `wait`, `post`). `ThreadRwLockTryCode.impl` (`ZigLean/Sep/Std/ThreadRwLock.lean`) meets `RwLockTryImpl`, the contract with `tryLockShared`. Instances, clients, runs and mutants: `tests/roadmap/thread-rwlock`. Not covered: `RwLock.tryLock`, which in std lets a writer in next to a reader ([draft](upstream/rwlock-trylock-shares-with-reader.md)), so no contract holds for it; `PthreadRwLock`, std's choice with libc and so on macOS, which the translator rejects at `pthread_rwlock_*` (`CALLEE_EXTERN_UNBOUND`); `Semaphore.timedWait`, which needs a semaphore contract over `CondTimedImpl`.
- 0.15.2 lowers a field read of a local struct (`b.ready` for `var b: Box`) as a load of the whole struct. The model reads the AIR as it is, so that load races with another thread's atomics on the other fields (`.illegal`), though the compiled code reads the one field. `threadsync.handoff` reads through a pointer, which 0.15.2 lowers as a field load.

**Diff test.** The Lean side of a concurrent function searches the schedules (`tests/diff/ScheduleSearch.lean`'s `searchSchedules`, at most `scheduleCap` runs including probes). It first tries a bounded FIFO of sparse oracle prefixes, then resumes depth-first enumeration for the result that the compiled Zig gave. A schedule with a data race matches any Zig result (the program is undefined; `unspecified.txt`). A search that stops at the cap without Zig's result writes `Zig.Error.capped` (pinned per input in `tests/diff/<ex>/capped.txt`, same format as `unspecified.txt`). A capped search is not a demonstrated result match: `scripts/diff.sh` accepts it only within its separately pinned count (default 0). An exhausted search with neither a match nor a data race returns the first schedule's result for comparison.

**Captured arguments.** Empty tuples become `Unit`, one field retains its scalar target type, and multiple fields become a right-associated product. Pointer fields retain pointer identity; the tuple copy does not copy the pointed-to bytes or grant ownership. In programs with an empty or multi-field capture, the generated `Tgt.spawnInit P target ghost` names the child protocol obligation for the entire capture. The generated `Tgt.captures` classifies every field, and `Zig.FCapture.grant` is the per-argument obligation. Copied values add nothing, every captured pointer or slice region is handed over or shown shared, and unclassified fields cannot be discharged. Proofs explicitly split private parts with `FOwned.fork`, or justify sharing through the global invariant (for example shared atomics). Ordinary aliased writes still fail the model's race check.

Existing one-field programs keep their generated source shape and express the same child obligation through `Conc.WP.spawnC` and the protocol directly.

The checker compares types across the caller and worker's separate AIR type tables. It permits a mutable pointer to become const and a pointer with sufficient alignment to satisfy a weaker alignment. Nested pointee and aggregate field types must match exactly. Other implicit `@call` coercions require an explicit source cast before capture. Thread workers returning `void`, `noreturn`, or unsigned `u8` are supported; Group workers must return `void` or `noreturn`. Worker error unions are rejected because the std panic/error handling at the worker boundary is not yet modeled.

**Proofs over all schedules.** `Conc.Proto.run_sound` (`ZigLean/Conc/Logic.lean`): if `main` and each spawned thread keep a protocol (a global invariant and a ghost value per thread, rely–guarantee), every result of `Sched.run` under every `o` and `fuel` satisfies `main`'s post. In strict mode also no run gives an error (`run_safe`: no data race, no deadlock, also with futex waits). [docs/proofs.md](proofs.md) §Proofs over all schedules. `parallelCounter n` gives `4 * n` under every schedule, and no run of it gives an error (`Proofs/Threads/Counter.lean`); the same for the `sync`, `iogroup` and `threadsync` examples over the translated std sync primitives ([docs/proofs.md](proofs.md) §Proved examples).

**Write events, not values.** Each atomic write is a message with its own id, clock, release clock and RMW edge, so equal values stay distinct in modification order. A plain write to an atomic location becomes a message at the next atomic op whenever it did not happen before the newest message (`Zig.plainSince`), whatever value it wrote; it has no release clock, so it ends release sequences. Proof invariants carry this as `PlainLe` (every plain write to the location happened before its newest message).

**Known limit (read views across synchronization)**: `Mem.seen` records only each thread's own observations; release/acquire transfers clocks, but does not transfer those observed messages to the acquiring thread. With initially zero `x` and `y`, three parallel threads can therefore run: A stores `x := 1` relaxed; B reads `x = 1` relaxed and stores `y := 1` release; C reads `y = 1` acquire and then reads `x = 0` relaxed. B's read happens before C's read, so RC11 read-read coherence forbids the final zero. The model can allow it because B's relaxed read did not acquire A's writer clock, and C has no own observation of `x`. Proofs about this model must cover that additional atomic outcome; they cannot rely on read-read coherence transferred through another location's release/acquire.

**Known limit (fairness)**: RC11 has no progress rule, so a retry loop (a `cmpxchg` loop, a spin-wait) can read the same old message at every turn; such a run ends only at the scheduler's fuel, with no result (as a loop that does not end). A proof of "`run o = .ok v` → `P v`" is not affected; the diff test's search finds the schedule that real hardware took.

**Known limit**: a spin-wait on a flag that another thread sets goes on for every turn of the scheduler in which the other thread does not run: the search reaches a schedule that sets the flag, but a spin-wait without an atomic op in its loop never stops, and `Zig.loop` returns `none` for it.

### Join right of a thread handle (C07)

Status: **approved** ([PR 1382](https://github.com/riventic/air2lean/pull/1382)). Steps 1, 3 and 4
of the migration are implemented, step 2 in part.

**Problem.** Natively any holder of a `std.Thread` may join or detach it, once. Before step 1 the model
gave that right to one named thread (`ThreadRec.spawner`), so a translated join of a moved handle was
`.illegal` on every schedule. The translator could not emit a transfer of the right: a store names no
receiver.

**Run-time rule.** The right belongs to the handle, not to a thread. `ThreadRec` says who consumed the
handle, and `Mem.born`, an array beside `Mem.threads`, keeps the spawner's clock at the spawn
(`ZigLean/Mem/Thread.lean`):

```lean
structure ThreadRec where …
  joiner : Option ThreadId := none     -- the thread whose join call consumed the handle
structure Mem where …
  born : Array VClock                  -- the spawner's clock at each spawn

def Thread.handleOpen (m : Mem) (tid : ThreadId) : Bool :=
  match m.threads[tid]? with
  | some rec => !rec.joined && rec.joiner.isNone && !m.isGated tid &&
      (rec.spawner == m.current || m.born[tid]?.any (VClock.le · (m.clocks[m.current]!)))
  | none => false

def Thread.claim (tid : ThreadId) : MemM Unit := …
  -- `.illegal` if `!handleOpen m tid || tid == m.current`; else sets `joiner := some m.current`

def ConcM.join (tid : ThreadId) : ConcM Tgt Unit := do   -- `joinC` lifts it
  ConcM.liftMem (Thread.claim tid)                 -- at the call, no stop
  ConcM.sync (.join tid)                           -- waits for the end, merges the clock
```

- *Layout.* `joiner` is in the thread record, not in an array of its own, because it and `joined` are one
  state: open, waited for, joined, detached. Every reachable memory has one of the combinations that the
  documentation of `ThreadRec` lists (`Reach.states`, `ZigLean/Conc/Detach.lean`), and a client's
  invariant on the thread table then says all of it. `born` is beside the table because a client never
  states a clock.
- *The spawner's disjunct* of `handleOpen` accepts nothing new: the spawner's clock covers `born` in every
  reachable memory (`handleOpen_iff`). It saves a proof that fact.

- *Once.* The join call consumes the handle before it waits; `detachC` consumes it by setting
  `joined`. Any second join or detach, by any thread, while the first join waits or after it, is
  `.illegal` at its call. Both orders of two racing consumers give the same answer, so the race is
  found on every schedule in which both calls happen, also when the target never ends. It needs no
  race check of its own.
- *Happens-before.* The consumer's clock must cover `born`. A spawn argument, a lock and a
  release/acquire hand-over give that edge; a relaxed one does not and is `.illegal`. Reason: Linux
  `join` and `detach` read `self.thread.mapped` and the completion, which the spawner wrote with
  plain stores. On macOS the handle is a value, so there the rule is conservative. A join merges the
  target's clock into the joiner's; a detach gives no edge.
- *Self and circles.* A self-join is `.illegal` (`EDEADLK`; the Linux code waits forever); a
  self-detach is legal. A join that closes a circle of waiting joins is `.illegal`
  (`Thread.joinValid` with `!joinCycle`): on macOS `pthread_join` may return `EDEADLK`, which std
  maps to `unreachable`.
- *Free after join.* `Mem.freeRaces` skips the accesses of a joined child of the freeing thread. It
  must ask for the **joiner** (`m.joinerOf tid = some m.current`), not the spawner. Otherwise A
  spawns C, B joins C, A frees C's data without an edge from B, and the race is missed
  (counterexample `spawner_exemption_misses`). Today's code is right, because only the owner joins.
- *Lost handles.* A handle may outlive its spawner, so the check moves from each thread's end
  (`checkJoinedByChild`) to `main`'s end: `.illegal` if a handle is unconsumed and no detached
  thread still runs (one that runs may hold the right). Two kinds of leak are not reported: any leak
  in a run in which `main` does not end, and any leak in a run in which a detached thread still runs
  when `main` ends. A leak is not undefined behaviour. A program without a detached thread keeps
  today's report whenever `main` ends, also for a leak by a child thread (step 1 adds that test).
- `ThreadRec.spawner` stays as history: for the spawn budget (`Mem.spawnLimit`), the disjunct above and the
  rule for groups below.

C11 (7.26.5) and POSIX state the same rule: any thread may join, a thread is joined or detached at
most once, and simultaneous joins of one target are undefined.

**`transferHandleC` is gone**, with `Thread.transferHandle` and its theorems. No program step moves
the right, so the ended-thread case is moot: a handle stored for a thread that has ended is an
unconsumed handle, reported at `main`'s end.

**Accesses after `main`'s end.** Natively a detached thread runs on until the process exits: it may wait
for a flag that `main` sets as its last step, then read a local of `main`. So when `main` has ended and
detached threads still run, each turn's oracle choice is "the process exits" or a turn of a thread that
can go on (`Sched.tail`, `ZigLean/Conc/Sched.lean`). The result stays `main`'s value and the memory at
`main`'s end. An error of such a turn is the run's error. The end of the fuel, and no thread that can go
on, count as the exit. A run without a running detached thread gets no new choice.

In the logic `main` owes at its end (`Proto.MainEnd`, `ZigLean/Conc/Logic.lean`):

```lean
allConsumed m ∨ (∃ g, P.inv (upd G 0 g) m ∧ P.fin g) ∧ (P.strict = true →
  (∀ r ∈ m.threads, r.joined = true) ∨ ∃ u r, m.threads[u + 1]? = some r ∧ r.released = true ∧ ¬ P.fin (G (u + 1)))
```

The first case is every program without a detached thread: each thread was joined. A program with one
keeps the invariant over `main`'s end, which is what "retains no freed stack data" means. `run_sound` and
`run_safe` ask for the first case, `run_spec_end` and `run_native` for either.

**Logic.** No judgment changes: `FTriple` and `FTotalTriple` are sequential, and `CTriple` has no
rule at a spawn or join stop. These parts of `Conc.Proto` change:

```lean
rank : (ThreadId → γ) → Mem → ThreadId → Nat := fun _ _ t => t    -- was ThreadId → Nat
def allConsumed (m : Mem) : Prop :=                               -- was joinedAll 0 m
  ∀ r ∈ m.threads, (r.joined && !r.released) = true
```

- `Step`'s `.join` clause uses `P.rank G m`. The rank is read on one state, since the holder of a
  handle can depend on the schedule. Joins still go up in the rank. That excludes a deadlock. The client
  proves that there is no circle (`Thread.joinValid`), from a rank on the thread table
  (`joinCycle_of_rank`) or because the target waits for nobody (`joinCycle_of_free`).
- `Proto.QKid` no longer asks a spawned thread to have joined its children. `run_sound` and
  `run_safe` ask for `allConsumed` at `main`'s end instead of `joinedAll 0`.
- `WP.joinC` has the precondition `Thread.handleOpen m u` and `u ≠ t`. The client restores its
  invariant over the claim, then after the wait.

The right is a ghost resource in the **existing** ledger; `Res` and `Ghost` do not change:

```lean
def joinRight (γ u k : Nat) : FAssn := gfrag γ 0 u (code k)      -- the right to join or detach u
def joinDone (γ u : Nat) : FAssn := gfrag γ 0 u doneCode         -- the receipt: u's handle is consumed
```

The protocol's rest holds the authority `gauth γ 0 M`, whose map records the tokens. The spawn issues
the right, and a join or a detach replaces it by the receipt (`ZigLean/Sep/Thread/JoinRight.lean`). As
assertions both travel like any other: in a spawn capture (`B` of `ForkJoin.wp_spawn`), beside the
handle's bytes in memory, or in a promise. No part holds two tokens for one thread
(`ForkJoin.one_token`), and no two parts do (`FOwned.tok_unique`). An `FAssn` cannot be stored in a `Res`
(`FAssn = Res → Prop`), so the right carries a name `k` that a table of the program maps to the
child's promise and its place (`ForkJoin.Rights`):

```lean
prom : Nat → FAssn × JoinAt                       -- JoinAt: the thread's level
theorem wp_join_right (hi : inv (upd G t (r, .run K ks none a gv)) m)
    (hp : Pa r) (hu : EUpd Pa (joinRight γ u k ⋆ A))  -- the right is anywhere in the thread's part
    (h : … → ((A ⋆ R) ⋆ joinDone γ u) r' → … → Q ((), s) G₁ m' d)
    (hk : J.prom k = (R, b)) (hl : a.lvl < b.lvl) : (proto C J).WP t ((joinC u).run s) Q G m n
theorem wp_detach (hp : Pa r) (hu : EUpd Pa (joinRight γ u k ⋆ A))
    (h : … → (A ⋆ joinDone γ u) r' → …) : (proto C J).WP t ((detachC u).run s) Q G m n
```

- *The edge from the spawn.* No byte says that the holder happens after the spawn, so the invariant does:
  the clock of a thread whose part holds a right covers the spawn (`RightsCov`). Every rule keeps it, and
  the claim's `Thread.handleOpen` follows from it (`Mem.BornLe.handleOpen`).
- *A right that a thread drops* leaves the ledger, so no later step finds it without that edge.
- *The place* is chosen at the spawn, for a contract's target (`Rights.place`). A thread waits only for
  one of a higher level, or for a later one of its own level. The rank of a thread is the number of
  threads that are below it (`FJ.rank`), so a later thread can sit below an earlier one that it joins.
- *A detached thread* keeps its part for ever, and nobody gets its promise. It may spawn,
  join and detach like any other thread, also after `main`'s end.
- *The receipts.* A thread that gave a right away ends only with the receipt (`ForkJoin.KidPost`,
  `MainPost`): the logic has no lost handle.

`ForkJoin.wp_spawn` and `wp_join` stay for a handle that its spawner joins: the children list of
`FJ.run K kids` needs no ledger. Client theorems about whole programs keep their statements or get
stronger (`allConsumed` implies the old `joinedAll t` for each `t`, and that no thread is detached).

**`Io.Future`** joins through `joinC`, so a thread other than the spawner may await or cancel with the
happens-before edge (THR-11). Two consumers at the same time are found on every schedule: they race on
the `Future` value or consume one handle twice.

**`Io.Group`** follows the same rule: any thread may await or cancel a group once the spawn of each of
its tasks happened before. No rule about the spawner is left. Three checks reject the rest, each in
every schedule that reaches it (`tests/roadmap/detached-threads/Runtime.lean`, §7):

| Case | Rejected by |
|---|---|
| The spawn of a task did not happen before the await or cancel | The join of that task (`Thread.claim`); without that check, the race of the awaiter's plain write of `token` with the spawner's count |
| A second await or cancel, or a new task, while another thread awaits or cancels | The group's awaiter and its token (`Thread.groupTake`, `groupAdd`), or the race with that thread's plain write of `token` |
| A use after a whole await or cancel, without an edge from its end | The same race: no handle is left to check |

The awaiter is in the group only since #1423, and the accesses only since #1429. Before that a second
awaiter was accepted, so the first design kept the rule of the join before C07: only the spawner of
every task awaits.

*Rejected only out of caution*: a new task while another thread awaits, which std allows as long as a task
of the group still runs; and a task that awaits its own group, which waits for itself for good in std
(`.illegal`, no deadlock).

**`Thread.detach` in std.** `LinuxThreadImpl.detach`, `PosixThreadImpl.detach`,
`PosixThreadImpl.join` and the public wrappers are the same code in 0.14.1, 0.15.2, 0.16.0 and
0.17.1. The detached thread's exit on Linux without libc is not:

| Target | 0.17.1, 0.16.0 | 0.15.2, 0.14.1 |
|---|---|---|
| Linux, no libc (`LinuxThreadImpl.freeAndExit`) | `set_tid_address(null)`, signals masked, `munmap`, `exit`: qualified | `munmap`, `exit` with `CHILD_CLEARTID` still set: the kernel then writes 0 into the unmapped block, which another thread may have mapped again. **Rejected** |
| macOS, or Linux with libc (`PosixThreadImpl`) | `pthread_detach`: qualified | `pthread_detach`: qualified |

The upstream comment in 0.16.0 describes the same corruption, and a native run shows it
([audit note](architecture-audit/2026-12-24-detach-clear-tid.md)). The gate is implemented: a review
of a `stdModels` row names the targets it covers (`StdReview.targets`), and the `Thread.detach` row
covers only the pthread targets on 0.15.2 and 0.14.1 (`Dialect.usesPthreads`: macOS, or Linux with
`profile.link_libc = true`). Every other target is rejected with its own diagnostic, and so is an
export that does not record `link_libc`.

**Premise texts** of the design (`docs/premises.md` has the texts in force).

- *THR-02.* "`Thread.spawn` is a sync op that always succeeds in an `available` environment (…as
  today…). It copies the argument tuple and gives the child a copy of the parent clock. A handle is
  consumed once, by a join or a detach of any thread that the spawn happened before. The join call
  consumes it at once, then waits for the thread's end and merges its clock. A second consumption,
  a self-join, a circle of joins and a consumption that the spawn did not happen before are
  `.illegal`. When `main` ends, an unconsumed handle is `.illegal` unless a detached thread still
  runs. So a leaked handle is not reported in exactly two cases: `main` does not end in the run, or a
  detached thread still runs when `main` ends. The child protocol obligation (`spawnInit`) is
  explicit."
- *THR-10, "Detached threads and process exit".* "`Thread.detach` consumes the handle (THR-02)
  without a happens-before edge; the thread runs on. After `main`'s end detached threads may take any
  number of turns before the process exits; an error in such a turn is an error of the run. The
  run's result is `main`'s value and the memory at `main`'s end. A strict-safety proof orders joins
  by a protocol rank (`Proto.rank`)."
- *STD-03.* "`Thread.detach` (0.17.1, 0.16.0; 0.15.2 and 0.14.1 only where std uses `pthread`: macOS,
  or a linked libc) is `Zig.detachC` (THR-10) instead of `lib/std/Thread.zig`'s `detach` over the
  completion word, `pthread_detach` and the detached thread's exit."
- *THR-11.* A future may be awaited by any thread under THR-02's rule.
- *THR-04.* No change: its text does not say who may await a group.

**Migration.** Each step is final; nothing is kept for a transition.

1. **Done.** The rule and the logic in one PR, because the definitions have no compatible intermediate form:
   `Mem/{Basic,Thread,Lemmas}`, `Conc/{Sched,Call,Logic,Lemmas}`, then `Conc/{Returns,Detach,Future,
   FutureLemmas,Total}`, `Os/Thread`, `Sep/Core/Seq`, `Sep/Thread`, `Sep/Sync` and the clients.
   Hand-written files that name a changed definition: `joinedAll` 60, `QKid` 52, a join rule 50,
   `joinValid` 27, `checkJoinedByChild` 11, `transferHandle` 7 (the sets overlap). `Gen.lean` files
   keep their text. `Proofs/Models/Detach/Transfer.lean` and `Handles/Witness.lean` become proofs
   that a moved handle returns its value. THR-02, THR-10 and THR-11 change here, and
   `transferHandle` leaves `assurance/premises.json`.
2. The token, `wp_join_right` and `wp_detach`. **Done** for programs whose threads share no word that a
   thread writes (`Sep/Sync/ForkJoin.lean`, over the rules of `ScWords`). Open: a program that also has
   `seq_cst` words, and the lock families, where a right may be in the lock's resource.
3. **Done.** The run after `main`'s end, with the second half of THR-10.
4. **Done.** STD-03 for the other versions, with fixtures and native runs
   (`tests/roadmap/detached-threads`). It does not depend on 1–3.

**Rejected.**

| Alternative | Counterexample or cost |
|---|---|
| The translator emits the transfer | A store to a global names no receiver. A transfer at a by-value spawn argument breaks a parent that keeps a copy and joins it |
| The right is consumed when the target has ended | Two joiners of a target that sleeps forever end in a deadlock, not `.illegal` (`bothJoin_sleeper`) |
| The scheduler looks for two waiting joins | A detach during a waiting join is seen only at the waiter's next turn; the logic gets no exclusive fact |
| `joiner` in an array beside `Mem.threads`, with `born` | One state in two places: `joined` and `joiner` could contradict each other, and each client would need a second invariant |
| The handle is a memory block that a join frees | One mechanism, but it renumbers every block in every concurrent proof |
| No happens-before check | A relaxed hand-over races with the spawner's plain writes in the Linux code |
| `freeRaces` keeps asking for the spawner | Misses a race (`spawner_exemption_misses`) |
| Keep the check at each thread's end | Rejects A that spawns C, stores the handle and ends before B joins |
| Every handle consumed at `main`'s end, no exception | Rejects a detached thread that is about to join when `main` returns |
| No check for lost handles | std requires a join or a detach; the safety theorems would say less |
| A rank fixed per thread id | The holder of a handle can depend on the schedule |
| A new ghost component, or the promise in `Res` | The ledger suffices; a promise in `Res` is a non-positive recursion |

**Evidence.** `tests/roadmap/detached-threads` has the programs for each rule, over every schedule up to a
bound, and the mutants of the model that they kill. `Handles/Witness.lean` runs the translated moves of a
handle, and `Proofs/Models/Detach/Transfer.lean` proves a join of a moved handle for every schedule and
fuel. By the rules of step 2, `Handles/Moved.lean` proves the three translated moves, the handle in a
global included, and `Detached/Rights.lean` a detached worker, each for every placement, schedule and
fuel; both show the walks that the rules reject. For the run after `main`'s end, `Runtime.lean` runs a
detached thread that reads a frame which `main`'s end freed (`freed_at_end_illegal`).

## Spurious wakeups and cancelation

C05. Each row is the outcome set the model permits for one API, with the Zig 0.16.0 source
(`lib/std/...` of the 0.16.0 source tree) that permits it. A proof over all schedules covers
every row; a client that needs a predicate must recheck it.

| API | Permitted outcomes in the model | std source |
|---|---|---|
| `Io.futexWait`, `Io.futexWaitUncancelable` (0.16.0), `Thread.Futex.wait` (0.14.1, 0.15.2) | value differs: return; woken: return; value matches: sleep until a wake, or return spuriously in place of the sleep (`Sched.spuriousWake`, option 1 of a two-way oracle choice). No happens-before edge on any return. | `Io.zig:1540-1549` ("a spurious ("random") wakeup occurs ... The caller is responsible for identifying spurious wakeups"); `Io/Threaded.zig:1022`, `1051`, `1096` (`EINTR`: "spurious wake") |
| `Io.futexWait` (cancelable) | as above, and: a request pending at the call returns `error.Canceled` at once (`Syscall.start`); a request that arrives while it waits wakes it, and it returns `error.Canceled` or `ok` with the request left pending (oracle). Over-approximation: a request between the check at the call and the sleep does not wake it, so it can sleep for good with the request pending (`CondCancel.Runs.cancelThenWait_undelivered`, `tests/roadmap/cond-cancel`); std repeats the interrupt until the task takes the request. | `Io.zig:1552`; `Io/Threaded.zig:1347-1364` (`.canceling => return error.Canceled`), `1368-1371` (`checkCancel` after an interrupted syscall) |
| `Io.futexWaitUncancelable` | never `error.Canceled`; a cancelation request that wakes it is a spurious return. | `Io.zig:1565-1574`; `Io/Threaded.zig:932-934` |
| `Io.Condition.wait` / `waitUncancelable` | translated std code: it loops on a spurious futex return and returns after it consumed a signal or (cancelable) on `error.Canceled`. A signal can be consumed while another thread changes the predicate first, so callers recheck (`Io.Semaphore.waitUncancelable` does: `while (permits == 0)`). | `Io.zig:1668-1724` |
| `Io.Mutex.lock` (cancelable), `Io.Event.wait`, `Io.Semaphore.wait` | translated std code over the cancelable futex wait; their `error.Canceled` paths are std code. | `Io.zig:1602`, `1780`; `Io/Semaphore.zig:18-34` |
| `Io.Group.cancel` | a cancelation request for each task of the group (`Mem.cancels`; a task asleep at a futex wakes), one task after another in any order, each after a scheduling point (`Zig.groupRequestC`), then a join of each task. Never `error.Canceled` for the canceler. A task that ended before its request never observes it. | `Io.zig:1298-1302`; `Io/Threaded.zig:2350-2378` (`groupCancel`), `531-547` (a task that starts after the cancel sees `canceled`) |
| `Io.Group.await` | `main` (not an `Io` task) joins every task and returns `ok`. An awaiting task with a pending request delivers it before a join or after the last join, or leaves it pending (oracle: std returns `ok` when the group already finished); a delivered request before a join cancels the rest of its group (as `Io.Group.cancel`), joins it and returns `error.Canceled`. A scheduling point comes before the take of the group and before the first test for a request. | `Io.zig:1282-1286`; `Io/Threaded.zig:2291-2338` |
| `Io.checkCancel` (C08) | a pending request (from `Io.Group.cancel` or `Io.Future.cancel`) is delivered: `error.Canceled`, and the request is gone; else `ok` (`Zig.checkCancelC`, `ZigLean/Conc/Future.lean`, [futures.md](futures.md)). | `Io.zig:1356` |
| `Io.recancel`, `Io.swapCancelProtection`, `Io.sleep`, `Io.operate`, `Io.Batch.awaitAsync`, `Io.Batch.cancel` | rejected at translation time, with the reason (`Air2Lean/StdModels.lean`): no cancel protection, re-arming or clock is modelled. `Io.concurrent` and `Select` are outside the subset; `Io.async`/`Future` are the separate model of [futures.md](futures.md). | `Io.zig:1310`, `1342`, `2397`, `452`, `578`, `601` |

[The audit of 2026-12-24](architecture-audit/2026-12-24-cancel-scheduling-points.md) lists, for every
operation of the hand models, its scheduling point or the reason why it needs none.
[The second audit](architecture-audit/2026-12-24-shared-state-scheduling-points.md) does the same for
the steps on memory, mappings, devices and OS threads.

Only `Io` tasks are canceled: thread 0 (`main`) and `std.Thread` threads have no request
(`Thread.current` is null for them, `Io/Threaded.zig:1348`).

**Spurious wakeups.** The spurious return is taken at the wait, before the thread enters the
queue; other threads can then run before its next stop. A thread that already sleeps leaves the
queue through a wake (a spurious return after a sleep is the woken case, up to which waiter a
wake counts). The WP rule `WP.futexWaitC` (`ZigLean/Conc/Lemmas.lean`) requires the post of
the spurious return together with the invariant of the sleep, so every all-schedules proof over
a futex covers it: the std sync clients (`Proofs/Sync/*`, `Proofs/Threadsync/*`,
`Proofs/Iogroup/Counter.lean`) still prove their headline theorems, since each wait loop
rechecks. `Proofs/Models/Cancel/Spurious.lean` has a client that waits once without a recheck and a
schedule where it reads the old value (`waitOnce_spurious`), and the rechecking client under
the same schedule (`waitLoop_spurious`).

**Cancelation.** `Proofs/Models/Cancel/Group.lean` proves, for every oracle and fuel, that a canceled
task's result is reported as `canceled` and a completion only after all its work
(`cancelClient_spec`, `cancelClient_canceled_not_completed`), that the words handed to the task
(C01 `Owned.fork`) come back to `main` at the join of `Group.cancel` (`Owned.join`), and that no
heap byte is live when `main` returns. `Proofs/Models/Cancel/Client.lean` reaches each of the four
results under a kernel-checked schedule. The proof is partial correctness; it does not show that
a canceled task ends (no fairness).

**OS primitives (planned translated thread mode)**: the hand rows above sit at the `std.Io` and
`std.Thread` interfaces. The planned `--thread-model translated` cuts at the OS instead, and only
these calls get a trusted model: futex wait and wake, `clone`/`pthread_*`, clocks, sleep,
`SIG.IO` interrupts and macOS `malloc`/`free`. They are in `ZigLean/Os/`
([os-threads.md](os-threads.md), premises OSF/OST/OSY/OSK/OSG/OSM-02). They use the same scheduler
ops and memory. The translator binds `sched_yield` (OSY-01), `errno`'s address (macOS `__error`,
Linux libc `__errno_location`, OSK-02), Linux libc's `sched_getaffinity` (OST-03), the clocks (OSK-01) and the futex wait and wake (OSF-01, OSF-02) so far (§Retiring the hand models); the
others have no binding yet.

## Retiring the hand models

Maintainer decision 2026-10-15: the hand-written std models are removed step by step, so that no
proof rests on a hand-written model of std code (CLAUDE.md, Trusted base). Only the OS primitives
keep a trusted model: `posix.mmap`/`munmap`/`mremap` (OSM-01), the futex (OSF-01/02),
`clone`/`pthread_*` (OST-01/02/03), `sched_yield` (OSY-01), clocks and sleep (OSK-01/02),
interrupts (OSG-01) and macOS `malloc`/`free` (OSM-02).

Every modelled row of `stdModels` names its premise (`StdModel.premise`): its OS premise for an
OS row (OSM-01, OSY-01, OSK-01, OSK-02, OSF-01), and one of the transitional premises STD-01 to
STD-10 for a hand model of std code ([premises.md](premises.md#hand-written-std-models-transitional)).
Each STD premise is implied by the semantic premise of its model (ALC-01, THR-02, THR-04, THR-05,
OSL-01, THR-10, THR-11, TMR-02), so every theorem that reaches a hand model lists it in
the premise index and in its claims. `tests/roadmap/models/test_std_sources.py` checks that
every row's premise is defined, derived and listed in the table below, and that no STD premise
outlives its rows.

The table is the ledger of these transitional items. It only shrinks: a row is deleted with its
premise once its std code is translated through the pipeline down to the OS primitives and its
clients are proved with `fsym` against a generic contract that every implementation proves. One
model per PR. A hand model is never added.

| Premise | Rows (Zig versions) | Lean model | Users | Replacement down to the OS primitives | Blockers |
|---|---|---|---|---|---|
| STD-05 | `Io.futexWait`, `Io.futexWaitUncancelable`, `Io.futexWake` (0.16.0, 0.17.1; `Thread.Futex.wake` and `wait` are translated since slices D2 and D3) | `Zig.futexWaitC`, `futexWaitCancelableC`, `futexWakeC` (`ZigLean/Conc/Call.lean`) | `Proofs/Sync`, `Proofs/Iogroup`, `Proofs/Models/Cancel`, `tests/roadmap/cancellation` | `Thread.Futex` (direct calls) is translated over `os.linux.futex_4arg`/`futex_3arg`, `__ulock_wait2`/`__ulock_wake` (OSF-01/02). `Io.futex*` are vtable calls: the wrappers are translated, a client is to be proved against the futex slots of a generic `Io` contract (planned; today the model futex's rules, [thread-specs.md](thread-specs.md)), and `Io.Threaded`'s `futexWait`/`futexWake` (`Thread.futexWaitInner`, the `Syscall` cancelation bracket) prove it over OSF-01/02 and OSG-01. | `Io` as the plain `{userdata, vtable}` struct (`Ty.io` removed), [thread-io-translation.md](thread-io-translation.md) B1, B5, B8; the futex slots stated as `CTriple` rules. |
| STD-02 | `Thread.spawn`, `Thread.join` (all) | `Zig.spawnC`, `spawnWithPolicyC`, `joinC`; `Ty.thread` = `Zig.ThreadId` | every concurrent example and proof: `Proofs/{Atomics,Cancel,Detach,Handoff,Iogroup,MutexCounter,Sync,Threads,Threadsync}`, `examples/{atomics,sync,threads,threadsync}`, `tests/roadmap/{spawn-failure,thread-tuples,thread-locals,callbacks,futures,rwlock-contracts,pointer-atomics,try-pointers,lang-long-tail,big-endian}` | Translate `Thread.spawn`/`join` (`LinuxThreadImpl`: `posix.mmap` stack, `os.linux.clone`, the `child_tid` futex join, `munmap`; `PosixThreadImpl`: `pthread_create`/`pthread_join` and the `c_allocator` args box) over OST-01/02, OSF-01/02, OSM-01, OSM-02. Clients are proved against a generic thread contract (spawn runs `f(args)` on a new thread with the spawn edge; join gets the end edge), which the translated code proves once per target. | B1, B2 (cut at `os.linux.clone`), B4 (`pthread_t`), B6 (tuples in memory), B7 (nested function constants), B10; the spawn-target dispatcher for a translated `clone` entry. |
| STD-03 | `Thread.detach` | `Zig.detachC` (`ZigLean/Conc/Detach.lean`) | `Proofs/Models/Detach`, `tests/roadmap/detached-threads` | With STD-02: the translated `detach` (completion `swap`, then `join` or nothing; `pthread_detach`), and the detached thread's exit (`freeAndExit`: `munmap` of its own stack, `exit`) as an OST-02 row. The detach clause joins the generic thread contract. | STD-02; the Linux `freeAndExit`/`set_tid_address` rows ([os-threads.md](os-threads.md) §Not yet modelled). |
| STD-08 | `Io.Group.async`, `Io.Group.concurrent`, `Io.Group.await`, `Io.Group.cancel` (0.16.0, 0.17.1) | `Zig.groupAsyncWithPolicyC`, `groupAsyncC`, `groupDeferC`, `groupConcurrentC`, `groupConcurrentWithPolicyC`, `groupAwaitC`, `groupCancelC`; `Ty.io` = `Zig.Io` | `Proofs/Iogroup`, `Proofs/Models/Cancel`, `examples/iogroup`, `tests/roadmap/{cancellation,shared-reclamation,spawn-failure,thread-tuples}` | The `Io.Group` wrappers are translated (vtable calls); clients are proved against the group slots of the generic `Io` contract (eager, threaded or deferred task; await joins every task; cancel requests and joins), and `Io.Threaded` (pool, `Group.Status`, the cancelation state machine) proves it over STD-02's translated threads, OSF-01/02 and OSG-01. Every `Io` implementation of a program proves the contract; an outside one is an explicit premise (IOM-01 is then deleted). | STD-02, STD-05; B6–B9 (pointer punning, opaque userdata with error storage), weak pointer `cmpxchg`, RMW on packed `usize`; the cancelation proof. |
| STD-09 | `Io.async`, `Io.Future.await`, `Io.Future.cancel` (methods of `Io.Future(T)`), `Io.checkCancel` (0.16.0, 0.17.1) | `Zig.asyncWithPolicyC`, `asyncC`, `awaitC`, `cancelC`, `checkCancelC`, `Future.complete`; `Ty.future` (`ZigLean/Conc/Future.lean`) | `tests/roadmap/futures` | As STD-08, for the `async`/`await`/`cancel`/`checkCancel` slots: `Future.Status` and the packed thread pointer of `Io.Threaded`, `checkCancel` over the thread-local `Thread.current`. | STD-08; B11 (`Io.AnyFuture`). |
| STD-10 | `Io.Clock.now`, `Io.futexWaitTimeout` in the opt-in timed emitter (0.16.0; `Air2Lean/TimedCheck.lean`) | `Zig.TimedBody.observeClock`, `waitTimeout`; the time-type mirrors of `ZigLean/Time.lean`, `ZigLean/Conc/Timed*.lean` | `tests/roadmap/{deadline-futex,deadline-cases}` | With STD-05: `Io.Threaded`'s `now` over `clock_gettime` (OSK-01) and the timed futex wait (OSF-01); then delete the timed emitter's selection and mirrors. | STD-05; OSK-01 binding. |
| STD-06 | `Thread.Mutex.DarwinImpl.lock`, `Thread.Mutex.DarwinImpl.unlock`, `Thread.Mutex.DarwinImpl.tryLock` (0.14.1, 0.15.2, macOS) | `Zig.osUnfairLockC`, `osUnfairUnlockC`, `osUnfairTryLockC` | `Proofs/Threadsync` (macOS translation only), `tests/review/Concurrency.lean` | Translate the `DarwinImpl` wrappers and bind the extern `os_unfair_lock_*` symbols to OSL-01's contract (the OS premise the maintainer approved, [PR437](https://github.com/riventic/air2lean/pull/437#issuecomment-6262067015)), whose model the wrappers already call. | The contract is OSL-01's (opaque word in use); left: binding the extern symbols in place of the wrappers (the exporter does not name `extern` functions). |
| STD-01 | `mem.Allocator.create`, `mem.Allocator.destroy`, `mem.Allocator.alloc`, `mem.Allocator.alignedAlloc`, `mem.Allocator.allocSentinel`, `mem.Allocator.free`, `mem.Allocator.dupe`, `mem.Allocator.remap`, `mem.Allocator.realloc` (`--allocator-model std`) | `Zig.Allocator.*` (`ZigLean/Mem/Alloc.lean`, `ZigLean/Sep/Alloc.lean`); `Ty.allocator` | `Proofs/Atomics` (`PtrPublish`), `tests/roadmap/{byte-sentinel,sentinel-realloc,pointer-atomics,big-endian}` ([users of L4](allocator-model.md#users-of-l4)) | `--allocator-model translated` already translates the wrappers and the allocators down to OSM-01 (and OSM-02 on macOS) against `FAllocSpec`/`CAllocSpec`; the rest is the plan of [allocator-model.md](allocator-model.md#removing-the-hand-written-allocator-models-plan): port the std-mode clients to the contract, make translated mode the default, delete the rows with ALC-01 to ALC-05, ALC-09 and STD-01 (ALC-06 is deleted already). | allocator-model.md steps 1–3; `posix.zig` review for 0.17.1 (and 0.14.1/0.15.2, or reject). |

Order, easiest first: STD-05 (`Thread.Futex`, then the `Io` futex), STD-02 with STD-03,
then STD-08, STD-09 and STD-10 (the generic `Io` contract and `Io.Threaded`); STD-01 runs in the
allocator lane; STD-06 waits for the exporter to name the `extern` calls.

STD-05 in progress: the full-state rules of the OS futex rows are in
`ZigLean/Sep/Os/OsFutex.lean` (`@[fsym]` rules for `futex_4arg` wait, `futex_3arg`,
`__ulock_wait2` and `__ulock_wake` over `Os.futexWait`/`Os.futexWake`, generic over OSF-01/02),
with the protocol rules at the OS wait and wake of a lock word (`FLock.wp_osWait`/`wp_osWake`),
a word protocol (`wp_wordOsWait`/`wp_wordOsWake`), `Event` and `Cond`. The rows stay until the
clients of `Thread.Futex` are switched to the translated code. The native wake count differs
from the hand model's `wake p n` (macOS wakes every waiter, Linux clamps at `2^31 − 1`):
[audit §S5](architecture-audit/soundness-2026-10-14.md). Maintainer decision 2026-11-24
([audit §S6, finding 4](architecture-audit/soundness-2026-10-14.md#s6-hand-rows)): `Thread.Futex`
goes through the OS rows, the `Io` futex becomes a contract that `Io.Threaded`'s translated code
proves, and `os_unfair_lock` becomes an OS row (OSL-01). Done so far: the translator binds the
OS wake rows `os.linux.futex_3arg` (0.15.2 on), `os.linux.futex_wake` (0.14.1) and libc's
`__ulock_wake` (OSF-02), and the wake rules state the woken count within the request, which the
translated `LinuxImpl.wake` needs (its result is not an errno). The hand rows stay until their
clients walk the translated code (engine-ledger row `s6-futex-hand-rows`, with the open
question of the macOS wake's loop tick in `ResetEvent.set`).

Retired:

- `atomic.spinLoopHint` (was STD-04): `inline fn` in every version, so no AIR call reached the
  row. Its inlined `pause`/`isb` instruction is the asm allowlist entry `Zig.spinLoopHintC`, a
  CPU hint; a call of it without AIR fails closed.
- `Thread.yield` (STD-04, deleted): translated from `Thread.zig`
  (`posix.errno(posix.system.sched_yield())`) down to the OS rows `os.linux.sched_yield` and
  libc's `sched_yield` (OSY-01, `Zig.Os.Linux.sched_yield`, `Zig.Os.Darwin.sched_yield`) and, for
  macOS's `c.errno`, libc's `__error` (OSK-02). These rows are active in every allocator model;
  libc symbols bind at their extern callee (`extern:<symbol>`, library `c`). The hand model
  `Zig.threadYieldC` and its `SystemCannotYield` oracle are deleted: the translated code returns
  that error exactly when the OS call fails, which OSY-01 never does. The libc rows are macOS
  rows: a Linux program that links libc (where `posix.system` is `std.c`) reaches
  `extern:sched_yield` and is rejected (`checkOsCall`, fail closed). OSY-01 implies THR-07, so
  a theorem over the translated yield keeps the progress-hint premise.
- `time.Timer.start`, `time.Timer.read`, `Thread.Futex.timedWait` (STD-07, deleted, with TMR-01
  "no clock in the default model"): translated from `time.zig` (`Timer`, `Instant`,
  `posix.clock_gettime`) and `Thread/Futex.zig` (`timedWait`, `LinuxImpl.wait`,
  `DarwinImpl.wait`) down to the OS rows `os.linux.clock_gettime` and libc's `clock_gettime`
  (OSK-01), and `os.linux.futex_4arg` (0.15.2), `os.linux.futex_wait` (0.14.1) and libc's
  `__ulock_wait2`/`__ulock_wait` (OSF-01). These rows are active in every allocator model. The
  clock rows take the OS environment (`OsFn.env`): every generated definition that reaches one
  takes `[Zig.Os.HasEnv]` and passes `Zig.Os.HasEnv.env` (`envFunctions`; `dispatch` too when a
  task reaches one), so a theorem holds for every environment it quantifies over
  ([os-threads.md](os-threads.md#environment)). The `.unsupportedTimer` stub is gone; a timeout
  is the OSF-01 oracle (`ETIMEDOUT`) and elapsed time is the OSK-01 clock. `Proofs/Threadsync`
  takes the environment as an instance argument; its theorems cover the no-timeout path, which
  reads no clock.

Std names that the translator interprets outside these rows, and why they need no STD premise:

- The type specializations `mem.Allocator`, `Thread`, `Io` and `Io.Future(T)`
  (`Air2Lean/Air/Json.lean`) belong to the rows above (STD-01, STD-02, STD-05/08/09) and go with
  them; IOM-01 and ALC-09 are the caller obligations they create.
- `ownerCheckedUnlocks` (`Thread.Mutex.FutexImpl.unlock`, 0.14.1, 0.15.2): the std code is
  translated; the translator adds a ghost owner check that only turns an unlock by another
  thread (undefined in std) into `.illegal`. It adds no behaviour.
- The panic handlers (`panicErrorFor?`, `Air2Lean/Air/Op.lean`): a call of std's default panic
  handler ends the run with a `Zig.Error` (SEM-01). The handler's code (message, stack trace,
  `abort`) is not translated; its only claimed effect is that the process stops. Translating it
  down to an OS `abort`/`exit` row is a maintainer decision, recorded here.
- `osPrimitiveBindings` (`Air2Lean/StdModels.lean`) are OS primitives that a project registry may
  bind (ENV-03 and the OS thread premises), not std code.

## Versions

The std code differs between Zig versions: 0.15.2's `growCapacity` has a loop, 0.16.0's does not. So an example with translated std code has a translation per version (`tests/golden/<version>/<ex>/Gen.lean`), and the proofs hold for each of them (CI builds `Proofs/` after `check.sh` writes that version's translation). 0.14.1 does not run `lists`: its `ArrayListUnmanaged` is a different type (`ArrayListAlignedUnmanaged`).

### Zig 0.17.1 audit

A row covers exactly the Zig versions of its reviewed std hashes (`StdModel.qualifies`; the `allocatorZig`, `threadZig`, `ioZig`, … helpers in `Air2Lean/StdModels.lean`, restricted per row by `only` or an explicit `ZigVersion` list). A later Zig is fail-closed: a row covers it only once a hash of its source is reviewed. For 0.17.1, each modelled function's `lib/std` source was compared with 0.16.0's (stock release tarballs):

| Row | 0.17.1 | Reason |
|---|---|---|
| `mem.Allocator.create` | qualified | Now calls the inline `createAdvancedWithRetAddr(T, null, …)`: same size, alignment and result type `*T`. |
| `mem.Allocator.destroy`, `.alloc`, `.alignedAlloc`, `.dupe` | qualified | Unchanged (`allocBytesWithAlignment` is renamed `allocBytesAligned`, an internal callee). |
| `mem.Allocator.free` | qualified | Unchanged for slices. A new `*[N]T` argument form is rejected by the slice signature check. |
| `mem.Allocator.remap` | qualified | Unchanged for slices without a sentinel; the result type is now `?Slice(AbsorbSentinel(T))`, which differs only for a sentinel slice (already rejected) or the new `*[N]T` argument (rejected by the signature check). |
| `mem.Allocator.allocSentinel` | qualified | Unchanged (`allocWithOptionsRetAddr` overflow and sentinel store); the 0.17.1 exporter writes `sentinel_byte` (`Compat.v16` holds). The row's tests are retired; `tests/roadmap/byte-sentinel` runs the translated `allocSentinel` over the translated `TestAllocator` on every version. |
| `Thread.spawn`, `.join`, `.yield` | qualified | Unchanged (0.17.1's `Thread.zig` changes are other targets, `setName`/`getName` and `@enumFromInt` → `@fromBackingInt` on Windows). |
| `Io.futexWait`, `.futexWaitUncancelable`, `.futexWake` | qualified | `@intFromEnum` → `@backingInt` for an enum value: the same bits. |
| `Io.Group.async`, `.concurrent`, `.await`, `.cancel` | qualified | Documentation only: a task may run as late as `await`/`cancel`, which the thread model already allows. |
| `Io.async`, `Io.Future(T).await`, `.cancel`, `Io.checkCancel` | qualified (STD-09 scope: maintainer acceptance in the qualifying PR) | `Io.Future(T)`, `Io.async` and `Io.checkCancel` are byte-identical to 0.16.0. `Io/Threaded.zig`'s `async`/`await`/`cancel`/`checkCancel` differ only by `@backingInt`/`@fromBackingInt` and by `mutexLockUncancelable` (0.16.0's uncancelable `mutexLock`, same body) ([futures.md](futures.md)). |
| `posix.mmap`, `.munmap`, `.mremap` (OSM-01, `--allocator-model translated`) | qualified | Same signatures, error sets (`MMapError`, `MRemapError`) and errno mapping. The libc path reads errno with `@fromBackingInt(@intCast(system._errno().*))` (was `@enumFromInt`), and `munmap`'s unexpected-errno panic prints `@backingInt(e)` (was `@intFromEnum`): the same values. Below the boundary, `PROT`, `MREMAP` and `MAP` have the same bits on x86_64/aarch64 Linux and macOS (`os/linux.zig` only adds architectures; `c.zig` spells a padding field `@Int`), and `os.linux.mmap` passes `fd` as `@as(u32, @bitCast(fd))` (was sign-extended): the kernel reads 32 bits of it and ignores it for an anonymous mapping. Evidence: the translated `PageAllocator` (`tests/roadmap/alloc-translated`). |
| `Thread.Futex.*`, `Thread.Mutex.DarwinImpl.*`, `Thread.spinLoopHint` | not qualified | Not in 0.16.0's or 0.17.1's std. |
| `Io.futexWaitTimeout` | rejected | A rejection holds in every version. `--io-model translated` translates it, and clients are proved over its contract (`IoFutexImpl.TimedWord`; `tests/roadmap/cond-timeout`, `tests/roadmap/event-reuse`). |
| `Thread.detach` | qualified | Its body and the Linux and macOS `Impl.detach` are unchanged from 0.16.0. The Linux exit without libc (`freeAndExit`) runs the same instructions on x86_64, aarch64, s390x and mips64; its assembly for other architectures changed (STD-03). |

The table above was first written against 0.17.0's std. The 0.17.1 hashes were recorded after a second comparison of 0.17.0 with 0.17.1 (stock tarballs; the compiler side is in [zig-0.17-delta.md §0.17.0 → 0.17.1](zig-0.17-delta.md#0170--0171)). `mem/Allocator.zig`, `Thread.zig` and `c/darwin.zig` are byte-identical. `posix.zig` is covered by the `posix.mmap` row. The other three files differ only in declarations that no row names and that no committed AIR export reaches:

- `Io.zig` (3 hunks): `Event.waitTimeout` now loops until the deadline instead of returning `error.Timeout` on a spurious wakeup. It goes through the rejected `Io.futexWaitTimeout`, and the timed emitter (STD-10) is 0.16.0-only. `failingFileWritePositional` now rejects a non-empty header; `Io` file operations are not modelled. The third hunk is the doc comment of `waitTimeout`. The `futexWait*`, `futexWake` and `Group.*` declarations are unchanged.
- `os/linux.zig` (1 hunk): `sigdelset` now clears the bit (`&= ~mask`) instead of toggling it (`^= mask`). `sched_yield`, `clock_gettime`, `futex_4arg` and `futex_3arg` are unchanged.
- `c.zig` (5 hunks), none in `sched_yield`, `__error` or `clock_gettime`: the Android-only `Sigaction` and `sigset_t`; the glibc/musl/hurd `NCCS` (termios); the x86 (32-bit) alignment of `max_align_t`'s `a` field; and the `c_int` result of `ffsl`/`ffsll`.

`sync`: 0.17.1's `Io.Condition.wait` (which `sync` does not call) goes through `waitTimeout`, `Io.Timeout.toDeadline` and the rejected `Io.futexWaitTimeout`, and `waitUncancelable` no longer calls `waitInner`. `examples/sync/filter-0.17.1` therefore names only `Io.Condition.signal`, `Io.Condition.broadcast` (which `sync` references for the condition contract, `CondImpl.broadcast_wp`) and `Io.Condition.waitUncancelable` (0.16.0 keeps the `Io.Condition.` prefix, `filter-0.16.0`), and the AIR goldens are per version (`tests/golden/0.16.0/sync`, `tests/golden/0.17.1/sync`). The 0.17.1 translation (`tests/golden/0.17.1/sync/Gen.lean`) inlines the uncancelable loops into `Io_Condition_waitUncancelable` (`loop22`, `loop45`). `IoCondCode` (`ZigLean/Sep/Std/IoCond.lean`) states `Io.Condition`'s code once for both shapes (`WaitShape`: the wait calls its core `waitInner(…, true)`, or is the core) and its `broadcast`, and proves `CondImpl` once; `Proofs/Sync/Cond.lean` instantiates it for the public translation (`Sync.ioCond`, which `Proofs/Sync/Handoff.lean` uses) and `Proofs/Sync/CondCases.lean` for each golden case of the `sync` case family (0.16.0 Linux and Darwin, 0.17.1 Linux), with that case's mutex (`Proofs/Sync/MutexCases.lean`). No proof file is gated by version: `scripts/check.sh` keeps a case family's public module in the tree where the proofs are built, and the differential test runs on the 0.17.1 translation in its own tree.

`mem.Allocator.dupeZ` (translated from its AIR for `lists`) is gone in 0.17.0; `examples/lists` calls `dupeSentinel(u8, xs, 0)` there. 0.17.1's `ArrayListUnmanaged` has a new `pointer_stability: debug.SafetyLock` field (8 more bytes in ReleaseSafe) whose methods `examples/lists/filter-0.17.1` translates; the AIR goldens are per version (`tests/golden/{0.15.2,0.16.0,0.17.1}/lists`, since 0.17.0 has no `dupeZ` instance to inherit).

`append` for every allocator is stated once over `ArrayListCode` (`Proofs/Lists/AppendCode.lean`): the header as a function `hdr ptr len cap` of its ownership fields, the growth request and per-function contracts, which each instance proves by `fsym` on its own code (`Proofs/Lists/Append.lean` for the open-allocator translation `Proofs/Lists/Open.lean`, which is 0.17.1's; `Proofs/Lists/AppendCases.lean` for the 0.15.2, 0.16.0 and 0.17.1 Linux Open cases, generated from the public instance by `scripts/gen-integrity.py write-instances`). `tests/roadmap/interfaces/ListHeader.lean` checks each instance's complete header constructor, including the unlocked `pointer_stability` in 0.17.1.

The type of `growCapacity` selects the proposed capacity formula. Zig 0.15.2 takes the current capacity and a minimum, Zig 0.16.0 and later the requested length alone. `Proofs/Lists/GrowthCases.lean` proves the exact value of each translated function on a full list (`Growth.Code.run`: the 0.15.2 loop returns after one round), and `Growth.Code.step` is the rule `fsym` applies at each case's call, where the walk derives `n = c + 1` from the full list.

`append_spec` has one statement for every version and builds, with `Proofs.Lists.{Linked,Alloc,Bounded,Policy}`, against the 0.15.2, 0.16.0 and 0.17.1 translations (`tests/roadmap/interfaces/check.sh`, in check trees; 0.14.1: `Linked` and `Bounded` only, [interfaces.md](interfaces.md#the-list-proofs-over-older-zig-versions)).

`threadsync` stays 0.15.2-only (`examples/threadsync/zig-versions`; `tests/roadmap/thread-rwlock` has the `Thread.RwLock` and `Thread.Semaphore` of 0.14.1 and 0.15.2): it exercises 0.15.2's `std.Thread.Mutex`, `Thread.Condition` and `Thread.WaitGroup`, which 0.16.0 already removed (0.17.1 has none of them either); the `Io` primitives that replace them are covered by `sync`. New 0.17.1 std pieces are not modelled: `Io.Semaphore.waitTimeout` (a clock, like `Io.futexWaitTimeout`), `std.heap.SafeAllocator` and `std.heap.BufferFirstAllocator` (allocator implementations behind the `Allocator` vtable). The fallible spawn and `Io.Group` policies (`checkFallibleSpawnCalls`, `Air2Lean/Check.lean`) also accept 0.17.1: `Thread.spawn` and `SpawnConfig` are unchanged, and `Io.Threaded`'s `groupAsync`/`groupConcurrent`/`groupAwait`/`groupCancel` differ only by the `mutexLock` → `mutexLockUncancelable` rename (0.16.0's `mutexLock` was already uncancelable) and `@intFromEnum` → `@backingInt`.

### `posix.zig` of Zig 0.15.2 and 0.14.1

The page-mapping rows (`posix.mmap`, `.munmap`, `.mremap`, OSM-01) are qualified for both
versions. The review below compares the stock tarballs' `lib/std/posix.zig` sources with
0.16.0's. The four SHA-256 hashes are recorded in `Air2Lean/StdModels.lean` (`posixZig`).

- `mremap`: the body, the signature and `MRemapError` are byte-identical in 0.14.1, 0.15.2 and 0.16.0.
- `mmap`: 0.14.1 = 0.15.2. Against 0.16.0, only the parameter types differ:
  - `prot` is a `u32` (0.16.0: `PROT`, the target's `packed struct(u32)`);
  - `flags` is `system.MAP` (0.16.0: `MAP`, an alias of `system.MAP`).
  - The body, the libc and raw-syscall paths, the errno mapping and `MMapError` are the same. The 32 bits reach the syscall unchanged (`@bitCast(flags)`), so `Zig.Os.mmap`'s `prot`/`flags` arguments are the same bits. The one difference is that 0.15.2 passes `prot` as a plain integer, not as a packed struct.
- `munmap`: 0.14.1 = 0.15.2. Against 0.16.0, only the `else` arm differs: 0.14.1 and 0.15.2 have `else => unreachable`, while 0.16.0 panics when `std.options.unexpected_error_tracing` is set, which by default is Debug only. Under `ReleaseSafe` both are `unreachable`. OSM-01 already makes such a `munmap` `.illegal`.
- The callers differ. `heap.PageAllocator` is translated from its AIR, not trusted, so these differences are proof inputs, not premise text:
  - 0.14.1's and 0.15.2's `realloc` call `posix.mremap(memory.ptr, memory.len, new_len, …)`, with the unrounded old and new lengths. 0.16.0 passes the page-aligned lengths. `Zig.Os.mremap` already takes an unrounded old length (it compares the lengths rounded up to pages) and an unrounded new length.
  - 0.14.1 and 0.15.2 read and update `std.heap.next_mmap_addr_hint`. From 0.16.0,
    `PageAllocator` has its own `addr_hint`. The model allows any hint, including `null`.

OSM-01 covers these signatures. `checkOsCall` requires exactly `u32` before 0.16.0 and a
32-bit packed std flag type thereafter. The emitter selects the same representation using
`ZigVersion.mmapProtIsU32`. The allocator CLI tests exercise both sides of the change.
Qualification of these three calls is separate from checking the full translated page
allocator proofs over each version.
