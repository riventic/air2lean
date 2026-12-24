# Generated-program and parser fuzzing

Q01 has two seeded generators under `tests/roadmap/fuzz/`, each with a shrinker. A seed
fully determines its case for a given commit; failures reduce to a minimal reproducer.

## Malformed AIR JSON (`air_fuzz.py`)

`air_fuzz.py run BINARY --seeds N [--start S] [--save DIR]` mutates a corpus (three
in-file schema-11 seeds plus every committed `tests/golden/**/*.json` of at most 16 KiB,
sorted by path) and runs a previously built translator on each case, in emission mode and
with `--diagnostics-json`. Structural mutations delete keys or elements, swap in values of
the wrong type, perturb integers (instruction/type/global references), retag instructions
and type kinds, duplicate/swap/truncate lists, splice subtrees from other corpus files, add
keys, damage strings and nest deeply. Textual mutations truncate, cut, insert JSON
punctuation or invalid UTF-8, add a BOM, duplicate keys, inflate exponents and append
garbage. Some cases add a second corpus file.

The retag and key vocabulary comes from every committed file the corpus draws from, the ones above
16 KiB included, so a tag that only large exports use (`ceil`, `round`, `trunc_float`, `div_floor`,
the libm calls) is drawn too. One more structural mutation perturbs a number under `types`, `layouts`
or `src` (±1, doubled, halved, 0, 1, +8, +2^16): a well-formed file whose sizes, offsets, alignments,
lanes or source lines disagree with each other or with the model's encoding.

`--zig-version V` selects one version's seed set instead of the mixed corpus: the three in-file
seeds as V's schema-12 export (with the profile of one of V's committed exports, `module`
fields, a typed callee and the full pointer type) and a fourth that uses the value of a `void`
block and of a `void` call, plus V's committed compiler AIR only: the
goldens and the outputs of every fixture export manifest (`tests/roadmap/*/exports.json`,
`scripts/fixture-exports.py`) of version V. For 0.17.1 that adds the fixture exports of the
0.17 tags the goldens lack (`div_ceil`, `error_from_int`, `int_from_error`, `union_from_enum`,
`array_to_vector`). Retagging then draws from V's tags, and also from the tags that only the other
supported versions' committed AIR uses (for 0.17.1: 0.16's `bitcast`, `intcast`,
`struct_field_val`, `bool_and` and others, which a 0.17 file must not contain), and one more
mutation relabels a `zig_version` (top-level or the profile's) as another supported version.
Without the flag the corpus is the mixed one as before, except that the in-file seeds' `arg`
instructions no longer carry an `args` key, which no export writes and schema 12 rejects.

Each case must end predictably:

| Mode | Accepted outcomes |
|---|---|
| emission | exit 0 with the `-- air2lean-profile:` header and no emitter placeholder (`air2lean_emitter_placeholder "…"`, formerly `panic! "air2lean: …"`); or exit 1 with a non-empty diagnostic and the output path unchanged |
| `--diagnostics-json` | exit 0/1 with schema JSON whose `status` is `checked`/`rejected`, every `code` from the fixed vocabulary, and a rejection naming a non-skipped code |
| both | the same accept/reject decision |

Everything else is a failure: timeout (10 s), signal or other exit, a Lean `PANIC`
message, a placeholder, an untyped rejection, a partial output or mode disagreement.
A failure is shrunk with `shrink.py`: ddmin over the file list, then ddmin over JSON object
members and array elements plus node simplification/hoisting for parseable files, or
token- then byte-level ddmin for unparseable ones. Every accepted step must keep the same
failure kind and be strictly smaller, so the result is 1-minimal for these steps.
`--save DIR` writes each shrunk case as `seed-<N>/NN.json` plus `case.json`.

Committed reproducers live in `tests/roadmap/fuzz/regressions/`. Each `case.json` records
the seed, the original failure kind, the fix and `expected_exit` (written as null by `--save`; set it when committing the fix),
and the seed set's `zig_version` when it has one (the directory is then `seed-<version>-<N>`); `air_fuzz.py replay
BINARY` requires every case to pass the oracle with that exit status, and every in-file seed
(legacy and each supported version's) to be accepted, so that mutations start from accepted
input. The case directories record how the case was found: the seed set grows with the committed
exports, so a seed number names the same input only at the same commit. A case whose files are all legacy schema-11 documents without a target profile runs with
the explicit `--profile legacy-abi64-le` admission (docs/profiles.md), as a user would translate
it, so that it reaches the checker instead of ending at the profile check. The seeds found these
failure classes, each now rejected by the checker before emission:

| Shrunk reproducers | Original failure | Fix |
|---|---|---|
| `seed-582`, `seed-644`, `seed-8382` | emitter placeholder `unbound inst` | operands may not name a debug instruction (`dbg_stmt`, `dbg_var_*`, `dbg_arg_inline`, `dbg_empty_stmt`); it binds no value |
| `seed-0.16.0-314` | emitter placeholder `unbound inst` | the general rule: operands may not name an instruction without a result (`Op.hasResult`: a store, `memset`, `memcpy`, a jump, an exit, a loop, debug information). No reference in the committed exports of the four versions names one |
| `seed-6199`, `seed-8734` | `Option.get!` PANIC, exit 0 | `ptr_add`/`ptr_sub` with a non-pointer result type |
| `seed-0.15.2-103211` | emitter placeholder `unbound inst` | `ptr_slice_len_ptr`/`ptr_slice_ptr_ptr` of anything but a pointer to a slice |
| `seed-6547` | placeholder `items of a pointer without a length` | `array_to_slice` of a pointer whose pointee is not an array or vector |

The value of a `void` block also had no name in the emitter. Here the input is valid AIR, so the fix is
in the emitter (the value is `()`), and the in-file seed `builtin:void` keeps it.

`air_fuzz.py sweep BINARY --zig-version V [--per-tag N]` is the directed counterpart: every tag of V's
committed AIR (its first N instructions), with one wrong type at a time. Each operand becomes a new
parameter, and an earlier instruction, of every kind of type in the file, and the result gets every
such type. The random mutations rarely make such a pair for a rare tag: 40000 seeds found one case
of the slice-field rule above, the sweep finds it with N = 1 in about 15 seconds. `check.sh --air`
runs it first when it has a version.

Emission and diagnostics may disagree only where diagnostics mode has its own documented
input limits (`INPUT_LIMIT`, such as 1024-character function names). Emission mode has
no such limits.

## Typed Zig programs (`zig_gen.py`)

`zig_gen.py` generates a JSON AST for a Zig program with up to two globals, up to two
helper functions (some returning `error{Fuzz}!u32`) and `work(p0: u32, p1: u32) u32`.
Two profiles share one generator, typechecker, reference evaluator, renderer and shrinker.
`--profile core` (the default) is the original subset: statements cover locals of
`u32`/`i32`/`u8`/`bool`, pointers to locals and globals,
stores through pointers, `bump`/`swap` helper calls (including `swap(&x, &x)` aliasing),
a `union(enum) { a: u32, b: i32 }` with re-tagging and capturing switches, `defer` and
`errdefer` blocks, `if`, bounded `while` loops with `break`, integer `switch` and early
`return`/`return error.Fuzz`. Expressions use wrapping arithmetic, bit operations, shifts,
modulo by constants, comparisons, short-circuit logic, `@bitCast`/`@truncate`/`@intCast`/
widening casts, calls and `catch`. A test pins the core renderings of seeds 0-39 by hash,
so the seeds checked by the heavy runs keep their meaning.

`--profile wide` adds, with their own seed space:

| Feature | Constructs |
|---|---|
| `wide_int` | `u16`/`u64`/`i64` locals, arithmetic and comparisons at their own width, and a cast table (`widen`/`truncate`/`bitCast`/`intCast` between `u8`, `u16`, `u32`, `u64`, `i32`, `i64`) |
| `array` | `[4]u32` locals, indexed reads and writes (`a[(i % 4)]`), compound assignment, pointers to elements (`&a[k]`) that alias the array through `swap`/`bump`/stores |
| `slice` | `[]u32` views `a[lo..hi]` (possibly empty) that write through to the array, indexed reads and writes, `for (s) \|e\|` loops with `break`/`return` |
| `optional` | `?u32` locals from `if (c) e else null`, `orelse`, capturing `if (o) \|v\|`, reassignment |
| `struct` | `struct { x: u32, y: i32 }` locals, field reads/writes, by-value copies, pointers to fields and the pointer-taking helper `bumpP(*P, u32)` |

Indexes are side-effect free (literals and locals, never globals or calls), so Zig's unspecified
operand order between an lvalue and its right-hand side cannot affect the reference result;
every index is reduced modulo the static length, so no bounds trap is reachable.

`--profile ext` adds, with its own seed space, the constructs whose outcome may be illegal
behaviour. Each program draws its own types (`types` in the AST): three integer types of any width
from 1 to 128 bits and either signedness (half the draws at a byte, word or power-of-two edge),
one or two of `f16`/`f32`/`f64`, and the element, field and payload types of its array, struct and
optional. Every construct below is generated at every type of the program.

| Feature | Constructs |
|---|---|
| `int_width` | locals, wrapping arithmetic, comparisons and casts (`widen`, `@truncate`, `@bitCast`, `@intCast`) at `u1`..`i128` |
| `divmod` | `/` (unsigned), `@divTrunc`, `@divFloor`, `@divExact`, `@rem`, `@mod` by a run-time divisor |
| `shift` | `<<`, `>>`, `@shlExact`, `@shrExact` by a run-time count (`@intCast` of a `u32` to the `Log2Int` type) |
| `checked` | `+`, `-`, `*` and negation with their overflow checks |
| `conv` | `@intCast` to a type that may not hold the value |
| `bounds` | unreduced array and slice indexes |
| `unwrap` | `o.?` and `f() catch unreachable`; `unreachable` under a run-time condition |
| `try` | `try f()` in an error function (its `errdefer` runs, its caller catches) |
| `float` | `+ - * /`, negation, `@sqrt`, `@floor`, `@ceil`, `@trunc`, `@round`, `@abs`, comparisons, `@floatCast`, `@floatFromInt`, `@intFromFloat`, `@bitCast` to the bits |
| `alloc` | `alloc`/`free` of a slice and `create`/`destroy` of one value through `std.heap.FixedBufferAllocator` over a 64-byte buffer, freed by `defer`, at the end of the block or never, so that out-of-memory and reuse of the last allocation are reached |
| `generic` | `fn (comptime T: type, …)`, `anytype`, a `comptime` count unrolled by `inline for`, a `comptime_int` parameter and a generic struct `GPair(T)` with methods, each instantiated at the program's types |

An operation with a safety check comes guarded or unguarded. A guarded one tests its operands
first and never traps; an unguarded one traps for some operands, and then the program's outcome
for that input is the panic. The reference evaluator names the check (`std.builtin.panic`'s
member), the native harness (`driver.zig`, written beside the program) installs a panic namespace
that prints the member and goes on with the next input, and the translated `entry` must return the
`Zig.Error` that `scripts/panic-policy.tsv` assigns to that member. So an input agrees when all
three give the same value or the same check: the model is illegal exactly when the native program
panics, and with the error of that check (the table is coarser than the members: `integerOverflow`
and `integerOutOfBounds` are both `.overflow`). Operands of these operations and of every float
operation are bound to run-time locals (`var t: T = e; _ = &t;`), because Sema rejects a
comptime-known illegal operation and folds a comptime-known legal one; a folded float operation
would compare Zig's comptime arithmetic with the reference and never reach the model's.

`check.sh --control OUT_DIR` is the profile's negative control. It runs a fixed program
(`zig_gen.py control`) in which each of six operations decides the outcome of some input, requires
the unchanged translation to agree with native code, and then seeds one model bug at a time into
the translated file (`CONTROL_BUGS`: every use of an operation is rewritten into a wrong one of the
same type). Each seeded bug must elaborate and must change an outcome line:

| Seeded bug | Rewrite | Caught by |
|---|---|---|
| `add-is-sub` | `Zig.add` → `Zig.sub` | a value becomes `.overflow` |
| `divtrunc-is-divfloor` | `Zig.divTrunc` → `Zig.divFloor` | a value |
| `lt-is-le` | `Zig.lt` → `Zig.le` | a value |
| `intcast-unchecked` | `Zig.intCast … (safe := false)` | `.overflow` becomes `.illegal` |
| `elem-off-by-one` | `p.elem n i` → `p.elem n (i + 1)` | a value read from memory |
| `float-add-is-sub` | `Zig.Float.add` → `Zig.Float.sub` | a value |

A second control program (`zig_gen.py control --profile mem`, `mem_control_program`) covers unions
in memory; `--control` runs both:

| Seeded bug | Rewrite | Caught by |
|---|---|---|
| `union-tag-unchecked` | Sema's tag test `pure (t == MUTag.f)` → `pure true` | `inactiveUnionField` becomes a value |
| `union-tag-at-payload` | the tag store `Zig.store (α := MUTag) 1 (p.add k)` → `(p.add 0)` | a value read from memory |
| `extern-byte-off-by-one` | a constant member byte `(·.elem 1 (i : BitVec 64))` → `i + 1` | a value read from memory |

A bug that is not caught fails the control. That happened once while the control was written:
replacing the index of `Zig.checkIndex` by 0 changes nothing, because Sema's own bounds check
(a comparison and `throw .outOfBounds`) precedes it in the AIR; that rewrite is an equivalent
mutant and is not in the table. The reference side has its own control in `test_fuzz.py`: an
expected panic replaced by a value, or by another check's panic, is a mismatch on both sides.

What `ext` leaves out, and why:

- Illegal behaviour without a native safety check has no native outcome to compare:
  `@rem`/`@mod` of the least value by -1 (rendered with the divisor tested, result 0), an inexact
  `@shrExact` (always guarded), `@intFromFloat` of a NaN (always guarded), reads of freed or
  uninitialized memory (a freed slice is out of scope, an allocation is initialized).
- Floats stay inside the model's exact subset (docs/floats.md, `assurance/float-semantics.json`):
  no `f80`/`f128`, `@mulAdd`, `@min`/`@max`, float `@rem`/`@mod`/`@divExact` or libm functions. A NaN's
  payload and sign are not observed: `@bitCast` of a float to its bits is rendered with a NaN
  replaced by the canonical quiet NaN, and a NaN stored to memory reads back as
  `Zig.Error.unspecified` in the model (docs/floats.md, "NaN in memory"), so for an input on which
  the evaluator produced a NaN the Lean stage accepts `.unspecified` in place of the value. The
  reference arithmetic is `softfloat.py`, exact rational arithmetic with one rounding per operation.
- Allocation goes through the translated allocator (`--allocator-model translated`,
  docs/allocator-model.md), never a hand-written model: the case's `expected.json` carries the
  `scripts/translate.sh` arguments (`--filter` with the allocator's code, `--closure` of the
  module's functions). The buffer is a `[4]u128`, whose type gives it alignment 16, and `entry`
  casts its address at run time: the AIR export does not record a declared `align(N)` of a global,
  so the model places a `[64]u8 align(16)` at any address (`collectGlobals` in
  `Air2Lean/Emit.lean`), and allocation offsets would then depend on the placement.
- Threads: they are the `conc` profile's (below).

`--profile lang` extends `ext` (same harness, inputs and illegal-behaviour rules; its own seed space)
with the remaining language families the translator accepts. Its program also draws a packed
struct's two narrow integer fields, a vector's length (2-6) and lane type, a tuple's item types, a
matrix's shape (up to 3x3 of the element type), a bare union's field types and a sentinel array's
length; globals may be `u8`, `u16`, `u64` or `i64` too.

| Feature | Constructs |
|---|---|
| `packed` | `packed struct { a, b: bool, c }` locals, field reads and writes, field pointers (bit pointers) stored through, `@bitCast` to and from the backing integer |
| `vector` | `@Vector(N, T)` locals, wrapping lane arithmetic, `@splat`, lane reads and writes, `@reduce` (`Add`, `Mul`, `Min`, `Max`, `And`, `Or`, `Xor`), comparisons reduced with `And`/`Or` |
| `tuple` | `struct { T0, T1 }` locals, item reads, writes and item pointers |
| `enum` | `enum(u8) { a, b, c, d = 9 }` locals, `@enumFromInt` guarded or not (`invalidEnumValue`), `@intFromEnum`, exhaustive switches with multi-tag prongs |
| `errset` | `error{ Fuzz, Other }`: `return error.Other`, `catch \|err\| switch (err)`, error-union locals read with `if (eu) \|v\| … else \|err\| switch`, `try` relays the error by name |
| `recursion` | a generic recursive `rec(T, n, x)`, mutually recursive `even`/`odd`, an error-returning recursive `rdown` with `try` |
| `multidim` | `[R][C]T` locals, element reads and writes, row pointers, a nested `for` over a copy |
| `labels` | `continue`, `break :label`/`continue :label` of an enclosing `while`, labelled blocks left by `break :label` (their defers run), labelled block expressions |
| `bitops` | `@popCount`, `@clz`, `@ctz`, `@bitReverse`, `@byteSwap`, `+\|`, `-\|`, `*\|`, `<<\|`, `@min`, `@max`, `@abs` |
| `overflow` | `@addWithOverflow`, `@subWithOverflow`, `@mulWithOverflow`: the wrapped result or the bit |
| `optptr` | `?*T` locals from `if (c) &x else null`, `if (p) \|q\|` with stores through `q`, `p.?.*` (`unwrapNull`) |
| `bare_union` | `union { a: A, b: B }` locals re-assigned whole; reading a field panics unless it is active (`inactiveUnionField`) |
| `memcpy` | `@memcpy` between ranges of arrays, of one array too (`memcpyAlias` when they overlap), `@memset` |
| `fnptr` | `(if (c) &f else &g)(args)` over generated functions of one signature |
| `sentinel` | `[N:0]u8` locals, reads of the sentinel position, `a[0..hi :0]` (`sentinelMismatch`) |
| `arena` | `std.heap.ArenaAllocator` over its own fixed buffer, freed by `deinit` (the allocation does not fail) |
| `atomic` | `@atomicRmw` (all nine ops), `@atomicLoad`, `@atomicStore`, `@cmpxchgStrong` with every ordering Zig accepts, on locals and globals of 8 to 64 bits |
| `switch_items` | switches on `u8` with item lists and ranges, and on enums |

An atomic op makes the translated function concurrent (`Zig.ConcM`). Its `entry` runs under the
scheduler (`Zig.Sched.run`) with two schedule oracles; the program has one thread, so both must give
the same outcome (`FUZZ`/`FUZZALT` lines), and that outcome is compared as for any other entry.
`for` over the matrix is rendered over an explicit copy, so that the loop's view of a matrix the
body writes does not depend on how a version lowers `for` over an array value.

`--profile mem` is `lang` plus unions in memory, in a seed space of its own so that `lang` programs
(and the `lang` campaign records) stay unchanged. Its program also draws the two payload types of
`const MU = union(enum) { a: A, b: B, n }` and the width N (2-32) of `const PU = packed union { x:
uN, y: iN }`; `const XU = extern union { w: u32, h: [2]u16, b: [4]u8 }` and `const MS = struct { k:
u8, u: MU }` are fixed.

| Feature | Constructs |
|---|---|
| `union_mem` | `MU` locals, `MS.u` struct fields and `[2]MU` items: whole writes (the payload computed first, through a temporary), field writes `u.a op= e` and reads `u.a` (tag checked first, `inactiveUnionField`), `u == .a`, switches with value captures |
| `union_ptr` | `*MU` to any of these places, used as the place; payload pointer captures `.a => \|*p\| p.* op= e`; field pointers `&u.a` (tag checked) used as any `*A` |
| `extern_union` | `XU` written and read through `w`, `h[i]` and `b[i]` and through pointers to them (little-endian on both targets) |
| `packed_union` | `PU` written and read through `x` and `y`. From 0.17, for a width with padding bits (N not 8, 16 or 32), the member of the other sign is a poison value when the top bit is set ([BUG-4](architecture-audit/enc-exactness.md)): the reference accepts any native outcome of that input and requires `Zig.Error.unspecified` in the model |

A union with a live field pointer is not written whole (the checker pins it for the pointer's
block): afterwards the pointer would reach another member's bytes, which the reference does not
model.

`--profile conc` adds threads to the `lang` families, in its own seed space. `work` contains one or two
fork-join blocks (at top level, in an `if`, a loop or a labelled block, or once more inside a
thread). A block fills a shared struct, a local or a global, spawns one thread per task with
`std.Thread.spawn`, optionally runs the last task itself, joins the threads in either order and folds
everything they left behind into its value.

The harness compares one value per input, so a block's value must not depend on the schedule. That holds
by the form of the shared data, and the checker rejects a program that breaks a rule:

| Feature | Constructs | Why every schedule gives one value |
|---|---|---|
| `spawn`, `inline_task`, `nested_spawn`, `shared_global` | 1-3 tasks with up to two run-time arguments; each returns a `u32` into its own item | read after the joins |
| `atomic_cell`, `cas_loop` | `@atomicRmw`, `std.atomic.Value` and a `@cmpxchgWeak`/`Strong` loop on integers of 8-64 bits, every ordering | the updates of one cell commute (add/sub, and, or, xor, max, min), and no task keeps an old value |
| `mutex`, `rwlock`, `semaphore`, `spinlock` | `std.Io.Mutex`, `RwLock` (shared and exclusive) and `Semaphore` (before 0.16 `std.Thread`'s), and a spin lock of `@atomicRmw(.Xchg)`; released by `defer` or at the end; a second lock inside | guarded updates commute too; locks nest in one order, so there is no deadlock |
| `lock_pair` | two variables moved in opposite directions under a lock | a reader under the lock sees their constant sum; a torn read does not |
| `publish` | a plain write, then a release store of a flag; a reader loads the flag with acquire | the reader takes the difference to the known value, 0 either way |
| `event` | `std.Io.Event` (before 0.16 `std.Thread.ResetEvent`), set after a publication | only tasks after the publishing one wait |
| `claim` | tasks compete for a word with `@cmpxchgStrong` | the number of winners is counted, not who won |
| `own_slot` | a pointer to the task's own item of a shared array | no other thread uses it |
| `threadlocal` | a `threadlocal var`, in half of the programs | each thread has its own |

The model checks more than the value: a missing acquire or release is a data race, which it reports as
`.illegal`. The native harness runs every input 20 times and the model under 24 pseudo-random schedules
(`Zig.Sched.run`, a different burst length for each four); every distinct outcome is printed and
compared. When more than one thread panics on an input, the outcome is whichever comes first, so
each of those checks is accepted on both sides (`"also"` in `expected.json`), and nothing else is. A
panic ends the native process, because the other threads cannot be stopped (`FUZZSTOP`), and the
harness goes on with the next input in a new one. A deadlock ends as a timeout after 120 s
(`FUZZEXIT 124`), a mismatch. This is a sample of schedules, not a proof over all of them.

Relaxed atomics in load-buffering shape need premise ORD-02. Half of the programs use every ordering and
are translated with `--assume-no-lb`; the others have no relaxed read and need no premise.

`check.sh --control` plants five bugs in the translation of a fixed `conc` program; each one must change
an outcome under some schedule:

| Seeded bug | Rewrite |
|---|---|
| `atomic-add-is-sub` | `RmwOp.add` → `RmwOp.sub` |
| `publish-relaxed` | a release store becomes relaxed |
| `lock-relaxed` | taking a free mutex no longer acquires |
| `join-dropped` | `Zig.joinC` → `pure ()` |
| `threadlocal-shared` | every thread gets the main thread's instance |

What `conc` leaves out: IO other than the locks; `std.Io` futures and groups; conditions on their own;
timeouts and cancellation; detached threads; and allocation inside a thread (the program's fixed-buffer
allocators are not thread-safe). Arguments of a thread are run-time values, because
`std.Thread.spawn(.{}, f, .{&global})` with a comptime-known item has a `comptime` tuple field, which
the translator rejects ([aggregate casts](aggregate-casts.md)).

The reference outcomes of `ext` and `lang` follow the safety checks of the Zig version under test
(`zig_gen.py emit --zig-version`, default `AIR2LEAN_ZIG_VERSION`, which `--campaign` sets). Zig
0.14.1 checks three operations differently (`LEGACY_CHECKS`): `@intCast` out of range panics
`negativeToUnsigned` below an unsigned destination's least value and `castTruncatedData` otherwise
(the LLVM backend's `intcast_safe`), where later versions panic `integerOutOfBounds`; `<<|` panics `shiftRhsTooBig` for a count of the width or more when the width
is not a power of two, where later versions saturate; and `@intFromFloat` converts before it
checks, so an integer part out of range is a poison value that the optimizer may pass on unchecked
(natively another check fires later, or the harness crashes). Such an input is unchecked illegal
behaviour: any native outcome is accepted, the model must say `.illegal` (docs/floats.md,
`int_from_float`). A harness that crashes is accepted only at such an input (`FUZZEXIT`).
`zig_gen.py harness` then starts it again after that input (the harness takes its first input as
an argument), so every other input still gets its own native outcome. Each run prints `FUZZSTART
<input>` before it runs an input: a run that ends before its marker (killed at start-up) ran no
input and is a mismatch, even where its first input is illegal. Every input needs exactly one
outcome or a recorded crash, in order. Only native runs may restart. A missing model outcome
always fails verification.

The profiles share these parts:

- `typecheck` states the generator's invariants: lexical scope, types, no shadowing,
  immutable parameters, Zig's unused-local, never-mutated and unreachable-code rules,
  bounded loops, `break` only in loops, no exits from `defer`, `errdefer`/errors only in
  error functions and calls only to earlier functions.
- `evaluate` is the reference semantics: wrapping integers, left-to-right operands,
  compound assignments that load their target first, LIFO `defer`, `errdefer` only on an
  error return and return values computed before defers run. `entry(a, b)` resets globals,
  calls `work` and XORs the final globals into the result, so cleanup effects are observed.
- The renderer chooses `var`/`const` and `_ = x;` from actual references, and emits a Zig
  `test` comparing `entry` with the reference results for four fixed inputs.
- `shrink` is a greedy fixpoint over AST reductions: drop functions/globals (with their
  calls or reads replaced by literals), delete statements, splice nested blocks
  into their parent, drop switch arms or `else` blocks, replace expressions and locals with
  literals or subexpressions, and reduce loop bounds; for `conc` also drop threads, shared
  data and arguments, and replace a block by one nested in it. Only well-typed, strictly smaller
  candidates that still fail are kept; the result is 1-minimal for these reductions unless the
  probe or time limit ends it earlier. The rendered source of a shrunk case then loses every
  declaration that nothing uses (`prune_source`), so what is left is a short Zig file.

## Running

```sh
tests/roadmap/fuzz/check.sh --light [SEEDS]          # unit tests + generator invariants; no tools
tests/roadmap/fuzz/check.sh --air .lake/build/bin/air2lean [SEEDS] [SAVE_DIR] [ZIG_VERSION]
python3 scripts/build-guard.py --cwd "$PWD" --report /tmp/q01.json --log /tmp/q01.log \
  --timeout 3600 --rss-mib 12000 -- \
  env AIR2LEAN_ZIG_NATIVE=zig AIR2LEAN_ZIG_AIR=zig-air-0.16.0/bin/zig \
  tests/roadmap/fuzz/check.sh --heavy /tmp/q01-heavy 0 5
tests/roadmap/fuzz/check.sh --heavy OUT_DIR START '' conc      # no COUNT: seeds for about a minute
tests/roadmap/fuzz/check.sh --heavy OUT_DIR START COUNT ext   # same environment; also for the two below
tests/roadmap/fuzz/check.sh --control OUT_DIR                  # ext, mem, conc: every seeded model bug is caught
tests/roadmap/fuzz/check.sh --regressions OUT_DIR              # committed generated-program reproducers
tests/roadmap/fuzz/check.sh --native OUT_DIR START COUNT lang  # native stage only (AIR2LEAN_ZIG_NATIVE)
python3 scripts/build-guard.py --cwd "$PWD" --report R.json --log R.log --rss-mib 12000 --timeout 86400 -- \
  bash tests/roadmap/fuzz/check.sh --campaign OUT_DIR 0.16.0 lang 0 250   # a version's compilers, chunked
```

`--campaign` looks up the version's stock and patched compilers (`scripts/cas.py host-zig`,
`scripts/zig-air.sh`), runs `--heavy` in chunks of the cap without shrinking, and writes
`OUT_DIR/summary-<version>-<profile>.txt`; failing seeds are shrunk afterwards one by one.

`--light` runs `test_fuzz.py`, which uses synthetic oracles to check generator
determinism, oracle classification, shrinker 1-minimality and the reference semantics, and
generates 300 typed programs. `--air` replays the committed regressions, runs the type sweep of the given
version and then fuzzes the given number of seeds (default 200). `--heavy` runs each seed in stages: native `zig test` of the
rendered program (Zig against the reference evaluator), `scripts/translate.sh` (AIR export,
translation and Lean elaboration), then `#guard` checks of the translated `entry` against
the same reference values (`zig_gen.py lean-checks`). The first failing stage is shrunk
over the AST with that stage as the oracle (`check.sh --reproduces`), and the minimal case
is written to `OUT_DIR/shrunk-<seed>/`. The heavy mode runs compilers and Lean sequentially; wrap it in one
build guard. An `ext` seed's native stage runs on the host; with `AIR2LEAN_FUZZ_X86_IMAGE` set to
any `linux/amd64` Docker image without an `ENTRYPOINT` it also runs the harness built for x86_64-linux, the translation's
target, in a container (docs/rosetta.md).

A shrunk generated program that is kept is committed as `regressions/zig-<profile>-<seed>[-note]/`:
`program.json` (the AST; `zig_gen.py case PROGRAM.json OUT_DIR` writes its case files) and
`case.json` with the classification (`translator`, `model`, `upstream-zig` or `generator`) and
`expected_failure`, the failing stage and normalized error, or `null` once it is fixed.
`check.sh --regressions OUT_DIR` runs each one and fails when the result differs from the record,
so a fix has to update the record and a fixed bug cannot come back unnoticed.

CI runs `--light` (all profiles) on every job, `--air` with 1000 seeds of the mixed corpus and 1000 of
the default version's seed set (`scripts/compat.py default`) against the built translator, and `--heavy`
over seeds 0-2 of the `core`, `wide`, `ext`, `lang` and `conc` profiles in the full 0.16.0 job, which also
runs `--control` and `--regressions`; the 0.17.1 `lean` job runs both too, with `mem` seeds 0-2 and 287. Larger ranges are a manual job (`--campaign`).

Every run is bounded:

| Limit | Default | Variable |
|---|---|---|
| time in which `--heavy` without `COUNT` starts new seeds (a started seed is finished) | 60 s | `AIR2LEAN_FUZZ_SECONDS` |
| `COUNT` of one `--heavy` | 50 | `AIR2LEAN_FUZZ_HEAVY_MAX` |
| one native compiler, harness or Lean check run | 900 s | `AIR2LEAN_FUZZ_STAGE_TIMEOUT` |
| one stage of `scripts/translate.sh` (the first one builds `ZigLean` on a fresh tree) | 3600 s | `AIR2LEAN_STAGE_TIMEOUT` |
| native runs of one seed's inputs | 120 s | none (`HARNESS_TIMEOUT`) |
| shrinking one failure | 150 probes and 900 s | `AIR2LEAN_FUZZ_SHRINK_BUDGET` (0: off), `AIR2LEAN_FUZZ_SHRINK_SECONDS` |

Each stage runs in its own process group ([safe output](safe-output.md)). A time limit, `^C` or `TERM`
stops that group, so an interrupted run leaves no compiler, harness or Lean process behind. A shrink step only counts if the failure keeps the same normalized
first error (`check.sh --reproduces CASE STAGE SIG`), so shrinking cannot drift to another bug.

## Heavy differential run (seeds 0-39)

Commit 9f39e808 plus this change; macOS aarch64; stock Zig 0.16.0 for native tests, patched
`zig-air-0.16.0-v1` exporter (zig-unlocked sha256 8b4be884bf62095a...), Lean v4.34.0;
`check.sh --heavy OUT 0 40` under `build-guard.py` lane C. 40 seeds: 37 pass all three stages
(native test, translation, and `#guard` of `entry` on four inputs equal to native results).
A negative control (corrupted expected value) is rejected by Lean. 3 seeds failed at translation
(Lean did not elaborate Gen.lean); all were one translator bug, since fixed:

| Seeds | Stage | Triage |
|---|---|---|
| 18, 19, 39 | translate (Gen.lean elaboration) | FIXED: a comptime-known tagged-union local whose address is taken becomes a constant global. Sema points its live uses at the global and leaves its dead `alloc` and stores as `bitcast`s of address 0; the translator emitted those placeholders as `Zig.ptrFromAddr 0`, an integer-to-pointer `bitcast` did not mark the function as using memory, and the global's type had no `Zig.Enc` instance. It was not a wrong pointer. Canon now drops the dead placeholders (a placeholder that is still read is rejected), `@ptrFromInt` counts as memory use and every function's global types get `Zig.Enc` when `mem0` exists. Regression: `tests/roadmap/const-locals/` (`fuzz_s19.zig`). Seeds 18, 19 and 39 pass `check.sh --heavy` after the fix. |

Harness bugs found and fixed by the run: generated names `u<N>`/`i<N>` shadow Zig primitive
types (renamed `un<N>`/`lp<N>`); the old `zig-air-0.16.0` exporter predates pointer constants
(stale tool, not a harness bug: use a current patched build); shrinking accepted any failure at
the same stage (now matched on the normalized error) and had no cap.

## Heavy differential run, larger ranges (batch A)

Commit of this change on macOS aarch64; stock Zig 0.16.0 native tests, a freshly built patched
0.16.0 exporter (zig-patch of that commit), Lean v4.34.0; `check.sh --heavy` under `build-guard.py`.

| Profile | Seeds | Result |
|---|---|---|
| core | 40-139 (100) | all pass native test, translation and the `#guard` values |
| wide | 0-99 (100) | all pass the same three stages |

A corrupted-expectation control on a wide seed is rejected by Lean. The malformed-AIR fuzzer ran
20000 further seeds (10000-29999) against the built translator: 0 failures (CI runs seeds 0-999).
The wide profile found no new translator bug in this range; its value is regression coverage of
wide integers, array/slice/optional/struct lowering and element/field pointer aliasing. Larger ranges
remain a manual command (`AIR2LEAN_FUZZ_HEAVY_MAX` caps one invocation at 50 by default).

## Heavy differential run, `ext` profile

Branch `claude/q01-fuzz` at b974b8c78 (the generator of this change), Lean v4.34.0, stock and
patched compilers of each version, `check.sh --heavy OUT START COUNT ext` under `build-guard.py` on
the Mac with `AIR2LEAN_FUZZ_X86_IMAGE=debian:12`. Every seed's native stage ran twice, on
aarch64-macos and, built for x86_64-linux, in the `linux/amd64` container; the translation is
always of the x86_64-linux export. Each seed is compared on eight inputs.

| Zig | Native hosts | Seeds | Result |
|---|---|---|---|
| 0.17.1 | aarch64-macos, x86_64-linux | 0-99 (100) | all pass the native, translation and Lean stages |
| 0.16.0 | aarch64-macos, x86_64-linux | 0-99 (100) | all pass |
| 0.17.1 | aarch64-macos, x86_64-linux | 100-199 (100) | 98 pass; seeds 108 and 140 are not translated (below) |
| 0.16.0 | aarch64-macos, x86_64-linux | 100-199 (100) | 98 pass; seeds 108 and 140 are not translated (below); shrink budget 12 |

Runs of earlier generator revisions (up to e9f643f6a) do not count for these seeds: the seed space
changed when float operations became run-time operations.

Of the 800 outcomes of 0.17.1 seeds 0-99, 371 are values and 429 are panics; every safety check of
the table above occurs in seeds 0-299 (`check.sh --light` prints the counts). `check.sh --control`
passed on both versions, again after merging `main` on 2026-12-08: all six seeded model bugs are caught.
`check.sh --regressions` passes on both 0.17.1 and 0.16.0. A recorded heartbeat rejection names
the pass as `PASS`, because the pass that runs out differs by version (seed 127's program failed in
`whnf` on 0.16.0 and in `«LCNF»` on 0.17.1).

After merging `main` (3b8ec4e4e) the control, the regressions and `ext` seeds 0-11 were run again
on both versions with both native hosts: the control catches all six bugs on both, seeds 0-11 pass
on both, and the three reproducers pass (below). Seeds 0-199 were not repeated on the merged tree.

No input gave a value or a check in the model that differs from the native one, on either host.
Three programs are not translated, and two harness bugs were fixed before the runs above:

| Seed | Symptom | Triage |
|---|---|---|
| 108, 140 (0.17.1), 127 (generator e9f643f6a, 0.17.1 and 0.16.0) | `scripts/translate.sh` step 4: `(deterministic) timeout at «LCNF simp»` (or `«LCNF compiler»`, `«LCNF check»`), `maximum number of heartbeats (200000) has been reached` in `def work`, then `entry` depends on a noncomputable `work` | TRANSLATOR, fail closed, not a mismatch: one generated function of about 190 lines of Zig becomes one definition of 1000-1750 lines, and Lean's code generator exceeds the default budget. Nothing is mis-modelled: the translation is rejected. Seed 127's file elaborated with `-DmaxHeartbeats=400000` (not with 220000) and then agreed with native code on all eight inputs. Kept as `regressions/zig-ext-108`, `zig-ext-140` and `zig-ext-127-old`; a size threshold does not shrink far (150 probes took seed 108 from 6945 to 6301 bytes of AST). The runs above were made before `main` of 2026-12-08 was merged. After that merge (3b8ec4e4e) `check.sh --regressions` reported the three programs as translating and passing on 0.17.1 and 0.16.0, so the records are now `"expected_failure": null` and the three are ordinary differential tests of all eight inputs against native code. |
| 3 (first generator) | native: two `alloc(i121, 2)` fit the 64-byte buffer; model under `mem0 .fresh`: the second is out of memory (`ok 75` for `ok 2654435760`) | GENERATOR: the buffer was `var fuzz_buf: [64]u8 align(16)`. The AIR export does not record a declared alignment, so the model's block has the type's alignment 1 and the fresh placement puts it at an address that is not a multiple of 16; the allocator then pads. The model is not wrong: a theorem holds for every placement, the native one among them, but one `#eval` shows one placement. The buffer is now a `[4]u128`. A program whose behaviour depends on a declared `align(N)` of a global can therefore not be compared by evaluation; recording the declared alignment in the export would close that gap. |
| every seed without an allocation | `scripts/translate.sh`: `unexpected argument:` | HARNESS: `check.sh` passed an empty argument for an empty `translate_args` list. |

Larger ranges are a manual command; CI runs `ext` seeds 0-2, the control and the committed
reproducers.

## Zig 0.17.1 campaign follow-up

The earlier `core` run on p0 covered seeds 0–96. The remaining seeds 97–99 passed on
the Mac at `19a400579`. All 100 `wide` seeds 0–99 passed on the Mac with the campaign
started at `9680b8377`. The linked-list export change during that run affects only
the `lang` arena cases. Neither run on the Mac had a missing result.

## Heavy differential run, `lang` profile

`check.sh --campaign` on the x86_64-linux build hosts (arc, p0), each version's stock and patched
compilers, eight inputs per seed. "fail closed" = the translator rejects the program with the
diagnostic of its class (below); no seed gave a native/model mismatch.

| Zig | Profile, seeds | Commit | ok | fail closed | Other |
|---|---|---|---|---|---|
| 0.17.1 | lang 0-287 | d7364f46b, 12ca5271b | 285 | LB 56 102 268 | F2/F3 seeds fixed, rerun ok (193 at fa97cec15); tuple 65 86 256 260 271 rerun ok (12ca5271b, L07) |
| 0.17.1 | lang 288-399 | fa97cec15, 12ca5271b | 110 | LB 293 300 | tuple 299 340 rerun ok (12ca5271b) |
| 0.17.1 | lang 400-499 | bc9673785, 12ca5271b | 97 | LB 405 453 499 | tuple 411 rerun ok (12ca5271b) |
| 0.16.0 | lang 0-399 | d7364f46b, 12ca5271b | 395 | LB 56 102 268 293 300 | tuple 65 86 256 260 271 299 340 rerun ok (12ca5271b) |
| 0.15.2 | lang 0-49 | fa97cec15 | 26 | FBA 24 | |
| 0.15.2 | lang 50-99 | 4822af0cd | 38 | arena 50 61 62 91 92 94 95 97 98; tuple 65 86; LB 56 | follow-up below |
| 0.15.2 | ext 0-24 | fa97cec15 | 11 | FBA 14 | |
| 0.15.2 | ext 25-49 | 4822af0cd | 25 | | |
| 0.14.1 | lang 0-99 | fa97cec15, c89dc0000 | 54 | FBA 42; tuple 65 86; LB 56 | 16 (below) |
| 0.14.1 | ext 0-49 | fa97cec15, c89dc0000 | 24 | FBA 26 | |

Classes: tuple = `a tuple in memory (type N): the model encodes a tuple's storage only in a Zig
≤0.16 representation @bitCast of an array item` (L07); LB = `a relaxed atomic read followed by a
relaxed atomic write to another location (load buffering) is outside the model` (premise ORD-02,
opt-in `--assume-no-lb`); FBA = `heap.FixedBufferAllocator.allocator: inconsistent shared type
'mem.Allocator'` (the pre-0.16 exporter writes `mem.Allocator.VTable` without a layout in some
files; M02); arena = `the callee 'heap.arena_allocator.ArenaAllocator.init' has no AIR file`, a
harness bug. Before 0.16 the arena lives in `heap/arena_allocator.zig` and delegates to a
linked list. The filter in `write_case` now includes both the arena and the list declaration
for each older version (`ARENA_FILTERS`). The
tuple seeds of 0.17.1 and 0.16.0 translate and agree with native code since tuples in memory are
modelled on every version (#1146). The 0.14.1 rows were first run with the newest version's reference; their native-stage
failures, except lang seed 16 (below), were reference deltas (`LEGACY_CHECKS`) and were rerun with
the fixed reference. Seed 16 still fails the native stage on 0.14.1: the binary disagrees with the
reference, not with the model.

The follow-up selected seeds 50, 61, 62, 65, 86, 91, 92, 94, 95, 97 and 98.
On 0.15.2, all 88 native and Lean outcomes agreed on the Mac. The generator at
`7aeca27ef` includes the linked-list helpers in the arena export. The Zig sources and
native drivers matched the first run byte for byte. The translator from #1171
(`ca4f68a36`) accepts the recursive node type while still checking error storage.

On 0.14.1 in a Linux ARM container on the Mac, all 88 native and Lean outcomes agreed.
The nine arena cases used the generator at `7aeca27ef` and translator at `ca4f68a36`
(#1171). The two tuple cases additionally used the normalization change from `95b866872`
(#1204). The older compiler leaves unread field addresses based on a byte-valued
placeholder for an allocation it resolved at compile time. The normalizer retains the
byte and checks that no live instruction needs the removed addresses.

0.14.1 lang seed 16, shrunk: `const sa: [1:0]u8 = .{x}` with a comptime-known `x`, then
`sa[0..n :0]` with a run-time `n = 1`. The 0.14.1 binary panics `sentinelMismatch` (it reads a
sentinel byte that is not 0); 0.15.2, 0.16.0 and 0.17.1 do not. The 0.14.1 model gives
`Zig.Error.unspecified` on exactly those inputs (the sentinel read is undefined in its AIR
constant), so it claims no value there: not a mismatch. The 0.17.1 model and binaries agree.

The malformed-AIR fuzzer ran 2500 seeds on each of 0.17.1, 0.16.0, 0.15.2 and 0.14.1 and 2500 on
the mixed corpus (p0, bc856d3b0): 0 failures.

## Heavy differential run, `conc` and `mem` profiles

`check.sh --campaign` on x86_64-linux, eight inputs per seed. No seed gave a native/model mismatch. The
ranges of the older versions are short.

| Zig | Seeds | Commit | ok | fail closed |
|---|---|---|---|---|
| 0.17.1 | conc 0-9; 24 | c15273aa4; 47000537f | 11 | |
| 0.17.1 | conc 25-124 | 4ffe64412 | 100 | |
| 0.17.1 | mem 0-99 | 4ffe64412 | 99 | LB 75 |
| 0.17.1 | mem 0-59, 100-159 | 8ed32969f | 120 | |
| 0.16.0 | conc 0-2 | c15273aa4 | 3 | |
| 0.15.2 | conc 0-4 | 47000537f | 5 | |
| 0.14.1 | conc 0-5 | c15273aa4 | 0 | threadlocal 0-4; assembly 5 |
| 0.14.1 | conc 7 8 9 14 16 20 | 47000537f | 6 | |

The second 0.14.1 row holds seeds chosen for having neither construct. Classes: LB as above; threadlocal = 0.14.1's
AIR does not say which address is a `threadlocal`'s; assembly = the pause instruction of
`std.atomic.spinLoopHint`, which the 0.14.1 exporter does not decode. On 0.15.2 the first run of seeds
0, 2 and 4 failed in the harness (it did not recognize an `entry` that takes the OS environment);
the table has the rerun.

`--control` passes on 0.17.1 (Mac) and 0.16.0 (p0): all 14 seeded bugs are caught. As a check of the
shrinker on a real rejection, `lang` seed 56 (load buffering) went from a 117-line Zig file to 23
lines within 80 probes and 300 s, still with a relaxed load followed by a relaxed store.

## Limits

The JSON oracle detects crashes, placeholders and inconsistent diagnostics. It does not
decide whether an accepted mutated input is semantically correct, and an accepted input with an
operand of a wrong type can be Lean text that does not elaborate. The corpus is a
committed snapshot, so changing goldens changes what a seed generates. Reproduce a run with
the same commit. The Zig generator covers a
deliberately small subset: the `core` and `wide` profiles are free of illegal behaviour, and `ext`
generates only illegal behaviour that a native safety check reports (see its exclusions above);
`lang` adds the families of its table. `conc` generates threads, but only programs whose result does
not depend on the schedule, and it samples schedules; programs with a schedule-dependent outcome
belong to `scripts/diff.sh` (`tests/diff/ScheduleSearch.lean`). No profile does IO beyond `std.Io`'s
locks and events. The translator rejects relaxed atomics in load-buffering shape (premise ORD-02) on some seeds, fail
closed (run tables above). A
native-stage failure can be a generator or evaluator bug rather than a translator bug.
