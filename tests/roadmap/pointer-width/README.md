# Parameterized pointer width (T02)

One source, `pointer_width.zig`, exported with the repository's patched Zig 0.16.0 for
`wasm32-freestanding`, `wasm32-wasi` (`-target`) and `x86_64-linux -mcpu=baseline`
(`air/0.16.0/<target>/`). The wasm32 profiles record `pointer_bits: 32` and the
exporter's real wasm32 layouts: 4-byte pointers, 8-byte slices, a 12-byte `View`
(`{ *u32, []u32 }`) with its slice at offset 4. The x86_64 export keeps the 64-bit
layouts (8, 16, 24 bytes). `reject.zig` holds wasm32 operations that remain 64-bit only.

The exports carry the code of the `std.mem.Allocator` wrappers that `zeros` and `release` call, and
the translation leaves the vtable's entries open (`--allocator-model translated`,
[interfaces.md](../../../docs/interfaces.md)).

The translator selects `Zig.PtrWidth` from the profile (`docs/generated-code.md`
§Pointer width). `PointerWidth/<Wasm32|Wasi|X64>/Gen.lean` are the retained
translations; the x86_64 one uses the unchanged 64-bit runtime terms.

`PointerWidth/Proofs.lean` proves, for the wasm32 and the x86_64 translation of the same
functions: `byteCount` (`@mulWithOverflow(n, 4)`) is null exactly when `4 * n ≥ 2 ^ bits`;
`succ` overflows exactly at `2 ^ bits - 1`; `at` is bounds-checked against the slice length;
`zeros` (`alloc(u32, n)`) is `error.OutOfMemory` when `4 * n ≥ 2 ^ bits`, for every allocator and
before it is called, so `n = 2 ^ 30` fails only on wasm32 (`zeros_overflow_*`, and `_returns_*`: under
a stack budget the run returns); and a stored `View`
has 12 (wasm32) or 24 (x86_64) bytes, with `restLen` and `setFirst` reading the slice length
and the pointer at their target offsets. `ZigLean/Mem/WidthLemmas.lean` proves the encodings
of both widths round-trip and that every `.w64` definition is the 64-bit model.

`PointerWidth/Rules.lean` proves `copy4` (the length check, the `@memcpy` aliasing check through
`&d[4]`, `&s[4]` and `ptrLe`, then `@memcpy`) for the wasm32-freestanding, wasm32-wasi and
x86_64-linux translations with `fsym`: the library's rules about lengths, indices, item pointers
and byte counts are stated for a `usize` of any width (`ZigLean/Mem/Width.lean`'s `elemOf`,
`memcpyOf`, …), their 64-bit forms are instances. `check.sh` shows that with a 3-byte source
none of the three proofs goes through. A full-state theorem carries ORD-06; wasm32 is qualified
for it (`assurance/premises.json` `memory_model.targets`) only for an export whose CPU lacks the
`atomics` feature, which the target binding checks on the profile header's `features`.
`test_memory_model.py` translates the default-CPU wasm32 exports (admitted) and
`air/<version>/pointer_width/wasm32-atomics/` (`-mcpu=lime1+atomics`, rejected) of every
version. `check.sh --native` backs the condition: `wasm_threads.py` finds no shared memory, no
wasi-threads interface and no atomic instruction in the linked default-CPU modules with
`atomics.zig`'s ops (`atomics_native.zig` for wasm32-wasi, `atomics_export.zig` for
wasm32-freestanding), finds both in the `+atomics --shared-memory` controls, and Zig refuses
`--shared-memory` without `atomics`.

Zig 0.17.1, 0.15.2 and 0.14.1 exports of `pointer_width.zig` (`air/<version>/pointer_width/<target>/`)
and the 0.17.1 export of `reject.zig` (`air/0.17.1/reject/wasm32-freestanding/`) are declared in
`exports.json`, as the 0.16.0 ones are. `PointerWidth/<V>/<Wasm32|Wasi|X64>/Gen.lean` are their translations, and
`PointerWidth/<V>/Proofs.lean` is `PointerWidth/Proofs.lean` one namespace deeper
(`scripts/fixtures.py instance … --subst PointerWidth=PointerWidth.V0_17_1`): the 0.16.0 file
stays the written one because the T05 wasm-correspondence claims name its theorems.

`names.zig` (`@tagName` of an exhaustive and a non-exhaustive enum, `@errorName`, a byte read
through a name) is declared in `exports.json` for Zig 0.17.1, 0.16.0, 0.15.2 and 0.14.1 and the
same three
targets (`air/<version>/names/<target>/`, pinned by `exports.lock.json`). A name is a
`[:0]const u8` into a static block of `mem0`: `Zig.Slice32` on wasm32, `Zig.Slice` on x86_64.
`PointerWidth/Names/V0_17_1/Proofs.lean` proves for all three translations that the returned
length is the name's byte count, the bytes read through the slice are the name, index `len`
reads the sentinel and `len + 1` is out of bounds, and an unnamed non-exhaustive value panics;
`V0_16_0/Proofs.lean`, `V0_15_2/Proofs.lean` and `V0_14_1/Proofs.lean` are the same file for
those versions' translations (`scripts/fixtures.py instance`). Zig 0.14.1's `@errorName` reads
out of bounds for an error code of 2^15 or more, so its translation needs the export's error
table (`error-table.air2lean`); without it the translator rejects the function (`test_cli.py`).

`c_ints.zig` covers the C integer types and the pointer-sized integers of the three profiles
(`exports.json`: Zig 0.17.1, 0.16.0, 0.15.2 and 0.14.1, `air/<version>/c_ints/<target>/`): a checked increment
of each of `c_char`, `c_short`, `c_ushort`, `c_int`, `c_uint`, `c_long`, `c_ulong`,
`c_longlong`, `c_ulonglong` and `isize`; `@mulWithOverflow` on `c_ulong`; `isize` negation; the
`c_long` → `c_int` narrowing (the same width on wasm32, a checked truncation on x86_64), the
`c_int` → `c_long` sign extension and the `c_long` → `c_ulong` bit cast; `c_longdouble` addition
(`f128` on wasm32, `f80` on x86_64); and field accesses of four extern structs whose layouts
differ by profile (`{ int, long, short }`: 12 or 24 bytes; `{ char, long long, unsigned short,
unsigned long }`: 24 or 32 bytes, `long long` 8-aligned on wasm32 too; `{ isize, usize }`; and
`{ char, long double }`, the `long double` at offset 16 on both). The AIR carries no C type
names: a C integer type is the integer of its width and signedness on the target, so the model
needs no C-specific rule. `PointerWidth/CInts/V0_17_1/Proofs.lean` proves, for all inputs and
each of the three translations, every operation equal to one width-generic specification
(`ZigLean/Mem/WidthLemmas.lean` §Integer widths) at its target's width, with concrete boundary
cases where the profiles differ (`c_long`'s maximum overflows on wasm32 only), and the stored
layouts of the integer structs through the field reads; `V0_16_0/Proofs.lean`,
`V0_15_2/Proofs.lean` and `V0_14_1/Proofs.lean` are its instances (`scripts/fixtures.py
instance`). The `long double` functions are translated and their
types and layout checked by `test_cli.py` only: `assurance/float-semantics.json` has no wasm32
target to label a float theorem with.

`handles.zig` keeps a `std.Thread` handle in memory: a struct field, a `?std.Thread` and an array of
handles. The handle is one pointer wide (`Thread.WasiThreadImpl.thread`,
`LinuxThreadImpl.thread`, a `pthread_t`; `Zig.threadEnc`): 4 bytes on wasm32-wasi and 8 on
x86_64-linux, at every version. `PointerWidth/Handles/V0_17_1/Proofs.lean` and its instances prove the
encoding lawful at both widths and check each layout through stored values. wasm32-freestanding has
no threads and an empty handle, which the layout comparison rejects. `thread_calls.zig` holds the
calls that stay rejected at 32 bits (`test_cli.py`, `check_threads`): `spawn`, `join` and
`Thread.Futex` (Zig 0.15.2, 0.14.1; the std of 0.17.1 and 0.16.0 does not compile for wasm32-wasi with
threads), `std.Io`'s futexes, groups and futures (0.17.1, 0.16.0). No theorem is about a
wasm32 thread: premise ORD-06 covers wasm32 without threads only.

`test_cli.py` checks the translations' runtime names, that an exported pointer layout of
the other width is rejected (the model's sizes come from the profile), that
`pointer_bits` must match the triple, that the name functions use the profile's slice type,
and the wasm32 rejections of `reject.zig` (a pointer atomic, inline assembly, `Allocator.dupe`;
its integer atomic load is the admitted control) for every exported version, and, on changed
copies of the `atomics.zig` exports, of an atomic op wider than wasm32's 32 bits and of a
`cmpxchg` on a padded (`u24`) representation.

`atomics.zig` (atomic ops at both widths) is exported by Zig 0.17.1, 0.16.0, 0.15.2 and 0.14.1
for the same three targets (`exports.json`). Each function works on a global word: `usize`
RMWs, `cmpxchg` (strong, and weak with a mismatching expected value) and `std.atomic.Value`
wrap at the target's width, the stored `usize` has the target's size, and the 8-, 16- and
32-bit, signed `.Max`/`.Min`, enum, `bool` and packed-struct ops behave the same on both.
`PointerWidth/Atomics/<version>/<target>/Lines.lean` runs every case of the translation under 24
scheduler oracles (each must give the same result) and prints `atomics_native.zig`'s lines; it
is written for 0.17.1 wasm32-freestanding and instantiated for the others (`scripts/fixtures.py
instance`). `check.sh` compares the lines with `observed/atomics-wasm32.txt` (both wasm32
translations; Node's WASI runs wasm32-wasi, wasm32-freestanding has no runner) and
`observed/atomics-x86_64-linux.txt`; five lines differ between the widths. This fixture states no
theorem about these lines. A theorem about them could carry ORD-06: wasm32 is qualified
(`memory_model.targets` in `assurance/premises.json`) for an export whose CPU lacks `atomics`,
as the default CPU of these exports does; without that feature LLVM lowers the atomic ops to
plain accesses of an unshared memory (`wasm_threads.py`). Two mutants of `mutations.py` change the lines of their cases: an eight-byte store
of the four-byte wasm32 `usize` word, and a 32-bit RMW on the x86_64 word.

`c_char.zig` (`c_char` under each C ABI) is exported by Zig 0.17.1, 0.16.0, 0.15.2 and 0.14.1 for
aarch64-linux-gnu, where `c_char` is unsigned (AAPCS64), and for the three targets above, where
it is signed. The AIR names no C type: each export has its target's byte, so one source gives
each target's behavior: widening a byte to `c_int` (255 or -1), `maxInt`/`minInt`, a right shift
(logical or arithmetic), ordering, wrapping and checked increments, and a `strcmp`-style sign.
`PointerWidth/CChar/<version>/<target>/Lines.lean` (written for 0.17.1 wasm32-freestanding and
instantiated, `A64` for aarch64-linux) prints `c_char_native.zig`'s lines, and `check.sh`
compares them with `observed/c_char-<wasm32|x86_64-linux|aarch64-linux>.txt`. Its `#guard` is the
negative case: the checked increment of `maxInt(c_char)` fails with `overflow`, as
`c_char_overflow.zig` panics natively. Three mutants of `mutations.py` change the lines of their
cases on aarch64-linux: a sign-extending widening, an arithmetic shift and a signed comparison.

`cptrs.zig` (C and `allowzero` pointers as values at both widths) is exported by Zig 0.17.1,
0.16.0, 0.15.2 and 0.14.1 for the same three targets. Its pointers are made from addresses
(`@ptrFromInt`, up to `maxInt(usize)`) or from locals and are never stored in memory: null tests
of `[*c]u8` and `[*c]u32`, offsets of a C pointer into an array and its item read, ordering and
equality, `*allowzero` and `[*]allowzero` pointers, conversions between C and optional pointers
(address zero is `null`), `@intFromPtr` of `?*T`, and dereferencing, indexing and unwrapping a C
pointer to a local. `PointerWidth/CPtrs/<version>/<target>/Lines.lean` prints
`cptrs_native.zig`'s lines from the translation (written for 0.17.1 wasm32-freestanding and
instantiated), and `check.sh` compares them with `observed/cptrs-wasm32.txt` and
`observed/cptrs-x86_64-linux.txt`. Its `#guard`s are the negative cases: a `[*c]u32` or
`*allowzero u32` made from the misaligned address 2 panics (the safe build's alignment check), as
`cptrs_misaligned.zig` does natively. Arithmetic on a pointer made from an address, which points
into no object, is `.illegal` in the model at both widths (a conservative over-approximation), so
the offsets are tested on locals. `test_cli.py` rejects a 32-bit `@ptrFromInt` to `?*T` whose
operand has the 64-bit profile's `usize`. Three mutants of `mutations.py` change the lines of their
cases: a 1-byte stride for `[*c]u16`, a null `?*T` whose address is 1, and a C null pointer
converted to a non-null optional.

C/allowzero pointers *in memory* (the same `cptrs.zig`): a C pointer next to a `u32` in an extern
struct (8 bytes on wasm32, 16 on x86_64), an array of C pointers whose second item is stored from
the first and dereferenced, a C pointer whose bytes are zeroed through a byte view (it reads back
as `null`), an `*allowzero` pointer after a byte in an extern struct, and a stored, resliced
nullable slice (`[]allowzero u8`). A stored C/allowzero pointer has the profile's width: the
translation stores it with `Zig.nullablePtrEncOf .w32` / `Zig.nullableSliceEncOf .w32` on wasm32
(`null` is four zero bytes) and with the 64-bit `Zig.nullablePtrEnc` / `Zig.nullableSliceEnc`
on x86_64, which `ZigLean/Mem/WidthLemmas.lean` proves are the `.w64` instances of the same
definitions (`nullablePtrEncOf_w64`); both round-trip at either width (`nullablePtrEncOf_lawful`,
`nullableSliceEncOf_lawful`).

`vectors.zig` (vectors in memory at both widths) is exported by Zig 0.17.1, 0.16.0, 0.15.2 and
0.14.1 for the same three targets (`exports.json`). Each function stores a vector in a one-item
array, a struct field or an array of two and reads bytes of its image, loads stored bytes as a
vector, or writes a lane through a comptime lane pointer: `usize` and `isize` lanes (4 bytes on
wasm32, 8 on x86_64), bit-packed `u9` and `u24` lanes, a `bool` lane flipped in place, a vector
after a `usize` field (offset 4 or 8), `u8` lanes with padding and `f32` lanes. It reads no
padding byte: the model leaves padding undefined (`.unspecified`). `PointerWidth/Vectors/<version>/<target>/Lines.lean`
(written for 0.17.1 wasm32-freestanding, instantiated) prints `vectors_native.zig`'s lines, and
`check.sh` compares them with `observed/vectors-wasm32.txt` and `observed/vectors-x86_64-linux.txt`
(stock Zig 0.17.1 to 0.14.1 under Node's WASI and on x86_64-linux, identical across versions;
four lines differ by width). The lane layouts themselves are the 64-bit model's: L09's probe
(`../vector-layouts/probe.zig`) under Node's WASI prints `aarch64-macos-ReleaseSafe.txt` with Zig
0.16.0, 0.15.2 and 0.14.1 (ReleaseSafe and Debug), and with 0.17.1
`../vector-layouts/wasm32-wasi-0.17.1.txt`, which differs only in `f80x2` (alignment 8, the
lanes at a 16-byte stride: the 0.17.1 divergence of `docs/aarch64-abi.md`). `vectors_f80.zig`
(wasm32-wasi, every version) is that case: admitted on 0.16.0 and 0.15.2, rejected by the layout
comparison on 0.17.1 (the vector) and 0.14.1 (its `f80` lane, alignment 8). The self-hosted wasm
backend (`-fno-llvm`) keeps integer lanes at their ABI stride and a `bool` lane in a byte, so a
vector in memory on a 32-bit profile needs `stage2_llvm` (`test_cli.py`). `vectors_runtime.zig`
(Zig 0.15.2 and 0.14.1, the same three targets; later versions reject a runtime index into these
vectors) stores a `u9` and a `bool` lane at a runtime `usize` index (`vector_store_elem`,
`Zig.storeLaneAt`, whose index is a `usize` of either width); `PointerWidth/VectorsRuntime/<version>/<target>/Lines.lean`
matches `observed/vectors_runtime-*.txt` (the same lines at both widths). Two mutants change
their cases' lines: a `usize` lane stored at the 64-bit stride on wasm32, and the vector after the
`usize` field at offset 4 on x86_64.

`layouts.zig` has `extern` structs and unions whose offsets depend on the target and on explicit
field alignments (natural, `align(1)`, `align(16)`, a zero-sized field, nested structs and
arrays). It is exported for wasm32-freestanding (0.17.1, 0.16.0) and x86_64-linux (0.17.1,
0.16.0, 0.15.2, 0.14.1); every export passes the checker's C layout rule and its translation
compiles (`check.sh`). `LayoutChecker.lean` has the rule's unit cases, and `test_cli.py` the
rejections on changed type tables of each export: fields out of declaration order, a size that
is not the rounded-up end, an alignment that is no power of two, and a field type whose layout
is not the model's although the function never loads that field.

Run under the serialized build queue:

```sh
lake build ZigLean Air2Lean air2lean ZigLean.Mem.WidthLemmas
bash tests/roadmap/pointer-width/check.sh                 # translate, compare, prove, reject
AIR2LEAN_ZIG_NATIVE=<stock zig 0.16.0 or 0.17.1> bash tests/roadmap/pointer-width/check.sh --native
python3 -B scripts/fixture-exports.py export pointer-width   # the patched compilers write air/ again
python3 -B scripts/fixture-exports.py verify pointer-width   # exports.json, every version
```

`--native` needs `wasm-objdump` from WABT to check atomic instructions (a system wabt, or `scripts/wabt.sh install`: the pinned release without root).
It runs each source's layout, `usize`-boundary and name tests on the host, evaluates the
comptime layout asserts for wasm32-freestanding, and runs the wasm32-wasi test binary under
Node's WASI (`run-wasi.mjs`) and the x86_64-linux one (directly on such a host, else in Docker
`linux/amd64`); on macOS the host tests of Zig 0.15.2 and 0.14.1 do not link with the current
SDK, so those versions run on a Linux host. It runs `atomics_native.zig`, `vectors_native.zig` and
`cptrs_native.zig` under Node's WASI and on x86_64-linux (directly on such a host, else in Docker
`linux/amd64`) and compares both with the observations, requires `cptrs_misaligned.zig` to panic
with "incorrect alignment" on both, and runs L09's vector-layouts probe under Node's WASI; it
runs `c_char_native.zig` under Node's WASI, on x86_64-linux and on aarch64-linux (Docker
`linux/arm64` off such a host), and requires `c_char_overflow.zig` to panic with "integer
overflow" on all three.
This qualifies the recorded layouts and the boundary
behavior on those targets; it is not a binary correspondence claim for the generated model.
