# Checked vector addition proofs

`Proofs/Vectors/Proofs.lean` already contained `checkedAdd_ok` and
`checkedAdd_overflow`. They quantify over every pair of `Zig.Vec (BitVec 32) 4`
values. The historical T7 entry listed them as a gap; this inventory corrects
that clause without treating sampled differential outcomes as proofs.

The checked-in `Vectors.checkedAdd` definition in `Proofs/Vectors/Gen.lean`
runs `Zig.Vec.map2M (Zig.add false)` and returns its result. The proof unfolds
that definition, uses `Vec.map2M_four` to preserve lane order, and uses
`Zig.add_unsigned` for the unsigned scalar overflow condition. The new
classification and iff theorems compose these existing proofs.

| Theorem | Domain and conclusion |
|---|---|
| `Vectors.checkedAdd_ok` | If every lane's natural-number sum is below `2 ^ 32`, the result is the exact lane-wise bit-vector sum. |
| `Vectors.checkedAdd_overflow` | If any lane's natural-number sum is at least `2 ^ 32`, the result is `Zig.Error.overflow`. |
| `Vectors.checkedAdd_spec` | Without a premise, the result is overflow exactly when a finite lane witness overflows, otherwise the exact sum. |
| `Vectors.checkedAdd_overflow_iff` | The overflow result holds if and only if a lane overflows. |
| `Vectors.checkedAdd_ok_iff` | The exact successful sum holds if and only if every lane fits. |

The witnesses range over four lanes. The threshold is unsigned 32-bit
addition, including equality at `2 ^ 32`; these statements do not cover signed
addition, arbitrary vector lengths, floats, memory access or concurrent code.
The successful equation is stronger than a partial-correctness implication:
it identifies a returned value and excludes nontermination for these inputs.
Multiple overflowing lanes still give the same error, so the overflow proof
does not assume that the chosen witness is the first overflowing lane.

These are theorems about the generated Lean definition and the imported model.
They introduce no axioms, native evaluation or source-correspondence premise.
Kernel checking establishes those Lean statements; correspondence with Zig
source, compiler lowering and target behavior remains a separate qualification.

At revision `55783cc0a9936211b451ed3570cd3a0edf95c677`, root's serialized
checks with the pinned `leanprover/lean4:v4.34.0` toolchain built both vector
modules and kernel-checked their symbolic regressions against the unchanged
checked-in `Gen.lean`. The no-sorry gate and default full assumption audit
passed: 10,625 theorems across 114 shipped modules, with zero policy violations
and the existing policy unchanged. This run included no fresh Zig export or
source/target correspondence check.
The existing CI proof build includes both the theorem module and
`Proofs/Vectors/CheckedAdd.lean` through the `Proofs.+` glob. The latter
checks arbitrary-lane witnesses, exact-threshold overflow, both converses
and exclusion of the no-result outcome, using symbolic operands.
The unchanged checked-in vector translation is the initial qualification
input; version-specific freshly generated translations require their own
pipeline check.

## Memory layout

`ZigLean/Vec.lean` encodes `@Vector(n, uW)`, `@Vector(n, iW)` and `@Vector(n, fW)` in memory as
the LLVM backend lays them out (`Vec.packedEnc`): one little-endian integer of `n * W` bits, lane
`i` in bits `[i * W, (i + 1) * W)`, where `W` is the lane's bit size, not its ABI size. The ABI
size and alignment are both `⌈n * W / 8⌉` rounded up to a power of 2 (`packedVecLayout`, Zig's
`Type.abiSize`/`abiAlignment` for every backend except `stage2_c` and `stage2_x86_64`). Bits past
`n * W` and the bytes after them are padding (undefined). For byte-strided lanes (`u8`, `u32`,
`f64`, …) this is byte for byte the previous lanes-as-array encoding; `@Vector(n, bool)` keeps its
own bit-packed instance (`W = 1`).

| Theorem (`ZigLean/VecMem.lean`) | Statement |
|---|---|
| `intOfBytes_intBytes`, `intOfBytes_of_extract` | The bytes of an integer of any width read back as that integer. |
| `laneOf_packLanes` | Lane `i` of the packed integer is the `i`-th lane. |
| `Vec.packedEnc_lawful`; `LawfulEnc (Vec (BitVec w) n)`; `Vec.float_size_encode`, `Vec.float_decode_encode` | Every vector has an image of exactly `Enc.size` bytes, and decoding it gives the vector back (so `load_store_same`/`load_store_other` apply). A float vector reads back if no lane is a NaN: a NaN lane's bits are undefined in memory (`Float.detMask`, [floats.md](floats.md#nan-in-memory)). |
| `Vec.set_lane_self`, `Vec.set_lane_ne` | A lane write replaces lane `i` and keeps every other lane. |
| `packLanes_set_mod`, `packLanes_set_shiftRight` | In the memory image, a write of lane `i` keeps every bit below bit `i * W` and every bit from `(i + 1) * W` up. |
| `laneOf_packBits_set_ne` | Lane `j ≠ i` of the image after a write of lane `i` is unchanged. |
| `Vec.storeLane_run`, `Vec.load_storeLane` | A lane store through memory (load, replace the lane, store) leaves `encode (v.set i x)` in the block; loading the vector back gives `v.set i x`. |

These are universal over lane width, lane count and lane values. They introduce no axioms.

Compiler evidence. `tests/roadmap/vector-layouts/probe.zig` prints the size, alignment and
in-memory bytes of 14 vectors (`u9`, `i9`, `u12`, `u4`, `u1`, `u24`, `u40`, `f80`, `bool` and
byte-lane controls), each before and after a store through a lane pointer `&v[i]`.
`tests/roadmap/vector-layouts/Model.lean` prints the same lines from `Enc.encode` and requires
them to be equal, line for line. Stock Zig 0.16.0 (`-fllvm`, aarch64-macos, Apple M1) gave
`aarch64-macos-ReleaseSafe.txt`; Debug and ReleaseFast gave identical output (layout evidence
only; ReleaseFast stays unqualified, [build-modes.md](build-modes.md)), and stock Zig
0.15.2 gave the same images. The probe also builds for baseline x86_64-linux-gnu and
aarch64-linux-gnu; CI runs it on its x86_64-linux host and compares that output too. The Linux ABI
probe (`tests/roadmap/abi-probes/probe.zig`, `scripts/abi-probe.py`) adds the layouts of
`@Vector(4, u9)`, `@Vector(3, u24)`, `@Vector(2, u40)` and `@Vector(5, bool)` and three packed
memory images to its exact contract. Built for wasm32-wasi and run under Node's WASI, the probe
prints the same lines with stock Zig 0.16.0, 0.15.2 and 0.14.1, and with 0.17.1 all but `f80x2`
(`vector-layouts/wasm32-wasi-0.17.1.txt`): the 32-bit profile has the same layout, and a 32-bit
profile admits a vector in memory only with `stage2_llvm`, since the self-hosted wasm backend
keeps lanes at their ABI stride (T02, `tests/roadmap/pointer-width/vectors.zig`).

Translator scope. The checker (`Check.lean`'s `modelLayout`) admits a vector with non-byte or
ABI-padded lanes in memory only when the AIR file's schema-12 profile names `stage2_llvm`
(`Layout.packedLanes`, set by `normalize`). The self-hosted x86_64 and C backends give such
lanes byte strides. Legacy schema-11 files carry no backend and stay rejected. The checker
still compares the model's size and alignment with the exporter's. A lane pointer into a
bit-packed vector is a bit-pointer (§Lane pointers). `Vec.storeLane` (a whole-vector load and
store) models a lane write for the frame theorems above. `tests/roadmap/vector-layouts/Checker.lean`
checks these gates. Retranslating every committed golden and roadmap AIR set (54 inputs) gave byte-identical
output and diagnostics before and after this change. None of them has a schema-12 LLVM profile
with a non-byte vector in memory.

## Element-stride layout

The self-hosted x86_64 backend (`stage2_x86_64`, the default of a Debug build for x86_64-linux
from Zig 0.15) and the C backend do not bit-pack integer and float lanes. A lane sits at its ABI
stride, as in the array `[n]T` (`@Vector(4, u9)`: four 2-byte lanes; `@Vector(2, f80)`: two
16-byte lanes), and the vector is padded to its alignment (Zig's `Type.abiSize`/`abiAlignment`):

| Backend | Alignment | Size |
|---|---|---|
| `stage2_x86_64`, integer or float lanes | 16 at the baseline CPU (32 with AVX above 16 bytes, 64 with AVX-512 above 32 bytes); 1 for no lanes | `n * @sizeOf(T)` rounded up to the alignment |
| `stage2_x86_64`, `bool` lanes (bit-packed, lane `i` is bit `i`) | `⌈n / 8⌉` rounded up to a power of 2 up to 64 lanes, 16 above (32 above 128 lanes with AVX, with AVX2 in Zig 0.14.1; 64 with AVX-512 above 256) | `⌈n / 8⌉` rounded up to the alignment |
| `stage2_c`, every lane type (a `bool` lane is a byte, 0 or 1) | the lane's; 1 for no lanes | `n * @sizeOf(T)` |

The table is Zig's `src/Type.zig`; the probe below confirms the `stage2_x86_64` rows for Zig
0.14.1–0.17.1 at the baseline CPU, `sandybridge` (AVX without AVX2: Zig 0.14.1's `bool` rule
differs here), `x86_64_v3` (AVX2) and `x86_64_v4` (AVX-512F), and the `stage2_c` row on
x86_64-linux. `ZigLean/VecStride.lean` has the rows (`VecStride`: `x86 cpu` with `x86VecAlign`,
`x86VecSize`, `x86BoolVecAlign`, `x86BoolVecSize` at a CPU's `X86VecCpu`: `avx`, `avx512f` and
the `bool` rule's `boolAvx`; `array` with `arrayVecAlign`, `VecStride.array_size`) and one
encoding for every row with a byte stride:
`Vec.stridedEnc n align` is the image of the array of the lanes (any lane encoding `Enc α`),
then undefined padding bytes up to its size, `n * Enc.size α` rounded up to `align`.

| Theorem (`ZigLean/VecStride.lean`) | Statement |
|---|---|
| `Vec.stridedEnc_size_encode`, `Vec.stridedEnc_decode_encode`, `Vec.stridedEnc_lawful` | A vector has an image of exactly the encoding's size, and reads back as stored when each lane does. |
| `Vec.stridedEnc_float_decode_encode` | A float vector without a NaN lane reads back as stored, at either byte order. |
| `Vec.stridedEnc_cell` | The bytes at `[i * s, (i + 1) * s)` (`s` the lane's size) are lane `i`'s image, so a load of the lane type at that offset reads lane `i`. |
| `Vec.stridedEnc_set` | A store of a lane's bytes at its cell leaves exactly the image of `v.set i x`: lane `i` is replaced and no other byte changes (`Vec.set_lane_ne`). |
| `x86BoolVec_eq` | Up to 64 lanes, a `bool` vector has the LLVM size and alignment (`boolVecLayout`); the probe's two `bool` vectors have `Vec.packedEnc`'s image. |
| `intEncExt_lawful` (`ZigLean/EndianLemmas.lean`) | The integer lane encoding of this backend (a store writes the extension of the whole ABI integer) is lawful. |

These are universal over the lane encoding, lane count, alignment and lane values, and introduce no
axioms.

Compiler evidence. `tests/roadmap/vector-layouts/probe_strided.zig` prints `@sizeOf` and
`@alignOf` of 812 vector types (19 integer and float lane types at 0 to 40 lanes; `bool` up to
513 lanes) and, for 16 vectors (`u9`, `i9`, `u12`, `u4`, `u1`, `u24`, `i24`, `u40`, `u8`, `u16`,
`u32`, `u64`, `f32`, `f80`, `bool`), the image after a store of every lane, after a load and a
store of the whole vector and after a store through `&v[i]`, a load through `&v[j]`, and the
bytes of an a5-filled vector after a store through `&v[i]` (only lane `i`'s cell changes).
`ModelStrided.lean` prints the same 910 lines from the encoding, with `Zig.intEncExt` for an
integer lane, and compares them with `stage2-x86_64-linux.txt`. The stock compilers of Zig
0.14.1, 0.15.2, 0.16.0 and 0.17.1 (`-fno-llvm -fno-lld -target x86_64-linux -mcpu=baseline`,
Debug and ReleaseSafe; run in a `linux/amd64` container under Rosetta) printed that file byte
for byte. At `-mcpu=sandybridge`, `x86_64_v3` and `x86_64_v4` they printed
`stage2-x86_64-linux-sandybridge.txt` (0.15.2–0.17.1; Zig 0.14.1
`stage2-x86_64-linux-sandybridge-0.14.1.txt`), `stage2-x86_64-linux-x86_64_v3.txt` and
`stage2-x86_64-linux-x86_64_v4.txt` byte for byte, which `ModelStrided.lean` gives at those CPUs'
`X86VecCpu`: only the alignments and the padding they add differ from the baseline lines. Rosetta
has no AVX-512, so the `x86_64_v4` programs ran without executing an AVX-512 instruction (the
backend emitted none on their paths); the layouts are compile-time constants either way, and
nothing was run on AVX-512 hardware.

Translator scope. A profile of the self-hosted x86_64 backend (`Dialect.stridedVectorLanes`)
marks its vector types `Layout.stridedLanes`, with its CPU's `avx`, `avx512f` and the `bool`
rule's feature (`Layout.x86Avx`, `x86Avx512f`, `x86BoolAvx`; `normalize`). `modelLayout` then
gives an integer or float vector `x86VecSize`/`x86VecAlign` and a `bool` vector
`x86BoolVecSize`/`x86BoolVecAlign` at that `X86VecCpu`, which the exporter's layout must equal, and
`Emit.lean` passes the encoding explicitly wherever the vector is stored, also as an array item
or a struct field: `Vec.stridedEnc` over each lane's storage encoding (`Zig.intEncExt` for an
integer with padding bits, which this backend stores extended), and for `bool` lanes
`Vec.x86BoolEnc`, `Vec.packedEncAt` at the x86 size (`Vec.x86BoolEnc_lawful`: it reads back as
stored at every lane count). A Zig ≤0.16 representation cast of a vector whose lanes have
padding at this stride is rejected (`reprBitSize`: its image is not the lanes' bits); byte and
`bool` lanes keep it. `tests/roadmap/vector-layouts/strided_mem.zig` (`u9`, `i9`, `i24`, a
16-byte `u8` pair, eight `u32`, `f80`, seventy `bool`, bytes loaded as `u24` lanes, a vector
struct field and an array of vectors) printed `strided-mem-x86_64-linux.txt` with the stock
compilers of 0.14.1–0.17.1 in Debug and ReleaseSafe, and `StridedChecks.lean` checks the
same results on the translation of each version's export (`strided.sh`).

Lane pointers at this stride. The backend's `load` and `store` through a lane pointer
`*align(a:0:n:i) T` add `i * @sizeOf(T)` to the vector's address and test or set bit `i` of a
`bool` vector (`codegen/x86_64/CodeGen.zig` of every version; 0.14.1 takes its old bit-packed
path for COFF only, so the model needs `Target.lanePtrProbe`: x86_64-linux). `normalize`
(`laneStrideLayout`, `Dialect.laneStridePtrs`) makes an integer or float lane pointer a
`Layout.laneStridePtr`: the vector's address (natively `@intFromPtr(&v[2]) == @intFromPtr(&v[0])`),
whose load or store is the lane type's at the lane's cell (`Vec.stridedEnc_cell`,
`Vec.stridedEnc_set`); a `bool` lane pointer stays the bit-pointer of `lanePtrLayout` (the
`bool` vector is bit-packed here too). So a vector initializer in memory, which Sema writes lane
by lane through lane pointers, translates. Zig 0.15.2's runtime-index store (`vector_store_elem`)
is `Zig.storeCellAt` (0.14.1's backend does not implement it, 0.16.0 rejects a runtime vector
index). `strided_lanes.zig` (0.14.1–0.17.1: `u9`, `i9`, `u24`, `i24`, `u1`, `u8`, `i16`, eight
`u32`, `u64`, `u65`, `u128`, `f16`, `f32`, `f64`, `f80`, `f128`, `bool` at 5, 17 and 40 lanes and
a constant lane pointer into a global) and `strided_runtime.zig` (0.15.2) printed their
`strided-*-x86_64-linux.txt` with the stock compilers in Debug and ReleaseSafe, and
`StridedLanesChecks.lean`/`StridedRuntimeChecks.lean` check the same results on each version's
translation. A lane's cell offset `i * @sizeOf(T)` does not depend on the CPU, so lane pointers
translate at the AVX CPUs too. `strided_avx.zig` (exports at `sandybridge` and `x86_64_v4` for
the four versions, `x86_64_v3` for 0.17.1 and 0.14.1) stores arrays of two `f80`x5, `u64`x5,
`bool`x300 and `bool`x520 vectors, also through lane pointers, and reads the second vector's
bytes, so its results depend on the CPU's sizes; `strided_avx_main.zig` printed
`strided-avx-x86_64-linux-<cpu>.txt` with the stock compilers (Debug and ReleaseSafe, identical per
CPU except Zig 0.14.1 at `sandybridge`), and `StridedAvx<Cpu>Checks.lean` checks the same results
on each translation (mutant `avx512_item_stride`). A byte that holds a `bool` vector's last lanes
and its padding bits is undefined in the model past the lanes (`Vec.x86BoolEnc`), so a program
that reads it as a `u8` gets `.unspecified`, where natively the padding has some value: a
conservative over-approximation.

The C backend (`stage2_c`). `probe_strided.zig` compiled with `-ofmt=c -target
x86_64-linux-musl` (the C file built and linked with the same compiler's `zig cc` and `zig.h`)
printed `stage2-c-x86_64-linux.txt` with the stock compilers of Zig 0.14.1–0.17.1 in Debug and
ReleaseSafe, all eight byte for byte: every vector is the array `[n]T` (`u9x4`: 8 bytes at
alignment 2, `u8x3`: 3 bytes at alignment 1, `f80x2`: 32 bytes at alignment 16, `u65` lanes 16
bytes each), a `bool` lane is a byte holding 0 or 1 (`bool5`: 5 bytes at alignment 1), an
integer lane with padding bits is stored extended, and lane pointers address the lane's cell;
`ModelStrided.lean … c` (`VecStride.array`) prints the same 912 lines. A profile of that backend
on x86_64-linux in Debug or ReleaseSafe, at the four versions (`Dialect.arrayVectorLanes`,
`Target.arrayVecVersions`), marks its vector types `Layout.stridedLanes` and `arrayLanes`:
`modelLayout` gives `VecStride.array`'s size and alignment and `Emit.lean` the encoding
`Vec.stridedEnc` at the lane's alignment over each lane's storage encoding, for `bool` lanes over
`Enc Bool` (`Vec.arrayBoolEnc_lawful`; a byte other than 0 or 1 read as a lane is illegal
behaviour, as a C `bool` holding it is undefined behaviour). An integer lane with padding bits
(`u9`, `i24`, `u65`) is rejected in memory there (`checkPaddedStorage`: `Dialect.intPadding` has
no rule for this backend: run on it, `tests/roadmap/enc-exactness/native.zig` reads a `u24`
whose padding byte is set as the whole 32-bit cell, but Zig 0.17.1 reads an `enum(u24)` from the
same bytes as its 24 bits, unlike the self-hosted x86_64 backend), and a Zig
≤0.16 representation cast counts a `bool` lane as its byte (`reprBitSize`), so no cast between a
`bool` vector and an integer is one (run on this backend, Zig 0.14.1–0.16.0 copy bytes there:
`@Vector(4, u4){1, 2, 3, 15}` cast to `u16` gives `0x0201`, and a `bool` vector cast to an integer
of its lane count takes the first bytes; 0.17.1 gives the logical result, `Zig.BitCast`). Lane pointers of this backend have no translated evidence
and stay rejected (`Dialect.laneStridePtrs`), and every vector in memory of another C-backend
profile (another target, ReleaseFast, ReleaseSmall, no build mode; [build-modes.md](build-modes.md)) is rejected
(`Dialect.vectorLayoutUnprobed`). `c_mem.zig` (two `u8`x3 and two `u32`x3 vectors in an array,
`f80`x2, two `f64`x3, two `bool`x5, bytes loaded as `bool`x8 and `u16`x3, a `u16`x3 struct field)
printed `c-mem-x86_64-linux.txt` with the stock compilers of 0.14.1–0.17.1 in Debug and
ReleaseSafe, and `CChecks.lean` checks the same results on each version's translation
(`air-c/<version>`; mutants `c_array_padded`, `c_bool_packed`); `c_padded.zig`
(`air-c-padded/0.17.1`) is rejected.

## Lane pointers

Zig gives `&v[i]` of `@Vector(n, T)`, where `T` is `bool` or an integer whose bit size `w` is not
a power-of-two number of bytes (`u3`, `u9`, `u24`), the type `*align(a:0:n:i) T`: a pointer to the
vector itself, whose type carries the lane count as `host_size` and the comptime lane as
`vector_index` (Sema's `elemPtrVector`). The LLVM backend loads the whole `<n x iw>` vector,
extracts or inserts lane `i` and stores the vector back. The translator reuses the bit-pointer
encoding of a packed field pointer (host size, bit offset): `normalize` (`lanePtrLayout`) gives
such a pointer the host `⌈n * w / 8⌉` bytes, the vector's integer and LLVM's store size, and the
bit offset `i * w`. `ptr_elem_ptr` returns the vector pointer, and a load or store through the
pointer, also as a parameter or a call argument, is `Zig.loadLane`/`Zig.storeLane`
(`ZigLean/Packed.lean`). They work on the bits of the host bytes: a load needs only the lane's
bits defined, and a store replaces only the lane's bits, so a vector filled lane by lane from
`undefined` (as Zig initializes `var v: V = .{…}`) is defined. A `Byte` has a defined low prefix
only: a lane store whose bits start above the defined bits of a byte leaves that byte as it was,
and the lane then reads as `.unspecified`, never as a wrong value.

| Theorem (`ZigLean/VecMem.lean`) | Statement |
|---|---|
| `testBit_setBits`, `packLanes_set`, `Vec.packBits_set` | A lane write is `setBits` of the lane's bits in the vector's integer: bits outside `[i * w, (i + 1) * w)` keep their value. |
| `intBytes_setLane` | The byte-wise lane write of `Zig.storeLane` on the bytes of an integer gives the bytes of the integer with the lane's bits replaced. |
| `hostVal_intBytes`, `laneDefined_intBytes` | The host bytes of an integer read back as the integer, with every lane bit defined. |
| `Vec.host_of_encode` | The host bytes of a vector in memory are the first `⌈n * w / 8⌉` bytes of its image. |
| `Vec.loadLane_vec` | A load through `&v[i]` from a vector's bytes reads `v[i]` and only the host bytes. |
| `Vec.storeLane_vec` | A store of `x` through `&v[i]` writes exactly the host bytes of `v.set i x`; no other byte changes. The bits of `x` must be determined (`Packed.mask x = BitVec.allOnes w`): every integer and `bool`, and a float that is no NaN. |
| `Vec.storeLane_undetermined` | A store of an `x` with an undetermined bit (a NaN) is a store of `undefined` to the lane's bits (`Zig.storeUndefBits`). |
| `Vec.load_storeLane_vec` | The whole vector loaded from the memory that `Vec.storeLane_vec` gives is `v.set i x`: lane `i` is `x`, every other lane keeps its value (`Vec.set_lane_ne`). |

These are universal over lane width, lane count, lane index and values, for every lane type
with a `Zig.Packed` instance (`BitVec w`, `Bool`, `Float fmt`), under the hypothesis on the stored value
that the table gives: a NaN's bits are not determined ([docs/floats.md](floats.md)), so its lane is
undefined after the store. They introduce no axioms.

Compiler evidence. `tests/roadmap/vector-layouts/lanes.zig` exercises `u9`, `u3`, `u24` and `bool`
lane pointers, as locals and as parameters of non-inlined functions; its `zig test` checks every
result natively (stock Zig 0.16.0, `-fllvm`, ReleaseSafe, aarch64-macos; CI on x86_64-linux).
`air/0.16.0` and `air/0.15.2` are the AIR that the patched compilers exported from it
(`-target x86_64-linux -mcpu=baseline`, LLVM backend): both versions give the same lane-pointer
shape (`ptr_elem_ptr` with `vector_index`, the lane count as `host_size`), and only the lane
pointer's alignment differs. `Lanes/Gen.lean` is the 0.16.0 translation; `Lanes/Proofs.lean`
proves on it that `getU3(&v[5])` reads lane 5, that `putU3(&v[5], x)` leaves `v.set 5 x` and
that `flipBool(&v[3])` negates lane 3 of a `bool` vector, for every vector in memory;
`Lanes/Checks.lean` kernel-checks every input of the native test against the translation of
each version. `probe.zig` adds, for each integer or `bool` lane-pointer case, a load through
another lane's pointer and the bytes after the host after a lane store (set to `a5` before):
the store writes only the host bytes. `Model.lean` computes those lines with
`Zig.loadLane`/`Zig.storeLane` and checks that each lane store leaves the image of `Vec.set`.
Stock Zig 0.16.0 (ReleaseSafe, Debug, ReleaseFast) and 0.15.2 printed the same lines on
aarch64-macos (layout evidence only; ReleaseFast stays unqualified, [build-modes.md](build-modes.md)).
Under emulated x86_64-linux (Docker `linux/amd64`, stock Zig 0.16.0 `x86_64-linux` release),
`lanes.zig`'s test passed and the probe printed the same lines; CI runs both natively.

Zig 0.17.1. Stock 0.17.1 (ReleaseSafe, Debug, ReleaseFast) passed `lanes.zig`'s test and printed
the same probe lines on x86_64-linux (Docker `linux/amd64`), and on aarch64-macos and
aarch64-linux (a `linux/arm64` container; layout evidence only, ReleaseFast stays unqualified,
[build-modes.md](build-modes.md)) except the two `f80x2` lines. At 0.17.1 AArch64
stores each `f80` lane in a 16-byte cell. In Debug and ReleaseSafe the translator uses
`Vec.stridedEnc` with alignment 8 and accesses the cell at byte `16 * i`
([aarch64-abi.md](aarch64-abi.md), `lang-long-tail/float_lanes_aarch64`).
0.17.1 writes `&v[i]` as a `ptr_cast` of the vector
pointer to the lane pointer type, for every lane type; `Canon.laneElemPtrs` gives it 0.16.0's form,
`ptr_elem_ptr` (the pointer type names the lane, so the index is `{}`), so one rule (`CheckCtx.lanePtr`, `Zig.loadLane`/`Zig.storeLane`)
serves every version of the packed layout. The pointer type decides the model: a lane pointer type
(`vector_index`) is the vector's address with the lane in the type, the bit-pointer into the
vector's integer; a plain `*T` is the element's address. Up to 0.16.0 `&v[i]` of a lane of a whole
power-of-two number of bytes (`u8`, `u32`, `f64`) is a plain `*T`; 0.17.1 gives it the lane
pointer type too, which does not coerce to `*T` ("pointer host size '4' cannot cast into pointer
host size '0'"), and `@intFromPtr(&v[1])` is the vector's address there
(`lang-long-tail/lane_values.zig`: `u8`, `i16`, `u32`, `u64`, `u128`, `f32` and `f64` lane
pointers as a parameter, a result, a struct field, a `const` lane and a constant, and the address
offset, 0.14.1–0.17.1, native probes of the four stock compilers equal to the model). A store
through a packed lane pointer is `Zig.storeLane`, which reads and writes the vector's whole
host bytes, so two threads that write different lanes of one vector through lane pointers race in
the model (`.illegal`): a conservative over-approximation where the backend stores only the lane.

Scope. The lane layout is LLVM's (LangRef: a vector of non-byte lanes is laid out as its
bit-cast integer, lane 0 in the low bits on little-endian targets and in the high bits on
big-endian ones); the translator admits it only where the probe runs natively
(`Target.lanePtrProbe`): an LLVM-backend profile on x86_64-linux, aarch64-macos or aarch64-linux
(the `load`/`pad` rows of its T04 files, [aarch64-abi.md](aarch64-abi.md)), s390x-linux or
mips64-linux (`tests/roadmap/big-endian/vector_lanes.zig`, [profiles.md](profiles.md#byte-order-big-endian)).
Other LLVM targets, the self-hosted x86_64 and C backends, legacy schema-11 files, runtime lane
pointers that are read (0.14.1/0.15.2) stay rejected. An `undefined` store through a lane pointer is rejected (a packed field takes `Zig.storeUndefBits`; a lane has no such store).

Lane reads. `v.*[i]` through a pointer to a bit-packed vector is a lane pointer and a `load` in
0.16.0 (`Zig.loadLane`), and a whole-vector `load` then `array_elem_val` in 0.15.2; canonicalization
(`itemReads`) folds neither into a byte-strided `ptr_elem_val` when the lanes are `bool` or not a
power-of-two number of bytes, so 0.15.2 reads the vector with its bit-packed encoding and picks the
lane. `lane_reads.zig` checks both translations against its native values
(`test_lane_reads.py`). A `ptr_elem_val` through such a vector pointer, with a comptime or runtime
index, is rejected (`CheckCtx.itemAccess`), as is a `ptr_elem_ptr` with a runtime index (as a lane
pointer, a 0.14.1/0.15.2 `"runtime"` lane pointer or a plain item pointer), for every supported
version; Zig 0.16.0 itself rejects a runtime lane index of a vector.
