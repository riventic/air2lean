# Vector memory layouts (L09)

`f80_image.zig` records scalar, array and vector images for one through five
lanes, including stores to the first and last lanes. The 24 records cover Debug
and ReleaseSafe on aarch64-macos, aarch64-linux and x86_64-linux for Zig
0.14.1 through 0.17.1. Run `python3 -B tests/roadmap/vector-layouts/test_f80_image.py`
from the repo root to check all records offline. Run
`./f80_image.sh /path/to/zig aarch64-macos Debug` here for a fresh host comparison.

On both AArch64 targets at 0.17.1 the scalar alignment is 8 and vectors have
the array stride of 16 bytes. The other measured profiles pack vector lanes
at 10-byte intervals with tail padding to the next power of two. The checker
compares all ten bytes of every value, including untouched neighbors. It checks
the full image length but ignores the contents of undefined padding, which can
vary across runs. These are native observations only. The translator still
rejects layouts that disagree with its model.

`probe.zig` prints the size, alignment and memory bytes of bit-packed vectors (`u9`, `i9`,
`u12`, `u4`, `u1`, `u24`, `u40`, `f80`, `bool`) and byte-lane controls, before and after a
store through a lane pointer. `Model.lean` prints the same lines from the Lean encoding
(`ZigLean/Vec.lean`'s `Vec.packedEnc`) and compares them with a probe output. `Checker.lean`
checks the translator's backend gate and lane-pointer rejection. The theorems are in
`ZigLean/VecMem.lean`; `docs/vector-proofs.md` §Memory layout gives the scope.

`lanes.zig` uses lane pointers into `u9`, `u3`, `u24` and `bool` vectors (§Lane pointers).
`air/<version>` holds the AIR that the patched compilers exported from it, `Lanes/Gen.lean` the
0.16.0 translation, `Lanes/Proofs.lean` theorems on it, and `Lanes/Checks.lean`
(`lanes_checks.py`) kernel-checked runs of the native test's inputs. `lanes.sh` retranslates every
version (0.17.1, 0.16.0, 0.15.2), compares the 0.16.0 translation with `Lanes/Gen.lean` and checks
the runs on each version's translation and the proofs on the 0.17.1 and 0.16.0 ones (0.15.2 types
the lane pointers with the vector's alignment, another access statement); `--native` runs the test with a stock Zig and
`--export DIR [VERSION]` exports fresh AIR with the patched compiler (default 0.16.0) and compares
its translation with the committed export's. Zig 0.17.1 writes `&v[i]` as a `ptr_cast` to the lane
pointer type; its lane accesses translate as 0.16.0's (`Canon.laneElemPtrs`).
`lane_reads.zig` (`air-reads/<version>`) reads lanes through a
vector pointer; `test_lane_reads.py BINARY` checks its translations against the native values and
that byte-strided `ptr_elem_val` reads and runtime-index lane pointers into bit-packed vectors are
rejected.

```sh
lake build ZigLean Air2Lean
zig run -fllvm -OReleaseSafe tests/roadmap/vector-layouts/probe.zig 2> observed.txt   # stock Zig 0.16.0
lake env lean --run tests/roadmap/vector-layouts/Model.lean observed.txt
lake env lean --run tests/roadmap/vector-layouts/Model.lean tests/roadmap/vector-layouts/aarch64-macos-ReleaseSafe.txt
lake env lean --run tests/roadmap/vector-layouts/Checker.lean
bash tests/roadmap/vector-layouts/lanes.sh
AIR2LEAN_ZIG_NATIVE=zig bash tests/roadmap/vector-layouts/lanes.sh --native
AIR2LEAN_ZIG_AIR=zig-air-0.16.0/bin/zig bash tests/roadmap/vector-layouts/lanes.sh --export "$(mktemp -d)"
```

`aarch64-macos-ReleaseSafe.txt` is the output of stock Zig 0.16.0 on aarch64-macos (Apple M1).
Debug and ReleaseFast, and stock Zig 0.15.2, printed the same lines. CI compares its own x86_64-linux output. A
probe line covers only the listed vectors on the host that printed it. Stock Zig 0.17.1 printed
the same lines in the three modes on x86_64-linux (a `linux/amd64` container), and on
aarch64-macos and aarch64-linux except `f80x2` (`--skip f80x2`: the declared divergence of
`docs/aarch64-abi.md`, rejected by the translator); `lanes.zig`'s and `lane_reads.zig`'s tests pass
with it on the three targets. Compiled for wasm32-wasi and run under Node's WASI, stock Zig
0.16.0, 0.15.2 and 0.14.1 print `aarch64-macos-ReleaseSafe.txt` (ReleaseSafe and Debug), and
0.17.1 prints `wasm32-wasi-0.17.1.txt`, the same lines except `f80x2` (as on aarch64): the T02
32-bit profile admits vectors in memory and lane pointers with this evidence
(`../pointer-width/check.sh`, which also runs `Model.lean wasm32-wasi-0.17.1.txt --skip f80x2`).

`f80_image.zig` prints the whole memory image (padding included: the storage is filled with a5
before a volatile store) of `@Vector(n, f80)` and `[n]f80` for n = 1..5, before and after a store
through `&v[0]` and `&v[n - 1]`. `f80_image.sh ZIG TARGET MODE` builds and runs it with a stock
Zig and compares the output with `f80/<version>/<target>-<mode>.txt` (`--record` writes it;
`--container linux/arm64` runs an aarch64-linux build in a container, `--container linux/amd64`
with `AIR2LEAN_ROSETTA=1` an x86_64-linux one under Rosetta). Recorded with the LLVM backend in
Debug and ReleaseSafe (BM-4), baseline CPU, for Zig 0.14.1–0.17.1 on aarch64-macos (Apple M1),
aarch64-linux (a `linux/arm64` container) and x86_64-linux (a `linux/amd64` container). On
x86_64-linux at every version, and on aarch64 up to Zig 0.16.0, the vector is bit-packed (10
bytes a lane, the model's `Vec.packedEnc`; the same images on the three targets). From Zig 0.17.1 on both aarch64
targets it is the image of `[n]f80`: size `16 * n`, alignment 8, lane `i` at byte `16 * i`
followed by 6 bytes the store writes from undefined padding (the printed values there are
whatever the source held). The translator rejects these 0.17.1 vectors until the model has that
layout.

## Element stride

`probe_strided.zig` prints the layout of the self-hosted x86_64 backend (`-fno-llvm`), which
keeps integer and float lanes at their ABI stride: `@sizeOf`/`@alignOf` of 812 vector types and
the images of 16 vectors around lane stores. `ModelStrided.lean` prints the same lines from
`ZigLean/VecStride.lean` (`Vec.stridedEnc`, `x86VecSize`) and compares them with
`stage2-x86_64-linux.txt`, the output of the stock compilers of Zig 0.14.1, 0.15.2, 0.16.0 and
0.17.1 (Debug and ReleaseSafe, baseline CPU, a `linux/amd64` container under Rosetta; all eight
byte-identical). At `-mcpu=sandybridge` (AVX), `x86_64_v3` (AVX2) and `x86_64_v4` (AVX-512F) the
same compilers printed `stage2-x86_64-linux-<cpu>.txt` (Zig 0.14.1 at `sandybridge` its own
`-0.14.1` file: its `bool` rule needs AVX2), which `ModelStrided.lean` gives at the CPU's
features (`strided.sh`'s `models`); only alignments and the padding they add differ. Rosetta has
no AVX-512: the `x86_64_v4` programs ran without executing an AVX-512 instruction, so their
evidence is the compile-time layout (`@sizeOf`/`@alignOf`) and the images the backend wrote with
AVX2-or-older instructions; nothing ran on AVX-512 hardware.

The translator uses this layout for every `stage2_x86_64` profile, at its CPU's features
(`docs/vector-proofs.md` §Element-stride layout). `strided_mem.zig` stores vectors of `u9`,
`i9`, `i24`, `u8`, `u32`, `f80` and `bool` lanes (in a one-item array, a struct field or an array
of two) and reads their bytes, or loads stored bytes as a vector; `air-strided/<version>` holds
the AIR that the patched compilers of 0.14.1–0.17.1 exported from it (`exports.json`:
`-ODebug -fno-error-tracing -fno-llvm -fno-lld -target x86_64-linux -mcpu=baseline`;
`scripts/fixture-exports.py export vector-layouts`),
`strided_mem_main.zig` prints its results natively (`strided-mem-x86_64-linux.txt`: the stock
compilers of the four versions, Debug and ReleaseSafe, all identical), and `StridedChecks.lean`
(`strided_mem_checks.py`) checks those results as kernel-checked runs of each version's
translation. `strided_lanes.zig` (`air-strided-lanes/<version>`) initializes vectors of integer,
float and `bool` lanes lane by lane and stores and loads lanes through lane pointers passed to
functions (also a constant lane pointer into a global); `strided_runtime.zig`
(`air-strided-runtime/0.15.2`) stores at runtime indices, which only 0.15.2's self-hosted backend
compiles. Their `_main.zig` programs printed `strided-lanes-x86_64-linux.txt` (four versions,
Debug and ReleaseSafe, identical) and `strided-runtime-x86_64-linux.txt` (0.15.2), checked as
`StridedLanesChecks.lean` and `StridedRuntimeChecks.lean` (`strided_mem_checks.py lanes|runtime`).
`strided_avx.zig` (`air-strided-avx/<cpu>/<version>`: `sandybridge` and `x86_64_v4` for the four
versions, `x86_64_v3` for 0.17.1 and 0.14.1) stores arrays of two vectors whose size the CPU sets
(`f80`x5, `u64`x5, `bool`x300, `bool`x520), also through lane pointers, and reads the second
vector's bytes; `strided_avx_main.zig` printed `strided-avx-x86_64-linux-<cpu>.txt` (four
versions, Debug and ReleaseSafe, identical per CPU except 0.14.1 at `sandybridge`), checked as
`StridedAvx<Cpu>Checks.lean` (`strided_mem_checks.py avx-<cpu>`).
The C backend (`-ofmt=c`, the C file compiled with the same compiler's `zig cc` on
x86_64-linux-musl) lays every vector out as the array `[n]T`, a `bool` lane in a byte:
`probe_strided.zig` printed `stage2-c-x86_64-linux.txt` (four versions, Debug and ReleaseSafe,
identical), which `ModelStrided.lean … c` gives (`Zig.VecStride.array`). `c_mem.zig`
(`air-c/<version>`) stores and loads vectors of `u8`, `u16`, `u32`, `f64`, `f80` and `bool` lanes
in arrays and a struct; `c_mem_main.zig` printed `c-mem-x86_64-linux.txt` (four versions, Debug
and ReleaseSafe, identical), checked as `CChecks.lean` (`strided_mem_checks.py c`). The
translator rejects a C-backend vector of padded integer lanes in memory (`c_padded.zig`,
`air-c-padded/0.17.1`), the C backend's lane pointers, and every vector in memory of a
C-backend profile outside x86_64-linux Debug/ReleaseSafe (the `c_mem.zig` export relabelled
ReleaseFast).
`strided.sh` runs every comparison and the designated mutants (`strided_mutants.py`); `--native`
also rebuilds and reruns the programs with the stock compilers that are set.

The probe builds its vectors lane by lane: the 0.14.1 self-hosted backend, run under Rosetta,
gave a wrong image for the coercion of a `[16]bool` array to a vector (`00 80` for `2d 80`; 9
lanes were right, 15 and more wrong; 0.15.2 and later were right). That is a value operation,
not a layout, and was not checked on x86_64 hardware.

```sh
lake build ZigLean.VecStride Air2Lean air2lean
bash tests/roadmap/vector-layouts/strided.sh
AIR2LEAN_ZIG_NATIVE=zig bash tests/roadmap/vector-layouts/strided.sh --native   # x86_64-linux
```
