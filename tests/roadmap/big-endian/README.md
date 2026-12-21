# Byte order: a big-endian profile (T03)

One source, `big_endian.zig`, exported with the repository's patched Zig 0.17.1, 0.16.0, 0.15.2
and 0.14.1 for
`s390x-linux` and `mips64-linux` (big endian; MIPS64 n64, `mips64r2` baseline) and
`x86_64-linux -mcpu=baseline` (little endian) (`air/<version>/<target>/`). The three exports of
one version are the same AIR except for their profile, and the two big-endian translations are
the same text apart from the profile header and namespace. Every function observes byte order
up to 0.16: `@bitCast` of integers, floats, packed structs and `extern` structs to and from byte
arrays, byte views of integers and floats in memory, an `extern union` read through another
field, and bit-pointer loads and stores into a packed struct whose bytes are read or written one
by one. From 0.17 on, `@bitCast` is the logical bit order (`docs/bitcast-semantics.md`): those
casts give the same bytes on both targets, natively and in the model, and the byte order shows
through memory only. 0.17 has no `@bitCast` of an `extern struct`, so `externToBytes` reads its
bytes through a pointer there (one source line, selected by `zig_version`). `reject.zig` holds
s390x operations outside the qualified big-endian model (`air/<version>/s390x-reject/`), and
the two byte views of a vector in memory (`vecByte`, `vecFromBytes`): a `@ptrCast`
between a vector and an array is illegal behaviour (langref §Vectors,
`docs/illegal-behavior.md`), rejected for every profile. `wide_align.zig` exercises the
16-byte vector `V4` in memory. On s390x its alignment is 8 bytes from Zig 0.17 and 16 bytes
on the older versions. The CLI test checks the alignment cap on all four versions.

| File | Role |
|---|---|
| `BigEndian/<version>/<target>/Gen.lean` | Retained translations (`<version>` as a name: `V0_17_1`, `V0_16_0`, `V0_15_2`, `V0_14_1`; `<target>` `S390x`, `Mips64`, `X64`; profiles `abi64-be-v1`, `abi64-le-v1`) |
| `expected-gen.diff` | Their only differences, on each version: header, namespace, `open scoped Zig.BigEndian`, the `.big` bit-pointer accesses |
| `BigEndian/<version>/Proofs.lean` | Kernel-evaluated byte-level facts of each version's translations. Written for 0.17.1 (`@bitCast` in logical order) and 0.16.0 (memory reinterpretation); the 0.15.2 and 0.14.1 files are 0.16.0's renamed (`scripts/fixtures.py instance ... --write` after an edit) |
| `BigEndian/Lines.lean`, `BigEndian/<version>/<target>/Diff.lean` | The model of one translation on `native.zig`'s inputs, in its output format. Written for 0.17.1 x86_64-linux; the other modules are that one with the version and target renamed (`scripts/fixtures.py instance ... --write` after an edit) |
| `native.zig` | The native program: the same 115 cases |
| `observed/<version>-<arch>-linux-musl-ReleaseSafe.txt` | Its output with stock Zig `<version>`: s390x under qemu (Docker `--platform linux/s390x`), mips64 (`mips64-linux-muslabi64`) under the Docker VM's qemu-mips64 binfmt handler, x86_64 under Docker `linux/amd64`. The s390x and mips64 outputs are identical |
| `test_cli.py` | Profile acceptance, mixed/contradictory endian metadata and the fail-closed rejections, on each version's exports |
| `names.zig`, `air/<version>/names/<target>/` | `@tagName` (an exhaustive enum and a non-exhaustive `enum(u16)`) and `@errorName`, and a name slice stored in memory read back byte by byte; its test is endian-aware |
| `BigEndian/Names/<version>/<target>/Gen.lean` | Their retained translations |
| `BigEndian/Names/<version>/Proofs.lean` | Kernel-evaluated facts on each target: the name's length and bytes, the sentinel at index `len`, out of bounds after it, no name for an unnamed tag, and the stored length's least significant byte (byte 7 at big endian, byte 0 at little endian). Written for 0.17.1; each older version's file is that one renamed (`scripts/fixtures.py instance ... --write` after an edit) |
| `packed_bits.zig`, `air/<version>/packed_bits/<target>/` | Packed unions (16-bit and `u12`, with an integer, float and packed struct field) and packed structs with a float field or a packed union field: their bytes in memory, stored whole and through bit-pointers, and field reads; its test is endian-aware |
| `BigEndian/PackedBits/<version>/<target>/Gen.lean` | Their retained translations |
| `BigEndian/PackedBits/<version>/Proofs.lean` | Kernel-evaluated facts on each target: the bytes and field values the native test expects, and the model's undefined bytes (a NaN field's, a `u12` union's padding). Written for 0.17.1, each older version's file is that one renamed |
| `vector_lanes.zig`, `air/<version>/vector_lanes/<target>/` | Vectors of `u9`, `i9`, `u12`, `u4`, `u1`, `u24`, `bool` and `u16` lanes stored whole and read or written through lane pointers, and an undefined vector filled lane by lane in both orders; its test is endian-aware |
| `BigEndian/VectorLanes/<version>/<target>/Gen.lean` | Their retained translations |
| `BigEndian/VectorLanes/<version>/Proofs.lean` | Kernel-evaluated facts on each target: the lanes the native test expects, the big-endian memory images the native lane probe printed, and the lane-by-lane fills that the model's defined-low-prefix bytes leave `.unspecified` (lane 0 first at big endian, the last lane first at little endian). Written for 0.17.1, each older version's file is that one renamed |

`ZigLean/Endian.lean` parameterizes the byte order; `ZigLean/EndianLemmas.lean` (proof-only)
proves the integer, float, slice, optional-slice and vector round trips at both orders and the
bit-pointer frame at both orders. The `.little` definitions are the existing model by `rfl`.

Run under the serialized build queue:

```sh
lake build ZigLean Air2Lean air2lean ZigLean.EndianLemmas
bash tests/roadmap/big-endian/check.sh          # translate, compare, prove, model = observed, reject
AIR2LEAN_ZIG_NATIVE=<stock zig V> bash tests/roadmap/big-endian/check.sh --native V
python3 scripts/fixture-exports.py verify big-endian
```

The AIR is declared in `exports.json` and pinned by `exports.lock.json`; every `check.sh` and
`concurrency.sh` run checks the lock, and `verify` re-exports with the patched compiler and
compares byte for byte.

`check.sh` requires the model's lines of each version and target to equal the retained
observation. `--native V` builds `native.zig` with stock Zig `V` for the three targets, runs it
(Docker by default; set `AIR2LEAN_S390X_RUN=qemu-s390x-static`,
`AIR2LEAN_MIPS64_RUN=qemu-mips64-static` or `AIR2LEAN_X86_64_RUN=` for a direct runner;
`elf-abiversion.py` clears the mips64 executable's EI_ABIVERSION byte, which the binfmt
handler's magic does not match), and requires its output to equal the retained observation; it
also runs `names.zig`'s test on the three targets. Of
the 115 lines, 82 differ between the two byte orders on 0.16.0 (whose output 0.15.2 and 0.14.1 repeat
line for line) and 56 on 0.17.1. These are
bounded observations of one target, backend (`stage2_llvm`) and mode (`ReleaseSafe`); they do
not establish binary correspondence.

## Concurrency and allocator models (`concurrency.zig`)

Atomics, threads and the allocator model on both byte orders, the futex wait on x86_64 only
(below). The atomic messages of
`ZigLean/Mem/Thread.lean` are the location's memory bytes, read and written as a little-endian
integer. At `.big`, `ZigLean/Conc/Endian.lean` conjugates every integer atomic op by `byteSwap`:

- a load swaps the value it read;
- a store, and the operands of a `cmpxchg`, are swapped before the write or the comparison;
- an RMW applies the op to the swapped old value and writes the swapped result
  (`atomicRmwFnAt`).

The checker admits big-endian atomics on representations of at most 8 bits or of a whole number
of bytes. A `u12` atomic fails closed (`reject.zig`'s `atomicU12`). Pointer atomics keep their
symbolic bytes. The std allocator and thread models read no integer from memory, so they are
admitted on big-endian profiles. The OS rows are not (`checkOsCall`): the futex row compares the
word as it reads it, so std's futex wait is rejected there (below).

This fixture is a model-against-native comparison of byte order and contains no theorem.
s390x-linux and mips64-linux have no memory-model qualification (premise ORD-06,
`memory_model.unqualified` in `assurance/premises.json`): `scripts/premises.py` fails a
concurrency theorem about these translations, and `scripts/claims.py` rejects such a goal. The
observations below are schedule-independent results under qemu user-mode emulation; they are not
evidence about the hardware's memory ordering.

Each function observes byte order: an atomic store read back through its bytes, plain bytes
read atomically, an RMW carry across a byte, a 64-bit `cmpxchg`, a signed `Max`, two threads
adding to one word, a heap word from `Allocator.create`, and a futex wait (0.15.2) whose
expected value is the word's bytes in the other order. That wait returns at once; under a
byte-order mistake the model would sleep forever. The wait is std's `Thread.Futex.wait`,
translated down to the OS futex row (`os.linux.futex_4arg`, 0.14.1 `futex_wait`; premise
OSF-01), which models little-endian targets only. So the futex case is translated and run on
x86_64-linux only. On s390x and mips64 the closure's `stop` leaves it out of the concurrency
exports; `futex_reject.zig` exports it on its own with its std closure
(`air/<version>/futex-reject/<target>`, Zig 0.15.2 and 0.14.1), and `test_cli.py` requires
the translator to reject it with the OS row's reason (`… has no OS model for a big-endian
target`). The native program still prints the futex line on every target; on the big-endian
targets `concurrency.sh` compares the model's lines with the observation without it.

| File | Role |
|---|---|
| `air/<version>/concurrency/<target>/` | Exports for Zig 0.17.1 and 0.15.2 (`std.Thread.Futex` exists only up to 0.15.2), for s390x-linux, mips64-linux and x86_64-linux |
| `BigEndian/Conc/<version>/<target>/Gen.lean` | Retained translations (`<version>` as a name: `V0_17_1`; `<target>` `S390x`, `Mips64`, `X64`) |
| `futex_reject.zig`, `air/<version>/futex-reject/<target>/` | The futex case and its std closure for Zig 0.15.2 and 0.14.1, s390x-linux and mips64-linux: rejected (`test_cli.py`) |
| `BigEndian/Conc/<version>/<target>/{Run,Diff}.lean`, `BigEndian/Conc/V0_15_2/X64/Futex.lean` | The model's lines. Each case runs under 24 scheduler oracles and must give the same result under all of them. Written for 0.17.1 x86_64-linux (`Futex`: 0.15.2 x86_64-linux only); the other modules are those with the version and target renamed (`scripts/fixtures.py instance ... --write` after an edit) |
| `concurrency_native.zig`, `observed/concurrency-<version>-<target>.txt` | The native program and its output |

```sh
bash tests/roadmap/big-endian/concurrency.sh                  # translate, compare, model = observed
AIR2LEAN_ZIG_NATIVE=<stock zig V> bash tests/roadmap/big-endian/concurrency.sh --native V
```

The model's lines equal the native output on all three targets and both versions (0.17.1, 0.15.2;
on the big-endian targets without the futex line). The two
big-endian targets give identical lines, and they differ from x86_64 on 5 of the 7 or 8 lines.
