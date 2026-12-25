# Encode/decode exactness

The regressions of [`docs/architecture-audit/enc-exactness.md`](../../../docs/architecture-audit/enc-exactness.md)
(BUG-1, integers with padding bits; BUG-3, `?E` at a padded error width) and
[`docs/architecture-audit/model-handle-bytes.md`](../../../docs/architecture-audit/model-handle-bytes.md)
(BUG-2, the bytes of a `std.mem.Allocator`). Every value <-> bytes pair of the model is exact or
`.unspecified`: the model never reads a value from bits that native code leaves open.

| File | Role |
|---|---|
| `enc_exactness.zig` | Integers with padding bits (`i10`, `u24`, `i24`, an `enum(u24)`) read from bytes their own store did not write, stored over other bytes, and round-tripped; a `bool` byte; `bool` loads of bytes a `bool` store did not write (a `u8` store, an atomic `u8` or `bool` store, `@memset`, a bit-pointer store over `undefined`: premise TRU-07 up to 0.16). Compiles on 0.14.1, 0.15.2, 0.16.0 and 0.17.1 |
| `opaque_bytes.zig` | An allocator's `vtable` word read as a `u64` |
| `union_padding.zig` | BUG-4: the fields of a packed union with padding bits (`i24` written, `u24` read; 7, 8, 24, 32 and 33 bits; a local, a global, a pointer) |
| `opt_error.zig` | BUG-3: a `?E` and an `E!void` in memory at a 6-bit error width (`--error-limit 63`); rejected for 0.17.1 with the LLVM backend, translated for 0.14.1–0.16.0; 0.17.1 relabelled to the self-hosted x86_64 backend is rejected for its 1-byte error code |
| `EncExactness/<version>/{OptError,OptErrorModel}.lean` | 0.14.1–0.16.0: the retained translation of `opt_error.zig` and its kernel-checked results (written for 0.16.0, the others renamed) |
| `opt_error_native.zig`, `opt_error_main.c`, `expected/opt-error-<version>-<arch>-<mode>.txt` | The native program of `opt_error.zig` (an object with a C `main`: `std`'s start code does not compile at a 6-bit error width) and its outputs; 0.17.1 ReleaseSafe prints `sameOptAndErr: 0x0`, the counterexample |
| `air/<version>/{enc_exactness,opaque_bytes,union_padding}/` | Patched-compiler exports (x86_64-linux, baseline, ReleaseSafe), declared in `exports.json` and pinned by `exports.lock.json` (`scripts/fixture-exports.py`) |
| `EncExactness/<version>/{Gen,Opaque,UnionPadding}.lean` | Their retained translations (`<version>` as a name: `V0_17_1`) |
| `EncExactness/<version>/Model.lean` | Kernel-checked results (`decide +kernel`) of each version's translations, then `main` prints `native.zig`'s lines. Written for 0.17.1; the older versions' modules are that one with the version renamed (`scripts/fixtures.py instance ... --write` after an edit) |
| `EncExactness/<version>/Expected.lean` | The values that differ between versions, written per version (not an instance): the `u8` read of a stored `bool` (`boolByte`: 1 from 0.17, unspecified up to 0.16, `Zig.boolEncLoose`) and the `u24` read of a union initialized through its `i24` field (`initThenUnsigned24`: unspecified from 0.17) |
| `EncExactness/Rows.lean` | One kernel-checked row per value kind of the memory model: exact round trip, undetermined bits `.unspecified` |
| `native.zig`, `expected/<version>-<arch>-<mode>.txt` | The native program (volatile operands) and its output on x86_64-linux-musl, aarch64-linux-musl and aarch64-macos (`<arch>` `aarch64-macos`, run on the dev Mac), ReleaseSafe and Debug, and x86_64 `Debug-llvm` (`-fllvm`) |

```sh
lake build ZigLean Air2Lean air2lean
bash tests/roadmap/enc-exactness/check.sh                  # every version: translate, compare, prove, model = both targets
AIR2LEAN_ZIG_NATIVE=<stock zig V> bash tests/roadmap/enc-exactness/check.sh --native V
python3 -B scripts/fixture-exports.py verify enc-exactness   # fresh exports equal air/ (export: rewrite)
```

`--native` runs in Docker `linux/amd64` and `linux/arm64`; `AIR2LEAN_X86_64_RUN` and
`AIR2LEAN_AARCH64_RUN` replace the runner (empty: the host; CI uses the host and
`qemu-aarch64-static`). A model line `unspecified` matches any native value; every other line
must equal the LLVM outputs: ReleaseSafe on the three targets, Debug on aarch64 and x86_64
`Debug-llvm`. The x86_64 `Debug` outputs are evidence: from 0.15.2 that is the self-hosted backend, which stores a padded integer extended and loads the whole
ABI integer (`Dialect.intExtOrder?`).

`allocatorWordIsZero` is `0x0` natively and in the model: the word is the vtable's address
(`allocatorWord_address`; `opaque_bytes.zig` is translated with `--allocator-model translated`, where
an allocator is its struct of two pointers). With the hand-written allocator the word has no value
(`EncExactness/Rows.lean`, the handle rows), and before BUG-2 was fixed the model printed `0x1`.
