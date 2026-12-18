# A write of part of an `extern` or `packed` union field

The regression of
[`docs/architecture-audit/2026-12-17-union-field-write-default.md`](../../../docs/architecture-audit/2026-12-17-union-field-write-default.md).
A write such as `u.w.lo = v` changes only the bytes (or bits) of `lo`; the other bytes of `u`
keep their values, even where they are no value of `w`'s type (a `bool` byte other than 0 or 1,
an enum tag without a name, a pointer's bytes, padding). Before the fix the model decoded the
whole field, took `default` where the bytes were no value, and wrote that value back. A local
with a place inside such a field is now memory (`Air2Lean/Memory.lean`'s `rawFieldPtrs`), where
the store writes only what it covers.

`errorKept` starts with `error.Busy` in an `anyerror!u32`. It recovers a union
pointer from `*anyopaque`, copies the union, writes the payload field and stores
the copy back. The expected result is 1 for the original error, 2 for a different
error and 0 for success. Each version's `errorKept_busy` theorem checks the result.

| File | Role |
|---|---|
| `union_field_write.zig` | The cases: a write behind a `bool` byte `2` (directly, through a field pointer, two levels down, in a struct local, through a copy stored back), over padding, over a pointer (`externPointer`, the finding's case), and into a packed union's packed struct at bit 0 and bit 8 behind an enum tag without a name. Compiles on 0.14.1, 0.15.2, 0.16.0 and 0.17.1 |
| `air/<version>/union_field_write/` | Patched-compiler exports (x86_64-linux, baseline, ReleaseSafe), declared in `exports.json` and pinned by `exports.lock.json` (`scripts/fixture-exports.py`) |
| `UnionFieldWrite/<version>/Gen.lean` | Their retained translations (`<version>` as a name: `V0_17_1`) |
| `UnionFieldWrite/<version>/Model.lean` | Kernel-checked results (`decide +kernel`) of each translation, then `main` prints `native.zig`'s lines. Written for 0.17.1; the older versions' modules are that one with the version renamed (`scripts/fixtures.py instance ... --write` after an edit) |
| `native.zig`, `expected/<version>-<arch>.txt` | The native program (volatile operands) and its output on x86_64-linux-musl and aarch64-linux-musl, ReleaseSafe and Debug |
| `mutations.py` | Designated mutants of the 0.17.1 translation (`assurance/mutation-map.json`, L07): the old decode-then-default write, a store of the wrong width, a bit-pointer store at the wrong bit offset; `check.sh` builds each and requires the model to fail |

```sh
lake build ZigLean Air2Lean air2lean
bash tests/roadmap/union-field-write/check.sh                 # every version: translate, compare, prove, model = both targets, mutants
AIR2LEAN_ZIG_NATIVE=<stock zig V> bash tests/roadmap/union-field-write/check.sh --native V
python3 -B scripts/fixture-exports.py verify union-field-write  # fresh exports equal air/ (export: rewrite)
```

`--native` runs in Docker `linux/amd64` (on Apple silicon under Rosetta: `AIR2LEAN_ROSETTA=1`,
`scripts/rosetta.sh`) and `linux/arm64`; `AIR2LEAN_X86_64_RUN` and `AIR2LEAN_AARCH64_RUN` replace
the runner (empty: the host). A model line `unspecified` matches any native value.

`externPointer` is `unspecified` in the 0.14.1 and 0.15.2 models and `0x0` natively: up to 0.15
the read of `u.w.hi` loads the whole union and reads `w` from the value (`Zig.Raw.get`), where a
pointer byte read as an integer is `.unspecified`, an over-approximation. From 0.16 the read is a
load of `hi`'s bytes, whose pointer bytes `Zig.load` exposes, and the model gives `0x0`.
