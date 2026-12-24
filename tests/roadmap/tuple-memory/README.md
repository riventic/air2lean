# Tuples in memory

L07's tuple storage ([`docs/aggregate-casts.md`](../../../docs/aggregate-casts.md) §Tuples in
memory). A tuple keeps its fields in declaration order at every Zig version: each field at the end
of the fields before it rounded up to its alignment, the size the end rounded up to the largest
field alignment. The translator accepts a tuple whose exported layout is that rule
(`tupleLayoutError?`, `Air2Lean/Check.lean`) and stores it by its fields' dictionaries
(`Zig.Enc.tupleCons`, lawful by `ZigLean/Mem/TupleLaws.lean`).

| File | Role |
|---|---|
| `tuple_memory.zig` | The cases: a tuple stored and loaded, read back byte by byte, addressed by a field pointer, passed by pointer, nested in a tuple, held by a struct, an array, an optional and a tagged union, with an optional error field and with a slice field. Compiles on 0.14.1, 0.15.2, 0.16.0 and 0.17.1 |
| `tuple_fields.zig` | Tuples and an `auto` struct with comptime fields, which have no storage ([docs](../../../docs/aggregate-casts.md#tuples-in-memory)), and [in-memory coercions](../../../docs/aggregate-casts.md#in-memory-coercions) of an error union, an optional error, an error union with a slice payload and a tuple into larger error sets. Compiles on all four versions |
| `zero_bit.zig` | A tuple with a `void` field: a runtime zero-bit field from 0.16, a comptime field before. Translated at every version |
| `zero_align.zig` | `struct { u8, [0]u64 }` read through a pointer: size 1, alignment 8 from 0.16 (rejected: not the tuple rule, `docs/upstream/tuple-size-alignment.md`). Before, the `[0]u64` is a comptime field and the tuple is its `u8` (translated) |
| `air/<version>/{tuple_memory,tuple_fields,zero_bit,zero_align}/` | Patched-compiler exports (x86_64-linux, baseline, ReleaseSafe), declared in `exports.json` and pinned by `exports.lock.json` (`scripts/fixture-exports.py`) |
| `TupleMemory/<version>/{Gen,Fields}.lean` | The retained translations of `tuple_memory.zig` and `tuple_fields.zig` (`<version>` as a name: `V0_17_1`) |
| `TupleMemory/RecordShape.lean` | Struct encodings emitted as `Zig.Enc.record` (`Holder`, the threadsync `Thread_WaitGroup`, `Tally` and `Box`) equal, by `rfl`, the literal instances the translator wrote before (`Zig.Enc.fields` and the field-by-field `do` block). Kernel-checked bytes, padding and `.unspecified`/`.illegal` outcomes |
| `TupleMemory/<version>/Model.lean` | The tuple dictionary's byte order and lawfulness (`byteAt_order`, `t3_lawful`), kernel-checked results (`decide +kernel`) of each translation, then `main` prints `native.zig`'s lines. Written for 0.17.1; the older versions' modules are that one with the version renamed (`scripts/fixtures.py instance ... --write` after an edit) |
| `TupleMemory/<version>/Walk.lean` | `fsym` walks the accesses through field pointers (`sumPtr`, `fieldPtr`, `nested`, `inStruct`) for every operand and every value the tuple held before: a pointer parameter, a global tuple, a tuple in a tuple and a tuple in a struct. Per version as `Model.lean` |
| `TupleMemory/<version>/FieldsWalk.lean` | `fsym` walks `tuple_fields.zig`: a comptime field in the code but not in memory, and the coercions for every operand. Per version as `Model.lean` |
| `native.zig`, `expected/<version>-<arch>.txt` | The native program (volatile operands) and its output on x86_64-linux-musl and aarch64-linux-musl, ReleaseSafe and Debug |
| `expected/wrong.txt` | Results of wrong layouts (the `auto` struct order, swapped fields, a dropped optional): designated mutants of `assurance/mutation-map.json` (L07), each of which the comparison must reject |
| `test_cli.py` | Rejections, on edits of 0.17.1 and 0.15.2 exports: a layout that is not the tuple rule (offsets, size, alignment), an instruction that addresses a comptime field, a constant with a comptime field on a self-hosted backend, a coercion into a smaller error set |

```sh
lake build ZigLean Air2Lean air2lean
bash tests/roadmap/tuple-memory/check.sh                    # every version: translate, compare, prove, model = both targets
AIR2LEAN_ZIG_NATIVE=<stock zig V> bash tests/roadmap/tuple-memory/check.sh --native V
python3 -B scripts/fixture-exports.py verify tuple-memory   # fresh exports equal air/ (export: rewrite)
```

`--native` runs in Docker `linux/amd64` and `linux/arm64`; `AIR2LEAN_X86_64_RUN` and
`AIR2LEAN_AARCH64_RUN` replace the runner (empty: the host).
