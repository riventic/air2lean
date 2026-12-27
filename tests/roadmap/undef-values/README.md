# Values with undefined parts

A function can return, pass, store and copy a value of which a part is `undefined`
(`return .{ .len = 0, .buf = undefined }`). The translation carries such a value as its bytes, `Zig.Bytes T`,
wherever every use of it takes bytes ([generated-code.md](../../../docs/generated-code.md), "Values with undefined
parts"): a copy keeps the undefined bytes, and a read decodes only the part that it reads.

`values.zig` has one function per kind of value (struct, array, tuple, nested struct, struct with a pointer, optional,
error union, tagged union, scalar) and one per way that it goes (a comptime-known or a run-time result, a parameter,
a result passed on, a block result, copies between locals, a field of another value, a function pointer, an array
that a loop fills from its own earlier items). Each `ok*`
root reads defined parts only. Each `bad*` root reads the undefined part.

| Check | What it shows |
|---|---|
| `Eval.lean` against `expected.txt`, all four Zig versions | the `ok*` roots give the native results; a read of an undefined part is `.unspecified` |
| `check.sh --native` | the compiled `values.zig` prints the defined lines of `expected.txt` (Debug and ReleaseSafe) |
| `Copy.lean` | a copy from memory (`Zig.Bytes.Copy`) defines no padding and no payload of `null`, of an error or of an inactive variant |
| `test_rejected.py` over `rejected.zig` | an undefined constant is rejected where a use needs the whole value: an addition, a null test of a pointer |
| the mutants in `check.sh` | an undefined part replaced by its filler, defined by a copy or lost in the value made of it, an ignored optional flag and an ignored error code each give a wrong row |

```sh
lake build air2lean ZigLean
bash tests/roadmap/undef-values/check.sh
AIR2LEAN_ZIG_NATIVE=<stock zig> bash tests/roadmap/undef-values/check.sh --native  # Docker
```

Undefined constants in stores and call arguments that no function reads: [undef-operands](../undef-operands/README.md).
Undefined locals: [undef-locals](../undef-locals/README.md).
