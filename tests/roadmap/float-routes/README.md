# Routes of the float operations (F02)

A native build can compute a float operation in more than one way: by compiler_rt's helper, by LLVM's
exact folding, or by a rewrite to another helper. The model has a value only where every way gives the
same one ([docs/floats.md](../../../docs/floats.md#routes)). `HelperRow.all` in
`Air2Lean/Air/FloatRoutes.lean` lists the operations that a build always computes by the helper alone.

- `probe.zig`: one function per operation, format and operand pattern (run-time and known operands,
  literals on either side, powers of two, chains of conversions).
- `probe.py`: compiles it for 32 builds (backend, target and Zig version) in the four build modes and
  reads the code. A row says `one` only if in every mode and pattern the function calls the helper;
  otherwise `differ` with the first pattern that has no such call. Nothing runs.
- `record.txt`: the result.
- `Routes.lean`: the table is the record, in both directions; it fails closed for every build
  without a row; an operation without routes has the IEEE function as its model; and the counterexamples,
  operands on which two routes differ.
- `mutations.py`: mutants of the table (its default, a row without evidence, a condition dropped) and of
  the library (a route dropped, the first route's value). Each fails Routes.lean.

A pattern that LLVM rewrites and that `probe.zig` does not have would be missed: add it there, regenerate
the record, and `Routes.lean` shows the rows that no longer hold.

```sh
bash tests/roadmap/float-routes/check.sh                    # under build-guard, no Zig
python3 -B tests/roadmap/float-routes/probe.py --check      # the stock compilers, about 10 s
```
