# Illegal-behaviour fixtures

Evidence for [docs/illegal-behavior.md](../../../docs/illegal-behavior.md): every op's model
checks its own illegal-behaviour precondition and throws `.illegal`, with or without a Sema
safety check before it.

| File | Content |
| --- | --- |
| `ib.zig`, `air/`, `Gen.lean` | functions that reach unchecked illegal behaviour, their 0.16.0 ReleaseSafe AIR (`-target x86_64-linux -mcpu=baseline`) and its retained translation |
| `Cases.lean` | the generated functions on each input class: `.illegal`, and a legal control row |
| `Runtime.lean` | the runtime ops (`Zig.Float.divExactTrunc`, `Zig.memcpy`, `Zig.checkIndex`, `Zig.checkSentinelIndex`, `Zig.checkAddr`, …) directly |
| `mutations.py` | emitter-output mutants that drop one op's check; `Cases.lean` must reject each |
| `probe.zig`, `probe-air/`, `expected.json`, `probes.py` | IB the translator rejects, and the documented gaps, each translated alone |
| `forlen.zig`, `for-air/<version>/` | `for` over a slice and a range or an array without safety, exported by every supported version: each translation has the patched Sema's length check (`.illegal`), and an export without `unchecked_ib` is rejected (`expected.json`) |
| `aligncast.zig`, `align-air/<version>/`, `AlignCases.lean` | `@alignCast` without safety in every pointer cast shape (`*T`, `?*T`, `[*c]T`, `*allowzero T`, slices; unwrap, wrap, null conversion), exported by every supported version: each translation checks the operand's address itself (`Zig.checkAlign`), `.illegal` for a misaligned operand, and null passes |
| `shiftguard.zig`, `shift-air/<version>/`, `ShiftCases.lean` | shifts of a 24-bit integer with Sema's shift-amount check on some paths only (one branch without safety, a checked shift before an unchecked one, two amounts), exported by every supported version: in each translation only a shift that its own check guards is total, and every other one gives `.illegal` for an amount of 24 or more; a vector shift checks the amount of every lane itself |
| `shift_cli.py` | hand-made AIR (edits of the `shift-air` exports, every version): a signed shift amount and one wider than `Log2Int` are rejected by the checker, and a check that is not next to its `>>` does not guard it (`Zig.shrChk`) |
| `operands.zig`, `operand-air/<version>/`, `operand_cli.py` | one function per value-op family (comparison, arithmetic, division, `@min`, bitwise, overflow, `@mulAdd`, `not`, `neg`, `@abs`, `@select`, `aggregate_init`), exported by every supported version, and hand-made edits of it: operands or a result of another type are rejected by the checker (`CheckCtx.checkOperandTypes`, [input-validation.md](../../../docs/input-validation.md) §Operand agreement), each export unedited translates; the `aggregate_init` of a sentinel-terminated array appends the type's `sentinel_value`, and an export without it (or with one of another type) is rejected |
| `sentinels.zig`, `sentinel-air/<version>/`, `SentinelCases.lean`, `sentinels_native.zig`, `native/sentinels.txt` | arrays with a sentinel made at runtime (`aggregate_init`, Zig 0.17's array `splat`) of every item kind whose sentinel the exporter writes (integers of 8, 32 and 48 bits, signed and unsigned, `f32`, `f64`, `bool`, an enum), exported by every supported version: each translation reads every item and, at index `len`, the sentinel as the native build does (the same rows from 0.17.1, 0.16.0, 0.15.2 and 0.14.1) |
| `cli_common.py` | the plumbing that `shift_cli.py` and `operand_cli.py` share: the translator run on one edited export per version, and the accepted / rejected assertions |
| `SafetyCheck.lean` | the one recognizer of a Sema safety check (`Inst.safetyCheck?`) on hand-made instructions: Sema's shape is found, each shape near it is not, for the shift count, the float `@divExact` and the sentinel slicing; a call of `exactDivisionRemainder` outside a check is rejected |
| `native.zig`, `native/` | what ReleaseSafe and ReleaseFast builds return for the same input classes |

```sh
tests/roadmap/illegal-behavior/check.sh
# optional: AIR2LEAN_ZIG=<stock 0.16.0 zig> reruns native.zig and sentinels_native.zig
python3 scripts/fixture-exports.py verify illegal-behavior   # re-exports the AIR (patched compilers)
```

The AIR is declared in `exports.json` and pinned by `exports.lock.json`; `check.sh` checks the
lock.

The native rows are illegal behaviour, so the builds may disagree with each other (for
example a float `@divExact` of `2^-1074` by `1` is `0` in ReleaseSafe and `2^-1074` in
ReleaseFast). The model gives `.illegal` for every one, so the differential harness never
compares them: it counts them as `illegal` exclusions in every optimize mode.
