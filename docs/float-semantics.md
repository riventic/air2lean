# Float-semantics labels of numerical theorems

Every numerical theorem states which float semantics it concerns. A theorem is *numerical*
when it is declared in a `ZigLean.Float.*` module, or when its checked dependency closure reaches
one. Each numerical theorem has exactly one label in `assurance/float-semantics.json`:

| Label | Concerns | Graph rule (checked) |
|---|---|---|
| `ieee` | The model's IEEE 754 semantics (`docs/floats.md` §Semantics): correctly rounded ops, comparisons, NaN classes. This is what `--float-semantics ieee` emits. It also covers ops that both modes share. | No `ZigLean.Float.CompilerRt` dependency |
| `compiler-rt@<versions>` | The ported compiler_rt helpers (`ZigLean/Float/CompilerRt.lean`, groups A, B and E–H) of the listed Zig versions. This is what `--float-semantics compiler-rt` emits. | Requires a `ZigLean.Float.CompilerRt` dependency |
| `ieee+compiler-rt@<every version>` | Both: a theorem stated for every dialect (e.g. for every `Func` of the interpreter `Air2Lean.Sem`, whose dialect selects the mode, `Sem.floatRt`), so for `--float-semantics ieee` and `compiler-rt` at every Zig version of `zig-patch/versions.toml`. | Requires a `ZigLean.Float.CompilerRt` and a `ZigLean.Float.Ops` dependency; `zig_versions` must list every supported version |
| `abstract-spec` | An abstract numerical specification: formats, encodings, exact rational values and the rounding function. It selects no operation semantics. | No `ZigLean.Float.Ops` or `ZigLean.Float.CompilerRt` dependency |
| `libm-contract@<implementation>` | Transcendental routines that meet `Zig.LibmContract` ([floats.md](floats.md#contract-of-a-transcendental-function)). `open`: every routine, the contract is a hypothesis. `libsystem` or `musl`: the platform's, by premise MTH-08; `platform`: any platform's. | Requires a dependency on `ZigLean.Float.LibmContract` or on `Zig.LibmMono` (or its intervals `Zig.LibmOp.Rises` and `Falls`), and a `ZigLean.Float.PlatformLibm` dependency exactly when the implementation is not `open`; no other label admits these |
| `fast-envelope` | The flagged operations of `@setFloatMode(.optimized)` ([research/F03.md](research/F03.md)): the statement holds for every permitted result of a use. For native code it needs premise MTH-09. | Requires a dependency on `ZigLean.Float.FastOps`; only the next label admits one too |
| `ieee+compiler-rt+fast-envelope@<every version>` | A theorem stated for every dialect whose programs may have flagged operations (every run of the interpreter `Air2Lean.Sem`). For native code of a function with them it needs premise MTH-09. | Requires what `ieee+compiler-rt` and `fast-envelope` require |

A compiler-rt label lists the Zig versions it holds for, e.g.
`{"semantics": "compiler-rt", "zig_versions": ["0.14.1", "0.15.2", "0.16.0"], ...}`.

Every label also lists the target profiles whose float rules it holds for (`targets`, a
sorted subset of `aarch64-linux`, `aarch64-macos`, `wasm32-freestanding`, `wasm32-wasi` and
`x86_64-linux`; `docs/floats.md` §Targets). Only a theorem about a wasm32 translation needs a wasm32
target; a library theorem's label may leave them out. A theorem over a translation for a target
outside this list (s390x-linux, mips64-linux: `tests/roadmap/big-endian`) lists the targets whose float
rules its functions use, as its x86_64 counterpart does: the byte order is no float rule. A theorem
about a model function used by both targets' translations, or about a translation for each
target (e.g. `Floatops.Code.op16_spec`, stated for every `FloatTarget`, and the listed
`op16_spec`, which every floatops case derives word for word), lists both. Each case theorem in
`Proofs/Floatops/ProofsCases.lean` lists its own case's version and target. A theorem whose
statement holds for one target's translation only names that target in a premise and lists
only it: `op80_spec` (`floatopsTarget = .x86_64`, the x87) lists `x86_64-linux`,
`op80_spec_aarch64` (`floatopsTarget ≠ .x86_64`, soft-float `f80`) lists both aarch64 targets. A theorem that names a
model function that only an aarch64 translation calls (`Zig.Float.softF80Chk`, `divXf3`,
`divTruncXf3`, `divFloorXf3`, `divCeilXf3`, `fmaFused`, `fmaRtFused`, `fmaRt017Fused`,
`sqrtF80ViaF64`) must list an aarch64 target. This rule is checked on the source only: through its target premise, a theorem
stated for one target reaches both targets' rules in its dependency closure.
Each version must be a version in `zig-patch/versions.toml`. The `op*_spec` theorems of
`Proofs/Floatops` hold for all three versions; `op128_spec_full` does too, with the `f128`
division and `@sqrt` helpers of the translation's profile. `Float.floorRtLegacyChk_eq`,
`Float.ceilRtLegacyChk_eq` and the `Float.divRt_*` lemmas state the helpers that Zig used
before 0.16.0 (`compiler-rt@0.14.1,0.15.2`); the `Float.divRt016_*` lemmas state the 0.16.0
`f128` division (`compiler-rt@0.16.0`).

Every label also carries `"correspondence": "model"`. A label is a statement about the
Lean model only. It never claims that a compiled or shipped binary behaves the same way.
Any other value is rejected, e.g. `binary`, `native` or `bit-exact`, and so is a missing
value. The differential test (`scripts/diff.sh`) and the float probe
(`scripts/floatprobe.sh`) are test evidence on the reference target, not theorems.
Lean-generated companions are reported as `compiler-generated` and need no label of their
own: equation, `inj`/`injEq`, `sizeOf_spec`, sparse-case and abstracted `_proof_` lemmas.

`module_defaults` gives one label to a family of modules (module-name prefix → label fields
plus a `reason`). The prefix is a string prefix of the module name, not a namespace:
`Air2Lean.Sem` covers `Air2Lean.Sem`, `Air2Lean.SemSink` and every module added later whose
name starts with it. A numerical theorem of a matching module that has no entry of its own gets
the family label, and its report record names the family (`module_default`). A theorem's own
entry wins over the default. The graph rules above are checked per theorem as for an own label,
so an `ieee` default on a theorem that reaches `ZigLean.Float.CompilerRt` is a
`float-semantics-mismatch`. The combined label `ieee+compiler-rt` exists for these families:
their theorems hold for every dialect, so for both modes and every version, and neither
`ieee` nor `compiler-rt@…` alone states that. A family whose default is the combined label
gives it to each theorem that reaches `ZigLean.Float.CompilerRt` (which must then also reach
`ZigLean.Float.Ops`). A theorem that does not reach the helper ports reaches only what both modes
share (float values, formats and shared operations) and gets `ieee`, with the family's
targets. A combined default that gives no audited theorem the combined label is a
`stale-float-semantics-label`. The combined label in a `Proofs/<Ex>` module is rejected by the source check, since a
translation selects one mode. The same holds for `ieee+compiler-rt+fast-envelope`, the label of these families since
the interpreter has the flagged operations: a theorem that reaches none of them gets `ieee+compiler-rt`, and one
that reaches them but no helper port `fast-envelope`. A default is allowed only for a family whose theorems are stated
about the interpreter or canonical form of every program, never for a model or example proof:
a prefix must start with `Air2Lean.`, so `ZigLean/Float/` and `Proofs/` theorems always state
their own label. Prefixes may not overlap (none is a prefix of another). A family whose audited modules have no numerical
theorem that takes its label is a `stale-float-semantics-label`, and the source check reports a
prefix that names no `Air2Lean/` module.

A numerical theorem of a test module (outside `Air2Lean/`, `ZigLean/` and `Proofs/`) with no entry of its own gets the
label of the family it is about: the default of the family modules that its declaration names, directly or
through the test's own declarations. Regressions of the interpreter and of the canonicalization
passes (`tests/roadmap/air-semantics`) state for one program what the family's theorems state for
every program, so their names need no entries. Families with different labels give none.

A generated AIR certificate (`Proofs/<Ex>/AirCert.lean`, [air-semantics.md](air-semantics.md)) has no
registry entry. Its theorems state runs of the interpreter, so both modes, on programs of the dialects
that the module records, and their names (`sum_loop7`) change with the program. The gate reads the
label from the module: `ieee+compiler-rt+fast-envelope` at those Zig versions and targets only, by the same
rules as a family default. A certificate whose dialect cannot be read has no label, so its
theorems fail the audit. A check's theorem over a certificate that a gate compiles
(`tests/roadmap/air-semantics/WholeProgram.lean`) has an entry with the combined label at that program's
Zig version only.

`non_numerical` lists reviewed exemptions (`module::name` → reason). A theorem may be
exempt only if its closure does not reach the float model. `checks` lists Lean test files
outside `ZigLean/`/`Proofs/` that contain anonymous float `example`s, e.g.
`tests/review/Floats.lean`. Each entry gives the labels the file covers.

## Gates

| Command | Build | Rejects |
|---|---|---|
| `python3 scripts/float-semantics.py check` | none | a `theorem` in `ZigLean/Float/`, or one whose declaration mentions float types, with no label or exemption; a label that names no declared theorem; a theorem that mentions an aarch64-only model function and whose label lists no aarch64 target; an unlisted float check file; a module default that names no module; a compiler-rt helper in a check without a compiler-rt label; a compiler-rt label in a `Proofs/<Ex>` module whose translation (`Gen.lean` header, else `examples/<ex>/translate.args`) selects `ieee`; a generated header claiming correspondence other than `model`; any malformed or binary-correspondence label |
| `scripts/assumptions.sh`, `scripts/fixtures.py audit` (the audited fixture modules) | yes | on the checked declaration graph: an unlabeled numerical theorem (`unlabeled-numerical-theorem`), a label that contradicts the graph rules above or an exempt theorem that is numerical (`float-semantics-mismatch`), and a label or exemption for an audited module that names no checked theorem or a non-numerical one, or a module default that labels no numerical theorem of its audited modules (`stale-float-semantics-label`) |
| `python3 scripts/float-semantics.py check-report FILE...` | none | a report or receipt without a float-semantics summary, or with any `binary_correspondence`/`native_correspondence` other than `not_claimed`, `native_adequacy`/`source_correspondence` other than `not_attested`, or `correspondence` other than `model`. For an assumption report with its graph, it also recomputes every label and fails if one differs |

The source check is a fast pre-build filter: it reads declaration text, not the checked
environment. The audit gate is authoritative.

## Reports and receipts

`scripts/assumptions.py` adds `float_semantics` to every numerical theorem in the report.
A labeled theorem gets `scope: stated`, `label`, `semantics`, `targets`, and `zig_versions`
when the label is compiler-rt, and `module_default` (the prefix) for a family default. A generated companion gets `scope: compiler-generated`. Both kinds
have `correspondence: model` and `binary_correspondence: not_claimed`. The top-level
`float_semantics` summary records the registry SHA256 and the number of stated theorems
per label. A label violation makes the audit fail (exit 1), like an unlisted axiom.

A proof receipt (`docs/proof-receipts.md`, receipt schema 2) copies that summary plus each
stated theorem's label. `assurance/float-semantics.json` and `scripts/float-semantics.py`
are guarded receipt inputs. Sealing and verification recompute the audit labels from the
graph and the registry. They fail if the receipt or audit differs from that recomputation,
or if either claims binary correspondence.

## What a label does not establish

A label says which semantics a theorem's statement concerns. It does not show that the
selected semantics matches a target. Target matching rests on the probe and differential
tests of the reference target (`docs/floats.md` §Reference target). Generated code records
its choice in its first-line profile (`float_semantics`, `correspondence: model`), and so
do project reports (`docs/project-workflow.md`). No gate here accepts a binary-equivalence
claim.

Regressions:

```sh
python3 -m unittest discover -s tests/roadmap/float-semantics -v
python3 scripts/float-semantics.py check
tests/roadmap/assurance/check.sh   # compiled fixture: unlabeled/mislabeled/binary controls
```
