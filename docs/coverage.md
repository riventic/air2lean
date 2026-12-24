# Compiler-derived coverage inventory

`python3 scripts/coverage.py` inventories the actual Zig compiler sources, without
starting Zig, Lake or Lean. Its inventories, `coverage/<version>.json`, record Zig
0.14.1, 0.15.2, 0.16.0 and 0.17.1; they are whole-tree generated files (below), not committed. Every AIR enum field, `std.builtin.Type` field,
`InternPool.Key` field and pointer `BaseAddr` field receives a named disposition.
InternPool keys include internal and comptime entries: this is an exhaustive
compiler representation list, not a claim that every key reaches executable AIR.

The parser tokenizes Zig, ignores comments, preserves escaped identifiers and
tracks nested braces, parentheses and brackets. It reads top-level enum/union
fields while skipping methods and nested declarations. Zig quoted identifiers
use Zig byte (`\xHH`) and Unicode scalar (`\u{...}`) escapes; malformed escapes
and invalid UTF-8/scalars fail. File bytes, decoded tokens, hashes and symbol
indices are cached within one invocation and refreshed on the next invocation. Unexpected syntax,
duplicate fields, missing files and malformed golden JSON fail the command.
It never substitutes a README or exporter tag list for missing compiler sources.

## Generate and check

Pass a source root containing `src/Air.zig`, `src/InternPool.zig` and
`lib/std/builtin.zig` (`lib/std/lang.zig` from 0.17.0, where `std.builtin.Type` moved
to `std.lang.Type`; with neither file the command fails). A patched source checkout
is usable: the fingerprint will record that exact checkout. The release label is supplied by the caller; source
fingerprints, rather than a compiler `--version` process, establish snapshot
identity. Review source provenance before publishing an inventory.

```sh
python3 scripts/coverage.py generate --version 0.16.0 \
  --source /path/to/zig-0.16.0 --os linux --inventory coverage/0.16.0.json
python3 scripts/coverage.py check --version 0.16.0 \
  --source /path/to/zig-0.16.0 --os linux --inventory coverage/0.16.0.json
python3 tests/roadmap/inventory/test_inventory.py
```

Repeat generation/check for every supported version. `check` exits 1 when a
compiler fingerprint, universe, disposition, model boundary, golden input or
project evidence changes. Both `generate` and `check` also exit 1 while any AIR
tag, type tag, intern key or pointer base lacks a named disposition (see
[Dispositions](#dispositions)); `generate` still writes the file so the
`unclassified-forbidden` rows can be reviewed. New and renamed tags cannot
disappear through a normalizer filter. Renaming appears as removal plus addition;
the tool does not infer equivalence. Exit 2 means invalid/inaccessible input,
including a translator source whose diagnostic gates the derivation can no
longer find.
Regeneration records evidence; it does not itself qualify an upgrade.

The inventories describe the whole tree (they hash the translator, goldens and project
evidence), so they are whole-tree generated files ([ci.md](ci.md#whole-tree-generated-files)):
not committed. Every CI run's `generated` job downloads each version's source archive with the
`versions.toml` URL and SHA-256 pins, generates every inventory twice and requires identical
bytes (`scripts/generated.py produce --group coverage`); a missing disposition fails it, as it
fails `generate`. The rows install those files before their gates, and the `merge_group` run's
files are published on the `generated` branch for that main commit. Locally,
`scripts/generated.py materialize` (or `regen --group coverage`) writes them into the checkout;
`scripts/coverage.py diff` against a published entry (`scripts/generated.py fetch --rev SHA`)
shows what a change does to an inventory. The gate invokes neither Zig nor Lean; later pipeline
steps supply execution/proof evidence.

The snapshots are generated from the checksum-verified release source archives
pinned in `zig-patch/versions.toml` (the same archives the CI gate checks):

| Zig | AIR tags | Type tags | Intern keys | Pointer bases |
| --- | ---: | ---: | ---: | ---: |
| 0.14.1 | 207 | 24 | 34 | 9 |
| 0.15.2 | 212 | 24 | 34 | 9 |
| 0.16.0 | 214 | 24 | 33 | 9 |

## Dispositions

Every row carries one name from `DISPOSITIONS` in `scripts/coverage.py`; each
inventory embeds that vocabulary under `dispositions`, and per-category counts
under `summary` (AIR tags) and `category_summary`. Each row's `derivation`
records `mechanical` or `reviewed-override`.

**AIR tags.** Derived in pipeline order from the exporter's `writeInst` switch
(with comptime `Compat.vNN` branches resolved for the inventory's version),
`normalizeOp` and the emitter's instruction dispatch (`emitScalar`, `lowerStmts`,
`lowerTerminator`):

| Disposition | Mechanical rule |
| --- | --- |
| `rejected-fast-math` | The tag has the suffix that `normalizeOp` rejects first (`_optimized`). |
| `rejected-compiler-state-or-effect` | `runtimeTagReason?` gives the tag a specific diagnostic. |
| `rejected-exporter-unsupported` | The version-selected exporter arm writes only `"unsupported": true`, or the fallback writes it for every tag it does not name, and `exporterTagReason?` gives the tag a reviewed reason; `normalizeOp` rejects the marker with that reason. Without a reason the row is forbidden. |
| `rejected-unknown-tag` | Exported, but no `normalizeOp` branch; the fallback rejects it as an unknown AIR tag. |
| `erased-at-emission` | Exported and normalized to constructors that `emitScalar` maps to `(env, none)` (line/debug metadata). |
| `emitted-unqualified` | Exported (explicit arm, or a fallback branch naming the tag directly or via a `Compat.is*` helper), normalized, every constructor has an emitter dispatch arm, and a selected compiler-generated fixture contains the tag. |
| `emitted-unfixtured` | The same source stages pass, but no selected compiler-generated fixture contains the tag; a reviewed `FIXTURE_REQUESTS` row names candidate source or why none exists. Without one the row is forbidden. |
| `resolved-in-canon` | Exported, and `Canon.errTraces` resolves it before `normalizeOp` into the canonical tags of `Canon.errTraceTags` (or operands); a selected compiler-generated fixture contains it. The error-return-trace tags and `ret_addr` (`docs/air-json.md` §Error return trace). |
| `unreachable-at-export` | Producer scan: the tag is not an enum literal of any source file that builds AIR before the export hook (all of Sema, and every file that touches `air_instructions` or calls a Sema block `add*` builder, such as `Zcu/PerThread.zig`; backends and the post-hook legalization and liveness excluded), nor of any helper returning a `Tag` (`producer_literals`); the scan does not decide when a producer computes a tag from a name or integer. Otherwise a reviewed override. |
| `unclassified-forbidden` | Anything else: unknown version branches that disagree, data-dependent `unsupported` arms, a fallback without a marker, or a constructor without a dispatch arm. |

**Types** (`std.builtin.Type`): `exported-checker-restricted` (explicit
`writeTypeEntry` arm; `Check.lean` restrictions apply) or
`exported-as-other-rejected` (fallback writes kind `other`, which `checkTy`
rejects; pointer-to-fn/anyopaque children are checked separately).

**Intern keys** (`InternPool.Key`): `value-exported` (explicit `writeRef` arm, or a
fallback `Compat.is*` helper naming the key, such as 0.16 `bitpack`),
`type-key-via-type-table` (`*_type` keys are exported through the type table and
classified by the type rows) or `value-fallback-text-restricted` (fallback
writes formatted text; `parseLeafVal` accepts only int/bool/void/packed leaves).

**Pointer bases** (`BaseAddr`): `rejected-unsupported-pointer-base` when the
`resolvePtr` arm or fallback returns `.unsupported` and `Check.lean` rejects
`ptrOther` constants; `resolved-conditional` for other explicit arms.

**Reviewed overrides** (`OVERRIDES` in `scripts/coverage.py`) cover what source
structure cannot show: comptime-only types (`type`, `comptime_int`,
`comptime_float`, `undefined`, `null`, `enum_literal`) and intern keys
`enum_literal`, `memoized_call` and 0.14/0.15 `variable` are
`unreachable-at-export`; `undef` is `value-exported` through the fallback's
`isUndef` marker. Each override pins the mechanical disposition it was reviewed
against (`replaces`). If the derivation changes, the row becomes
`unclassified-forbidden` and generation fails until the override is re-reviewed.

A new or renamed compiler tag therefore fails CI twice: the universe/fingerprint
comparison reports it, and the row needs a named disposition. An unknown tag
reaching the exporter's unsupported fallback is forbidden until
`exporterTagReason?` gives it a reason and guidance; any tag the exporter starts to
decode needs a normalizer branch and emitter arm, or it stays forbidden.

## Reading stage evidence

All inventories have `evidence_level` **source-inventory**. They make no new
compiler execution, differential agreement, proof checking or preservation claim.
Dispositions describe which source stage accepts or rejects a tag; they are not
semantic support claims.

* **Exporter:** `exporter.status` is one of `explicit-arm`,
  `fallback-named-decoder`, `explicit-arm-unsupported-marker`,
  `fallback-unsupported-marker`, `explicit-arm-conditional-unsupported`,
  `version-conditional-unresolved` or `fallback-unclassified`. Version selection
  only resolves `Compat.vNN` tests; an explicit arm still needs operand and
  nested helper review. A version label that is not `0.N.P` keeps every branch,
  and a tag stays forbidden unless they agree.
* **Normalization:** explicit tag branches (each call tag is one), fast-math and
  runtime-reason rejections, and unknown-tag rejection are recorded with their returned
  constructors. They come from the translator's own op table
  (`air2lean --print-op-table`, committed as `coverage/op-table/op-table.json`):
  each named tag is decoded by `normalizeOp` itself, and the row records its `Op`
  constructor, its effect class (`Op.effects`, `Air2Lean/Air/Effects.lean`) and its
  emitter route (`Op.emitRoute`). The fast-math suffix and every rejection reason
  are in the same table. `normalizeOp` has no tag prefix rule: an unlisted `call*` tag is
  an unknown tag. `tests/roadmap/op-effects/test_op_table.py` checks that the
  committed table is the translator's output and names every tag of `normalizeOp`.
* **Parser and checker:** generic schema parsing and conditional type/layout
  checking are source references. They do not establish acceptance of all
  operands or all representations of a tag.
* **Emission:** `dispatch-arm`, `erased-dispatch-arm`, `not-reached` (the tag is
  rejected earlier) or `missing-dispatch-arm`. A dispatch arm is a source match
  arm, not evidence that every operand type is emitted correctly.
* **Semantics:** from the op table's `sem_outside_reason` (`Sem.outside?`, the
  V01 coverage lint): `interpreted` when the AIR semantics interprets each of
  the tag's constructors, `outside-fragment` with the reasons otherwise,
  `resolved-in-canon` or `not-decoded` for a tag without constructors.
* **Proofs:** constructor-symbol occurrences provide reviewer
  navigation. A hit can occur in comments or unrelated code; it is explicitly a
  symbol index, not a semantic implementation or theorem-coverage assertion.
  A missing hit is not a proof that the operation is unsupported. No theorem
  strength, input domain, all-schedules claim or current kernel result is inferred.
* **Tests:** AIR instruction tags in selected golden inputs and reviewed roadmap
  compiler exports (see [L14](#l14-runtime-and-control-tags)) are indexed. Golden selection
  follows `check.sh`: shared files, then the version layer, then `--os` (default
  `linux`), with later layers replacing all anonymous instances of the same
  normalized filename. Examples excluded by `zig-versions` contribute no paths.
  Other OS layers and overridden files contribute no evidence. Shared fixture
  applicability does not establish an actual run for this version/OS. Presence
  does not mean the test was run, passed, covers boundaries or has a
  differential/proof contract. Missing golden paths remain explicit.
* **Types/constants/pointer bases:** dispositions come from the actual
  `writeTypeEntry`, `writeRef` and `resolvePtr` switches plus the matching
  `Check.lean`/`Json.lean` rejection. No base names are hardcoded as supported.
  This does not qualify pointer provenance, fields or layouts.
* **Models:** names recognized/rejected by `allocFn?`, `threadFn?` and
  `rejectedThreadFn?` are extracted from the single `stdModels` table in
  `StdModels.lean`, with its anonymous-instance recognition rule. Recognition is a model boundary, not verification. Timer
  recognition, for example, retains the documented unspecified clock behavior.
  Contracts, target/version restrictions and spawn/allocator assumptions remain
  in `docs/std-models.md` and the checker.

An `emitted-unqualified` tag passes every source stage and occurs in a committed
compiler-generated fixture, subject to the preceding restrictions. It is
deliberately not called fully supported or verified: one lowering in one fixture is
not universal tag semantics, and source-feature qualification still needs a checked
contract for that source feature.

## L14 runtime and control tags

`python3 scripts/coverage.py l14 coverage/*.json` is the offline L14 gate (CI step
"Runtime tag fixture and guidance gate"; `generate` and `check` apply the same
rules). It fails when:

* an `emitted-unqualified` row has no recorded fixture that is a committed golden or
  a file in a reviewed `COMPILER_FIXTURE_ROOTS` directory and still contains the tag;
* an `emitted-unqualified` or `resolved-in-canon` row has no committed compiler fixture
  containing the tag (as above);
* an `emitted-unfixtured` row records fixture paths or lacks its current
  `FIXTURE_REQUESTS` entry (a function present in the request source);
* a `rejected-*` row lacks a `rejection.reason` equal to the translator's current
  text: `runtimeTagReason?` (compiler state/effect), `exporterTagReason?`
  (exporter marker) or `optimizedFloatGuidance` (fast-math), all in
  `Air2Lean/Air/Normalize.lean` and read from the op table. `rejected-unknown-tag` has no reviewed reason, so
  any such row fails;
* an AIR JSON directory under `tests/roadmap` is in neither `COMPILER_FIXTURE_ROOTS`
  nor `NON_COMPILER_AIR`.

Compiler-generated fixtures are the selected goldens (exported by `check.sh`'s
patched-compiler dump and compared on each run) plus the exports with
recorded provenance in `tests/roadmap/thread-tuples/air`, `tests/roadmap/try-pointers/air`,
`tests/roadmap/bitops/qualified/0.16.0/air`, `tests/roadmap/spawn-failure/air`,
`tests/roadmap/idle-loops/air`, `tests/roadmap/runtime-tags/air` and `tests/roadmap/error-tracing/air` (all four versions), `tests/roadmap/null-pointers/air` and `air-reject`, `tests/roadmap/const-bases/air-fresh` and `air-llvm`, `tests/roadmap/union-bases/air`, the 0.14.1, 0.15.2 and 0.16.0 exports in
`tests/roadmap/aggregate-casts/air`, and the 0.16.0 and 0.15.2 exports in
`tests/roadmap/env-boundaries/air` and `tests/roadmap/noreturn-variants/air`. Hand-written AIR (`undef-operands`, `undef-locals`,
`global-init`, `aggregate-casts/air-handwritten`, `packed-fields`, `error-width`, `try-pointers/aliases`),
compiler AIR for layout rejections (`noreturn-variants/air-reject`), fuzzer mutants and synthetic model/profile inputs are explicitly excluded. Shared golden files are a single export reused across
versions; they count for a version only through `check.sh`'s per-version
re-export comparison.

Counts (AIR tags passing every source stage; `coverage.py l14`):

| Zig | With compiler fixture (`emitted-unqualified`) | Without (`emitted-unfixtured`) | Rejected with reason and guidance |
| --- | ---: | ---: | ---: |
| 0.14.1 | 157 | 0 | 38 |
| 0.15.2 | 161 | 0 | 39 |
| 0.16.0 | 161 | 0 | 41 |
| 0.17.1 | 167 | 0 | 45 |

No emitted tag lacks a compiler fixture. `is_null_ptr`, `is_err` and `is_err_ptr` are
`unreachable-at-export` in every version by the producer scan: Sema only produces the `is_non_*`
forms, and the backends' legalization runs after the hook. `is_non_err_ptr` on 0.15.2 and
0.14.1 is produced only by `zirRetLoad` under error return tracing; the error-tracing export
(`tests/roadmap/error-tracing`, every version, `-ferror-tracing`) contains it, together with the
four trace tags (`resolved-in-canon`). Its model runs equal the native runs of all four versions
on aarch64-macos (0.15.2–0.17.1), x86_64-linux and aarch64-linux.

**Stage decisions for rejected tags.** Each rejection message names the tag and
appends its reason and guidance (the structured `EXPORTER_UNSUPPORTED` /
`OPTIMIZED_UNSUPPORTED` diagnostic carries the same text):

| Tags | Decision | Guidance |
| --- | --- | --- |
| `inferred_alloc*`, `legalize_*`, `cmp_lt(e)_errors_len`, `error_set_has_value` | Not meaningful at the analyzed-AIR export stage (inference, legalization or finalized error universe) | Inspect the exporter/compiler stage; cast to a superset error set |
| `*_optimized`, `int_from_float_optimized_safe` | Lower first: rebuild in strict float mode | Remove `@setFloatMode(.optimized)` |
| `runtime_nav_ptr`, `vector_store_elem` | Need new semantics (TLS/extern identity, vector-lane memory) | Keep out of translated functions until modelled |
| `breakpoint`, `prefetch`, `frame_addr`, `addrspace_cast`, `c_va_*` | Need new semantics; no model of debugger, cache, machine addresses, address spaces or variadic state | Remove, pass explicit values, or export fixed-arity functions |
| `wasm_memory_*`, `work_*` | Outside qualified targets | Keep out of translated functions |
| `assembly` (0.14.1) | Exporter does not decode the 0.14.1 layout | Use 0.15.2/0.16.0 for assembly wrappers |

**Runtime-tags export.** `tests/roadmap/runtime-tags/runtime_tags.zig` holds one function
per tag that no golden or earlier roadmap export contained. Each patched compiler exports it
into `tests/roadmap/runtime-tags/air/<version>`, as its `exports.json` declares (see
[Fixture exports](#fixture-exports)).

## Fixture exports

Committed compiler-exported AIR of a roadmap fixture is made and pinned by one tool,
`scripts/fixture-exports.py` (its docstring has the format). The fixture's `exports.json`
declares each export (source, filter, flags, versions, output directory, optional call-closure
selection); `exports.lock.json`, written only by the tool, pins the manifest, the fixture's
`.zig` sources (and the directory of a source outside the fixture), each version's patched
compiler (the digest of exactly what `zig-patch/build.sh` reads, so the same on every host) and
every exported file. The closure keeps what its roots (function names, or `*` prefixes) reach
through calls and function values; `stop` names cut it at a function the model binds or the
translator normalizes (a bound OS primitive, the panic handlers). Each output directory is a
`COMPILER_FIXTURE_ROOTS` entry derived from the manifest, unless `NON_COMPILER_AIR` reviews it as
no coverage evidence (the AIR of a rejected program).

```sh
python3 -B scripts/fixture-exports.py check [FIXTURE...]    # no compiler: lock and files agree
python3 -B scripts/fixture-exports.py verify [FIXTURE...]   # a fresh export equals the files
python3 -B scripts/fixture-exports.py export [FIXTURE...]   # re-export, rewrite the lock
```

`check` runs in each fixture's `check.sh` and in CI. A changed exporter, source or manifest makes
it fail until `export` (`scripts/regen.sh --only exports` re-exports every stale fixture);
the AIR diff is reviewed like any other change.

Some tags need a particular lowering, so a function can differ from what one would expect:
`div_exact` and `shl_exact` appear only with runtime safety off (safe builds lower them to
`div_trunc`/`rem` and `shl_with_overflow` checks), `bool_and` comes from the invalid-error-code
safety check, and 0.16.0 lowers `p[i]` of a many-pointer to `ptr_elem_ptr` plus `load`, so its
`ptr_elem_val` comes from the sentinel check of a comptime-length sentinel slice. A tag with a
fixture drops out of the requests (`FIXTURE_REQUESTS` keeps rows only while an inventory
still lacks an export; every version, 0.17.1 included, now has one).

## Upgrade change impact

```sh
python3 scripts/coverage.py diff coverage/0.15.2.json coverage/0.16.0.json \
  --output /tmp/zig-upgrade-impact.json
```

The report lists added/removed AIR tags, type tags, intern keys and pointer bases;
changed tag evidence; model boundary changes; and changed translation, runtime,
proof and probe source files. Compiler fingerprints detect changes even when enum
names stay identical. Besides the three universe files, the selected upgrade
surface includes `Type.zig`, `Value.zig`, `Sema.zig`, LLVM codegen and the allocator,
Thread, Io and time std entry files (absent files are explicit nulls). These
fingerprints are a selected change detector, not a full compiler source closure;
other compiler or std files still require release diff review. All snapshot source paths are repository-relative; compiler
fingerprints use source-root-relative paths. Moving a checkout does not change a
snapshot.

The report names remaining upgrade obligations: review lowering/export operands,
rerun layout/float probes and differential fixtures for qualified targets, review
std models, regenerate translations, rebuild affected proofs and compare kernel
dependency reports. It detects source changes in these areas; it does not invent
probe results or theorem dependency results from hashes. Q07 remains a release
qualification process requiring those actual results.

## Upgrade qualification

`scripts/qualify-upgrade.py` turns the change-impact report into a qualification
record of explicit obligations and gates on their results:

```sh
python3 scripts/qualify-upgrade.py plan coverage/0.15.2.json coverage/0.16.0.json \
  --output qualification/0.16.0.json
python3 scripts/qualify-upgrade.py commands qualification/0.16.0.json   # list, run nothing
AIR2LEAN_ZIG=/path/to/stock/zig python3 scripts/qualify-upgrade.py run qualification/0.16.0.json
python3 scripts/qualify-upgrade.py record qualification/0.16.0.json model-boundary \
  --reviewer NAME --decision accepted --evidence docs/std-models.md
python3 scripts/qualify-upgrade.py check qualification/0.16.0.json \
  --before coverage/0.15.2.json --after coverage/0.16.0.json
```

`plan` runs `coverage.py diff` and derives the obligations:

| Obligation | When | Discharged by |
| --- | --- | --- |
| `support:<category>:<name>` | a tag, type, constant or pointer-base disposition is new or ranks higher: names from `coverage.py`'s `DISPOSITIONS` (or an inventory's embedded `dispositions`) rank 0 when rejected, unreachable or unclassified and 1 otherwise (an unknown disposition counts as expansion; narrowing does not) | accepted review with evidence |
| `model:<name>`, `model-boundary` | std model recognition or boundary sources (Memory.lean, std-models.md, selected std files) changed | accepted review with evidence |
| `universe:<category>`, `evidence:tags`, `compiler-sources` | universe additions/removals, changed tag rows, changed compiler fingerprints | accepted review |
| `probe:float`, `probe:layout:<profile>` | version or compiler change, or probe sources changed | `run` (`floatprobe.sh`, `abi-probe.py observe` per profile) |
| `translation:<example>` | every example on a version, compiler, translator, runtime or model change; otherwise examples whose goldens contain changed tags | `run` (`AIR2LEAN_CI=1 check.sh` per example, includes the differential test) |
| `proofs:<example>` | affected examples, changed proof sources, runtime model or version change | `run` (`assumptions.py --module ...`, kernel dependency audit per example) |

`run` executes pending command obligations from the repository root, writes a log per
obligation under `<record>.d/logs/` and records the exit code, log hash and Git HEAD after
each one, so an interrupted run resumes; passed obligations rerun only with `--rerun`.
`record` stores a review decision (`--reviewer`, `--decision accepted|rejected`) or an
externally produced result (`--status pass|fail --evidence ...`, e.g. a CI run), or a reviewed
exclusion of a `translation:`/`proofs:` obligation (`--status not-applicable --reviewer --note
--evidence`), accepted only while `examples/<ex>/zig-versions` omits the target version; it is
not a pass, and `check` names the excluded obligations. `check`
fails when an obligation has no result or a failing one, a review is not accepted, a support
expansion or model change has no review evidence, a run log is missing or edited, the
obligation list was edited after `plan` (digest), or, with `--before/--after`, the plan is
stale for those inventories. Comparing each new dependency audit with the previous release's
audit is part of the `proofs:` obligation; the driver records the audit, it does not diff it.
A record is evidence for the revisions in its results' `git_head`, not for the present tree. A proof
module that a record names can be deleted later. `check` then still passes, and notes the modules
that this tree does not have.
`tests/roadmap/upgrade-qualification/` covers the driver on synthetic inventories with stub
runners; a real `run` builds Zig probes, translations, differential tests and proofs.

The offline synthetic tests cover nested syntax, escaped identifiers, malformed
input rejection, all four compiler universes, unknown AIR tags, rename impact,
fingerprint-only changes, Zig escapes, shared/version/OS overlays, new pointer
source arms, invocation cache freshness, switch scoping, model recognition, Compat
version branches, named fallback decoders, emission dispatch/erasure, stale
overrides and the forbidden-disposition exit. They intentionally
invoke no compiler.
