# Documentation index

Each page is listed once, under the task it serves, with the question it answers. Start with
[getting-started.md](getting-started.md) if you are new. Project rules live in
[CLAUDE.md](../CLAUDE.md); status and the requirement register live in [ROADMAP.md](../ROADMAP.md)
and [remaining-acceptance.md](../remaining-acceptance.md); [PLAN.md](../PLAN.md) holds the design
decisions, the current open work, Zig version support, the subset reference and the milestone
history.

Pages marked *(record)* are dated records: they describe a past state on purpose and are not
updated. Pages marked *(generated)* are written by a script; edit their source, not the page.
Whole-tree generated pages (the premise index, the theorem inventory) are not committed; they are
published on the `generated` branch ([ci.md](ci.md#whole-tree-generated-files)).

## 1. Use the tool

| Page | Question it answers |
|---|---|
| [getting-started.md](getting-started.md) | How do I check a first proof, read the generated Lean and translate my own Zig file? |
| [distribution.md](distribution.md) | Which versions and hosts are supported, how does `scripts/doctor.sh` check them, and how do I set up a clean environment or an editor? |
| [generated-code.md](generated-code.md) | What does `air2lean` emit: CLI, names, types, memory, loops, panics, inline asm, the differential test? |
| [modular-output.md](modular-output.md) | How does `--split-modules` write one Lean module per call group? |
| [safe-output.md](safe-output.md) | How are generated files published atomically, and how are stages bounded? |
| [stable-generation.md](stable-generation.md) | What are the `--source-map-json` sidecar and the semantic fingerprints? |
| [diagnostics.md](diagnostics.md) | What does the check-only mode `--diagnostics-json` report (codes, limits, schema)? |
| [project-workflow.md](project-workflow.md) | How does `scripts/project.py` translate, verify and record a whole project? |
| [project-diagnostics.md](project-diagnostics.md) | How does `scripts/project-diagnostics.py` check a project against the typed diagnostics? |
| [external-models.md](external-models.md) | How do I bind an external call to my own Lean model (`--model-registry`)? |
| [c-frontend.md](c-frontend.md) | How are C programs verified through `zig translate-c`, and what is covered? |
| [counterexamples.md](counterexamples.md) | How do I turn a failing schedule or differential case into a replayable counterexample bundle? |

Tutorials with checked proofs: [tutorials/](../tutorials/) (`first-proof`, `memory-safety`,
`allocation-failure`, `mutable-arrays`, `generic-containers`, `concurrent-clients`,
`cross-target`, `external-contracts`).

## 2. What is proved, and under which premises

| Page | Question it answers |
|---|---|
| [premises.md](premises.md) | What does each premise ID (`ENV-02`, `OSM-01`, ...) assume? |
| [premise index](https://github.com/riventic/air2lean/blob/generated/docs/premise-index.md) *(generated, `generated` branch)* | Which premises does each theorem rest on? |
| [theorem inventory](https://github.com/riventic/air2lean/blob/generated/docs/theorem-inventory.md) *(generated, `generated` branch; template: [theorem-inventory.template.md](theorem-inventory.template.md))* | Which headline theorems exist, and with which scope? |
| [trust-report.md](trust-report.md) *(generated)* | Which pipeline stages are kernel-checked, independently checked or assumed? |
| [claim-strength.md](claim-strength.md) | How strong is a theorem's claim (classified from its kernel type), and which companion theorems are required? |
| [support-matrix.md](support-matrix.md) *(generated region)* | Which versions, examples and targets are supported today? |
| [assumptions-audit.md](assumptions-audit.md) | Which axioms and environment assumptions does a built proof use? |
| [outcome-taxonomy.md](outcome-taxonomy.md) | How are run outcomes classified for claims and coverage? |
| [float-semantics.md](float-semantics.md) | Under which float semantics does each numerical theorem hold? |
| [artifact-manifest.md](artifact-manifest.md) | Which inputs (Zig, AIR, translation, toolchain) does a proof claim chain to? |
| [proof-receipts.md](proof-receipts.md) | How is one build-and-audit attempt bound to a revision? |
| [release-record.md](release-record.md) | How is a release's CI evidence recorded and verified? |

## 3. Language and feature semantics

| Page | Question it answers |
|---|---|
| [air-json.md](air-json.md) | What is the exporter's AIR JSON format? |
| [export-names.md](export-names.md) | How is each exported function's file name derived? |
| [input-validation.md](input-validation.md) | How is AIR input parsed and checked before translation? |
| [air-semantics.md](air-semantics.md) | What is the formal AIR semantics, and what do translation certificates prove? (research) |
| [illegal-behavior.md](illegal-behavior.md) | For each illegal behaviour in the Zig 0.16.0 reference, what do ReleaseSafe and the model do? |
| [bitcast-semantics.md](bitcast-semantics.md) | What does `@bitCast` mean in 0.16.0 versus 0.17.x? |
| [aggregate-casts.md](aggregate-casts.md) | How are memory-representation casts of arrays and `extern` aggregates (up to 0.16) modelled? |
| [bitops.md](bitops.md) | How are `clz`, `ctz`, `popcount`, `shl_with_overflow` and shift counts modelled? |
| [byte-permutation.md](byte-permutation.md) | How are `@byteSwap` and `@bitReverse` normalized and qualified? |
| [loop-dispatch.md](loop-dispatch.md) | How are `loop_switch_br` and `switch_dispatch` translated? |
| [null-pointers.md](null-pointers.md) | How are C, `allowzero` and null pointers represented? |
| [address-placement.md](address-placement.md) | Where does the model place blocks, and what may a proof assume about addresses? |
| [address-reuse.md](address-reuse.md) | Why do lifetime proofs not depend on fresh addresses? |
| [floats.md](floats.md) | How are `f16` to `f128` modelled, and which target do they follow? |
| [vector-proofs.md](vector-proofs.md) | What is proved about vectors, and how are vector layouts and lane pointers qualified? |
| [volatile-effects.md](volatile-effects.md) | How are volatile and device accesses, inline asm effects and CPU features modelled? |
| [env-boundaries.md](env-boundaries.md) | Which environment operations (`Zig.Env`) are bound, and what does translated std I/O reach? |

## 4. Memory and allocators

| Page | Question it answers |
|---|---|
| [allocator-model.md](allocator-model.md) | How are allocators translated, and where is the OS boundary? |
| [alloc-spec.md](alloc-spec.md) | What is the generic allocator contract (`FAllocSpec`)? |
| [alloc-page.md](alloc-page.md) | How is the translated `PageAllocator` proved, and what obstructs it? |
| [alloc-arena.md](alloc-arena.md) | How is the translated `ArenaAllocator` proved, what obstructs it, and how are allocator identity and cross-allocator frees handled? |
| [allocation-policy.md](allocation-policy.md) | How are allocation failure and request sizes chosen (`Mem.allocPolicy`)? |
| [os-mmap.md](os-mmap.md) | What is the trusted page-mapping model (premise OSM-01)? |
| [kernel-eval-bytes.md](kernel-eval-bytes.md) | Why are small writes into page-sized byte blocks cheap to evaluate in the kernel, and which regressions pin it? |

## 5. Threads, synchronization and I/O

| Page | Question it answers |
|---|---|
| [std-models.md](std-models.md) | Which std functions are translated and which are modelled, per version, and which transitional premises remain? |
| [os-threads.md](os-threads.md) | Which OS thread primitives (futex, clone/pthread, yield, clocks) are trusted? |
| [thread-specs.md](thread-specs.md) | Where does each result of the retired `ZigLean/Conc/Spec/` live now? |
| [sep-threads.md](sep-threads.md) | How do the thread triples (`FTTriple`, `CTriple`) and thread ownership work? |
| [rwlock-contracts.md](rwlock-contracts.md) | Which reusable sync contracts (`RwLockImpl`, `MutexImpl`, ...) exist, and which clients use them? |
| [futures.md](futures.md) | Which part of `std.Io.Future` is supported, and what is rejected? |
| [spawn-failure.md](spawn-failure.md) | What happens when a thread cannot be spawned (`--spawn-policy`)? |
| [progress-hints.md](progress-hints.md) | How are `Thread.yield` and spin hints translated and bounded? |
| [pointer-atomics.md](pointer-atomics.md) | How are atomics on pointer pointees modelled? |
| [weak-cas.md](weak-cas.md) | How is the spurious failure of a weak compare-and-swap modelled? |
| [weak-ordering.md](weak-ordering.md) | Do hardware litmus outcomes stay inside the memory model? |
| [schedule-caps.md](schedule-caps.md) | How does the differential report count explored schedules and caps? |
| [deadline-runtime.md](deadline-runtime.md) | What is the opt-in timed scheduler (`ZigLean.Time`, `TimedSched`), and what is claimed for it? |
| [deadline-cases.md](deadline-cases.md) | Which timed cases and solver-budget client exist? |
| [deadline-atomic-compare.md](deadline-atomic-compare.md) | What does the v5 timed-kernel candidate change? |
| [deadline-translator-scope.md](deadline-translator-scope.md) | Which timed emission candidate was selected, and what remains unsupported? *(record)* |
| [deadline-futex-design.md](deadline-futex-design.md) | How was the first timed futex boundary designed? *(record)* |
| [thread-io-translation.md](thread-io-translation.md) | How was translating `std.Thread`/`std.Io` from OS primitives designed (2026-10-09 spike)? *(record)* |

## 6. Targets, profiles and Zig versions

| Page | Question it answers |
|---|---|
| [profiles.md](profiles.md) | Which target and build profiles exist (pointer width, byte order, alignment caps)? |
| [target-matrix.md](target-matrix.md) | Which version × host × target paths are declared, and how are they checked against CI? |
| [aarch64-abi.md](aarch64-abi.md) | How are the aarch64 profiles qualified natively? |
| [build-modes.md](build-modes.md) | Which optimize modes and backends are qualified, with which records? |
| [rosetta.md](rosetta.md) | How do I run x86_64-linux binaries locally under Rosetta? |
| [zig-0.17-delta.md](zig-0.17-delta.md) | What changed in the language and std from 0.16.0 to 0.17.x? |
| [zig-0.17-ci.md](zig-0.17-ci.md) | How is Zig 0.17.1 wired into CI and the release metadata? |

## 7. The proof framework and automation

| Page | Question it answers |
|---|---|
| [proof-framework.md](proof-framework.md) | What is the one proof framework, and how does `assurance/proof-framework.json` keep it the only one? |
| [sep-full-state.md](sep-full-state.md) | How is the full-state separation logic built (resources, extents, shares, ghost state, ticks)? |
| [proof-automation.md](proof-automation.md) | How does `fsym` walk generated code (rules, registries, arithmetic, loops, recursion, threads)? |
| [proof-tools.md](proof-tools.md) | Which library helpers exist for arrays, steps, loops, step-count cost and concrete runs? |
| [proofs.md](proofs.md) | How do I prove things about code that uses memory, and which examples are proved? |
| [interfaces.md](interfaces.md) | How are calls through a vtable or callback proved for every implementation? |
| [vcs.md](vcs.md) | Where do verification conditions come from? |
| [invariant-synthesis.md](invariant-synthesis.md) | How are invariants, measures and bounds generated (P09)? |
| [engine-ledger.md](engine-ledger.md) *(generated)* | Which `fsym` engine features are missing or done, and who waits for them? |
| [legacy-retirement.md](legacy-retirement.md) | What is the plan, per lane and stage, for retiring the legacy proof layer, and what is left? |

## 8. Project process, CI and generated files

| Page | Question it answers |
|---|---|
| [ci.md](ci.md) | How does CI work: result reuse, the restricted checkout, whole-tree generated files, the full build? |
| [build-cache.md](build-cache.md) | How do the shared cache, proof fixtures, the remote build host and `scripts/regen.sh` work? |
| [build-budgets.md](build-budgets.md) | How does `scripts/build-guard.py` admit and limit builds? |
| [perf-budgets.md](perf-budgets.md) | What are the translation and proof performance budgets, and how are they checked? |
| [coverage.md](coverage.md) | How is coverage of the Zig compiler's AIR inventoried, and how is an upgrade qualified? |
| [fuzzing.md](fuzzing.md) | How do the AIR and Zig-program fuzzers work, and what did the campaigns find? |
| [mutation-map.md](mutation-map.md) | Which negative tests and mutants guard each requirement? |
| [outcome-accounting.md](outcome-accounting.md) | How does the differential runner record outcomes? |
| [host-accounting.md](host-accounting.md) | How are host-dependent and skipped differential cases accounted for? |
| [REVIEW_STRATEGY.md](../REVIEW_STRATEGY.md) | How was the 1.0 review run? *(record)* |

## 9. Records: audits, research notes, upstream drafts

### Architecture audits ([architecture-audit/](architecture-audit/))

Audit series of 2026-10-08:
[1 trust chain](architecture-audit/trust-chain.md),
[2 memory model](architecture-audit/memory-model.md),
[3 concurrency](architecture-audit/concurrency.md),
[4 claims](architecture-audit/claims.md),
[5 models](architecture-audit/models.md),
[6 structure](architecture-audit/structure.md).

Follow-up audits:
[structure 2026-10-13](architecture-audit/structure-2026-10-13.md),
[soundness 2026-10-14](architecture-audit/soundness-2026-10-14.md),
[soundness 2026-10-20](architecture-audit/soundness-2026-10-20.md),
[build modes on 0.17.1](architecture-audit/2026-11-25-build-modes-0171.md).

Findings, memory and encoding:
[encode/decode exactness](architecture-audit/enc-exactness.md),
[model handle bytes](architecture-audit/model-handle-bytes.md),
[NaN bits](architecture-audit/nan-bits.md),
[zero-width ints](architecture-audit/zero-width-ints.md),
[big-endian packed padding](architecture-audit/big-endian-packed-padding.md),
[big-endian packed vector field](architecture-audit/big-endian-packed-vector-field.md),
[pointer from integer bytes](architecture-audit/2026-12-08-pointer-from-int-bytes.md),
[packed equality and NaN](architecture-audit/2026-12-08-packed-eq-nan.md),
[packed `@fieldParentPtr`](architecture-audit/2026-12-08-packed-parent-ptr.md),
[optional flag byte](architecture-audit/2026-11-26-optional-flag-illegal.md),
[union `@fieldParentPtr` and `@memmove` lengths](architecture-audit/2026-12-17-parent-union-memmove-len.md),
[shift-count guard](architecture-audit/2026-11-26-shift-count-guard.md),
[std model handles](architecture-audit/2026-11-26-std-model-handles.md),
[error-storage cycles](architecture-audit/error-storage-cycles.md),
[a constant slice's `len` on wasm32](architecture-audit/2026-12-25-constant-slice-offsets.md),
[the address of a constant](architecture-audit/2027-01-01-constant-addresses.md),
[byte order of a stored `[]allowzero` length](architecture-audit/nullable-slice-byte-order.md).

Findings, concurrency and atomics:
[detached-thread race check](architecture-audit/2026-12-08-detached-solo-race.md),
[`os_unfair_lock` word](architecture-audit/2026-12-08-os-unfair-lock-word.md),
[16-byte outline CAS](architecture-audit/2026-12-08-outline-cas16-torn-read.md),
[128-bit seq_cst load with LSE2](architecture-audit/2026-12-14-sc-load-128-lse2.md),
[SC floors and mixed orders](architecture-audit/2026-12-21-sc-floors-mixed-orders.md),
[self-hosted packed atomic min/max](architecture-audit/2026-12-24-stage2-packed-rmw-minmax.md),
[memory model and target binding](architecture-audit/memory-model-target-binding.md),
[seen-floor frame obstruction](architecture-audit/seen-floor-frame-obstruction.md).

Findings, floats:
[libm constant folding](architecture-audit/2026-12-08-libm-fold.md),
[fast-math envelope (F03)](architecture-audit/2026-12-08-f03-envelope.md),
[float example selection](architecture-audit/float-selection.md),
[soft float on Darwin](architecture-audit/soft-float-darwin.md).

Findings, AIR semantics and certificates (V01/V02):
[a null `*allowzero` as a nonnull pointer](architecture-audit/nonnull-from-allowzero.md),
[dropping rewrites](architecture-audit/canon-drop-rewrites.md),
[sink rewrite](architecture-audit/canon-sink-rewrite.md),
[true checks](architecture-audit/canon-true-checks.md),
[a copy read through a stricter cast](architecture-audit/2026-12-24-canon-copy-cast.md),
[reads that the translator narrows](architecture-audit/2026-12-24-narrowed-reads.md),
[padded ints in the interpreter](architecture-audit/padded-int-interpreter.md).

Findings, assurance tooling:
[extractor runtime identity](architecture-audit/assurance-runtime-identity.md),
[extractor source identity](architecture-audit/assurance-source-identity.md),
[premise source closure](architecture-audit/premise-source-closure.md),
[golden host](architecture-audit/golden-host.md).

### Research notes ([research/](research/))

[A02 instruction semantics](research/A02.md),
[C10 sequential consistency](research/C10.md),
[C12 memory-model adequacy](research/C12.md),
[C13 termination and fairness](research/C13.md),
[F02 transcendental specifications](research/F02.md),
[F03 fast math](research/F03.md),
[T05 native and WASM correspondence](research/T05.md),
[V01/V02 formal AIR semantics](research/V01-V02.md).

### Upstream bug drafts ([upstream/](upstream/); drafts, not filed; tracked in issue #131)

Compiler:
[arena out-of-bounds GEP](upstream/arena-oob-gep.md),
[comptime `@bitCast` of an error array](upstream/bitcast-comptime-error-array.md),
[`@bitCast` of empty tuples](upstream/bitcast-empty-tuple-array.md),
[`@bitCast` of a sentinel array](upstream/bitcast-sentinel-array.md),
[canceled `Io.Condition.wait` loses a wake-up (0.16.0)](upstream/condition-cancel-lost-wakeup.md),
[compiler_rt `f80` and `f128` `@sin`, `@cos`, `@tan` at large operands](upstream/compiler-rt-extended-trig-reduction.md),
[compiler_rt `fma` with a power-of-two addend (0.17.1)](upstream/compiler-rt-fma-power-of-two-addend.md),
[compiler_rt `fmaf` on a subnormal result](upstream/compiler-rt-fmaf-subnormal-double-rounding.md),
[`f80` atomic store](upstream/f80-atomic-store.md),
[float `@atomicRmw` loses its update (0.14.1)](upstream/aarch64-float-rmw-lost-update-0.14.1.md),
[packed `@fieldParentPtr`](upstream/field-parent-ptr-packed.md),
[`x + 0.0` fold (0.14.1)](upstream/float-add-zero-fold.md),
[`@intFromFloat` check poison (0.14.1)](upstream/int-from-float-check-poison-0.14.1.md),
[optional nullable casts](upstream/optional-nullable-casts.md),
[16-byte outline CAS failure read](upstream/outline-cas16-failure-read.md),
[packed vector lane pointers](upstream/packed-vector-lane-ptr.md),
[padded atomic min/max](upstream/padded-rmw-minmax.md),
[`PageAllocator.remap` of an over-aligned block (0.14.1, 0.15.2)](upstream/page-remap-misaligned.md),
[`RwLock.tryLock` next to a reader (0.14.1 to 0.16.0)](upstream/rwlock-trylock-shares-with-reader.md),
[`realloc` of an empty sentinel slice](upstream/realloc-empty-sentinel-leak.md),
[128-bit seq_cst load with LSE2](upstream/sc-load-128-lse2.md),
[`@shrExact` check poison](upstream/shr-exact-check-poison.md),
[x86_64 backend bool array to vector](upstream/x86_64-stage2-bool-array-to-vector.md),
[self-hosted constant tuple with a comptime field](upstream/stage2-comptime-tuple-constant.md),
[x86_64 backend packed atomic min/max](upstream/x86_64-stage2-packed-rmw-minmax.md),
[zero-bit sentinel slice check](upstream/zero-bit-sentinel-slice-check.md),
[`@errorName` sign extension (0.14.1)](upstream/zig-0.14.1-error-name-sign-extension.md).

Tooling:
[Lake concurrent `needs`](upstream/lake-concurrent-needs.md).
