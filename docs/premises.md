# Premise and contract reference (D03)

This is the single indexed reference for the premises behind every shipped theorem in
`Proofs/` and every theorem-bearing roadmap, tutorial and case-study client. Each premise
has a stable ID. [premise-index.md](https://github.com/riventic/air2lean/blob/generated/docs/premise-index.md) lists, per theorem, the IDs it
uses. `scripts/premises.py` derives that index mechanically and checks it.

To read a proof: find the theorem in [premise-index.md](https://github.com/riventic/air2lean/blob/generated/docs/premise-index.md), then read each
listed premise below. The theorem holds in the model under those premises and its own
stated hypotheses. Nothing else in the runtime is assumed. A premise ID marked
*environment* is a model choice that the theorem quantifies over or fixes. A premise marked
*trusted* is believed, not proved. A premise marked *meaning* says what kind of statement a
proof makes (for example partial correctness).

```sh
python3 scripts/premises.py check            # fails on a stale index, undefined/orphan ID or unmapped module
python3 scripts/premises.py write            # regenerate docs/premise-index.md (not committed: a whole-tree
                                             # generated file, docs/ci.md; CI publishes it on the `generated` branch)
python3 scripts/premises.py explain parallelCounter_spec   # which tokens/modules caused each premise
python3 scripts/premises.py compiled --assurance .lake/assurance/assumptions.json --output premises.json --strict
```

## How premises are derived

The rules are in [assurance/premises.json](../assurance/premises.json). For each theorem,
the tool:

1. Strips comments and tokenizes the theorem's statement and proof. It resolves each
   identifier through the file's namespaces and `open` declarations, against declarations
   visible through its transitive imports. Three implicit forms are approximated:
   `x.f` on a binder or `variable` `x : T ...` resolves to `T.f` (generalized field
   notation); `.c` resolves to the inductive that declares constructor `c` when exactly one
   visible inductive does; and a visible instance is assumed used when every name in its
   instance type (for example `Enc ThreadId`) occurs in the closure.
2. Follows resolved project declarations (proof helpers, other theorems, generated `Gen.lean`
   functions and their callees) transitively. It stops at runtime (`ZigLean.*`) declarations
   and records their modules.
3. Maps every recorded runtime module through the reviewed `runtime_modules` table. It
   applies the token rules to every identifier and resolved name in the closure. `statement`
   rules see only the theorem's own hypotheses and conclusion.
4. Adds the profile of every generated module reached. Its first-line
   `-- air2lean-profile:` header selects PRF-02 (`abi64-le-v1`) or PRF-05 (`abi64-be-v1`); no
   header or `legacy-abi64-le` selects PRF-01. A generated import absent from the repository uses PRF-03.
   Each admission opt-in that the header records maps to its premises (`admissions`:
   `no-libc` selects MTH-05); an admission without a mapping fails the check. A premise in
   `admission_only` (MTH-08) is accepted only when every generated module reached records its opt-in. A committed
   example translation (`Proofs/<Ex>/Gen.lean`, a canonical body without a header) takes the
   opt-ins of `examples/<ex>/translate.args`, which every translation of the example uses.
   Adds the caller obligations of every generated definition reached: the translator writes
   `-- air2lean-premises: {"IOM-01":[0]}` on the line before a `def` whose parameter (here
   parameter 0) contains a `std.Io` (IOM-01). Only the IDs
   in `generated_markers` are accepted (`scripts/premise_markers.py` reads them), and a malformed marker or one that is not directly
   above a `def` fails the check.
5. Closes the set under the `implies` table and adds TRU-01 to every theorem.

The check fails if a runtime module with declarations has no mapping, if a tactic that one declares
is not in `tactic_modules`, if any ID is not
defined here, if a defined premise is referenced by no rule/module/report, if an import is
neither resolvable nor an allowed generated import, if `generated_imports` names a module that no
file imports, or if the committed index is stale.
Every theorem therefore has a derived premise set. TRU-01 alone means that the theorem
uses no runtime model.

**Limits of the source derivation.** Some implicit dependencies are still not visible in
source: simp sets such as `zig_unfold`, unification and tactic-generated terms, and field
notation on a value whose type is not written in a binder. The `compiled` mode applies the
same tables to the kernel dependency graph of `scripts/assumptions.sh`. That is the
authoritative closure for `Proofs/` and `ZigLean/`; `theorem_universe.py audit` makes the same
comparison for every other indexed file that needs no gate-time translation, and `gate` (below) for
the files that do. The mode derives every selected compiled
theorem before attempting source comparison, retaining that graph and a failing diagnostic
when the source index is unavailable. It lists each theorem's `source_gaps` (compiled
premises absent from its source bound) with the reason for each (`gap_via`).
An internal theorem without its own indexed row is covered only when an indexed root
actually reaches it, that root's complete comparison passes, and the helper's complete
compiled premise set fits that independently derived source bound. Bounds from different
roots are never unioned to manufacture coverage. Existing equation helpers can instead
use a conservative source bound from their actual parent node and matching source
declaration, identified by both module and full declaration name. The starting declaration's
own runtime, generated, profile and marker facts contribute to that bound. This supplies
no exact source-origin claim: the helper's complete compiled premise closure must fit,
including any extra axiom. Missing evidence fails closed.
`--strict` fails on any gap, and CI runs it after the audit. The assumptions auditor owns
compiled theorem selection and generated-declaration classification; source bounds retain
the runtime fallback rules above.

**Reviewed compiled-mode gaps.** The first strict review of the 0.16.0 audit found 441
theorems with gaps. They were closed by general rules, not per-theorem entries:

- Struct updates such as `{ m with current := c }` mention every `Mem` field, including
  `allocPolicy` and `failAt`, in the kernel term. These fields are inert data; the policy acts
  only through the allocator modules. ALC-02 therefore comes from those modules and
  from policy-content tokens, not from the `Mem` fields.
- The runtime model is layered, and `implies` records the layers: THR-01 implies SEM-02 (the
  scheduler runs over the block memory), and SEM-02 and SEM-03 imply SEM-01 (memory ops and
  loops return `Zig.Result`).
- `ZigLean.Conc.Base.Word` maps to THR-05: the word vocabulary and its ops use the futex wait
  and the atomic ops.
- Field notation on typed binders, unique `.ctor` names and instances are resolved as in
  step 1.
- A proof that names a runtime definition can unfold it, so the closure rules also see the
  tokens of its body (`simp only [rawAlloc]` exposes `Zig.alloc`, STK-01). Only the proof of a
  theorem in the closure unfolds: a statement, or a generated definition that applies a runtime
  definition, keeps the constant, and a type (inductive, structure, class) has no body.
- A tactic applies library lemmas that the source does not name. `tactic_modules` maps the tactic
  token to the runtime modules whose lemmas it applies; `fsym` reaches `ZigLean.Sep.Fsym.AutoAll`,
  the union of every `@[fsym]` rule module (THR-01, ORD-01, OSM-01, THR-08, SEM-04 for the
  concurrent and mmap rules).
- A registered simp set (`simp only [air_sem]`) is the lemmas that visible files outside the library
  tag with it. From the library's own sets (`simp only [fsym_norm]`) it may use a tagged lemma that is
  about what the theorem reaches: the module of that lemma joins the import fallback.
- `{ x with f := v }` copies the other fields of `x`, so its term names their projections: closure
  rules see every field of the structure that `x` has.
- An instance argument of a library declaration (`Zig.load T` needs `[Enc T]`) counts its class as named, so
  the instance for `T` is used; a type of the project must be the one that the closure reaches, not a
  namesake.
- `.f` with an expected type is `T.f` for a type `T` that the declaration names. `x.f` on a variable
  whose type is left out (`fun x => x.f`) may be the library's `T.f` for any `T` that a named declaration
  mentions; that guess joins the import fallback only.
- `open A B` opens `A.B`, and a `notation` stands for what its body names.
- `(c x).f` is `T.f` for the type `T` that the declaration or the bound function `c` returns, and
  `x.f.g` is `T.g` for the type `T` of the structure field `f`.
- `nonvacuity_witness T := proof` (also `liveness_witness`, `reachability_witness`) declares the theorem
  `T.nonvacuous` (`T.returns`, `T.reachable`). It has an index row of its own, its statement is that of `T`,
  and its proof is no part of the theorem above it.
- What Lean makes for a type is compared with what the source shows of the type: the lemmas of a
  derived instance (`instReprT.repr.match_1.eq_1`), `T.ofNat_ctorIdx`, and the fields of a
  proposition (`structure S : Prop`), which are theorems. An instance of a proposition is one too; when the
  source does not name it, the one instance that fits Lean's name for it counts, and none if several do.
- A model binding's extern premise (EXT-03) is derived from a generated module's
  `-- air2lean-models:` record when the closure names one of the binding's declarations
  (`air2lean_model_<i>*`) or its implementation, as the audit derives it from the evidence
  axiom or implementation opaque.

**Translations made at gate time.** A module that a check script translates and does not commit has
no source to read. Its entry in `generated_imports` is a text that says who makes it, or an object
with that text as `source` and what the module brings:

| Field | Meaning | What a theorem that sees the module gets |
|---|---|---|
| `registry` | the model registry that the script translates with | the premise of each row (`extern.premise`, or an interface's `premise`), EXT-02 for a row with `"trust": "assumed"`, and what the row's implementation, contract and evidence bring |
| `like` | the committed files that show what its body brings: a translation of the same source (another version or target) or of one that uses the same features, or the files that the script copies or assembles the module from | what every declaration of these files brings: caller obligations, runtime modules, token rules, admissions, and the gate-time modules that they see. The profile of a translation stays out: it is PRF-03 |
| `no_record` | why the module, or one that the script makes for it, has no `-- air2lean-profile:` record | nothing |

The registry may leave out what the template gives a row for one target (signature, profile):
`tests/roadmap/models/fill_registry.py` joins the two.

`theorem_universe.py gate`, with which the check script audits the theorem file, compares all of this
with the translation:

- Before it compiles: the `-- air2lean-models:` and `-- air2lean-interfaces:` records must be the
  registry's rows, and each made module must have a profile record or the reason `no_record`. The
  translator always writes the record, so a module without one says nothing about what it binds.
- After the audit: the premises of the file's theorems in the kernel graph, which includes the bodies
  of the made modules, must all be in the source index. A missing one fails the gate and names what
  brings it. What the index lists beyond the graph (its fallbacks, `like`, a whole registry) is
  counted in the log and listed in the gate's `premises.json`; it is no failure. A lemma that Lean
  makes and no source states (`d.match_1.eq_1`, `d._proof_1`) is compared with what the source shows
  of `d`, or, for a `d` of the made module, with what every theorem that sees the module gets.

Where no committed file shows the body, commit one translation as `Retained/NAME.lean` beside the
fixture and list it in `scripts/gen-integrity.py`, which translates it again on every run.

`premises.py check` fails on an object that no indexed theorem sees, because no gate compares it.

**Committed fixtures.** `theorem_universe.py audit` compiles every other indexed file outside
`Proofs/` and audits it. It then compares the premises of all their compiled theorems with the source
index, with the function that `gate` uses (`premises.compare_audit`). A missing premise, a theorem
without a source bound and a module without a source fail the audit; `premises-N.json` beside
`audit-N.json` has the comparison. An `example` has an index row but never reaches the olean, so it
has only the source derivation.

Committed `Proofs/*/Gen.lean` files are the 0.16.0 translations;
`scripts/check.sh` replaces them per Zig version. The index describes the committed files.

### Lists in documents

A document that says what one theorem rests on puts each table between marker comments, and
`premises.py check` compares it with the source, so the text cannot outlive the proof
([rwlock-contracts.md](rwlock-contracts.md#what-the-snapshot-clients-proof-rests-on) is the first
user). Each marker is on a line of its own; the names are full names.

| Opening marker (the closing one is `<!-- /premises -->`, …) | The rows' first cells | The rows' last cells |
|---|---|---|
| `<!-- premises: T … -->` | together, exactly the premise IDs of each theorem `T` | free text |
| `<!-- hypotheses: D … -->` | in code spans, together exactly what the declarations `D` ask for: each binder group and premise of a theorem or of a structure's rule (`S.field`), as the source writes it, or the field names of a structure | code spans, each a declaration, a structure field or a file of the tree |
| `<!-- places -->` | free text | as for `hypotheses` |

The check reads the source text. A field name does not show that the field's type changed, and a
declaration that takes hypotheses from section variables is refused.

## Index

| Category | IDs |
|---|---|
| Target and build profiles | [PRF-01](#prf-01) [PRF-02](#prf-02) [PRF-03](#prf-03) [PRF-04](#prf-04) [PRF-05](#prf-05) |
| Allocation | [ALC-02](#alc-02) [ALC-08](#alc-08) [ALC-10](#alc-10) |
| Io interface | [IOM-01](#iom-01) |
| Thread creation and scheduling | [THR-01](#thr-01) [THR-02](#thr-02) [THR-03](#thr-03) [THR-04](#thr-04) [THR-05](#thr-05) [THR-07](#thr-07) [THR-08](#thr-08) [THR-09](#thr-09) [THR-10](#thr-10) [THR-11](#thr-11) [THR-12](#thr-12) [SCH-01](#sch-01) |
| Memory ordering | [ORD-01](#ord-01) [ORD-02](#ord-02) [ORD-04](#ord-04) [ORD-05](#ord-05) [ORD-06](#ord-06) [ORD-07](#ord-07) [ORD-08](#ord-08) |
| Timers and clocks | [TMR-02](#tmr-02) |
| Environment operations | [ENV-01](#env-01) [ENV-02](#env-02) [ENV-03](#env-03) [ENV-04](#env-04) |
| Device effects | [DEV-01](#dev-01) |
| Opaque math and floats | [MTH-01](#mth-01) [MTH-02](#mth-02) [MTH-03](#mth-03) [MTH-04](#mth-04) [MTH-05](#mth-05) [MTH-08](#mth-08) [MTH-09](#mth-09) |
| Inline assembly | [ASM-01](#asm-01) [ASM-02](#asm-02) [ASM-03](#asm-03) [ASM-04](#asm-04) [ASM-05](#asm-05) [ASM-06](#asm-06) [ASM-07](#asm-07) [ASM-08](#asm-08) [ASM-09](#asm-09) |
| Core runtime semantics | [SEM-01](#sem-01) [SEM-02](#sem-02) [SEM-03](#sem-03) [SEM-04](#sem-04) [SEM-06](#sem-06) [SEM-07](#sem-07) |
| External models | [EXT-01](#ext-01) [EXT-02](#ext-02) [EXT-03](#ext-03) [EXT-04](#ext-04) [EXT-05](#ext-05) [EXT-06](#ext-06) [EXT-07](#ext-07) |
| Hand-written std models (transitional) | [STD-02](#std-02) [STD-03](#std-03) [STD-05](#std-05) [STD-08](#std-08) [STD-09](#std-09) [STD-10](#std-10) |
| OS page mapping | [OSM-01](#osm-01) |
| OS thread primitives | [OSF-01](#osf-01) [OSF-02](#osf-02) [OST-01](#ost-01) [OST-02](#ost-02) [OST-03](#ost-03) [OSY-01](#osy-01) [OSK-01](#osk-01) [OSK-02](#osk-02) [OSK-03](#osk-03) [OSG-01](#osg-01) [OSL-01](#osl-01) [OSM-02](#osm-02) |
| Compiler and tool trust | [TRU-01](#tru-01) [TRU-02](#tru-02) [TRU-03](#tru-03) [TRU-04](#tru-04) [TRU-05](#tru-05) [TRU-06](#tru-06) [TRU-07](#tru-07) |

## Target and build profiles

<a id="prf-01"></a>
### PRF-01 — Legacy 64-bit little-endian reference model

- Kind: environment.
- Statement: The generated model assumes 64-bit pointers, little-endian bytes, 16-bit error
  codes and the reference type layouts. Target triple, backend, CPU, build mode, float mode
  and export stage are unverified.
- Derived from: a reached generated module whose header is absent or names `legacy-abi64-le`.
- Sources: [profiles.md](profiles.md#target-and-build-profiles), `Air2Lean/Air/Profile.lean`.

<a id="prf-02"></a>
### PRF-02 — Recorded `abi64-le-v1` schema-12 profile

- Kind: environment.
- Statement: The theorem concerns the analyzed AIR of exactly the target triple, CPU and
  features, build mode, error tracing, Zig version and float selection recorded in the
  generated module's `-- air2lean-profile:` header. It makes no shipping-binary claim
  (`export_stage: analyzed-air`). Changing the profile requires regenerating and rechecking.
- Derived from: a reached generated module whose header names `abi64-le-v1`.
- Sources: [profiles.md](profiles.md#target-and-build-profiles).

<a id="prf-03"></a>
### PRF-03 — Gate-time generated module

- Kind: environment.
- Statement: A client imports a generated module that its gate writes at run time (for
  example `import Gen`). The profile is the one recorded in that gate's generated header.
  The committed client source does not fix it.
- Derived from: an import listed in `generated_imports`.
- Sources: [global-payload-pointers README](../tests/roadmap/global-payload-pointers/README.md).

<a id="prf-04"></a>
### PRF-04 — Parameterized pointer width

- Kind: environment.
- Statement: The theorem uses the width-parameterized memory model (`Zig.PtrWidth`): pointers,
  `?*T`, `usize`, slices and `std.mem.Allocator` of `PtrWidth.bytes` bytes, and allocation
  byte counts bounded by `2 ^ bits`. For `.w32` it concerns the wasm32 layouts that the
  exporter recorded for the generated module's profile; the model's block addresses are not
  bounded by the 32-bit address space, so `@intFromPtr` of an address outside it is
  `.unspecified`. Every `.w64` definition is proved equal to the 64-bit model.
- Derived from: the runtime module `ZigLean.Mem.Width` or its width names (`PtrWidth`,
  `Slice32`, `SliceOf`, `Wasm32`).
- Sources: [generated-code.md](generated-code.md#pointer-width), `ZigLean/Mem/Width.lean`.

<a id="prf-05"></a>
### PRF-05 — Recorded `abi64-be-v1` big-endian profile

- Kind: environment.
- Statement: As PRF-02, for a big-endian target (s390x-linux, mips64-linux): the theorem concerns the
  analyzed AIR of the recorded profile under the big-endian encodings of `Zig.BigEndian`
  (`ZigLean/Endian.lean`): integers, floats, slice lengths, packed backing integers,
  bit-pointer hosts and whole-byte vector lanes most significant byte first. Pointer and error
  bytes stay symbolic. The operations of the fail-closed list are absent. No shipping-binary
  claim; the native observations of `tests/roadmap/big-endian` are bounded evidence.
- Derived from: a reached generated module whose header names `abi64-be-v1`.
- Sources: [profiles.md](profiles.md#byte-order-big-endian), `ZigLean/Endian.lean`.

## Allocation

`std.mem.Allocator` has no premise: it is translated from its Zig code
([allocator-model.md](allocator-model.md)), a function that takes one is proved for every allocator
that satisfies `FAllocSpec` ([alloc-spec.md](alloc-spec.md)), and the implementations rest on the
page mapping ([OSM-01](#osm-01)) or the C heap ([OSM-02](#osm-02)). The premises of the hand-written
allocator model are deleted with it ([list](allocator-model.md#the-removed-hand-written-models));
their numbers are not used again.

<a id="alc-02"></a>
### ALC-02 — Allocation failure and request-cap policy

- Kind: environment.
- Statement: `Mem.allocPolicy` (per-request `maxBytes`, finite failure indices, an arbitrary
  failure oracle `fails` and an optional live-heap `budget`) and the legacy `Mem.failAt`
  decide `OutOfMemory`. The default has no fixed cap; the differential harness selects its
  1 MiB cap explicitly. Theorems over arbitrary `Mem` quantify over every policy; a theorem
  that fixes initial memory fixes the policy. Neither cap nor budget is a resource guarantee
  of the host.
- Derived from: `ZigLean.Mem.Alloc`; tokens `[Aa]llocPolicy.maxBytes`, `[Aa]llocPolicy.failures`,
  `[Aa]llocPolicy.fails`, `[Aa]llocPolicy.budget`. The
  `Mem.allocPolicy`/`Mem.failAt` fields alone (for example in a struct update) do not select it.
- Sources: [allocation-policy.md](allocation-policy.md), [allocation-policy-report.json](allocation-policy-report.json).

<a id="alc-08"></a>
### ALC-08 — Address reuse and provenance recovery

- Kind: environment.
- Statement: The placement oracle (SEM-07) may give a new block the address of a freed block.
  Block ids stay unique and every liveness check uses them, so lifetime theorems over arbitrary
  `Mem` hold under every placement (`FTriple.withPlacement`, `FTotalTriple.withPlacement`). `@ptrFromInt` of an address that two
  blocks cover (a dead and a live block, or one block's end and an adjacent block's start) is
  `.unspecified` under the default `.strict` provenance mode; the address-sensitive contract
  `.liveBlock` recovers the live block. A theorem that observes addresses holds only under the
  mode it states. No native allocator address behavior is claimed.
- Derived from: `ZigLean.Mem.Reuse`; tokens `withPlacement`, `liveBlock` (the
  provenance mode; the default `ProvenanceMode.strict` that every `@ptrFromInt` unfolds to is not
  a token).
- Sources: [address-reuse.md](address-reuse.md), `tests/roadmap/address-reuse`.

<a id="alc-10"></a>
### ALC-10 — Thread-safe allocation primitives in concurrent code

- Kind: environment.
- Statement: In a concurrent run (`Zig.Sched.run`), the primitives that make and end blocks (the
  C heap of OSM-02, the page mapping of OSM-01, the runtime record that `Io.async` allocates, THR-11)
  are thread-safe: calls by threads that are not ordered by happens-before give disjoint blocks. The
  state they share (`nextAddr`, `allocs`, the policy) has no race footprint. The premise is not about
  a `std.mem.Allocator`: an allocator's own state is program memory, and its translated code races
  like any other code (`FixedBufferAllocator.allocator()` used from two threads). Every concurrent
  theorem carries this premise; it holds vacuously for a program that calls the primitives from one
  thread only.
- Derived from: `ZigLean.Conc.Sched`.
- Sources: [allocator-model.md](allocator-model.md), `ZigLean/Mem/Alloc.lean`.

## Io interface

<a id="iom-01"></a>
### IOM-01 — Caller-supplied `Io` behaves as the std model

- Kind: environment.
- Statement: a translated function with a parameter that contains a `std.Io` is proved for
  the single model `Zig.Io` (THR-02, THR-04, THR-05), not for the `Io` implementation a
  caller passes. A theorem about it holds for a caller only if that `Io` behaves as the model:
  each `Group.async` and `Io.async` task gets a thread, runs in the caller or (`Group.async`)
  is deferred until `await`, as the run's environment (`Zig.Env`) allows; a `Group.concurrent`
  task is a new thread unless assignment fails; cancelation requests are delivered at the
  modelled cancelation points. User-written `Io`s are not covered.
- Derived from: the `-- air2lean-premises:` marker of a reached generated definition
  (`generated_markers`).
- Sources: [std-models.md](std-models.md#caller-supplied-allocator-and-io), [architecture audit](architecture-audit/models.md), `Air2Lean/Emit.lean` (`interfacePremises`).

## Thread creation and scheduling

<a id="thr-01"></a>
### THR-01 — Interleaving scheduler and partial-correctness meaning

- Kind: meaning.
- Statement: `Zig.Sched.run env dispatch fuel o main m0` interleaves threads only at sync ops.
  The environment `env : Zig.Env` is explicit in every statement: `env.io` (`Io.Threaded` on
  a stated CPU count, or any `Io` implementation) and `env.spawn` (assignment `available` or
  `fallible`); `Sched.run` has no default. The oracle `o` picks each turn. A data race between plain code is `.illegal`. A spec
  constrains every completed result for every oracle and fuel; out of fuel is `none`. No
  fairness or termination follows unless a theorem states it (see SEM-04, THR-07).
- Derived from: `ZigLean.Conc.Basic`, `ZigLean.Conc.Call`, `ZigLean.Conc.Sched`; implied by every THR premise.
- Sources: [std-models.md](std-models.md#thread-model), `ZigLean/Conc/Sched.lean`.

<a id="thr-02"></a>
### THR-02 — Thread spawn/join with the `available` policy

- Kind: environment.
- Statement: `Thread.spawn` is a sync op that always succeeds in an `available` environment
  (`env.spawn = .available`, a hypothesis of each theorem that needs it; in a `fallible`
  environment it may return a declared error). It copies the argument tuple and gives the child
  a copy of the parent clock. A handle is consumed once, by a join or a detach of any thread that
  the spawn happened before. The join call consumes it at once, then waits for the thread's end and
  merges its clock. A second consumption, a self-join, a circle of joins and a consumption that the
  spawn did not happen before are `.illegal`. When `main` ends, an unconsumed handle is `.illegal`
  unless a detached thread still runs. So a leaked handle is not reported in exactly two cases:
  `main` does not end in the run, or a detached thread still runs when `main` ends. The child
  protocol obligation (`spawnInit`) is explicit.
- Derived from: `ZigLean.Conc.Sched`; tokens `spawnC`, `joinC`, `spawnInit`.
- Sources: [std-models.md](std-models.md#thread-model), [generated-code.md](generated-code.md#atomics-and-threads).

<a id="thr-03"></a>
### THR-03 — Fallible thread assignment policy

- Kind: environment.
- Statement: The opt-in `fallible` translation policy adds explicit oracle wrappers with the
  declared spawn errors; a `fallible` environment (`Env.spawn`) lets every assignment fail. The per-caller budget `Mem.spawnLimit` (default none) removes
  assignment from the oracle range while the caller's live children reach it. WP rules must
  cover every oracle outcome.
- Derived from: `ZigLean.Conc.Spawn`, `ZigLean.Conc.SpawnLemmas`; tokens `SpawnPolicy`, `WithPolicyC`,
  `spawnLimit`, `spawnAdmits`, `assignmentCount`, `assignmentOutcome`, `assignmentChoiceC`.
- Sources: [spawn-failure.md](spawn-failure.md).

<a id="thr-04"></a>
### THR-04 — `Io.Group` tasks are model threads

- Kind: environment.
- Statement: `Group.async` is an oracle choice of the run's environment: a recorded task
  thread, the caller at once, or a task deferred until the group's `await`/`cancel` (gated).
  `concurrent` spawns a recorded task, or returns `ConcurrencyUnavailable` when the
  environment's assignment fails. `Group.await` joins the tasks in spawn order.
  `Group.cancel` gives each task a cancelation request (`Mem.cancels`) and joins it; a task's
  cancelation point (a cancelable futex wait, its own `Group.await`) delivers a pending request
  as `error.Canceled`. `main` is not an `Io` task and is never canceled.
- Derived from: tokens `groupAsyncC`, `groupDeferC`, `groupAsyncWithPolicyC`, `groupAwaitC`,
  `groupConcurrentC`, `groupCancelC`, `cancelPending`, `requestCancel`.
- Sources: [std-models.md](std-models.md#thread-model).

<a id="thr-05"></a>
### THR-05 — Futex model

- Kind: environment.
- Statement: A futex wait on a matching `u32` sleeps until a wake at that address, or returns
  spuriously in place of the sleep (an oracle choice, `Sched.spuriousWake`). The kernel's
  compare is an atomic read of the word (a plain write that races with it is `.illegal`). A
  wake of up to `n` waiters wakes the ones the oracle picks (no order is assumed); a sleeping
  waiter leaves the waiters only through a wake, a cancelation request or an OS interrupt
  (OSG-01). A wake adds no
  happens-before edge. No runnable thread with an unfinished thread is `Zig.Error.deadlock`.
- Derived from: `ZigLean.Conc.Base.Word`, the full-state lock and word modules (`ZigLean.Sep.Sync.Lock*`, `Word*`, …); tokens `futex`, `Futex` (not in the OS rows `Os.*`, OSF-01/OSF-02, and not where the occurrence is the key layer's word `FutexKey`, `futexAddr` or `futexKeyOf`, e.g. `futexKeyOf_run`; `futexWait_futexAddr_eq` still derives THR-05).
- Sources: [std-models.md](std-models.md#thread-model), `ZigLean/Conc/Call.lean`.

<a id="thr-07"></a>
### THR-07 — Progress hints without fairness

- Kind: environment.
- Statement: the spin hint (`pause`/`isb`) and `sched_yield` (OSY-01, under the translated
  `Thread.yield`) are scheduling opportunities only. No fence, happens-before edge or fairness
  follows. Total
  results hold for the finite single-task client in `ZigLean.Conc.Total`; any other
  termination claim names an explicit fairness premise such as THR-09.
- Derived from: `ZigLean.Conc.Progress`, `ZigLean.Conc.Total`; token `spinLoopHint`; implied
  by OSY-01.
- Sources: [progress-hints.md](progress-hints.md).

<a id="thr-08"></a>
### THR-08 — Protocol (rely-guarantee / CSL) proofs over all schedules

- Kind: meaning.
- Statement: `Conc.Proto.run_sound`/`run_safe` and the CSL/lock/word rules are
  kernel-proved. A client theorem holds for the protocol, global invariant, ghost state and
  ownership splits that it states or discharges. Strict-safety theorems additionally exclude
  every scheduler error, including races and deadlock.
- Derived from: `ZigLean.Conc.Logic`, `ZigLean.Conc.Clock`, `ZigLean.Conc.Lemmas`, `ZigLean.Conc.Base.*`, `ZigLean.Conc.Share`.
- Sources: [proofs.md](proofs.md), [rwlock-contracts.md](rwlock-contracts.md).


<a id="thr-09"></a>
### THR-09 — Eventually cooperative schedule (progress premise)

- Kind: environment.
- Statement: `Cooperative o`: from some oracle index on, every choice of `o` is option 0.
  The scheduler then runs the lowest-numbered ready thread, and each atomic read reads the
  newest message. It is a hypothesis of a progress theorem, never a property of the model:
  every oracle remains a legal schedule, and safety theorems quantify over all of them.
  Spin hints and `Thread.yield` do not establish it (`IdleLoop.Client.idle_starves`).
- Derived from: token `Cooperative`.
- Sources: [progress-hints.md](progress-hints.md#worker-idle-loop),
  `tests/roadmap/idle-loops/IdleLoop/Theorems.lean`.

<a id="thr-10"></a>
### THR-10 — Detached threads and process exit

- Kind: environment.
- Statement: `Thread.detach` (STD-03) consumes the handle (THR-02) without a
  happens-before edge; the thread runs on. If a detached thread still runs at `main`'s end, every
  thread that is left, detached or not, may take any number of turns before the process exits; an
  error in such a turn is an error of the run. The run's
  result is `main`'s value and the memory at `main`'s end. A later join or detach of the handle is
  `.illegal`. A strict-safety proof may order joins by a protocol rank (`Proto.rank`), which may
  read the ghost state and the memory, instead of by thread ids.
- Derived from: `ZigLean.Conc.Detach`; tokens `detachC`, `Thread.detach`.
- Sources: [std-models.md](std-models.md#thread-model), `Proofs/Models/Detach/`.

<a id="thr-11"></a>
### THR-11 — `Io.Future` tasks and cancelation (0.16.0, 0.17.1)

- Kind: environment.
- Statement: `Io.async` allocates a runtime record and spawns the task as a model thread, or
  runs it in the caller, as the run's environment picks (`SyncOp.asyncChoice`, `Env.spawn`)
  under every translation policy. `await`/`cancel` join it and return the result
  that it wrote. One thread that the `Io.async` call happened before may consume a future
  (THR-02). Two threads that consume it without a happens-before edge between them are `.illegal`.
  A future that nobody consumed is `.illegal` when `main` ends, with the two exceptions of THR-02.
  A cancelation request is delivered only at `Io.checkCancel`. Programs with `Future.cancel`
  whose tasks reach another cancelation point are rejected. Group support does not imply
  future support.
- Derived from: `ZigLean.Conc.Future`, `ZigLean.Conc.FutureLemmas`; tokens `asyncC`, `awaitC`,
  `cancelC`, `checkCancelC`, `futureProto`.
- Sources: [futures.md](futures.md).

<a id="thr-12"></a>
### THR-12 — A gone event setter is not joined while it sets

- Kind: environment.
- Statement: `EventImpl.set_wp_resource` (and the derived `EventImpl.set_wp`) take, for a setter
  `t` that has left the lock's code for good (lock place `gone`), the hypothesis
  `L.ph g = .gone → ∀ G₁ m₁ q, G₁ t = E.set g q → P.inv G₁ m₁ → joinedB m₁ t = false`: in every
  state of the protocol where `t` is at any place of the event's code with its other ghost
  fields unchanged, `t` has not been joined. The theorem is proved under it; the client
  discharges it from its own invariant (`Proofs/Threadsync/WaitGroup`: thread 1 is joined only
  once it is `fin`). It is needed because an implementation's wake may tick in a loop (std's
  translated macOS `Thread.Futex.DarwinImpl.wake` under `ResetEvent.set` repeats on `EINTR`),
  and a tick of a `gone` thread's part needs a thread that was not joined
  (`FLock.Fits.wp_tick_exactUnjoined`); the model's `Thread.detach` sets `joined` on a thread
  that keeps running, so the scheduler's resumption cannot supply it. Maintainer decision
  2026-11-25 (audit S6 finding 4, slice D2, option (ii')); widening the own-part step's admission
  (`FLock.PartStep`, the tick-only `PartTick` until 2026-12-21) to every gone thread was
  rejected. A setter out of the lock's code (`out`) does not use it.
- Derived from: tokens `set_wp_resource`, `EventImpl.set_wp`.
- Sources: `ZigLean/Sep/Sync/Event.lean` (`EventImpl`),
  [soundness-2026-10-14.md](architecture-audit/soundness-2026-10-14.md) (S6 finding 4).

<a id="sch-01"></a>
### SCH-01 — Weak fairness of the scheduler

- Kind: environment.
- Statement: over the run's trace, a thread that is ready at every turn from some turn on is
  picked at some later turn. It is a hypothesis of a progress theorem, never a property of the
  model: every oracle stays a legal schedule and the safety theorems quantify over all of them.
  It takes THR-09's place as the scheduler premise (`Cooperative` implies nothing about fairness), and
  says nothing about which message a load reads: for that THR-09 stays. Native reading: default
  time-sharing classes; false for `SCHED_FIFO`/real-time and for SIGSTOP-ed threads. It says nothing
  about time.
- Derived from: `ZigLean.Conc.Fair` (`Zig.Sched.WeakFair env dispatch main m0 o`, over the turns
  of `Sched.go`: one window of turns per thread and start turn serves every fuel); token
  `WeakFair`. The maintainer decision of 2026-10-12 (ROADMAP.md) approved it as the one
  scheduler progress premise; no futex fairness and no strong fairness of the wake choice (so no
  starvation freedom of one waiter) are assumed.
- Sources: [C13.md](research/C13.md) (the native probe
  [c13-probe](research/c13-probe/): a relocking thread takes 96% of the acquisitions of an
  `Io.Mutex`-style futex lock, and a futex wait returns with `EINTR` unwoken),
  `ZigLean/Conc/Fair.lean` (`zero_not_weakFair`, `roundRobin_weakFair`),
  `tests/roadmap/fair-gate/FairGate/Starve.lean` (`counter_needs_fairness`: a mutex client that does
  not return without this premise).

## Memory ordering

<a id="ord-01"></a>
### ORD-01 — RC11 approximation for atomics

- Kind: environment.
- Statement: Each atomic location keeps a modification order of messages with release
  clocks. Reads may see any message not older than a happens-before or own observation.
  RMWs read a message with no RMW after it. Messages are write events (equal values stay
  distinct; a plain write of an equal value is its own message). The model admits more outcomes
  than RC11 (read views not transferred through release/acquire, no SC order for some threads:
  ORD-07), never fewer.
  Overlapping atomic accesses of another offset or size are `.unspecified`. Atomic pointees are
  integers, enums, bools, packed structs or single/many pointers (ORD-05). `unordered` loads and
  stores have a weaker rule (ORD-08).
- Derived from: `ZigLean.Mem.Thread`, `ZigLean.Conc.Base.Word`, `ZigLean.Conc.AtomicWord`; tokens `atomicLoad*`, `atomicStore*`, `atomicRmw*`, `cmpxchg*`, `AtomicOrder`, `RmwOp`.
- Sources: [std-models.md](std-models.md#thread-model), `ZigLean/Mem/Thread.lean`.

<a id="ord-02"></a>
### ORD-02 — No load buffering in compiled code

- Kind: trusted.
- Statement: The compiled code exhibits no load buffering (the model has no promises). LLVM
  does not promise this for relaxed atomics. The translator rejects the straight-line shape
  (a relaxed read, then a relaxed write to another address, with no acquire-release or
  sequentially consistent op, call or branch between) unless `--assume-no-lb`; the check is not
  complete, so every theorem with atomics carries this premise.
- Derived from: implied by ORD-01.
- Sources: [std-models.md](std-models.md#thread-model) (**Trusted assumption**).

<a id="ord-04"></a>
### ORD-04 — Weak CAS spurious failure

- Kind: environment.
- Statement: `cmpxchg_weak` may fail on a matching value with a failure-order read and no
  write, repeatedly. Its rules are safety-only; no retry liveness follows.
- Derived from: `ZigLean.Conc.WeakCas`, `ZigLean.Conc.Base.WeakCas`; tokens `cmpxchgWeak`, `WeakCas`.
- Sources: [weak-cas.md](weak-cas.md).

<a id="ord-05"></a>
### ORD-05 — Pointer atomics keep provenance and compare identities

- Kind: environment.
- Statement: An atomic message of a `*T`/`?*T` pointee holds the pointer's bytes, which keep
  its block. `cmpxchg` compares identities (block, offset): equal identities succeed, different
  identities at different addresses fail, and different identities at the same address (or an
  address the memory cannot resolve) are `.unspecified`; the hardware compares addresses, and
  the model claims neither outcome. Only `.Xchg` is a pointer RMW.
- Derived from: `ZigLean.Mem.AtomicPtr`, `ZigLean.Conc.PtrAtomic`, `ZigLean.Conc.PtrAtomicLemmas`; tokens `AtomicPtrVal`, `ptrValEq`, `*PtrAt`, `*PtrC`.
- Sources: [pointer-atomics.md](pointer-atomics.md).

<a id="ord-06"></a>
### ORD-06 — Memory-model adequacy of the compiled code

- Kind: trusted.
- Statement: On the theorem's target, every behaviour of the compiled program is one of the
  model's outcomes: the backend's lowering of plain accesses and atomics and the hardware memory
  model (x86-TSO on x86_64, ARMv8 on aarch64) produce no outcome that the interleaving scheduler
  with its happens-before race check (THR-01) and the RC11 approximation (ORD-01) exclude. Not
  proved. The argument per target, and its bounded qualification evidence, are the `memory_model`
  record of [assurance/premises.json](../assurance/premises.json): a race between plain accesses
  is `.illegal`, so a theorem is about race-free executions (DRF-SC); the standard C11 mappings
  to x86-TSO and ARMv8 are proved sound for RC11, and ORD-01 admits every RC11 outcome; RC11's
  no-load-buffering axiom is ORD-02. LLVM's optimizer is assumed to respect the C++11 model.
  The qualified targets are the record's `targets`: x86_64-linux, aarch64-macos,
  aarch64-linux, and wasm32-freestanding and wasm32-wasi under a condition: the export's CPU
  lacks the `atomics` feature. Without it the module has no shared linear memory and no
  wasi-threads, so it runs on one agent and its accesses execute in program order, one of the
  scheduler's single-thread schedules (the translator rejects threads and futexes on wasm32).
  A target entry's condition is checked against the CPU features the generated module's profile
  header records (`profile.features`): a wasm32 translation with `atomics`, or one that records
  no features, is bound as an unqualified target (no argument for wasm's threads memory model).
  The premise is stated for no other target. The record's `unqualified` list names the known
  ones and what each lacks: s390x-linux and mips64-linux (the translator accepts them on the
  big-endian profile, PRF-05, but there is no hardware model, mapping argument or hardware
  evidence). A
  theorem over a generated module that records no target (PRF-01, PRF-03) carries the premise
  for the qualified targets only, each within its entry's condition (`unrecorded`).
- Derived from: implied by THR-01 and ORD-01, so every concurrency theorem carries it.
  `scripts/premises.py` (`check` and `compiled`) fails when a theorem or a report below whose
  premises contain THR-01 or ORD-01 omits it; `scripts/claims.py` lists it in each concurrency
  claim's `premises`. Target binding (`target_qualified`): `scripts/premises.py` fails a theorem
  that carries it over a generated module whose profile header records a target outside
  `targets`, or CPU features outside its entry's `condition`, and `scripts/claims.py` rejects
  such a goal. The translator's acceptance of a
  target is not part of the binding. The source index binds the premises a theorem's own
  closure gives; a premise it lists only as a source fallback (the upper bound over a runtime
  module's imports) is bound by `compiled`.
- Sources: [research/C12.md](research/C12.md), [std-models.md](std-models.md#thread-model),
  [architecture-audit/concurrency.md](architecture-audit/concurrency.md),
  [architecture-audit/memory-model-target-binding.md](architecture-audit/memory-model-target-binding.md).

<a id="ord-07"></a>
### ORD-07 — The SC order is the scheduler's order

- Kind: environment.
- Statement: The `seq_cst` operations of the threads that are on the SC order take effect in the
  order in which the scheduler runs them. Such a store goes after the newest `seq_cst` message of
  its location in modification order. Such a read takes that message, a later one, or an older one
  whose read makes the thread leave the SC order. A `cmpxchg` reads a message under its success order
  if the value matches, else under its failure order. A thread leaves for good (`Mem.scOff`) when it
  depends on another thread by an edge that RC11's SC order need not respect: a read of another
  thread's message unless both are `seq_cst` and its writer had not left; a join of a thread that had
  left; the kernel's part of a futex wait or wake; a group, a cancelation, the host, a device, a clock,
  an interrupt, a question about a thread's liveness, an allocation at an address that a thread which
  had left had freed. The child of a thread that had left has left too.
  From then on `seq_cst` has the rule of `acq_rel`, which allows more than RC11. That the rule loses
  no RC11 outcome is argued in C10.md and compared with an executable RC11 oracle on litmus tests; it
  is not proved.
- Derived from: tokens `seqCst`.
- Sources: [research/C10.md](research/C10.md#the-sc-order-2026-12-22),
  [std-models.md](std-models.md#thread-model), `ZigLean/Mem/Thread.lean` (§SC order),
  `tests/roadmap/sc-order`.

<a id="ord-08"></a>
### ORD-08 — LLVM `unordered` loads and stores

- Kind: environment.
- Statement: An `unordered` load reads any message of its location that is not older than the
  newest one that happened before it. An `unordered` store takes any place after that message, but
  not between an RMW and the message it read. Neither uses nor changes the thread's own read view,
  and neither synchronizes. So two `unordered` loads of a thread may read two messages in the
  wrong order. Accesses are not torn and no value comes out of thin air, as LLVM promises. One part
  LLVM does not promise: `unordered` stores have a place in the location's modification order. For
  `x = 1; r1 = x` beside `x = 2; r2 = x` (all `unordered`) LangRef permits `r1 = 2, r2 = 1`, and the
  model excludes it. The compiled code has the order, because each store is one store instruction
  to coherent memory. A wait for an `unordered` load to see a store has no progress guarantee.
- Derived from: `ZigLean.Mem.Unordered`, `ZigLean.Conc.AtomicWord`; tokens `atomicLoadUnordered*`,
  `atomicStoreUnordered*`, `storeUnordered*`.
- Sources: [research/C10.md](research/C10.md#unordered), `ZigLean/Mem/Unordered.lean`.

## Timers and clocks

<a id="tmr-02"></a>
### TMR-02 — Opt-in awake clock and timed scheduler

- Kind: environment.
- Statement: `Zig.Time.AwakeEnvironment` supplies bounded, monotone observations. The selected
  timed scheduler lets mismatch, wake, timeout and spurious returns compete through an
  oracle. `NoCancellation` is an explicit premise. No OS clock correspondence is claimed.
- Derived from: `ZigLean.Time`, `ZigLean.Conc.Timed*`; tokens `TimedSched`, `AwakeEnvironment`, `NoCancellation`.
- Sources: [deadline-runtime.md](deadline-runtime.md), [deadline-futex-design.md](deadline-futex-design.md), [deadline-cases.md](deadline-cases.md).

## Environment operations

<a id="env-01"></a>
### ENV-01 — Selected handle read/write/close contract

- Kind: environment.
- Statement: `Zig.Env.Ops` returns every read, write, open-handle and close result as a
  function of an arbitrary state, and theorems quantify over it. `Zig.Env.Contract` is the only
  assumption: on an open handle, a nonempty write accepts `0 < n ≤ len` bytes or returns an
  allowed enumerated `IoError`; reads return at most the requested bytes; reads and writes
  keep the open set; `close` releases exactly its handle. Closed-handle behavior is
  unconstrained. No OS, CPython or browser host correspondence is claimed.
- Derived from: `ZigLean.Env`.
- Sources: [env-boundaries.md](env-boundaries.md), `tests/roadmap/env-boundaries/WriteAll.lean`.

<a id="env-02"></a>
### ENV-02 — A clock read is an environment operation; monotone clocks never go back

- Kind: environment.
- Statement: `Zig.Env.Ops.clock s k` reads the clock `k` (`Zig.Os.Clock`, OSK-01's `real`,
  `awake`, `boot`; nanoseconds) and returns the next state, like every other operation, so two
  adjacent reads may differ. For a monotone clock (`awake`, `boot`), no request
  (`Zig.Env.Req`, a clock read included) makes a later read return less
  (`Contract.clockMonotone`). `real` has no ordering and may decrease. OSK-01's model of
  `clock_gettime` is an instance (the state is the run's read count; OSK-01's `clock_mono`
  gives the field), so the bound primitive stays OSK-01's row and there is one clock model.
  Readings are natural numbers, as OSK-01's (no `real` reading before the epoch). Not related
  to `Zig.Time.AwakeEnvironment` (TMR-02).
- Derived from: tokens `<…>ops.clock`/`Ops.clock`, `Req.clock`, `ClockLe`, `clockMonotone`,
  `withOsClock`.
- Sources: [env-boundaries.md](env-boundaries.md#operations).

<a id="env-03"></a>
### ENV-03 — Linux raw read/write/close/readv/writev are the bound models

- Kind: environment.
- Statement: On `x86_64-linux` and `aarch64-linux` without libc, each call of
  `std.os.linux.read`, `write`, `close`, `readv` or `writev` (one `syscall` or `svc #0`
  instruction each; the syscall numbers lie below these functions, so the bindings and the
  models are the same on both targets) behaves as `Zig.Env.Linux.read`/`write`/`close`/`readv`/
  `writev` over the `Zig.Env.Host` installed in `Zig.Mem`: the raw `usize` result is the byte
  count or `-errno` for the six modelled errors (EAGAIN, EPIPE, ENOSPC, EACCES, EIO, ECONNRESET;
  the same numbers on both targets), `write` offers exactly the `count` bytes at `buf` and `read`
  stores the received bytes there; `writev` offers the bytes of its `count` iovecs, concatenated
  in order, as one `Ops.write` request, and `readv` asks one `Ops.read` for at most the sum of
  the iovec lengths and stores the received bytes across the iovecs in order. Both read all 16
  bytes of every iovec, also the base of an empty one. `readv` records a
  write of every iovec's whole range before the request. `close` of an open descriptor returns 0:
  a kernel that answers it with `-errno` (`EIO` of a delayed write, `EINTR`) is outside this premise.
  The models are stricter than the kernel: a descriptor that is negative or not open is `.illegal` (no `EBADF`,
  no reuse), an iovec count above 1024 (`IOV_MAX`) or an iovec length that is negative as an
  `isize` (both the kernel's `EINVAL`) is `.illegal`. The model also conservatively rejects
  aggregate lengths above `2^63 - 1` to keep successful byte counts in signed range.
  `EINTR`, other errnos, signals,
  blocking and the positional `preadv`/`pwritev` are not modelled. Everything above these five
  functions in std is translated from AIR, not assumed.
- Approved: Konstantin Rolf 2026-12-31 (the sentence that `close` of an open descriptor returns 0; the
  model has said so since ENV-03 exists).
- Derived from: `ZigLean.Env.Linux` (with ENV-01 for the operations' contract).
- Sources: [env-boundaries.md](env-boundaries.md#bound-primitives),
  `tests/roadmap/env-boundaries/FileClose/EnvStd15.lean`, `tests/roadmap/env-boundaries/std_iov.zig`.

<a id="env-04"></a>
### ENV-04 — The WASM host imports host_log and host_panic are the bound models

- Kind: environment.
- Statement: The host that instantiates a wasm module supplies its imports
  `env.host_log(level: u32, ptr: [*]const u8, len: usize) void` and
  `env.host_panic(ptr: [*]const u8, len: usize) void`. After the instantiation, each call behaves as
  `Zig.Env.HostLog.log` or `Zig.Env.HostLog.panic` over the `Zig.Env.Host` installed in `Zig.Mem`:
  it reads at most the `len` bytes at `ptr`, both taken as unsigned numbers; it changes neither the
  bytes nor the size of the program's memory; and it does not call back into the module.
  `host_log` returns. `host_panic` either returns or ends the activation (the host throws).
  After a return the program goes on. "Ends the activation" means that the program takes no further
  step of that activation: the run stops with `Zig.Error.trap`, and nothing is claimed about the
  memory after it. No premise says that `host_panic` does not return, what a host does with the
  bytes, or anything about another import.
- Approved: Konstantin Rolf 2026-12-25 (a premise for these two imports; coordinator: this wording,
  which assumes less than the one described there); 2026-12-31 (the names of the two imports, which
  were those of one application; the meaning is unchanged).
- Derived from: `ZigLean.Env.HostLog`.
- Sources: [env-boundaries.md](env-boundaries.md#host-imports-of-a-wasm-module),
  `ZigLean/Env/Import.lean`, `tests/roadmap/host-imports`.

## Device effects

<a id="dev-01"></a>
### DEV-01 — Declared device: trace and read oracle

- Kind: environment.
- Statement: With `--device-contract`, every executed volatile load or store of an 8/16/32/64-bit
  integer is one event in `Mem.dev.trace`, in program order (`Zig.vload`/`Zig.vstore`). A read's
  value is `Mem.dev.oracle` applied to the whole trace so far, the address and the width; theorems
  quantify over the oracle or state which answers they need. Device registers are the declared
  addresses of the generated `air2lean_device`, reached through block-less pointers. A field or
  element pointer of a device pointer is formed inside the declared register window
  (`Zig.ptrProjectDevice`): the window is taken to be the allocation that LLVM's
  `getelementptr inbounds` requires, outside the model. The device
  neither observes nor changes model memory (no DMA, no aliasing of model blocks), so ordinary
  memory accesses are not events and their order relative to events is not claimed. Interrupts,
  other bus masters, timing, side effects of a read beyond the trace, and multi-threaded device
  access are outside the model. A declared `asm volatile` (`Zig.vasm`/`vasmEffect`) is an `asm`
  event of the same trace, with outputs from `Mem.dev.asmOracle`; a `memory` clobber is never
  declared. No correspondence with real hardware is claimed: the compiled
  program's volatile order is trusted to match the AIR order (TRU-03).
- Derived from: `ZigLean.Mem.Device`; tokens `vload`, `vstore`, `vasm`, `vasmEffect`, `DevOracle`, `AsmOracle`, `Device`, `ptrProjectDevice`,
  `DevState.oracle`, `DevState.asmOracle`. The `Mem.dev` field alone (for example in a struct update) does not select it.
- Sources: [volatile-effects.md](volatile-effects.md#device-contract), `tests/roadmap/volatile-effects/DeviceEffects/Proofs.lean`.

## Opaque math and floats

<a id="mth-01"></a>
### MTH-01 — Executable IEEE-754 float model

- Kind: environment.
- Statement: Float operations are the model's correctly rounded IEEE-754 operations
  (default `--float-semantics ieee`), with the documented NaN, signed-zero and f80 rules. No
  backend, CPU or optimization mode is qualified.
- Derived from: `ZigLean.Float.*` except `Libm` and `CompilerRt`.
- Sources: [floats.md](floats.md).

<a id="mth-02"></a>
### MTH-02 — Opaque libm transcendentals

- Kind: trusted.
- Statement: `Zig.Float.libm impl op s` is one opaque function per model key, operation and
  implementation `s`. A dynamic call returns the result of the implementation that the next word of
  the explicit oracle `Mem.arbitrary` picks (`Zig.Float.libmCall`), so no two calls are known to
  agree. Every native result of a call is the result of some implementation that the profile uses
  (`LibmImpl.Uses`): a linked routine, or a value that the compiler computed (folded, or rewritten to
  another call). Only a Debug build with LLVM and Zig's own x86_64 and wasm backends exclude the
  second kind (`Dialect.libmFolds`). One dynamic call has one value at all its uses.
  The translator derives `impl.key` from the Zig version, target triple, ABI, CPU, features, build
  mode, backend, libc linkage and link mode (`BuildProfile.libmKey`). Distinct keys have
  unrelated functions. Transcendentals require a verified target profile and both
  linkage fields. Dynamic linkage is rejected because the profile cannot identify
  the loaded library. A static object can subsequently be linked to a dynamic library,
  for example libSystem on macOS. The model key gives no evidence about the final
  binding and no correspondence across installations. No accuracy theorem exists. The
  differential test's compiler_rt archive supplies executable behavior only, for every
  implementation. See the [libm audit](architecture-audit/2026-12-17-libm-one-function-all-targets.md)
  and the [folding audit](architecture-audit/2026-12-08-libm-fold.md).
- Derived from: `ZigLean.Float.Libm`, `ZigLean.Float.LibmCall`; tokens `libm`.
- Sources: [floats.md](floats.md#transcendental-functions), [assumptions-audit.md](assumptions-audit.md), `assurance/policy.json`.

<a id="mth-03"></a>
### MTH-03 — Version-specific compiler-rt float semantics

- Kind: environment.
- Statement: The selected operations follow the ported compiler_rt functions. Where LLVM can compute
  the operation another way (exactly by folding, or by another helper), the model has a value only
  where every route gives the same one, and `.unspecified` elsewhere (`Zig.Float.agree`). In `ieee`
  mode the same holds for the operations that a build computes in a wider format: `@mulAdd` on `f80`
  (through `f128`) and on `f16` (through `f32` or `f64`), and `@sqrt` on `f128`, and on soft-float
  `f80`, before 0.16.0 (through `f64`).
- Derived from: `ZigLean.Float.CompilerRt`, `ZigLean.Float.Routes`; tokens `Rt016`, `mulRt`, `RtChk`, `…Xf3`, `fmaRtFused`, `mulRoutes`, `divRoutes`, `divExactRoutes`, `remRoutes`, `modRoutes`, `modAddOnceRoutes`, `convRoutes`, and in either mode `fmaRoutes`, `sqrtF80ViaF64` and `sqrtF128ViaF64`; header `float_semantics: compiler-rt`.
- Sources: [floats.md](floats.md#--float-semantics-ieee--compiler-rt), [routes](floats.md#routes).

<a id="mth-04"></a>
### MTH-04 — aarch64 float lowering

- Kind: environment.
- Statement: The translation targets aarch64-macos or aarch64-linux, whose float lowering
  differs from x86_64's: `f80` is soft float (a noncanonical operand is unspecified; `__divxf3`
  division; before 0.16.0 `@sqrt` through `f64`) and `@mulAdd` on `f32`/`f64` is a fused
  instruction, on `f16` too where the profile's CPU has `fullfp16` (the aarch64-macos baseline
  `apple_m1`; not the aarch64-linux baseline `generic`). Without `fullfp16` an `f16` `@mulAdd`
  is the fused instruction of a wider format rounded to `f16`: `f32` up to Zig 0.16.0, `f64`
  from 0.17.1 in the optimized modes, and either of the two in a 0.17.1 Debug build, where the model
  has no value unless they agree (`Dialect.f16MulAdd`). The rules (`Target.floatRules`) are read
  from the Zig LLVM backend and compiler_rt sources and checked by each host's differential test and by the
  native `fma` and `cpu` rows of [aarch64-abi.md](aarch64-abi.md#muladd-and-other-cpus); the
  profile must have `fp_armv8`. On aarch64-linux the
  `f128` `long double` libcalls (`sqrtl`, `fmal`, …) are compiler_rt's: the checker rejects the
  `f128` ops that call them unless `--assume-no-libc` (recorded in the header, premise MTH-05)
  states that the program links no libc.
- Derived from: tokens `softF80Chk`, `…Xf3`, `fmaFused`, `fmaRtFused`, `sqrtF80ViaF64`.
- Sources: [floats.md](floats.md#targets).

<a id="mth-05"></a>
### MTH-05 — Program linked without libc

- Kind: environment.
- Statement: The program is linked without libc, so on a target whose `c_longdouble` is `f128`
  (aarch64-linux, s390x, wasm32) the `long double` libm routines that `f128` `@sqrt`, `@mulAdd`,
  `@floor`/`@ceil`/`@trunc`/`@round`, `@min`/`@max` and the division family other than `/` call
  (`sqrtl`, `fmal`, `floorl`, …) are compiler_rt's, which the model ports. The AIR profile
  records no `link_libc` fact; the user states this with `--assume-no-libc`.
- Derived from: a reached generated module whose header records the admission `no-libc`
  (`assurance/premises.json` `admissions`).
- Sources: [floats.md](floats.md#targets), [air-json.md](air-json.md).

<a id="mth-08"></a>
### MTH-08 — Platform libm contract

- Kind: environment.
- Statement: The program is an executable that its Zig version links with libc, so its `f32` and
  `f64` transcendental calls run the platform's libm (`platform_libm` in the header: `libsystem`,
  or the `musl` that Zig bundles). Every routine that such a call can run
  (`Zig.Float.libm impl op (.linked k)`, for every `k`) has the contract `Zig.LibmContract` for
  all eight operations. That includes the joined routine that LLVM calls for a `@sin` beside a `@cos`
  on aarch64, also in Debug (`__sincosf_stret` on macOS, whose results differ from `sinf`'s); it has
  no native rows yet. The contract states special values, domain, classification and, for the exponentials and
  logarithms, faithful rounding (error below one unit in the last place). Vendor behaviour,
  version unpinned. The premise covers no other format, no error of `@sin`, `@cos` and `@tan`, no
  monotonicity and no equality between two calls. The translator admits it only where Zig is
  recorded to link the platform's routines: aarch64-macos at 0.14.1 and 0.15.2, and
  aarch64-linux and x86_64-linux with musl at 0.14.1. Everywhere else compiler_rt's routines win
  or no native row covers the target, and the flag is rejected. The premise does not cover what the
  compiler computes itself (`.compiler k`: constant folding uses the compiler host's libm), so only a
  build without such calls is admitted (`Dialect.libmFolds`: a Debug build with LLVM, or Zig's own
  backends). Without `--assume-platform-libm` nothing states a
  property of these routines (MTH-02).
- Derived from: a reached generated module whose header records the admission `platform-libm`;
  `ZigLean.Float.PlatformLibm`; tokens `PlatformLibm`. A theorem that assumes it over another
  translation fails `scripts/premises.py` (`admission_only`).
- Sources: [floats.md](floats.md#contract-of-a-transcendental-function),
  [research/F02.md](research/F02.md), `tests/roadmap/libm-contract/native.json`.

<a id="mth-09"></a>
### MTH-09 — Fast-math regions of the LLVM backend

- Kind: environment.
- Statement: The LLVM backend of Zig 0.14.1 to 0.17.1 on x86_64-linux and aarch64-macos compiles a flagged region
  such that every float that a use outside the region reads is `Permitted` for the expression that the region
  computes over its leaves, if that expression `Fits` (`ZigLean/Float/Fast.lean`); two uses may read different
  floats. A *region* is a maximal set of operations of one function with an `*_optimized` tag that are connected
  through values and locals kept as values, by `+`, `-`, `*`, `/`, negation and the lanes of `@reduce(.Add)` and
  `@reduce(.Mul)`. Its *leaves* are constants, arguments and results of calls that hold no computed float, and loads
  of memory that the program stores no computed float to; a computed float is a result of any float operation of the
  program, flagged or strict. A flagged rounded quotient, minimum, maximum, conversion to an integer or compare is an
  operation on one such float for each operand. So is a flagged remainder `a % y`; but if the magnitude of `y` is a
  power of two, at least 1, the region may go on through it as `a - t * y` instead, where the leaf `t` is one such
  float for `a / y`, truncated to an integer. A flagged `@mod` is `if (a < 0) (a % y + y) % y else a % y` in these
  operations, also where `a` can be a zero. The result of each operation of this kind but a compare has one use or
  none. A flagged compare may also change which of two values that are equal as reals the program goes on with; the
  statement covers no compare of two values that can both be a zero. The flags of a compare have no other effect on a
  value that is not a result of a flagged operation, also if that value is a NaN or an infinity.
- Decision: approved by the maintainer on 2026-12-25; remainder clause corrected after E7, coordinator decision
  2026-12-26, reported to the maintainer the same day (no objection before the merge).
- Evidence: `tests/roadmap/fast-math` (native results of four versions on both targets, each checked against the model)
  and a reading of LLVM's folds ([audit](architecture-audit/2026-12-08-f03-envelope.md)); neither is a proof. What
  each clause excludes is in [research/F03.md](research/F03.md).
- Scope: every translated program with a flagged float operation. The translator rejects a region with another leaf, a
  rounded result with several uses, every other backend and target, and the formats without native evidence
  ([research/F03.md](research/F03.md#translation)). It covers no self-hosted backend.
- Derived from: a reached generated definition that names a flagged operation of the model (`Zig.FExpr`,
  `Zig.Float.fast…`), or a statement that names `Permitted`, the floats that a flagged result may be. A statement in
  other words about the model's flagged operations is about the model alone. The library's `fsym` rules for them are
  imported by every `fsym` proof, so the module is no sign of a use.
- Sources: [research/F03.md](research/F03.md),
  [audit](architecture-audit/2026-12-08-f03-envelope.md), `tests/roadmap/fast-math`.

## Inline assembly

<a id="asm-01"></a>
### ASM-01 — Assembly outside the instruction model is an opaque function

- Kind: trusted.
- Statement: An allowlisted inline asm block that the instruction model does not cover
  (ASM-07; today no allowlist entry) becomes an opaque
  `airAsm_<hash>` or `airAsmFx_<hash>` per distinct `(source, constraints, widths)`. The model
  knows nothing about the instruction. The assurance audit accepts the opaque as a generated
  declaration standing for this premise (`assurance/policy.json` `generated_declarations`). A
  block that the model covers is never an opaque: it is a defined function (ASM-07).
- Derived from: tokens `airAsm_<n>`, `airAsmFx_<n>`.
- Sources: [generated-code.md](generated-code.md#inline-asm), [assumptions-audit.md](assumptions-audit.md).

<a id="asm-02"></a>
### ASM-02 — Instruction behavior as an explicit hypothesis

- Kind: trusted.
- Statement: A theorem over an asm opaque (ASM-01) states the instruction fact it needs (for
  example that `rep stosb` stores `al` `rcx` times) as a hypothesis about the opaque. The
  result transfers to hardware only if that hypothesis holds for the target CPU. No theorem
  over a block that the instruction model covers carries such a hypothesis: the fact is proved
  from the block's definition (ASM-07). No theorem in the repository states one today, and no
  allowlist entry is an opaque.
- Derived from: `statement` rule on `airAsm_<n>` or `airAsmFx_<n>` in the theorem's own type.
- Sources: [generated-code.md](generated-code.md#inline-asm).

<a id="asm-03"></a>
### ASM-03 — Assembly effects follow the declared contract

- Kind: trusted.
- Statement: An asm op with a read-write (`+r`, `+m`) or memory (`=m`) output, or a
  registry-approved `"memory"` clobber, is a pure function (`airIsaFx_<hash>`, defined over the
  instruction model, or the opaque `airAsmFx_<hash>`) whose generated wrapper holds every memory
  effect: it loads each read-write location, calls the function and stores each output. So a
  memory operand is one location of its type's size, read once before the block and written
  once after it. The instructions read only their register inputs and the old values of their
  read-write outputs, write each declared output location whole and nothing else (no store
  through an address held in an integer input), and register/flag clobbers are not model state.
  For a defined block the footprint check proves this of the modelled instructions (ASM-07);
  for an opaque it is assumed. Overlapping written locations are `.unspecified`. A `"memory"`
  clobber is accepted only for a reviewed `asmPureRegistry` entry, whose block has no
  model-visible effect.
- Derived from: tokens `airAsmFx_<n>`, `airIsaFx_<n>`; runtime module `ZigLean.Asm`.
- Sources: [generated-code.md](generated-code.md#effect-contract-read-write-and-memory-operands-aliases-clobbers-a01), `Air2Lean/AsmContract.lean`, `Proofs/Asm/Effects.lean`.

<a id="asm-04"></a>
### ASM-04 — Allowlisted assembly faults exactly on its entry's condition

- Kind: trusted.
- Statement: Each entry of the reviewed allowlist (`Air2Lean/AsmAllowlist.lean`) states when
  its instruction faults (`AsmFault`). For an opaque or environment-read entry the generated
  code guards the call with `Zig.asmTrap`, which throws `Zig.Error.trap` exactly on that
  condition, and a no-panic or guaranteed-return claim over it holds on hardware only if the
  condition is the instruction's whole fault set on the target CPU. A block that the instruction
  model covers is guarded by the model's own fault function instead (`Zig.Asm.isaFault`,
  ASM-07: `divl` after `xorl %edx, %edx` exactly when the divisor is zero), and the translator
  rejects an entry whose `fault` disagrees with the model on whether the block can fault. That
  the CPU has the instruction (`popcnt`
  without POPCNT is #UD; `lzcnt` without LZCNT runs as `bsr`) is not part of ASM-04 (maintainer
  decision 2026-11-24, A02 D1): the feature table (`Air2Lean/AsmFeatures.lean`) names the CPU
  features of every instruction, the translator rejects a block whose features the profile
  lacks (`checkAsmCpuFeatures`), and ASM-09 admits named ones. `scripts/claims.py` lists ASM-04
  in the `premises` of every such goal.
- Derived from: implied by ASM-01.
- Sources: [volatile-effects.md](volatile-effects.md), `Air2Lean/AsmAllowlist.lean`,
  [outcome-taxonomy.md](outcome-taxonomy.md).

<a id="asm-05"></a>
### ASM-05 — Environment-read assembly returns fresh oracle values

- Kind: environment.
- Statement: An allowlisted asm entry with `envRead` semantics (`rdtsc` combined into `rax`,
  `rdrand` with or without its `setc` flag; on aarch64 `mrs` of a register of `asmA64EnvRegs`, on
  an operating system that its row lists; the aarch64 words: approved by the maintainer,
  2026-12-25) reads state outside the model: each output is a
  fresh query of the explicit oracle `Mem.arbitrary` (`Zig.Asm.envWord`), cut to the output's
  width, in output order. The instruction touches no memory and writes only its outputs and
  clobbers. No relation between reads is claimed (no monotonic counter, no randomness), and a
  failed `rdrand` returns one of the oracle's values. The entry's fault condition and the CPU's
  support for the instruction are ASM-04 (`rdtsc` under CR4.TSD; `mrs`, which is an illegal
  instruction on a system that its row does not list, and whose reads of the ID registers Linux
  emulates since 4.11) and ASM-09 (`rdrand` without RDRAND). A block of `mrs` may have hints
  between the reads and nothing else (`asmEnvBlock`).
- Derived from: tokens `Asm.envWord`; implies ASM-04.
- Evidence (not proof), aarch64: `tests/roadmap/asm-semantics/check-a64.sh` reads every register of
  `asmA64EnvRegs` on aarch64-macos and aarch64-linux, each in a process of its own: it succeeds on
  the systems of its row and raises SIGILL on the other.
- Sources: [volatile-effects.md](volatile-effects.md#inline-asm), `Air2Lean/AsmAllowlist.lean`,
  `tests/roadmap/asm-effects/AsmEnv/Proofs.lean`, `tests/roadmap/asm-a64/Env/Proofs.lean`.

<a id="asm-06"></a>
### ASM-06 — Memory-region asm accesses only its declared regions

- Kind: trusted.
- Statement: An allowlisted asm entry with `regions` (`rep stosb`, `rep movsb`, with a
  `"memory"` clobber) reads memory only in its declared read regions and writes exactly its
  declared write regions, each a pointer operand and a byte length from an integer operand. The
  written bytes and the outputs are functions of the integer inputs, the old integer values and
  the read bytes (not of addresses); each pointer output is its old value moved by a signed
  offset, so it keeps its provenance. The direction flag is clear (the ABI's state at every
  call). The wrapper performs the accesses with the model's checked loads and stores
  (`Zig.Asm.readRegion`, `writeRegion`, `movePtr`); overlapping accessed regions (and written
  locations) are `.unspecified` (ASM-03's guard), since an overlapping copy depends on the
  regions' distance.
- Derived from: tokens `Asm.readRegion`, `Asm.writeRegion`, `Asm.movePtr`; implies ASM-03.
- Sources: [generated-code.md](generated-code.md#memory-regions-and-environment-reads-a01),
  `Air2Lean/AsmAllowlist.lean`, `Proofs/Asm/Effects.lean`.

<a id="asm-07"></a>
### ASM-07 — The instruction model of an architecture matches the CPU and the compiled block

- Kind: trusted.
- Architectures: the premise is stated for x86_64 and for aarch64 (maintainer decision
  2026-12-22), and each half is an assumption of its own. A theorem lists the half it relies on,
  `ASM-07/x86_64` or `ASM-07/aarch64`; neither half says anything about the other's instructions.
- Statement: An accepted inline asm block whose instructions the model covers
  (`air2lean --print-asm-isa-table`; on x86_64 also an entry of `Air2Lean/AsmAllowlist.lean`
  with `semantics := .isa`) is the
  defined function `airIsa_<hash>` (`airIsaFx_<hash>` with an effect contract, ASM-03): the
  declared outputs after running the decoded instructions of the block
  (`airIsa_<hash>_block`) in the architecture's model from the declared inputs. A theorem about
  it is proved from that definition and holds for the compiled block on the target CPU if the
  statement of its architecture holds.

  **x86_64** (`ZigLean/Isa/X86.lean`; a `rep` string block: `ZigLean/Isa/X86String.lean`):
  1. *Instruction semantics.* Each modelled instruction (`mov`, `add`, `sub`, `and`, `or`,
     `xor`, `inc`, `dec`, `neg`, `not`, `bswap`, `lzcnt`, `tzcnt`, `popcnt`, `bsr`, `bsf`,
     `xchg`, `div`, at 8, 16, 32 and 64 bits) computes on the CPU what `Instr.step` computes: the
     result at the operand width, a 32-bit register write zero-extended to 64 bits, an 8- or
     16-bit one keeping the upper bits. The model was written from the Intel SDM and the AMD
     APM by hand; it is not derived from a vendor's machine-readable specification (A02
     decision 2, open). On `xmm` registers, each modelled vector instruction (`paddd` and
     `palignr`, in the two-operand form and in the three-operand VEX form (`vpaddd`,
     `vpalignr`), `sha256msg1`, `sha256msg2` and `sha256rnds2`, which takes the words of its two
     rounds from the low half of `xmm0`) sets the low 128 bits of its destination to what
     `Instr.step` computes with `ZigLean/Isa/X86Vector.lean`; nothing is said about the bits
     above them (approved by the maintainer, 2026-12-26).
  2. *Faults.* `Instr.fault` is the instruction's whole fault set for register and declared
     memory operands: `div` raises #DE exactly for a zero divisor or a quotient that does not
     fit. A result that the architecture leaves open (`bsr`/`bsf` of zero, `bswap` of a 16-bit
     register) is `Zig.Error.unspecified` or rejected, never a chosen value.
  3. *Decoding.* The translator's reading of the AT&T template (`Air2Lean/AsmIsa.lean`: the
     mnemonic's size suffix, source-then-destination operand order, `%[name]`, `%%reg`, `$imm`)
     is the assembler's (ASM-08). The statements come from the one template scanner
     (`asmTemplateStmts`), which also feeds the CPU-feature table (ASM-09). A template with
     anything else (a prefix, an address, a symbol, a modifier) is not covered; the one
     exception is an entry with memory regions, whose template is exactly `rep` and one
     implicit-operand string instruction with its size suffix (`asmIsaStrStmt`, item 6).
  4. *Operand placement.* The compiler places operands as their constraints say
     (`Placement.Admissible`, `ZigLean/Isa/Placement.lean`): a pinned operand is in its
     register; no operand and no register of a memory operand's address is a clobbered
     register; every output has a register of its own, except that an input which is not an
     output too may share the register of an output that is not early-clobber (`=&`), and the
     address of a memory operand may be held in such an output's register. A 128-bit vector
     operand (`x`, `{xmmN}`) is in a vector register, every other register operand in a general
     one, and the two files are disjoint; the vector's lane 0 is the lowest bits of its register
     (approved by the maintainer, 2026-12-25). On entry each
     input's place holds the input at the width of its type (`Placement.Entry`). Nothing else
     is assumed: `Block.check_placement` proves, once for all blocks, that a block which
     passes the footprint check `Block.check` (kernel-checked for every emitted block,
     `airIsa_<hash>_wf`) has the outputs and the fault of its definition under every such
     placement, whatever the registers held besides the inputs, and that it accesses each
     memory operand only while the registers of its address hold their entry values. The
     rules of the check are needed for that: `tests/roadmap/asm-effects/Placement.lean` has,
     for each of the six rules on reads, writes and outputs, a block that only this rule
     rejects and that computes another value on the machine. Two memory operands are two
     locations here; that they do not overlap is ASM-03. A string block (item 6) has every
     operand pinned (`rcx`, `rdi`, `rsi` read-write, the accumulator an input), so its
     placement is the pins themselves; `StrBlock.check` (`airIsaFx_<hash>_wf`) admits no other
     register operand and no register twice.
  5. *Flags.* The model has no flag state. No modelled instruction reads a flag, and Zig's LLVM
     backend declares the flags clobbered for every x86 asm block, so a block needs no `cc`
     clobber for the flags it writes. The one exception is the direction flag, which the
     string instructions read (item 6).
  6. *String instructions.* `rep stos{b,w,l,q}` and `rep movs{b,w,l,q}` (`ZigLean/Isa/X86String.lean`,
     `airIsaFx_<hash>_block : StrBlock`) compute on the CPU what `StrBlock.stores` computes:
     `rcx` iterations, each storing the accumulator's low bytes (`stos`, little-endian) or the
     source's bytes (`movs`) at the next element, the pointers moving up with DF = 0 and down
     with DF = 1, `rcx` 0 at the end; for disjoint source and destination (the wrapper refuses
     an overlap) each iteration reads the source as it was on entry. DF is clear at every
     function entry and at every inline-asm block's entry: the System V and Windows x64 ABIs
     keep it clear at calls and returns, the compiler emits no `std`, and the translator rejects
     an asm block that leaves it set (`asmLeavesDirectionFlagSet`); `popf` and `iret` are not in
     the feature table, so an asm with one is rejected. The generated block is therefore the
     instance at DF = 0 (`entryDF`), whose stores are exactly the entry's declared regions
     (`stores_forward_offsets`).

  **aarch64** (`ZigLean/Isa/A64.lean`): it covers exactly the instructions that the model defines
  and the decoder accepts (`Air2Lean/AsmIsaA64.lean`); a block with any other instruction,
  operand or clobber has no defined function and stays rejected or a declared device event.
  1. *Instruction semantics.* Each modelled instruction, on `w` and `x` registers, computes on the
     CPU what `Instr.step` computes: `add`/`sub` (shifted or extended register, immediate, with and
     without flags; `cmp`, `cmn`, `neg`, `negs`), `adc`/`sbc` (`ngc`), the logical instructions
     (shifted, optionally inverted register, bitmask immediate; `tst`, `mvn`, `mov`), `lsl`, `lsr`,
     `asr`, `ror`, `clz`, `cls`, `rbit`, `rev`, `rev16`, `rev32`, `madd`/`msub` (`mul`, `mneg`),
     `udiv`/`sdiv`, `movz`/`movn`/`movk`, `csel`/`csinc`/`csinv`/`csneg`, `ubfm`/`sbfm`/`bfm`,
     `extr`, `ccmp`/`ccmn`, `smaddl`/`umaddl`/`smsubl`/`umsubl`, `smulh`/`umulh` and their aliases;
     `crc32{b,h,w,x}` and `crc32c{b,h,w,x}`, the step of the reflected cyclic
     redundancy check of polynomial 0x04C11DB7 (`crc32c`: 0x1EDC6F41), of a 32-bit checksum with 8, 16,
     32 or 64 bits of data;
     and the hints `nop`, `yield`, `sev`, `sevl` and `isb`, which change no register, no flag and
     no memory (the wording from the bit-field moves on: approved by the maintainer, 2026-12-25).
     A 32-bit register write is zero-extended to 64 bits. The model was written from the Arm ARM
     (DDI 0487) by hand; it is not derived from Arm's machine-readable specification.
  2. *Faults.* None of these instructions faults: a division by zero gives 0.
  3. *Decoding.* The translator's reading of the template (destination first, `%[name]`,
     `%[name:w]`, `%[name:x]`, `xN`, `wN`, `xzr`, `wzr`, `#imm`, shift and extend modifiers,
     condition names) is the assembler's (ASM-08). An operand without a modifier is printed as its `x`
     register whatever its type, as LLVM does. A template with `;` is not covered: it separates
     statements on ELF targets and starts a comment on Darwin.
  4. *Operand placement.* As item 4 of x86_64, with the pins `{xN}` and `{wN}` (`{wN}` for an
     operand of at most 32 bits), with `w` and `{vN}` for a 128-bit vector operand, and without
     memory operands. `x18`, `x19`, `x29` and `sp` cannot be named.
  5. *Flags.* The flags are state (`nzcv`). The compiler declares no flag clobber for an aarch64
     asm block, so a block that sets the flags must clobber `nzcv`, and one that reads them must
     set them first; the footprint check rejects any other.

  The CPU features of the instructions are ASM-09. An allowlisted entry the model does not cover
  stays an opaque (ASM-01).
- Evidence (not proof), x86_64: `tests/roadmap/asm-semantics/check-x86.sh` runs every form of the
  model of general registers natively and compares the registers, memory and #DE (under Rosetta and
  on an AMD EPYC 9634); `ZigLean/Isa/X86Vectors.lean` kernel-checks the model against the
  native probe of `tests/roadmap/asm-semantics` (`lzcnt(1) = 63`, `bsr(1) = 0`, `divl`, #DE;
  `rep stos` at every width and `rep movs` at 8 and 64 bits with DF = 0, both at 8 bits with
  DF = 1);
  `tests/roadmap/asm-semantics/check-x86-vector.sh` does the same for the vector instructions
  (an AMD EPYC and an Intel Core i7-12700H);
  the differential test runs the generated wrappers of `examples/asm` against the real inline
  asm on x86_64-linux (`scripts/diff.sh`, mutation (i) of `scripts/mutate.sh`); the asm
  harnesses compare every defined block with a second, independent interpretation of its
  template text (`tests/roadmap/asm-wrappers`).
- Evidence (not proof), aarch64, on aarch64-macos and aarch64-linux:
  `tests/roadmap/asm-semantics/check-a64.sh` runs every form of the model natively, in every
  spelling and operand kind and compiled by every supported Zig version, and compares results and
  flags; `ZigLean/Isa/A64Vectors.lean` kernel-checks a selection;
  `tests/roadmap/asm-a64/native.sh` and `tests/roadmap/asm-crc32/native.sh` run whole translated
  blocks against the native ones.
- Derived from: the runtime modules `ZigLean.Isa.X86`, `ZigLean.Isa.X86String` (x86_64) and
  `ZigLean.Isa.A64` (aarch64), which give the architecture; tokens `airIsa_<n>`, `airIsaFx_<n>`
  give the plain ID, which stands for the half of the translation's target when the block has no
  instruction (an empty template) and is an error without an architecture. `scripts/claims.py` lists the half
  for a goal whose closure reaches its module. Target binding (`target_qualified`, the records
  `instruction_model_x86_64` and `instruction_model_aarch64` of
  [assurance/premises.json](../assurance/premises.json)): `ASM-07/x86_64` is qualified for
  x86_64-linux, `ASM-07/aarch64` for aarch64-linux and aarch64-macos; a theorem that carries a
  half over a generated module whose profile header records any other target fails
  `scripts/premises.py`, and `scripts/claims.py` rejects such a goal. A module that records no
  target (PRF-01) carries the x86_64 half for x86_64 code only, and cannot carry the other.
- Sources: [generated-code.md](generated-code.md#inline-asm), [research/A02.md](research/A02.md),
  `ZigLean/Isa/Core.lean`, `ZigLean/Isa/Placement.lean`, `ZigLean/Isa/X86.lean`,
  `ZigLean/Isa/X86Placement.lean`, `ZigLean/Isa/A64.lean`, `Air2Lean/AsmIsa.lean`,
  `Air2Lean/AsmIsaA64.lean`, `Proofs/Asm/Proofs.lean`.

<a id="asm-08"></a>
### ASM-08 — The assembler encodes a covered template as the decoded instructions

- Kind: trusted.
- Statement: For an inline asm block that the instruction model covers (ASM-07), the assembler of
  the backend that compiles the program encodes the template, with the operands where the compiler
  placed them, as the instruction list that the translator decoded (`airIsa_<hash>_block`): the
  same operations, sizes, registers and immediates in the same order, and nothing else. It is
  assumed only for a backend, Zig version, CPU mode and instruction shape (size, suffix, operand
  spellings) of `asmBackendTable` (`Air2Lean/AsmBackends.lean`); the translator rejects a block
  with any other (`checkAsmIsaBackend`), so each self-hosted backend is a row of its own and one
  without a row qualifies nothing (approved by the maintainer, 2026-12-25).
- Evidence (not proof), x86_64: `tests/roadmap/asm-semantics/check-assembler.py` compiles every
  form of the model in every spelling with both backends of every supported version, disassembles
  the object code and compares instruction and registers; its result is the table. It found the two
  miscompiles of the self-hosted backend whose shapes are not in the table
  (`tests/roadmap/asm-effects/Backends.lean`). aarch64, LLVM's assembler only:
  `tests/roadmap/asm-semantics/check-a64.sh` runs every form in every spelling and compares results
  and flags with those of the decoded instruction; it does not disassemble.
- Derived from: implied by ASM-07.
- Sources: [research/A02.md](research/A02.md), `Air2Lean/AsmBackends.lean`,
  `tests/roadmap/asm-semantics/test_assembler.py`, `docs/upstream/x86_64-stage2-asm-pin-width.md`,
  `docs/upstream/x86_64-stage2-asm-shared-register.md`.

<a id="asm-09"></a>
### ASM-09 — The running CPU has the asm features that the profile lacks

- Kind: environment.
- Statement: One table (`Air2Lean/AsmFeatures.lean`) names, for every inline-asm instruction
  of every target with asm (x86_64, aarch64), the CPU features it needs beyond the target's
  base ISA (`lzcnt`, `popcnt`, `rdrnd`, `bmi`, `bmi2`, `crc32`, `cx16`, `sahf`, ...; aarch64
  `crc`), under the names of `profile.features`. The profile's features are those of the CPU
  the compiler targeted (the exporter writes `target.cpu.features`). The translator rejects
  an asm block, allowlisted or declared by a device contract, that has an instruction with a
  feature the profile does not list (`checkAsmCpuFeatures`; `lzcnt` without LZCNT executes as
  `bsr`, so `lzcnt(1)` would be 0, not 63), and one with an instruction that is not in the
  table. `--assume-asm-cpu-features <f,...>` admits the named features and no others: it
  states that the CPU that runs the program has them, although the profile's CPU does not
  list them. The header records the admission `asm-cpu-features` and the features
  (`asm_cpu_features`). The table itself is trusted: the features of the x86-64 base (CMOV,
  SSE2, TSC, ...; psABI level x86-64-v1) are not requirements, and
  `tests/roadmap/asm-semantics/feature_table.py` compares the rest with the Zig compiler's
  encoding tables.
- Derived from: a reached generated module whose header records the admission `asm-cpu-features`
  (`assurance/premises.json` `admissions`).
- Sources: [volatile-effects.md](volatile-effects.md#cpu-features), `Air2Lean/AsmFeatures.lean`,
  `Air2Lean/AsmAllowlist.lean`, [research/A02.md](research/A02.md).

## Core runtime semantics

<a id="sem-01"></a>
### SEM-01 — Zig value and safety semantics

- Kind: meaning.
- Statement: `Zig.Result` is `Option (Except Zig.Error α)`. Safety-checked illegal behavior
  is a `Zig.Error` (`.illegal`, `.unspecified`, panics) rather than undefined behavior.
  Zig error unions are ordinary values. Integer, bit, vector, packed and union operations
  follow `ZigLean/Basic.lean` and its companions.
- Derived from: `ZigLean.Basic`, `ZigLean.Bit`, `ZigLean.Permutation`, `ZigLean.Packed`, `ZigLean.PackedRepr`, `ZigLean.Union`, `ZigLean.Vec`, `ZigLean.Lemmas`; implied by TRU-02, SEM-02 and SEM-03.
- Sources: [generated-code.md](generated-code.md), [docs/generated-code.md §Panics](generated-code.md#panics).

<a id="sem-02"></a>
### SEM-02 — Byte-level block memory model

- Kind: environment.
- Statement: Memory is a CompCert-style list of blocks of bytes with kinds (stack, heap,
  global, `const` global, OS mapping). Layout comes from `Zig.Enc` instances checked against the
  profile. A `const` global is read-only static storage: a write to it (`Mem.accessW`) and a
  `free` of it (`Zig.free`) are `.illegal`, so its bytes never change while it is live.
  Out-of-bounds, misaligned or dead accesses are `.illegal`, and so is forming a derived pointer
  outside `[0, size]` of its block (`ptrProject`, `getelementptr inbounds`), an access below an
  OS mapping's first live offset (`BlockKind.mapped lo`), and two overlapping accesses of one
  call, one a write, through pointers with different `noalias` roots (`Zig.naMark`, LLVM's
  `noalias`). The blocks and, with `--device-contract`, the declared register window (DEV-01)
  are the only allocated objects: no object lies at address zero or at another address no block
  covers (a `@ptrFromInt` address, memory-mapped I/O outside the declared window), so a nonzero
  offset or a `@fieldParentPtr` from such an address is `.illegal`. Undefined bytes are explicit.
  `@returnAddress()` and an `undefined` pointer
  operand read the explicit oracle `Mem.arbitrary`, so a
  theorem over every initial memory covers every value sequence.
- Derived from: `ZigLean.Mem.Basic`, `ZigLean.Env.Host`, `ZigLean.Mem.Enc`, `ZigLean.Mem.Lemmas`, `ZigLean.Mem.Null`, `ZigLean.Mem.NullLemmas`, `ZigLean.Mem.Noalias`, `ZigLean.Sep.*`; implied by THR-01.
- Sources: [generated-code.md](generated-code.md#memory), [null-pointers.md](null-pointers.md).

<a id="sem-03"></a>
### SEM-03 — Loops and triples are partial correctness

- Kind: meaning.
- Statement: `Zig.loop` is a `partial_fixpoint`. Divergence is `none`. `Triple` and loop
  rules constrain only completed results, so a diverging program satisfies them. Finite
  loops do not reduce in the kernel, so loop clients use runtime assertions,
  invariant-based proofs, or a concrete scheduler run whose loops are unfolded by their
  defining equation (`Zig.loop.eq_1`) before the kernel computes it.
- Derived from: `ZigLean.Loop`, `ZigLean.Sep.*`; tokens `loop*`.
- Sources: [generated-code.md](generated-code.md#loops), [proofs.md](proofs.md).

<a id="sem-04"></a>
### SEM-04 — Total-correctness statements

- Kind: meaning.
- Statement: `FTotalTriple` and `Conc.Total` theorems require an actual successful result
  for every satisfying state (or every oracle and sufficiently large fuel). They are stronger
  than SEM-03 and only cover their stated finite clients. An `FTotalTriple` that holds `B`
  credits additionally bounds the steps (`Zig.tick`) of the run by `B`
  (`FTotalTriple.ticks_le`, `ZigLean/Sep/Core/Cost.lean`); `ReturnsWithin B` bounds the scheduler
  budget uniformly in the oracle. `EventuallyReturnsUnder Fair` covers only the oracles that
  satisfy its stated premise and is not an unconditional total result. `Proto.returnsWithin`
  (a protocol that counts turns, `Proto.cost`, and in which no thread is due) bounds every schedule's
  turns by the turn cost at the start, uniformly in the oracle and without a fairness premise.
  `Proto.returnsFair` covers the weakly fair oracles only (SCH-01), with a bound that depends on the
  oracle. The result of both is `main`'s value or a stack overflow (STK-01).
- Derived from: `ZigLean.Sep.Core.Logic`, `ZigLean.Sep.Core.Loop`, `ZigLean.Sep.Core.Cost`, `ZigLean.Conc.Total`, `ZigLean.Conc.Returns`.
- Sources: `ZigLean/Sep/Core/Logic.lean`, [progress-hints.md](progress-hints.md).

<a id="sem-05"></a>
### SEM-05 — Model step and allocation counts are not time or memory measurements

- Kind: meaning.
- Statement: `Mem.allocs` and `Mem.ticks` are counts in the model. They count allocation
  requests and `Zig.tick` steps (one per loop-body run and recursive entry; credits,
  [sep-full-state.md](sep-full-state.md#step-ticks)) of successful runs.
  A count does not measure CPU time, instruction count, cache behavior or native allocator
  memory use. Relating one to those needs a separate calibration argument.
- Derived from: `ZigLean.Sep.Core.MemAuth`, `ZigLean.Sep.Core.Tick`, `ZigLean.Sep.Core.Cost`.
- Sources: [proof-tools.md](proof-tools.md#model-cost-step-counts-p06), `ZigLean/Sep/Core/Cost.lean`.

<a id="sem-06"></a>
### SEM-06 — Canonical AIR fragment semantics

- Kind: meaning.
- Statement: `Air2Lean.Sem` (`Air2Lean/Sem.lean`) is the meaning of a canonical AIR function in
  its fragment (integer arithmetic and safety checks, blocks, branches, switches, loops, stack
  locals, loads, stores, field pointers and comparisons through plain pointers, pointer
  arithmetic, slices of a function that uses memory, optionals and error unions as values,
  `try`, direct calls): an interpreter over the
  decoded `Air2Lean.Func`, with a typed SSA environment, over ZigLean's primitive operations and
  `Zig.MemM`, or `Zig.ConcM` for a concurrent function (`Program.concFuncs`), where an atomic op is
  ZigLean's, with `run` the least fixpoint over direct calls (`runConc` for concurrent functions). Out-of-fragment and ill-typed
  steps are `⊥`. An `alloc` whose address is never taken (every use is the pointer of a `load`,
  `store` or `ret_load`, debug information, or a `struct_field_ptr` to a field of a struct that is not
  `packed`, or of a tuple, between plain or nullable pointer types, whose alignment is at most the base
  pointer's and divides the field's offset, and whose own uses are again only these; `Sem.regAlloc`, decided on the AIR alone)
  is a cell of the frame, not a memory block (a register local, as Clight's temporaries); such a field
  pointer names a part of the cell. An `alloc` that is a
  read-only copy of an instruction's value (`Sem.copyAlloc`, decided on the AIR alone: one `store`
  in the whole body, of an instruction's value; every other use a cast to a const plain pointer
  (`Func.plainPtr`: neither `volatile` nor a bit-pointer) to the same pointee, of at most the
  `alloc`'s alignment, or debug information; every use of such a cast the pointer of a
  `load`, debug information, or a `struct_field_ptr` as above whose own uses are again only these) is
  that value, and such a field pointer names that field of it, not a memory block (`Value.ref`). This is faithful
  because such a local's address is unobservable, and theorems hold for every placement `σ`
  (SEM-07): every native address assignment of the remaining blocks is the one of some `σ`. Every other
  `alloc` has one stack block for the whole call: the function allocates its blocks at entry, in the
  order of the `alloc`s in the body (nested bodies included; `Sem.slotsOf`), and frees them at its
  `ret`, as native code reserves a frame in one step. In a build with error return tracing, the
  decoded function has the hidden trace parameter as its last parameter, and the current trace, which
  a backend keeps in a register, as a constant local that `err_return_trace`,
  `save_err_return_trace_index` and a call that passes the trace read (`Raw.errTraces`, by the table of
  [air-json.md](air-json.md#error-return-trace)). An AIR certificate (`Proofs/<Ex>/AirCert.lean`)
  relates the generated definition to this meaning, so `Check.lean` and `Emit.lean` are not
  trusted for a certified function; it does not relate the meaning to Zig, the exporter or
  canonicalization (TRU-02). The plan to shrink this premise (raw-AIR certificates, executable
  conformance tests of `Sem`) is in air-semantics.md §How SEM-06 shrinks. `Sem.Ctx.view` is a
  certificate device that `execFunc` leaves empty; the relation of a viewed run to `execFunc` is
  proved (`SemView.execFunc_view`, with calls `execFunc_viewCalls`), under the theorem's
  hypothesis `Mem.ClockWf` on the start memory.
- Derived from: `Air2Lean.Sem`.
- Sources: [air-semantics.md](air-semantics.md).

<a id="sem-07"></a>
### SEM-07 — Block addresses are the environment's placement

- Kind: environment.
- Statement: The address of every block (global, stack, heap, allocator) is chosen by the
  placement oracle `Mem.place`, an arbitrary function of the block id. The model takes a
  proposal only if it satisfies what Zig guarantees (`Mem.placeOk`): nonzero, a multiple of the
  block's declared alignment, ending inside the user address space (`Placement.addrLimit`), and
  disjoint from every live block of nonzero size; adjacency, any order and reuse of a dead
  block's address are allowed. Otherwise the block goes after every block (`Mem.top`).
  One exception: a read-only global (a `const`, an unnamed constant, a function) may lie on other
  read-only globals where the bytes of both may agree (`Mem.sharedPlace?`, `Byte.mayAgree`), because
  Zig does not say that two constants are two objects and LLVM merges them, also a constant with a part of
  another. So nothing is claimed of two constants: neither that their addresses differ nor that they are
  equal, unless they are one value of one Zig type, which the compiler keeps once (`Func.constKey?`: one
  block; none is shared at size zero). A writable global, a stack, heap or mapped block is disjoint from
  every other block, read-only ones too. The
  address space ends at `Placement.addrLimit`, at most `2^63` for every placement (every modelled
  64-bit target has its user space in the lower half; `2^47` by default): no block of any kind
  is placed above it (O-H). An allocation that has no room below it fails as for an exhausted
  address space: `rawAlloc` returns null (out of memory), `mmap`/`mremap` fail with `ENOMEM`
  (OSM-01), and `alloc` (a stack block, a thread-local instance or a runtime cell) throws
  `.stackOverflow` (STK-01: partial-correctness statements read it as non-termination; a
  total-correctness statement shows room, as STK-01 describes). A proposal
  inside a thread's stack reserve is not taken, and the fallback lies past every reserve (MM-18,
  STK-02). The
  full-state invariant `Mem.FSeq` holds only memories whose live blocks end below `2^63`
  (`Mem.LiveBounded`). A global at program start that the placement does not place and that has
  no room after `Mem.top` goes to the first fit (`Mem.globalPlace`, `Mem.firstFit`), so the
  memory at program start has that layout under every placement whenever the globals fit
  (`Mem.ofGlobals_liveBounded`, `Mem.GlobalsFit`); the translator rejects programs with more than
  `2^20` globals or `2^40` bytes of them (`GLOBALS_TOO_LARGE`). A generated program-start memory is `mem0 σ`
  and its theorems hold for every `σ`; the fixed layout `Placement.fresh` is used only to run
  programs. Pointer `==` compares addresses for every pointer kind. The declared alignment is
  the `alloc`'s pointer alignment for a stack block, and for a global its type's ABI alignment
  capped by the largest alignment of a pointer constant into it at an offset that alignment
  divides (the export does not record a global's own `align(N)`). Zero-size objects are not separated from other blocks. In-place
  growth (of a page mapping, OSM-01) needs only that the grown range is clear of other live
  blocks (`Mem.mappingRoom`).
- Derived from: `ZigLean.Mem.Basic`; implied by SEM-02.
- Sources: [address-placement.md](address-placement.md),
  `tests/roadmap/architecture-audit/memory-model`; for constants
  [the note](architecture-audit/2027-01-01-constant-addresses.md) and its native results,
  `tests/roadmap/constant-addresses`.

<a id="stk-01"></a>
### STK-01 — The native stack holds every call chain

- Kind: environment.
- Statement: A statement about a function that recursion reaches (a `partial_fixpoint`
  definition, or a call of `Zig.enterFrame`) assumes that the native stack does not overflow
  on the runs it covers. The generated `mem0` gives no thread a stack budget (`Mem.stacks`
  empty); then the statement assumes this for every call chain. With a budget `S` of thread `t`
  (`Mem.withStack`, MM-18) it assumes only that the native stack of `t` holds every call chain
  whose model charge stays within `S`: a stack block charges `size + align`
  (`Zig.stackCharge`), the frame of a recursive function that uses memory `Zig.frameBase`, and
  the charges are popped LIFO; the model throws `.stackOverflow` at the charge that passes `S`.
  The charge is not a bound on the native frame (spills, saved registers, inlining), and pure
  recursive functions (`Zig.Result`) charge nothing. Native ReleaseSafe code that overflows its
  stack dies on a signal, which no model outcome without a budget reflects (MM-5, MM-18,
  [architecture-audit/memory-model.md](architecture-audit/memory-model.md)). The same outcome
  covers address-space exhaustion of a block without an allocator of a thread without a budget:
  an `alloc` (stack local, thread-local instance, runtime cell) without room below
  `Placement.addrLimit` throws `.stackOverflow` (O-H, SEM-07). Every partial-correctness
  statement (`FTriple`, `FTTriple`, `CTriple`, and the strict concurrent `run_safe`,
  which excludes every other error) reads `.stackOverflow` as it reads a run that does not
  terminate; a total-correctness statement excludes it, so one that allocates shows room
  (under a budget the stack-depth token of
  `docs/sep-full-state.md` §Stack depth, `sp t S D`, from `FTotalTriple.run_init_stack`; without
  a budget, which has no room resource, the start-memory run premise of `FTriple.run_init_ok`).
  Regressions: `tests/roadmap/memory-hardening/NoRoom.lean`,
  `tests/roadmap/memory-hardening/Stack.lean`, `tests/roadmap/stack-region`,
  `tests/roadmap/outcome-accounting`.
- Derived from: tokens `partial_fixpoint`, `enterFrame`, `alloc`, `allocStack`, `stackOverflow`.
- Sources: `ZigLean/Mem/Basic.lean`, [generated-code.md](generated-code.md#memory),
  `tests/roadmap/memory-hardening/README.md`.

<a id="stk-02"></a>
### STK-02 — Stack reserves lie in address space the native run never maps

- Kind: environment.
- Statement: A thread with a stack budget `S` owns a reserve `[base, base + S)` (MM-18,
  `Mem.withStack`, `Placement.reserve`) that every other block of the model avoids; its stack
  blocks that the placement does not place go there. The premise: every live thread's reserve
  can be placed in address space that the native run does not map while the thread lives, so
  the placement that proposes every native address and puts each reserve there reproduces the
  native layout. It needs `S ≤ 2^40` and budgets of the live threads that sum to well below the
  address space the native run leaves unmapped (e.g. 64 threads of 1 GiB in a `2^47` space).
- Derived from: token `withStack` (a memory without a budget has no reserve).
- Sources: `ZigLean/Mem/Basic.lean`, [architecture-audit/memory-model.md](architecture-audit/memory-model.md)
  §MM-18, `tests/roadmap/stack-region`.

## External models

<a id="ext-01"></a>
### EXT-01 — User external model contracts

- Kind: environment.
- Statement: A registered external call runs a project-supplied `Zig.MemM` model with a typed
  `Zig.External.Contract` (termination, errors, effects, optional parameter footprint via
  `Contract.Respects`). A `proved` entry is a theorem obligation, and it is reported as verified
  only when `scripts/external-contracts.py --check` shows standard axioms alone.
  Correspondence to the real foreign function is not claimed.
- Derived from: `ZigLean.External`.
- Sources: [external-models.md](external-models.md).

<a id="ext-02"></a>
### EXT-02 — Assumed contracts and project axioms

- Kind: trusted.
- Statement: A `trust: "assumed"` binding emits a named axiom for its obligation and is listed
  under `assumptions` by `scripts/external-contracts.py`. The assurance audit accepts that
  generated evidence axiom only as this premise (`assurance/policy.json`
  `generated_declarations`: declared by a generated module whose model record has the assumed
  binding). Any other project `axiom` reached is a trusted premise and also fails the assurance
  gate unless it is allowlisted. The shipped policy allowlists none.
- Derived from: a reached source `axiom` declaration; a non-standard axiom in the compiled report.
- Sources: [external-models.md](external-models.md), [assumptions-audit.md](assumptions-audit.md).

<a id="ext-03"></a>
### EXT-03 — Extern functions at their linker identity

- Kind: environment.
- Statement: A call to an extern function (`extern fn`, a libc or OS primitive) is bound by its
  linker symbol and declared library only. Bound to a registry model, the model's contract is
  assumed to describe the real symbol that the target's linker resolves (an OS or libc
  primitive, for example `mmap` or `abs`); each such binding names this or a more specific
  premise. Bound to a function of the translated program that defines the symbol with strong
  linkage (an `export fn`, or an `@export` record of the compilation's export table), the
  program is assumed to be linked as one image in which that definition is the symbol's
  strong definition. A weak definition binds only under [EXT-07](#ext-07). Variadic and
  `noreturn` externs, and a symbol with several definitions in the program, are outside the
  subset. The call is then a direct call of the definition, so the declared parameter and
  result types must be the definition's: a declaration that only agrees with it at the C ABI
  (`[*c]const u8` for a `[*:0]const c_char` parameter) is rejected.
- Derived from: a `--model-registry` entry with an `extern` object; an `externs` entry bound by
  `Air2Lean/Check.lean` `resolveExterns`.
- Sources: [air-json.md](air-json.md#extern-calls), [external-models.md](external-models.md#extern-functions).

<a id="ext-04"></a>
### EXT-04 — Registry models in concurrent programs

- Kind: trusted.
- Statement: In a program with sync operations, a registry model call (direct, or through a
  function pointer such as an asynchronous callback run by a spawned thread) is one scheduler
  step. Its memory accesses lie in the blocks of its declared footprint parameters, which the
  generated call claims first (`Zig.External.claim`: one recorded whole-block access, read or
  write), so an unsynchronized conflicting access of another thread is a race (`.illegal`). A claim
  of a dead block, or of another thread's `errno` cell, is `.illegal`: a free and a libc call's
  change of `errno` record nothing that it could race with. A
  `const` global is never written: a write claim of one is `.illegal`, and a read claim records
  nothing (it races with nothing, MM-20). A binding without a footprint is rejected in a
  concurrent program.
  A binding may declare `"footprint": "recorded"` instead. Its evidence then also proves
  `Zig.External.Contract.Recorded implementation`: for every call that ends with a value,
  - each entry that the call adds to the access log is a plain read or write, never an atomic
    access, by the calling thread, of bytes that `Zig.Mem.access` lets it access (a write not of a
    `const` global), and it passed the race check, with a clock that no other thread knows yet;
  - every byte that the call changes lies in an added write entry, and nothing else in the memory
    changes (no `const` global, and no block's liveness, kind, size or address) but the environment,
    the thread's own component of its clock, which moves on, and that the thread may leave the SC
    order;
  - the result, the added entries, the clocks and the environment after the call and the changed bytes
    are the same from every memory that agrees on the bytes of the added entries, on every `const`
    global, on the environment, and on what `Zig.Mem.access` and the race check read without an entry:
    every block's liveness, kind, size and address, the calling thread, and the threads with their
    clocks and the access log. A read of a `const` global adds no entry, since no step writes one: it
    cannot race and gives the same bytes at every time;
  - a call that depends on the environment or changes it leaves the SC order (ORD-07).

  For a call that ends with an error other than `.illegal`, or that does not end, there are entries as
  in the first item such that the call ends in the same way from every memory that agrees, as in the
  third item, on their bytes: also such a call depends on no byte without a race check. What it
  changed before its end is not in the model. A call that ends with `.illegal` reports undefined
  behaviour and needs no more evidence.

  The generated call claims nothing (`Zig.External.recorded`), since the model's own entries are
  checked against concurrent access. A model whose native counterpart may touch more bytes than one
  run does records the larger range.
- Derived from: tokens `External.claim` and `External.recorded`; implies EXT-01 and THR-01.
- Sources: [external-models.md](external-models.md#callback-contracts-e02),
  `tests/roadmap/callbacks/Callbacks/AsyncProofs.lean`.

<a id="ext-05"></a>
### EXT-05 — Environment implementations of open interfaces

- Kind: environment.
- Statement: For an interface that the model registry declares open (`interfaces`), a call
  through a pointer of one of its function types that is no function of the program runs the
  environment's implementation at that pointer (`Ext.call<i>`, the same one for the whole run),
  and that implementation meets the interface contract that the theorem assumes for it (for
  `std.mem.Allocator`, `CAllocSpec` of the vtable's entries). An implementation in the program
  is never covered by this premise: the dispatch runs its translated code. The pointers a
  theorem names in its contract hypothesis are the environment's functions, not addresses
  inside the program's blocks.
- Derived from: tokens `extCall` (the open arm of a generated call, `Zig.extCall`).
- Sources: [interfaces.md](interfaces.md), `Air2Lean/Emit.lean` (`emitExt`),
  `tests/roadmap/interfaces`.

<a id="ext-06"></a>
### EXT-06 — External static storage is not written during the run

- Kind: environment.
- Statement: The storage of an `extern` global that the program does not define (a field of the
  generated `ExternInit`), and every external storage block that such a global's initial value
  points into (`Zig.ExternBlock`), is written by no code outside the program while the program
  runs: no other object's code, C thread, signal handler or device changes it. Its contents are
  the initial value `ext` until the program itself writes a writable one. A read-only one (a
  `const` extern, an `ExternBlock` that is not `writable`) is a `const` global of the model, whose
  reads record no access (MM-20), so a concurrent external write to it would be a race that the
  model does not see; this premise excludes it.
- Derived from: tokens `ExternInit` (the generated structure of external initial values) and
  `ExternBlock`.
- Sources: [generated-code.md](generated-code.md) (§Globals),
  [architecture-audit/memory-model.md](architecture-audit/memory-model.md) (MM-20),
  [architecture-audit/structure-2026-10-13.md](architecture-audit/structure-2026-10-13.md) (#7),
  `tests/roadmap/global-init`.

<a id="ext-07"></a>
### EXT-07 — A weak definition is the symbol's definition in the image

- Kind: environment.
- Statement: An extern call bound to a function of the translated program that defines the
  symbol with weak linkage (`@export(&f, .{ .name = …, .linkage = .weak })`: every symbol of
  Zig's `lib/c.zig` and `compiler_rt`) runs that function: the linked image contains no other
  definition of the symbol. A static linker replaces a weak definition by a strong one from any
  other object or archive member it links, and a dynamic linker may interpose one; the model
  would then run code that the image does not. The translated program itself holds exactly one
  definition (two, weak or strong, are rejected as `CALLEE_AMBIGUOUS`), so the premise is about
  what is linked from outside it: other objects, C sources, archives and shared libraries. The
  translator binds a weak definition only with `--assume-weak-exports`, and the header records
  the admission `weak-exports`.
- Derived from: a reached generated module whose header records the admission `weak-exports`
  (`assurance/premises.json` `admissions`).
- Sources: [air-json.md](air-json.md#export-table), [c-frontend.md](c-frontend.md#libc-boundary),
  `Air2Lean/Check.lean` (`resolveExternsCollect`), `tests/roadmap/extern-calls`.

## Hand-written std models (transitional)

Each premise of this family stands for one hand-written model of std code: rows of
`Air2Lean/StdModels.lean` (their `premise` field) or the timed emitter's selection
(`Air2Lean/TimedCheck.lean`). The model replaces a call of std code by a Lean definition that was
written from a reading of the std source, not translated from it and not proved against it. The
premise is that the reviewed std source (the row's `StdReview` hashes), with the implementation
behind its interface, stays within the model's outcomes. Every STD premise is implied by the
semantic premise that describes its model, so every theorem that reaches the model lists it.
The family only shrinks: each premise is deleted together with its rows once the std code is
translated down to the OS primitives and its clients are proved against a generic contract.
[std-models.md](std-models.md#retiring-the-hand-models) has the replacement path and the
deletion plan of each. No new hand model of std code is added (CLAUDE.md, Trusted base).

<a id="std-02"></a>
### STD-02 — Hand model of `Thread.spawn` and `Thread.join`

- Kind: trusted.
- Statement: `Thread.spawn` and `Thread.join` are the scheduler ops of THR-02 (`spawnC`,
  `spawnWithPolicyC`, `joinC`) and the type `Thread` is `Zig.ThreadId`, instead of
  `lib/std/Thread.zig` over `clone`/`pthread_create` and the join futex.
- Derived from: implied by THR-02.
- Sources: [std-models.md](std-models.md#retiring-the-hand-models), `Air2Lean/StdModels.lean`,
  `ZigLean/Conc/Call.lean`.

<a id="std-03"></a>
### STD-03 — Hand model of `Thread.detach`

- Kind: trusted.
- Statement: `Thread.detach` (0.17.1, 0.16.0; 0.15.2 and 0.14.1 only where std uses pthreads:
  macOS, or Linux with libc linked) is `Zig.detachC` (THR-10) instead of `lib/std/Thread.zig`'s
  `detach` over the completion word, `pthread_detach` and the detached thread's exit. On 0.15.2
  and 0.14.1 for Linux without libc it is rejected: the kernel writes into the exited thread's
  unmapped block ([audit note](architecture-audit/2026-12-24-detach-clear-tid.md)).
- Derived from: implied by THR-10.
- Sources: [std-models.md](std-models.md#retiring-the-hand-models), `Air2Lean/StdModels.lean`,
  `ZigLean/Conc/Detach.lean`.

<a id="std-05"></a>
### STD-05 — Hand model of the std futex interface

- Kind: trusted.
- Statement: `Io.futexWait`, `Io.futexWaitUncancelable`, `Io.futexWake` (0.16.0, 0.17.1) are
  the futex ops of THR-05 instead of the `Io` implementation behind the vtable (`Io.Threaded`)
  over the OS futex (OSF-01/02). `Thread.Futex.wake` and `Thread.Futex.wait` (0.14.1, 0.15.2)
  are translated std code over the OS rows (OSF-02, OSF-01; audit S6 finding 4, slices D2 and
  D3).
- Derived from: implied by THR-05.
- Sources: [std-models.md](std-models.md#retiring-the-hand-models), `Air2Lean/StdModels.lean`,
  `ZigLean/Conc/Call.lean`.

<a id="std-08"></a>
### STD-08 — Hand model of `Io.Group`

- Kind: trusted.
- Statement: `Io.Group.async`, `concurrent`, `await` and `cancel` (0.16.0, 0.17.1) are the
  group ops of THR-04 (`groupAsyncWithPolicyC`, `groupAsyncC`, `groupDeferC`,
  `groupConcurrentC`, `groupAwaitC`, `groupCancelC`) and the type `Io` is `Zig.Io`, instead of
  `lib/std/Io.zig` and the `Io` implementation behind its vtable (`Io.Threaded`).
- Derived from: implied by THR-04.
- Sources: [std-models.md](std-models.md#retiring-the-hand-models), `Air2Lean/StdModels.lean`,
  `ZigLean/Conc/Call.lean`.

<a id="std-09"></a>
### STD-09 — Hand model of `Io.async` and `Io.Future`

- Kind: trusted.
- Statement: `Io.async`, `Io.Future(T).await`, `Io.Future(T).cancel` and `Io.checkCancel`
  (0.16.0, 0.17.1) are the future ops of THR-11 (`asyncWithPolicyC`, `asyncC`, `awaitC`, `cancelC`,
  `checkCancelC`) and `Io.Future(T)` is a runtime record of the model, instead of
  `lib/std/Io.zig` and `Io.Threaded`.
- Derived from: implied by THR-11.
- Sources: [std-models.md](std-models.md#retiring-the-hand-models), `Air2Lean/StdModels.lean`,
  `ZigLean/Conc/Future.lean`.

<a id="std-10"></a>
### STD-10 — Hand model of `Io.Clock.now` and `Io.futexWaitTimeout` in the timed emitter

- Kind: trusted.
- Statement: in the opt-in timed emitter (TMR-02), `Io.Clock.now` and `Io.futexWaitTimeout`
  (0.16.0) are `Zig.TimedBody.observeClock` and `Zig.TimedBody.waitTimeout`, and the `Io` time
  types are the source-shaped mirrors of `ZigLean/Time.lean`, instead of `lib/std/Io.zig` and
  `Io.Threaded` over the clock (OSK-01) and the timed futex (OSF-01).
- Derived from: implied by TMR-02.
- Sources: [std-models.md](std-models.md#retiring-the-hand-models), `Air2Lean/TimedCheck.lean`,
  `Air2Lean/TimedEmit.lean`.

## OS page mapping

<a id="osm-01"></a>
### OSM-01 — Trusted `posix.mmap`/`munmap`/`mremap` model

- Kind: trusted.
- Statement: A call of `std.posix.mmap`, `munmap` or
  `mremap` (Zig 0.14.1, 0.15.2, 0.16.0 or 0.17.1, x86_64-linux or aarch64-macos) is a call
  of `Zig.Os.mmap`, `munmap` or `mremap`. The `mmap` protection mask uses the same 32 bits
  in all four versions, as a `u32` before 0.16.0 and a packed `PROT` thereafter.
  Everything above that boundary, `std.heap.PageAllocator` and the `mem.Allocator`
  wrappers included, is translated from its AIR; the syscall and libc layer below it is not.
  The kernel's anonymous page mappings behave as `ZigLean/Os/Mmap.lean` says
  ([os-mmap.md](os-mmap.md)). `mmap` with any hint, `PROT.READ|WRITE`,
  `MAP.PRIVATE|ANONYMOUS`, `fd = -1`, offset 0 and `length > 0` either returns
  `error.OutOfMemory` (the failure decision is the allocator's `Mem.allocDenied`, one attempt
  index for every request) with no change to any mapping or byte that the program can access but
  the calling thread's `errno`, or a new block of kind `.mapped 0` of
  exactly `length` zero bytes at the placement's page-aligned address for its pages (SEM-07). A
  mapping that would end above the target's user address space (`Os.Target.addrLimit`: `2^47`
  on x86_64-linux, at least `TASK_SIZE_MAX`; `MACH_VM_MAX_ADDRESS = 0x7FFFFE000000` on
  aarch64-macos) fails with `error.OutOfMemory`, as the kernel's does; assumed: no call passes a
  hint above `TASK_SIZE_MAX = 2^47 - 4096` (5-level-paging Linux maps above `2^47` for one,
  a hint of `2^47` included). The
  kernel fails such a mapping only with `ENOMEM` (no other `MMapError` member). Other argument
  combinations are outside the model (`.unspecified`); `length = 0` is `.illegal`. `munmap` of
  the whole live range of one mapping ends it, of a page-aligned prefix moves its first live
  offset, of a page tail shrinks it; any other range (middle, past the mapping, not a live
  mapping: a double `munmap`) is `.illegal`, stricter than the kernel. `mremap` (Linux only)
  of a whole live mapping with flags 0 or `MAYMOVE`, no new address and `new_len > 0` shrinks
  in place, or grows (an allocation attempt) in place when the grown pages end at or below
  `addrLimit` and are clear of every other live block, by a move to a new mapping at the placement's address
  under `MAYMOVE` (oracle `mremapMoves`, or no room) whose pages end at or below `addrLimit`,
  or fails with `error.OutOfMemory`;
  grown bytes up to the old page end are undefined, the rest zero, and a growth in place
  forgets the recorded accesses to the grown offsets (`Mem.forgetFrom`: they are new pages, so
  an access from before an earlier unmap of them races with nothing); `munmap` and a shrink
  retire the atomic locations over the removed bytes (`Mem.retire`: new pages carry no atomic
  message from before). Page size: 4 KiB
  (`linux`), 16 KiB (`macos`), fixed per target (`Os.Target.pageSize`). An address can be
  reused after `munmap` (the placement oracle).
  A `mremap` whose new length ends on the last page of the address space or above it
  (`addrLimit ≤ alignUp new_len`) may also fail with `error.InvalidSyscallParameters` (oracle
  `OsPolicy.mremapInvalid`): Linux 6.17 and later return `EINVAL` for a page-rounded length above
  `TASK_SIZE`, earlier versions `ENOMEM` without `MREMAP_FIXED`.
  **`errno`.** With libc, a call that fails stores its code (`ENOMEM`, `EINVAL`) in the calling
  thread's `errno`. The model gives the cell (OSK-02) an arbitrary value after every `mmap` and
  `mremap`, successful or not, so it claims nothing about `errno` after them. `munmap` of a range
  that the model accepts succeeds and leaves `errno` as it was. No call changes another thread's
  `errno`.
- Derived from: `ZigLean.Os.Mmap`, `ZigLean.Os.MmapRun`, `ZigLean.Sep.Os.Mmap`; tokens `Zig.Os`;
  implies SEM-02.
- Sources: [os-mmap.md](os-mmap.md), [allocator-model.md](allocator-model.md),
  `ZigLean/Os/Mmap.lean`, `tests/roadmap/os-mmap/Check.lean`, the four reviewed
  `lib/std/posix.zig` sources (SHA-256 pins in `Air2Lean/StdModels.lean`, `posixZig`),
  [source comparison](std-models.md#zig-0171-audit), `lib/std/heap/PageAllocator.zig`. For
  `errno` and `EINVAL`: musl `src/mman/mmap.c`, `mremap.c`, `src/internal/syscall_ret.c` (in
  Zig 0.17.1's `lib/libc/musl`), xnu's `__mmap` wrapper (`cerror`), Linux `mm/mremap.c`
  (`check_mremap_params`, v6.17).

## OS thread primitives

These rows are the trusted base of the translated `std.Thread`/`std.Io` plan
(`docs/thread-io-translation.md` on `codex/spike-thread-io`): only the named `os.linux.*` wrapper
or the `extern "c"` symbol is modelled; everything above it is to be translated. Each model is a
`ZigLean/Os/` definition over the scheduler and memory of THR-01 and ORD-01. It takes the
explicit environment `Os.Env` (CPU mask, spawn policy, thread and process ids, clock oracle,
malloc slack), and a theorem states `Env.Valid` and whatever else it assumes of it (user
decision D2). Zig 0.16.0, x86_64-linux and aarch64-macos. Details: [os-threads.md](os-threads.md).

<a id="osf-01"></a>
### OSF-01 — Futex wait (`futex_4arg` WAIT, `__ulock_wait2`, `__ulock_wait`)

- Kind: trusted.
- Statement: For supported Linux WAIT, any supplied timespec is copied and validated before
  the futex address. Invalid timespec values return `-EINVAL`; timeout-copy access failures
  retain the model's existing conservative refusal behavior. Next the kernel checks four-byte
  numeric-address alignment before `access_ok` and key/queue lookup. An unaligned address
  returns `-EINVAL` without reading the futex word, changing its queue or spending a scheduling
  turn. This alignment validation adds no state effect after any timeout copy. Then
  `get_futex_key` (`Linux.futexKey`, shared without `FUTEX_PRIVATE`) returns `-EFAULT` for an
  address with bits 63 and 55 set (a kernel address on x86_64 and aarch64, tagged or not, and on
  mips64); s390x's `access_ok` admits such an address, so there it is refused (`.illegal`). A
  private key forms at a live writable word and at any address below a placed block's end. A
  shared key forms only at a live writable word of an anonymous block (a stack, a heap block or
  an OS mapping, `Mem.anonAt`): on a file-backed page Linux keys by inode and page offset, and a
  copy-on-write of a `MAP_PRIVATE` page changes the key. Any other address is refused
  (`.illegal`). macOS
  WAIT returns `-EINVAL` for a null or unaligned address.
  The existing comparison and sleep path follows these checks on Linux. The kernel compares
  the `u32` at the address with the expected value as one atomic read of the newest message
  of that word: an atomic-read footprint and a read-view update. It compares by value: the word
  is read, and a supplied `timespec` is read, in the target's byte order, and the error codes
  are the target's numbers (`Linux.Abi`: the byte order and the errno numbering; MIPS numbers
  `ETIMEDOUT` 145, the other targets 110). The premise covers every qualified Linux target at
  its byte order: x86_64 and aarch64 (little endian), s390x and mips64 (big endian; scope
  widened by the maintainer's decision of 2026-12-21,
  [#1295](https://github.com/riventic/air2lean/pull/1295#issuecomment-7918201403)). A bad futex-word pointer is
  `.illegal` (stricter than `EFAULT`). A different value returns at once
  (`EAGAIN` on Linux). An equal value either returns at once with `EINTR`, or with
  `ETIMEDOUT` if a timeout was given, or sleeps. An untimed sleeper waits in the queue until a
  wake or an interrupt; the scheduler reads the word again first and a changed word is a return
  with `0`. A timed sleeper stays runnable and returns `0` if a wake reached it, else
  `ETIMEDOUT`. The waiter gets no happens-before edge from the waker. After a wake, a spurious
  return or a mismatch, `__ulock_wait*` returns `--ull_nwaiters` (xnu-12377.121.6
  `sys_ulock.c:826`), or `-EFAULT` for a word that is not resident. The model leaves both to
  the oracle: one more stop, then `-EFAULT` or any non-negative `c_int`. `ENOMEM` is
  unreachable. `EDOM` at a `std.Thread.Mutex` word (the OSL-01 rows) is a recorded model
  gap ([S6, finding 4](architecture-audit/soundness-2026-10-14.md#s6-hand-rows)). The sources
  are in the `ZigLean/Os/Futex.lean` module doc.
  Other commands, flags and `val2` are outside the model
  (`.unspecified`). The translator binds `os.linux.futex_4arg`
  (0.15.2 on), `os.linux.futex_wait` (0.14.1, the same system call) and libc's `__ulock_wait2`/
  `__ulock_wait` (macOS) to it (`Air2Lean/StdModels.lean`), so
  `std.Thread.Futex.timedWait` (0.14.1, 0.15.2) is translated from its std code.
- Derived from: `ZigLean.Os.Futex`, `ZigLean.Sep.Os.OsRules`, `ZigLean.Sep.Os.OsFutex` (the
  rules of the rows in a protocol); tokens `Os.futexWait`,
  `Os.Linux.futex_4arg`, `Os.Darwin.__ulock_wait2`, `Os.Darwin.__ulock_wait`; implies THR-01,
  ORD-01.
- Sources: [os-threads.md](os-threads.md#futex), `ZigLean/Os/Futex.lean`,
  `tests/roadmap/os-threads/Check.lean`, Zig 0.16.0 `lib/std/Io/Threaded.zig`
  (`futexWaitInner`), `lib/std/Thread.zig` (`LinuxThreadImpl.join`).

<a id="osf-02"></a>
### OSF-02 — Futex wake (`futex_3arg` WAKE, `__ulock_wake`)

- Kind: trusted.
- Statement: Supported Linux WAKE checks four-byte numeric-address alignment before
  `access_ok` and key/queue lookup. An unaligned address returns `-EINVAL` without a
  futex-word access, wake selection, scheduling turn or state change. The key follows as for
  WAIT (OSF-01; no word access). macOS WAKE returns `-EINVAL` for a null address. On the
  post-validation wake path, a wake of up to `n` waiters at an address wakes an oracle-chosen subset of
  `min n k` of the `k` threads queued there, in one step, and accesses no memory. On Linux `n`
  is `val`, at least 1 for `val ≤ 0`; on macOS it is 1, or all with `WAKE_ALL`. Linux's success
  result is the number woken. macOS returns `0` after a wake of one or more; after a wake of
  nobody it returns `-ENOENT` or `0`, an oracle choice (xnu's `ulock_wake` returns `0` while the
  key's `ull` lives, until its last waiter's cleanup, which the model does not track); as one more
  oracle option it returns `-EINTR` with nobody woken (xnu's wake path never does; a conservative
  extra outcome). It gives no happens-before edge. The translator binds
  `os.linux.futex_3arg` (0.15.2 on), `os.linux.futex_wake` (0.14.1, the same system call) and
  libc's `__ulock_wake` (macOS) to it (`Air2Lean/StdModels.lean`).
  `std.Thread.Futex.wake` (0.14.1, 0.15.2) is translated and reaches it through these rows
  (audit S6 finding 4, slice D2). WAKE reads no memory, so it holds at both byte orders, on
  every qualified Linux target as OSF-01.
- Model gaps (OSF-01 and OSF-02): address validation follows Linux v6.16 `get_futex_key` and
  xnu-12377.121.6 `sys_ulock.c`. Where the native result needs mapping or address-limit
  knowledge outside the model, it is a conservative `.illegal` refusal
  ([S6](architecture-audit/soundness-2026-10-14.md#s6-os-futex-keys-validation-and-child_cleartid-soundness-fixed-for-the-os-rows)),
  never a caller assumption authorizing a zero result for a native error. The queue matches
  waiters by the key (`FutexKey`: the domain and the `usize` of the numeric address,
  `Mem.keyAt`), as `get_futex_key`; two live words of a memory with the live layout have
  different keys (`Mem.keyAt_ne`). No caller alignment or address-domain premise is added.
- Derived from: `ZigLean.Os.Futex`, `ZigLean.Sep.Os.OsRules`, `ZigLean.Sep.Os.OsFutex` (the
  rules of the rows in a protocol); tokens `Os.futexWake`,
  `Os.Linux.futex_3arg`, `Os.Darwin.__ulock_wake`; implies THR-01.
- Sources: [os-threads.md](os-threads.md#futex), `ZigLean/Os/Futex.lean`,
  `tests/roadmap/os-threads/Check.lean` (the wake count: `WAKE_ALL` wakes every waiter, the
  Linux count is at most `2^31 − 1`; audit soundness-2026-10-14 §S5).

<a id="ost-01"></a>
### OST-01 — Thread creation (`clone`, `pthread_create`)

- Kind: trusted.
- Statement: Linux `clone` with exactly std's flag set (`THREAD|DETACHED|VM|FS|FILES|
  PARENT_SETTID|CHILD_CLEARTID|SIGHAND|SYSVSEM|SETTLS`) and macOS `pthread_create` start a new
  thread that runs the call site's entry function with its argument (the translator's spawn
  target), with a happens-before edge from the parent: the scheduler's `spawn`. Under the
  run's `Zig.Env.spawn = fallible` (and `Mem.spawnLimit`) the scheduler may fail it instead with
  a declared error, which the row returns as `-ENOMEM` (`OutOfMemory`) or `-EAGAIN` on Linux,
  `EAGAIN` on macOS. The child gets fresh thread-local instances (batch7 C02); the stack and TLS
  arguments are not used. Linux writes the child's id (`Env.tid`) to `ptid` after the fork, and
  `pthread_create` writes the handle. The `pthread_attr_*` calls touch only the attribute bytes,
  which are undefined to Zig code.
- Derived from: `ZigLean.Os.Thread`, `ZigLean.Os.Env`; tokens `Os.Linux.clone`,
  `Os.Darwin.pthread_create`, `Os.Darwin.pthread_attr_*`; implies THR-01, THR-03.
- Sources: [os-threads.md](os-threads.md#threads), `ZigLean/Os/Thread.lean`, Zig 0.16.0
  `lib/std/Thread.zig` (`LinuxThreadImpl.spawn`, `PosixThreadImpl.spawn`).

<a id="ost-02"></a>
### OST-02 — Thread exit, join and detach

- Kind: trusted.
- Statement: When a `clone` thread's entry function returns, the kernel's `CHILD_CLEARTID` is
  one step: a release store of `0` to the `i32` at `ctid`, a shared-domain wake of at most one
  waiter on that tid address, and the end of the thread's join obligation. Then the thread
  ends. Std's translated Linux join gets its edge from that store. macOS
  `pthread_join(h, null)` waits for the end of `h` and gets the
  edge from it; `pthread_detach` releases the obligation. A join or detach of a
  consumed handle, or by a thread that the spawn did not happen before, is `.illegal` (THR-02).
  A detached Linux thread's `freeAndExit` is outside the model.
- Model gap: `Os.Linux.cloneExit` wakes at most one waiter at `ctid` (the oracle's choice; the
  regression `cleartid_wakes_one` of
  [S6](architecture-audit/soundness-2026-10-14.md#s6-os-futex-keys-validation-and-child_cleartid-soundness-fixed-for-the-os-rows)).
  Its wake matches waiters by the shared-domain key of `ctid`'s numeric address (`FutexKey`).
- Derived from: `ZigLean.Os.Thread`, `ZigLean.Sep.Os.OsRules`; tokens `Os.Linux.cloneThread`,
  `Os.Linux.cloneExit`, `Os.Darwin.pthread_join`, `Os.Darwin.pthread_detach`; implies THR-01.
- Sources: [os-threads.md](os-threads.md#threads), `ZigLean/Os/Thread.lean`, Linux v6.16
  [`mm_release`](https://github.com/torvalds/linux/blob/038d61fd642278bab63ee8ef722c50d10ab01e8f/kernel/fork.c#L1418-L1428),
  [maintainer decision](https://github.com/riventic/air2lean/pull/437#issuecomment-6262067015).

<a id="ost-03"></a>
### OST-03 — Thread ids, process id and CPU count

- Kind: environment.
- Statement: `gettid`, `pthread_threadid_np` and `getpid` return `Env.tid t` and `Env.pid`.
  `Env.Valid` makes the ids of the threads of one run positive and distinct. It relates them to no
  thread of another run or process. The OS may give a new thread the id of an exited one, the model
  does not: a program that compares the id of an exited thread with one of a later thread is
  outside the premise.
  `sched_getaffinity(0, size, set)`, `size ≥ 128` a multiple of 8, writes `Env.cpuMask` and zeros
  to the rest of `set`, returns `0` and leaves `errno` as it was. This is std's
  `os.linux.sched_getaffinity` and libc's function, which make the same system call and clear the
  same bytes. Assumed of the kernel: it has at most 1024 possible CPU ids (`nr_cpu_ids ≤ 1024`, else
  `EINVAL` for a 128-byte set), the call does not fail for memory or by a security module, and
  the calling thread's mask does not change during the run.
  `sysctlbyname("hw.logicalcpu")` writes `Env.cpus`, which `Env.Valid` makes at least 1. Other
  arguments are outside the model.
- Derived from: `ZigLean.Os.Env`, `ZigLean.Os.Thread`; tokens `Os.Env.cpus`, `Os.Linux.gettid`,
  `Os.Linux.getpid`, `Os.Linux.sched_getaffinity`, `Os.Darwin.pthread_self`,
  `Os.Darwin.pthread_threadid_np`, `Os.Darwin.sysctlbyname`.
- Sources: [os-threads.md](os-threads.md#environment), `ZigLean/Os/Env.lean`; musl
  `src/sched/affinity.c`, Linux `kernel/sched/syscalls.c` (`sched_getaffinity`, v6.18).

<a id="osy-01"></a>
### OSY-01 — Yield

- Kind: trusted.
- Statement: `sched_yield` is a scheduling point and returns `0`. The translator binds
  `os.linux.sched_yield` and libc's `sched_yield` (macOS) to it
  (`Air2Lean/StdModels.lean`), so `std.Thread.yield` is translated from its std code.
- Derived from: `ZigLean.Os.Thread`; tokens `Os.Linux.sched_yield`, `Os.Darwin.sched_yield`;
  implies THR-01, THR-07 (a yield is a progress hint without fairness).
- Sources: [os-threads.md](os-threads.md#threads).

<a id="osk-01"></a>
### OSK-01 — Clock reads

- Kind: environment.
- Statement: `clock_gettime` of `REALTIME`, Linux `MONOTONIC`/`BOOTTIME`, or macOS
  `UPTIME_RAW`/`MONOTONIC_RAW`/`MONOTONIC` is a scheduling point. The `i`-th clock read of the
  run returns `Env.clock k i` as a `timespec`. `Env.Valid` makes the `awake` and `boot` clocks
  monotone along the run and makes every value fit a `timespec`. No relation to the scheduler's
  turns or to TMR-02's timed scheduler is claimed. Other clocks are outside the model. The
  translator binds `os.linux.clock_gettime` and libc's `clock_gettime` (macOS) to it
  (`Air2Lean/StdModels.lean`), so `std.time.Timer` and `time.Instant` (0.14.1,
  0.15.2) are translated from their std code. The environment is the instance of the generated
  definition (`[Zig.Os.HasEnv]`, [os-threads.md](os-threads.md#environment)): a theorem holds
  for every environment it quantifies over.
- Derived from: `ZigLean.Os.Clock`, `ZigLean.Os.Env`; tokens `Os.Linux.clock_gettime`,
  `Os.Darwin.clock_gettime`, `Os.readClock`.
- Sources: [os-threads.md](os-threads.md#clocks), `ZigLean/Os/Clock.lean`.

<a id="osk-02"></a>
### OSK-02 — Sleep

- Kind: trusted.
- Statement: Linux `clock_nanosleep` and macOS `nanosleep` of a valid request are one oracle
  choice (a scheduling point). They return `0`, or `EINTR` after writing the whole request as
  the time left to a relative sleep's `remain` (macOS: `-1` with the thread's `errno` cell set).
  No duration is promised. An invalid request is `EINVAL`.
  **`errno`.** `__error()` (macOS) and `__errno_location()` (Linux libc) return the address of the
  calling thread's `errno`: four bytes aligned to 4, the same address at each call of the thread,
  apart from every other object and from the other threads' cells. The program may read and write
  them. A libc call may change them, whoever holds the pointer: the model gives the cell an
  arbitrary value when the thread first asks for the address and at each call that may store
  there (`Os.errnoReturn`: `mmap`, `mremap`, macOS `nanosleep`, `malloc`, `free`,
  `pthread_create`, `pthread_kill`), whether it fails or succeeds. So no theorem
  relies on the value that such a call leaves, but for macOS `nanosleep`'s `-1`, whose code the
  model stores. Only the cell's own thread may access it: an access by another thread is `.illegal`
  in the model, because it would race with the libc calls of the owner (C11 6.2.4p4 leaves it
  implementation-defined). The cell ends natively with its thread, so no use after that is claimed.
  A program may also store `undefined` there. A load is then `.unspecified` until the next call that
  returns the address, which gives the cell an arbitrary value like the calls above: the
  compiler does not know what the call does to the cell, so it holds a definite value after it.
  The other modelled libc calls leave the cell as it was, because libc stores there only
  when a system call fails (or for a bad argument) and these calls make none that can:
  - macOS `__ulock_wait2`, `__ulock_wait`, `__ulock_wake` and `os_unfair_lock_*`: `ULF_NO_ERRNO`, which
    the model requires of the first three; the kernel then returns the code in the result.
  - macOS `pthread_join`, `pthread_detach`: `__ulock_*` with `ULF_NO_ERRNO`, and Mach calls, which have
    no `errno`. The one other system call of `pthread_join` (`__semwait_signal_nocancel`) is for a
    thread on a stack that the program gave, which the model cannot make.
  - macOS `pthread_attr_init`, `_destroy`, `_setstacksize`, `_setguardsize`, `pthread_self`,
    `pthread_threadid_np`, `sched_yield`, `malloc_size`: memory, locks and Mach calls only.
  - `munmap`, macOS `clock_gettime` and `sysctlbyname("hw.logicalcpu")`, Linux `sched_getaffinity`: with the
    arguments that the model accepts, their system calls succeed (OSM-01, OSK-01, OST-03).

  The `std.os.linux` functions make their system calls without libc.
  The hand-written std models that start a thread change the cell in the same way, whether the
  start fails or succeeds (`ConcM.syncErrno`): `Thread.spawn` (STD-02), `Io.Group.async` and
  `concurrent` (STD-08), `Io.async` (STD-09). A failed start changes nothing else.
- Derived from: `ZigLean.Os.Clock`, `ZigLean.Os.Errno`, `ZigLean.Os.Thread`; tokens
  `Os.Linux.clock_nanosleep`, `Os.Darwin.nanosleep`, `Os.Darwin.__error`,
  `Os.Linux.__errno_location`, `Os.Darwin.pthread_create`, `Os.Darwin.pthread_kill`; implies THR-01.
- Sources: [os-threads.md](os-threads.md#clocks), `ZigLean/Os/Clock.lean`,
  `ZigLean/Os/Errno.lean`; musl `src/errno/__errno_location.c` (`&__pthread_self()->errno_val`),
  `src/internal/syscall_ret.c`, `src/sched/affinity.c`; for macOS libpthread-539.100.4 (`src/pthread.c`,
  `src/pthread_cancelable.c`), libplatform-375.120.2 (`src/os/lock.c`), Libc-1752.120.2
  (`gen/clock_gettime.c`, `gen/nanosleep.c`, `gen/FreeBSD/sysctlbyname.c`), libmalloc-812.100.31
  (`src/malloc.c`), xnu-12377.121.6 (`bsd/kern/sys_ulock.c`: `ULF_NO_ERRNO`);
  `tests/roadmap/os-threads/Check.lean` (each call from `errno = 0`).

<a id="osk-03"></a>
### OSK-03 — Monotone clocks stay within 584 years

- Kind: environment.
- Statement: During one run, every reading of the clocks `awake` and `boot` is at most
  `2^64 - 10^9` nanoseconds (`Env.ClockFits`): Linux `MONOTONIC`/`BOOTTIME`, macOS
  `UPTIME_RAW`/`MONOTONIC_RAW`/`MONOTONIC`. So the time between two readings fits the `u64` in which
  `std.time.Timer` (0.14.1, 0.15.2) computes it with checked arithmetic. `REALTIME` is not covered: it
  can be set to any value. It is no part of `Env.Valid` and does not follow from OSK-01, which allows
  the readings `0` and then `2^64`: `Timer.read` panics on them (`Timer.since_overflow`,
  `Timer.overflowClock_osk`). A theorem has it as the hypothesis `Env.ClockFits` and only if its program
  computes such a time. The general theorems (`once_spec`, `handoff_spec`, the `implOf` instances of the
  timed waits) do not take it: their hypothesis is `Os.ElapsedFits` on the clock's range, which OSK-03
  gives (`Os.ElapsedFits.fitsU64`). OSK-01 and OSK-03 hold together (`Timer.steadyClock_osk`). Approved by
  the maintainer, 2026-12-25 (PR #1414).
- Why it holds: these clocks count from the start of the machine, and the bound is about 584 years.
  Linux (read at v6.12) keeps the monotonic time, and the time in suspend that `BOOTTIME` adds to it, as
  a `ktime_t` each, a signed 64-bit count of nanoseconds (`kernel/time/timekeeping.c`, `tkr_mono.base`
  and `offs_boot`). Setting the wall clock does not move them (`do_settimeofday64` subtracts the change
  from `wall_to_monotonic`). A time namespace can shift them, to at most `KTIME_SEC_MAX / 2`, about 146
  years, when it is set (`proc_timens_set_offset` in `kernel/time/namespace.c`). macOS (Libc
  `gen/clock_gettime.c`) computes `UPTIME_RAW` and `MONOTONIC_RAW` in a `uint64_t` as
  `mach_time * numer / denom`. On Apple silicon, where a tick is 125/3 ns, that is at most `2^64 / 3`.
  `MONOTONIC` is the wall clock minus the time of the start, which moves with it.
- Derived from: token `Env.ClockFits`.
- Sources: [os-threads.md](os-threads.md#clocks), `ZigLean/Os/Env.lean`,
  `ZigLean/Sep/Std/ThreadTimer.lean`.

<a id="osg-01"></a>
### OSG-01 — Interrupting signal (`tgkill`, `pthread_kill` of `SIG.IO`)

- Kind: trusted.
- Statement: A `SIG.IO` to a live thread (std's cancelation of a blocked syscall, with a no-op
  handler installed) wakes the thread if it sleeps in a futex wait, which then returns `EINTR`.
  Otherwise it records a pending interrupt. The thread's next futex wait or sleep delivers it at
  its start without forcing `EINTR`. An unknown, exited (Linux) or joined (macOS) thread gives
  `ESRCH`; a detached macOS thread stays signalable, also after it ended. Installing the
  handler has no memory effect. Any other signal is outside the model.
- Derived from: `ZigLean.Os.Thread`, `ZigLean.Sep.Os.OsRules`; tokens `Os.interrupt`,
  `Os.Linux.tgkill`, `Os.Darwin.pthread_kill`; implies THR-01.
- Sources: [os-threads.md](os-threads.md#interrupts), `ZigLean/Os/Thread.lean`, Zig 0.16.0
  `lib/std/Io/Threaded.zig` (`signalCanceledSyscall`).

<a id="osl-01"></a>
### OSL-01 — macOS `os_unfair_lock` primitive contract

- Kind: trusted.
- Statement: The qualified lock/trylock/unlock entry points operate on four bytes of
  appropriately aligned live writable storage initialized by `OS_UNFAIR_LOCK_INIT`. During
  use, the address is stable and process-private, without multiple virtual mappings of the
  object. These are object requirements, not a ban on observing unrelated memory.

  At most one calling thread owns the lock. Completed lock acquisition, or trylock returning
  true, acquires ownership with acquire ordering. A false trylock does not acquire ownership.
  Unlock requires the owner and releases ownership with release ordering. Logical ownership
  uses the accepted live-actor boundary; this premise supplies no guessed native port encoding
  and does not repair a missing actor-identity proof by assumption.

  An instance-provided relation connects the four bytes, ownership/contenders and OS state.
  With no owner or contenders the bytes equal `OS_UNFAIR_LOCK_INIT`, all zero. Otherwise their
  encoding is opaque; no literal `0`/`1` held value is promised. Correctly synchronized byte
  observations retain the values permitted by that relation. Ordinary memory/race semantics
  still apply. The primitive may change its four bytes and associated lock bookkeeping and
  add the justified acquire/release edges; unrelated memory and OS objects are framed.
  Resource transfer remains in the existing Full mutex contract.

  Recursive locking, foreign-owner unlock, invalid storage, moving the object and
  cross-process/multiply-mapped use are outside the contract and must fail closed or have
  documented conservative stopping behavior. They cannot produce a successful
  acquisition/unlock. No fairness, FIFO order, termination, time, allocation or stack bound is
  promised; starvation is permitted. Existing total and witness statements retain their
  scope or are reported as exact obstructions.
- Implementation: the translator binds libc's `os_unfair_lock_lock`, `_unlock` and `_trylock`
  (macOS; every Zig version declares them alike in `std.c`, and `Thread.Mutex.DarwinImpl` of
  0.14.1 and 0.15.2 is translated std code over them) to the OS rows
  `Os.Darwin.os_unfair_lock_lock`, `_unlock` and `_trylock` (`ZigLean/Os/UnfairLock.lean`) over
  the memory operations of `ZigLean/Mem/Thread.lean` (§`os_unfair_lock`). The representation relation: a free word holds
  the integer `0`; a word in use holds the four bytes of the model handle `.unfairLock`
  (`Zig.unfairHeld`), which no program value equals, so a program read, RMW or futex compare of
  it throws `.unspecified` (a conservative over-approximation: natively it reads the owner's
  port name). A try is an acquire RMW `0` → `unfairHeld`, or a read of `unfairHeld` (a false
  try); the owner is the writer of the newest acquire (`ALoc.holder`). A lock whose try fails
  checks recursion (`Thread.unfairRecursionCheck`: the owner locking again is `.illegal`) and
  sleeps at the word while it is in use (`SyncOp.unfairWait`); an unlock checks the owner
  (`Thread.mutexOwnerCheck`), releases with a release RMW `unfairHeld` → `0` and wakes one
  sleeper. Bytes that are neither (the program wrote the word while the lock was in use) are
  `.illegal` at the next try or unlock. The mutex contract is proved once over this code
  (`DarwinMutexCode.impl : MutexImpl`, `ZigLean/Sep/Std/ThreadMutex.lean`, with the rules
  `wp_unfairTry`, `wp_recursionCheck`, `wp_unfairWait`, `wp_unfairRelease` of
  `ZigLean/Sep/Sync/LockRules.lean`) and instantiated for the 0.15.2 aarch64-macos golden case
  (`Proofs/Threadsync/MutexCases.lean`). Regressions: `tests/roadmap/sep-full/UnfairWordCX.lean`
  (the held word has no value, a free word reads `0`, misuse is `.illegal`) and the `unfair`
  rows of `tests/roadmap/aarch64-abi/Futex.lean` (native results against the model's runs).
- Derived from: tokens `os_unfair_lock_`, `osUnfair`, `unfairHeld`, `unfairTry`, `unfairRelease`, `unfairWait`,
  `unfairRecursion`, `DarwinImpl`, `DarwinMutexCode`; implies THR-01, ORD-01, THR-05 (a lock's
  sleep and wake are the scheduler's waiter queue, as a futex's).
- Sources: macOS SDK `os/lock.h` (opaque bytes, initialization, owner, address and starvation
  requirements), pinned libplatform
  [`src/os/lock.c`](https://github.com/apple-oss-distributions/libplatform/blob/b7ed7cf5cf7dd12b98672435db2225a860f199d8/src/os/lock.c#L646-L736)
  (acquire/release evidence; its concrete encoding is not promised for every supported OS
  version), [approved draft](https://github.com/riventic/air2lean/pull/437#issuecomment-6256538127),
  [maintainer decision](https://github.com/riventic/air2lean/pull/437#issuecomment-6262067015).

<a id="osm-02"></a>
### OSM-02 — macOS `malloc`/`free`/`malloc_size`

- Kind: trusted.
- Statement: Libc's allocator is thread-safe. `malloc(n)` is one allocation attempt of the
  model heap. `Mem.allocDenied` decides failure (`null`); otherwise the result is a fresh `.heap`
  block of `n + Env.mallocSlack i n` undefined bytes at a 16-byte-aligned address. `free(null)`
  does nothing. `free(p)` of offset 0 of a live heap block ends the block and counts as a write
  of all its bytes. Any other pointer (double free, inner pointer, stack, global, mapping or
  arena block) is `.illegal`. `malloc_size` returns the block's byte count (`0` for `null`) and
  is `.illegal` for other pointers, which is stricter than macOS. `malloc` and `free` of a block
  may change the calling thread's `errno` (OSK-02; `ENOMEM` where `malloc` returns `null`).
- Derived from: `ZigLean.Os.Malloc`, `ZigLean.Sep.Os.Malloc`; tokens `Os.Darwin.malloc`,
  `Os.Darwin.free`, `Os.Darwin.malloc_size`; implies SEM-02, ALC-02.
- Sources: [os-threads.md](os-threads.md#malloc), `ZigLean/Os/Malloc.lean`, Zig 0.16.0
  `lib/std/heap.zig` (`c_allocator`).

## Compiler and tool trust

<a id="tru-01"></a>
### TRU-01 — Lean kernel and standard axioms

- Kind: trusted.
- Statement: The pinned Lean toolchain kernel checks the proof. It may use only `propext`,
  `Classical.choice` and `Quot.sound`. `sorry`, project axioms, `native_decide` compiler axioms
  and unreviewed opaques/externs fail the assurance gate.
- Derived from: every theorem.
- Sources: [assumptions-audit.md](assumptions-audit.md), `scripts/no-sorry.sh`, `lean-toolchain`.

<a id="tru-02"></a>
### TRU-02 — Zig exporter and air2lean translation

- Kind: trusted.
- Statement: The generated Lean module is believed to model the analyzed AIR of the source,
  as exported by the patched Zig compiler and translated by `air2lean`. This is not proved.
  The evidence is golden comparisons, structural checks, mutation tests and bounded
  native/model differential tests. Canon's `renumber` is narrower: it is kernel-checked per
  function (`Renumber.execFunc_rename`) and for the whole program
  (`RenumberProgram.run_renumber`), and only its native binding rests on this premise
  ([air-semantics.md](air-semantics.md#generic-renaming-theorem-and-native-binding)).
- Derived from: a reached generated module.
- Sources: [generated-code.md](generated-code.md), [profiles.md](profiles.md#golden-comparisons-and-check-receipts), [air-json.md](air-json.md), [trust-report.md](trust-report.md).

<a id="tru-03"></a>
### TRU-03 — Backend lowering and native execution

- Kind: trusted.
- Statement: The proof concerns AIR before backend code generation. Native behavior
  (LLVM lowering, linking, OS, hardware) is related to it only by bounded differential and
  ABI-probe observations.
- Derived from: implied by TRU-02.
- Sources: [generated-code.md](generated-code.md#differential-test), [profiles.md](profiles.md#bounded-linux-native-abi-observations).

<a id="tru-04"></a>
### TRU-04 — Reviewed opaque, extern and runtime-redirection policy

- Kind: trusted.
- Statement: Opaques, extern primitives and `implemented_by` redirections reached by the
  theorem are listed with reasons in `assurance/policy.json`. Execution may use a different
  body than kernel reasoning.
- Derived from: implied by ASM-01 and MTH-02.
- Sources: [assumptions-audit.md](assumptions-audit.md), [`assurance/policy.json`](../assurance/policy.json).

<a id="tru-05"></a>
### TRU-05 — Artifact signing key

- Kind: trusted.
- Statement: An artifact manifest or proof receipt that `scripts/attest.py verify` accepts was
  signed by a holder of a private key whose public half the *verifier* listed in its
  `allowed_signers` file for the attested principal and the namespace
  `air2lean-attestation-v1`. The verifier obtains that file, or the key fingerprint it pins
  with `--pin-fingerprint`, out of band; the attestation never carries its own trust anchor.
  The signer is trusted to have recorded the manifest or receipt from the tree it describes,
  and to keep the private key secret. A signature authenticates the exact bytes, not their
  truth (TRU-02, TRU-03) and not their freshness: the manifest's own link checks decide
  whether it still describes the tree. A stolen key forges any artifact until its entry is
  removed from the verifier's allowed signers; there is no revocation list, timestamp or
  transparency log, only the optional `valid-after`/`valid-before` of `allowed_signers`
  (`--verify-time`). The signature primitive and its verification are OpenSSH's
  (`ssh-keygen -Y sign|verify`), trusted as installed. The limits of the provenance chain
  (I07) are part of this premise, not open work: CI holds no release key, because a key in CI
  would let a compromised workflow sign any manifest, so the whole-tree fixtures CI regenerates
  are unsigned and signing a release is an operator step with the operator's key; the `native`
  link records a stock-Zig build's identity (target, mode, cpu, compiler and binary digests),
  not a correspondence between the binary and the model (TRU-03); and `provenance-evidence.py
  replay` establishes only that a committed receipt concerns the bytes now in the tree.
  Someone who relies on a manifest, a receipt or a native binary beyond that accepts this
  premise.
- Derived from: use of an attestation (`--attestation`); not derived from any theorem.
- Sources: [artifact-manifest.md](artifact-manifest.md#authentication), `scripts/attest.py`.

<a id="tru-06"></a>
### TRU-06 — Filesystem publication atomicity

- Kind: trusted.
- Statement: A published artifact (a translated `Gen.lean`, a check report, a proof receipt,
  an assumptions audit, a project report) reaches its path only by one `rename(2)`
  (overwrite) or `link(2)` (no-clobber) of a fully written, fsynced temporary file in the
  destination directory, followed by an fsync of the directory (`scripts/safe-output.py
  publish`, `scripts/proof-receipt.py`, `scripts/assumptions.py`, `scripts/project.py`). The
  host filesystem is trusted to make that `rename` and `link` atomic (a reader sees the
  previous file or the complete new one, never a prefix; `link` fails when the name exists,
  also when a concurrent writer created it) and to keep fsynced contents and names across a
  crash. A filesystem without these guarantees (some network and FUSE filesystems; a
  directory fsync the filesystem rejects is skipped) can show a partial or lost artifact, and
  nothing detects it. A SIGKILL of the writer can leave a hidden `.partial` or staging file
  beside the output, never at the published path. Containment of escaped stage processes is
  not part of this premise: a missed escapee cannot publish, because only this step does
  (I08; sampling-only on macOS, [safe-output.md](safe-output.md#limits)).
- Derived from: use of a published artifact (the reports below that list it); not derived
  from any theorem.
- Sources: [safe-output.md](safe-output.md), `scripts/safe-output.py`,
  `tests/roadmap/safe-output/test_safe_output.py`.

<a id="tru-07"></a>
### TRU-07 — LLVM up to Zig 0.16 reads the byte `0x00` or `0x01` as a `bool`

- Kind: trusted.
- Statement: Zig 0.14.1, 0.15.2 and 0.16.0 with the LLVM backend lower a non-atomic load of a
  `bool` to `load i1` (`loadTruncate`: `bool` is not `isAbiInt`), also as the `i1` field of a
  loaded aggregate. LLVM's LangRef defines that load only on a byte that a `store i1` wrote. The
  premise: on every target of the LLVM backend and in every build mode, a `load i1` of a byte
  that holds `0x00` or `0x01` yields that byte's bit 0 (`false`, `true`), whatever wrote the
  byte (a `u8` store, an atomic `u8` store, `@memset`, a copy, an integer bit-cast). Nothing is
  assumed of any other byte: the model reads a byte with a set bit above bit 0 as `.illegal`
  and one whose bits above bit 0 are not all defined as `.unspecified`
  (`Zig.boolEncLoose_decode_eq_pure`). The byte that a `bool` store wrote (`Byte.mask 1`, the
  `store i1`) needs no premise. Atomic loads (`load atomic i8`, then `trunc`:
  `getAtomicAbiType`) and Zig 0.17.1's loads (`load i8`, then `trunc nuw`) are defined on every
  byte and need none either. Basis: LLVM widens an `i1` load to a byte load and asserts the bits
  above bit 0 zero (SelectionDAG `LegalizeLoadOps`, "the extra bits are guaranteed to be zero,
  since we stored them that way", `AssertZext`), so a byte
  whose bits above bit 0 are zero reads bit 0; and the native rows `boolOfU8`, `boolOfAtomicU8`
  and `boolOfMemset` of `tests/roadmap/enc-exactness` on x86_64-linux, aarch64-linux and
  aarch64-macos, ReleaseSafe and Debug, at each version. A byte with bits set above bit 0 is
  read as no `bool` at all (row `boolOfBitStore`: 0.14.1, 0.15.2 and 0.16.0 ReleaseSafe code on
  all three targets reads the byte `0xaa` as the `bool`, `@intFromBool` gives `0xaa`), which is
  why the premise covers only `0x00` and `0x01`. A translation
  whose backend the translator does not know (a legacy profile, C, wasm) binds the same encoding
  and lists the premise.
- Approved: Konstantin Rolf 2026-12-20 (maintainer decision via coordinator; enc-exactness row 1
  load side).
- Derived from: token `boolEncLoose` (the `bool` dictionary of those translations; a theorem
  that only stores a `bool` lists it too).
- Sources: [architecture-audit/enc-exactness.md](architecture-audit/enc-exactness.md) row
  `bool`, `ZigLean/Endian.lean`, `tests/roadmap/enc-exactness`.

## Reports

Each report below, and the premises a reader must accept to rely on it, is checked by the tool.

| Report | Premises |
|---|---|
| `scripts/assumptions.sh` JSON ([assumptions-audit.md](assumptions-audit.md)) | TRU-01, TRU-04, EXT-02 |
| `scripts/premises.py compiled` JSON (this page) | TRU-01, TRU-04 |
| Proof receipts ([proof-receipts.md](proof-receipts.md)) | TRU-01, TRU-04, TRU-06 |
| Authenticated manifests and receipts (`scripts/attest.py`, [artifact-manifest.md](artifact-manifest.md#authentication)) | TRU-05 |
| Check receipts `.lake/check-reports/` ([profiles.md](profiles.md#golden-comparisons-and-check-receipts)) | PRF-01, PRF-02, TRU-02, TRU-06 |
| Published translations and reports (`scripts/safe-output.py publish`, [safe-output.md](safe-output.md)) | TRU-06 |
| Differential test results (`scripts/diff.sh`, [generated-code.md](generated-code.md#differential-test)) | TRU-02, TRU-03, THR-01, ORD-06, ALC-02, MTH-02 |
| ABI probe reports ([profiles.md](profiles.md#bounded-linux-native-abi-observations)) | PRF-02, TRU-03 |
| Allocation policy record ([allocation-policy-report.json](allocation-policy-report.json)) | ALC-02, TRU-02, TRU-03 |
| Weak CAS gate ([weak-cas.md](weak-cas.md)) | ORD-01, ORD-04, ORD-06, TRU-03 |
| Timed scheduler qualification (`tests/roadmap/deadline-futex/foundation-qualified-v4.json`) | TMR-02, THR-05, ORD-06 |
| Model registry evidence ([external-models.md](external-models.md)) | EXT-01, EXT-02, EXT-03, EXT-04, EXT-05, ORD-06 |
| Model inclusion evidence (`tests/roadmap/model-inclusion/evidence.json`, [std-models.md](std-models.md#caller-supplied-allocator-and-io)) | IOM-01, TRU-03 |
| Float probe (`scripts/floatprobe.sh`, [floats.md](floats.md)) | MTH-01, MTH-02, MTH-03, TRU-03 |
| Native/WASM correspondence records (`scripts/wasm-correspondence.py`, [research/T05.md](research/T05.md)) | PRF-04, TRU-03 |
