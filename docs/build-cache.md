# Shared build cache and regeneration

Two tools take the repetitive shell work out of a worktree's life:

- `scripts/cas.py` (with `scripts/zig-air.sh`): a content-addressed cache that worktrees on one
  machine share, so each patched compiler, Lean module and AIR export is built once.
- `scripts/regen.sh`: one command that brings every generated file up to date, in dependency
  order, after merging `main`.

## The cache is opt-in: `AIR2LEAN_CAS_DIR`

The cache directory is set only by the environment variable `AIR2LEAN_CAS_DIR`. Unset or empty,
nothing is cached and nothing outside the worktree is read or written: `scripts/zig-air.sh`
builds `<worktree>/zig-air-<version>` as `zig-patch/build.sh` does by default, `cas.py run`
executes its command unchanged, and every Lake build is a plain `lake build`. CI does not set
it. On the dev Mac agents set it in their shell:

    export AIR2LEAN_CAS_DIR=$HOME/.cache/air2lean/cas

| variable | meaning |
| --- | --- |
| `AIR2LEAN_CAS_DIR` | cache root; unset or empty disables the cache |
| `AIR2LEAN_CAS_MAX_GIB` | size cap for `cas.py gc` (default 60) |
| `AIR2LEAN_HOST_ZIG_<v>` | stock Zig `<v>` (dots as `_`) that bootstraps a patched build; default `$AIR2LEAN_CACHE/host-<v>/zig`, else `zig` on `PATH` of that version |
| `AIR2LEAN_BUILD_LOCK`, `AIR2LEAN_LOCK_WAIT` | build-guard lock (keep the default: one per machine, see below) and lock wait (seconds) of the heavy steps and of `scripts/translate.sh`, which runs once at a time per checkout (default there: fail at once) |
| `AIR2LEAN_BUILD_MEM_MIB` | memory budget of all guarded workloads of the machine (default 75% of RAM) |
| `AIR2LEAN_REGEN_RSS_MIB` | `scripts/regen.sh`: the RSS limit of its guarded builds (default 6144; theorem-inventory renewals 11000) |

## What is cached, and why a hit is always right

Every entry is stored under a key that hashes everything that determines its content. A changed
input is a different key, so an entry cannot be stale; it can only be missing.

| kind | path | key |
| --- | --- | --- |
| patched compiler | `zig/<version>-<key>/prefix` | the files `zig-patch/build.sh` reads for that version (`air-json/*.zig`, the hook patch, `build.sh`, `lock.sh`, `toml-get.sh`) and the version's `versions.toml` table (pinned tarball digest); the bootstrapping host Zig (binary SHA-256 and a digest of its `lib/`); host OS and architecture; `AIR2LEAN_OPTIMIZE`; the macOS `xcrun` shim. `AIR2LEAN_LLVM=1` builds are never cached. |
| Lean outputs | `lake/` | Lake's own artifact cache (`LAKE_ARTIFACT_CACHE`, `LAKE_CACHE_DIR`). Lake looks a module up by its input hash: the module's source, the compiled outputs of its imports (not their sources: see [Source revisions](#source-revisions)), its library's `needs`, the toolchain and the build options; outputs (`.olean`, `.ilean`, `.c`, ...) are stored by their content hash. `LAKE_RESTORE_ARTIFACTS` restores every output into `.lake/build` as a read-only hard link, so tools that read `.lake/build` see a normal build. |
| AIR export | `air/<key>` | the compiler entry's key, the export arguments and `ZIG_AIR_JSON_FILTER`, the host identity (OS, version, architecture, CPU; a native target depends on them) and every file under the root source's directory (a Zig module imports only files below its root). Only a plain `build-obj`/`build-exe`/`build-lib` of one `.zig` root with known flags into an empty output directory is cached; anything else (modules, C sources, libc, `ZIG_LIB_DIR`, a symlink under the module directory) runs uncached. |
| native build | `native/<key>` | `scripts/diff.sh`'s stock-Zig builds (`cas.py native -- ZIG build-exe\|build-lib ARGS`): the compiler binary and its `lib/` (path, size, mtime), the arguments, the target (the host identity without `-target`) and every `.zig`/`.zon` file under each source root's directory. The output (`-femit-bin`), stdout and stderr are stored and replayed. A tree that uses `@embedFile`, `ZIG_LIB_DIR` or no `-femit-bin` runs uncached. |
| pristine source | `src/zig-<version>-<sha256>` | the `versions.toml` tarball digest (checked before extraction) |

### Source revisions

A module's Lake trace holds its own source and the compiled outputs of its imports, not their
sources: an edit that leaves an import's `.olean` as it was (a comment, a changed letter in one)
rebuilds that import alone. A module whose elaboration reads other files is therefore keyed only
by what Lake sees. The translator's entry points `Air2Lean.Main` and `Air2Lean.InvGenMain` record
the Air2Lean source revision. `Air2Lean.RuntimeRevision` records the ZigLean runtime revision
from the imports of generated programs, excluding proof modules used only by the CLI.
Each revision hashes the corresponding imported module sources (`translator_revision%`,
`runtime_revision%`, Air2Lean/Revision.lean); `scripts/certificate-query.py` requires those sources
to be the workspace's, and source maps, module manifests and the invariant generator's records
carry them. Before 2026-12-08 a comment edit in `Air2Lean/Air/Canon.lean` left `Air2Lean.Main`'s
input hash as it was: the binary kept the earlier revision, and the cache restored that `Main` to
any worktree with the same compiled imports. `lakefile.toml` now gives all three modules a library of
their own (`Air2LeanEntry`) whose `needs` are the source trees (`Air2Lean.lean` and `Air2Lean/`,
`ZigLean.lean` and `ZigLean/`, as `input_file`/`input_dir` targets, bytes without line-ending
normalization), and the executables `air2lean` and `air2lean-invgen` name the same `needs`, so
both builds of a root module have one trace. Any source edit there rebuilds them, and their cache
entries are keyed by those sources. The input targets go in `needs`: Lake 4.34 drops the trace of
an input target named in `extraDepTargets` (its trace entry is `<nil>`).
`tests/roadmap/build-cache/test_revision_inputs.py` checks the rule for every user of the two
elaborators. A new elaborator that reads files has to be added there and to `lakefile.toml`.

`lake build Air2Lean.Main` builds the module, not the executable: run a check with the binary only
after `lake build air2lean` (a stale binary fails `--air-certificate` closed, `certificate workspace
differs from the invoking binary`).

The proof-fixture checks (`scripts/fixture-checks.py`) keep nothing in this cache: a unit's pass
is recorded under a key of every input of the whole tree in `~/.cache/air2lean/fixture-checks/passes`
(per machine; [ci.md](ci.md#full-build)), so only an unchanged tree reuses it. A `fixture-checks/`
directory that an earlier version left in the cache (or in `.lake/` without it) is unused and can
be deleted.

Lean files outside the root package's libraries that need compiled outputs are built by a Lake
package that requires the root package by path, so the same Lake artifact cache covers them:
`tests/diff` and `tests/floatmodel` (executables), and the proof fixtures (`tests/roadmap`, below).

## Proof fixtures

For quick feedback after an engine edit, give Lake the affected modules together.
Run this from the repository root. The command starts its own build guard.

```sh
scripts/fixture-checks.sh --build-only SepAuto.Arith SepAuto.Updates SepAuto.Walk SepAuto.WP
```

The `fsym` engine (`ZigLean/Sep/Fsym/`) has hundreds of importers, and every edit rebuilds all of
them. Iterate on its regression library, `scripts/fixture-checks.sh --build-only SepAuto`, plus the
one proof the change is for. Rebuild the importers once per batch of engine changes, on the merged
tree, not once per commit. The batch lands only when that build is green.

To find downstream proofs after editing a shared module, preview the import graph or
build the module and its transitive importers in one guarded Lake invocation.

```sh
python3 -B scripts/lean-deps.py --importers ZigLean.Sep.Fsym.AutoAll
scripts/fixture-checks.sh --build-importers ZigLean.Sep.Fsym.AutoAll
```

This scans literal imports in the root package and the proof fixtures. Standalone
checks, executable linking and non-import Lake dependencies still need their own checks.

Lake rebuilds changed dependencies once and schedules independent modules in parallel.
The guard charges each Lean process separately when the memory budget allows.
This skips fixture discovery, Zig preparation, mutants outside the selected modules and
kernel replay. It records no fixture pass. Run each affected fixture's full check before merging.
For a direct guarded audit, set both `--jobs` and `--lean-threads` on the guard. The former
defaults to one and limits concurrent kernel replays even with several Lake threads.

The Lean files of the proof fixtures (`tests/roadmap/<fixture>/check.sh`) are one Lake package,
`tests/roadmap/lakefile.toml` (name `fixtures`), with one library per fixture directory: its
`srcDir` is the directory, so a module's name is its path below it (`AllocArena.Core`,
`ArenaSpec`). The outputs go to `tests/roadmap/.lake/build`, outside the root
`.lake/build/lib/lean`, where proof receipts reject untracked compiled modules. Converted so far:
`alloc-arena`, `alloc-fba`, `alloc-translated`, `lists-fba` (and the two `interfaces` modules it
imports), the architecture-audit claim fixtures, the claim-strength fixtures
(`tests/roadmap/claims`), `packed-casts`, `nan-bits`, `enc-exactness`,
`try-pointers/lifetimes`, `interfaces`, `callbacks`, `emit-large`, `pointer-width` and
`c-ptr-arith`; the other checks still elaborate with `lake env lean`.

`scripts/fixtures.py` is the one entry point; a converted check runs nothing else on Lean files,
except the runs listed under "One mode" below:

| command | what it does |
| --- | --- |
| `fixtures.py build [TARGET...]` | `lake build` of fixture libraries or modules (no target: every library) in the package, through `cas.py run`. Lake also builds the root-package modules they import, into the root `.lake/build`. |
| `fixtures.py audit M... [--declaration NAME]...` | `scripts/assumptions.py --no-build --all-declarations` over the built modules: the axioms come from the compiled environment, with kernel replay (`leanchecker`), not from a message log. Fails unless every theorem of the modules uses only `propext`, `Classical.choice`, `Quot.sound`, no declaration depends on `sorry`, the report has no violation in the modules (an axiom, opaque or unsafe declaration outside the policy, a float-semantics label issue), every named declaration exists in them, and each reaches only the standard axioms in the extractor's dependency graph (a definition whose value carries proofs, such as `AllocFba.FBA.ledger`, is checked like a theorem); every audited fixture module is the Lake-built olean. The extractor's driver (a file that runs the compiled extractor `.lake/build/bin/assurance`) is built by Lake (`assumptions.py --extract-in`, in the generated workspace `tests/roadmap/.lake/extraction`, which requires the package): its trace (the driver's text with the extractor's SHA-256, each audited module's trace, the toolchain) decides when the extraction runs again, and an unchanged one replays the build's stored log, which carries the report. The policy, the kernel replay and the freshness checks run on every audit. |
| `fixtures.py mutant NAME --src DIR --fails M [--expect TEXT]... [--messages FILE] [--reuse]` | a negative check: DIR is the fixture's sources with one mutation, built as a workspace of its own (`tests/roadmap/.lake/mutants/NAME`). `lake build M` must fail on M itself: Lake's list of failed targets is exactly M, an error is located in M's source, and each `--expect` text occurs. A failed import, a missing module or a killed process is not a kill. `--messages FILE` writes the output with Lean's own locations (`PATH:LINE:COL: error: ...`), for a check that requires the error in a named theorem. `--reuse`: M's elaboration is reused while its inputs are the same ("Recorded rejections" below). A fixture with several mutants states them as a table (`mutants.py`, [mutation-map.md](mutation-map.md#tables-of-lean-mutants)). |
| `fixtures.py workspace NAME --src DIR [M...]` | the positive counterpart: DIR is the fixture's sources with some modules replaced (another Zig version's translation under the same module names), built in `tests/roadmap/.lake/workspaces/NAME`; every module (or each M) must build. |
| `fixtures.py axioms [--workspace NAME] M...` | every constant of the built modules uses only `propext`, `Classical.choice`, `Quot.sound` (`collectAxioms`, the source of `#print axioms`); fails unless the modules are up to date. `audit` adds the kernel replay and the policy. |
| `fixtures.py instance PRIMARY --subst OLD=NEW... [--write]` | a module stated once for several Zig versions or targets: the instance is PRIMARY with each OLD name component (`V0_17_1`) replaced by NEW, in its text and its path. Fails unless the committed instance is that text byte for byte (`--write` writes it). |
| `fixtures.py run [--workspace NAME] OUTDIR M:DECL...` | runs each `IO Unit` DECL of a built module M in one `lean --run` of the package, its output to `OUTDIR/DECL.txt`; fails unless the modules are up to date in Lake's trace (`lake build --no-build`) |
| `fixtures.py files` | the package's module files (`lean-deps.py` does not treat them as standalone files) |

**Reuse is Lake's trace, nothing else.** A module is elaborated again exactly when its trace
changes: its source, the compiled artifacts of its imports (fixture or root-package modules), the
toolchain, the options, the module and package names. A check that runs again on an unchanged tree
elaborates only the modules that must fail (below); an edit to a proof file, to an imported `ZigLean` module or to a retained
translation rebuilds that module, and every module above it whose import's compiled output
changed (a comment that leaves the `.olean` as it was rebuilds the edited module alone). Measured
(2026-10-19): a theorem added to `ZigLean/Sep/Alloc/Wrappers.lean` rebuilt it and
`AllocFba.Wrappers`; a definition added to `AllocTranslated/FbaMacos.lean` rebuilt it and
`AllocTranslated.Eval`; restoring either file restored the earlier artifacts from the cache with
no elaboration. Every check still runs every
step: the translator comparison, the audit, the mutants and the native runs run each time, so a
check result is never reused. What `mutant --reuse` reuses is an elaboration, as a build does: the
check reads its messages and decides on every run.

**Translations.** A retained translation (`AllocFba/Gen.lean`, `AllocArena/ArenaLinux.lean`, ...)
is a tracked module of the library. The check first translates the AIR afresh and requires the
output to be byte-identical (`cmp`), then builds: a changed translator output fails the comparison
before any proof runs, and a regenerated file has new content, so a new trace. `emit-large` retains
no translation and has no library: it exports and translates afresh on every run and builds the
result as workspaces. The same source, compiler and translator write the same bytes, so Lake finds
the modules up to date; a changed translation is a changed trace. `pointer-width` retains its
translations and has no library either: after the `cmp` it builds the fresh ones, with the proofs, as
one workspace. Its `Lines.lean` files stay outside: each defines `main` and is run from its source on
every run of the check. `c-ptr-arith` builds each of its eight `Signed.Gen` translations, none of them
retained, as a workspace of its own, since they share one module name.

**One model, several versions.** A fixture that checks the same model against the translation of
each Zig version (or target) has one translation and one model module per version, with distinct
module names and namespaces (`NanBits.V0_16_0.Gen`, `NanBits.V0_16_0.Model`): two same-named
modules cannot share a workspace, and distinct namespaces let one audit load every version. The
model is written once, for the newest version; the check requires every other version's module to
be that file with the version name replaced (`fixtures.py instance`), so no version's theorems can
drift. A fixture whose other versions' translations are not retained (`interfaces`, `callbacks`)
translates them afresh under the module names of the first and builds each version in its own
`workspace`, with the hand-written modules unchanged. A model's `main` (the lines compared with native output) runs from the built modules
(`fixtures.py run`), not by elaborating the file again.

**Mutants** are other files: copying the fixture's modules with one changed keeps every module
name, and a workspace of their own keeps the two apart (in one workspace Lake would build only
one of two same-named modules). The mutant workspace has the package name `fixtures`, which is
part of a module's trace: an unchanged copy has the fixture module's trace (an artifact-cache
hit), the mutated module and its dependents have their own. Lake never caches a failing build, so
the module that must fail is elaborated on every run: a second run of an unchanged check costs
its negative checks, unless it passes `--reuse`.

**Recorded rejections** (`mutant --reuse`; used by `interfaces` only). The facet
`rejection` (`scripts/rejection/lakefile.lean`, required by the mutant workspaces alone) is a Lake
target that succeeds when Lean rejects the module, with Lean's messages as its output. Its trace is
the module's own (source, compiled imports, native code of the engine, toolchain, options, names)
with the facet's file, so any changed input or rule elaborates the module again. It is recorded only when the imports built, Lean
exited with code 1 and every error is located in the module's source; a module that builds, a failed
import, a killed process and an error that depends on the machine (stack, memory) are never recorded,
and `lake build M` then decides as without `--reuse`. The requirements on the failure (`--expect`,
the theorems that must fail, no timeout) are no part of the record: they read the messages on every
run. Kill evidence is always fresh: with `AIR2LEAN_MUTATION_KILL_LOG` set, `--reuse` has no effect.
The records stay in the worktree (`tests/roadmap/.lake/mutants`), never in the shared cache, and the
output says `(recorded, same inputs)` for each reused one.

**Module names are unique by check.** Lake builds only one of two modules with the same name in
two libraries and reports success for both (seen with Lake 4.34: the second library's
ill-typed `Eval` was never elaborated). `fixtures.py` therefore refuses to build unless every
first component of a module name, and every library root, belongs to one library, and none is a
root of a root-package library (`ZigLean`, `Air2Lean`, `Proofs`, `tools`). That is why each
fixture's `Eval.lean` lives below its namespace (`AllocArena/Eval.lean`).

**Sharing across worktrees.** With `AIR2LEAN_CAS_DIR` set, `cas.py run` turns on Lake's artifact
cache. The trace does not contain the checkout's path, so a fixture module built in one worktree
is restored as a hard link in every other worktree with the same inputs, and so is an unchanged
mutant copy. Without the variable (CI) the package builds into its own `.lake` like any Lake
package.

**One mode.** Every elaboration in a converted fixture's check goes through Lake (proofs,
`#guard` files, obstructions, counterexamples, mutants; the exceptions are listed at the end of
this paragraph), so the precompiled `fsym` engine
([below](#precompiled-fsym), loaded by Lake for its own builds) applies to all of them at once, and a
mutant cannot fail on a heartbeat budget that the native proof meets. Outside the checks,
`scripts/theorem_universe.py audit` (CI part `audit`) still compiles the theorem-indexed fixture
files itself with `lake env lean -o`: it rejects a file whose elaboration printed `declaration
uses 'sorry'` (a `sorry` in an `example` never reaches the `.olean`), which a Lake-built olean
does not show. It loads the native code Lake would load for the file's import closure
(`lake setup-file` with the closure's Lake imports, `--load-dynlib`), so a heartbeat budget the
Lake build meets is met there too. The remaining `lake env
lean` runs in these checks are the drivers of `assumptions.py` and `fixtures.py`, which load oleans
and run no tactic; in `interfaces` three files outside the package: `KindsPadBytes.lean`
(`--run`), `ListHeader.lean` and `container-contracts/Clients.lean`; and in `emit-large` the
theorem files (`theorem_universe.py gate` compiles what it audits) and the mutants, which load the
same native code through `theorem_universe.py` and `lean-deps.py --lean`; and in `pointer-width` the
`--run` files (`Lines.lean`, `LayoutChecker.lean`, the vector-layouts model) and the mutants
(`mutations.py`; the shortened `Rules.lean`, through `lean-deps.py --lean`), against the workspace's
modules; and in `c-ptr-arith` `Eval.lean` (`--run`), once per workspace, and the mutant.

**Builds in parallel.** Lake has no build lock. `scripts/full-build.sh` builds every fixture
library once before the parallel fixture checks, so their `lake build` calls find the modules
built; `scripts/build-guard.py` keeps two guarded workloads of one checkout apart.

Lean is not byte-reproducible from run to run: two plain cold builds of the same tree can differ
in a few `.olean` files (elaboration order inside a module). The cache does not add or remove
such differences: a warm build restores exactly the bytes of the build that populated the entry
(verified: cold cache build and warm build of `ZigLean Air2Lean air2lean` are byte-identical in
every `.olean`, `.ilean`, `.c` and the executable).

Proof receipts (`scripts/proof-receipt.py`) refuse any `LAKE_*` environment overlay, so a
receipt never runs with the cache variables; `scripts/regen.sh` removes them for the provenance
step. The hard-linked outputs it finds in `.lake/build` are ordinary up-to-date Lake outputs.

## Precompiled fsym

`fsym` (`ZigLean/Sep/Fsym/Auto.lean`, with the attribute handlers, arithmetic solver and rule
tables of the modules below it) runs as native code in every Lake build of a module that imports
`ZigLean.Sep.Fsym.Auto`, directly or through `AutoAll`, in the root package, the proof-fixture
package and `tests/diff`. Lean's interpreter runs the same code otherwise. This is a build mode,
not a proof rule: the elaborator produces the same terms and the kernel checks them as before
(the `.olean` of every measured module is byte-identical in both modes, on aarch64-macos and
x86_64-linux). Meta code above `Auto` (the `fsym_norm` simprocs of `Wrappers`) stays
interpreted. Native code does change one thing: `native_decide` and `Lean.ofReduceBool` would
evaluate a closure function with compiled code. Both are already rejected
(`scripts/no-sorry.sh`, the claim policy).

Two libraries of `lakefile.toml` do it:

- `Fsym` (`precompileModules = true`) holds `ZigLean.Sep.Fsym.Auto` alone. Lake compiles it to
  C, an object file and the shared library `libair2lean_Fsym`. It passes that library, and the
  `FsymDeps` library it depends on, to every importer as `--load-dynlib`.
- `FsymDeps` holds the import closure of `Auto`. It is not precompiled: Lake builds its shared
  library `libair2lean_FsymDeps` only because `Fsym`'s library links against it. Its list of
  modules is generated (`python3 -B scripts/lean-deps.py --precompiled write`, regen step
  `precompiled`; preflight checks it). The generator takes the closure from Lake
  (`Auto:transImports`) and checks with `lake query Fsym:modules FsymDeps:modules` that Lake
  builds exactly those modules in those libraries. Lake assigns a module to the last library
  whose `globs` match it, so only an explicit list keeps those modules out of `ZigLean`, whose
  shared library does not hold them. With a stale list, an importer of `Auto` stops with
  `error loading library, dlopen(...libair2lean_Fsym...): symbol not found`, or Lake compiles
  `ZigLean`'s root closure to C as well. The preflight check is the gate.

Lake loads a precompiled import as its whole library and records that library in the importer's
trace. The split keeps that to the importers of `Auto`: a module that imports only modules below it
(`ZigLean.Basic`, the translator's `Air2Lean` modules) loads no native code, does not wait for the
C compile, and is not rebuilt when only `Auto` changes. Importers of `Auto` already depend on every
module of the closure, so the shared libraries add no rebuild they did not have.

The shared cache needs nothing extra: Lake stores `.c.o.export`, both shared libraries and the
importers' outputs in its artifact cache under traces that include the toolchain, the platform
and the compiler arguments, and restores the shared libraries under their names
(`buildLeanSharedLib`, `restore := true`).

`lake env lean FILE` loads no native code; the checks that still elaborate with it (the ones not
yet converted to the proof-fixture package, `perf-budgets.py heartbeats`) run `fsym` interpreted.
`theorem_universe.py`, `lean-deps.py --elaborate` and the checks that elaborate their proof files
with `lean-deps.py --lean` (a `lake env lean` with them) pass Lake's `--load-dynlib` options
themselves (`lean-deps.py` `native_code`: `lake setup-file` for the precompiled modules of the
file's import closure, above). `--lean` follows only the file's library imports: a file that
reaches `fsym` only through a module of its check's work directory still runs it interpreted.
Interpreted, `fsym` exceeded the budgets of
`PageSpec.resize_spec` and the `ArenaSpec*` proofs that their Lake builds meet. Results agree,
but a heartbeat count does not. The native engine spends no more heartbeats than the interpreter
in every declaration measured (2026-10-20: `ArenaSpec.resize_ct` 3 383 680 thousand interpreted,
1 913 890 thousand native; `Proofs/Lists` up to 23 % fewer), so a budget measured interpreted
(`perf-budgets.py heartbeats`) is an upper bound for the native build. `lake lean FILE`
elaborates a file with Lake's setup, dynlibs included.

## Use

A new worktree starts with one command:

    scripts/worktree-init.sh [--zig 0.16.0 ...] [--no-lean] [--no-generated]

It builds what CI's `lake` job builds (ZigLean, Air2Lean, air2lean, Proofs, AssuranceTools, every
tracked ZigLean module) and the `tests/diff` package through `cas.py run` under build-guard,
then the requested patched compilers and the whole-tree generated files. With the cache on, a
module is compiled only if no worktree has built it with the same inputs; the rest are restored
as hard links. Measured on the dev Mac (2026-10-12, main 9ea4c9b6, fresh `git worktree add`):

| start | root package | whole init |
| --- | --- | --- |
| `AIR2LEAN_CAS_DIR` unset (plain Lake build) | 399 s | 435 s |
| cache from an older `main` (some modules changed since) | 48 s | 66 s |
| cache already holding this tree's modules | 1 s | 15 s |

    AIR2LEAN_ZIG_AIR=$(scripts/zig-air.sh 0.16.0)         # patched compiler for this checkout
    python3 scripts/build-guard.py ... -- python3 -B scripts/cas.py run -- lake build Proofs
    eval "$(python3 -B scripts/cas.py env)"                # or: this shell's Lake builds use it
    python3 -B scripts/cas.py air -- "$zig_air" build-obj -fno-emit-bin ... x.zig   # cached export
    python3 -B scripts/cas.py stats
    python3 -B scripts/cas.py gc [--max-gib 40]

`scripts/check.sh` exports through `cas.py air` when the cache is on; exports are cached only for
a compiler from the store, so point it there: `AIR2LEAN_ZIG_AIR=$(scripts/zig-air.sh 0.16.0)
scripts/check.sh`. (check.sh does not build a missing compiler itself: it often runs under
build-guard already, and a nested guarded build on the same lock would wait for itself.)
`scripts/preflight.sh` builds the translator through `cas.py run` and reads pristine sources
through `cas.py src`.

## Concurrency and eviction

Assurance extractor traces include fresh input records for all configured library `.lean` files,
including library root files, explicit glob roots and helpers outside theorem dependency
closures. The existing `input_tree_records` traversal binds file paths, link identities,
target bytes, additions and removals for both sources and runtime inputs. Directory aliases
use the same traversal; broken links and cycles fail closed. Missing libraries, unbounded
globs and nondefault Lake `srcDir` are rejected. Source selection conservatively includes
each configured glob's entire first module component. Configuration (`lakefile.toml`,
`lean-toolchain` and `lake-manifest.json`, including its absent state) participates in the
same records, verified before/after preparation and after extraction on the selected root.
The selected root is resolved before choosing the working directory, lock and driver paths;
relative caller `LEAN_PATH` entries use that same canonical root. Explicit caller path aliases
retain their own logical paths and resolved identities in the existing caller binding.

A changed source snapshot invalidates trace reuse. It does not by itself delete the compiled
extractor: Lake still validates its actual dependency/build trace with `--rehash` on every
preparation and rebuilds when needed. This avoids recompiling the extractor for an unrelated
proof-source edit. Source records stay outside the compiled-artifact context key; the existing
context hash and per-context records remain the sole cache. The snapshot is not a proof that compiled modules match those sources or a
complete witness/import-closure binding; replay and receipt validation remain separate.

The assurance extractor's per-context record (`.lake/assurance/tool-traces/<context hash>.json`,
docs/assumptions-audit.md) binds the installed
Lean executables, shared libraries and compiled logical/IR inputs, including alias identities
and target bytes. A changed runtime invalidates reuse even if executable stubs, file sizes and
mtimes stay unchanged. Lake still rechecks dependencies on every preparation. Runtime bytes
are hashed before and after preparation and extraction; a change rejects the result. No
persistent metadata-only digest cache is used. Loader overlays (`LD_*`, `DYLD_*`) are rejected.
Caller `LEAN_PATH` libraries remain supported for theorem-universe and witness fixtures:
their ordered roots, top-level directory selection, logical/IR/shared-library bytes and aliases
are bound per run (the trace's `caller_lean_path`; not the record's context, since Lake compiles
the extractor on the workspace's own path). Changes during a run, including added or removed
companions, fail closed.
Caller `LEAN_SYSROOT` replacement, empty/nonabsolute Lake sysroots and empty path components
are rejected. A caller library written during preparation is rejected rather than rebound.
This sidecar binding concerns extractor inputs; it does not authenticate replay-cache
import closures or replace the separate proof-receipt checks.
Headers under `include/lean`, static `.a` archives, `.lean` sources and `.ilean` information
are outside this runtime digest. Lake still checks the extractor's own dependency/build trace;
this runtime key does not claim to authenticate every input to native compilation.

Standalone claims checks use `scripts/fixtures.py with-runtime` inside the build guard.
The four audits and the manifest tests share a toolchain digest for the lifetime of the
command. File metadata is checked on reuse and the owning process rehashes the bytes at exit.
A changed digest fails the run even when the child command succeeded.

Heavy workloads (Lake builds, Lean checks, patched-compiler builds) run under
`scripts/build-guard.py`, which admits them within one memory budget for the whole machine
(`AIR2LEAN_BUILD_MEM_MIB`, default 75% of RAM, in slots of 1 GiB): a workload reserves its
`--rss-mib`, which the guard enforces as a hard limit, so several worktrees build at once while
memory allows, and the rest wait in arrival order. Two workloads in one checkout never overlap
(Lake has no build lock of its own) unless both pass `--shared-workspace`; `--exclusive` runs a
workload alone (timing measurements such as `perf-budgets.py record`): while it waits nothing new
is admitted, and it runs once the running workloads have ended
([build-budgets.md](build-budgets.md#admission)). Every agent uses the one
default lock, `~/.cache/air2lean/build.lock`: a private lock lane (another
`AIR2LEAN_BUILD_LOCK`) escapes the budget and makes the machine thrash, so do not use one. With
the old single exclusive lock, guarded runs over two days waited 12061 s in total for 8493 s
of work, one at a time on an 18-core machine (2026-10-15).

Entries are built in `tmp/` and published by one `rename`; the marker `.cas.json` is written
before the rename, so a visible entry is complete. A per-key lock (`locks/`) makes concurrent
misses build once; the others wait and then hit. Lake writes its own entries (artifacts first,
then the input-to-output mapping; a torn or missing mapping is a miss). `cas.py gc` (run at the
end of `scripts/regen.sh`) evicts least recently used entries until the cache is below the cap:
directory entries by their last-hit stamp, Lake artifacts by the inode change time that each
restoring hard link updates; a Lake artifact still linked from a worktree frees nothing and is
skipped. Nothing used within the last hour (`--min-age`) is evicted. A deleted Lake artifact is
a miss: Lake rebuilds the module.

## Remote build host

The heavy work of a worktree (full builds, fixture checks, `scripts/regen.sh`, a PR's gate) can
run on a second machine, while the development machine only edits and runs git. The repository
needs nothing special for this. The host is an ordinary checkout with its own cache, and the
coordinator's tooling holds the host's name and the runner script. The mechanism:

- **Host.** Linux on x86_64; a VM such as WSL2 works. It needs git, curl, tar, xz and
  python ≥ 3.12 ([ci.md](ci.md); build-guard's `os.waitid` needs 3.13 only on macOS). Install
  elan from the `[ci.elan]` pin of `zig-patch/versions.toml` (sha256-checked) and the
  `lean-toolchain` release. Install the stock Zig of each version from `[ci.host-zig."V"]` as
  `$AIR2LEAN_CACHE/host-V/zig`, where `cas.py host-zig` finds it. `scripts/zig-air.sh V` then
  builds the patched compilers into the host's own `AIR2LEAN_CAS_DIR`. Set that variable in every
  job, so the host's worktrees share Lake artifacts and compilers as on any machine.
- **Code transfer.** A bare repository on the host receives pushes over ssh:
  `git push --receive-pack='<prefix> git-receive-pack' <host>:<path>/repo.git <sha>:refs/heads/<name>`.
  `<prefix>` reaches the Linux shell when the ssh login shell is a different one, e.g.
  `wsl -d <distro> --`. Set `receive.shallowUpdate=true` if the pushing clone is shallow. No
  GitHub credential goes on the host. Before each job, the host's bare repository fetches `main`
  and `generated` read-only from the public origin, for merge bases, main-relative steps and
  `scripts/generated.py fetch`. `refs/remotes/origin/main` is one ref that all the host's
  worktrees share, so it holds the origin's main, never one lane's copy. A dirty worktree is
  shipped as one snapshot commit, made through a private index: `git add -A` into a temporary
  `GIT_INDEX_FILE`, `git write-tree`, `git commit-tree -p HEAD`. The lane's index, worktree and
  refs stay unchanged.
- **Worktrees and concurrency.** The host keeps one worktree per branch, reset to the pushed
  commit before each job (`checkout -f`, `clean -fd`). Ignored build outputs stay, so `.lake` is
  warm. A lock file serializes the jobs of one worktree. Jobs in different worktrees run at once,
  and the host's own build-guard lock admits them within the host's budget:
  `AIR2LEAN_BUILD_MEM_MIB` is the host's memory less about 3000 MiB for the OS and unguarded
  tools ([build-budgets.md](build-budgets.md#admission)). Every job runs under
  `scripts/build-guard.py`. The host skips the wrapper guard only for an entry point that guards
  its own Lean and Lake work: `full-build.sh`, `worktree-init.sh`, `fixture-checks.sh`,
  `regen.sh`, `preflight.sh`, `zig-air.sh`, `build-guard.py`. It rejects any other command
  without a guard, `bash -c` included, so the check fails closed. Without the guard there is no
  budget and no `LEAN_NUM_THREADS=1`: one unguarded cold kernel replay (`leanchecker ZigLean` on
  every core) passed 24 GB and drove a shared host into the OOM killer. A per-process watchdog of
  12 GiB on `lean`, `lake` and `leanchecker` backs the guard up. The caller's
  `AIR2LEAN_GUARD_PRIORITY` reaches every guard of the job: a gate run while holding the merge
  lock passes `merge`, so it takes a drain ticket on the host as it would locally.
- **Identity.** Jobs set a neutral git author and committer, because full `regen.sh` commits.
  Those commits stay on the host; only their content comes back, in the patch.
- **Results.** The job's output streams back over the ssh connection, which also carries its
  exit status. Files the job produced, such as regenerated generated files, come back as a binary
  diff of the host worktree against the pushed commit, which the lane applies with `git apply`.
  The job writes the diff while it still holds the worktree's lock, because the next job of that
  worktree resets it.
- **Lifetime.** A job is detached from the connection that started it. It runs in its own
  session (`setsid`, `nohup`), appends to a log on the host and writes its exit status there
  when it ends. The client only follows the log, so a dropped connection loses nothing. Clients
  can attach to the job again (replaying the log from the start), cancel it (its process group
  gets SIGTERM, then SIGKILL), and starting an identical unfinished job attaches to it instead of
  queueing a twin. A WSL host must keep the distro running without a session
  (`instanceIdleTimeout=-1` in `.wslconfig`); otherwise WSL ends every process when the last
  session closes. Set `AIR2LEAN_GUARD_IDLE_MINUTES` in the host's job environment: a job no one
  watches then still ends when it hangs ([build-budgets.md](build-budgets.md)).
- **Docker.** The few steps that call `docker run` themselves need Docker inside the host's
  Linux. Examples are `scripts/local-ci.sh` parts, `scripts/build-mode-docker.sh` and the
  `--docker-linux` modes. A job that needs Docker checks `docker info` first and fails at once
  if it is not available. The native x86_64-linux runs need no container on an x86_64 Linux
  host.

Which work runs where:

- Oleans are portable between hosts, but the precompiled `fsym` library
  ([above](#precompiled-fsym)) is a native library for one platform. Each host therefore builds
  its own `.lake` through its own cache. Never copy `.lake` between hosts.
- An x86_64-linux host runs the x86_64-linux parts natively, without Rosetta: the CI `test`
  rows, and every `--native` invocation of a fixture check, which `scripts/fixture-checks.py`
  skips on the Mac (`fixture-checks.py --list`: `not on aarch64-macos (needs x86_64-linux)`).
- The aarch64-macos parts stay on the Mac: the `macos` CI part ([ci.md](ci.md#3-macos-rows)).
  So do the aarch64-linux native parts, in the Mac's native `linux/arm64` container
  ([CLAUDE.md](../CLAUDE.md), [rosetta.md](rosetta.md)); the x86_64-linux invocations of
  `tests/roadmap/dispatch/check.sh --native-only` run on the host.

## `scripts/regen.sh`

When to run it is a rule of [CLAUDE.md, "Workflow"](../CLAUDE.md#workflow).

    scripts/regen.sh                  # everything; provenance last (commits PR-scoped outputs first)
    scripts/regen.sh --pr             # only PR-scoped files
    scripts/regen.sh --check [--pr]   # check only: scripts/preflight.sh
    scripts/regen.sh --list           # steps, scope, outputs
    scripts/regen.sh --only coverage,premises

`scripts/regen.sh --list` prints the steps in order, with each one's scope and outputs; the list
is not repeated here. Two steps need more than their line: the theorem inventory re-runs, with its
recorded command, every recorded run whose recorded hashes no longer match, and re-records it; and
provenance comes last: when `provenance-evidence.py check --strict` or `replay --strict` fails,
the earlier (committed) outputs are committed, then `scripts/generated.py regen --group
provenance-gap --group provenance` regenerates both fixtures in place (the receipts need a clean
tracked tree).

A step whose own check passes is skipped, so a second run changes nothing. Heavy steps run under
`scripts/build-guard.py` and are retried while the lock is busy (exit 75).

Scope: the `tree` steps generate the whole-tree files of `assurance/generated.json` (coverage
inventories, premise index, theorem inventory, provenance fixtures). They are never committed: CI
regenerates them on every tested tree and publishes `main`'s on the `generated` branch
([ci.md](ci.md#whole-tree-generated-files)); `--pr` skips them. Every `pr` step that writes a file has
it committed and checked in every CI run, so a PR regenerates it. Run records that need dedicated heavy runs (build-mode
records, performance budgets, mutation kills, exporter-hash fixture records) are checked by
`--check` and keep their own commands.
