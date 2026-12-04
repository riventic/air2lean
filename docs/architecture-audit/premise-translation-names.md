# A translation not named `Gen.lean` carried no translation premise

Found on main `19dbef2b4` (2026-12-04) while checking whether PR #838, which moved
`Sync.gR_lph` from `Proofs/Sync/Cond.lean` into the library (`ZigLean/Sep/Full/IoCond.lean`,
`IoCondCode.gR_lph`), had taken premises away from a published theorem.

## What the index reads

`scripts/premises.py` loads `ZigLean/**`, the `theorem_roots` of `assurance/premises.json`
(`Proofs`, `tests/roadmap`, `tutorials`, `case-studies`) and every file these import
(`Air2Lean/**`, five files of `tests/diff`). Of the 1,299 tracked Lean files it loads 1,249.

| Files | Theorems | How their premises are listed |
|---|---|---|
| `theorem_roots`, not excluded | 6,903 | one row each in `docs/premise-index.md` |
| `ZigLean/**` (runtime modules) | 6,503 | no row; each module has a premise mapping (`runtime_modules`, an unmapped module is an error), which every theorem that reaches the module lists |
| `excluded` | 114 | none, with the recorded reason |
| `Air2Lean/**`, loaded through imports | 503 | none (open, below) |
| not loaded (50 files) | 0 | none |

## The move of `gR_lph` took nothing away

`IoCondCode.gR_lph` is stated over the code structure `IoCondCode`, not over a translation.
Its module's mapping gives THR-01, THR-05, THR-08, ORD-01, SEM-02, SEM-03, SEM-04 and OSM-01.
The profile and translator premises that the old row listed (PRF-02, TRU-02, TRU-03) belong to
the instance `Sync.ioCond` (`Proofs/Sync/Cond.lean`), and every client of the instance still
lists them. Comparing the index of `e1b14d361` (main before #838) with `19dbef2b4`:

- all 79 theorems of `assurance/theorem-list.json` keep every premise;
- 25 generic `Sync.Mailbox` lemmas (`Mailbox/Protocol.lean`, `Start.lean`, `Steps.lean`) lose IOM-01, PRF-02, TRU-02 and TRU-03: #838 states them once
  over the translation's spawn targets, and the instances (`Proofs/Sync/Mailbox.lean`,
  `MailboxCases.lean`) list them;
- 13 rows of `Proofs/Iogroup/Counter.lean` and `tests/roadmap/spawn-failure` lose PRF-01/PRF-02,
  TRU-02 and TRU-03 (two also PRF-04 and ALC-02/04/05/06): their `group0` is the model handle
  `Zig.IoGroup` since the model-handle change, no longer the generated `Io_Group`. Not #838.

## Finding: a translation was known by its file name

Both derivations decided "this module is a translation" by name:

- source index: `LeanFile.generated` was `path.name == "Gen.lean"`;
- compiled derivation (`compiled_graph`, which the claims and receipts use) and
  `premise_markers.caller_obligations`: `module.split(".")[-1] == "Gen"`.

The rest of the tooling knows a translation by its `-- air2lean-profile:` record as well
(`premise_markers.is_generated`, `scripts/gen-integrity.py`). 90 loaded translations carry the
record under another name, among them `Proofs/Lists/Open.lean`, the translated allocators
(`tests/roadmap/alloc-arena/AllocArena/ArenaLinux.lean`, `alloc-translated/…/PageLinux.lean`)
and `tests/roadmap/interfaces/Interfaces/*.lean`. A theorem over one of them got none of the
translation's premises: not the translator (TRU-02, TRU-03), not the profile (PRF-xx), not an
admission (MTH-05, ASM-09, EXT-07), not the float semantics (MTH-03), not an extern binding's
premise (EXT-03) and not a caller-obligation marker (ALC-09, IOM-01; the four
`enc-exactness/…/Opaque.lean` each have a marked definition).

Concrete example: `Lists.Alloc.push_spec` (`Proofs/Lists/Alloc.lean`, listed in
`assurance/theorem-list.json`) is about the translated `push` of `Proofs/Lists/Open.lean`, whose first
line is the profile record of `abi64-le-v1`. Its row had neither TRU-02 nor any PRF premise.
Renaming a translation was enough to drop the translator from a theorem's trusted base.

Because the source index and the compiled derivation shared the name test, the comparison of the
two (`premises.py compiled --strict`) reported no gap.

Size on `19dbef2b4`: 621 rows in 94 files gain premises and none loses one. 615 gain PRF-02,
TRU-02 and TRU-03; six more (`tests/roadmap/callbacks/Callbacks/AsyncProofs.lean`,
`tests/roadmap/interfaces/Interfaces/CallbacksSpec.lean`) also EXT-03. No admission, float or
marker premise was missed by a current row. Twelve listed theorems are among them, all in
`Proofs/Lists` (`Alloc.freeAll_freed`, `freeAll_spec`, `push_spec`, `Append.append_spec`,
`Linked.sum_loop_not_within`, `sum_not_within`, `sum_steps`, `reverse_total`, `sum_exact`,
`sum_total`, `Container.arrayAdd_spec`, `linkedAdd_spec`), and three tutorials
(`allocation-failure`, `generic-containers`, `memory-safety`).

## Repair

One test for both derivations, `premise_markers.is_translation`: the file is named
`Gen.lean`/`Gen-<os>.lean` or its first line is a profile record. A file that only presents
itself as a translation counts too: for premises that errs to the safe side (whether its
declarations are the translator's is a different question, answered by
`assumptions.retranslated`). A module without a source in the repository is a translation when
it is named `Gen`, as before.

Two rules that the derivation relied on are now checked:

- a `-- air2lean-premises:` marker in a loaded file that is not a translation is an error;
- a runtime module that imports a module outside `ZigLean` (or a gate-time generated one), or is
  itself a translation, is an error: `derive` stops at a runtime declaration and lists the
  module's mapping, so anything below it would be listed by nobody. No module does so today.

No premise, mapping or rule changed. Tests: `tests/roadmap/premises/test_premises.py`
(`test_translation_under_any_name`, `test_compiled_translation_under_any_name`,
`test_marker_outside_a_translation_fails`, `test_runtime_module_imports_only_runtime_modules`,
and the assertion on the moved lemma in `test_kernel_reviewed_gaps_are_indexed`).

## Consequences that are not in this change

- The `Assumptions` lists of `tutorials/allocation-failure`, `generic-containers` and
  `memory-safety` are hand-kept and must equal the derived file premises
  (`scripts/tutorials.py lint`). They lack PRF-02, TRU-02 and TRU-03, so the lint fails until
  they are extended.
- Receipts and claims whose theorems are over such translations gain the same premises when
  they are regenerated. This note has no kernel audit of the corrected compiled derivation;
  the row counts above are the source index's.
- `caller_obligations` resolves a module to `<root>/<module path>.lean` only. A fixture module
  whose source is elsewhere (`ThreadTuples.Gen` in `tests/roadmap/thread-tuples/`) has no file
  there, so its markers are not read by receipts; `compiled_graph` gets the path from the report.

## Open

- **Theorems without a row.** The 503 theorems of `Air2Lean/**` (`Sem`, `SemDrop`, `Renumber`,
  `CanonSem`, …) are loaded because proofs import them, and are neither rows, runtime modules
  nor excluded. Nothing reports that. Failure scenario: a theorem file placed in any directory
  that a root file imports is not indexed, not in the theorem universe
  (`scripts/theorem_universe.py`) and so not in the source scan of `scripts/no-sorry.sh`, unless
  it is under `ZigLean/` or `Proofs/`. Closing this needs `Air2Lean` in `theorem_roots` or in
  `excluded`, which is a change to `assurance/premises.json` and to the audited universe.
- **Markers in files the index does not load.** `tests/golden/**/Gen.lean` (28 files, 56
  markers) are translator output that no Lean file imports, so no theorem reaches them. Making a
  marker outside the loaded files an error needs an `excluded` entry for the goldens.
