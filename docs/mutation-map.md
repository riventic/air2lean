# Mutation map (Q02)

`assurance/mutation-map.json` maps every [ROADMAP.md](../ROADMAP.md) register ID to the
negative tests and designated semantic mutants that show the feature's wrong behaviour is
detected. A feature cannot close on positive examples alone: a `complete` row needs at least
one negative test, at least one designated mutant, and a mutant for every category it declares.

## Entries

```json
"T01": {
  "categories": ["profile-selection"],
  "negative_tests": [{"path": "tests/roadmap/profiles/test_golden_pipeline.py",
                      "anchor": "def test_unknown_profile_name_is_rejected"}],
  "mutants": [{"name": "profile-name-unchecked", "category": "profile-selection",
               "path": "tests/roadmap/mutation-map/mutants.py"}],
  "note": "optional"
}
```

- `categories`: the mutant categories this requirement is sensitive to. Each one needs a
  mapped mutant of that category; a missing one fails a `complete` row and is reported as a gap
  for any other row.
- `negative_tests`: a repository file and a literal anchor inside it (a test definition, a
  rejected-input assertion or an expected error message).
- `mutants`: one category each, from `forwarding`, `layout`, `operand-order`,
  `failure-cleanup`, `profile-selection`, `invariant-transfer`, or `other`. A mutant must exist:
  - `scripts/mutate.sh`: the name is a mutation label (`echo "== mutation (m)"`) that is also
    listed in `scripts/mutation-shards.txt`;
  - `tests/roadmap/mutation-map/mutants.py`: the name is a key of its `MUTANTS`;
  - any other file: the name is a quoted string literal in it, or, for an inline mutant without
    a name (for example the tuple-order rewrite in `tests/roadmap/thread-tuples/check.sh`), the
    entry's `anchor` is the mutated text.

## Checker

```sh
python3 scripts/mutation-map.py check          # exit 0 ok, 1 problems, 2 unreadable inputs
python3 scripts/mutation-map.py check --json   # problems, per-category mutants, gaps
```

`check` fails when the map's IDs differ from the register, a reference is missing, a `complete`
row lacks evidence, a `scripts/mutate.sh` or `mutants.py` mutation is mapped to no ID, or one of
the six categories has no mutant anywhere. It prints the mutants per category and one `gap` line
per incomplete row that lacks negative tests, mutants or a declared category. Classification
comes from ROADMAP.md, so promoting a row to `complete` fails until its evidence is mapped. Every
designated mutant outside `mutants.py` must also have a recorded kill (below); a `complete` row
may not rely on a mutant whose kill is `unrecorded`.

## Python-side mutants

`tests/roadmap/mutation-map/mutants.py` holds mutants for checks that are Python code: profile
and schema selection (`scripts/normalize-generated.py`), float-semantics selection
(`scripts/float-semantics.py`), release host metadata (`scripts/compat.py`), transfer of trust
violations through theorem dependencies (`scripts/assumptions.py`), the ROADMAP header check
(`scripts/support-matrix.py`), unclassified and stale-override inventory rows and rejected std
model table rows (`scripts/coverage.py`), non-standard evidence axioms in the external
contract report (`scripts/external-contracts.py`), stale check results and over-broad schedule
claims in the theorem inventory (`scripts/theorem-inventory.py`), probe profiles of another
optimize mode (`scripts/build-modes.py`), automation limits classified as counterexamples
(`scripts/counterexample.py`), evidence from a CI job on another host
(`scripts/target-matrix.py`), hidden compiled-mode source gaps and unmapped runtime modules
(`scripts/premises.py`), and pull-request runs, masked failures and ledger entries without a
reviewed revision in release records (`scripts/release-record.py`), untyped
host differences and unpinned model exclusions in differential accounting (`scripts/diff-report.py`),
and a dropped asm fault-condition premise (`scripts/claims.py`), the perf-budget gate
(`scripts/perf-budgets.py`), safe publication (`scripts/safe-output.py`), upgrade qualification records
(`scripts/qualify-upgrade.py`), schedule-cap accounting (`scripts/diff-report.py`), the AIR validator
and trust report (`scripts/validate-air.py`, `scripts/trust-report.py`), the ABI probe
(`scripts/abi-probe.py`), the Q01 generator's type checker and evaluator
(`tests/roadmap/fuzz/zig_gen.py`), the native/wasm32 relation (`scripts/wasm-correspondence.py`)
the C front-end record (`tests/roadmap/c-frontend/run.py`) and the fail-closed gates of fast math
(F03: the tested sources of `scripts/build-modes.py`; the mutants of the region analysis are
`tests/roadmap/fast-math/mutations.py`). Each one replaces one exact anchor, compiles the result under the
script's own path, swaps it into the loaded regression test module and runs only the named
killing tests. The control (unmutated) must pass those tests. The mutant is killed only by an
assertion failure. A test error such as a crash does not count.

```sh
python3 -B tests/roadmap/mutation-map/mutants.py           # all; exit 1 if any survives
python3 -B tests/roadmap/mutation-map/mutants.py --list
PYTHONDONTWRITEBYTECODE=1 python3 tests/roadmap/mutation-map/test_mutation_map.py
```

All three run in CI ("Mutation map and Python-side mutants"). The other Lean/Zig mutants the
map names (`tests/roadmap/*/check.sh`, `mutations.py`) stay in their own gates, which report
their kills to the ledger below.

## Lean-side fixture mutants

A fixture whose check elaborates retained Lean (`tests/roadmap/{pointer-width,futures,env-boundaries}/mutations.py`)
builds one mutated copy of its translation (or of its scripted client instance) per mutant below the
check's work directory and runs the fixture's own proofs or runtime schedules on it. `scripts/lean_mutant.py`
holds the shared steps: `edit` (each anchor occurs exactly once), `build_gen` (an invalid mutant aborts the
run) and `reject`, which accepts a kill only when Lean fails, every error lies in the checked file and each
declaration the mutant must break contains an error; a runtime mutant is killed only by the named `require`
message. A mutant that passes or fails for another reason aborts the check: a survivor is a finding.
The seeded mutants of the generated loop invariants (`tests/roadmap/loop-tactics/<fixture>/mutants.json`,
P09) follow the same rule in `tests/roadmap/loop-tactics/invgen_mutants.py`: the mutated `Inv.lean`
must elaborate and the proof must fail inside the mutant's named theorems.

These runners also report kills of mutants that are not edits of a retained translation:

- `tests/roadmap/packed-casts/check.sh` (L07): each line of `expected/wrong.txt` is the result of a
  wrong model of a cast. Put in place of the model's line of that name, it must fail the comparison
  with the retained native observation. The mutant's name is the line's name and its map entry's
  `anchor` is the line.
- `tests/roadmap/air-semantics/test_lean.py` (V01, V02): the named one-operator changes of the AIR
  a committed certificate embeds (`MUTATIONS`), each rejected in its function's theorem; a guessed
  motive order of a recursive clique; and the wrong canonical functions of `CanonBinding.lean`
  (`BINDING_MUTANTS`), which the native bindings must not bind.
- `tests/roadmap/air-semantics/mutations.py` (V01, V02): mutants of the translator's own sources,
  each applied in a check tree (`scripts/check-tree.py`), where the mutated module must still build.
  `sem`: one changed arm of the interpreter `Air2Lean/Sem.lean` per mutant, over every family of
  arms (arithmetic in each overflow mode, division, bit and boolean operations, comparisons,
  casts, optionals and error unions, memory, control flow, calls). `SemArms.lean`, which states
  the meaning of each instruction kind on concrete inputs, must fail the checks the mutant names;
  for the arms a committed certificate exercises, `Proofs/<Ex>/AirCert.lean` must also fail in the
  named theorems. `canon`: one mutant per Canon rewrite without a preservation theorem, which
  drops the condition that makes the rewrite meaning-preserving; `CanonRewrites.lean` holds a raw
  function per rewrite on which that condition decides the result.
- `tests/roadmap/air-semantics/start_mutations.py` (V01, V02): mutants of the interpreter's memory
  at program start (`Air2Lean/SemGlobals.lean`): one per rule about the bytes of an initial value,
  the blocks, `extern` and `threadlocal` globals. Each must fail the `init.*`, `global.*` or
  `bound.tls.*` checks of `SemArms.lean` that it names.
- `tests/roadmap/air-semantics/future_mutations.py` (V01): mutants of `Io.async`, of `await` and `cancel`, of the
  value of an `Io.Future`, and of its task in the interpreter's dispatcher (`Air2Lean/SemTree.lean`). Each must fail
  the `bound.future.*`, `bound.arg.future.*` or `handle.mem.future.*` checks of `SemArms.lean` that it names.
- `tests/roadmap/air-semantics/exact_mutations.py` (V01): mutants of which `div_trunc` is a float `@divExact` with
  safety (`Air2Lean/Air/ExactDiv.lean`). Each must fail the `float.div.*` checks of `SemArms.lean` that it names.
- `tests/roadmap/air-semantics/weak_cas_mutations.py` (V01): a weak compare-exchange that never fails spuriously, in
  the interpreter. It must fail `atomic.cas.weak.spurious` of `SemArms.lean` and `push_loop12_body` of
  `Proofs/Atomics/AirCert.lean`.
- `tests/roadmap/air-semantics/asm_mutations.py` (V01): mutants of the interpreter's assembly blocks
  (`Air2Lean/SemAsm.lean`, `Air2Lean/SemAsmIsa.lean`). Each must fail the `asm.*` checks of `SemArms.lean` that it
  names.
- `tests/roadmap/air-semantics/copy_mutations.py` (V02): mutants of the read-only copies that a certificate has a
  rule for (`Certificate.localsReason`). Each must fail the checks of `CopyReasons.lean` that it names.
- `tests/roadmap/air-semantics/env_mutations.py` (V01): mutants of the interpreter's steps on a program's environment
  (`Air2Lean/ProgramEnv.lean`; `Air2Lean/Sem.lean` §Steps on the program's device): the declared device and blocks, the
  accesses and addresses, and the answers of the operating system. Each must fail the checks of `SemEnvArms.lean` that
  it names.
- `tests/roadmap/air-semantics/carry_mutations.py` (V01): mutants of the values carried as bytes, in the
  interpreter's arms and in the pass that writes the translator's decision out (`Air2Lean/SemCarry.lean`), and of the
  words that `undefined` pointers read (`Air2Lean/SemUndefPtr.lean`). Each must fail the `carried.*`, `carry.*`,
  `words.*`, `undef.*` or `fn.undef.*` checks of `SemArms.lean` that it names.
- `tests/roadmap/air-semantics/indirect_mutations.py` (V01, V02): mutants of the function that a
  call through a pointer runs, and of the calls that are outside (`Air2Lean/SemIndirect.lean`), and of the
  C-ABI conversions of a call (`Sem.abiConv`, `Sem.callFn`), and of the calls of the environment's functions
  (`Sem.openCall`). Each must fail the `fn.*`, `abi.*`, `ab.*` or `open.*` checks of `SemArms.lean` that it names.
- `tests/roadmap/air-semantics/indirect_certificates.py` (V01, V02): changes of the generated calls
  through a pointer (`tests/roadmap/indirect-calls`): another function in an arm, an arm dropped,
  another address, an address inside a function, a call at an address that is no function; and of the
  C-ABI conversions (`tests/roadmap/extern-abi/air-fnptr`): a conversion, its alignment or its sentinel
  dropped, another sentinel, a null result admitted; and of the calls that the environment answers
  (`tests/roadmap/interfaces`): no call, two calls, another pointer, other arguments. The
  certificate must fail, first at the step theorem of the changed function.
- `tests/roadmap/air-semantics/copy_certificates.py` (V02): a changed local of a copied slice in the generated code of
  `sliceContainsSlice` of `FixedBufferAllocator`; its certificate must fail at the step theorem.
- `tests/roadmap/air-semantics/width_certificates.py` (V02): changes of the generated item pointers, bounds checks, slices and
  copies at 32-bit pointers (`tests/roadmap/pointer-width`, `tests/roadmap/extern-abi`,
  `tests/roadmap/air-semantics/narrow`): an unsigned for a signed index, the other direction, another item size, another
  count, no check of the lengths of an `@memcpy`, another slice. The certificate must fail at the step theorem of the changed function.
- `tests/roadmap/air-semantics/const_certificates.py` (V02): the generated code of constant operands: an `undefined`
  pointer without its word, two words in the other order; in a store by bytes a defined byte for an `undefined` one,
  fewer undefined bytes, another value or lane, and the canonical NaN for the constant's own, also in a `@memset`; in
  a constant carried as bytes the same and another error. The certificate must fail
  at the step theorem of the changed function.
- `tests/roadmap/air-semantics/cast_certificates.py` (V02): changes of the generated casts of arrays, `extern` structs
  and slices: another order of the items, defined padding, another byte order, other bits of a NaN, no check of the
  alignment, an error lost in a coercion, a null item as the payload zero, an error of any set, its code in another byte
  order. The certificate must fail at the step theorem of the changed function.
- `tests/roadmap/air-semantics/vector_certificates.py` (V02): changes of the generated operations on vectors: another
  order of the lanes of a constant or of a `@select`, another `@reduce` of floats, a store to another lane, width or
  stride; and of flagged float operations: other operands, no observed result, another operation. The certificate must
  fail at the step theorem of the changed function.
- `tests/roadmap/air-semantics/operand_certificates.py` (V02): changes of the generated `==` of optionals: another
  operand, another constant. The certificate must fail at the step theorem of the changed function.
- `tests/roadmap/air-semantics/os_certificates.py` (V02): changes of the generated calls of the OS rows
  (`tests/roadmap/air-semantics/osrows`): other operands, flags or target, another row, a dropped result or call,
  another error numbering. The certificate must fail at the step theorem of the changed function.
- `tests/roadmap/air-semantics/open_certificates.py` (V02): changes of the calls that the environment answers with
  every kind of value (`tests/roadmap/air-semantics/opencalls`): a field, a tag, a payload, an item or a result
  changed or dropped. The certificate must fail at the step theorem of the changed function. An environment without
  an answer, or with its operands in another order, must fail at the theorem that states its answer.
- `tests/roadmap/air-semantics/taken_certificates.py` (V02): changes of the generated calls of a registry model
  behind a pointer (`tests/roadmap/callbacks`: another argument, the model behind another address, the call dropped;
  in `takencalls`: the argument of a model without a result); each must fail the step theorem
  of the changed function. A certificate whose models have no answer, or whose model has another function type than
  the program's, must fail at the theorem that states it.
- `tests/roadmap/air-semantics/future_certificates.py` (V02): changes of the generated futures
  (`tests/roadmap/futures`): another argument of the task or of the caller's own run, `cancel` for `await`, the await
  of another future (step theorem), another worker or a dropped result in the dispatcher (`dispatch_<fn>_future`). A
  certificate with another result type for a worker, another error set for a task, or a target without its record, must fail at its own theorem.
- `tests/roadmap/air-semantics/spawn_certificates.py` (V02): changes of the generated spawns that capture values with
  parts (`spawnargs`): another field, also of a nested struct, a dropped optional, another union (step theorem), another
  captured value in the dispatcher (`dispatch_<fn>`). A certificate with a target for a union whose payload is undefined,
  or for another worker, must fail at `target_<fn>`.
- `tests/roadmap/air-semantics/chain_mutations.py` (V02): mutants of the chain from the exported function to the
  canonical one (`Air2Lean/CanonStep.lean`, `Air2Lean/CanonChain.lean`): a link without its condition. A proof of
  `CanonChain.lean` must fail.
- `tests/roadmap/air-semantics/loop_certificates.py` (V02): changes of generated loops (another item of an
  array, another end in a bound check that the AIR does not have, another term of a sum after a `try`), of a
  call through a pointer that no function fits, and of labelled switches (another selector at the entry, at a dispatch
  or at an exit to the outer switch, a selector not written, a dispatch that repeats the wrong switch, another range).
  The certificate must fail, first at the theorem that is named.
- `tests/roadmap/air-semantics/asm_certificates.py` (V02): changes of generated assembly blocks (another block's
  definition, exchanged arguments, no fault, no aliasing guard, another store, one environment read for two) and of the
  certificate's table of answers (`Program.asm`: no row, or another definition). The certificate must fail, first at
  the theorem named.
- `tests/roadmap/sc-order/mutations.py` (C10): mutants that put an SC floor back into
  `ZigLean/Mem/Thread.lean` (docs/architecture-audit/2026-12-21-sc-floors-mixed-orders.md) or make
  the `unordered` load or store of `ZigLean/Mem/Unordered.lean` stronger or weaker (`MODEL_MUTANTS`:
  the mutated text of the two modules is elaborated together with `Sc.lean`), of `Sc.lean`'s
  two oracles (the sequentially consistent interleavings and the axiomatic RC11 oracle) and of its
  observation check. A mutant is killed by a failing named
  `#guard`, or by a wrong observation (`BAD_OBSERVATIONS`) that it accepts and the unmutated check
  rejects.
- `tests/roadmap/sc-order/mutants/*.zig` (C10, `check-store-buffer.sh`): `store_buffer.zig` with weaker
  orders, or with a read before the join. The proofs over every schedule must fail on each mutant's
  translation, and `StoreBuffer/Mutant/*/Fails.lean` has a kernel-checked schedule that gives 0 or a
  data race.

A research row has mutants only for code that exists. Where a row is a design without an
implementation (F02), or the mutants cover only part of it (C10, F03, V01, V02), the entry's
`note` says so and names the mutants that are due with the implementation.

### Tables of Lean mutants

A fixture whose mutants are builds of its own modules states them as data: `tests/roadmap/<fixture>/mutants.py`
holds one `MUTANTS` table (its form: `scripts/fixture_mutants.py`), an entry naming the edits, the module that must
reject the mutant, texts that the error must contain, and a group. `scripts/fixtures.py mutant` judges each one.

```sh
bash tests/roadmap/alloc-arena/check-mutants.sh                    # every mutant, one after another
bash tests/roadmap/alloc-arena/check-mutants.sh --group alloc-1    # as one CI step runs them
bash tests/roadmap/alloc-arena/check-mutants.sh --only NAME --only NAME --jobs 2
```

Run it under `scripts/build-guard.py`; the `--jobs` mutants (default 1) share that guard's memory. The
fixture's `check.sh` does not run them. Each group is a CI step, so a fixture unit of its own
([ci.md](ci.md#full-build)): the units are admitted, measured and run again one by one, and independent
mutants run at the same time. A group should take at most about 20 minutes, with the
expensive mutants spread. `tests/roadmap/fixture-mutants/test_fixture_mutants.py` fails unless the steps run
every mutant of every table exactly once and every edit applies to the committed sources. An entry is bound
to its own record ("What a record is bound to"), its group included.

## Kill evidence

`assurance/mutation-kills.json` records, for each `scripts/mutate.sh` mutation and each
designated fixture mutant, the regression that killed it: `{"kind": "diff", "target":
"<example>"}` (the differential test of that example reported a mismatch or an eligible count
change), `{"kind": "proof", "target": "<module>"}` (`lake build <module>` failed with a Lean
error, possibly in a dependency such as `ZigLean.Conc.Lemmas`), or `{"kind": "check", "target":
"<path>"}` (a `tests/` or `scripts/` file that a `.github/workflows/*.yml` step names, so a
hyphenated fixture such as `tests/roadmap/big-endian/check.sh` can be the killer), plus the hash of
what the kill is bound to (below). A `mutate.sh` mutation's key is its label; a fixture mutant's key is
`<path>#<name>` (the map entry's path and name). `check` fails when a designated mutant has no recorded
kill, the killing example, module or check does not exist (or the check is run by no workflow),
the hash differs (the mutant or its harness was edited after its kill was recorded), or the ledger names
a mutant that is no longer designated. A survivor can never be recorded. A mutant no CI check
runs may carry `{"unrecorded": reason}` instead of `killed_by` (a script that only writes patches, for
example): `check` lists it as a gap, and a `complete` row relying on it fails.

### What a record is bound to

A record has exactly one of two fields, and `check` rejects the one that does not belong to its mutant:

- `entry_sha256`: a fixture mutant whose name is the key of exactly one entry of a *mutant table* in a
  Python file: a module-level assignment of a dictionary literal in which every key is a string literal.
  The hash covers the entry, the statement that holds it, and the harness: the syntax of the rest of the
  module without the entries of the other designated mutants. So an edited or added designated mutant
  changes no other record. A changed helper, constant, import or runner in that file makes every record of
  the file stale. Comments, layout and docstrings are not covered. The entry of a mutant that something
  outside it names (another entry, a list of names), of one that binds a name with `:=`, and of one that is
  not designated stays in the harness: other mutants may depend on it.
- `block_sha256`: everything else. For a `mutate.sh` mutation the hash covers its text in `mutate.sh`. For
  any other fixture mutant (made by a loop, named by two tables, in a table with `**` or a computed key, with
  an entry that reads a mutant table, in a shell script or a Lean file) it covers the whole file at `path`, so any edit there needs a new run.

Neither hash covers what the file uses from elsewhere: local modules it imports (`scripts/lean_mutant.py`),
the check script that runs it, the mutated source and the fixture's proofs. The CI run of the check covers
those. `entry_sha256` also relies on the runner to attribute each kill: mutants that one run applies together
(`BIT_MUTANTS` of `air-semantics/test_lean.py`) must each fail in a theorem of their own.

Fixture runners report a kill only after their own classification: `scripts/mutation_kill_log.py`
(`killed(path, names, check)` from Python, or `python3 -B scripts/mutation_kill_log.py --check
CHECK MUTANT_FILE NAME...` after a check that must reject the mutants, for example a Lean file of
`fail_if_success` mutants) appends `<path>#<name> killed check <check>` to
`AIR2LEAN_MUTATION_KILL_LOG` and does nothing when it is unset.

```sh
AIR2LEAN_MUTATION_KILL_LOG=kills.log scripts/mutate.sh        # also per shard (heavy)
AIR2LEAN_MUTATION_KILL_LOG=focused.log scripts/mutate.sh --only au  # one label and its controls, without shard settings
python3 scripts/mutation-map.py kills record --log kills.log  # merge killed mutations into the ledger
python3 scripts/mutation-map.py kills record --log kills.log --at COMMIT  # the log was made on COMMIT
python3 scripts/mutation-map.py kills verify --log kills.log  # fail unless each was killed by the recorded regression
python3 scripts/mutation-map.py kills rebind                  # block_sha256 records of table entries to entry_sha256
```

With `--at`, `record` compares the hash of each mutant at COMMIT with that of the working tree. It records
the mutants for which they agree, names the others as errors and exits 1. Without it, the log must come from
the working tree. `rebind` serves records made before a mutant had an `entry_sha256`, for example on a branch
that is merged later. It looks up the file content with the recorded `block_sha256` in the working tree and
the history of HEAD, and converts the record only if that content gives the current `entry_sha256`: the
same mutant was killed by the same harness. Other records stay stale; `rebind` names them and exits 1.

`mutate.sh` appends one line per mutation it runs (`<label> killed|survived diff|proof <target>`);
running a fixture's CI check with the variable set appends its fixture kills the same way.
`record` refuses a log with a survivor; the CI mutation shards run `verify` on their own log, so a
mutant that survives or is killed by something else than the recorded regression fails the job.
`mutate.sh` aborts as a setup failure, never reporting "killed" or "survived", when a mutation
changed none of the sources it may edit. Differential kills of host-dependent functions
(`tests/diff/<ex>/host.txt`, e.g. `floatops` for mutation (d)) count only on the reference host
(Linux x86_64); on another host their mismatches are host differences. The (d) and (i) kills were
recorded in the `linux/amd64` local-ci container (emulated on Apple silicon).
The ledger is evidence of what was run when it was recorded; it is not rechecked offline
beyond that hash, so a change to the mutated Lean source alone is caught by the CI shards, not by `check`.

## Scope

Coverage is per register ID and category, not per pipeline stage. Most incomplete rows still
list gaps (`check` prints them). `other` mutants count as designated mutants but cover no
category.
