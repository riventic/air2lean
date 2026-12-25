# Schedule exploration coverage and caps (Q03)

`scripts/diff-report.py compare` adds a `schedule_exploration` block to the schema-1 summary and prints one `SCHEDULES:` headline line. The block keeps two kinds of evidence apart:

| Counter group | Source | Meaning |
| --- | --- | --- |
| `observed_matching` | per-case `search` metadata from the differential runner | FIFO/DFS search that stops at the first execution whose result matches the native one. Reports searched and unsearched cases, `schedules_explored` (sum of `runs`), `max_runs`, status counts (`witness`, `exhausted`, `bounded`, `capped`), no-result branches, replayable witnesses, and the distinct `fuel` and `cap` values used. |
| `bounded_enumeration` | `scripts/schedules.py` receipts passed with `--schedule-receipts` (or `AIR2LEAN_SCHEDULE_RECEIPTS` in `scripts/diff.sh`) | DFS enumeration that does not stop at a match. Reports receipts, `schedules_explored`, complete/truncated runs, node-cap and prefix-cap hits, no-result branches, replay seeds (complete traces), verified replays, and the distinct `fuel`, `node_cap` and `prefix_cap` values used. |

`enumeration_receipts` gives each receipt's path, SHA-256, input index, limits, flags, distinct outcome count and `replay_seed_indices`. Any listed index can be replayed with `scripts/schedules.py replay --receipt <path> --execution-index <i>`. Before a receipt is counted, it is validated with the `schedules.py` checks against the current runner/runtime source fingerprints and input row. The report rejects stale, inconsistent or duplicate receipts, and receipts for examples outside the selection. Replay receipts count under `replays`, not as enumeration coverage.

## Caps never count as correspondence

- A case whose search status is `capped` cannot be a match. If the model value or panic would otherwise agree, the typed status becomes `search_cap` and the legacy bucket becomes `capped`. The case is therefore excluded from `exact_matches` and checked against `capped.txt` pins. Every capped case is listed in `capped_cases`, with its runs, cap and fuel.
- A `capped` search must have consumed its whole run cap (`runs == cap`). Other cap metadata is rejected as a setup failure.
- `scopes` has one entry per example/function. A scope is `capped` if any of its observed searches was capped or any of its enumeration receipts was truncated. `counts_as_correspondence` is true only when the scope has no blockers: every case is an exact match, no search is capped, no enumeration is truncated and no no-result branch was seen. If a scope is both `capped` and counted as correspondence, the report fails. `counts_as_correspondence` says nothing about a proof; `qualified` does (next section).
- The headline reports `correspondence_scopes`, `capped_scopes` and `qualified_scopes` separately.

All exploration is fuel-bounded. `exhausted` and `exploration_complete` refer only to the fuel-bounded oracle tree. They establish neither all-schedule nor fuel-independent correspondence.

## Does a theorem apply to what ran?

A scope is `qualified` when its cases all match and a present all-schedules theorem is about the program that ran. `scripts/theorem-inventory.py` (`applicability`) finds the theorems and `scripts/diff-report.py` puts them in the scope's `proofs`: `theorems` (name, module, hash of the statement, translation and its hash, and the build that elaborated it) and `problems`. A theorem of the committed list applies when all of these hold:

- its statement is about `Sched.run` of this function from the start memory `mem0`;
- its translation is of the Zig version and target that ran, and its body is the body that ran (a proof about a case translation `Gen/V…/H_…/Gen.lean` counts when the two files differ only in their namespace and profile line);
- each hypothesis is one that a run meets: data that the theorem quantifies over, the spawn policy `available`, the outcome in question, and an error other than `.stackOverflow`. Any other hypothesis is a problem;
- the generated theorem inventory records a successful build of it for this source.

A scope that lacks this has a blocker, and is not qualified:

| Blocker | Meaning |
| --- | --- |
| `proof_applicability_not_evaluated` | The tree has no list of theorems, so nothing was evaluated. |
| `no_all_schedules_theorem` | No listed theorem is about this function under every schedule. |
| `theorem_not_applicable` | There is one, but a condition above fails. `proofs.problems` says which, such as a theorem without a current result. |

A run needs the generated inventory of its own tree: `python3 scripts/regen.py --only inventory` builds the listed theorems and records it. A fetched copy (`scripts/generated.py fetch --group theorem-inventory`) counts only when it was made from the same theorem list and sources. Without a current one each scope with a theorem says `theorem_not_applicable`, as in CI's differential job. The summary's own `qualified` stays `false`: qualified functions are not a proof of the translator or of the native code.

`python3 scripts/accounting.py qualified --summary FILE --scope EXAMPLE.FUNCTION` checks a committed summary against the present tree ([host accounting](host-accounting.md#qualified-functions)).

## Reduction

The report has `reduction: {technique: none, soundness: not_proved}`. Every counted schedule was executed. No partial-order, sleep-set or symmetry reduction is used. Proofs that such reductions are sound remain out of scope as research work. Until such a proof exists, no reduction can shrink the reported coverage.

## Validation

```sh
python3 tests/roadmap/schedule-caps/test_exploration.py
```

The test uses synthetic reports and receipts, mocks the model process and needs no compiler. Its positive controls cover witnesses, complete enumeration, replays and the CLI headline. Its negative controls cover capped value and panic matches, mixed scopes with a capped case, truncated enumeration, bounded no-result branches, inconsistent cap runs, and stale, foreign or inconsistent receipts.
