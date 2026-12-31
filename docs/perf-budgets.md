# Translation and proof performance budgets

Status: **recorded** (Linux x86_64 reference platform, the `neo` build host, 36 workloads:
18 on 0.15.2/0.16.0 and 18 on 0.17.1; see Rebaseline 2026-11-25). The gate has three
modes: the strict reference-platform limits, a portable mode with generous limits that CI runs
on any runner, and a normalized mode that also gates proof time on any machine (see Gate).

## Workloads

`assurance/perf-budgets.json` lists representative real modules. Each one is a
committed golden AIR set, the example's committed proof modules, and a reference
translation (`reference_gen`).

Golden AIR folders are comparison artifacts. `scripts/check.sh` compares fresh dumps
against them after normalization, so a shared `tests/golden/<ex>/air` folder plus a
`tests/golden/<version>/<ex>/air` overlay can mix Zig versions and profile schemas.
The translator rejects mixed sets ("mixed AIR profiles"). Each workload therefore
lists only folders that form one uniform set: one `zig_version`, schema and profile,
declared as `air_zig_version`. `validate` (in CI) and `record` both refuse a mixed
or mismatched set.

| Workload | AIR | Reference translation | Why |
| --- | --- | --- | --- |
| `basic` | shared (0.15.2) | `Proofs/Basic/Gen.lean` | small scalar functions, several proof modules |
| `slices` | shared + 0.15.2 overlay | `tests/golden/0.15.2/slices/Gen.lean` | slice/pointer memory model, separation proofs |
| `layout` | 0.16.0 export (schema 12) | `Proofs/Layout/Gen.lean` | largest AIR set (51 files), struct/error-union layout |
| `vectors` | shared (0.16.0) | `Proofs/Vectors/Gen.lean` | SIMD lanes (31 files) |
| `variants` | shared (0.15.2) | `Proofs/Variants/Gen.lean` | tagged unions, optionals |
| `floatops` | shared (0.15.2) | `tests/golden/0.15.2/floatops/Gen.lean` | floats with `--float-semantics compiler-rt` |
| `threadsync` | shared (0.15.2) | `tests/golden/0.15.2/threadsync/Gen-darwin.lean` | thread/mutex/wait-group models, concurrency proofs |

Eleven more golden examples were added with the same shape (`asm`, `atomics`, `errors`,
`floatconv`, `floats`, `iogroup`, `options`, `pointers`, `recursion`, `sync`, `threads`),
for 18 workloads on 0.15.2 and 0.16.0. `sync` translates the complete x86_64-linux goldens
(`tests/golden/0.16.0/sync/air-linux`), whose translation is `Proofs/Sync/Gen.lean`. Until
2026-12-26 it took the shared folder, which lacks seven of the 33 files (`rwLockSnapshotPair` among
them), and so had no reference. Its limits are still those measured on the 26 files, until the rebaseline.

**Proof modules.** `proof_modules` is closed under imports: `validate` fails when a listed module
imports a `Proofs` module that no workload lists, because its time would not be measured. A
module that several workloads import belongs to one of them. `scripts/perf-budgets.py modules
--write` adds what is missing. A module listed after the baseline has no limit yet:
`budget.proof_modules` names the ones the baseline timed, `record` builds exactly those, so the
recorded limits stay comparable, and `record --rebaseline` builds all of them.
`waiting_proof_modules` counts the modules without a limit (60 on 2026-12-26). `validate` demands the
exact number, `modules --write` and `baseline` only lower it, and `output-changes` refuses a number
above an earlier one; only `record --rebaseline` accepts more, because it measures them, and `baseline`,
which gives them their limit and refuses to leave more modules waiting than before. So a proof module that
is new or renamed in a listed module's imports needs a rebaseline of its workload in the same change.

**Zig 0.17.1, the default version.** The committed 0.17.1 goldens are overlays (only the files
that differ from the shared folder after normalization), so most do not form a uniform 0.17.1
set. The 18 `<ex>-0.17.1` workloads therefore translate the `perf-budgets` fixture's exports
(`tests/roadmap/perf-budgets/exports.json`, `scripts/fixture-exports.py`): every example that
supports 0.17.1 (`threadsync` is 0.15.2 only) plus `lists`, exported with the patched 0.17.1
compiler for `x86_64-linux` and the baseline CPU, with the filters `scripts/check.sh` uses
(`examples/<ex>/filter`, `filter-0.17.1`; a test keeps them equal), the example's `closure`
and its `translate.args`. The lock pins the exporter, the examples' sources and every file, so a stale
export fails `fixture-exports.py check` (preflight). Each translation equals the committed one
that `scripts/check.sh` compares on Linux (`tests/golden/0.17.1/<ex>/Gen.lean`, else
`Proofs/<Ex>/Gen.lean`), which is the workload's `reference_gen`. With the std callees in the
export, `lists` is a workload too, and `lists-0.17.1` carries the `Proofs.Lists` proof modules.
The other 0.17.1 workloads carry none: the proof phases build the committed `Proofs/<Ex>`
modules, the same for every Zig version, and the example's older-version workload measures
them already (a test requires that each example's proofs are measured by exactly one workload).
The proofs of the four 0.17.1 translations that differ from `Proofs/<Ex>/Gen.lean` (`floatops`,
`layout`, `lists`, `sync`) are built only in a check tree, which `record` does not measure.

The golden AIR is legacy schema 11 (no target profile), so the translation step does
not depend on the host. `layout` and `asm` are the exceptions. `layout`'s goldens are
per-version schema-12 exports (the translator rejects integers with padding bits in memory under
a profile that names no backend; docs/architecture-audit/enc-exactness.md), translated with
their own profile, and so are the 0.17.1 exports. `asm`'s golden AIR is schema 12 with a fixed
`stage2_llvm` profile (the translator accepts an asm instruction only for a backend shown to
assemble it, `Air2Lean/AsmBackends.lean`). The proof phases build the committed `Proofs/<Ex>` modules
(the reference-host 0.16.0 translation where it differs from the golden AIR). Those
modules are proof workloads, not outputs of the measured translation.

## Phases

`scripts/perf-budgets.py record` measures, per workload:

| Phase | Measured | Source |
| --- | --- | --- |
| `parse`, `normalize`, `check`, `emit` | wall time, median of warm runs | `air2lean --timing-json` |
| `translate.cold` | wall time, peak RSS of the first translator process | `wait4` |
| `translate.warm` | median wall, max peak RSS of `--repeat` further runs | `wait4` |
| `elaborate` | `lake env lean` on the freshly emitted Lean | `wait4` |
| `proof.cold` | `lake build` of the example's proof modules after deleting only their build outputs | `wait4` |
| `proof.warm` | the same build again (up-to-date trace check) | `wait4` |

It also records the emitted file's size and SHA-256, and `matches_reference`.
`matches_reference` means the definitions are byte-identical to `reference_gen`,
ignoring only the first-line `-- air2lean-profile:` record, as in
`scripts/normalize-generated.py`. A workload fails if repeated runs emit different
bytes. `baseline` refuses a workload whose output does not match its reference.

`air2lean --timing-json PATH` writes `{"schema": "air2lean-timing/1", "files",
"functions", "input_bytes", "output_bytes", "phases_ns": {read, renumber, parse,
normalize, check, emit, write}}` after a successful run. The path must differ from
`-o`. Times are monotonic
nanoseconds summed over files; `check` includes the program-level checks. The flag
only observes the stages. Pure stages run in the same order and the Lean output is
unchanged. `tests/roadmap/perf-budgets/timing_cli.py` (built translator only) checks
on every workload that output is byte-identical with and without the flag, and
that it matches the reference translation.

Limits:
- Peak RSS is the kernel high-water mark of the largest single process in a step,
  including reaped descendants (`lake` → `lean`). It is not a sum.
  `scripts/build-guard.py` reports the sampled sum.
- "Cold" proof builds remove only the selected modules' `.olean`/`.ilean`/trace/IR
  outputs. `ZigLean` and other dependencies stay built: `record` first builds the modules
  (unmeasured), so a stale dependency is not timed as part of the cold build. The proof builds run with Lake's
  artifact cache off (`LAKE_ARTIFACT_CACHE=false`; `scripts/build-guard.py` turns it on under
  `AIR2LEAN_CAS_DIR`), and `record` fails a workload whose cold build did not write each
  module's `.olean` anew: a restored output would time the cache, not the proof.
- `translate.cold` is the first process start of the run. The OS file cache is not
  flushed.
- Times depend on the host. A budget applies only on its `reference_platform`
  (system and machine). The gate reports `platform-mismatch` elsewhere.

## Recording (heavy; one serial lane)

Run the whole suite once under the shared build lock (`docs/build-budgets.md`), alone
(`--exclusive`: the guard otherwise admits other workloads within the memory budget).
While it waits, no new workload is admitted, so `--lock-wait` only needs to cover the longest
running workload. The guard sets `LEAN_NUM_THREADS=1` and `AIR2LEAN_GUARD_MODE`, and `record`
refuses to run without the first or with a shared admission. Start from a clean tracked tree:

```sh
export AIR2LEAN_BUILD_LOCK="$HOME/.cache/air2lean/build.lock"
python3 scripts/build-guard.py --cwd "$PWD" --profile perf-budgets --phase proof --exclusive \
  --lock-wait 7200 --cache unspecified --timeout 14400 --rss-mib 12288 \
  --report /tmp/air2lean-perf-guard.json --log /tmp/air2lean-perf-guard.log \
  -- python3 scripts/perf-budgets.py record --out /tmp/air2lean-perf.json
python3 tests/roadmap/perf-budgets/timing_cli.py
python3 scripts/perf-budgets.py baseline --measurement /tmp/air2lean-perf.json
python3 scripts/perf-budgets.py gate --measurement /tmp/air2lean-perf.json
```

`record` first runs `lake build ZigLean air2lean` (`--no-build` skips it). It writes
the measurement JSON and a step log next to it (`.log`). `--workload ID`
(repeatable), `--repeat N` (default 3), `--skip-elaborate` and `--skip-proof`
narrow a run. A gate run with skipped phases fails `missing-phase` against a full
baseline.

`baseline` refuses a measurement from a dirty tracked tree, with failed workloads,
with skipped phases (`--skip-elaborate`/`--skip-proof`), or without
`LEAN_NUM_THREADS=1`. It writes per-phase limits
`max(baseline × ratio, baseline + slack)` using the file's `tolerance` classes:

| Class | Phases | Time | Peak RSS |
| --- | --- | --- | --- |
| `translator` | parse/normalize/check/emit, translate.* | ×2.0 or +0.25 s | ×1.5 or +64 MiB |
| `lean` | elaborate, proof.* | ×1.5 or +10 s | ×1.3 or +256 MiB |

After a full baseline it sets `"status": "recorded"` and `reference_platform`.
Commit the updated file together with the measurement's revision.

## Rebaseline procedure

A budget is rebaselined when a workload's output, AIR, reference translation or proof modules changed
for a reason that is not a regression (`output-changed` with preservation evidence; the list is
`python3 scripts/perf-budgets.py stale`, static, no measurement: each workload whose inputs differ
between its recorded `revision` and HEAD, with the commands below for exactly those workloads). A
changed number is never edited by hand.

1. **Evidence first.** Per workload, the new output equals its reference translation
   (`matches_reference`; `timing_cli.py`; `scripts/gen-integrity.py check`), and each merged change
   behind it has a row in `output_evidence` ("Changed outputs"): `accept-output` checks both, and
   `baseline` refuses a changed output that was not accepted. A diff that no merged change explains
   is a regression, not a rebaseline.
2. **Host.** The reference platform (`reference_platform`: Linux x86_64, the `neo` build host), in a
   clean tracked tree at the revision to be recorded, with no load outside the build guard: neither
   a shared runner nor unguarded checkers. The load average is not the criterion (waiting for it
   wasted three hours on 2026-11-26); the calibration is.
3. **Calibration check.** Time `Calibration.lean` alone under the exclusive guard (`lake env lean
   tests/roadmap/perf-budgets/Calibration.lean`, three runs, median, about 10 s each). Record only
   if the median is within 5% of `calibration.baseline_seconds` (7.474 s) and the three runs spread
   less than 5%. Otherwise stop: absolute times from a loaded host loosen every limit by the load
   factor (11.73 s calibration would loosen them 1.6-fold).
4. **Record.** The command of "Recording" with `--rebaseline --per-module` and one `--workload ID` per stale
   workload (a partial record keeps the other workloads' unit); `--repeat 3` (the default) warm
   translator runs. `record` takes the calibration of the same run, so a drift during the run shows
   in the `runs` list; the run's calibration median must again be within 5% of the step 3 value.
5. **Derive.** `baseline --measurement M.json --workload ID…` writes the limits, never by hand:
   times are the medians (translator phases) or the single cold build (proof phases, so far one
   sample per workload and module) of the record, converted to `max(baseline x ratio, baseline +
   slack)` with the `tolerance` classes above, and `baseline_ratio`/`max_ratio` against the
   calibration of the same run. `baseline` refuses a dirty tree, an unserialized run, a failed
   workload, a mismatch with the reference translation, a changed output without evidence, or a
   record without `--rebaseline` when modules wait for their first measurement.
6. **Check the PR.** `gate --measurement M.json --workload ID…`, then `gate --normalized` for the
   same workloads, exit 0; `scripts/perf-budgets.py validate`; the diff of
   `assurance/perf-budgets.json` touches only the listed workloads (plus their `recorded`
   revision, date and translator hash); the commit message names the host, the calibration median
   and the measured revision. A normalized ratio that rose for a workload whose output did not
   change is a finding to bisect before rebaselining, not a number to absorb.

Gaps of this procedure: one sample per proof phase (a cold proof build takes minutes and the guard is
exclusive, so `--repeat` covers only the translator); step 3 and 4's 5% bound is a rule of thumb from
the 2026-11-25 spread (7.47 to 7.92 s), not yet derived from repeated quiet recordings.

## Gate

```sh
python3 scripts/perf-budgets.py gate --measurement M.json [--json findings.json]
```

`--portable` checks the `portable_max_*` limits instead, on any platform, over the
phases that need no cold Lake build (`translate.*`, parse/normalize/check/emit and
`elaborate`; `--phase` narrows further). `portable_tolerance` in the budgets file sets
them from the baseline: translator phases `max(x10, +1 s)` time and `max(x3, +128 MiB)`
RSS; Lean phases `max(x6, +30 s)` and `max(x2, +512 MiB)`. They ignore platform and
absorb runner noise but still fail on a gross regression, any memory blow-up, a missing
workload/phase or an unaccepted change of emitted Lean (`output-changed`). The strict gate remains the
reference-platform check: record under the guard as above and run `gate`.

`--only limits` gates times and memory, `--only output` the emitted Lean. CI runs three steps, and none
hides what another one finds: `record --skip-proof` with `gate --portable --only limits`, then the
proof time (`gate --normalized --only limits`, below), then `gate --portable --only output` on the
first record. Each runs also after a failed step, and each gate also after a `record` in which a
workload failed: the gate reports that one (`failed-workload`) with every other finding.

Exit 0: every budgeted workload passed. Exit 1: any failure. Exit 3: no failure,
but some budget is still pending (`--allow-pending` turns this into 0; pending never
masks a failure). Findings:

| Kind | Meaning |
| --- | --- |
| `time-regression` / `memory-regression` | phase exceeds `max_seconds` / `max_peak_rss_kib` |
| `missing-workload` | budgeted workload absent from the measurement |
| `missing-phase` | budgeted phase (or its time/RSS) absent |
| `failed-workload` | translation, elaboration or proof build failed |
| `unbudgeted-workload` | measured workload not in the budgets file |
| `output-changed` | emitted Lean SHA-256 differs from the baseline's, or from the accepted output |
| `other-modules` | the proof phases timed other modules than the budget's |
| `platform-mismatch` | measurement host differs from `reference_platform` |
| `unserialized-measurement` | not recorded with `LEAN_NUM_THREADS=1` |
| `pending` | no baseline for the workload |

## Changed outputs

A merged translator change alters the emitted Lean of many workloads. That is no regression when
each new output is the reviewed reference translation and each difference has a known cause. Such an
output is recorded as the expected one without a quiet host, and the time and memory budgets
stay as they are:

```sh
python3 scripts/perf-budgets.py output-changes          # static: the commits behind each change
python3 scripts/perf-budgets.py output-changes --write  # add the missing evidence rows
python3 scripts/perf-budgets.py accept-output           # needs the built translator, about 25 s
```

`output-changes` needs the history since the baselines. For each workload it lists every commit
since the baseline's revision that changed what determines the output, with the pull request that
merged it: the reference translation (in order), the target profile that the AIR records, or the
workload's own entry. The paths are those the entry names at each revision, and those it names now. A
change that a later commit takes back is listed too. A merge is listed when its result is not git's
own merge of its parents (a resolved conflict, a dropped change).

The evidence is the list `output_evidence` of `assurance/perf-budgets.json`: one row per merged change
and baseline (`since`), with its commits, its workloads and its `effect` on the output. `--write` adds
rows with an empty `effect`, which is written by hand from the commit's diff of the reference. A commit
found later never joins a row whose `effect` is written.
`accept-output` translates each workload and writes `budget.accepted_output`, the output the gate
then expects instead of the baseline's. It refuses an output that differs from its
reference, a change that no commit explains and a commit without an `effect`. Commit the reference
translations, the AIR and the translator's sources first: it refuses changed or untracked files there.

The comparison with the reference ignores the output's first line, the profile record. `accept-output`
therefore stores that line (`record`) and compares it with the one of the output expected so far. A
different line is a change of its own: it adds a row with the pseudo commit `record:<digest>`, whose
`effect` has to be written before the output is accepted.

What is checked where:

| Command | Checks | Runs in |
| --- | --- | --- |
| `validate` | the file alone: an accepted output says that it equals the reference and has evidence rows, each with an effect; it cannot tell whether the hash or the commits are right | preflight, CI |
| `output-changes` | the evidence against the history: each listed commit has a row, each row's commits exist and changed an output of its workloads, and each expected hash is that of the recorded first line and the committed reference | preflight in a clone with the history since the baselines (about 30 s); CI's shallow clone reports that it did not check |
| `gate` | the translator's output against the expected hash | CI |

On 2026-12-26 35 of the 36 outputs differed from the 2026-11-25 baseline. They are accepted with 45
evidence rows; `floatconv-0.17.1` is unchanged.

## Proof time on any machine

Wall time of a proof build differs between machines by far more than a fixed slack can absorb,
so the reference limits apply to the reference platform only. `record` therefore also times a
fixed pure-Lean workload, `tests/roadmap/perf-budgets/Calibration.lean` (no imports; `omega`,
`simp`, `decide` and `decide +kernel` goals; median of 3 `lake env lean` runs, about 5.8 s on the
reference machine), once per measurement (skipped by `--skip-proof` and `--skip-calibration`).
`baseline` stores each Lean phase (`elaborate`, `proof.cold`, `proof.warm`) as `baseline_ratio`
and `max_ratio`, its time divided by the calibration time of the same run (limit
`max(ratio x 2, ratio + 2)` units), and, for workloads recorded with `--per-module`, one limit per
proof module that takes at least 2 s (`budget.modules`: module-local cold build, `max(ratio x 2,
ratio + 1)`). The budgets file records the calibration file's SHA-256: editing the file fails
`validate` until a rebaseline.

```sh
python3 scripts/perf-budgets.py gate --normalized --measurement M.json [--workload ID] [--phase proof.cold]
```

`--normalized` is `--portable` plus those Lean phases and modules, compared as multiples of the
measurement's own calibration, so a slower or faster machine cancels. It fails closed: a missing,
zero or foreign calibration (`missing-calibration`), a phase without a calibrated budget, a
budgeted hotspot module without a timing (record with `--per-module`), or, unless `--only limits`,
an unaccepted change of emitted Lean. Memory uses the portable limits. `--workload` gates a partial `record --workload`
measurement. CI runs it for the `threadsync` workload (the Handoff and WaitGroup hotspots) on
0.16.0. Limits: the ratio assumes the machine scales CPU-bound Lean work uniformly (it does not
model memory-bound or I/O effects), and cold builds of a runner with a warm Lake cache of
dependencies are not comparable with a cold dependency build.

## Heartbeat budgets of proofs

Lean's heartbeats count elaboration work deterministically: the same toolchain and sources give
the same count on every machine. A proof that needs more than the default `maxHeartbeats`
(200000, in Lean's units of 1000 heartbeats) raises it with `set_option maxHeartbeats N in`, and
that `N` is a recorded budget, not a free choice. The `heartbeats` section of
`assurance/perf-budgets.json` lists the gated files, the policy and one entry per raised
declaration: `measured` and `budget = ceil(measured * tolerance / step) * step` (tolerance 1.25,
step 50000). The Lean build fails when a proof grows past its budget;
`scripts/perf-budgets.py heartbeats check` (preflight) fails when a raise of a gated file is not
exactly its recorded budget, when an entry has no raise, or when a budget fits the default (drop
the raise). `heartbeats record FILE…` elaborates a measuring copy of each file (`Elab.async
false`, every declaration counted; run it under `scripts/build-guard.py`) and rewrites the file's
entries; the `set_option` lines are then set by hand and `check` confirms them. `heartbeats show`
lists the entries, worst first: the list the `fsym` engine lane works from. Gated today: the list
proofs over the open `Allocator` (`Proofs/Lists/Alloc.lean`, `Append.lean`, `Container.lean`),
of which one raises the default (`push_grant` in `Alloc.lean`, 286293 measured, budget 400000), and
the arena's entries and grow loop per version (`tests/roadmap/alloc-arena/ArenaSpec*/Entries.lean` and
`Loop66.lean`), with three raised proofs each (`free_ct`, `resize_ct`, `loop66_ct`).

## Optimizations and preservation

A performance change must keep every workload's emitted Lean byte-identical (the
gate's `output-changed` check), or carry preservation evidence: an evidence row
("Changed outputs"), and the `scripts/check.sh` golden/committed-translation comparison and proof
builds on the changed output.

### Rebaseline 2026-11-25 (reference platform Linux x86_64)

The 18 recorded workloads failed `output-changed` (CI, test/0.16.0/lean) against the October
baseline (revision `fce33b590`). Their AIR inputs are unchanged since then; the outputs changed
with two merged translator changes, and each new output equals its committed reference
translation (`matches_reference`, `timing_cli.py`; `sync` by `Proofs/Sync/Gen.lean`), which
`scripts/check.sh` and `scripts/gen-integrity.py check` (all generated modules, run on the
measured revision) compare and the example's proofs build on:

| Change | What it adds to the output | Workloads |
| --- | --- | --- |
| #562 (L8 step ticks) | `Zig.tick` / `Zig.callM Zig.tick` / `Zig.callMC Zig.tick` at each memory-mode loop-body run and recursive entry; `recursion`'s `isEven`/`isOdd` mutual block in the new SCC order (same definitions, moved) | slices, threadsync, atomics, iogroup, pointers, recursion, sync, threads |
| #690 (`zig_run` simp set) | one `attribute [zig_run] …` line after each declaration group (and `….eq_def` for recursive ones) | all 18 |

A line-level diff of each reference translation from `fce33b590` to the measured revision has no
other change. The measurement also found a translator regression from #562/#626, which is fixed,
not absorbed: the call-graph walks (`Air2Lean/Program.lean`) were compiled into functions that
rebuilt the whole successor table, calling `calleesOf` on every function, at each lookup;
`emit` of threadsync went from 0.02 s to 0.45 s (sync 0.02 to 0.17 s; bisected: #562 0.23 s,
then #626 doubled it, as `Program.tickPolicies` computes the call groups once more). The table is now built once per graph (output byte-identical: `gen-integrity.py check`,
`timing_cli.py`, `tests/review/emitter.sh`): threadsync `emit` 0.045 s, sync 0.031 s. A first
record also showed that the cold proof builds restored their outputs from Lake's artifact cache
(0.14 s each); `record` now turns that cache off and fails a cold build that did not rebuild.

The whole suite was then recorded once on the new reference platform (`record --per-module`,
exclusive guard, calibration 7.47 s) and rebaselined. Against the October Darwin baseline, 14
of the 18 workloads take fewer calibration units in both Lean phases (`elaborate`,
`proof.cold`); more take `threadsync` `elaborate` (0.36 to 0.60 units: the generated module grew
by the tick and `zig_run` lines), `layout` and `floatops` `elaborate` (0.34 to 0.41, 0.11 to
0.15) and `variants` (`elaborate` 0.10 to 0.13, `proof.cold` 0.26 to 0.34), all within their
old normalized limits; peak RSS is
higher on every workload, by about the same amount whatever its size (translator +30%, Lean
+150 to +400 MiB, the `asm` elaboration included), which is the platform and import cost, not a
workload.

After merging main into the branch, three outputs changed again, each equal to its updated
reference translation. They are not rebaselined yet: the only measurements of the merged tree
ran on a loaded host (calibration 11.4 and 12.4 s instead of 7.5 s), whose absolute times would
loosen the limits about 1.5-fold. They stay `output-changed` until a quiet-host
`record --per-module --workload …` of them is rebaselined alone (`baseline --workload`; the
current list of workloads is under "State on main 2026-11-26"):

| Change | Output change | Workloads |
| --- | --- | --- |
| #800 (A02: asm blocks as definitions over `ZigLean/Isa/X86`) | each `opaque airAsm_*` becomes a `def airIsa_*_block` with its `check` theorem and `airIsa_*` (and `_fault`) definitions, as in the updated `Proofs/Asm/Gen.lean` | asm, asm-0.17.1 |
| #812 (golden host gate: layout goldens re-exported on x86_64-linux) | only the first-line profile record (target x86_64-linux instead of aarch64-macos); the body still equals `Proofs/Layout/Gen.lean` | layout |

### State on main 2026-11-26 (`eee692962`, unchanged at `78011d489`)

Translating every workload on main (Mac, `air2lean` of the same revision; the translation does not
depend on the host) gives six outputs that differ from the 2026-11-25 baseline (`446c159cf`). Each
equals its reference translation (`matches_reference`), and a line diff of the reference from
`446c159cf` to main shows only the listed change:

| Change | Output change | Workloads |
| --- | --- | --- |
| #800 (as above) | 8 `opaque airAsm_*` lines become 60 lines of `airIsa_*_block` definitions, `check` theorems and `zig_unfold` attributes | asm, asm-0.17.1 |
| #812 (as above) | profile record only | layout |
| #812, then #859 (L09 lane values) | profile record (x86_64-linux), and `laneSet`/`maskStore` store and load vector lanes through `Zig.storeLane`/`Zig.loadLane` instead of `ptrProject` element pointers (13 lines out, 15 in), as in `tests/golden/0.17.1/layout/Gen.lean` | layout-0.17.1 |
| #822 (S6 futex), #840 (C14 broadcast) | `Thread.Futex.wake` and `Thread.Futex.DarwinImpl.wake` translated instead of the `Zig.threadFutexWakeC` primitive (the 2 removed lines), and the new `Thread.Condition.broadcast` with its `FutexImpl.wake` instance (202 lines added, `tests/golden/0.15.2/threadsync/Gen-darwin.lean`) | threadsync |
| #840 | `Io.Condition.broadcast` (91 lines, `tests/golden/0.17.1/sync/Gen.lean`) | sync-0.17.1 |

`sync-0.17.1` showed that #840 had added `Io.Condition.broadcast` to `examples/sync/filter-0.17.1`
but not to this fixture's export filter: the export kept the old hash, no longer matched its
reference, and `test_fixture_exports_follow_the_examples` failed on main. The filter now follows the
example, and the fixture is re-exported with the patched 0.17.1 compiler (one new file,
`Io.Condition.broadcast.json`; `fixture-exports.py check` ok).

The six workloads were not rebaselined, because no quiet reference host was available (their outputs
are accepted since 2026-12-26, "Changed outputs"). `--exclusive` holds back only build-guard jobs, and neo also runs a self-hosted
GitHub Actions runner of another project (zig tests, pytest, playwright) and kernel-replay checkers
outside the guard. An exclusive `record --per-module` of the six workloads plus `sync`
(2026-11-26 01:42 to 01:51, load 2.6 to 4.1) had calibration 11.73 s (runs 10.73, 11.73, 12.14)
instead of 7.47 s. Its absolute times would loosen the limits about 1.6-fold. A probe that then waited
3 h for six readings of the 1-minute load below 1.0 in a row never got them (the load ended at 29).
A rebaseline needs a host without unguarded load, with the calibration within about 5% of 7.47 s.
That calibration is the check: time `Calibration.lean` alone (about 10 s) under the exclusive
guard, and run the record only if it is within 5%. Waiting on the load average wastes host time.

The export filter is a copy of `examples/sync/filter*`, which `test_fixture_exports_follow_the_examples`
compares. A manifest entry that derives its filter from the example's filter files (the rule
`scripts/check.sh` uses) would remove the copy. That change is left to a follow-up in
`scripts/fixture-exports.py`.

That loaded recording still answers the open question about `sync`/`threadsync` `proof.cold`. On
the loaded host of 2026-11-25 (calibration 11.41 s), they took 10.57 and 11.37 units instead of 8.68
and 10.60. On main they took 8.45 and 9.76 units. Every hotspot module was at or below its baseline
ratio (`Sync.SemCounter` 2.84 vs 3.09, `Sync.Handoff` 1.98 vs 2.38, `Threadsync.WaitGroup.Wait`
3.33 vs 3.77, `Threadsync.Handoff` 1.22 vs 1.33). The rise is not reproduced, and no proof-time
regression is visible, so no PR is bisected. Only `threadsync` `elaborate` grew, from 0.60 to 0.94 units:
the generated module grew by the 202 lines of #822/#840. That is the output change above, not a regression.
Normalizing on a loaded host is approximate: its calibration runs spread 13%.

**`threadsync`, `iogroup`, `threads` and `sync`, 2026-12-30** (one record for each on `neo`, exclusive guard, revision
28f2779d31, calibration medians 7.48, 7.51, 7.54 and 7.72 s). Their generated modules had changed since the
baseline of 2026-11-25, and 49 modules had no limit. `proof.cold` grew from 79 to 91 s, 8 to 19 s, 22 to 52 s and
65 to 174 s: it times 33, 5, 8 and 30 modules now, before 14, 2, 4 and 7. Among the 13 hotspot modules
timed both times, five grew by more than a quarter; `WaitGroup`, `WaitGroup.Task` and `Threads.Counter` take less
than half of their time:

| Module | Before | Now | Changed since the baseline |
|---|---|---|---|
| `Threads.Disjoint` | 7.0 s | 28.6 s | one `fsym` walk replaces 793 lines of hand-written proof |
| `Threadsync.Handoff` | 10.0 s | 16.0 s | an instance of the shared hand-off proof |
| `Iogroup.Counter` | 6.5 s | 8.6 s | its invariant is generated, 1,084 lines fewer |
| `Sync.Handoff` | 17.8 s | 23.1 s | an instance of the shared hand-off proof |
| `Sync.Gen` | 3.8 s | 4.8 s | the generated module itself changed |

`Threads.Disjoint` is the one to make faster: its old limit was 14.4 s (1.93 units). Its largest proof is the walk of a
function with two spawns and two joins (`main_spec`). By stack samples, a third of its time went into the
normalization of facts, half of that into collecting the powers and masks of every fact again for each failed side condition,
and a fifth into the rewrites of the context's equations, built again for each fact. Both are now kept for the run
([proof automation](proof-automation.md)): 343,000 heartbeats, before 421,000, and 48 s, before 83 s, on `p2` under load.
The limits stay until `neo` measures again.

## Measured hotspots and optimizations

Measured on the reference platform (`record --per-module`, one serial lane, host shared
with other jobs, so differences below about 20% are noise):

- **Translator.** A whole translation takes 20-50 ms (sync: 115-157 ms, 1.5 MB of AIR)
  at about 40 MiB. Of the four gated phases the largest is `parse` (up to 16 ms, sync).
  The `renumber` stage (`Anon.renumberAll`, reported in `--timing-json` but not budgeted)
  was larger than all four together: sync 91 ms of 146 ms wall, threadsync 14 of 44 ms.
  It re-ran the whole rename-and-compress pipeline once per marker kind (5 passes) for
  every function, although most functions contain no instance of most markers. The
  change skips functions whose identity strings hold no instance of the marker, and
  recompresses only changed texts after the first pass. renumber: layout 7.7 -> 3.1 ms,
  threadsync 13.9 -> 6.8 ms, sync 91 -> 73 ms (the rest is the strict JSON parse).
  Preservation: all 58 committed AIR directories under `tests/` and `case-studies/`,
  translated plain and with `--source-map-json` (116 runs, 156 stored results including
  exit codes and diagnostics), are byte-identical before and after; the gated workloads'
  output hashes are unchanged; `stable-generation/test_cli.py` and `timing_cli.py` pass.
- **Lean elaboration of generated modules** takes 0.3-2.3 s and 550-650 MiB, mostly
  import cost; it scales weakly with output size.
- **Proofs** dominate: 64 `Proofs.*` modules cost 116 s module-local cold. Slowest:
  `Sync.RwLock` 11 s, `Threadsync.Handoff` 17 s module-local (2.9 GB), `Threadsync.WaitGroup`
  9 s, `Sync.Handoff` 6.6 s. Warm rebuilds (trace check only) take 0.15-0.18 s per workload.
  `Sync.RwLock.live_all` proved two facts about `Ph` with `simp_all` inside a context
  holding the whole protocol invariant (2.1 s by the profiler). They are now standalone
  `Ph` lemmas; the module's standalone elaboration went from 11.3 s to 9.4 s. No theorem
  statement changed.
  **Profile serially.** Lean elaborates theorems as async tasks, and the wall time of a task
  includes the time other tasks run on the same thread: `Threadsync.Handoff.enc_box`
  (`decide +kernel` of seven array equalities) showed 8.4 s with the default settings but
  0.4 s on its own, and each conjunct 0.1-0.25 s. It was never a hotspot. Use
  `lake env lean -DElab.async=false -Dtrace.profiler=true -Dtrace.profiler.threshold=400
  Proofs/X/Y.lean`.
  The serial profile of `Threadsync.WaitGroup` put `tally_decode` first (6 s): four
  `have h' : intOfBytes ... = pure a := h` steps, each a 0.7-2 s unification that unfolds
  `ExceptT.run` over the whole term. The general lemma `Zig.Result.eq_pure_of_run`
  (`ZigLean/ResultRun.lean`) states the step once at a variable; no statement changed, and the
  module's elaboration went from 19-22 s to 15-17 s (three runs each, `-DElab.async=false`).
  `tally_decode` is gone since: the client's decode is now the library's `Enc.Parts.Reads`
  chain over the struct's `Zig.Enc.record` instance (`ZigLean/Mem/Tuple.lean`).
  Remaining in `Threadsync.Handoff` and `WaitGroup` at that profile: kernel type checking of
  the large `refine` chains (`handoff_completes` 3.4 s; the other theorems it named, `sig_body`,
  `fwait_spec`, `wus_spec` and `inv_finish`, went when both proofs moved to the full-state
  logic). `WaitGroup`'s proof is now split over `Proofs/Threadsync/WaitGroup/` (#640), whose
  modules are in the `threadsync` workload's `proof_modules`; its heaviest steps, `task_wp` and
  `wp_wgWait` (the walks of the code structure, `WaitGroup/Code.lean`), raise `maxHeartbeats`. Other
  `have _ : x = pure a := h` steps exist in `Proofs/Lists` and `ZigLean/Sep`; they are not
  hotspots.

- **Long lines and the `.ilean` writer.** Lake runs every elaboration with `-i` (the `.ilean`
  reference index), and Lean converts each identifier's position by scanning its line from the
  start: the cost is quadratic in the length of a line with many identifiers. The AIR
  certificates printed each function's reified term (`Air2Lean/Reify.lean`) on one line, up to
  324 000 characters (`Proofs/Iogroup/AirCert.lean`): 31 s to elaborate with `-o` alone, 420 s
  with `-o -i`, and 555 s in the full build, the longest module of the tree and alone most of
  the root package's critical path (x86_64-linux, 2026-11-24). `Reify.term` now starts a line
  for each argument (the same term: only white space inside parentheses changed), and the same
  file takes 34 s with `-o -i`. A profile with `lake env lean FILE` does not show this cost: it
  writes no `.ilean`. Time a module as Lake runs it (`lake build -v` prints the command) before
  concluding where its time goes, and keep generated terms off single long lines.

No lookup-structure change in the translator is claimed: no translator phase other than
`renumber` exceeds 16 ms. The remaining proof candidates are `handoff_completes` and the split
`WaitGroup` above; both await a profile on the full-state logic.

`python3 tests/roadmap/perf-budgets/test_perf_budgets.py` tests the gate,
baseline derivation, AIR overlay, module-local cold cleanup, `wait4` measurement
and a fake-translator record run offline.
