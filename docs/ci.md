# CI: structure, result reuse, merge queue and caches

This document is the design of the CI workflows (`.github/workflows/`: `ci.yml`, `ci-macos.yml`,
`ci-cache.yml`, `generated.yml`, `cancel-closed-pr.yml`): what runs where, when a check's earlier
result may stand in for a new run, how a change reaches `main`, and how the Actions cache is kept
useful. The rules for local runs, merging and CI's role are in
[CLAUDE.md, "Workflow"](../CLAUDE.md#workflow); this page describes the mechanism.

## Baseline (2026-10-11, after PR #141 split CI into part rows)

| quantity | value |
| --- | --- |
| jobs per run | 28 (21 test rows, 3 macOS rows, 3 aarch64-linux jobs, `lake`, `all-checks`) |
| slowest rows | macOS 0.15.2 18.9 min, macOS 0.17.1 16.1 min, test receipt 14.6 min, test inputs 14.0 min |
| `lake` | 6.4 min cold, 1.0 min warm |
| whole run | 49.8 min wall, queue-dominated (max queue 29.7 min) |
| queue | median 35 min with 4-5 open PRs (Free plan: 20 concurrent jobs, 5 macOS) |
| Actions cache | 10.9 GB / 10 GB, 196 entries, 78 % of it PR-scoped duplicates |

Every PR push ran the full CI, and every merge to `main` ran it again on the merge commit.

### Measured after the merge queue (2026-10-12, before PR "CI speed")

Five full runs of the reuse/queue workflow (`gh api .../actions/runs/<id>/jobs`). *Wall*: run
start to last job end. *Queue*: job created to job started. *Setup*: checkout, installs,
downloads, unpacks, cache restores, patched-compiler and translator builds; *test*: every
other step.

| run | event | wall | runner min (macOS) | queue max / sum | setup / test min | longest test row | longest macOS row |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 38182713444 | workflow_dispatch | 30.8 | 332 (66) | 11.9 / 51 | 38 / 292 | 18.0 (golden 0.15.2) | 24.0 |
| 38182983305 | pull_request (docs only) | 35.7 | 275 (43) | 16.0 / 197 | 25 / 249 | 16.1 | 16.2 |
| 38180914212 | pull_request | 26.6 | 343 (60) | 6.0 / 36 | 39 / 302 | 20.6 (golden 0.17.1) | 24.2 |
| 38178362017 | pull_request | 37.5 | 349 (72) | 11.7 / 81 | 39 / 308 | 19.4 | 25.6 |
| 38179421984 | push (old workflow) | 32.2 | 265 (58) | 12.6 / 156 | 13 / 250 | 17.4 | 23.4 |

- 35 jobs per run (20 test rows, 3 macOS, 3 aarch64-linux, 4 `zig-air`, `lake`, `generated`,
  `preflight`, `provenance`, `all-checks`). The Free plan runs 20 jobs at a time, 5 of them
  macOS, across all workflows: from 23:06 to 23:33 on 2026-10-11 every one of the 20 slots was
  busy (one dispatched run, one PR run, `ci-cache.yml`), so a run's wall time is mostly the
  runner-minutes of everything in flight divided by 20. One run alone needs at least
  332 / 20 = 17 min.
- Setup is about 12 % of runner time; the build-ahead jobs finish 1.4-2.7 min into an
  uncontended run. The rest is test steps and queueing.
- Sinks: (1) the macOS rows rebuilt all of `Proofs` (13.7 min of the 24-min 0.16.0 row): the
  `main` cache entry had been saved by the old workflow without `Proofs` under the same key, so
  `ci-cache.yml` saw a hit and never rebuilt it; (2) tracing cost 1.3-1.9x on the rows that
  declare the whole tree (golden 0.17.1 17-19 min instead of 10-14) although such a row can only
  be reused on an identical tree; (3) the docs-only PR #149 reused 3 of 35 jobs: every traced
  row observed every tracked file, because `git status` in the final "Checkout unchanged" step
  stats them from threads that the reducer did not attribute to git; and any edit of a `test`
  step changed every test row's key.

### After PR #153 (2026-10-12)

| run | event | wall | runner min (macOS) | queue max / sum | golden 0.15.2 / 0.17.1 / 0.14.1 | macOS rows |
| --- | --- | --- | --- | --- | --- | --- |
| 38220406483 | merge_group (#149, docs only) | 29.5 | 286 (53) | 6.2 / 43 | 9.3 / 10.0 / 4.5 | 14.6-20.3 |
| 38221218328 | pull_request (#151, 94 Lean files) | 51.0 | 370 (61) | 18.9 / 215 | 10.0 / 10.3 / 6.9 | 17.5-21.6 |
| before: 38182713444, 38180914212 | dispatch, PR | 26.6-30.8 | 332-343 (60-66) | 6-12 / 36-51 | 18.0-20.6 / 17.2-19.5 / 7.1-7.5 | 17.6-24.2 |

- Golden rows of 0.15.2 and 0.17.1: 17-21 min to 9-10 min. Part of it is PR #152 (in-job
  parallelism, merged just before): the 0.16.0 golden row, untraced before and after, went from
  15 to 9 min; the rest is dropping the tracer (`commit_bound`).
- The narrowed rows (mutation, build modes, lean of 0.14.1/0.15.2/0.17.1) are reusable for
  changes outside their directories; a `merge_group` run still executes them (see
  [reuse in the merge queue](#reuse-in-the-merge-queue)).
- macOS: both runs above restored a `main` entry from before `ci-cache.yml` rebuilt it with
  `Proofs` (08:02Z), or changed Lean sources, so their proof builds (7-13 min) were legitimate;
  the recipe-keyed entry is now restored (run 38221218328 hit the new key prefix).
- Wall time is set by the 20-slot queue: run 38221218328 waited 215 job-minutes. One run alone
  needs at least runner-minutes / 20 = 14-18 min; its critical path (build-ahead 2 min, then the
  longest of `receipt`, `audit`, `lean` 0.16.0 and a mutation shard, 15-18 min) is about the same.

## Design overview

1. **Every `main` commit gets its own run; CI does not gate merges.** Merges are admin merges
   once the PR is green locally (maintainer decision 2026-10-12; [section 2](#2-merging)), so
   they bypass the merge queue and its required status. Every push to `main` runs `ci.yml` on the
   commit `main` now is: every part whose input key changed executes on it, and every other part
   is passed by reference to an earlier `push`, `merge_group` or `workflow_dispatch` run, on a
   commit that is now on `main`, that executed it on a tree with the same key (item 1). That
   `push` run is the commit's evidence (release record, receipts, theorem inventory, the
   [`generated` branch](#whole-tree-generated-files)); a red one is fixed forward.
2. **PR pushes run the cheap set.** On `pull_request` CI checks out GitHub's merge of the PR
   into `main` (the tree the workflow file itself comes from, so a step that `main` added never
   runs on a tree without its files) and runs `preflight`, `lake`, `generated`, `provenance`,
   and every part whose inputs changed; any green run's record may stand in.
3. **Nightly full run.** A `schedule` run on `main` executes every part on the whole,
   unrestricted checkout (the support jobs stay restricted, item 1), reusing and recording nothing: every gate is executed for real at
   least once a day, so a declaration that is narrower than what a gate means to check (one that
   lets a gate pass on fewer files rather than fail) is found within a day.
4. **`main` pushes also warm caches.** `ci-cache.yml` runs on push to `main`, builds what the PR
   and `main` runs restore (Lake builds, patched compilers, harness caches) and prunes stale cache
   entries. Only `main` saves cache entries; PR and queue runs restore only and share in-run
   build products as artifacts (item 4).
5. **macOS rows run only macOS evidence, in their own workflow** (`ci-macos.yml`, [section
   3](#3-macos-rows)), and start from a warm `main` cache that already holds the built `Proofs`
   (item 3). A `ci.yml` run therefore completes when its Linux part does, and `main` keeps at
   most one running and one pending macOS run.

## 1. Input-hash result reuse

### Parts and their input sets

A *part* is one CI job row: a `test` matrix row (`test/<zig>/<part>[/<shard>]`), a `macos` row
(`macos/<zig>`, in `ci-macos.yml`) or a matrix-free job (`aarch64-linux`, `bitops-native-arm`,
`build-modes-aarch64-linux`). The CI workflows are `ci.yml` and `ci-macos.yml`
(`scripts/target-matrix.py` `CI_WORKFLOWS`); a job ID names one job across them, and every tool
that reads the workflow (reuse, release records, target matrix, local CI, matrix rows, fixture
checks) reads both and fails closed on a job defined twice. A part's key carries the
workflow-level fields of its own file. `.github/ci-inputs.json` declares for each part either
`"reuse": false` (always runs, on the whole checkout) or its input set: `inputs`, path patterns
(`dir/**`, `*.lean`, exact paths) of the tracked files whose content the part may read; the
`exclude` patterns remove paths from the wildcard patterns (an exact path is always an input). `defaults` apply to every part; the reuse machinery
(`scripts/ci-reuse.py` and what it imports, `.github/ci-inputs.json`,
`assurance/generated.json`) and every `hashFiles(...)` pattern of the part's jobs are always
inputs. The support jobs `lake` and `zig-air` have their own declared inputs (`support`), run
restricted to them, and every part that needs one adds them to its own. `ci-reuse.py
check-workflow` (preflight, `inputs` row) fails when a part has no declaration or a reusable part
declares no inputs.

### Restricted checkout

Restricted checkouts withhold undeclared file contents and remove the original snapshot's Git
objects. In local Linux execution, the stopped container's initial checkout and the separate
initializer/restriction processes may transiently handle full source. Before verification steps
can execute, unkeyed withheld content must be absent from the worker's objects, readable files,
open file descriptors and Git objects. The host retains the source archive and full workflow;
the worker receives only the workflow projection already covered by the selected part's key.
The mechanisms below address the known archive, capture-attribution, Git-object and retained
workflow/process-memory routes.
Local restricted qualification applies only to Linux/container parts. The macOS host route
has no filesystem boundary against other checkout copies: from its default private work path,
`git -C ../../../.. show HEAD:README.md` can read the caller's original Git objects. Host
discovery and direct native scripts therefore run **unrestricted**, withhold no files and
record this gap in local row receipts. A host `part` request for restricted qualification is
rejected before verification; it is never silently downgraded. The nightly unrestricted run
and hosted CI's existing restriction and GitHub-evidence rules are unchanged.
Recorded release revisions freeze workflow data, setup/exclusion tables and profile identities;
the current shared expression evaluator defines their semantics. If its step plan differs from
the recorded plan in either direction, `release-record` rejects the record, names the differing
steps and requires requalification. It never upgrades a historical record to the new plan.

The workflow DATA reader is shared by target checking, release planning, reuse and local CI;
it consumes the supplied workflow text, including recorded Git blobs. Its supported subset
keeps plain YAML core booleans/nulls and finite ASCII decimal numbers as their scalar kinds,
preserves integer DATA identities (including shard IDs), and keeps quoted scalars as strings.
It refuses unsupported YAML structure and numeric forms with a workflow/line diagnostic.
Expression conversion happens after decoding and keeps the independently defined subset below.
Fixture and support-matrix semantic consumers use that same reader; raw-source audits and
generated-region rewriters retain their declared text contracts.
Literal blocks retain content spaces and physical terminal line breaks under their supported
clip/strip/keep headers (`|`, `|-`, `|+`). Tabs and other headers refuse with a line diagnostic.
Repeated part IDs are refused before selection; a reuse decision
must match the entire supplied job/row DATA to its unique workflow row, preserving scalar kinds
and missing/null fields. Selection, manifest construction and normal restriction use the
workflow and declarations from the same captured tested commit. The explicit live-DATA parser
helpers and unrestricted discovery diagnostic retain their worktree inputs.
Reuse also qualifies the runner wire form: every source numeric value must round-trip through
binary64 and the shared G15 formatter, and complete wire rows must be unique within each job.
The request must match that qualified wire form; the selected source row supplies the unchanged
part ID. Incoming DATA is not normalized to force a match. Raw Unicode line separators refuse
with a source-line diagnostic; ordinary and already-decoded Unicode strings stay unchanged.

The shared evaluator has an explicit scalar subset. Finite numbers are canonicalized to
binary64 for comparison and use G15 formatting. Number/string comparisons convert only
decimal integer or decimal text after .NET whitespace trimming; empty or whitespace-only
text converts to zero. Boolean and null comparisons require the same kind. Other mixed
comparisons, non-finite numeric values, and unsupported numeric text (including hex, octal,
separators, exponents, Infinity, NaN and ordinary non-numeric text) raise contextual `Unknown`.
Exponent and base-prefixed numeric literals are also unsupported. String/string comparisons
stay string comparisons, use ASCII case-insensitive equality, and reject non-ASCII operands;
Unicode text otherwise passes through transport, interpolation and truthiness unchanged.
Identifiers are validated per segment. A single `matrix` property uses ASCII case-insensitive
lookup, rejects duplicate-case or unsupported keys, and returns null only for a genuinely
missing field. Nested matrix references and aggregate expression values are refused.

An executing part never sees more than its key. After the reuse decision it runs in a
*restricted checkout* (`ci-reuse.py restrict`, called by the decision step):

- HEAD is a parentless commit with fixed author, committer, date (`@0`) and message, whose tree
  is the tested commit's with every file outside the declared inputs replaced by one fixed
  placeholder blob (a NUL byte, then "withheld by the restricted CI checkout ..."). So `git
  rev-parse HEAD`, `git ls-files`, a proof receipt that binds HEAD, a directory listing: all are
  functions of the declared content and the tracked names, which the key contains.
- A withheld file keeps its name, has mode 000 and the skip-worktree bit: any read fails
  (`EACCES`, the runner user is not root), `git status` ignores it, and `scripts/check-tree.py`
  copies it as the same unreadable placeholder into a check tree. A declaration that is too
  narrow therefore fails the part; it cannot let a result pass for content it never keyed.
- In CI the repository is then sealed: every remote (with the credentials `actions/checkout`
  configured), ref, reflog and unreachable object is removed, so the tested commit and the
  withheld content are no longer in `.git` (`git show $GITHUB_SHA:path` fails too) and `git
  fetch origin` cannot bring them back. `restrict` checks that the tested tree is gone.
- `ci-reuse.py check-restricted` (in "Checkout unchanged by verification" and before every
  record) fails when a withheld file was changed or removed, and, when the steps run as root
  (local Docker runs, where mode 000 stops nothing), when one was read (its access time is newer
  than the checkout). As another user a read already failed, and an access time can come from a
  system daemon (Spotlight on macOS), so it is not checked there.
- The whole-tree generated files (`generated` job) are installed before the restriction and stay
  (they are untracked); the key contains their digests.

Git's index writer can hash racily clean entries even outside a status pathspec:
[the write loop](https://github.com/git/git/blob/v2.43.0/read-cache.c#L2735) calls
[the content comparison](https://github.com/git/git/blob/v2.43.0/read-cache.c#L2435), while
[scoped refresh](https://github.com/git/git/blob/v2.43.0/read-cache.c#L1486) leaves those entries
unrefreshed. A fresh checkout and its index can share a timestamp second, so the original scoped
`normalize-generated.py proof-status` command read every withheld file in root Docker. Before
removing permissions or starting the access-time watch, restriction waits past the actual index
and withheld-file mtimes' second, then refreshes and writes the index once. It checks that the
index advanced into a later second; no fixed sleep or Git stat-check configuration is used.
The final restricted-file check continues to reject an actual read of any withheld file.

`scripts/local-ci.sh part <job/part>` selects the workflow's exact job row: for example,
`test/0.16.0/inputs`, `macos/0.17.1`, `aarch64-linux`, `build-modes-aarch64-linux`,
`bitops-native-arm`, `lake`, `zig-air/0.17.1`, `generated`, `provenance` or `preflight`.
Ubuntu x86 rows run in the Rosetta `linux/amd64` container, ARM rows in a native `linux/arm64`
container, and macOS rows on the Apple silicon host. An ARM row refuses an x86 Docker engine.
Use `discover macos/<version>` for the explicitly unrestricted host diagnostic; a restricted
`part macos/<version>` request is rejected because the original caller checkout remains readable.
All placements use `scripts/local-ci-steps.py`, the workflow's shell commands and toolchain
installers. Run heavy invocations through `scripts/build-guard.py`, with the normal shared
admission policy. The interpreter requires Python 3.12 or newer. Host selection uses
`AIR2LEAN_LOCAL_PYTHON` (or `python3`) and the same canonical workflow reader as the other
semantic consumers.

The host captures and validates tracked working-tree content. For each Linux job it creates a
fresh, stopped container and uses Docker's host/daemon transport to extract the archive into
that container's checkout. The archive and original host snapshot directory are not copied or
mounted into the container.
A separate initializer commits the copied files and removes temporary inventory/bootstrap
paths, then exits. Canonical restriction/sealing runs in a separate process that also exits
before verification; `lake` and `zig-air` execute their workflow's restricted support setup.
Whole-checkout jobs retain their declared `reuse: false` behavior.

Only the host dispatcher parses the full captured workflow for scheduling. The long-lived row
worker reads a host-derived JSON projection of the existing `ci-reuse._manifest`: the selected
job's `job_definition` (its own row and steps that may run), full definitions of its direct
`needs`, and keyed workflow-level metadata. It never parses the full `ci.yml`, including for its
receipt. Required runtime fields absent from that projection fail closed. Source identity,
part/job/normalized-row identity, the full-workflow digest and the transport-payload digest bind
the capture and transfer. Those digests supply provenance, not authority for extra plaintext or
a new reuse key. Host scheduling retains the full dependency graph; the worker is not given
unkeyed transitive job definitions to run a second dependency walk.

The host schedules support dependencies first and transports actual upload/download artifact
outputs only from successful producers named in the consumer's declared dependencies. Cache
actions report a miss while retaining incremental Lake outputs. The existing verified Linux
`test` tool setup remains a qualified recipe substitution; native and support installers execute
from the workflow itself. Each container has a fresh HOME, download/tool directory and Zig global
cache. The broad tool volume is not mounted into local-CI verification rows: a directory left by
an unrestricted row must not become an undeclared input of a later restricted row. This costs
repeated tool downloads and compiler preparation. Selectively persisting tool installations would
need a separate audited persistence contract; a directory name alone is not that contract.
Every substituted Linux setup step is checked against its complete qualified workflow dictionary
before conditions or preparation; a changed body, guard, environment or action option fails until
requalified. Previous marked source copies are removed from both Lake caches, matching CI's cache
exclusion. Compiler installations are reset between jobs before their pinned installers run.
Containers run by the immutable image ID returned by the captured Dockerfile build. Only the
existing root/diff Lake volumes may persist, and only when the selected keyed job's cache actions
declare their whole cache paths. Dynamic, narrower or unrecognized cache paths remain misses;
they do not authorize a broader mount. Existing toolchain/manifest/platform namespace bindings
and marked-source-copy pruning remain in force. A custom `AIR2LEAN_LOCAL_TOOL_VOLUME` retains
its architecture suffix as the existing Lake namespace selector; the broad tool volume itself
is not exposed. The separate build-mode Docker wrapper still uses its `-amd64` override suffix.
It bootstraps its own stock Zig and elan through the same pinned Linux installer, rather than
requiring a previous local-CI run to populate that volume. Its existing tool-volume lock precedes
the root/diff Lake locks, so the two wrappers agree on ownership of their shared Lake outputs.
Each mounted Lake cache is locked without waiting, root then diff, with inherited lock ownership;
an already owned cache fails with a named reason. A macOS row also gets a fresh HOME and global
Zig cache, keeps permitted cache/admission settings, and excludes caller verification
overrides and inherited Zig/Lean tools. Both routes use the configured local timeout when GNU
`timeout` or `gtimeout` is installed; otherwise they print a warning and run without that bound.
Cancellation drains the command's owned process group before releasing its cache lock.
The host supplies a private `--cidfile` before container creation, so container ownership does
not depend on the row's output. Metadata transfer directories are private snapshot children under
the exit trap, including when copy-in fails; all Docker copy-ins use the existing bounded call.
Container absence is confirmed by a successful exact-ID listing, never Docker's diagnostic text.
After the row worker stops, host export has its own budget
outside the worker's cancellation grace. A failed export retains the owned container and
snapshot for recovery.

Results remain under `.lake/local-ci-results/run.*` (or `AIR2LEAN_LOCAL_RESULTS`):
`source-revision` binds the original HEAD and tracked cleanliness; each row's `row.json` binds
the snapshot, workflow and exact step recipes, statuses and timings. Container receipts also bind
the immutable image ID and each imported artifact's producer part, source/workflow digests and
row-receipt digest. Host export copies only that row's own namespace and declared uploads into
private staging, then validates them before publication. The container's `/artifacts` directory
cannot authorize another row's paths or overwrite an accepted producer receipt or upload.
Targeted runs retain their fixed diagnostic export namespace. Receipts also state whether
restriction was requested, files were withheld and restricted qualification was obtained. Host
receipts explicitly record unrestricted execution and the caller-Git-object gap. These local
receipts do not replace GitHub evidence in `scripts/release-record.py`. Unsupported runners,
expressions, actions, artifact syntax or missing producer outputs fail closed with their exact
reason.
`all-checks` fails explicitly because GitHub's `needs.*.result` evidence is unavailable locally.
A failed `continue-on-error` build also fails the local qualification.
Known fail-closed limitation ([#442 takeover](https://github.com/riventic/air2lean/pull/442#issuecomment-6277407468)):
host validation re-renders upload names without runtime `GITHUB_ENV` updates, so a legitimate
dynamic upload name can be refused. Supporting that form remains follow-up work; it cannot
produce a false green and this repair does not introduce a second artifact mechanism.

Retained `run.*/bootstrap` and host `run.*/work` directories are unrestricted diagnostic copies
of the captured source. They remain on the host and are not mounted into Linux rows; remove your
own finished run directory when its diagnostic artifacts are no longer needed.

`scripts/local-ci.sh discover <job/part>` is the diagnostic for writing a declaration: the
checkout stays whole and steps continue after a command failure (never an input of a key or a
record). Linux diagnostics watch undeclared files with the access-time check, and detected reads
fail the run. Host macOS diagnostics withhold no files, perform no undeclared-read qualification
and record the caller-checkout gap described above.
Support jobs (`lake`, `zig-air`) enforce restriction inside their workflow commands, so their
discovery request is rejected with that reason; `part` executes their restricted workflow.

Before launching local verification, the existing interpreter captures indexed working-tree
files and pins one commit. It compares the completed archive's names, Git modes and raw blob
identities with that commit under the existing private/cache exclusions. `source-revision`
records that pinned revision and the archive's SHA-256; `tracked_clean=yes` also requires clean
tracked status and an unchanged HEAD. Restoring an edit after it entered the archive cannot
certify those bytes as HEAD. Dirty/staged snapshots can run with `tracked_clean=no`; an
unavailable or unsupported comparison stops the wrapper before verification or a source stamp.
This archive identity check leaves the native gates' GitHub-evidence requirement unchanged.
The image recipe and Lean cache-key inputs also come from that archive. Cache keys retain the
old concatenation order (toolchain, then manifest), so unchanged inputs keep their existing keys.
Configuration reads share the archive's regular-data resolver, including hardlinks; missing,
symlink or other unsupported configuration members fail before image/container creation.
Capture and configuration run in the same initially loaded helper process, so a later source
edit cannot replace the configuration helper. The initial host launcher and tool invocation
remain trusted.
The host verifies the archive against its stamped SHA-256 before transport. Docker extracts the
stream into the stopped container's root filesystem; neither the initializer nor the later row
interpreter reads or retains the archive bytes. Snapshot metadata, the temporary inventory and
bootstrap, the keyed workflow projection, and declared producer outputs are copied in
separately. The captured main-history bundle is supplied only to `preflight`. There is no host
snapshot bind mount. The initializer also removes every directory with the existing
`.air2lean-check-tree.json` marker below both persistent Lake caches, regardless of its name,
while preserving compiled Lake facets. Unreadable traversal and unsafe marker types fail
closed. The stopped root filesystem may initially contain full `ci.yml`; the separate canonical
restriction/sealing process removes its unkeyed contents before verification. The row worker
retains neither that YAML nor its parsed full-workflow object. Archive-memory evidence covers
the archive boundary only; it does not establish this separate workflow-payload boundary.
These mechanisms address the identified plaintext and process-memory copies, without claiming
a filesystem boundary for the unrestricted macOS host route.
Single-part runs use the existing `ci-reuse.py --seal` history removal too, so original blobs
cannot be read with `git show`. Discovery remains an unrestricted diagnostic; full/matrix runs
keep their existing unrestricted recipe behavior.

### The key

The **key** of a part is SHA-256 over:

- the schema of `scripts/ci-reuse.py`; the reuse machinery's content is among the inputs;
- the part's job definition (the parsed job with its `env`, `runs-on`, `needs`, its own matrix
  row in place of the matrix, and every step that may run for that row), the workflow-level keys
  other than `jobs`, and the definitions of the jobs it `needs` (they produce the artifacts it
  consumes). A step is left out only when its `if` is false for the row in every executing run:
  the condition reads nothing but `matrix.*`, `runner.os` (from `runs-on`) and
  `env.AIR2LEAN_REUSED` (empty in an executing run) and evaluates to false
  (`scripts/target-matrix.py`'s evaluator). A step that never runs cannot affect the verdict;
  a condition with a status function, another step's output or any other context keeps the step.
  So adding a step for the `lean` rows does not change a mutation shard's key;
- the runner: `ImageOS`, `ImageVersion`, `RUNNER_OS`, `RUNNER_ARCH`;
- the declared inputs (with the forced and support patterns): `(path, mode, blob)` of every
  tracked file they select;
- the SHA-256 of all tracked names (they are visible in the restricted checkout);
- for a part that needs `generated`, the SHA-256 of every installed whole-tree generated file.

Not the commit: a change confined to withheld files (for most parts: the prose documentation)
leaves the key unchanged. Adding, removing or renaming any tracked file changes every key.

A reusable job may not use `github.*` expressions other than `github.workspace`, nor `vars.*`,
`secrets.*` or `inputs.*` (their values can differ between runs while the job text does not);
`ci-reuse.py check-workflow` rejects them.

### Why a key match justifies reuse (soundness argument)

Claim: if part P passed in run R on tree T1 and P runs on tree T2 with the same key, P passes
on T2 too, up to the nondeterminism that a re-run of P on T1 already has (timing, scheduling,
cache warmth).

- P is a deterministic program of its job definition, its runner image, its pinned downloads
  (the pins are declared files or text of the job), the artifacts of the jobs it needs, and its
  checkout.
- The restricted checkouts of T1 and T2 are identical: the same declared files with the same
  content and mode, the same withheld names with the same placeholder, the same HEAD commit (its
  id is computed from exactly these), and no other commit or ref (sealed). This does not depend
  on what P reads or how; no observation of P's system calls is needed.
- The needed artifacts: `lake` and `zig-air` ran restricted to their declared inputs, which are
  in P's key, so their outputs are functions of the key (the Lake caches they restore are keyed
  by `hashFiles` patterns, also in the key, and Lake's content traces rebuild what differs);
  `generated` derives its files from the whole tree, and the key contains their digests. The
  support jobs are cache producers: `lake` builds with `continue-on-error`, so a support
  declaration that is too narrow costs time (the parts rebuild what is missing in their own
  checkouts), never soundness; for the same reason they stay restricted in the nightly run.
- The network is not an input: a part downloads only pinned, digest-checked artifacts and does
  not read repository content over the network (it could fetch the public repository by URL;
  no gate does, and such a gate would be nondeterministic with or without reuse).
- Environment variables are not inputs that could differ in effect: `GITHUB_SHA` and the
  `GITHUB_REF*` values name a commit and refs that the sealed repository no longer holds; the
  remaining run-specific variables (run ids, URLs) are not read by any gate. Actions (`uses:`)
  enter the key through their job definition and `hashFiles` patterns; uploads do not influence
  the verdict.
- So P on T2 starts from the same state as P on T1, and reaches the same verdict.

What can still be wrong is the declaration's *meaning*, not reuse: a gate that enumerates a
directory and silently checks fewer files when some are withheld (rather than failing on the
unreadable placeholder) checks less on every tree, executed or reused. The nightly unrestricted
run executes every gate on the whole checkout and catches that within a day.

### Enforcement

- **Every executing part runs restricted** (the decision step restricts before any gate; the
  support jobs restrict right after their checkout, which `check-workflow` enforces), and
  `check-restricted` runs after the gates.
- **A record is written only by a passing restricted execution**: the job's final steps check
  that HEAD is still the restricted commit, that no withheld file was touched and that the key's
  preimage (incl. the generated files) did not change, then upload the artifact
  `ci-reuse-<key>` (the key's full preimage manifest).
- **Self-check.** Each `pull_request` run picks one part uniformly (seeded by the run id; every
  row computes the same choice). That part executes even when a record exists; when it had a
  record, its summary says so and a failure is reported as a reuse mismatch against the recorded
  run.
- **Nightly full run** (design item 3), unrestricted, nothing reused or recorded.
- `ci-reuse.py check-workflow` (in preflight and in the `inputs` row) checks that every part of
  the workflow has a declaration, that every reusable part declares inputs, that every step after
  the reuse decision is guarded by it, that the support jobs restrict, and that reusable jobs use
  no run-specific expressions. `tests/roadmap/ci-reuse/` holds the unit tests, including the
  regression that reading an undeclared file in a restricted checkout fails.

### Where records live, and how a reused result is attested

Records are **workflow artifacts** named `ci-reuse-<key>`, looked up through the REST API
(`GET /repos/{repo}/actions/artifacts?name=ci-reuse-<key>`). An artifact is immutable after
upload and GitHub binds it to the run that uploaded it; it is not in the evictable cache.
Retention: 90 days. A record is accepted only when, according to the API (not the artifact
content):

- the producing run belongs to the workflow that defines the part (`CI`,
  `.github/workflows/ci.yml`, or `CI macOS`, `.github/workflows/ci-macos.yml`) and its head
  repository is this repository (no fork can produce a record);
- for a `pull_request` run: the producing event is `pull_request`, `push`, `merge_group` or
  `workflow_dispatch`; for a `push` or `merge_group` run: only `push`, `merge_group` or
  `workflow_dispatch`, and the producing run's head commit is `main` or an ancestor of it
  (GitHub compare API), never a PR's run or a queue run whose group did not merge;
- the producing job with the part's name completed with conclusion `success` in that run
  attempt.

`workflow_dispatch` and `schedule` runs never reuse.

A reused row skips every step after "Reuse a recorded result", writes the key, the producing
run id, job id and URL to the job summary, and uploads them as `ci-reuse-ref-<key>`.
**Attestation:** a reused result is "passed by reference": the check was executed by the named
run, on a tree with the same key. `scripts/release-record.py record --reuse-references DIR
--reference-run RUN_JSON` (the downloaded `ci-reuse-ref-*` artifacts of the cited runs, and the
run JSON of each producing run they name) lists such gates with status `by-reference`, the
producing run, job and key, but only when the reference was made for the recorded revision and
the producing run's JSON shows that job passed every one of its gates; otherwise a reused gate
stays `missing`. `verify` refuses a `by-reference` gate whose evidence names no reference for
its job.

## 2. Merging

Merges are admin merges after the light merge gate; the gate and the merge command are the rules of
[CLAUDE.md, "Workflow"](../CLAUDE.md#workflow). The admin merge bypasses the ruleset below, so no
`merge_group` run exists for such a commit; the `push` run on `main` takes its place.

- `ci.yml` triggers: `pull_request`, `push` to `main` (every merge: the run on the commit `main`
  now is), `merge_group` (a merge through the queue, still possible), `workflow_dispatch` (a run
  without reuse; `gh workflow run ci.yml --ref main` re-tests `main`'s head), `schedule`
  (nightly full run, unrestricted). A merge through the queue gets both a `merge_group` and a
  `push` run of the same commit; the second reuses nearly everything.
- `pull_request` runs: the PR's merge with `main` checked out, any green record reused.
  `push` and `merge_group` runs: only records of `push`/`merge_group`/`workflow_dispatch` runs
  on `main` reused (item 1), never a PR's (a PR controls its own `ci.yml`). Every executing part
  runs restricted and records its result.
- `all-checks` aggregates every `ci.yml` job. The macOS rows report their own statuses
  (`macos (<zig>)` of `ci-macos.yml`); the ruleset below requires only `all-checks`, so if the
  queue is turned back on, add those checks to it.
- Repository ruleset `main-protection` on `main` (applied with `gh api`, 2026-10-12):
  required status check `all-checks` (integration: GitHub Actions), merge queue with merge method
  `MERGE`, grouping `ALLGREEN`, build concurrency 2, group size 1-5, no wait for a minimum group,
  status timeout 120 min; block force pushes and deletion. The admin role bypasses it, which is
  how every merge lands now.
- Repository ruleset `generated-protection` on `generated`: block force pushes and deletion
  (append-only); bypass only for the admin role. `generated.yml` only fast-forwards it, so the
  Actions token needs no bypass.
- `scripts/release-record.py` accepts `push`, `merge_group`, `workflow_dispatch` and `schedule`
  runs as evidence (each tested its `headSha` itself), never a `pull_request` run. A step whose
  condition reads `github.event_name` is evaluated for each run event: a gate only some events
  execute (the plan's `gate_events`) takes evidence only from a run of such an event, must be
  skipped by a run of another event, and has no local-CI evidence.

### Merge queue flow (not in use)

The queue flow below is kept for when the maintainer turns it back on.

1. The PR is green (`all-checks`) on its head, after `/review` and `/simple`.
2. Enqueue it. While the repository setting "Allow auto-merge" is off, `gh pr merge <N> --merge
   --auto` fails; enqueue the verified head directly (fails if the head moved):

   ```
   gh api graphql -f id="$(gh pr view <N> --json id -q .id)" -f head=<verified head sha> -f query='
     mutation($id: ID!, $head: GitObjectID!) {
       enqueuePullRequest(input: {pullRequestId: $id, expectedHeadOid: $head}) {
         mergeQueueEntry { position state } } }'
   ```

   With auto-merge on, `gh pr merge <N> --merge --auto` (or "Merge when ready") does the same
   once the checks are green.
3. The queue builds `main` + the PRs ahead of it + this PR as a `merge_group` commit and runs
   CI on it (parts with an unchanged key passed by reference, item 1); on green it fast-forwards `main` to that commit, on red it removes the PR
   and comments. `gh pr merge <N> --disable-auto` leaves the queue.
4. Integration failures appear only in the queue; merge `main` into a PR branch before
   queueing when `main` moved under it substantially.

### Reuse in the merge queue

Design change (2026-10-12; the user had approved input-hash reuse and asked for faster CI at
the same quality; "the queue never reuses" was this document's own rule): a `merge_group` run
reuses like a PR run, but only records of `merge_group` or `workflow_dispatch` runs whose
commit is on `main`, and only through the restricted-checkout key, which does not rely on
observing what a part reads. Before, docs-only PR #149 took 29.5 min in the queue (`merge_group`
run 38220406483, 07:54-08:24Z 2026-10-12, 286 runner-minutes): all 35 jobs executed, the longest
`mutation/3` 18.1, macOS 0.15.2 20.2, `audit` 17.0, `receipt` 16.4 min. With this design such
a change keeps the key of every reusable part except `test/0.16.0/docs` (its gates read the
documentation) and `test/0.16.0/receipt` (see "Current declarations"); `generated`, `provenance` (`"reuse": false`: their
artifacts are this commit's `generated` branch entry) and the support jobs run too. The measured round is in "After the
restricted checkout" below.

### Whole-tree generated files

Decision (user, 2026-10-11): generated files that describe the whole tree leave PRs; they are
produced in CI at merge, published on the `generated` branch (not committed, below), and still
checked. They are
listed in `assurance/generated.json` (scripts/generated.py is the one tool that produces,
publishes and supplies them):

| group | files | generator |
| --- | --- | --- |
| `coverage` | `coverage/<version>.json` per supported version | `coverage.py generate --os linux` over the pinned pristine source |
| `premise-index` | `docs/premise-index.md` | `premises.py write` |
| `theorem-inventory` | `assurance/theorem-inventory.json`, `docs/theorem-inventory.md` | `regen.py --only inventory`: the runs planned from the committed `assurance/theorem-list.json`, each a guarded Lean build, recorded; the document rendered from `docs/theorem-inventory.template.md` |
| `provenance`, `provenance-gap` | `manifest.json`, `pins.json`, `receipt/{audit,plan,receipt}.json` of `assurance/provenance{,-gap}/` | `provenance-evidence.py regenerate --refresh`, `install`, `record` |

A file is whole-tree when its content depends on most of the tree (translator, runtime, goldens,
toolchain), so every merge to `main` can make it stale even when the PR did not touch its subject;
committed, it was regenerated after nearly every merge (16 coverage, 14 provenance-receipt, 9 + 8
manifest/pin and 6 premise-index regeneration commits in the week before this change). A file
that changes only with its own subject stays committed and is checked for staleness as before:
goldens, `Gen.lean` modules, the fixtures' source, AIR and proofs, `docs/support-matrix.md`
(its coverage counts change only with dispositions, i.e. with a translator change), the trust
report. The theorem inventory (decision, maintainer, 2026-11-05) is whole-tree: its recorded
runs depend on every `Proofs` source and translation, its regeneration (Lean builds, about 25
minutes) kept losing the race with `main`, and it conflicted on almost every merge. The hand-written
part, the list of headline theorems, stays committed (`assurance/theorem-list.json`, and the
document's prose in `docs/theorem-inventory.template.md`); the runs and the rendered table are
generated.

**Not committed.** The files are in `.gitignore`. No PR adds or changes one, and agents never
regenerate them for a PR.

**Produced twice on the tested tree.** Every CI run (PR, `push`, `merge_group`, `workflow_dispatch`, `schedule`) has
three jobs that regenerate them on exactly the checked-out tree:

- `generated` (no build; about a minute): `scripts/generated.py produce --group coverage --group
  premise-index`. Each generator runs twice; the two outputs must be byte-identical. The files
  and `generated-manifest.json` (commit, tree, sha256 of each file) are uploaded as
  `generated-files`. Every test row and `preflight` downloads it and runs `scripts/generated.py
  install`, which refuses files produced for another commit or tree or with a wrong digest; the
  gates that read the files (L14 fixtures, support matrix, AIR validation, premise checks,
  tutorials, inventory regressions) then check exactly them.
- `provenance` (after `lake` and `zig-air`): the same for both provenance fixtures. A receipt
  records its own run (the build-guard report and log digests in `receipt.json`'s artifacts,
  whether the audit rebuilt its extractor, and the manifest and pin digests that chain those
  files), so the two runs must agree on everything else, including every compiled theorem and
  every source, AIR, profile, `Gen.lean` and native digest (`run_bound` in the registry names the
  excluded fields); then the strict `check` and strict
  `replay` of both fixtures and the fixture regressions run on them. Uploaded as
  `generated-provenance`.
- `theorem-inventory` (after `lake`; no Zig): the run planned from the list (one `lake build` of
  the theorem modules and their case modules, each over its own committed translation), twice;
  the runs' start time, duration, host and log digest are the `run_bound` fields. Then the
  inventory regressions and the full `theorem-inventory.py check` run on the result. Uploaded as
  `generated-theorem-inventory`. Readers fail closed when the files are missing (`run
  scripts/generated.py materialize`); `preflight` checks the committed list alone
  (`check --list`), because the copy `materialize` fetches is main's, not the tree of a PR that
  changes a `Proofs` source. The main health run (`regen.sh`) regenerates and fully checks it.

A generator that fails (a missing coverage disposition, a fresh AIR or `Gen.lean` that differs
from the committed one, a strict check) fails the job, so a PR whose tree does not regenerate
cleanly is red, and the merge rule (green locally, which includes `scripts/regen.sh --pr` and
preflight) keeps one off `main`; on `main` such a commit gets no entry (below).

**Published per main commit on the `generated` branch.** Every push to `main` runs `ci.yml` on
the commit M that `main` now is, so that `push` run's artifacts are M's files. Only a completed
same-repository CI push to `main` whose `generated` and `provenance` producer jobs passed can
supply a new published entry. The whole run may fail because an unrelated test job failed;
that does not invalidate these two producers' artifacts or starve publication. PR and merge-group
runs still produce and check outputs but cannot supply publication; manual dispatch and scheduled
runs also produce and run all their normal checks, including the unrestricted nightly rows,
but never publish the `generated` branch.

Every example family is a case family. `gen-integrity.py case-coverage` (preflight, and the
canon phase of the full build) derives the expected cases from the goldens alone: each
supported version and host of `examples/<ex>` (`golden_profiles`) and, for a family with a
public `Proofs/<Family>/Open.lean`, the Linux interface export of each compiler in
`compatibility.json` (`tests/roadmap/interfaces/air/<version>/<family>`). Each case needs its
namespaced retranslation rule, its committed module and its import in the family's
`Cases.lean`; a case output without a golden fails too. `gen-integrity.py write` uses the public
module's translator options, including its model registry, and gives each translation a
distinct namespace below `<Family>.Gen` or `<Family>.Open`. This checks translation coverage
independently of the per-case proofs, which the theorem inventory checks
(`scripts/theorem-inventory.py` `derived_case`, `open_case_errors`).

For Threadsync, Sync and Atomics, `python3 scripts/gen-integrity.py write-instances` derives the marked
proof blocks in the case modules. Edit the public block or its named source, then
regenerate. A public module with multiple implementations marks each with
`-- BEGIN case instances source NAME`. A case selects one with
`-- BEGIN case instances from NAME`. A code shape that no public translation has
(the macOS wake and mutex, the 0.14.1 condition, the per-target mutex acquires) is a
case-owned `source NAME` in the case module itself, over its own translation.
Preflight checks for drift, duplicate names, unknown selections and unused public
sources. For wake, deadline initialization, ResetEvent, the mutex, the condition and
the mutex clients (`MutexCounter`, `HO`, `WG`), each enrolled Threadsync golden
profile must occur exactly once and open its matching translation. Lean checks the
selected equations against that case's own translation. The Linux wake (`Futex.lean`)
and the macOS wake (`FutexCases.lean`) both supply `Futex.wakeCode` to the same
ResetEvent proof.

`.github/workflows/generated.yml` structurally wakes its publication step only after an
original CI `push` to `main` completes in this repository. The macOS rows are not part of that
run (`ci-macos.yml`, [section 3](#3-macos-rows)), so publication never waits for a macOS runner:
from 2026-11-25 09:00 to 21:00 UTC the CI push runs on `main` waited 4-9 hours for their macOS
rows, and the freshness check failed 40 times in a row. The wakeup can be unsuccessful:
if older push A was running when newer B with passing producers tried to publish, B waited for A;
A's completion must wake catch-up so the publisher can publish A if its producers passed, or
skip A otherwise, then publish B's producer evidence.
A success-only wakeup would strand B. Scheduled/manual invocations still check freshness.
Publishing and freshness-only invocations use separate concurrency groups: GitHub replaces
the pending run of a group even with `cancel-in-progress: false`, so a cron/manual invocation
must not replace the only pending publisher. Publishing completions still serialize together.
The publisher independently refuses non-push, non-main, incomplete or wrong-source evidence,
and evidence missing either successful producer. Dispatch-time publication would need an explicit
authenticated base contract; it is not provided here.

`scripts/generated.py publish` walks main's first-parent history back to the newest commit that
has an entry and, for each newer commit M (oldest first), takes M's newest completed push run
whose producing jobs `generated` and `provenance` passed, downloads its
two artifacts, checks that both manifests name M and `M^{tree}`, that every digest matches and
that together they hold exactly the registry's files, and appends one commit to `generated`.
Nothing is regenerated there. Layout: each `generated` commit's tree is exactly
the registry's files at their repository paths (no other files); its parent is the previous
entry; its message names the main commit, its tree and the run:

```
Generated files for main 1a2b3c4d5e6f

Produced twice by CI run 38200000000 (push) on the merged tree; not regenerated here.

Main-Commit: <M>
Main-Tree: <tree of M>
CI-Run: https://github.com/riventic/air2lean/actions/runs/38200000000
```

So `git log origin/generated --grep "Main-Commit: <M>"` finds M's entry, and
`https://github.com/riventic/air2lean/blob/generated/<path>` always shows the newest main
commit's file (the documentation links to the premise index point there). Entries stay in
main's order: publishing waits at the first commit whose run is still queued or running. A
commit whose runs have all completed without both producing jobs passing (or that has no run:
the commits of one multi-commit push other than its head, the commits from before the `push`
trigger) gets no entry and is skipped; `fetch` takes the newest published ancestor. When the
newest commit is such a one, the freshness check reports it: fix forward or rerun that push
run in full (`gh run rerun <id>`). The existing publisher requires both producer jobs to be
visible and successful in its `filter=latest` jobs view; if a partial rerun leaves either
absent, a full push-run rerun is required. No prior-attempt evidence fallback is used.
A manual dispatch rechecks main but cannot
supply publication; a commit with no push run needs a new push to main.

A push-triggered publisher retries the same `publish` operation up to three times, with ten
seconds between failures. Each attempt reselects and verifies the existing push evidence;
no scheduled/manual artifact becomes eligible. This handles brief API/download/push failures
without a new publication authority. After all three attempts fail, the next eligible push
completion retries catch-up, or rerun that failed push-triggered **Generated files** workflow
(`gh run rerun <publisher-run-id>`). The 30-minute scheduled run still reports freshness but
cannot retry publication. A prolonged failure therefore requires this explicit recovery; the
old automatic 30-minute publication retry is not claimed.

Earlier design, retired 2026-10-15: entries came only from `merge_group` or `workflow_dispatch`
runs, and `publish --dispatch` created a branch `ci-evidence/<M>` for each admin-merged commit
to dispatch CI there. Every merge became an admin merge, so no `merge_group` run existed, and
GitHub refuses the workflow token the creation of a ref at a commit that changes
`.github/workflows/` (no token can hold the `workflows` permission; refs API: HTTP 403 "Resource
not accessible by integration"), so publishing stopped at main 9ea4c9b6e (PR #153) for two
days. The `push` trigger needs no extra ref.

**Freshness, loudly.** The same workflow runs every 30 minutes and after each publish:
`scripts/generated.py freshness` fails when a main commit has been main's head for longer than
`freshness_minutes` (30; landing time from the repository activity API) without an entry, and
the workflow opens (or comments on) the issue "generated branch is stale or failed to publish".
A failed verification in `publish` fails the same way.

**Reading the files.** Every tool reads them at their repository paths; `scripts/generated.py`
puts them there:

- `materialize` (what `scripts/preflight.sh` runs first): regenerates the cheap groups locally
  (offline: the pristine sources are cached in `$AIR2LEAN_CACHE`), and fetches the provenance
  fixtures of the newest published first-parent ancestor of `merge-base(HEAD, origin/main)` (or
  skips them offline: CI regenerates and checks them for the PR's tree); `--heavy regen`
  regenerates them locally too (patched 0.16.0, stock 0.16.0, Lean).
- `fetch --rev SHA [--group G]`: the published files of main commit SHA, e.g. to inspect or
  diff a released revision's coverage or provenance; `regen [--group G]`: regenerate in place.
- `scripts/regen.sh`: its `tree` steps are exactly these groups (it asserts that against the
  registry) and regenerate them in place through this helper; `--pr` skips them.
- CI rows: `install` of the run's own artifact, as above.

A gate that reads a whole-tree file reads data derived from the whole tree, so the reuse checker
(item 1) counts such an observation as covered only by a whole-tree (`**`) declaration.

**Trust argument.** Every file on `generated` for main commit M was produced by CI on exactly
M's tree (the manifest's commit and tree are checked against M at publication), by the
generators in M itself, twice with identical results (deterministic), and the same run's gates
checked it strictly (strict provenance check and replay, L14 and AIR validation over the
inventories, premise checks over the index) before the queue let M become `main`. No such file
comes from a developer machine, and none is written by a bot commit on `main`: `main` holds only
reviewed commits, so the queue never re-runs for a generated-file commit. The files stay in the
repository (the `generated` branch, one commit per main commit, never rewritten: the
recommended ruleset below blocks force pushes and deletion), and anyone can reproduce one with
`scripts/generated.py regen` on M.

### Requirement register

Use `python3 scripts/register.py remaining` for the unfinished IDs, classifications and
titles. Use `python3 scripts/register.py show T02` for one acceptance section, even before
regenerating the documents. Both read the working tree and leave it unchanged.

Every roadmap PR used to edit the same lines of `ROADMAP.md` and `remaining-acceptance.md` (the
counts line, table rows), so parallel PRs conflicted. The register is now data: one file per
requirement, `assurance/register/<ID>.md` (header `id`, `title`, `status`, `row`, then `---` and the
acceptance text; format in `scripts/register.py`). `python3 scripts/register.py generate` renders the
table, the counts and the acceptance sections into the marked regions of the two documents (the rest
of both stays hand-written); `check` fails on drift and runs in `scripts/preflight.sh`, in
`scripts/regen.sh` (step `register`) and in the CI support-matrix step. `support-matrix.py` and
`mutation-map.py` read the register files, not the markdown. Two PRs that change different
requirements touch different files and do not conflict; merging `main` never needs hand edits to the
generated regions (take either side and run `generate`).

A branch that still edits the markdown rows converts after merging `main`:

```
git merge origin/main     # ROADMAP.md / remaining-acceptance.md conflict: leave them
python3 scripts/register.py import --from HEAD --base "$(git merge-base HEAD origin/main)"
git checkout origin/main -- ROADMAP.md remaining-acceptance.md
python3 scripts/register.py generate
git diff    # review the resolution before staging it
```

`import` writes only the requirements the branch changed relative to the merge base (new IDs
included), so it never reverts what `main` changed. `import` with no options reads the working-tree
markdown and rewrites every register file. Keep the converter until the PRs opened before the
register have merged.

### fsym engine ledger

The list of what `fsym` still lacks, with the workaround sites and their deletion plans, is data too:
`assurance/engine-ledger.json` (one record per row), rendered to `docs/engine-ledger.md` by
`python3 scripts/engine-ledger.py generate` (`scripts/regen.sh`, step `engine-ledger`), which also writes the row
count after ROADMAP.md's link to the ledger (`(N rows: O open, C closed)`; never edit it by hand).
`python3 scripts/engine-ledger.py check` runs in `scripts/preflight.sh` (tests: `tests/roadmap/engine-ledger`) and
fails on a malformed row, a stale view, row count or table of open rows in `ROADMAP.md`, a `ledger #N` citation in a tracked `.lean`/`.md`/`.py` file whose row does not exist, and a
closed row cited next to the word "workaround" (the workaround is still there). A PR that adds a workaround
adds or cites its row; a PR that deletes the last workaround of a row closes it. Rows of two PRs are separate
records in one file; after a merge conflict take both sides and run `generate`.

### Cancelling runs of closed PRs

Queued `pull_request` runs of PRs that were already merged (admin merge, batch PRs) or closed sat
ahead of `main`'s runs and starved the generated-files publisher (2026-10-15: 16 runs cancelled by
hand). Two mechanisms, neither touches `main`:

- `ci.yml` and `ci-macos.yml` `concurrency`: a `pull_request` run is grouped by the PR ref with
  `cancel-in-progress`, so a newer push to the PR cancels the older commit's queued and running
  run. `merge_group`, `workflow_dispatch` and `schedule` runs are grouped by their own SHA and
  never cancelled. `ci.yml`'s `push` runs are grouped by SHA too; `ci-macos.yml`'s by the ref
  ([section 3](#3-macos-rows)).
- `.github/workflows/cancel-closed-pr.yml` (`pull_request: closed`, `actions: write`, no checkout):
  concurrency alone does not remove the queued runs once nothing newer is pushed, so this cancels
  every queued, waiting or running run with `event=pull_request` that belongs to the closed PR
  (merged or not). It filters on that event, so `merge_group`, `push`, `schedule` and
  `workflow_dispatch` runs are never cancelled.


## 3. macOS rows

**Their own workflow** (2026-11-25). The `macos` job is `.github/workflows/ci-macos.yml`
(`CI macOS`): the same triggers, checkout, reuse decision and records as `ci.yml`, in a run of
its own. Two reasons, both measured on 2026-11-25:

- GitHub-hosted macOS capacity is about five concurrent jobs, shared with every PR run and with
  `ci-cache.yml`'s two macOS jobs per `main` push. A macOS row takes 19-54 minutes (median about
  40: proofs 16-18, stock-Zig download 3-17, weak-ordering litmus 5.5, golden/differential 4-5,
  `lake build` 3; the patched compiler is almost always a cache hit). Each of the 20+ daily
  `main` pushes added three rows, so the backlog only grew: `main`'s rows waited 4-9 hours for a
  runner.
- In one run, the macOS rows held the run open, and with it the `generated` branch publisher
  ([whole-tree generated files](#whole-tree-generated-files)), which wakes on CI completion.

Concurrency: `pull_request` runs are grouped by the PR ref and cancel the older commit's run.
`push` runs are grouped by the ref (`ci-macos-refs/heads/main`) without `cancel-in-progress`:
GitHub keeps one running and one pending run per group and cancels the pending one when a newer
push arrives, so `main` runs at most one macOS set at a time and the newest commit always gets
one, while an intermediate commit may get none (its CI run still covers every Linux part).
`merge_group`, `workflow_dispatch` and `schedule` runs are grouped by their commit and never
cancelled. A release record cites a `CI macOS` run of its revision; for a commit without one,
`gh workflow run ci-macos.yml --ref main` while it is `main`'s head.

Each macOS row keeps only aarch64-macos evidence: stock-Zig install, ABI probes and T04 ABI
qualification, the Darwin AIR export, translation and native differential test (`check.sh`),
the proof build of the Darwin translations (Q05 requires `proof_check` on the host; it stays),
and the native wide bit-operation differential. What changes:

- The `main` macOS cache entry (`ci-cache.yml`) contains the root package *and* `Proofs`, so the
  row's proof build only rebuilds the modules that the PR or a Darwin translation changes. Before,
  the macOS cache held only `lake build` defaults and every row rebuilt all of `Proofs` in its
  check tree (5-10 min).
- Every root-package Lake cache key (`lake-root-*`) contains
  `hashFiles('.github/workflows/ci-cache.yml')` after the toolchain hash: the recipe that built
  the entry (which targets) is part of the key, so an entry saved by an older recipe is never a
  hit for a newer one. `restore-keys` prefer the newest entry of the same recipe and fall back to
  any recipe as a warm start (Lake's content traces rebuild what differs). The hash covers the
  whole file, so any edit of `ci-cache.yml` costs one rebuild of these entries on `main`. The
  `tests/diff` package entries keep their toolchain-only keys (one recipe: `lake build`). Before, the macOS
  entry built by the old workflow without `Proofs` kept its key, `ci-cache.yml` skipped the
  build, and every macOS row rebuilt `Proofs`.
- Patched compilers are cached under a key over exactly the inputs of `zig-patch/build.sh` for
  that version: `air-json/*.zig`, `<version>/hook.patch`, `build.sh`, `lock.sh`, `toml-get.sh`,
  the version's own `versions.toml` table and the host-Zig pin (`scripts/ci-cache.py zig-air-key`). A pin
  change of another version no longer invalidates it. Only `main` builds and saves them.
- Platform-independent work has no macOS copy left to move: the Linux rows already run every
  version-neutral regression.

## 4. Cache hygiene

- Only `ci-cache.yml` on `main` saves cache entries (Lake root and `tests/diff` package per
  platform, patched compilers per version and platform, native harness caches). PR and queue
  runs use `actions/cache/restore` only.
- Within a run, the `lake` job (restored from `main`'s newest entry, built on top) uploads its
  build as one zstd archive and the `zig-air` job each version's patched compiler (restored from
  `main` or built), as artifacts with retention 1 day; the rows download and unpack them. The
  unpack steps, like the reuse steps, are CI-only (`ci_only` in scripts/local-ci-steps.py;
  `scripts/local-ci.sh --prepare` provides both locally) and are not release gates. A PR therefore builds each changed thing once per run instead of once per row, and saves
  nothing to the cache.
- `ci-cache.yml` prunes after every `main` push and daily: it keeps the newest `main` entry per
  key prefix and deletes every other entry (older `main` entries, every PR- or queue-scoped
  entry). `main` stays far under 10 GB, so no `main` entry is ever evicted by size.

### Refresh an example golden

Stage one target in an empty scratch location with the repository's patched compiler.
For example, the Linux AArch64 float case uses the baseline CPU.

```sh
scratch=$(mktemp -d)
scripts/regen.sh --export-example floatops 0.17.1 aarch64-linux-gnu baseline "$scratch/air"
diff -qr tests/golden/0.17.1/floatops/air-linux-aarch64 "$scratch/air"
```

The command uses the example's filters and the ReleaseSafe flags from `scripts/check.sh`.
It preserves distinct generic instantiations and refuses an existing destination,
an empty export or duplicate storage identities.
Review the target, profile and AIR differences before replacing the matching overlay.
Then run the guarded `gen-integrity.py write --only floatops` and check the affected proofs.
Cross-compiling AIR supplies no native execution evidence.

`scripts/regen.sh --rerecord-profiles <example>...` re-exports, at the baseline CPU, every
x86_64-linux golden AIR file of the examples whose profile records another CPU
([export-host-cpu.md](architecture-audit/export-host-cpu.md)). It replaces a file only where the
AIR is otherwise unchanged (`check.sh`'s normalization) and fails before writing on any other
difference. Then `scripts/regen.sh --pr` rewrites the headers and certificates.

### Full build

"Full build" means `scripts/full-build.sh`, nothing less. A bare `lake build` builds only the
default targets (`ZigLean`, `Air2Lean`, `air2lean`); the `ZigLean` root imports neither the
full-state logic (`ZigLean.Sep.*`) nor `Proofs`, so a check that runs `lake env lean` after
it reads whatever oleans an earlier build left, possibly stale ones. The full build is every
library and executable of `lakefile.toml` with every tracked module of `ZigLean/`, `Air2Lean/` and
`Proofs/`, and the `tests/diff` libraries, under `scripts/build-guard.py` (an elastic admission:
each Lean process holds its module's measured need while it runs,
[build-budgets.md](build-budgets.md#elastic-workloads)) and through the shared artifact cache
([build-cache.md](build-cache.md)).
Each phase samples spare cores unless `--lean-threads` pins the count. The Canon
translations also budget one GiB per worker within the base admission. The kernel
audit then applies its separate replay memory budget. Full preflight keeps the
fixture regressions, translation comparisons and offline invariant checks under
the build guard. The first two write reports beside the full build in `--logs`,
and the invariant check uses the regeneration logs in `.lake/regen`.

A third phase elaborates the **standalone Lean files** (`scripts/lean-deps.py --elaborate`): every
tracked `.lean` file outside the libraries' directories that imports only Lean and modules of this
package (the strength logs, the proof-client fixtures, the tutorials; `lean-deps.py --files` lists
them), with `lake env "$LEAN"`, each its own sub-admission inside the same guard. The libraries
cannot import such files, so before this phase a break in one (a renamed module, #342 and the strength logs)
was found only by the `check.sh` that happened to run it. The set is derived, not listed: a new
file is covered by being committed. Two rules besides "it checks": an import of a package module
that has no file fails for every Lean file, standalone or not; and the files under `reject` in
`assurance/lean-files.json` (negative controls, one stale historical module, each with its reason)
must be rejected, so a listed file that starts to check, or that is renamed, fails too. A file
that imports a fixture's own modules (generated into a check's work directory) is elaborated by
that fixture's check; if it is a negative control, the same list has it with the error of each of its
theorems (`fails`), it is no theorem of the premise index, and `scripts/theorem_universe.py audit` fails
unless Lean rejects each theorem with exactly that error (`theorem_universe.py rejected` judges the
fixture's own run by the same entry). Lake elaborates a module of the proof-fixture package
(`scripts/fixtures.py files`). A pass is remembered under a hash of the file, its transitive package
imports, the lakefile and the toolchain (`$AIR2LEAN_CAS_DIR/lean-files/`, else
`.lake/lean-files/`), so a rerun after an unrelated change costs seconds; after a library change
the files that import it run again (about 3.5 min for all 360 on the dev Mac). The phase prints
its five largest sampled peaks (summed RSS of each file's process group and its descendants, in MiB) with their files,
because they size its guard. On the remote build host the phase peaked at 10.4 GB with one Lean
thread (2026-11-03), and the guard's whole-tree sample could not name the file.

A fourth phase builds the **proof-fixture package** and runs the **proof-fixture checks**. The
package (`tests/roadmap/lakefile.toml`, one library per converted fixture directory,
[build-cache.md](build-cache.md#proof-fixtures)) is built first by `scripts/fixture-checks.py`
itself, before any unit and in its guard. A full run builds every library in one
`scripts/fixtures.py build`. With `--only`, the runner selects libraries whose `srcDir`
contains a selected check or falls under its directory. It includes other libraries
named by literal `fixtures.py build` commands, and Lake builds their imports.
Before fixture checks start, the runner also builds every root module that the selected units
name (`root_build_targets`): the imports of the `.lean` files in each check's directory, every
module named in its `.sh` and `.py` files (so the `import` lines a script writes into a file it
generates, and a list of build targets) and in the `tests/` scripts they call, the literal targets
of `lake build`, `fixtures.py build` and `lean-deps.py --build`, and the translator where a script
runs it. No unit's build then adds a root module while another unit's kernel replay reads the
package ("canonical Lake compiled inputs changed during kernel replay"; batch 31 lost 3 of 28
units to `Proofs.Threadsync.EventCode`, `CondCode` and `ZigLean.Sep.Mem.TryBlock`). Naming a
module only costs its build. Targets that a command computes when the unit runs are not evaluated:
a unit that still adds or rebuilds a root or fixture module fails the run, which names the module
and the unit (the one whose log says Lake built it, else those that ran when it was written).
Checks under an invariant generator target also prepare `air2lean-invgen` and its proof
libraries before the runner snapshots the shared outputs. Otherwise the first offline
invariant check in a fresh checkout can write modules while another check reads them.
Finish materializing generated files before starting checks in the same checkout.
When all selected checks are standalone, the runner skips the fixture package. For example,
`env-boundaries` uses `fixtures.py instance` to compare source substitutions and builds its own
translations in a temporary directory. The root Lean build and translator are still prerequisites.
Dynamic build arguments, unresolved checks and unmapped fixture-package commands fall back to
the full package. The runner lists its selection in `progress.txt`, prepares the assurance
extractor and fails if a check changes shared build outputs, including on standalone runs. In an
elastic admission Lake runs up to `--build-lean-threads` Lean processes of that build at once (the
full build's `--lean-threads`, defaulting to [available workers](build-budgets.md#elastic-workloads)), each a sub-admission charged its module's
measured peak; the units' own Lake keeps `--lean-threads` (1). Until 2026-11-24 the package was
built with the units' one thread, one module at a time. The units' compilers are resolved
(`fixture-checks.py --prepare`) before the full build takes its admission: a patched-compiler miss
builds under a guard of its own, which cannot run inside the build's elastic base. The
checks run in parallel, and Lake has no build lock, so they must find their modules built rather
than build the same module at once. A run in which a unit changed a compiled module of the root
or the fixture package fails, naming the modules: every audit binds the compiled modules on its
lookup path, so such a unit fails the others' audits ("imported inputs changed"). A check that
rebuilds a library on purpose does it in a check tree (`architecture-audit/claims/test_cache.py`).
In an elastic admission the runner last writes the kernel-replay receipts the units' audits will
ask for (`audit_closures`: per module that a check audits, its built import closure), each
process admitted on its own (`assumptions.py` `prepare_replays`). The audits share one replay
workspace whose builds take turns, and an audit runs only the checkers its own memory holds: before
2026-12-22 four audits running at once spent 834 of their 2159 s waiting for each other's receipts,
which were written one at a time. An audit still asks Lake for every receipt, so one the runner did
not foresee, or whose inputs changed, is checked then.
A converted check builds its
library again (`fixtures.py build LIB`; Lake's trace makes that a no-op on an unchanged tree,
seconds), reads the axioms from the built environment (`fixtures.py audit`, which runs
`assumptions.py` with kernel replay) and builds its mutants with Lake (`fixtures.py mutant`), so
the check elaborates its Lean files with Lake only (the theorem-universe audit still compiles the
indexed ones itself, [build-cache.md](build-cache.md#proof-fixtures)). The checks (`scripts/fixture-checks.sh`, `.py`):
the Lean files that import a fixture's own generated modules are elaborated only by that fixture's `check.sh`,
and before this phase only CI ran those (#342 and the strength logs, 984ab3533 and
dispatch-templates, #372 and alloc-fba/lists-fba were each found after the merge). The checks are
derived from `.github/workflows/ci.yml`, not listed: every step that runs a `tests/**/check.sh`
or `tests/**/check-NAME.sh` (`volatile-effects/check-device.sh`) whose directory holds tracked `.lean` files, for every job row its `if:` may run for
(`ci-reuse.py`'s `may_run`), rendered for that row and run once per distinct rendering, the whole
`run:` script with its `env:` (prerequisites, sibling gates and mode switches as in CI).
Every other step with a check that preflight, `scripts/regen.sh`, the unit tests and the phases above do not run
is a unit too, on the kind of host its job runs on (`scripts/ci_steps.py`, which reads what the gates run from
their sources): a Lean file run with `lean --run`, a test that needs the built translator, a build
of another version's translations in a check tree, the golden pipeline, the assumptions audit, the mutation
shards. Such a step names its compilers under
`github.workspace` or `runner.temp`, and state that a later step reads there or in
`.lake/check-reports`; the steps of a job that share state are one unit, in order.
`tests/roadmap/fixture-checks/test_ci_steps.py` (light merge gate) fails for a step that is a unit
nowhere, and names the ones that need another kind of host (`aarch64-linux` has no regular local run).
What CI's job gives such a step before it runs, the runner gives its unit before the units start,
so that a fresh checkout on a build host gives CI's verdict. A job that installs the whole-tree
generated files (`scripts/generated.py install`): the runner makes them (`generated.py regen`).
A job that needs job `lake`, which hands over the built root package: the shared build builds the
whole root package (`lean-deps.py --all`), so no unit builds it inside its own timeouts. Both hold
for steps with a check of their own; a fixture's `check.sh` names what it builds. What else a unit
needs, its step declares in `env:`:

| Declaration | The unit |
|---|---|
| `AIR2LEAN_UNIT_ALONE: "1"` | runs alone (the timing gates): after the others, one at a time, in a `build-guard.py --exclusive` admission, which waits until no other guard runs and holds back new ones |
| `AIR2LEAN_CAS_DIR: ""` | runs as in CI, without what the runner shares: the Lake cache's `LAKE_*` variables and the run's toolchain digest and kernel replays (the proof receipt refuses such overlays) |
| `AIR2LEAN_UNIT_OWN_TREE: "1"` | changes sources in place (the mutation shards): it runs in its own copy of the checkout, below `.lake/check-tree/units/` and removed with the run |
| `AIR2LEAN_TOOLS: node` | needs these programs on `PATH` (not checked on a host where its native runs are left out; see below) |

A copy rather than running alone: the five mutation shards then run side by side, and none holds
the host exclusively for hours. `scripts/mutate.sh` also holds a lock on its checkout for the whole
run, so two runs in one checkout by hand take turns.

**Host tools.** A step that runs a program the host may lack declares it: `AIR2LEAN_TOOLS`
(Node.js for the wasm32-wasi runs), or `AIR2LEAN_<ARCH>_RUN` for a native row's runner (qemu),
which counts only on the job's kind of host. The runner checks both before anything is made or
built. A unit whose program is missing does not start, has no pass recorded or reused and is
listed as `NOT RUN`; the other units run, and the exit status is 1. `--list` prints each unit's
`needs:` and, on a host that lacks one, `refused on this host:`, so units can be placed first.
`test_fixture_checks.py` fails for a step that reaches `node` without declaring it.

A unit whose other needs cannot be met (no exclusive admission, generated files that cannot be
made) is refused at the start with one line naming it and the need, and the run fails.
A failed unit's log ends with each step and command that failed: a guard writes a unit's output as
the unit ends, so the error itself can stand anywhere in the log.
`fixture-checks.sh` runs the units that run alone after the others (`--together`, `--alone` run
one of the two sets); inside an enclosing shared admission it refuses them, so `full-build.sh`
runs them after its own.
`--list` prints the units, their checks and the toolchains they name. The CI layout comes from
the shared cache: `github.workspace` is a directory of links to the checkout plus
`zig-air-VERSION` (`scripts/zig-air.sh`, built on a miss before the guarded run) and `host-zig`
(the row's stock Zig, also first on PATH), `runner.temp/host-zig-VERSION` the stock Zig of
VERSION; on macOS a stock 0.14.1 or 0.15.2 links with a failing `xcrun` first on PATH, as
`cas.py` builds them. A unit that names a toolchain the host cannot provide fails. On a host other
than the job's runner (the dev Mac for the x86_64-linux rows), the native-execution invocations
(a `tests/` script called with `--native…`, the convention of `scripts/target-matrix.py`) become
no-ops, and the run says how many: they execute binaries of the runner's target, so they run in
the Rosetta container (`scripts/local-ci.sh part PART`, [rosetta.md](rosetta.md)). Units run
in parallel inside their own elastic guard (`--jobs` defaults to available workers, base `--rss-mib` 4096, at most an
enclosing guard's). On the Mac the dispatcher samples spare CPU capacity every two seconds while
units are waiting, so it can fill cores released by another build. An explicit `--jobs` fixes
the worker limit. The guard still checks memory for every unit. Units run with one Lean process
each (`--lean-threads`), the longest first by the last
runs' wall times, each a sub-admission charged 1.5x the unit's largest recent sampled peak
(11000 MiB unmeasured; [build-budgets.md](build-budgets.md#elastic-workloads)); the measurements
(`~/.cache/air2lean/fixture-checks/schedule.json`) decide order and admission only. **A unit
runs unless a pass of exactly its inputs is recorded.** Its key covers everything it can read, not the files it names: the content
of every file of the checkout (tracked and untracked) and of the whole-tree generated files, every
build output of the three Lake packages (`.`, `tests/roadmap`, `tests/diff`), the Lean toolchain's
runtime digest, the content of each Zig compiler the unit names, python3, bash and git on PATH,
the host, the inherited environment (every variable but the run's own scratch, admission and
session ones), and the unit's rendered CI step (`run_inputs`, `unit_key` in
`scripts/fixture-checks.py`). So any edit anywhere runs every unit again, and only an unchanged
tree reuses passes. The runner records a pass only when the inputs match at the start and
end of the run. Left out are only the directories of `OUTPUT_ROOTS` in the same script: reports
that each run writes before it reads them, and the generated Lake workspaces (kernel replay,
extraction, mutants), whose stored results Lake uses only after comparing their trace with the
inputs above. Until 2026-12-22 the first run after any change wrote those and so recorded no pass.
Use `--rerun` to run every selected unit.

Local passes live under `~/.cache/air2lean/fixture-checks/passes`, grouped by checkout path
and Git state. When that directory is missing, `fixture-checks.py --pending` requests a
guarded run immediately. A possible hit still requires the complete input digest. When all
selected units match, the runner takes no build admission.

Local checks drop the per-call Codex ID and replace fnm's temporary shell link on
`PATH` with its resolved Node installation before hashing or running jobs. A different
installation still changes the key. An unresolved link stays in the environment.

Outside the key stay the host system below Python and the toolchains (the OS, the SDK, system
tools), the shared artifact cache (content-addressed) and a file a unit reads outside the
checkout by a path of its own. The phase once remembered a pass under a key of only the files a
unit's scanned text named by path, and of the stock compiler's path, size and modification time.
That key missed every input reached by a path built in code, a false green:
`tests/roadmap/callbacks/mutants.py` reaches `ROADMAP / "asm-effects"`, so after `theorem
elapsed_counter` in `tests/roadmap/asm-effects/AsmEnv/Proofs.lean` became `private theorem`, the
unit "test: Callback contracts" kept its key and its stale pass while `callbacks/check.sh` failed;
reuse was then off until a key over every input existed (maintainer decision on #443,
2026-10-19). The whole-tree key above is that key; the maintainer approved reuse under it on
#570 (2026-11-03). CI never reuses or records a pass (`GITHUB_ACTIONS` or `CI` set: pull
requests, `main`, the nightly and release runs): its runs stay the independent confirmation.

#### Diagnose a fixture run

Use `scripts/fixture-checks.sh --logs DIR` with a fresh directory. Add `--only TEXT`
to select units by name or check path. A full build with `--logs DIR` puts these
files under `DIR/fixtures/` instead.

| Question | Where to look |
|---|---|
| Has a unit finished? | The last line of `DIR/units/progress.txt` gives counts in completion order. A start means dispatch. The unit may still be waiting for admission. |
| Which unit failed? | Search that file for `FAILED`, then open `DIR/units/<name>.log` for the named unit if it produced output. |
| Why is there no progress file? | Check whether all passes were reused, toolchain preparation failed or the guard is still waiting. A guard outcome of `lock_busy` means the command never started. |
| Where did time go? | `DIR/units.json` records wall time, sampled peak RSS and time by process kind. The final summary lists the 20 longest units. |

Use the command's exit status for the verdict. The shared build and final input checks
can fail independently of individual units. Keep the checkout unchanged until the command
exits so that successful units can record reusable passes.

`scripts/worktree-init.sh` passes `--no-fixtures` to the full build (it prepares a worktree, it
does not test one).

One derivation names the modules: `python3 scripts/lean-deps.py --all` for the full build (CI's `lake`
job builds exactly `scripts/full-build.sh --targets`), `python3 scripts/lean-deps.py --build FILES` for
the imports of one check's Lean files (what the `check.sh` scripts run first).
`scripts/worktree-init.sh` and `scripts/preflight.sh` (unless `--no-translator`) run the full
build. Run it after merging `main` and before checks that elaborate Lean files with
`lake env lean`. See the [merge workflow](../CLAUDE.md#workflow) for the light PR gate.

### Runtime root

`assurance/runtime-root.json` declares the Lean runtime root, the one module that generated code
and executables import (`import ZigLean`), and the theory floor: the modules that carry the proofs
about the runtime's own definitions (`ZigLean.Mem.Lemmas`, `ZigLean.Conc.Lemmas`,
`ZigLean.Float.Lemmas`) or about its schedules (`ZigLean.Conc.Fair`, `ZigLean.Conc.Total`). A module is
proof-only when its import closure contains a floor module. `scripts/lean-deps.py --runtime-root
check` (preflight) fails, with the import chain, when the root's closure reaches one. This is what
lets `scripts/mutate.sh` run its differential windows on the root as committed: Lean-runtime
mutants (d, f, k, n) correctly break those lemmas, so a proof-only module reachable from the root
would stop `scripts/diff.sh` before its `TOTAL` line. A proof imports the proof-only module it
needs (`import ZigLean.Conc.WeakCas`); the root does not.

The translator (`Air2Lean.Main`) is a second root in the same file, with a floor of its own: the
modules that prove what a certificate evaluates (`Air2Lean.PolicyEval`, `Air2Lean.PolicyTable`) and
that Canon's rewrites compose (`Air2Lean.RenumberProgram`, `Air2Lean.CanonChain`). A translator
mutant of `Air2Lean/Memory.lean` (bd) breaks such a proof, and must still give a translator whose
output its check rejects. What the translator needs of them is in `Air2Lean/PolicyNames.lean`,
`Air2Lean/PolicyCalls.lean` and `Air2Lean/CanonStep.lean`. The passes' own soundness proofs
(`Renumber`, `SemDrop`, ...) are in the files of the passes, so the translator still reaches those.

### Unit tests

CI does not gate merges, so a unit test that only a CI step ran could stay red on `main`
unnoticed. `scripts/unit-tests.py` (preflight, so the light merge gate) runs every Python unit
test that needs no Lean build and no compiler. The tests are found, not listed: every
`tests/**/test_*.py` and `tests/**/*-tests.py` is run as `python3 -B FILE`, so a new test file is
gated without an edit. A test that cannot run there (it takes a built translator, a compiler or a
report as an argument, starts `lake`, or uses build outputs when it finds them) is entered in the
script's `OUTSIDE` table with what it needs and stays where it runs: its CI step, its fixture's
`check.sh` (`scripts/fixture-checks.sh`), or the full `scripts/preflight.sh`. Of those, the tests
with an offline `--self-test` mode run in that mode. An `OUTSIDE` test that nothing runs is an error:
a workflow or a script must name its path, a shell script in its directory its file name, or a
`unittest discover -s` its directory. `scripts/unit-tests.py --list` prints where
each test stands. The runner reports the three slowest files. A full run saves elapsed times
for successful files in `~/.cache/air2lean/unit-tests/schedule.json` across local worktrees.
Unmeasured tests start first, then the longest measured tests. Filtering with `--only`
leaves the history intact. Timings affect only start order. Every selected test runs.
A test file that runs longer than `--timeout` (default: the script's `TIMEOUT_SECONDS`) is stopped
and has failed (`scripts/par.py`, `Job.timeout_s`), so a hung test fails the gate. Preflight also runs `scripts/review-checks.sh`, the regressions of the shell
scripts, which likewise start no Lean and no compiler.

Preflight also runs `scripts/doc-links.py`: every Markdown link and anchor in the tracked files,
and every `docs/<page>.md` or `<page>.md#anchor` named in a script, workflow, data file or Lean
comment, must resolve (offline; external URLs are not fetched).

### Current declarations

- Narrowed to top-level directories (from the syscall traces of run 38187552806 under the
  former tracer, then coarsened so that a new file in an already-read directory needs no
  declaration change): the three build-mode rows and the five mutation shards (`Air2Lean`,
  `Proofs`, `ZigLean`, `assurance`, `examples`, `scripts`, `tests`, `zig-patch` and the Lake
  files), the lean rows of 0.14.1 (the same without `examples`), 0.15.2 and 0.17.1 (plus
  `case-studies`, `tutorials` and `docs/allocation-policy-report.json`, the one file under
  `docs/` they read). `aarch64-linux`, `bitops-native-arm` and `build-modes-aarch64-linux` from
  the traces of runs 38166335511 and 38173731089.
- Every tracked file except the prose documentation (`docs/**`, top-level `*.md`), plus the
  documentation files their gates read (found with `scripts/local-ci.sh discover`, which
  attributes every read to its step): `docs/allocation-policy-report.json`; `README.md` for the
  host-accounting claims of the golden rows; `docs/premises.md` for `audit` and `receipt`;
  `docs/c-frontend.md`, `docs/env-boundaries.md`, `docs/premises.md`, `docs/std-models.md`,
  `docs/target-matrix.md` (its generated tables) and `docs/trust-report.md` for `inputs`. These are the 0.16.0 `golden`, `lean`, `inputs`,
  `native` and `audit` parts, the golden rows of 0.14.1, 0.15.2 and 0.17.1, the macOS rows and
  the aarch64-linux jobs. They were commit-bound (their gates read `HEAD`) or `"reuse": false`
  (`audit`: under the former tracer it exceeded the job limit); in the restricted checkout
  `HEAD` is a function of the key.
- The whole tree: `test/0.16.0/receipt`. A proof receipt over a restricted checkout records the
  withheld files as withheld without reading them (`tree.withheld`) and is never a release
  receipt (`proof-receipt.py verify --release` and `artifact-manifest.py` refuse it); the
  receipt row's gates use its receipt as a release-grade one (the coverage report's exported
  stage), so it keeps the whole tree and a documentation change executes it (about 16 min).
  Binding receipts to the build inputs only would change what a receipt attests: a separate
  decision.
- The whole tree: `test/0.16.0/docs`, the gates that read the prose documentation (support
  matrix, theorem inventory, mutation map, build-mode records, host accounting: `README.md`,
  `PLAN.md`, `ROADMAP.md` and every `docs/*.md`), split out of `inputs` so that a documentation
  change executes only this small part.
- `"reuse": false` (always run, whole checkout): `generated` and `provenance`. Their artifacts
  are published as this commit's `generated` branch entry, which binds the commit and its tree
  (docs/ci.md#whole-tree-generated-files): a result passed by reference to another commit's run
  has no such artifacts. `provenance` also builds the receipt that binds the tested revision.

## Local runner (`scripts/local-ci.sh`)

`scripts/local-ci.sh targeted <version> "<examples>" | full [version] | part|discover <job/part> |
matrix | mutations` runs CI's rows in a local Ubuntu 24.04 container (Python 3.12, pinned x86_64
Lean/Zig, matching CI's float/export target). The 0.14.1 row uses CI's restricted examples;
0.15.2 also builds the macOS threadsync translation's proofs. If every full-version row already
passed locally, run `mutations` to finish the matrix without repeating them. Full, matrix and
mutations modes execute the actual shell steps and environments from
`.github/workflows/ci.yml`, including coverage, budgets, project/flow gates and proof
receipts. Before builds and between matrix rows, the local runner prunes recognized
Lake v4.34.0 module artifacts whose declared repository module has no tracked current
`.lean` source. It preserves current modules and never clears package/toolchain caches;
unsafe symlink paths fail explicitly. Unsupported workflow syntax fails explicitly. Only checkout/cache/upload
actions and the three equivalent pinned tool setup recipes are replaced locally.
Matrix rows and mutation shards run sequentially in one container limited to 8 GiB
memory (including swap), two CPUs and 512 processes. The container always uses
`linux/amd64`, preserving CI's x86 shell, coreutils, example selection and GNU
compiler target. On an arm64 Docker engine, only Ubuntu's Python 3.12 and its YAML
package use native arm64 binaries; Python memory gates then exclude x86 emulator
overhead. Lean, Zig and other tools remain x86 binaries. The first compiler build
can be slow. Docker Desktop provides the required binary emulation on Apple
Silicon; an arm64 Linux engine needs x86 binfmt support.

The runner snapshots current contents of Git-tracked files, including staged additions
and unstaged edits/deletions. Stage new source files first (`git add`); untracked files,
Git metadata and host `.lake`/compiler caches are excluded. Tests work on a private
writable checkout, so generated translations and mutation tests never change host files.
Zig and elan downloads use the checksums in `zig-patch/versions.toml`; Lean uses
`lean-toolchain`. Linux toolchains persist in `air2lean-local-linux-toolchains`
(override with `AIR2LEAN_LOCAL_TOOL_VOLUME`); Lake outputs persist in separate
`air2lean-linux-amd64-*` volumes, namespaced by the toolchain volume name so
different toolchain volumes also have separate Lake caches. Concurrent runs sharing these
caches are rejected. GNU `timeout` (or macOS `gtimeout` from coreutils) bounds each attached
run to six hours; override with `AIR2LEAN_LOCAL_TIMEOUT`. Without it, stop the runner
with Ctrl-C. Cleanup removes only its own container and temporary source snapshot.
Published reports, receipts and the container log are exported to a unique run directory under
`.lake/local-ci-results`, whose absolute path is printed on success or failure.
Set `AIR2LEAN_LOCAL_RESULTS` to use another parent directory. Each matrix row has
its own output directory in the container; export gives files the host caller's
ownership. Workflow scratch cleanup still runs as written. If export fails, the
runner reports failure and retains its stopped container for recovery. Results are
excluded from source snapshots.

## Rollout order

1. This document (first commit).
2. Cache hygiene and build-ahead: `ci-cache.yml`, restore-only rows, `lake`/`zig-air` artifacts,
   per-version compiler keys, cleanup. Measurable on its own.
3. macOS: warm `Proofs` in the macOS cache.
4. Merge queue triggers, PR-head checkout, `release-record`/`target-matrix` evidence rules.
5. Reuse with a syscall tracer (PR #141-#153), replaced by the restricted checkout (PR "CI:
   restricted checkout"): reuse in PR and queue runs, nightly full run, release records by
   reference.
6. After merge: ruleset with `all-checks` and the merge queue (`gh api`), verified with a test PR.

## Expected savings

- Merges: one full run per merge (queue) instead of one per PR push plus one per `main` push.
- PR pushes: parts whose inputs a push does not touch are free. Lean sources are inputs of every
  Linux row (each consumes the `lake` build), so Lean changes still re-run most rows; tooling,
  test, documentation and assurance-record changes re-run only the rows that read them.
- macOS rows: about 8-10 min instead of 13-19 min (proof build incremental from `main`).
- Cache: about 1.5 GB of `main` entries instead of 10.9 GB, so no `main` miss through eviction.
- The measured before/after (wall time, runner minutes, queue time) is in the PR description.
