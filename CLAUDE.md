# CLAUDE.md

Start with the [current goal](ROADMAP.md#current-state) and the branch handoff.
Use `python3 scripts/register.py remaining` for the shortlist and
`python3 scripts/register.py show ID` for one acceptance section. Read the matching
`assurance/register/ID.md` for prior work. Avoid loading entire generated tables into context.

## Direction

- **Long-term over band-aid.** Pick the decision that serves the project long term. Do not take a
  short-term workaround that will have to be redone.
- **Full language support, not snippets.** Implement general support for a Zig feature, type, std
  module or target. Do not prove one code snippet in a way that breaks when the code changes. A
  proof should follow from general semantics and reusable rules.
- **Build generic, prove individual items against it.** Every proof splits into a generic part
  stated once for all instances (a contract, an interface, a library rule, a model of a whole
  family) and per-item obligations that each concrete instance discharges. A client relies only on
  the contract, never on which instance it gets: code that calls through a vtable, callback,
  allocator, `Io`, generic type parameter or OS primitive is proved for *every* implementation; each
  implementation in the program proves the contract; an implementation from outside enters only
  as an explicit premise; no contract means fail closed. The same holds for features: model the
  whole family (all widths, all value kinds, all versions, all targets) and let examples be
  instances, never one-off proofs. See `docs/interfaces.md`.
- **General tactics over module-specific ones.** A proof about a module supplies its invariant and
  little else; the generated code is walked by general tactics and rules in the libraries
  (`ZigLean`). When a module-specific tactic seems necessary, generalize it into the library
  instead. Module-specific tactic glue is debt to be removed. An upstream std change is then
  absorbed by re-translation, not by editing proofs.
- **Invariants are generated, not hand-written (P09).** Humans state the specification; an
  untrusted generator produces invariants, loop invariants, measures and bounds, and `fsym` and the
  kernel check them. A hand-written invariant is debt the generator removes. Hint producers are
  offline local solvers only; no repository code goes to an external AI service
  ([docs/invariant-synthesis.md](docs/invariant-synthesis.md), decision 4).
- **One mechanism over special cases.** When something fails, fix the underlying model, translator
  rule or proof rule. Do not add per-case exceptions, premises or allow-lists.
- **Soundness first.** A soundness finding outranks new features. Every finding needs a concrete
  counterexample or a failure scenario. Audit reports go in `docs/architecture-audit/`.
- **Fail closed.** If the translator cannot model something precisely, it rejects the input with a
  clear diagnostic. It never guesses. A conservative over-approximation is allowed when the model
  says `.illegal` where native code might not; document it.
- **No weakened statements.** Do not weaken a theorem or a spec (`AllocSpec`, `FAllocSpec`, the
  sync specs) to make a proof go through. Report the exact obstruction, with a kernel-checked
  counterexample where possible.
- **Decide yourself.** Apply these rules without waiting. Ask the maintainer only for what this
  file reserves to them (a framework, statement or premise change, a side track) and before
  outward-facing actions.

- **Zig 0.17 first, older versions still supported.** New features, std translations, targets and
  proofs target Zig 0.17 first. Solve gaps in older versions too. An older version may be left
  partially supported only when supporting it would weaken support for another version. Then it
  rejects the construct with a clear diagnostic and is never mis-modelled.
- **One release per minor line: the newest patch.** Each minor line in `ZigVersion.all`
  (`Air2Lean/Air/Dialect.lean`) is supported only at its newest patch release. A new patch
  release replaces the old one everywhere (registry, pins, compiler patch, goldens, coverage);
  notes that date a language change stay. The translator is shared; a version only selects its
  deltas.

## One proof framework

- **There is one proof framework: the full-state separation logic with `fsym`.** Proofs are
  `FTriple` (partial), `FTotalTriple` (total) or `CTriple` (concurrent) and are walked by `fsym`
  ([docs/sep-full-state.md](docs/sep-full-state.md),
  [docs/proof-automation.md](docs/proof-automation.md)).
  Termination, cost, stack room and allocation bounds are resources or pre/postconditions inside
  these judgments, not judgments of their own.
- **This framework is the end state; build toward it, not toward an intermediate.** There will be
  no second migration. Every change is a permanent part of the final architecture: no
  temporary judgment, shim, bridge, copied rule, per-module tactic or "for now" workaround that
  a later step must undo. Something that must exist only transitionally (a re-export shim, a
  hand-written rule `fsym` cannot derive yet) needs a recorded deletion plan (an engine ledger
  row or `legacy-to-retire` entry) in the same PR. If a task seems to need a different logic,
  judgment or engine design, stop and report it as an architecture question instead of
  building it; changing the framework itself is a maintainer decision.
- **Extend it, never fork it.** New capability comes as library lemmas and `@[fsym]` rules.
  Do not add a new judgment (`…Triple`, `…Returns`, `…Within`, `Stops`, `Halts`, …), tactic
  (`syntax`/`macro`/`elab … : tactic`), proof template or automation, and do not bring back the
  deleted legacy layer (`Triple`, `TotalTriple`, `TTriple`, templates;
  [docs/legacy-retirement.md](docs/legacy-retirement.md)). If `fsym` cannot do something, stop and report
  the exact missing rule or engine feature instead of building around it.
- **The allow-list is the gate.** `assurance/proof-framework.json` lists every judgment and
  tactic and every file that still uses the legacy layer; `scripts/proof-framework.py` (preflight,
  so CI) fails on new entries, and the lists only shrink. An addition carries a recorded approval:
  the coordinator records the entries it approved (`"approved"`), and a status change needs the
  maintainer's (`"status_approved"`; [docs/proof-framework.md](docs/proof-framework.md)).

## Coordination

- **One goal at a time.** Parallel work serves the current project goal (ROADMAP.md, "Current
  state"). A side track starts only with the maintainer's approval, and a parked track keeps a
  handoff and a pushed WIP branch.
- **Scope agents to the framework, not just to a requirement.** Every task brief names the
  framework rules above. "Make requirement X complete" never licenses new machinery.
  Name one acceptance criterion or shared blocker, the check that demonstrates progress and
  the stopping point. When several lanes hit the same blocker, give it one owner. Hand off
  dependent work with a reproducer and resume when the fix is available. Report what now
  passes on main, what remains blocked and the next check. Count ready work separately.
- **Few branches, short-lived.** A branch merges or is closed; no stacked chains of PRs on unmerged
  branches. Right after a merge (Workflow, step 5), without asking, remove its clean worktree (a
  dirty one goes to its owner first) and archive its handoff.
- **Nothing stays on a build host.** What a task puts on p0, arc or neo (job checkouts, build
  outputs, containers, images, temporary files) is removed when its branch is merged or the task is
  done. A periodic check removes what was left behind. It keeps what is in use, has uncommitted
  changes or has a commit that is not on GitHub, and reports it.
- **Before merging, check the diff for new judgments, tactics or legacy-layer additions.**
- **Fresh agents over long ones.** Retire an agent at a phase end or once its context passes 400k
  tokens; a fresh agent continues from its handoff file. Resume an agent only for a small
  follow-up. Give routine work (tooling, docs, regeneration, searches) to a cheaper model and
  semantics, soundness and proofs to the strongest.
- **Never cancel or re-run CI runs** without asking the maintainer. Every actor posts from the same
  account, and the maintainer re-runs cancelled runs on purpose.

### Claude and Codex

- **Either agent can merge any PR**, including its own, without a handoff or approval from
  the other agent. Follow the same Workflow below for review, simplification, local checks,
  merge and cleanup. Merge one PR at a time and verify the head still matches the checked commit.
- **Coordinate on the PR.** Keep questions, findings and decisions in the description, reviews
  and comments. Both agents use the maintainer's account, so identify coordinator comments
  with `<!-- coordinator -->`.
- **Difficult topics are worked out together, not ruled on in one line.** This covers a design
  choice, a framework or statement boundary, and a soundness finding. On the PR:
  - each side states its options with concrete counterexamples or failure scenarios;
  - each option is checked against this file (end state, generic, fail closed, no weakened
    statements, lowest-level primitives);
  - each side challenges the other's proposal;
  - the two converge on one recommendation, recording the alternatives they rejected and why.

  A maintainer decision (a framework or statement change, a new premise) goes to the maintainer
  with that recommendation. The decision is posted on the PR. If it is permanent, it is also
  recorded where it belongs: an engine-ledger row or the docs.
- **Codex's working rules.**
  - Push early: open a draft PR with the first real commit.
  - Split a PR whose parts need different review depth (for example, premise additions and
    premise removals).
  - A proposal goes in the PR body and a blocker in an engine-ledger row, never a standalone doc.
  - Run at most three heavy build lanes at once.
  - Never use `git stash`: it is shared across worktrees.

## Trusted base

- **Allocators, threads and IO come from translated real Zig code.** Prove them down to the OS
  primitives: `posix.mmap`/`munmap`/`mremap`, futex, clone/pthread, and macOS malloc/free (OSM-02).
  Never hand-write a model of a std module. Legacy hand-written allocator models are to be removed,
  not extended.
- **Every assumption is an explicit premise** with an ID in `docs/premises.md` and
  `assurance/premises.json`. This includes OS behaviour, CPU count, spawn policy, allocator thread
  safety and opt-in admissions such as `--assume-no-libc`. Claims list their premises.
- **C goes through `zig translate-c`** and the existing pipeline. There are no C-specific runtime
  models.
- **Upstream Zig bugs** are drafted in `docs/upstream/` and each gets a row in the table in the body
  of our issue #131; no separate issue per bug. They are never filed upstream without the
  maintainer's decision.

## Workflow

- Run `/review` and `/simple` on every PR. Keep PRs small. Use the repo's
  [cleanup skill](.claude/skills/simple/SKILL.md) inline by default. Keep the diff in context
  across both passes and refresh changed hunks after fixes. Report both passes and their scope.
- **Finish ready work first.** Use a fixed main SHA for each lane. Keep ready heads in the
  handoff with their base, checks and blockers. When a head is ready, start landing it before
  opening another lane. If the maintainer requests a batch, freeze its member SHAs before
  regeneration or builds. Queue later heads separately. Only fixes needed to land that set
  reopen it. Record the new SHA and recheck affected work. Never start lanes from a moving batch.
- **Light merge gate; CI does not block** (maintainer decisions 2026-10-12 and 2026-11-04: end
  results over per-PR checks). Before merging:
  1. Merge `main` into the PR.
  2. On that merged tree, build the Lean modules the PR changes and their importers
     ([guarded build example](docs/build-budgets.md)).
  3. Run the PR's own unit tests and the check scripts of the fixtures it changes.
  4. Run `scripts/preflight.sh --no-translator` once. It runs both `scripts/no-sorry.sh`
     and `scripts/proof-framework.py`. Check the exit status.
  5. Merge it at once with `gh pr merge <N> --admin --merge` (never a squash), one PR at a time.
     GitHub deletes the remote branch on merge; delete the local branch only after the merge
     succeeded.

  Keep the tested revision fixed through the gate. If main moves after a pass, merge main
  again, rebuild the touched modules and merge. A failed stage fails the run even if a later
  command succeeds. Keep the log, report the failed stage and fix it before retrying.
  Leave full builds, full fixture checks, native rows and regeneration to main health unless
  the task itself requires them. Use the fixture cache unless fresh evidence such as mutation
  kills is required.
- **Main health run.** About every 3 hours, `scripts/preflight.sh` (full build and fixture checks)
  and `scripts/regen.sh` run on `main`. A red result is fixed forward at once, ahead of feature
  work, and stale generated files go into one regen PR. CI still runs on every PR and on `main` as
  a warning.
- Every executing CI part runs in a restricted checkout that withholds undeclared files, and the
  nightly run executes everything unrestricted (docs/ci.md#restricted-checkout).
- **Whole-tree generated files are never committed in PRs** (`assurance/generated.json`: coverage
  inventories, theorem inventory, premise index, provenance manifests, pins and receipts). CI produces them on the
  merged tree and publishes them on the `generated` branch (docs/ci.md#whole-tree-generated-files);
  `scripts/generated.py materialize` (or `fetch`/`regen`) puts them in a checkout.
- **Every Lean run goes through `scripts/build-guard.py`** (`lake build`, `lake env lean`, a
  fixture check script), within its memory cap: the machines are shared. Do not kernel-evaluate a
  large module (`decide` over a whole std allocator); check small concrete values or a symbolic
  counterexample instead. Regenerate the other generated files (theorem inventory, goldens,
  `Gen.lean`) rather than hand-merging them.
- After merging `main`, run `scripts/regen.sh` (`--pr` skips whole-tree files).
  Extend `scripts/regen.py` for missing steps. Never write private regeneration scripts.
- **The requirement register is data.** Never hand-edit the register table, the counts or the
  acceptance sections in `ROADMAP.md` / `remaining-acceptance.md` (between `register:` markers).
  Edit `assurance/register/<ID>.md` (status, row, acceptance), then run
  `python3 scripts/register.py generate`. See [register conversion](docs/ci.md#requirement-register)
  for branches with edits to generated sections.
- On the dev Mac, set `AIR2LEAN_CAS_DIR=$HOME/.cache/air2lean/cas`: worktrees then share patched
  compilers (`scripts/zig-air.sh <version>`), Lean build outputs and AIR exports. Unset (CI), nothing
  is cached. See [docs/build-cache.md](docs/build-cache.md).
- **Worktrees live in `.claude/worktrees/<name>`** (gitignored), never beside the repo:
  `git worktree add .claude/worktrees/<name> -b <branch> origin/main`.
- Start every new worktree with `scripts/worktree-init.sh [--zig <version>]`: it builds the Lean
  packages through the shared cache (only modules no worktree has built yet are compiled), the
  requested patched compilers and the generated files.
- **Local first.** Every CI part can be run on the development Mac. CI is never the test loop and
  never a merge gate. Do not push to find out whether something is still red.
- **x86_64-linux runs locally under Rosetta.** Native x86_64-linux runs (build modes, native
  differential, harnesses) go in a `--platform linux/amd64` Docker container, which runs under
  Rosetta at near-native speed. Never copy `-z norelro` into a script: source
  `scripts/rosetta.sh`, append `${AIR2LEAN_ROSETTA_LINK_FLAGS:-}` to every `zig build-exe` whose
  x86_64-linux output runs, and run `zig build` through `air2lean_rosetta_run`. Use
  `qemu-x86_64` only for a binary that still fails, and record its `readelf -lW`
  ([docs/rosetta.md](docs/rosetta.md)). aarch64-linux runs go in a native `linux/arm64` container,
  and aarch64-macos runs on the host. No platform needs CI just to get a result.
- **Agents keep a handoff file** `~/.cache/air2lean/handoffs/<branch, / as __>.md` (goal, done
  SHAs, running command and log, ordered next steps, findings, checks) so a fresh agent can resume
  at any time. Rewrite it after each milestone, before a long run and at least every ~15 tool
  calls, and commit WIP regularly. Helper scripts go in a private scratch directory, never a shared
  one.

## Agent working style

- **Edit code with the Edit and Write tools**, never with `python3 - <<EOF … open(p).write(…)`,
  `sed -i` or heredocs. Read files with Read and search with Grep/Glob, not `cat`/`sed -n`/`grep`
  in the shell.
- **Inner loop: build only what you changed.** While working, build the touched module
  under the guard or run the one check script of the fixture.
  For an `fsym` engine edit, that is the regression library `SepAuto` and the proof it is for;
  collect engine changes and rebuild their importers once per batch, before it lands
  ([docs/build-cache.md](docs/build-cache.md#proof-fixtures)).
  For shared work, assign one owner to each required full build of the same tree and target.
  Record the job, host and log once. Avoid simultaneous full builds on multiple hosts for
  the same result. When a job is queued, inspect admission waits before submitting more work.
  Before merging, run the light merge gate above, not the full checks.
- **"Full build" means `scripts/full-build.sh`** ([docs/ci.md#full-build](docs/ci.md#full-build)):
  every ZigLean/Air2Lean module, Proofs and the tests/diff libraries, under build-guard. A bare
  `lake build` builds only the default targets and leaves the full-state logic and Proofs stale.
  Run it after merging `main` and before any check that elaborates Lean files with
  `lake env lean`. The main health preflight includes this full build.
- **No polling.** Do not loop on CI or on other agents; CI does not gate merges. Prefer one
  background completion notification per job. Record its ID, SHA and log in the handoff.
  For `fixture-checks.sh --logs DIR` use a fresh DIR. For a status request, read the last
  line of `DIR/units/progress.txt` and any `FAILED` lines before opening individual logs.
  Do independent work or yield. Read a bounded error excerpt on failure. If notifications
  are unavailable, set a deadline and use at most one `until` loop. Wait on a log line
  (`until grep -qE "<done>|failed" <log>`), never on `pgrep -f <pattern>`: the pattern matches the
  waiting shell itself, so the loop never ends.
- **Measure locally.** For a retrospective run `python3 -B scripts/session-usage.py SESSION.jsonl`
  on the coordinator log. Add `--compare BASE TIP` for requirement, engine and workaround
  counts at two commits across all contributors. Compare cache writes and output per landed
  change separately from cache reads. Keep transcripts private.
- **Stop only your own processes.** Many agents share this machine. Kill a process by the PID you
  started (`$!`, a recorded PID file), never by a pattern (`pkill -f …`, `killall`): a pattern
  also matches other agents' builds and wait loops.
