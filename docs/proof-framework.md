# One proof framework

Every proof about a translated program uses one logic and one automation:

* **The full-state separation logic** ([sep-full-state.md](sep-full-state.md)): `FTriple P c Q`
  (partial correctness), `FTotalTriple P c Q` (total: `FTriple` and `FReturns`) and `CTriple P x Q`
  (a concurrent function read in its thread), over full-state resources (`FAssn`: bytes with
  atomic-tag constraints, block knowledge, extents, ghost ledgers). Allocators meet `FAllocSpec`.
  An error outcome (a program that throws `.illegal` or panics) is `FErrTriple E P c Q`: total
  correctness whose errors meet `E` (maintainer decision 2026-12-20,
  [sep-full-state.md](sep-full-state.md) §Error outcomes); `FErrTriple (fun _ => False)` is
  `FTotalTriple`, and `FTriple`/`FTotalTriple` still exclude errors.
* **The symbolic executor `fsym`** (`ZigLean/Sep/Fsym/Auto.lean`,
  [proof-automation.md](proof-automation.md)): a proof supplies the statement and the invariants;
  `fsym` walks the generated code with the library's rules.

The library grows by **lemmas** (rules, entailments, arithmetic facts) and **`@[fsym]` rules**
(and the other registries of `fsym`, all in `ZigLean/Sep/Fsym/AutoAttr.lean`: `@[fsym_atom]`,
`@[fsym_facts]`, `@[fsym_run]`, `@[fsym_provider]`, `@[fsym_plan]`, `@[fsym_drop]`, `@[fsym_view]`,
`fsym_norm`, `fsym_arith`). Nothing else: no new judgment, tactic, template, attribute, simp set or
parallel automation. When `fsym` cannot do something, the exact request (the goal, the missing
step, the rule it would need) goes to the coordinator, and the work stops there (CLAUDE.md, "One
proof framework").

## The ratchet

`scripts/proof-framework.py` (run by `scripts/preflight.sh`, so by CI) keeps
`assurance/proof-framework.json`:

* `judgments`: every definition of a program judgment in a tracked Lean file (a name ending in
  `Triple`, `TripleIn`, `Returns`, `Within`, `Stk`, `Stops`, `Turns`, `Halts`, `Template`, `Spec`,
  `WP`, …, or, whatever its name, a structural candidate: a Prop-valued `def`/`structure` over a
  program (`Result`, `MemM`, `ConcM`, `CoN`, `StateT`, `Proto`) and an assertion or postcondition;
  a structure with program fields and an assertion field or a field that states a judgment
  (`FTriple`, `CTriple`, `P.WP`, any name of the list above that it does not bind as a variable),
  however its postcondition is written: a fixed named postcondition (`tailPost`) counts too (the
  `*Impl` contracts, `ResetLedger`); a Prop-valued structure relating two memories (`FStepIn`)),
  with its module and status;
* `tactics`: every tactic declaration (`syntax`/`macro`/`elab … : tactic`) and every extension of a
  tactic declared in another module (`macro_rules`), with module and status; likewise every
  command (`… : command`, kinds `command` and `command-rules`), because a command elaborator can
  add, hide or rewrite declarations (the deleted `when_defined … end_when` elaborated its theorems
  only when a constant existed);
* `registries`: every declaration of an attribute or a simp set, with its kind (`attribute`,
  `simp-set`, `rule-set`) and module: the commands `register_simp_attr`, `register_label_attr`, …
  and the calls of a registration function (`registerBuiltinAttribute`, `registerTagAttribute`, …),
  which stand in an `initialize` or `builtin_initialize`. A registry is a second way to add automation next to
  `@[fsym]` and `fsym_norm`, so a new attribute or simp set is a reviewed decision like a new tactic.
  Applying one (`@[fsym]`, `attribute [fsym] …`, `simp [fsym_norm]`, `simproc [fsym_norm] …`) is
  not a declaration and is not recorded;
* `legacy_users`: every Lean file that imports a module of the legacy concurrent chain
  (`ZigLean/Conc/{Own,Csl,TlsLemmas,Witness,Lock,LockBase,LockRules}`) or names a legacy triple
  (`Triple`, `TotalTriple`, `TTriple`, …). The legacy logic is deleted and the list is empty; the
  check stays so that none of it comes back. The modules of the legacy sequential logic are not
  matched by name: `ZigLean/Sep` is the directory of the one logic;
* `tactic_uses`: per file and per tactic, the number of uses of every tactic with kind `syntax` and
  status `legacy-to-retire`, found as a word match in
  the code outside comments and strings. Declaring such a tactic is gated by `tactics`; this list
  gates building new proofs on it, so a new file cannot import the tactic's module and call
  it without a reviewed addition. A new file or a rising count fails, also against the
  base (unless the entry records `"approved"`); a falling count is stale (`--write` lowers it).
  A local name equal to a retiring tactic also counts, a conservative over-approximation. The
  list is empty: the last such tactic, `within` of `ZigLean.Sep.Core.Extent`, is deleted (its
  uses are `fsym_entail` on the `Within X P` goal).

Status is `target` (the framework above) or `legacy-to-retire`. The check fails on anything new
and on entries that no longer exist (delete them: the file is exact). Against the base branch the
file only shrinks; an addition carries `"approved": "<coordinator, date, PR>"`, which the review
of that change checks. A new `@[fsym_…]` attribute of `fsym` itself is such an addition. A
status is part of the ratchet: an entry `legacy-to-retire` on the base stays so, also when it
moves to another module, unless the entry records the maintainer's `"status_approved"`.

## From the legacy judgments and tactics to the framework

| legacy | where | target |
| --- | --- | --- |
| `Triple` | `Sep/Triple` (deleted, D-e) | `FTriple` over `up P`; the strength lemma `FTriple.toTriple_on` gives the legacy statement back on every `Mem.FSeqPlain` memory (`Mem.FSeq` without a stack budget, which the legacy logic does not have; Plan A, D1) |
| `TotalTriple`, `Returns`, loop rules | `Sep/Total`, `Sep/Loop` (deleted, L13) | `FTotalTriple`, `FReturns` (`FTotalTriple.toTotal_on`); loops: `Core/Loop` |
| `TotalTripleIn`, `TotalTripleStk` (#166) | `Sep/Total` (deleted, L13), stack work | `FTotalTriple` whose precondition owns the room it needs (a stack-room resource) |
| `TotalTripleWithin`, `FailsWithin` (#166), `Sep/Cost` | `Sep/Bounded`, `Sep/Cost` (deleted, L8) | `FTotalTriple` with a cost resource (credits in the ghost state, spent by the step rules; `Core/Cost`: exact counts, tight bounds, counted loops) |
| `TTriple` (`TTripleIn` and `Conc/TlsLemmas` deleted) | `Conc/Own` (deleted, D-d) | `FTTriple` in a thread, `CTriple` (thread-local resources in `FAssn`; Plan A4) |
| `EventuallyReturns`, `EventuallyReturnsUnder`, `ReturnsWithin`, `Stops`, `Turns` (#178) | `Conc/Total` | `Proto.WP` with the opt-in turn cost `Proto.cost`, concluded by `Proto.returnsFair` (weakly fair oracles, SCH-01) and `Proto.returnsWithin` (all oracles; coordinator decision 2026-10-12, [sep-threads.md](sep-threads.md) §Termination; a `CTriple` answers solo stops only, a spawn/join fails closed). The three outcome predicates stay as `target` vocabulary of `Sched.run` (maintainer 2026-11-25); `Proto.eventuallyReturnsUnder` and `Proto.returnsWithin_total` conclude them |
| `MemM.Halts` (#178) | | a consequence of the total step rules (`FReturns`) |
| `LoopTemplate`, `DispatchTemplate`, `DispatchSpec`, `RecTemplate` | `Sep/LoopTemplate`, `Sep/DispatchTemplate`, `RecTemplate` | loop, dispatch and call rules for `fsym` (`Core/Loop`: `FTotalTriple.loop_ghost`, `FTriple.loop`; recursion by `FTriple.admissible_fun`) |
| `AllocSpec` | `Sep/AllocSpec` | `FAllocSpec` |
| `MutexSpec`, `CondSpec`, `FutexSpec`, `WaitGroupSpec`, `EventSpec` | `Conc/Spec/*` (deleted, L21) | `MutexImpl`, `CondImpl`, `EventImpl`, `WaitGroupImpl` over the model futex's rules ([thread-specs.md](thread-specs.md)) |
| `Sem.Spec`, `CancelSpec` | proofs (deleted: `Sem.Spec` with Sync/Semaphore, D-d; `CancelSpec` written out as the futures protocol's result predicate) | the same contracts stated with `CTriple` (Plan A4) |
| `TimedBudget.Spec`/`WithinSpec` (2026-11-25) | renamed `TimedBudget.SolverPost`/`BudgetPost` (bodies unchanged); the asm-wrappers `Spec`, a data structure, is `Interp.Insn` | postconditions on a solver `Verdict`: they take no program and no precondition, so they are not judgments and are off the allow-list |

`Float.AllowedSpec` is `target` (maintainer, 2026-10-18, #439): it is the pure-result fragment. It
states that a float computation succeeds and that every result IEEE allows for it satisfies the
postcondition, which neither an implication nor the model's own result alone states.

| legacy tactic | where | target |
| --- | --- | --- |
| `sep_step`, `sep_steps`, `sep_unfold`, `sep_intro`, `sep_ret`, `sep_close`, `sep_split` | `Sep/Step` (deleted, L6) | `fsym` |
| `sep_normalize`, `sep_frame` | `Sep/Automation` (deleted, L6 D-b) | `fsym` (frame inference is the planner) |
| `sep_from`, `tame_prim`, `tame` | `Sep/AllocSpec/Wrappers` (deleted, L6 D-b), `Core/Tame` (`tame` deleted, L16) | native `@[fsym]` rules (no lifting) |
| `within` | `Core/Extent` (deleted, engine-ledger row 9) | `fsym_entail` on the goal `Within X P` |
| `conc_norm` | `Core/Conc` (`conc_norm` deleted, L16) | `fsym_norm` (`gen_norm` of `Sep/Base/Norm` is deleted: its lemmas are in `fsym_norm`) |
| `unroll_solo` | `Full/Unroll` (module deleted, L16) | the partial fixpoints' defining equations (`unfold`), then `decide +kernel` |
| `loop_template(?)`, `dispatch_template(?)`, `rec_template(?)` | templates | `@[fsym]` loop, dispatch and call rules |
| `vc_gen(?)`, `#vc_extract(_all)`, `@[vc_contract]` | `VC/Extract`, `VC/ContractAttr` (deleted, L15) | `fsym`: the VCs are its residual goals, `fsym.report` their origins; a `Result` contract through `FTotalTriple.result_spec` ([vcs.md](vcs.md)) |
| `unroll_sched` | `Conc/Unroll` (module deleted, L17) | the `zig_run` simp set unfolds the run's path, then `decide +kernel` ([proof-tools.md](proof-tools.md)) |
| `blkat_alloc` | `Conc/Lemmas` (deleted, L14) | term proofs over `BlkAt.alloc` and `BlkAt.afterAlloc` |
| `tomega` | `Conc/Spec/Count` (deleted, L18) | `Nat` library lemmas (`Nat.ne_of_gt`, `Nat.lt_of_lt_of_le`) |
| `zig_range` | `Range` | `fsym_arith` and `@[fsym_provider]` facts |
| `if_decl`, `when_defined` | `Threadsync/Variant` (deleted, L18), `VersionGate` (deleted, engine-ledger #case-family-enrollment) | one proof over a code structure with one instance per golden case |
| module glue in `Proofs/`, `tests/`, `Air2Lean/Sem` (`fma_case`, `spec_case`, `mach_step`, `word_step`, `nn_step`, `mono_step`, `ok_step`) | modules | general library lemmas or `fsym` rules (CLAUDE.md, "General tactics over module-specific ones") |

A legacy entry leaves the list when its last user is migrated and the definition is deleted
([ROADMAP.md](../ROADMAP.md), architecture work). The lanes, blockers, deletion stages (D-a to D-e)
and decisions of that retirement are in [legacy-retirement.md](legacy-retirement.md).

## Deletion plans for transitional items

A transitional item needs a recorded deletion plan in the PR that adds it (CLAUDE.md, "One proof
framework"). There are two records, both in the repository:

* a legacy-layer item (`legacy-to-retire` in the ratchet): its lane in
  [legacy-retirement.md](legacy-retirement.md);
* a workaround for something `fsym` cannot do yet (a hand-written rule, an extra hypothesis, a manual case
  split): a row of the engine ledger ([engine-ledger.md](engine-ledger.md), data in
  `assurance/engine-ledger.json`) with the workaround's files and what is deleted when the row closes.
  `scripts/engine-ledger.py check` (preflight) fails on a citation of a row that does not exist and on a
  closed row that a workaround still cites.
