<!-- Generated from assurance/engine-ledger.json by scripts/engine-ledger.py generate; edit the JSON. -->
# fsym engine ledger

Use `python3 scripts/engine-ledger.py show ID` to read one entry. The status field is current.
Historical notes can describe work that was still open when the requester wrote them.

Engine features and fixes that proofs and libraries needed from `fsym`, and the workarounds that stand
in for the missing ones. This is the recorded deletion plan that CLAUDE.md asks for: code cites a row as
`ledger #<id>` (or ledger `` `<id>` ``), and `scripts/engine-ledger.py check` (preflight)
fails on a citation of a row that does not exist and on a closed row cited as a workaround that is still
there. Data and rules: `assurance/engine-ledger.json`, `scripts/engine-ledger.py`. 243 rows, 69 open.

A row closes when the engine part has landed and no workaround for it is left in the tree. A PR that adds
a workaround adds or cites the row in the same PR; a PR that deletes the last workaround closes the row.
New rows use descriptive lower-case hyphenated slug ids, such as `pick-bind`; never take the next number.
Existing ids and citations stay valid, including `20a`, `21a`, `68d`, `69d`, `70d`, `P09-E1` and `T1`.
After fetching and merging `origin/main`, run `generate`, then `check`. The check rejects duplicate ids,
new numeric ids, and an id whose title differs from `origin/main` (override with `check --base REV`).
Merged id/title pairs are stable: update progress/request text to refine a row; use a fresh slug and
update its citations for a different request. Two PRs can choose slugs independently; if they choose the
same slug for different titles, preflight fails even after merging main. No shared counter is needed.

## Open rows

| Row | Title | Requester | Workaround sites | Deletion plan |
|---|---|---|---|---|
| [page-unrounded-remap](#row-page-unrounded-remap) | Page allocator proofs for mappings whose logical extent ends inside a page | OSM-01 qualification, #1193 | - | - |
| [protocol-tick-transport](#row-protocol-tick-transport) | Transport protocol observations and caller resources across composite ticks | Task09 L8b-2; Task07 challenges; PR393 comments 6271005146 and 6278792907 | - | - |
| [kernel-proj-ctor](#row-kernel-proj-ctor) | Projections of values that reduce to constructors are left to the kernel as definitional steps | L8e (Proofs.Sync.Cond loop56_body: kernel deep recursion, coordinator decision 2026-11-04: fix at the root, candidate (b)) | `ZigLean/Sep/Full/Auto.lean` | Transitional definitional projection steps in ZigLean/Sep/Full/Auto.lean: `retypeResult` (`projsEq`'s rest from simp's result to `reduceProjs`'s, arithGoals' `whnfR` after an unfolding), the `rflResult` step of a dependent field, and the reductions of request (1) that unification carries. Delete them when one proof-producing traversal replaces simp in `projsEq` (a congruence step at every argument, implicit and instance ones and binder domains included, a dependent field by `Eq.rec`), the matching sites of (1) rewrite the matched term by `reduceProjsEq` before unifying, and `projCtorStep?` is a simproc of the `fsym_arith`/`fsym_norm` sets for (4); then the `reduceProjsEq: simp's … is not …` trace goes, and `retypeResult` stays only for the `etaAll` step of `reduceProjsEq (eta := true)` (wpNorm, wpGoal), which is an eta reduction, not a projection step, and stays definitional; the row closes with sep-auto ProjCtorKernel as its regression. |
| [lake-needs-race](#row-lake-needs-race) | Lake 4.34 creates the jobs of concurrent `needs` facet keys twice and can deadlock | lake-hang lane (arc hangs of the assurance extraction and kernel-replay builds, 2026-11-04) | `scripts/assumptions.py`, `tests/roadmap/fixtures-lake/test_needs_race.py` | When a toolchain update fixes the race, the control assertion of tests/roadmap/fixtures-lake/test_needs_race.py fails. Then delete assumptions.needs_first (its callers build only the generated modules again), delete the test, and close this row. |
| [case-family-enrollment](#row-case-family-enrollment) | Remove transitional golden case-family enrollment markers | Task23; coordinator decision 6258258831 | `examples/threadsync/all-cases`, `examples/sync/all-cases` | When the last golden family is enrolled, remove every all-cases marker and the marker/history ratchet, derive all case families unconditionally from the full golden enumeration, and retire when_defined with its remaining users. Preserve complete output/import coverage and exact retranslation checks. scripts/check.sh's all-cases test then goes too: no public module is replaced where proofs build, and only the diff tree has the new translations. scripts/theorem-inventory.py's swap build of a case family's module without per-case theorems (`derived_case` returns None) goes with it: every listed theorem of a case family then has its case theorems. |
| [variants-shape-case](#row-variants-shape-case) | Variants cannot be a case family: its specs are equations over the module's own union type | enrollment batch B4 (lane enroll-b3, 2026-12-05; ledger row case-family-enrollment) | `Proofs/Variants/Proofs.lean` | Restate `scale_spec` (and the other Variants theorems a case must keep) so that no definition of the statement is over a generated type, add Proofs/Variants/ProofsCases.lean for the 0.14.1 case, delete the `all_goals simp [Shape.setField_rect]` version branch, enroll Variants (examples/variants/all-cases, the four exports, `scripts/gen-integrity.py write`) and close this row. |
| [floatops-linux-export](#row-floatops-linux-export) | Floatops cannot be a case family: no x86_64-linux export on a CPU with FMA, and one proof text per target | enrollment batch B4 (lane enroll-b3, 2026-12-05; ledger row case-family-enrollment) | `Proofs/Floatops/Proofs.lean`, `scripts/check.sh` | Make the four complete x86_64-linux exports on a CPU the model admits, state Proofs/Floatops once over the code and instantiate it per case (Proofs/Floatops/ProofsCases.lean, which the inventory then derives the listed theorems' case theorems from), delete the `first` in `floatopsTarget`, enroll Floatops and close this row. |
| [layout-types-case](#row-layout-types-case) | Layout cannot be a case family: its proofs are over the module's own union and packed types, and `setNum_spec` is one text for two translations | enrollment batch B5 (lane enroll-b5, 2026-12-05; ledger row case-family-enrollment) | `Proofs/Layout/Mem.lean`, `Proofs/Layout/Proofs.lean` | Add the hidden-tag union laws to the library and derive them from the generated layout, restate the Layout theorems as `fsym`-walked triples, delete the `first` in `setNum_spec`, add Proofs/Layout/{Mem,Proofs}Cases.lean for the 0.14.1, 0.15.2 and 0.17.1 cases, enroll Layout (examples/layout/all-cases, `scripts/gen-integrity.py write`; no export needed) and close this row. |
| [lists-open-cases](#row-lists-open-cases) | Lists' proofs are over the open-allocator translation, which is not a golden case: `Append` keeps `when_defined` | enrollment batch B5 (lane enroll-b5, 2026-12-05; ledger row case-family-enrollment) | `tests/roadmap/interfaces/check.sh` | State Proofs/Lists/Append.lean over the list's fields and a code structure with one instance per case (Proofs/Lists/AppendCases.lean, and the case theorems of Linked, Bounded, Alloc, Container), delete the remaining `when_defined` block and the `lists_tree` replacement in tests/roadmap/interfaces/check.sh, and close this row. |
| [fsym-pure-side-lemmas](#row-fsym-pure-side-lemmas) | `fsym` proves a postcondition's pure fact only from hypotheses and arithmetic, so a fact that needs a library lemma (`ItemsOk.keep`/`copy`/`push`) is left to a closer after the walk | lane lists-append (coordinator decision B, condition 3, 2026-12-20) | `Proofs/Lists/Append.lean`, `Proofs/Lists/AppendCases.lean` | Register the four `ItemsOk` lemmas, delete the trailing `all_goals` closers of `precise_pos`, `precise_zero`, `append_pos_cap` and `append_zero_cap` in the public block, regenerate the cases (`scripts/gen-integrity.py write-instances`) and close this row. |
| [threadsync-code-cases](#row-threadsync-code-cases) | Threadsync's proofs are one text over the module's own `Tgt`, gated by `when_defined` per OS: no per-case instances | enrollment batch B5 (lane enroll-b5, 2026-12-05; ledger row case-family-enrollment) | `Proofs/Threadsync/Variant.lean`, `Proofs/Threadsync/Futex.lean`, `Proofs/Threadsync/ThreadMutex.lean`, `.github/workflows/ci.yml` | Complete the Darwin mutex code structure under the os_unfair_lock decision. Instantiate the Darwin mutex, condition and clients including concrete runs, require the same namespace coverage across all profiles, then remove the six remaining when_defined blocks, Variant.lean and the CI translation swaps. |
| [code-instance-copies](#row-code-instance-copies) | A std module's code-structure instance is hand-written text repeated per translation: five copies of the `LinuxWakeCode`/`ThreadMutexCode` instance, three each of `ThreadFutexCode`, `ThreadCondCode` and `ThreadEventCode`, six of `ThreadHandoffCode` | lane threadsync-cond (PR 3 of threadsync-0141, coordinator brief 2026-12-14) | `Proofs/Threadsync/Futex.lean`, `Proofs/Threadsync/ThreadMutex.lean`, `Proofs/Threadsync/MutexCases.lean`, `Proofs/Threadsync/DeadlineInit.lean`, `Proofs/Threadsync/Cond.lean`, `Proofs/Threadsync/CondCases.lean`, `Proofs/Threadsync/Event.lean`, `Proofs/Threadsync/EventCases.lean`, `Proofs/Threadsync/Handoff.lean`, `Proofs/Threadsync/HandoffCases.lean`, `Proofs/Threadsync/Mutex.lean`, `Proofs/Threadsync/WaitGroup.lean`, `Proofs/Threadsync/WaitGroupCases.lean`, `Proofs/Lists/Append.lean`, `Proofs/Lists/AppendCases.lean`, `Proofs/Lists/Policy.lean`, `Proofs/Lists/PolicyCases.lean` | Replace the hand-written instances (`linuxWake`, `mutexCode`, `futexCode`, `condCode`, `eventCode`, the hand-off's `code`/`allCode`/`handoffCode`/`handoffAllCode`, and the case `dinit_eq`/`errno_nonneg`) and the clients' `code` instances of `ThreadMutexCounterCode` and `ThreadWaitGroupCode` (with their `kW`/`finW`/`finM`/`finWG`/`tallyInit`/`*_eq`/`dispatch_*` helpers; the struct decodes `cnt_decode`/`tally_decode` by the library lemma named in the progress) of the thirteen workaround sites by the generated ones, one per translation, delete the copies, and close this row. |
| [27](#row-27) | Planning a user rule whose precondition holds an if-guarded grant (I.owned 0 s.ptr bs = if bs.size = 0 then... | one-logic-alloc | `tests/roadmap/alloc-fba/AllocFba/Wrappers.lean` | state realloc_spec through reallocAdvanced_spec once fsym plans an if-guarded grant against the opened state; delete the inlined walk. |
| [65](#row-65) | An update's Q₀ is compared with library atoms only | fba-reset | `tests/roadmap/alloc-fba/AllocFba/Full.lean` | restate Q0 with the library definitions (`allocPost`, `pshare`, `epFee`) once tryUpd unfolds Q0's user definitions; delete the explicit-atom form. |
| [66](#row-66) | The planner cannot produce an empty region | fba-reset | `tests/roadmap/alloc-fba/AllocFba/Full.lean` | split `alloc_upd` back into carve and grant once the planner produces an empty region and carves at an exact start with a different alignment. |
| [67](#row-67) | updHeads keeps a user head folded only at Qv's top level | fba-reset | `tests/roadmap/alloc-fba/AllocFba/Full.lean` | write `fown` with `fbody` once updHeads keeps a nested user head folded. |
| [70d](#row-70d) | Conc/Returns: no client yet | csl/T-term | - | first client: a turn-counting protocol proof (T-term, research C13); if T-term is dropped, delete with Proto.cost. |
| [arena-resize-update-cost](#row-arena-resize-update-cost) | (perf) whole-state updates at every return: the arena's resize | arena-gen (arena macros -> fsym) | - | - |
| [carve-size-probes](#row-carve-size-probes) | A carve's size probes searched the case facts of other regions | arena-retain (retaining reset over wpts headers) | - | - |
| [chain-case-unfold](#row-chain-case-unfold) | A recursive list predicate unfolded by the case the loop tests | arena-retain (loop78 of the retaining reset) | `tests/roadmap/alloc-arena/ArenaSpec/Retain.lean`, `tests/roadmap/alloc-arena/ArenaSpecMacos/Retain.lean`, `tests/roadmap/alloc-arena/ArenaSpecFixed/Retain.lean` | replace the per-case bullets of `loop78_step` (ArenaSpec/Retain.lean, ArenaSpecMacos/Retain.lean, ArenaSpecFixed/Retain.lean) with one uniform `fsym` walk, drop the local `fsym_atom` attribute and delete `chain_one`, `chain_cons2`, `chain_full_cons2` and `chain_head` (Reset.lean) if no other proof uses them, once fsym unfolds a recursive list predicate by the case the step tests. |
| [P09-E5](#row-p09-e5) | @[fsym_upd] ghost-update registry keyed by heads, tried at returns | P09 | - | - |
| [residual-air-site](#row-residual-air-site) | a residual goal names its AIR instruction, so a failed obligation maps to its Zig file and line | P08 lane p08-diag (2026-12-08; report only, nothing built) | - | - |
| [golden-schema-12](#row-golden-schema-12) | the committed schema-11 goldens migrate to schema 12, so their residual goals and counterexample sites get Zig source spans | P08 lane p08-diag (2026-12-17; coordinator: not part of P08, sequenced separately) | - | - |
| [naming-simprocs-cost](#row-naming-simprocs-cost) | the name-keeping normalization costs no more than the lemmas it replaces | P08 lane p08-diag (2026-12-17; coordinator: record, do not work around) | - | - |
| [cond-start-anywhere](#row-cond-start-anywhere) | a condition's start at any point of a program: `FCond.Inv.start` asks an empty futex queue and the condition's words `Ok` at every thread | lane lock-start (2026-11-25), the rest of #lock-start-anywhere; `FRw.Base.start` (RwLockStart.lean) and `RwProd.start` (RwProdStart.lean) inherit it | - | - |
| [recursive-group-total](#row-recursive-group-total) | Generic total correctness of a recursive function group | L8b-1 tick coverage (Task 09); P03/stack | - | The manual addDown_group proof block and the gcd and factorial dispatches are gone. Keep this row open for the generic recursive-group entry point and protocol clients. |
| [fowned-bridges](#row-fowned-bridges) | Step through the WP.liftMem_fowned* / callMC_fownedS bridges | coordinator | - | - |
| [ofseq-one-liners](#row-ofseq-one-liners) | Seven remaining hand ofSeq one-liners | coordinator (critic run 9) | - | - |
| [stack-child-budget](#row-stack-child-budget) | A spawned thread's stack budget, reserve and sp token | stack-region lane (codex/stack-pr5) | - | - |
| [stack-wp-cur](#row-stack-wp-cur) | The WP walk hands cur t to a thread's segment (WP.liftMem_fownedCurS) | stack-region lane (codex/stack-pr5) | - | - |
| [allocator-creation-admissibility](#row-allocator-creation-admissibility) | Bind allocator creation admissibility to the visible instance claimed | Task10 allocator-creation soundness review | - | - |
| [admission-at-state](#row-admission-at-state) | Expose exact FAdmit side goals from the currently held full state | Task10 / coordinator PR400 comment6211941344, 2026-10-16 | - | - |
| [errok-native](#row-errok-native) | WP walk of raw MemM steps in a partial protocol: the error leaf (Proto.ErrOk) from library *_native facts | S4 (audit soundness-2026-10-14) / critic run 15 | `Proofs/Atomics/Relaxed.lean`, `Proofs/Cancel/Group.lean`, `tests/roadmap/futures/Futures/Proofs.lean` | when fsym walks raw liftMem steps of a protocol main and discharges `Proto.ErrOk` from the library `*_native` facts, replace the hand `WP.bind (WP.liftM (ErrOk.of_run rfl …))` chains in the workaround sites with `fsym` and delete the explicit `ErrOk.of_run` arguments; the invariant facts (`flag_single`, `flag_vals`, `status_bytes`) stay as the proofs' invariant. |
| [premise-runtime-fallback](#row-premise-runtime-fallback) | Conservative runtime-source premise fallback | Task 04 premise attribution / coordinator | `scripts/premises.py`, `tutorials/allocation-failure/README.md`, `tutorials/concurrent-clients/README.md`, `tutorials/cross-target/README.md`, `tutorials/external-contracts/README.md`, `tutorials/first-proof/README.md`, `tutorials/generic-containers/README.md`, `tutorials/memory-safety/README.md`, `tutorials/mutable-arrays/README.md` | Track replacement in https://github.com/riventic/air2lean/pull/418 and its fresh-main precision split. Remove broad runtime-source token attribution and the corresponding conservative tutorial additions only as reviewed family-complete declaration attribution replaces them, with fresh kernel-checked dependency graphs and source fingerprints. Every modeled semantic route needing a removed premise must reach an authenticated carrier; unresolved, new or changed routes retain fallback. A reachable carrier absent from the coarse baseline is a hard error. Regenerate the index through the official pipeline, update the exact tutorial premise lists and run scripts/tutorials.py lint, validate retained-premise and dropped-premise controls, and remove resolved workaround sites. Keep this row open while the broad fallback remains. |
| [word-family-views](#row-word-family-views) | A word's plain rules are reached only under the word's own head | arena-retain (coordinator review of #446) | `ZigLean/Sep/Full/AtomicPlain.lean` | once `viewAtoms` prefers the views that lose nothing (regression: the offset cases `store_beside_*`/`load_beside_*` of `tests/roadmap/sep-auto/SepAuto/AtomicPlain.lean` pass with only the `tptsE_*` rules registered), register `tptsE_load`, `tptsE_storeBytes`, `tptsE_store`, `tptsE_loadPacked`, `tptsE_storePacked` as `@[fsym]`, add the views word ↔ `tptsE` (`@[fsym_view]`), register `tptsE_view`, a `facts_tptsE` and `OwnsPtr.tptsE` as a provider, and delete the 14 instances and `wptsE_of`. |
| [fold-recursive-pred](#row-fold-recursive-pred) | Fold a recursive user predicate to match a call rule's precondition instead of unfolding the callee | chore/l4-controls (PR #449, critic 27) | - | - |
| [seen-floor-sync-retirement](#row-seen-floor-sync-retirement) | Finish sync multi-waiter contracts and retire retained old Word exports | Task06 / PR #397 | `ZigLean/Sep/Full/LockWord.lean`, `ZigLean/Sep/Full/Word.lean`, `ZigLean/Sep/Full/WordRules.lean`, `ZigLean/Sep/Full/Event.lean`, `ZigLean/Sep/Full/Cond.lean`, `Proofs/Handoff/Protocol.lean` | Before PR397 is READY, remove the obsolete Word.Op/LocsKeep/BlkStep dependency from every actual new native producer and consumer path, including the shared Fits.stable -> Full.LockWord.Step boundary. Cover preparation, load, all signed/unsigned RMW orders, strong and weak CAS including spurious failure, wait and OS-wait, every WordRules/Event/Cond consumer and retained Handoff result. Check every changed root's actual body and full type, including inherited dependencies, against fixed source/artifact bindings. The inline native Step.locs field must retain both former obligations; retained producers prove its stronger actual array equation. No AMap-to-LocsKeep conversion is allowed. The six unused Word/Protocol preservation exports identified in6277249661 are removed now, rather than deferred as frozen compatibility wrappers. Remaining Word.BlkStep/Op projections and FLock.Inv.wordOp are reported as the old Word-contract family, never as native; retire that family together with its shared legacy producer contracts after their other old consumers migrate. This boundary does not close the row: remove Event/Cond one-waiter/newest-HB workarounds only after general contracts, singleton/owned-ledger instances and multi-waiter regressions are kernel checked. Close only when all listed workarounds and retained old exports are gone and the applicable strict new-fact graph passes. |
| [cond-window-multi-waiter](#row-cond-window-multi-waiter) | The condition's epoch window with two or more registered waiters | L10k (review of #630/#631, 2026-11-04) | - | Closes when the quantitative premise (a registered waiter reaches its futex wait before `2^32` further epoch writes) has an ID in docs/premises.md and assurance/premises.json and a mechanism (M1 or M2 above, maintainer decision) by which a client with two or more registered waiters meets the narrowed `win` and lists the premise. |
| [undecided-eq-branch-cost](#row-undecided-eq-branch-cost) | (perf) A walk through an undecided equality branch of a computed value exceeds the budget | arena-retain (loop66 of the retaining reset) | `tests/roadmap/alloc-arena/ArenaSpec/Loop66C0.lean`, `tests/roadmap/alloc-arena/ArenaSpec/Loop66C1.lean`, `tests/roadmap/alloc-arena/ArenaSpecMacos/Loop66C0.lean`, `tests/roadmap/alloc-arena/ArenaSpecMacos/Loop66C1.lean`, `tests/roadmap/alloc-arena/ArenaSpecFixed/Loop66C0.lean`, `tests/roadmap/alloc-arena/ArenaSpecFixed/Loop66C1.lean` | delete the `by_cases hsm : v.toNat < 2` before `fsym` in `loop66_c0` and `loop66_c1` of each ArenaSpec*/Loop66C0.lean, Loop66C1.lean once one walk of the body with the undecided branch stays within the budget. |
| [per-translation-walks](#row-per-translation-walks) | The same std code translated for several targets is proved once per translation | coordinator (critic run 31, arena retaining reset) | `tests/roadmap/alloc-arena/ArenaSpecMacos.lean`, `tests/roadmap/alloc-arena/ArenaSpecMacos/Entries.lean`, `tests/roadmap/alloc-arena/ArenaSpecMacos/Retain.lean`, `tests/roadmap/alloc-arena/ArenaSpecMacos/Loop66C0.lean`, `tests/roadmap/alloc-arena/ArenaSpecMacos/Loop66C1.lean`, `tests/roadmap/alloc-arena/ArenaSpecFixed.lean`, `tests/roadmap/alloc-arena/ArenaSpecFixed/Entries.lean`, `tests/roadmap/alloc-arena/ArenaSpecFixed/Retain.lean`, `tests/roadmap/alloc-arena/ArenaSpecFixed/Loop66C0.lean`, `tests/roadmap/alloc-arena/ArenaSpecFixed/Loop66C1.lean` | state once, in a shared module over the generic translation, the defs and theorems that ArenaSpecMacos.lean and ArenaSpecFixed.lean (with their modules ArenaSpecMacos/*.lean, ArenaSpecFixed/*.lean) repeat from ArenaSpec.lean (with ArenaSpec/*.lean) (main's 24: `free_ct`/`free_spec`, `resize_ct`/`resize_granted_ct`/`remap_ct`/`resize_spec`/`remap_spec`, `al`, `tables`, `child_decode`, `count_loop`/`count_spec`, `Inv19`/`Exit19`/`loop19_step`/`loop19_ct`, `Lists9`/`Inv9`/`Exit9`/`loop9_step`/`loop9_ct`, `deinit_ct`, `reset_free_all_ct`/`reset_free_all_spec`; and the retaining reset's 15: `count_free`, `Inv78`/`Exit78`/`loop78_step`/`loop78_ct`, `Inv66`/`Exit66`/`loop66_c0`/`loop66_c1`/`loop66_step`/`loop66_ct`, `reset_retain_capacity_ct`/`reset_retain_with_limit_ct`/`reset_retain_capacity_spec`/`reset_retain_with_limit_spec`), and make each ArenaSpec*.lean an instance (only a walk over code that differs between translations, the patched `free` and `resize`, stays per module), once the translator emits the shared std code once or fsym walks a module-generic presentation. |
| [arena-retained-capacity](#row-arena-retained-capacity) | The retaining reset's retained capacity is not stated | coordinator (takeover review of PR #468) | `tests/roadmap/alloc-arena/ArenaSpec.lean`, `tests/roadmap/alloc-arena/ArenaSpecMacos.lean`, `tests/roadmap/alloc-arena/ArenaSpecFixed.lean` | state the retained capacity in `reset_retain_capacity_spec` and `reset_retain_with_limit_spec` of each ArenaSpec*.lean (after the per-translation-walks row, once in the shared module) by linking `Kept`'s `sz` to the limit and the list's capacity, then close this row and drop the 'not stated' wording from docs/alloc-arena.md (also its section Allocator identity and arenas), tests/roadmap/alloc-arena/README.md and register row M01. |
| [region-end-opt-in](#row-region-end-opt-in) | The owned-region end bound is a per-file opt-in fact | coordinator (takeover review of PR #468) | `tests/roadmap/alloc-arena/ArenaSpec.lean`, `tests/roadmap/alloc-arena/ArenaSpec/Loop66C0.lean`, `tests/roadmap/alloc-arena/ArenaSpec/Loop66C1.lean`, `tests/roadmap/alloc-arena/ArenaSpecMacos.lean`, `tests/roadmap/alloc-arena/ArenaSpecMacos/Loop66C0.lean`, `tests/roadmap/alloc-arena/ArenaSpecMacos/Loop66C1.lean`, `tests/roadmap/alloc-arena/ArenaSpecFixed.lean`, `tests/roadmap/alloc-arena/ArenaSpecFixed/Loop66C0.lean`, `tests/roadmap/alloc-arena/ArenaSpecFixed/Loop66C1.lean` | delete the nine `attribute [local fsym_facts] MemFacts.region_end` lines (ArenaSpec.lean, ArenaSpecMacos.lean, ArenaSpecFixed.lean and the Loop66C0.lean, Loop66C1.lean modules of each) once `fsym` supplies the owned-region end bound on demand (or as a default fact without a measurable cost). |
| [l10-native-lock-step-contract](#row-l10-native-lock-step-contract) | Native lock-step contract before semaphore resource-transfer walks | L10 semaphore migration (Task 07; coordinated with L11 and Task 06) | - | Close after native lock primitive producers and Full consumers preserve the original Step guarantees without registered legacy dependencies, the generic fsym resource-transfer and held/outside signal walks pass strict actual term-and-type closure, and Task 07's translated Semaphore/SemCounter/Mailbox migration is complete. This row authorizes no transitional code. |
| [literal-pointer-provider](#row-literal-pointer-provider) | A literal pointer in a state region, found by the planner instead of a walk rewrite | coordinator (2026-11-04, /simple on #604: the walk rewrite is shallow) | `ZigLean/Sep/Full/Auto.lean` | Transitional: delete `rebaseLitPtr?` and its call in walk's no-rule fallback once the planner's pointer-in-region provider lands; the tests SepAuto.Region `literal_store_load` and `literal_store_offset` stay green through the switch. |
| [client-glue-copies](#row-client-glue-copies) | Sync clients copy the memory glue of their protocol's rest (cells of the words in the rest, the block, start and fork facts) | L10p (/review of PR648, 2026-11-05) | `Proofs/Gate/Ops.lean`, `Proofs/RwRead/Threads.lean`, `Proofs/Iogroup/Counter.lean`, `Proofs/Threadsync/WaitGroup/Protocol.lean`, `Proofs/Threadsync/WaitGroup/Start.lean`, `Proofs/Threadsync/WaitGroup/Main.lean`, `Proofs/Threadsync/WaitGroup/Wait.lean` | Done for the rest family (`StructLo`, row `struct-rest-copies`) and for the start and fork glue of every client but WaitGroup. Remaining: Gate, RwRead and Iogroup state their `spawners` by `spawners_of_recs`; WaitGroup uses `StructLo`, `FEvent.Inv.out_upd` and `spawners_of_recs` and deletes its copies; then close this row together with `struct-rest-copies`. |
| [callocspec-partial-step-count](#row-callocspec-partial-step-count) | The allocator contract CAllocSpec is partial, so a client's exact step count holds only for runs that return | L8g/L8h (#562, coordinator decision 2026-11-04: accepted as a recorded obstruction) | - | - |
| [mutex-held-foreign-wait](#row-mutex-held-foreign-wait) | Keep mutex ownership across a wait at an independent sync object | Original Task08 RwLockImpl migration (2026-11-04, PR #637) | - | Close after the generic existing mutex contract and its translated instance support the actual nested wait, and RwLock consumes that support with unchanged public clients. Do not add a local semaphore contract, omit the blocking branch, assume a waiter never sleeps, or hand-walk the outer mutex as a replacement for MutexImpl. |
| [fevent-live-exit](#row-fevent-live-exit) | A thread with FEvent's waiter role stays in the event word's live set after its last access | L11f review of PR646 (pass 2, cross-file angle) | - | - |
| [waitgroup-impl-contract](#row-waitgroup-impl-contract) | No generic wait-group contract (`WaitGroupImpl`) on the full-state logic | L21 (retirement of ZigLean/Conc/Spec, PR677) | - | Closes when `WaitGroupImpl` is on main with 0.15.2's `Thread.WaitGroup` proved against it and `Proofs/Threadsync/WaitGroup.lean` uses only the contract (docs/thread-specs.md, "What has no replacement yet"). |
| [guard-lifeline-mirror](#row-guard-lifeline-mirror) | build-guard mirrors a lifeline ticket in `merge/` for guards of checkouts before PR #661 | P1c (elastic build-guard admission, PR #661) | `scripts/build-guard.py`, `tests/roadmap/build-budgets/test_guard.py`, `docs/build-budgets.md` | Delete `Admission.mirror` and `mirror_lifeline` (and the `lifeline_aware` mark, which only it reads), the mirror part of `test_the_lifeline_goes_ahead_of_every_exclusive_ticket` and the mirror paragraph of docs/build-budgets.md#elastic-workloads in the first PR after 2026-11-19 whose check shows no older guard running: at one main-health run, on arc and on the Mac, for every running build-guard process (`ps -eo pid,args \| grep build-guard.py`), its checkout (the script path when absolute, else the process's working directory: `readlink /proc/PID/cwd` on arc, `lsof -a -p PID -d cwd -Fn` on the Mac) contains #661's merge commit (`git -C <checkout> merge-base --is-ancestor <merge> HEAD`). Then close this row. |
| [two-lock-product](#row-two-lock-product) | The generic two-lock product over FLock (lock nesting) is not built yet | L8q/L8r lock-order work (Step 2), #693; parked by the coordinator 2026-11-05 | - | Closes when the product invariant, the partTick and waitNest rules at FLock level, the generic two-mutex fixture (all landed by #736) and the RwLock product (item (5), `FRw.Fits` from the product) land; no workaround is in the tree. |
| [second-pass-speculative-cost](#row-second-pass-speculative-cost) | the arithmetic's second pass runs on the failed side goals of rules that do not apply | coordinator (main red on alloc-translated since #699, PR #703) | `tests/roadmap/alloc-translated/PageThread.lean` | Delete `fthread_remap`'s `set_option maxHeartbeats 300000` when a failed rule premise no longer pays the second pass and `fthread_remap` elaborates within 180k heartbeats (a margin under the default 200k, which it reached before #699). |
| [share-gather](#row-share-gather) | gathering partial read shares of different owners into a whole share fails closed | coordinator (F4 read shares, option R, PR #713) | `ZigLean/Sep/Full/ThreadOwned.lean`, `ZigLean/Sep/Full/ThreadSpawn.lean`, `ZigLean/Sep/Full/Lock.lean` | Replace the no-gather premises `hg`/`hgat`/`NoGather` of `FOwned.join`, `FCapture.join_regain`, `FLock.Inv.join`, `FLock.Inv.acq` and `FLock.Inv.take` by the `Mem.Owns` premise of the gathered bytes (`Mem.OwnsRes.addOwns` shape), and delete `FLock.NoGather`. |
| [fsym-abstract-shape](#row-fsym-abstract-shape) | fsym walks over an abstract code shape (continuations as hypotheses) | B3 lane (Io.RwLock as RwLockImpl, PR #734) | `ZigLean/Sep/Full/IoMutex.lean`, `ZigLean/Sep/Full/IoRwLock.lean`, `ZigLean/Sep/Full/IoCond.lean`, `ZigLean/Sep/Full/IoSem.lean` | Replace the term walks of `IoMutexCode` (`body_wp`, `lock_wp`, `unlock_wp`), `IoRwLockCode` (`wp_frame`, `lock_wp`, `unlock_wp`, `body_wp`, `lockShared_wp`, `unlockShared_wp`), `IoCondCode` (`entry_wp`, the entry of `signal` and `broadcast`; `core_wp`, `wait_wp_unmetered`; the wait's loop bodies `inner_body` and `outer_body`, hand walks before this structure too, as `loop56_body`/`loop23_body` of Proofs/Sync/Cond.lean) and the continuation junctions of `IoSemCode` (`wait_wp`, `post_wp`: the `WP.bind`/`WP.mono` steps at `k` and `fin`) by `fsym` walks with the same statements, and delete the hand steps; with them goes `bodyOf`'s `addR` parameter once the walk's steps are proof steps that do not reduce the checked add against an open term (`kernel-proj-ctor`). |
| [s6-futex-hand-rows](#row-s6-futex-hand-rows) | Audit S6 finding 4: the hand rows of std's futex interface still in use, each with its deletion step | maintainer decision 2026-11-24 (soundness-2026-10-14 §S6 finding 4; lane claude/s6-futex) | `ZigLean/Conc/Call.lean`, `Air2Lean/StdModels.lean` | D2: delete the row `Thread.Futex.wake` and `ThreadFn.threadFutexWake` once `Proofs/Threadsync` (Linux, aarch64-linux and macOS translations) walks the translated `Thread.Futex.wake` over `futex_3arg`/`__ulock_wake` (needs the decision above for macOS). D3: delete the row `Thread.Futex.wait`, `ThreadFn.threadFutexWait`, `Zig.threadFutexWaitC`, `threadFutexWaitCOf` and `wp_waitD`'s use of it once `Proofs/Threadsync` and the big-endian 0.15.2 concurrency fixture walk the translated `Thread.Futex.wait` over `futex_4arg`/`__ulock_wait2` (the OS wait rows then need a byte order for the big-endian targets, or those targets reject the call). F: delete the rows `Thread.Mutex.DarwinImpl.*`, `Zig.osUnfair*C`, `Zig.threadFutexWakeC`, `wp_casD`/`wp_waitD`/`wp_xchgRel` and premise STD-06 once `os_unfair_lock_lock`/`unlock`/`trylock` are OS rows under OSL-01 and `Proofs/Threadsync/ThreadMutex.lean` (macOS half) is proved against them. E: delete the rows `Io.futexWait`/`Io.futexWaitUncancelable`/`Io.futexWake`, `Zig.futexWaitC`/`futexWaitCancelableC`/`futexWakeC`, the rules over them and premise STD-05 once the `Io` futex slots are a contract (docs/interfaces.md) that the translated `Io.Threaded` proves over OSF-01/02 and OSG-01 and every client is proved against it. Then close this row. |
| [io-future-contract](#row-io-future-contract) | No generic contract for the future slots of `std.Io` (`async`, `await`, `cancel`, `checkCancel`); futures rest on the STD-09 hand model | C08 lane c08-futures (2026-12-17) | `ZigLean/Conc/Future.lean`, `ZigLean/Conc/FutureLemmas.lean`, `Air2Lean/StdModels.lean` | When `Io.Threaded`'s translated future slots prove the contract: delete the STD-09 rows, `Zig.asyncWithPolicyC`/`asyncC`/`awaitC`/`cancelC`/`checkCancelC`, `Ty.future`, the hand-model instance of the contract, THR-11 and STD-09 (docs/std-models.md, Retiring the hand models); then lift R2/R3 (`checkFutureCancelation`, `join_foreign_illegal` for futures). |
| [returns-within-adequacy](#row-returns-within-adequacy) | Proto.returnsWithin concludes ReturnsWithin directly | legacy-flip lane (maintainer decision 2026-11-25: ReturnsWithin, EventuallyReturns, EventuallyReturnsUnder are `target` outcome vocabulary of Sched.run, proved through Proto.WP + Proto.returnsWithin) | - | Not a workaround: the hand `countdown_total`/`countdown_within` proofs in ZigLean/Conc/Total.lean are replaced by the Proto route once the decision above is taken and `returnsWithin` concludes `ReturnsWithin`. |
| [timed-budget-concm](#row-timed-budget-concm) | TimedBudget *_sound theorems are over the opt-in TimedSched interpreter | legacy-flip lane (maintainer decision 2026-11-25; design file note on TimedBudget) | - | When the deadline wait is a `SyncOp` of `ConcM` the `TimedSched` interpreter and its `resume_sound` rule are deleted and the `*_sound` theorems are restated over `ConcM`. |
| [trace-eq-up-to-arith](#row-trace-eq-up-to-arith) | a ghost list equal up to arithmetic in its items, and hypotheses matched through reducible heads | device-read lane (2026-11-26) | `tests/roadmap/volatile-effects/DeviceEffects/Proofs.lean` | `sendThenStatus_trace_total` states its trace as `D.trace ++ [.write DATA 32 c.toNat] ++ [rd v]` and its oracle hypothesis with the write event written out. Once both parts land: state the trace as `D.trace ++ [wr c, rd v]` with an abbreviation `wr` beside `rd`, in the hypothesis too; the proof stays `fsym`. |
| [contract-stack-room](#row-contract-stack-room) | a declared stack need in an interface contract, for both modes | queue-adt lane (P04/P06, ZigLean/Sep/Full/Queue.lean, 2026-11-25) | - | - |
| [conc-call-total](#row-conc-call-total) | no total judgment and no fsym walk for a call of a concurrent function (PageAllocator.alloc, M01) | m01-page-total lane (2026-11-26; needs a maintainer decision on the framework) | - | No workaround in the tree: `PageAlloc.fallocSpec` and `PageAllocMacos.fallocSpec` stay `FAllocSpec FLogic.partial`. After the decision: `alloc_spec` becomes an `FTotalTriple` and both `fallocSpec`s `FAllocSpec FLogic.total`, with the invariant unchanged. |
| [page-alloc-large-align](#row-page-alloc-large-align) | PageAllocator.alloc for alignments above a page: the walk does not pass map's tail and prefix munmap for a symbolic 2 ^ k | m01-page-total lane (2026-11-26) | `tests/roadmap/alloc-translated/PageAlloc.lean`, `tests/roadmap/alloc-translated/PageAllocMacos.lean` | Drop `∧ k ≤ 12` / `∧ k ≤ 14` from `PageAlloc.ainv.fits` and `PageAllocMacos.ainv.fits` (then `ainv = PageSpec.inv own`), and the `.1` projections of `hfit` in both `fallocSpec`s and in `PageThread.cAllocSpec`. |
| [typed-cell-other-elem](#row-typed-cell-other-elem) | a store or load at another element type under a typed cell (`*u32` as `*[4]u8`; L04 payload view) | fsym-engine lane for L04 (2026-12-04; report only, nothing built) | - | No workaround in the tree: L04's register entry lists `the fsym walk of a payload accessed at another element type` under Remaining. When closed: fixtures for `*u32` as `*[4]u8` under an owned union in tests/roadmap/sep-auto; in the L04 lifetimes fixture, `payloadBytes32`/`payloadHalves64` get `_owned` triples next to their kernel-checked native values (Payloads.lean, README "What is not covered"), and that line of assurance/register/L04.md goes. |
| [struct-rest-copies](#row-struct-rest-copies) | Per-client copies of the struct-on-the-stack rest plumbing | C14 lane c14-gate2 (2026-12-08, PR 2b of the two-waiter broadcast client) | `Proofs/Threadsync/WaitGroup/Protocol.lean`, `Proofs/Threadsync/WaitGroup/Start.lean`, `Proofs/Threadsync/WaitGroup/Main.lean` | Migrate each site to `StructLo` (its layout gives `st : StructLo`, as `Gate.Layout.st`), one client per PR; the row closes when no site keeps its own `IoRest`, `Rest`, `BlkOk`, `blk_of`, `cells_same`, `res_eq`, `word_init`, `split_at`, `clk_fork` or `le_nil`. |
| [structlo-blkok-start](#row-structlo-blkok-start) | fsym cannot show `StructLo.BlkOk` from `main`'s allocation before the protocol starts | C14 lanes c14-structlo / c14-structlo2 (2026-12-17, PR #1125 and its Mailbox follow-up) | `Proofs/Sync/Mutex.lean`, `Proofs/SemCounter/Code.lean` | Add the rule (fsym-engine lane or the next StructLo lane), replace the hints `Mem.Freeable.of_clocksLe, StructLo.BlkOk, Layout.st`/`st` in the two sites by `StructLo.BlkOk.freeable`, `StructLo.BlkOk.of_blocks`, and close the row. |
| [p09-prefix-compare-test](#row-p09-prefix-compare-test) | the prefix comparison's test (`memcmp`: `@as(c_int, a[i]) -% @as(c_int, b[i]) != 0`) stays a raw `subWrap … != 0#32` over two widened items in the walk, so no prefix rewrite meets it | P09 lane p09-search (prefix family, second instance; client compiler_rt `memcmp` of lane x01-libc, Zig 0.17.1 x86_64-linux; observed 2026-12-17 on branch claude/p09-search) | - | When closed: the generator reads the comparison (two loads at one index, a counter test, a side exit on their difference) as the prefix family's pair instance, `tests/roadmap/loop-tactics/search` gets a `std.mem.eql`/`memcmp` client with mutants, and lane x01-libc's compiler_rt `memcmp` proof uses the generated invariant. |
| [env-host-resource](#row-env-host-resource) | The full-state logic has no assertion about the installed environment (`Mem.host`, ENV-01/03) or the clock-read count (`Mem.os.clockReads`, OSK-01), and no rule for their primitives | E03 lane e03-stdio (2026-12-17) | `tests/roadmap/env-boundaries/StdIo.lean`, `tests/roadmap/env-boundaries/ReadClose/EnvStd17.lean`, `tests/roadmap/env-boundaries/ReadClose/EnvStd16.lean`, `tests/roadmap/env-boundaries/EnvStdIo.lean` | Restate `writeAllClose_spec` and `readClose_spec` as `FTotalTriple`s over `hostOwn` (same content: the result, the log `H.log ++ evs ++ [.closed h]`, the handle closed and the others unchanged, the buffer bytes; `m'.blocks = m0.blocks` becomes the triple's frame), walked by `fsym`; delete the run lemmas `write_loop_body`, `posix_write_run`, `fs_File_write_run`, `writeAll_body_*`, `writeAll_step`, `writeAll_run`, `fs_File_close_run`, `read_loop_body`, `posix_read_run`, `closeFd_run`, the run-level helpers of EnvStdIo.lean (`tick_apply` and the other lemmas about `Mem` runs; the `OnlyWrites`/`written` list lemmas stay if the new statements use them) and the run-level primitive lemmas of ZigLean/Env/Linux.lean that only they use (`write_run`, `read_run`, `close_ok`, `BytesAt.*`). The mutants of mutations.py keep their expected failures against the new statements. |
| [tuple-field-views](#row-tuple-field-views) | `fsym` has no field view of a tuple in memory: a load or store through a field pointer of a `pts` of a right-nested `Prod` with a tuple dictionary (`Zig.Enc.tupleCons`) has no rule | L07 lane l07-tuple17 (2026-12-17, PR #1146) | - | Nothing to delete: no workaround is in the tree (no tuple-specific tactic or rule was added); the fixture's evaluation proofs stay as differential checks. |
| [alloc-addr-nonzero](#row-alloc-addr-nonzero) | The allocation rules do not state that a new block's address is nonzero, so `fsym` cannot decide a null test (`ptrToOptional`, `ptrIsNull`, a C-ABI non-null check) of a local's or a heap block's pointer | X01 lane x01-libc3 (2026-12-17, PR #1157) | - | No workaround to delete. Check that the first null test in `CLibc.entry` follows from stack allocation and that the same fact for a string literal follows from global placement (`Mem.ofGlobals`). The fixture evaluates concrete inputs only. A general client proof and proofs of the implementations remain open. |

## Closed rows

| Row | Title |
|---|---|
| [canonical-tick-certification](#row-canonical-tick-certification) | Match emitted ticks with canonical full-memory AIR certificates |
| [copy-len-fact](#row-copy-len-fact) | Interim checker rule: a `@memcpy`/`@memmove` with one comptime-known length and runtime safety off is rejected until the export records the length fact |
| [case-walk-copies](#row-case-walk-copies) | Per-case copies of the Sync event and client walks |
| [atomics-stack-case](#row-atomics-stack-case) | Atomics cannot be a case family: `stackPush`'s proof is one hand walk for two translations |
| [wp-contradiction-whnf](#row-wp-contradiction-whnf) | WP walk: `contradiction` on every `∃` goal and `False` atom reduces every hypothesis |
| [wp-entry-renamed-hyp](#row-wp-entry-renamed-hyp) | WP walk: the entry skips a hypothesis that an earlier substitution renamed |
| [wp-rule-first-match](#row-wp-rule-first-match) | WP walk: the first caller rule whose command unifies is applied with its closed side goals unproved; a second rule for the command is never tried |
| [wp-solo-start](#row-wp-solo-start) | WP walk: `main` before its spawns (alone, with its stack blocks) has no library rules; each client states its own |
| [wp-module-step-rules](#row-wp-module-step-rules) | WP walk: steps that depend on no protocol (`vindex`, the free of a block at `main`'s end, the pick of an atomic load) have no library rule |
| [1](#row-1) | Replace unsafe evalPlanner (implemented_by) by a declared planner table |
| [2](#row-2) | fsym [h]: elaborate rule terms in the main goal context |
| [3](#row-3) | ruleConcl? recognize generic FLogic.T L … rules (FAllocSpec generic in partial/total) |
| [4](#row-4) | unifyKeyed: proof irrelevance and reducible types |
| [5](#row-5) | intCast step rule (a.toNat < 2^n → r.toNat = a.toNat) |
| [6](#row-6) | fsym_arith: toNat / width-change normal forms |
| [7](#row-7) | document/plan rule preconditions ⟪φ⟫ from context facts |
| [8](#row-8) | TLogic record so fsym drives FTTriple/FTTotalTriple (no FTotalTriple rules in TLogic goals) |
| [9](#row-9) | engine support replacing arena_* macros, within (planner rule), unroll_solo (CTriple-backend rule) |
| [9a](#row-9a) | Provider backtracking on arithmetic failure |
| [9b](#row-9b) | Pair facts of atoms |
| [9c](#row-9c) | Bool facts to constructor equations |
| [9d](#row-9d) | ptrEqAddr p q into possibly different blocks (O-F |
| [9e](#row-9e) | Memory use of plain fsym on arena resize |
| [9f](#row-9f) | Returns closed by module EUpd lemmas (free_last_upd, free_other_upd, resize_shrink_upd, resize_grow_upd, re... |
| [9g](#row-9g) | within goals as planner goals (fsym_entail) |
| [9h](#row-9h) | unroll_solo: concrete counterexample runs |
| [10](#row-10) | Full/Arr rules (arr_load/store/ptrProject, facts_arr, split/join) |
| [11](#row-11) | CTriple backend on top of FTTriple (T-ctriple |
| [12](#row-12) | Precondition planning: region atoms before size-dependent atoms |
| [13](#row-13) | optPayload |
| [14](#row-14) | One fsym entry for other front ends |
| [15](#row-15) | Quiet stop |
| [16](#row-16) | Keep path conditions |
| [17](#row-17) | An undecided side condition φ is split by byCases |
| [18](#row-18) | Binder names |
| [19](#row-19) | (same shape as 9b, second user) Pair facts from the memory |
| [20](#row-20) | Split a match on a symbolic Except result |
| [20a](#row-20a) | Atoms equal up to arithmetic |
| [21](#row-21) | fsym_arith: disjunctive goals, user Nat functions on constructors, constructor injectivity |
| [21a](#row-21a) | a pure generated helper with literal args (mem_Alignment_fromByteUnits 8) is unfolded and sticks at enumOf... |
| [22](#row-22) | fold the open arm of an indirect call |
| [23](#row-23) | CTriple rule commands over interface tables |
| [23b](#row-23b) | row 23 for a table WITH closure arms (CVTable.dispatch (tables e) fns) |
| [24](#row-24) | raw Nat literal from unification (BitVec.ofNat 6 ?k =?= 3 assigns raw 3) |
| [25](#row-25) | @[fsym] regionStore0/regionLoadWritten0 (Full/Region, alloc-param WIP) broke sep-auto Region.sentinelAt_tot... |
| [26](#row-26) | Side goal from an equal hypothesis up to projection and proof irrelevance |
| [28](#row-28) | Field access of a generated struct |
| [29](#row-29) | a user rule term with an explicit argument that fsym later generalizes fails |
| [30](#row-30) | Views of owned bytes |
| [31](#row-31) | G1: typed load from a region whose bytes are a value's encoding |
| [32](#row-32) | G2: atomic words as plain bytes in a planned region |
| [33](#row-33) | G3: update over two atoms of one head with unknown fractions |
| [34](#row-34) | (perf) normPre's refine C.ex_sep _ fun x => ?_ / C.lift_sep whnf's the whole program |
| [35](#row-35) | Except match inside StateT.run (as 20) |
| [36](#row-36) | Postcondition if whose condition names an existential of the postcondition |
| [37](#row-37) | CTriple.loop's step post if again r.1 then inv r.2 else post r is not decided |
| [38](#row-38) | A precondition ⟪False⟫ from a match that reduces after a case split leaves the goal open |
| [39](#row-39) | substCtor on a projection of a result |
| [40](#row-40) | A match on a generated function of a constructor |
| [41](#row-41) | No rule for Zig.vindex |
| [42](#row-42) | store 8 (ctx.add 16) (s : heap_ArenaAllocator_State) misfires next to a region at ctx with a size fact |
| [43](#row-43) | fsym_entail does not unfold the state's definitions |
| [44](#row-44) | #36's if decided before the atoms that fix the existential |
| [45](#row-45) | An existential fixed only by a size fact is not assigned |
| [46](#row-46) | Heartbeats (gate assurance/heartbeat-budgets.json, measured with fsym-perf) |
| [47](#row-47) | (was agent 9's "#37", a number collision with the arena row #37) solveBlock of a pointer value |
| [48](#row-48) | fsym_entail: bytes → region |
| [49](#row-49) | fsym_entail: extent lending off the authority |
| [50](#row-50) | fsym_entail: p.add 0 |
| [51](#row-51) | WP: rules about CM steps vs the normal form |
| [51b](#row-51b) | Status of the WIP after the Counter run |
| [52](#row-52) | WP: ghost choices in protocol rules |
| [53](#row-53) | (perf) arith proves a conjunction hypothesis of an update by one omega over every fact |
| [54](#row-54) | unifyKeyed compares proof arguments by their head |
| [55](#row-55) | Planning and facts whnf-evaluate concrete byte arrays |
| [56](#row-56) | A match on a loop exit variable under StateT.run is not split |
| [57](#row-57) | Rule order for a store into an owned atomic word |
| [58](#row-58) | fsym_entail panics |
| [59](#row-59) | A rule's precondition fact that is an implication |
| [60](#row-60) | (perf) The child's free of a node inside a large state |
| [61](#row-61) | A rule whose precondition has an if the facts do not decide |
| [62](#row-62) | A struct access over several parts in a thread |
| [63](#row-63) | planShares' split ignores tags |
| [64](#row-64) | An update at a return against a state with an undecided if |
| [enum-literal-unify](#row-enum-literal-unify) | A rule's named enum literal does not unify with the same value in constructor form |
| [68](#row-68) | WP walk: a side goal whose unknown is fixed by a LATER conjunct is not re-solved |
| [68d](#row-68d) | Full/ThreadCall (WP.call_fowned): used by fsym's WP backend |
| [69](#row-69) | WP rules are tried on a command with a different head; the failed unification unfolds both generated functions |
| [69d](#row-69d) | Conc/Spec/MutexToy: witness of the legacy MutexSpec |
| [70](#row-70) | Holder field steps as one library rule (coordinator item (a)) not landed yet |
| [71](#row-71) | Conc/OsRules: premise evidence, standalone by design |
| [72](#row-72) | PageAllocator as an environment of an open std.mem.Allocator |
| [73](#row-73) | Run-level adequacy to .illegal |
| [74](#row-74) | PLAN (legacy-to-retire) |
| [75](#row-75) | Thread backend: undecided side condition blocks a sequential rule's ofSeq |
| [76](#row-76) | Read of a read-shared io prefix in a protocol: hand copies of wp_io |
| [return-bool-split](#row-return-bool-split) | A return whose Boolean value the postcondition matches on is not split |
| [update-result-unknowns](#row-update-result-unknowns) | An update's result unknowns and the bundle projections of its postcondition |
| [update-plan-views](#row-update-plan-views) | An update's precondition planned through views of the atoms the planner did not find |
| [arith-implications](#row-arith-implications) | The arithmetic solver on implications |
| [rule-instances-first](#row-rule-instances-first) | A rule whose instance arguments have no instance is planned anyway |
| [probe-case-budget](#row-probe-case-budget) | A probe's search through the case facts is unbounded |
| [thread-local-exlift](#row-thread-local-exlift) | The locality of a rule over a region carved to a size |
| [packed-bits-steps](#row-packed-bits-steps) | A packed struct's bits: fromInt steps and the size of its encoding |
| [packed-roundtrip](#row-packed-roundtrip) | A packed struct's bits read back: toBits (ofBits b) = b |
| [packed-lawful-split](#row-packed-lawful-split) | LawfulPacked for vector and packed-union fields: the law split by direction |
| [77](#row-77) | Kernel evaluation of runs over a page-sized block: deep recursion / >11 GB |
| [78](#row-78) | LawfulEnc instances for generated structs |
| [enum-lawful-enc](#row-enum-lawful-enc) | LawfulEnc of generated exhaustive enums |
| [79](#row-79) | Struct pts to field words entailment |
| [P09-E1](#row-p09-e1) | residual-goal attribution |
| [P09-E2](#row-p09-e2) | strongest-postcondition inference at returns for FTotalTriple/FTriple and the thread backends, as inferPost... |
| [P09-E3](#row-p09-e3) | abduction report |
| [P09-E4](#row-p09-e4) | @[fsym_inv] loop-invariant registry |
| [lock-start-anywhere](#row-lock-start-anywhere) | a lock's start at any point of a program: the clock, waiter and atomics premises of `FLock.Inv.make` range over the whole machine |
| [list-walk-step](#row-list-walk-step) | a list walk's step from its invariant: split the ghost list by the cursor's test, unfold and fold the list |
| [arith-atom-congruence](#row-arith-atom-congruence) | arithmetic congruence of library atoms (counter-dependent sums) |
| [atom-args-normal-form](#row-atom-args-normal-form) | an existential's witnesses against a state atom's unnormalized arguments (`List.set` of a literal list) |
| [T1](#row-t1) | credits n is not split for tick_credit |
| [branch-end-hyp-contradiction](#row-branch-end-hyp-contradiction) | a branch whose fact contradicts a context hypothesis is not refuted at its end |
| [T2](#row-t2) | plain atom: tick_plain receipt dropped (bare fsym) |
| [T3](#row-t3) | credits 1 consumed by tick (bare fsym) |
| [T4](#row-t4) | ticks in the CTriple backend (not attempted) |
| [T5](#row-t5) | tick_run kept opaque in fsym_norm |
| [pick-bind](#row-pick-bind) | Pick-bind rules: bind rules over pick >>= op >>= g |
| [conc-base-owned](#row-conc-base-owned) | Direct full-state ownership facts and pure concurrency vocabulary |
| [thread-loop](#row-thread-loop) | Loop rule for a Zig.loop in a thread (FTTriple) |
| [current-thread-subst](#row-current-thread-subst) | A substituted `m.current = t` breaks the caller's rule terms (kernel type mismatch) |
| [cond-epoch-load-floor](#row-cond-epoch-load-floor) | The condition waiter's epoch load has a floor, so contended clients can prove the window |
| [lock-stable-inv](#row-lock-stable-inv) | A lock step's U-stability may use the lock's invariant before the step |
| [sem-go-code-moves](#row-sem-go-code-moves) | The semaphore's holder moves (`FSem.Go`) are not tied to its code |
| [sem-wait-role](#row-sem-wait-role) | The semaphore's wait is open to every thread, so a permit's holder may sleep at the condition |
| [sem-hold-rest-inv](#row-sem-hold-rest-inv) | The semaphore holder's step keeps the rest but does not give the lock's invariant after it, so no client's rest keeps the condition's cells |
| [sem-take-index](#row-sem-take-index) | The semaphore's wait fixes the taken resource and the waiter's new ghost value before the call |
| [thread-store-sized](#row-thread-store-sized) | A store of a packed struct into an owned word in a thread |
| [final-match-greedy](#row-final-match-greedy) | The planner's final match takes the first atom that unifies, also for an existential a later atom fixes |
| [typed-region-release](#row-typed-region-release) | Release a complete block from typed fields while preserving the native stack refund |
| [region-memset-read](#row-region-memset-read) | Infer a region read after a defined-value memset |
| [known-bytes-on-demand](#row-known-bytes-on-demand) | Derive requested block-address knowledge from raw bytes without changing global store results |
| [wp-local-hypothesis-application](#row-wp-local-hypothesis-application) | Apply current local proof functions during bounded WP side proofs |
| [l11-waitgroup-rwlock-impl](#row-l11-waitgroup-rwlock-impl) | Word rules for gone threads, then WaitGroup and RwLockImpl on the full-state logic |
| [literal-pointer-rebase](#row-literal-pointer-rebase) | Store or load through a literal pointer into a region of the state |
| [read-through-bytes](#row-read-through-bytes) | Read region bytes through stores to other bytes, memset items and a kept prefix |
| [fsym-split-nested-struct-subst](#row-fsym-split-nested-struct-subst) | fsym's split of a user-structure fact leaves a stale local when a field is a structure whose split substitutes a local |
| [fsym-unknown-fvar-mutex-loop](#row-fsym-unknown-fvar-mutex-loop) | fsym leaves an unknown free variable on the macOS ThreadMutex lock loop body |
| [fsym-or-witness-order](#row-fsym-or-witness-order) | fsym's post solver chooses an existential's witness by a disjunction before the conjunct that determines it |
| [rwlock-reader-admission-room](#row-rwlock-reader-admission-room) | Derive reader and pending-writer admission room from actual RwLock handles |
| [fsym-forward-bool-fact](#row-fsym-forward-bool-fact) | fsym does not forward a hint term's Bool-equation fact, so a rule's autoParam guard cannot use it |
| [word-ok-live-set](#row-word-ok-live-set) | Word.Ok asks every plain access to happen before every thread, so a whole-struct read next to a futex word breaks it |
| [run-witness-loop-names](#row-run-witness-loop-names) | Kernel run witnesses name the functions on the run's path to its loops, and the path differs between Zig versions and targets |
| [mutex-impl-relaxed-witness](#row-mutex-impl-relaxed-witness) | No kernel-checked witness that `MutexImpl` rejects a relaxed `unlock` |
| [fstepin-addrs](#row-fstepin-addrs) | FStepIn does not keep the blocks' addresses, so a futex key of another block is lost across a frame step |
| [device-read-rules](#row-device-read-rules) | full-state rules for volatile device accesses and the device trace |
| [queue-length-fact-loop](#row-queue-length-fact-loop) | a length fact over a representation's list makes the arithmetic simp loop |
| [upd-precondition-user-def](#row-upd-precondition-user-def) | an update whose precondition names a user value definition is not planned |
| [arith-word-ne-cons-length](#row-arith-word-ne-cons-length) | the walk's arithmetic leaves update premises that need a word disequality fact or a cons length |
| [arith-rem-divisor-bound](#row-arith-rem-divisor-bound) | the arithmetic has no bound for a remainder by a divisor that is not a literal |
| [chain-equation-conclusion](#row-chain-equation-conclusion) | fsym leaves a per-item equation goal that a supplied lemma with an equation conclusion closes |
| [arith-literal-tonat-hyp](#row-arith-literal-tonat-hyp) | a hypothesis with an unnormalized literal `(k#w).toNat` blocks a supplied lemma whose premise has `k` |
| [fba-0171-wrapper-stack](#row-fba-0171-wrapper-stack) | std.mem.Allocator wrapper contracts with stack room for Zig 0.17.1's result slots |
| [prim-step-live](#row-prim-step-live) | A primitive's code step does not say that the stepping thread is live |
| [p09-closed-form-entry](#row-p09-closed-form-entry) | a loop invariant with an atom in closed form (`arr p (arrMove a x₀ d x)`) is not planned at the loop's entry, nor its list equation at a return |
| [sched-turn-copy](#row-sched-turn-copy) | `Sched.next`/`Sched.start` (ZigLean/Conc/Fair.lean) copy the turn body of `Sched.go` and the prelude of `Sched.runTrace` |
| [unify-binder-ill-typed](#row-unify-binder-ill-typed) | `unifyKeyed` accepts an ill-typed assignment under a binder (a `BitVec 32` value in a `BitVec 64` unknown); only the kernel rejects the proof |
| [zero-size-access](#row-zero-size-access) | A load or store of a zero-size value (`Enc.size T = 0`, `(Enc.encode w).size = 0`) had no rule: every byte rule needs `0 < size` |
| [ctor-eq-injection](#row-ctor-eq-injection) | a callee's constructor value against a hypothesis's (`some w = some v`) is not split into its fields |
| [ctor-term-two-ctors](#row-ctor-term-two-ctors) | a term that the facts equate to two different constructors (`m b = some vb`, `m b = none`) does not refute the branch |
| [checkparent-owned-cells](#row-checkparent-owned-cells) | No rule for `checkParent` (`@fieldParentPtr`): the parent object's access check from owned cells that cover it |
| [ptrle-bytes-region](#row-ptrle-bytes-region) | No `ptrLe` rule for the `@memcpy` aliasing check between owned bytes of any block kind (`bytesAt`, a `[]const u8` argument that may be a constant global) and a region |
| [callc-ext-vtable-pointer](#row-callc-ext-vtable-pointer) | A caller's `FnSpec` rule about an environment call through a vtable entry does not apply after the walk renames the loaded entry pointer |
| [owned-ranges-total-size](#row-owned-ranges-total-size) | No memory fact that two separately owned byte ranges have total size below 2^64 (the checked `end + len` of a write loop) |
| [drain-data-array](#row-drain-data-array) | Infer the element descriptors of an owned array of slices at a contract call |
| [libm-legacy-key](#row-libm-legacy-key) | A legacy (schema 11) profile records no target, so its transcendental functions get the version's legacy key `"<ver> legacy (x86_64 reference model)"` (legacy-to-retire) |
| [libm-key-libc-mode](#row-libm-key-libc-mode) | The libm key (`BuildProfile.libmKey`) does not separate libc linkage or the build mode: builds of one target that differ only there share one transcendental function |

## Shared mechanisms

Planning units of the engine lane (one PR each, regressions from every requester); the rows list what each closes.

- **M0** declared range-law table (planner without evalConst): #1 (+ arena range split/join hook). PR #199 MERGED.
- **M1** facts from the memory over atom combinations: `MemFacts X φ` (one atom or a pair `X₁ ⋆ X₂`), `@[fsym_facts]`, addFacts tries atoms and ordered pairs, applied by `pre_mfact` (every backend); plus constructor equations of optional tests in `destruct` (opt_* lemmas). Closes 9b, 19, 9c. READY #213 (990524e4, branch codex/fsym-arena-rows). Arena free plain fsym: none-branch closes; repro /tmp/fsym-eng/arena/{Free.lean,build.sh,run.sh} (~50 s, 96k hb).
- **M2** planning order and re-unification after state updates: provider backtracking on arithmetic failure (retry with facts / next candidate), region atoms before size-dependent ones, re-unify after updates. Closes 9a, 12; supports 9e.
- **M3** pointer comparison across blocks: `ptrEqAddr` rule decided by blocks/offsets with a liveness provider kind. Closes 9d; 9e (resize memory) measured after M1–M3.
- **M4** user updates as planner steps: `EUpd P Q` lemmas in `fsym [u]` applied when `P` frames out and `Q` matches; `Within X P` goals as `fsym_entail` without the update. Closes 9f, 9g.
- **M5** judgment-generic backends via records: rules over `FLogic.T L` (instantiate L), `TLogic` for FTTriple/FTTotalTriple, CTriple on FTTriple; `fsym [h]` with local hypotheses (withMainContext). Closes 2, 3, 8, 11.
- **M6** unification modulo reducible definitions and proof irrelevance (unifyKeyed). Closes 4.
- **M7** one shared entry + quiet stop reason (Auto.run, stop flag, path conditions, unsplit side conditions, binder names). Closes 14–18.
- **M8** (OWNED BY engine-arith agent, new module ZigLean/Sep/Full/AutoArith.lean) arithmetic normal forms: `(a-b).toNat` under `b ≤ a`, `toInt` of nonnegatives, intCast step rule. Closes 5, 6; 7 documented with M2.
- **M9** counterexample runs (`unroll_solo` → term-level expand/decide). Closes 9h (decide with arena lane). L16: `unroll_solo` deleted, runs by `unfold` of the defining equations, then `decide +kernel`; 9h stays open for name-independent unfolding.
- **M10** (coordinator 2026-10-12, CLAUDE.md #216 "build generic, prove individual items") ONE fsym dispatch rule set for calls through any vtable/interface value under a registered contract (Allocator, Io, Random, Writer, user vtables, callbacks). Coordinate with the interface-contract lane (docs/interfaces.md, handoff codex__alloc-param.md — neither existed yet at 2026-10-12 evening). Today: CAllocSpec.dispatch + indirectWalk (Auto.lean) are allocator-shaped; M10 generalizes them to a contract registry. Providers (Active/Live) are stated generically over tags/blocks (no allocator-specific provider kinds).

## Rows

<a id="row-page-unrounded-remap"></a>
### #page-unrounded-remap Page allocator proofs for mappings whose logical extent ends inside a page

Status: **open**. Requester: OSM-01 qualification, #1193.

Progress: Both 0.14.1 and 0.15.2 Linux and macOS page translations elaborate, and PageSpecMacos builds. In the Linux check trees, PageSpec.resize_spec leaves an EUpd with bauth ending at p.off + n while PageTok requires p.off + alignUp n P. PageSpec.remap_spec reaches the heartbeat limit. ListsPage depends on PageSpec. The older Linux PageAllocator passes unrounded lengths to mremap. A successful shrink from 8192 to 4095 bytes ends the logical mapping at 4095, one byte short of the page end at 4096. The current token cannot supply that byte. The OS model intentionally distinguishes logical extent from physical pages.

Request: Model the accessible tail of the last mapped page separately from the requested length. After shrinking 8192 to 4095 bytes, a resize to 4096 returns the pointer without an OS call and the last byte is inaccessible in the model. An invariant for the exact prefix alone cannot grant that byte. Preserve FAllocSpec and the trusted OS boundary. Build PageSpec and ListsPage in the older check trees before claiming those clients.

<a id="row-canonical-tick-certification"></a>
### #canonical-tick-certification Match emitted ticks with canonical full-memory AIR certificates

Status: **closed**. Requester: Task09 L8b-2 emitter draft; PR393 comments 6270932171 and 6278792907.

Note: The approval excludes the separate STK factual schema, authenticated producer/case boundary and carrier reductions; drops remain off. Checks retain their actual source bindings. The original modeled-panic mangling placeholder and predicted induction-completeness boundary (PR510/6285634841) were subsequently resolved by exact source-identity lowering and the existing compiler factual query, qualified in the actual15d workflow. Native SCC/effects/cost policy stays canonical; derived executable function/helper references serve proof partition only.

Historical note: Maintainer approved A/1a on PR510/6284852746. Actual15d172292 passes the producer, fresh complete two-call certificate, recursive executable clique using actual compiler order, wrong-order rejection and modeled-panic certificate/native policy controls (report983f38d4; PR510/6294412539). Program/importers pass at9ca3; the full arbitrary-record/default-limit RenumberOracle leaf passes atbd2f (reporta3c40cea). Earlier failures remain attributed to their original sources. The existing-Assurance factual query preserves exact rendered bytes, compiler EqnInfo order/permutations/induction binders and fail-closed lookup; it adds no proof interface or audit admission. After ordinary main8bb/#529 integration, the incremental producer and official selected14-case/12-output Sync/Threadsync/IoGroup Gen preparation pass at7a934, with exactly116 tick insertions committedec0cba647. Remaining sumTo/cost controls, affected actual clients and alternate/native rows, full required output freshness, genuine inventory receipts and supported prepush are unqualified. The draft remains open, not READY. DONE (lane p03-recursion, PR #1130): PR #510 merged into main on 2026-11-04 (merge 87039735); the one policy it introduced (`Program.tickPolicy`/`tickPolicies`) is read by Emit (`FCtx.ticks`), Sem (`execFunc`'s entry tick, the loop tick) and Certificate (the `policies` table, `policy_<fn>`/`entry_<fn>`). Its controls are in the tree: SemArms `flow.loop.ticks`, `flow.loop.ticks.pure`, `flow.entry.tick`, `flow.entry.tick.pure` and the mutants `loop-tick-dropped` (also killed by `Pointers.AirCert.sumTo_loop6_body`), `loop-tick-always`, `entry-tick-dropped` (tests/roadmap/air-semantics/mutations.py). The recursive-memory stack-frame gap this row excluded is closed by PR #1130: the frame is the same policy's `frame` field (`Program.framed`), and `pointers.addDown`, a recursive memory clique with an entry tick and a frame, is certified. Generated-output freshness is a check of every main health run (scripts/preflight.sh), not of this row.

Request: Derive one canonical instrumentation policy from existing whole-program memory/concurrency and original call-group classification, and use it consistently in Emit, Sem and Certificate for every supported version/backend and translate-c input. Preserve pure M/Result and viewed-slice behavior, exact full-Mem equality in loop/function certificates, and fail-closed excluded fragments. Exact boundary: a memory loop body that exits immediately now emits Zig.tick and returns ticks+1, while current Sem.execLoop/Certificate.loopCert return the old ticks. Unconditionally ticking Sem also changes pure/viewed certificates. Do not erase counters, add an unchecked caller Boolean/premise, duplicate graph analysis, reject previously supported memory loops, or claim support for the existing recursive-memory stack-frame certificate gap. Add matched positive and fail-closed controls before qualifying generated artifacts.

<a id="row-protocol-tick-transport"></a>
### #protocol-tick-transport Transport protocol observations and caller resources across composite ticks

Status: **open**. Requester: Task09 L8b-2; Task07 challenges; PR393 comments 6271005146 and 6278792907.

Note: A/1a/1b are approved, not pending. Darwin uses genuine spatial caller framing under the existing primitive contract (PR510/6287119784), without a wrapper tick; STD-06/OSL-01 debt is unchanged. The ignored-Plain adapter remains unapplied; neither nil parts nor cost=None imply resource admission. Every pass retains its original source/artifact identity. The unresolved orphan is kernel-rejected automation, not an accepted unsound theorem; no completed whole-client or cost-bound claim is made.

Progress: Maintainer approved composite ticks1b on PR510/6284852746 and the resource-polymorphic interface on6290377096; native atomic/futex Step/Aux stay exact. Generic caller-resource/Fits/Mutex/Word/IoMutex passes90 jobs at553e (#562 folds the caller-resource record into the `op_pre`/`op_post`/`op_unmetered_*` fields of MutexImpl/CondImpl; EventImpl.set keeps main's caller-part-free `set_wp`); actual Cond/Event caller-post/during-floor generics pass at0f64 after #529/main8bb integration. The single strengthened tick proof exposes exact m.ticked and derives old callback headers unchanged; that rule and real Deadline pass at079f. Real Sync.IoMutex and IoGroup.Lock constructor passes retain their original bindings. Existing affected program results and resource guards are explicit in D3; named Plain/unmetered specializations do not claim old unrestricted admission. Remaining native-Lake constructors fail at2361437d: actual signal tick observation is resolved, but applied simp-term generalization, nested decoder normalization and a rejected orphan Nat-to-Inv(wait) obligation need closure. The raw printer's outer-context warning does not prove variable escape. Separate generic engine proposals are source-only under the active engine writer, with no manual walk, new premise or limit increase. Actual retained families, alternate variants, current receipts and readiness remain pending. #599 (the multi-waiter CondImpl, no `hseen`) removes CondImpl's `signal_during`/`signal_unmetered_during` and with them the Cond during floor; Event's stays.

Request: Use existing Full triples and fsym to pay each composite tick from the current caller part and re-establish arbitrary observation U and the protocol invariant at exact m.ticked and the actual resulting setPart ghost state. Frame the complete held/protected resource, phase/role, rest and other threads. Preserve native LockWord.Step and Mem.Aux. Exact boundary: U(m):m.ticks=0 is stable under current native Step, whose Aux fixes ticks, but not after a tick from zero. Plain availability alone does not prove U transport; cost=None does not imply unmetered/Plain. A metered operation must expose its actual setPart post, not the original exact ghost state, and admission must cover internal busy phases rather than require lock-code ok. Resolve the common construction obligation without a new judgment, tactic, hidden premise or module-specific automation. Every approved public statement correction must list old/new contracts and carry D5 no-cost-bound reporting in the same correcting PR.

<a id="row-kernel-proj-ctor"></a>
### #kernel-proj-ctor Projections of values that reduce to constructors are left to the kernel as definitional steps

Status: **open**. Requester: L8e (Proofs.Sync.Cond loop56_body: kernel deep recursion, coordinator decision 2026-11-04: fix at the root, candidate (b)).

Progress: The kernel checks `((a, r).2).f =?= s.f` by comparing the projections' arguments first (`(a, r).2 =?= s`), by structure eta down to `r`'s fields; a literal field (`Packed.ofBits 65537#32 =?= s.prev_state`) then evaluates its arithmetic against an open term (no literal acceleration with free variables) until the recursion limit, an error rather than a failed comparison. Any definitional form of the step traps: `eq_self` unified up to reduction, simp's own `proj` step, and a `change`/`replaceTargetDefEq` to the reduced type (kernel experiment: `show s.f = s.f from rfl` at `(a, r).2.f = s.f`). Two explicit steps pass: the value against its constructor application, then the projection of the constructor application. Landed (claude/fsym-proj-ctor): `projCtorStep?` rewrites such a projection with those two `rfl` steps, and every fsym simp run takes it first (`fsimp`, `withProjCtor`, `lazyMethods`). Regression: sep-auto ProjCtorKernel (plain `simp only [eq_self]` on the goal is rejected by the kernel). Landed (claude/fsym-reduce-projs-eq): the engine's own reductions of projections are proof steps, one per projection. `unfold1Eq?` is `unfold1` with a proof: `projCtorStep?` with `unfold1`'s `whnfD`, else an `rfl` step of its own, also for a projection of a constructor application: two definitional steps (`(a, c).2` to `c`, then `c.f` to `s.f`) reach the kernel as the one comparison `((a, c).2).f =?= s.f` and trap (found on the row's counterexample). `reduceProjsEq`/`reduceCtorProjsEq` (`projsEq`) join those steps by simp's congruence (no lemmas, no reduction of simp's own) at the projections `reduceProjs`/`reduceCtorProjs` select, the result `reduceProjs`'s own. They replace the definitional installs at: arithGoals (unfolding, `And` split), destruct (etaProj's facts after `cases`, a user definition's fact), wpNorm, wpGoal (assertion, field step, unfolding, projection), wpHyp's unfolding, the update (side goals, its precondition `P₀`, `EUpd.frame` transported to `P₀ ⋆ R`/`Q₀ ⋆ R`), run's hypotheses (each a new local at the end of the context by `Eq.mp`, the old one cleared, the other locals kept; the run's substitution `caches.substs` records the old one as the new one cast back by `Eq.mpr`, so a caller's term that names it keeps its type, and `liveFVar?`/`wpCurrentHyp?` follow it), normPre, assumptionEq (also its unfolding of a Boolean argument), assnByHyp, proveEqGoal, the walk's protected recursive call (`recCommandView`, then `reduceCtorProjsEq`), the planner's postcondition (closeEntail's state `if`, closeEntail' `Q`/`Qi`/`Qi2` by `imp_eq` of the proofs, the stated `Q` kept), instQ/unfoldAtom/unfoldLeaves, withinParts, unfoldCmd (walk's inlining by `rewriteCmd`, recCommandView), wpWalk's inlining, the ThreadLocal unfolding, fsym_entail. Regressions: sep-auto ProjCtorKernel `fsym_post_epoch` (the counterexample), `fsym_hyp_epoch` (a hypothesis), `fsym_hyp_binder` (the hypothesis a binder after the colon) and `fsym_caller_term` (a caller's term `tick_spec _ h` naming the replaced hypothesis: with the new local itself the kernel rejected it), with the negative controls (`#guard_msgs`: the goal's reduced form installed by its type, and the hypothesis used at its reduced type, are rejected by the kernel).

Request: The projection steps that still reach the kernel definitionally. (1) Reductions that meet the stated form through unification, not a proof step: tryRule's command (`reduceProjs` after `unfoldToHead`/`expandMapLits`, `reduceCtorProjs` of a recursive command), a WP rule's command (`reduceProjs` of its command argument), the update's `Q₀` unified with the return's postcondition, `goalForms`/`hypIs` (a hypothesis closing the goal's reduced form), `pieceAtom`'s field values and `piecesF`'s list, `conjuncts`' `unfold1` of a user definition's fact feeding `blockFacts`/`solveBlock`'s unification; the matched goal would be rewritten by `reduceProjsEq` before unifying. (2) `projsEq`'s rest where simp does not reach (implicit and instance arguments, binder domains, dependent `let`s, proofs, a raw `.proj`): one definitional step from simp's result to `reduceProjs`'s (traced `reduceProjsEq: simp's … is not …`); and a field whose type depends on the value (an `rfl` step of its own: `congrArg` does not apply). (3) Reducible normalization at a head after an unfolding (`whnfR` in arithGoals and destruct; `wpGoal`'s `whnfR` of its goal installed by `replaceTargetDefEq`). (4) The tactic-syntax simp runs (`closeWith` with `simp only [fsym_arith] at *; simp only [*]`, `piecesEq`'s and the `Array.extract` `simp only`), which a simproc in the `fsym_arith`/`fsym_norm` sets would reach.

Workaround sites: `ZigLean/Sep/Full/Auto.lean`

Deletion plan: Transitional definitional projection steps in ZigLean/Sep/Full/Auto.lean: `retypeResult` (`projsEq`'s rest from simp's result to `reduceProjs`'s, arithGoals' `whnfR` after an unfolding), the `rflResult` step of a dependent field, and the reductions of request (1) that unification carries. Delete them when one proof-producing traversal replaces simp in `projsEq` (a congruence step at every argument, implicit and instance ones and binder domains included, a dependent field by `Eq.rec`), the matching sites of (1) rewrite the matched term by `reduceProjsEq` before unifying, and `projCtorStep?` is a simproc of the `fsym_arith`/`fsym_norm` sets for (4); then the `reduceProjsEq: simp's … is not …` trace goes, and `retypeResult` stays only for the `etaAll` step of `reduceProjsEq (eta := true)` (wpNorm, wpGoal), which is an eta reduction, not a projection step, and stays definitional; the row closes with sep-auto ProjCtorKernel as its regression.

<a id="row-lake-needs-race"></a>
### #lake-needs-race Lake 4.34 creates the jobs of concurrent `needs` facet keys twice and can deadlock

Status: **open**. Requester: lake-hang lane (arc hangs of the assurance extraction and kernel-replay builds, 2026-11-04).

Progress: Workaround: scripts/assumptions.py needs_first names each needed module's `:olean` on the command line before the generated modules, so Lake creates every job on its build thread before a library's `needs` tasks run. Upstream draft docs/upstream/lake-concurrent-needs.md (issue #131 row 17).

Request: A Lake whose facet keys in `needs` share one job per key (an atomic fetchOrCreate, or `needs` fetched on the calling thread), or whose Module.computeExportInfo does not await inside a sync continuation.

Workaround sites: `scripts/assumptions.py`, `tests/roadmap/fixtures-lake/test_needs_race.py`

Deletion plan: When a toolchain update fixes the race, the control assertion of tests/roadmap/fixtures-lake/test_needs_race.py fails. Then delete assumptions.needs_first (its callers build only the generated modules again), delete the test, and close this row.

<a id="row-copy-len-fact"></a>
### #copy-len-fact Interim checker rule: a `@memcpy`/`@memmove` with one comptime-known length and runtime safety off is rejected until the export records the length fact

Status: **closed**. Requester: lane sound-parent-memmove (audit 2026-12-17 candidate 3; coordinator decision on PR #1113).

Historical note: Check.checkCopyLenFact rejected a copy operand that is `slice_ptr(s)` cast to `*[N]T` (Sema's upgradeToArrayPtr) without Sema's `s.len == N` safety check before it in the same body; it over-rejected the legal `s[0..N]` with safety off. Done 2026-12-17 (lane sound-copylen): every version's hook.patch makes zirMemcpy emit the comparison with safety off as `if (!ok) unreachable` and lists `copy_len` in `unchecked_ib`; one checker rule, Check.checkUncheckedIbFacts (table uncheckedIbFacts: for_len, copy_len), rejects a memcpy/memmove in an export without the fact; checkCopyLenFact and castSlicePtr? are deleted; arraylen.zig's four shapes moved into copylen.zig/movelen.zig as positive cases (unequal lengths `.illegal`, equal ones and `s[0..2]` copy).

Request: The patched Sema of every version (zig-patch/<version>/hook.patch, zirMemcpy) emits the length comparison also with runtime safety off as `if (!ok) unreachable` (air2leanUncheckedIb) and lists `copy_len` in `unchecked_ib`, as row 27 does for `for_len`.

Deletion plan: Once every version's hook.patch emits the copy length fact and every export is re-pinned: replace checkCopyLenFact by a fact check as checkForLenFact (reject a memcpy/memmove in an export whose unchecked_ib lacks copy_len), turn arraylen.zig into a positive fixture (unequal lengths `.illegal`), delete castSlicePtr? and close this row.

<a id="row-case-family-enrollment"></a>
### #case-family-enrollment Remove transitional golden case-family enrollment markers

Status: **open**. Requester: Task23; coordinator decision 6258258831.

Progress: Enroll complete golden families through existing retranslation cases; Threadsync and Sync use no per-case selector. Option A (maintainer 2026-11-25, step A1): a version- or host-specific proof is one generic proof over a code structure with one instance per golden case. Sync is converted: `IoCondCode` (ZigLean/Sep/Full/IoCond.lean, both wait shapes of 0.16.0 and 0.17.1) with instances in Proofs/Sync/Cond.lean (public) and Proofs/Sync/CondCases.lean (every case), next to MutexCases; Sync has no when_defined. scripts/check.sh builds proofs with a case family's committed public module and runs the differential test in a tree with every new translation (`diff-tree`). Sync's client theorems hold for each golden case through per-case instances of one proof over a code structure, with that case's contracts (Proofs/Sync/{Handoff,SemCounter,RwLockFixture}Cases.lean: `IoHandoffCode`, `SemCounterCode`, `RwReadCode`), which the theorem inventory counts as the public theorems' results for those cases: it derives each case theorem from the family's names (scripts/theorem-inventory.py `derived_case`: `<Family>.CaseContracts.V<v>.H_<host>.<rest>` in `<module>Cases`, same statement, that case's committed module), and the list names none. The Mailbox model client (Proofs/Sync/Mailbox/) is proved once over the translation's spawn targets and semaphore value, with one instance per translation (Proofs/Sync/Mailbox.lean public, Proofs/Sync/MailboxCases.lean for 0.17.1); no Sync client theorem is excluded for 0.17.1. Remaining when_defined users: Threadsync (Futex, ThreadMutex, Variant: Linux and Darwin futex/mutex code) and Lists (Append).

Request: Every supported golden family becomes an unconditional case family, built side by side with disjoint generated APIs.

Workaround sites: `examples/threadsync/all-cases`, `examples/sync/all-cases`

Deletion plan: When the last golden family is enrolled, remove every all-cases marker and the marker/history ratchet, derive all case families unconditionally from the full golden enumeration, and retire when_defined with its remaining users. Preserve complete output/import coverage and exact retranslation checks. scripts/check.sh's all-cases test then goes too: no public module is replaced where proofs build, and only the diff tree has the new translations. scripts/theorem-inventory.py's swap build of a case family's module without per-case theorems (`derived_case` returns None) goes with it: every listed theorem of a case family then has its case theorems.

<a id="row-case-walk-copies"></a>
### #case-walk-copies Per-case copies of the Sync event and client walks

Status: **closed**. Requester: PR #838 (case-family step A1; land-prep review 2026-12-04, coordinator decision).

Historical note: Mutex, Condition, Semaphore, RwLock and Event are code structures with one instance per golden case (`IoMutexCode`, `IoCondCode`, `IoSemCode`, `IoRwLockCode`, `IoEventCode`), and every client that walks its own generated code is stated once over a code structure; no case file repeats a walk. Done for the hand-off (C14 lane, 2026-12-04): `handoff` and `handoffAll` are stated once over the code structure `IoHandoffCode` (Proofs/Handoff/IoCode.lean: `producer_wp`, `main_wp`, `run_spec`, `run_safe`, for every `MutexImpl`, `CondImpl`, `EventImpl` and every translation, walked by `fsym` alone); Proofs/Sync/Handoff.lean and HandoffCases.lean hold only instances (names and code equations) and no walk. Done for the event (C14 lane, 2026-12-08): `IoEventCode` (ZigLean/Sep/Full/IoEvent.lean) is `Io.Event`'s `set` and `waitUncancelable` over a normal form with the generated matches as fields (`kX`, `kS`, `sfin`, `kB`, `kP`, `kL`, `fin`) and their equations at the values the code takes; `set_wp`, `body_wp` and `wait_wp_unmetered` are `fsym` walks with the event's rules at the code's values (`wp_xchg`, `wp_load`, `wp_cas`, derived from `FEvent.wp_xchgAs`, `wp_loadAs`, `wp_casAs`), and `impl : EventImpl` is proved once. Proofs/Sync/Event.lean (`ioEventCode`) and Proofs/Sync/EventCases.lean (`eventCode` of the 0.17.1 Linux, 0.16.0 Linux and 0.16.0 Darwin cases) hold only instances; the copied walk of EventCases.lean is deleted. With an `EventImpl` in each case, Proofs/Sync/HandoffCases.lean has the hand-off instances of the 0.16.0 Linux and Darwin cases too. Done for the two fixture clients (C14 lane, 2026-12-08, PR #962): `semaphoreCounter` is stated once over `SemCounterCode` (Proofs/SemCounter/Code.lean, for every `SemImpl` and every translation) and `rwLockRead`/`rwLockSnapshotPair` once over `RwReadCode` (Proofs/RwRead/Code.lean, for every `RwLockImpl`); the worker's loop and the `main`s' frame of both are `Counted.Code` and `Counted.Main` (Proofs/Counted/Loop.lean). Proofs/Sync/SemCounter.lean, SemCounterCases.lean, RwLockFixture.lean and RwLockFixtureCases.lean hold only instances and the theorems as the structures' results, for all three golden cases; Proofs/RwRead/Walks.lean is deleted. The theorem names are in assurance/register/C14.md.

Request: Each walk once: `Io.Event` as a code structure `IoEventCode` in ZigLean/Sep/Full with `impl : EventImpl`, as the other four primitives; a client that walks generated code stated once over its code shape and the contracts it uses, with one instance per translation, as the Mailbox model client already is (Proofs/Sync/Mailbox/Main.lean).

<a id="row-atomics-stack-case"></a>
### #atomics-stack-case Atomics cannot be a case family: `stackPush`'s proof is one hand walk for two translations

Status: **closed**. Requester: enrollment batch B3 (lane enroll-b3, 2026-12-04; ledger row case-family-enrollment).

Note: MessagePassing, Relaxed and Proofs walk code that is the same in every case: they stay inventory swap builds until row case-family-enrollment's last step.

Historical note: DONE (PR #971, lane atomics-stack, 2026-12-08). Atomics' 0.15.2 translation differs from the public one in `stackPush` only (the end of `main` loads the whole `Stack` and indexes its `next`; 0.16.0 and 0.17.1 read `next[k]` through a pointer). The hand walk in `proto.WP` (`loop12_body`, `push_spec`, `dispatch_spec`, `main_spec` with its `first | <0.16.0 walk> | <0.15.2 walk>`) is deleted. Proofs/Atomics/StackInv.lean (no translation) holds the protocol over a spawn-target reader, the invariant and one `WP` rule per step of the protocol (`wp_…`); Proofs/Atomics/StackCode.lean holds the code structure `StackCode` (normal forms and code equations as fields; `main`'s end is one of two normal forms, `tail_eq`: `tailPtrOf` or `tailValOf`) with the walks `loop_body`, `push_wp`, `tailPtrOf_wp`, `tailValOf_wp`, `main_wp` by `fsym [rules]` and `run_spec`/`run_safe` once for every instance; Proofs/Atomics/Stack.lean (public) and Proofs/Atomics/StackCases.lean (0.15.2) are instances with the listed statements unchanged. Atomics is a case family (examples/atomics/all-cases, complete Linux exports in tests/golden/<v>/atomics/air-linux, Proofs/Atomics/Gen/V…, Proofs/Atomics/Cases.lean). Library rule added: `WP.liftMem_checkIndex` (ZigLean/Sep/Full/AutoWP.lean). Engine findings of the walk: rows wp-contradiction-whnf, wp-entry-renamed-hyp, wp-rule-first-match.

Request: `stackPush`, `push` and `dispatch` walked by `fsym` in `CTriple` from the invariant alone (the invariant, `Gh` and the `Inv` lemmas of lines 34-990 name no translation except `proto`, which is over the module's `Tgt`), so that Proofs/Atomics/StackCases.lean is, per golden case, the same statements with `fsym` walks of that case's own code over one Gen-free invariant module, as Proofs/Slices/SepCases.lean is over Proofs/Slices/Reverse.lean. Until `fsym` walks this client: the two ends of `main` as one code-shape predicate with one generic proof by cases, in place of `first`.

<a id="row-wp-contradiction-whnf"></a>
### #wp-contradiction-whnf WP walk: `contradiction` on every `∃` goal and `False` atom reduces every hypothesis

Status: **closed**. Requester: lane atomics-stack (2026-12-08, PR #971; ledger row atomics-stack-case).

Historical note: DONE (lane fsym-engine4, 2026-12-08): the unreachable-case check of the `WP` walk (`wpGoal` at an `∃`, `wpAtom` at `False`, `wpWalk` at a panic) is `refute` (ZigLean/Sep/Full/Auto.lean): Lean's `contradictionCore` under reducible transparency without its empty-type search, then a hypothesis whose type is an empty inductive up to `whnfR` (`False`, `Empty`). No hypothesis or side of an equation is reduced with default transparency. `attribute [irreducible] U32At` is deleted from Proofs/Atomics/StackInv.lean; regressions `SepAuto.WP` `refute_reducible`, `refute_walk`, `refute_cases`. Before: `wpGoal` runs `contradiction` before it picks the witness of an `∃` goal, and `wpAtom` runs it on a goal `False` (ZigLean/Sep/Full/Auto.lean). Lean's `contradiction` reduces each hypothesis with default transparency (`whnfD`) and compares the sides of each equation for a constructor clash. A fact of decoded bytes of a symbolic memory, `ExceptT.run (intOfBytes 32 (curBytes m 0 0 4)) = some (.ok 0)` (the invariant's `U32At m 0 0 0`, which `destruct` or `whnfD` unfolds), costs 3 to 5 s per hypothesis per call (profile of `StackCode.loop_body`: 21.6 s of 34.9 s in one `contradiction`, heartbeat limit at 200k, 400k and 1M). A side goal `2 = 1 ∨ 2 = 2` cost 57 s: the left side is simplified to `False`, which goes to `contradiction`. `@[fsym_atom]` keeps `destruct` from unfolding the fact but not `whnfD`.

Request: The unreachable-case check of `wpGoal`/`wpAtom` bounded: reducible transparency, or only a hypothesis `False`, a pair `p` / `¬p` and `a ≠ a`; no evaluation of a hypothesis' sides.

Deletion plan: Bound the check in ZigLean/Sep/Full/Auto.lean, then delete `attribute [irreducible] U32At` at the end of Proofs/Atomics/StackInv.lean and rebuild Proofs.Atomics.StackCode within the default heartbeats.

<a id="row-wp-entry-renamed-hyp"></a>
### #wp-entry-renamed-hyp WP walk: the entry skips a hypothesis that an earlier substitution renamed

Status: **closed**. Requester: lane atomics-stack (2026-12-08, PR #971; ledger row atomics-stack-case).

Historical note: DONE (lane fsym-engine4, 2026-12-08): `wpEntry` splits a hypothesis that an earlier substitution reintroduced as its new local (`liveFVar?`, as `destructAll`), then rewrites the goal and the other hypotheses by each fact that fixes to a closed value a field that a substitution put in place of a local (`wpEntry.fieldValues`: `m.current = 1` after `hc : m.current = u` replaced `u`; other field facts stay equations), so a case of the local walks as with the facts in the other order. `StackCode.loop_body` is `have hu := (pusher_facts hi hg hc).1` and one `fsym [...]`; regression `SepAuto.WP` `entry_renamed_hyp`. Before: `wpEntry` splits the hypotheses of the goal's first local context by their `FVarId`s. A substitution at an earlier hypothesis (`hc : m.current = u` replaces `u`) reintroduces the later ones that mention the local under new ids, and `(← getLCtx).contains d.fvarId` then skips them: with `hc : m.current = u` before `hu : u = 1 ∨ u = 2`, `hu` is never split and the walk is of a symbolic `u` (`fsym: no WP rule for the command ConcM.liftMem (StateT.lift (intCast false false 64 (BitVec.ofNat 32 m.current) false))`, side goal `InBlk 3 (cPtr m.current) = true` left). With `hu` first the same walk splits it and passes.

Request: `wpEntry` follows a reintroduced hypothesis (`liveFVar?`, as `destructAll` does) or walks the context of each branch again after a substitution.

Deletion plan: Fix `wpEntry`, then `StackCode.loop_body` is `have hu := (pusher_facts hi hg hc).1` and one `fsym [...]` in place of `obtain rfl | rfl := … <;> fsym [...]`.

<a id="row-wp-rule-first-match"></a>
### #wp-rule-first-match WP walk: the first caller rule whose command unifies is applied with its closed side goals unproved; a second rule for the command is never tried

Status: **closed**. Requester: lane atomics-stack (2026-12-08, PR #971; ledger row atomics-stack-case).

Historical note: DONE (lane fsym-engine4, 2026-12-08): `wpWalk` tries the caller's rules for a command each only completely first (`wpRule (complete := some ref)`: side goals proved, segments walked with no goal left); only if none applies so is the first one that failed only there applied with its goals left, then the registered rules as before. Recorded in docs/proof-automation.md (Rule order); regressions `SepAuto.WP` `rule_complete_first`, `rule_partial_last`. Before: with `fsym [wp_spawn1, wp_spawn2, …]` (two rules on the command `(spawnC tgt).run s`, told apart by closed premises: the target's pointer and the ghost value of the invariant), the second spawn of `stackPush` took `wp_spawn1` with `{ block := some 2, off := 0 } = cPtr 1` and `Inv (upd G₁ 0 Gh.pre) m'` left as goals; `wp_spawn2` was not tried, and the walk went on with thread id 1 for the second pusher (`joinC 1` twice). The proof failed only at the end, with five false goals far from the cause. Two rules with different literal commands (`joinC 1`, `joinC 2`) or with a premise that has unknowns (`Start ?k ?fs m` against `P.inv (upd G t ?g) m`) are told apart.

Request: A caller rule whose closed side goal fails is rejected while a later rule for the same command applies in full; the non-strict application is the last resort, after every rule.

Deletion plan: None needed in Proofs/Atomics: `wp_spawn` is one rule for both spawns (`Gh.before`, `Gh.after`). Record the order in docs/proof-automation.md when the engine changes.

<a id="row-wp-solo-start"></a>
### #wp-solo-start WP walk: `main` before its spawns (alone, with its stack blocks) has no library rules; each client states its own

Status: **closed**. Requester: lane atomics-stack (2026-12-08, PR #971; /simple, reuse and altitude).

Historical note: Done (lane wp-library, 2026-12-08). ZigLean/Sep/Full/WPSolo.lean (imported by AutoAll) states `Solo.Start L k fs m` for any block layout `L : Nat → Nat × Nat` (block `b`'s size and alignment; a function, not a list, so that a block's size is `(L b).1` and normalizes by unfolding the client's layout), with `Solo.Start.init`, `Solo.Start.alloc`, `Solo.InBlk` and the `@[fsym]` rules `WP.liftMem_startAlloc`, `WP.liftMem_startProj`, `WP.liftMem_startStore` for every protocol and thread (`P.WP t`; the none case of the runs is discharged, so no `Proto.Partial` premise). StackInv's `Start`, `Start.init`, `Start.alloc`, `InBlk`, `InBlk.spec`, `wp_salloc`, `wp_sproj` and `wp_sstore` are deleted; the module gives its layout `stackL` and `start_inv` over `Solo.Start stackL 3`; `StackCode.main_wp` names no rule for the start. `Pre` of MessagePassing and PtrPublish stays until their hand walks move to `fsym` (their walks are not `fsym` walks; row case-family-enrollment). Before: A concurrent client's `main` runs alone until its first spawn: it allocates its stack blocks and stores their fields, and no step can race (`Solo`, `BlkAt`, `solo_store`, ZigLean/Conc/Lemmas.lean). The state between those steps is stated per module, with the module's block layout fixed in it: `Start k fs m` with `Start.init`, `Start.alloc`, `InBlk` and the rules `wp_salloc`, `wp_sproj`, `wp_sstore` (Proofs/Atomics/StackInv.lean: three 16-byte blocks, aligned to 4, 8, 8), and for the hand walks `Pre` with `pre_store`/`pre_store_noErr` (Proofs/Atomics/MessagePassing.lean: blocks of 4, 4 and 16 bytes; Proofs/Atomics/PtrPublish.lean: 8 bytes). The three rules of StackInv use the protocol only through `(proto pushOf).WP 0` and its start invariant, so they are library rules stated in a module.

Request: `Start (bs : List (Nat × Nat)) fs m` beside `Solo` in ZigLean/Conc/Lemmas.lean (the blocks' sizes and alignments as data; `Start.alloc` appends the block of the `allocStack`; `InBlk bs p` reads the size from `bs`), and the rules for `allocStack`, a field pointer and a store of a solo `main` once, for every protocol (`@[fsym]`, ZigLean/Sep/Full/AutoWP.lean), so that a client gives only the step from `Start` to its invariant (`start_inv`).

Deletion plan: Add the library `Start` and its rules, delete `Start`, `Start.init`, `Start.alloc`, `InBlk`, `wp_salloc`, `wp_sproj` and `wp_sstore` from Proofs/Atomics/StackInv.lean (the walk `StackCode.main_wp` then names no rule for them), and state `Pre` of MessagePassing and PtrPublish as its instances when their walks move to `fsym`.

<a id="row-wp-module-step-rules"></a>
### #wp-module-step-rules WP walk: steps that depend on no protocol (`vindex`, the free of a block at `main`'s end, the pick of an atomic load) have no library rule

Status: **closed**. Requester: lane atomics-stack (2026-12-08, PR #971; /simple, reuse and altitude).

Historical note: Three steps of Proofs/Atomics/StackInv.lean are proved per module although their proofs use no fact of the protocol. (1) `wp_vidx`: `Zig.vindex` of a known vector; the thread backend has `@[fsym] vindex_step` (ZigLean/Sep/Full/AutoPrim.lean), the WP backend has no rule (this PR added `WP.liftMem_checkIndex` for the bounds check only). A rule `WP.liftMem_vindex (hlt : i.toNat < n) (h : Q a[i.toNat] G m n)` leaves the value `(nextOf st)[k]` of a loaded struct, which the walk must rewrite with the fact `nextOf st = #v[0, w1, w2]` of the load's rule; whether the walk rewrites with such a fact (its left side is no variable) is not tried. (2) `wp_free` with `End`: the free of `main`'s last stack block when every access happened before `main`; eight modules state their own (`wp_free` in Proofs/Handoff/Ops.lean, Proofs/MutexCounter/Protocol.lean, Proofs/Sync/SnapshotCache.lean, Proofs/Sync/Mailbox/Start.lean, Proofs/SemCounter/Start.lean, Proofs/Threadsync/WaitGroup/Start.lean, Proofs/RwRead/Stop.lean and here), most over `Mem.ClocksLe` (`ClocksLe.freeRaces`, ZigLean/Conc/Lemmas.lean), this one over its own `End.le`. (3) `wp_rload` and `wp_top` open with `simp only [atomicLoadC, StateT.run_bind]; refine WP.bind (WP.pickC …)`, the unfolding that `WP.cmpxchgWeakC` (ZigLean/Conc/WeakCas.lean) owns for the weak CAS; the same unfold is in Proofs/Threads/Counter.lean, ZigLean/Sep/Full/WordRules.lean and ZigLean/Sep/Full/LockRules.lean. Done (lane wp-library, 2026-12-08): the library rules are in ZigLean/Sep/Full/WPSteps.lean (imported by AutoAll; AutoWP.lean is the engine lane's). (1) The walk does not rewrite `(nextOf st)[k]` with the fact `nextOf st = #v[0, w1, w2]` (tried: the value stays `(nextOf st)[2]` and the overflow check of `10 * x` is left); so `@[fsym] WP.liftMem_vindex` takes the vector's value as a premise `a = b` with an unknown `b`, which a fact of the context fixes (else `rfl`), and an item of a literal vector is normalized (`Vector.getElem_mk`, `List.getElem_toArray`, `List.getElem_cons_*` in `fsym_norm` and `fsym_arith`); `wp_vidx` is deleted. (2) `@[fsym] WP.liftMem_free` takes `Mem.Freeable m b` (live, no `const` global, `Mem.freeRaces` false), a proposition of its own because a premise `m.blocks[b]? = some blk` or `m.freeRaces … = false` (an equation) is a simp rewrite for `fsym`, not the conclusion of a caller's lemma; its continuation gets the run, with the run facts `free_runFacts`. A client passes `Mem.Freeable.of_clocksLe` (Handoff, MutexCounter, SnapshotCache, Mailbox, SemCounter), `Mem.Freeable.intro` (WaitGroup, with its `freeRaces_of_joined` fact) or a lemma from its invariant (RwRead `freeable_done`, StackInv `End.freeable` with `End` over `Mem.ClocksLe`); the eight `wp_free` are deleted. (3) `WP.atomicLoadC` (ZigLean/Conc/WeakCas.lean, the `pickC_exists` form: the continuation also has `t < m₁.threads.size`) opens `wp_rload`, `wp_top` and `wp_wordLoad`; the hand walk of Proofs/Threads/Counter.lean (its `bind_assoc` normal form) and `wp_loadLock` (through the lock's own `Fits.pick`) keep their openings.

Request: `WP.liftMem_vindex` (`@[fsym]`, ZigLean/Sep/Full/AutoWP.lean) with the walk rewriting the value by the facts of the loaded struct; `WP.liftMem_free` for a live block that no access races with (`m.ClocksLe`), its continuation with `free_ok`'s facts; `WP.atomicLoadC` beside `WP.cmpxchgWeakC`, of the same shape.

Deletion plan: Add the three library rules; delete `wp_vidx` and `wp_free` from Proofs/Atomics/StackInv.lean, state `End` over `Mem.ClocksLe` (or delete it), and open `wp_rload` and `wp_top` with `WP.atomicLoadC`. The other modules' `wp_free` move to the library rule in their own PRs.

<a id="row-variants-shape-case"></a>
### #variants-shape-case Variants cannot be a case family: its specs are equations over the module's own union type

Status: **open**. Requester: enrollment batch B4 (lane enroll-b3, 2026-12-05; ledger row case-family-enrollment).

Progress: Variants' 0.14.1 translation differs from the public one in `scale` only (tests/golden/0.14.1/variants/Gen.lean: the payload fields are written before the retag). Proofs/Variants/Proofs.lean proves `scale_spec : scale s k = pure (scaleSpec s k)` by `cases s` and `simp [zig_unfold, …]`, with a last `all_goals simp [Shape.setField_rect]` for the 0.14.1 order: one proof text checked against both translations by swapping the public module. Its specification (`scaleSpec`, `scaleFits`, `Shape.Defined`, `areaNat`, `nextSpec`, `steps`, `areaSum`) is defined over the generated types `Shape` and `Light` of that module. A case module has its own copies of these types, so a case theorem over Proofs/Variants/Gen/V0_14_1/… needs every one of these definitions and the proof again over the case's types: a copy, where Floatconv (same batch) could be stated once only because its functions take and return library types. No Variants theorem is listed. The four exports exist (p0, x86_64-linux, 0.14.1 to 0.17.1) and pass the profile gate as complete `tests/golden/<v>/variants/air`.

Request: One of: (a) the Variants theorems as `FTriple`/`FTotalTriple` statements over values of library types (the union's tag and payload as `BitVec`s), walked by `fsym` per translation, so a case theorem is the same statement with a one-line walk; (b) a generated, proved correspondence between the type declarations of a family's case modules (same declaration text gives an equivalence that transports a statement), which is a translator feature and a maintainer decision.

Workaround sites: `Proofs/Variants/Proofs.lean`

Deletion plan: Restate `scale_spec` (and the other Variants theorems a case must keep) so that no definition of the statement is over a generated type, add Proofs/Variants/ProofsCases.lean for the 0.14.1 case, delete the `all_goals simp [Shape.setField_rect]` version branch, enroll Variants (examples/variants/all-cases, the four exports, `scripts/gen-integrity.py write`) and close this row.

<a id="row-floatops-linux-export"></a>
### #floatops-linux-export Floatops cannot be a case family: no x86_64-linux export on a CPU with FMA, and one proof text per target

Status: **open**. Requester: enrollment batch B4 (lane enroll-b3, 2026-12-05; ledger row case-family-enrollment).

Progress: Two obstructions. (1) Export: `AIR2LEAN_EXAMPLES=floatops scripts/check.sh` on p0 (x86_64-linux, CPU znver4, feature `fma`) is rejected by the translator for 0.14.1, 0.15.2, 0.16.0 and 0.17.1: "`@mulAdd` on f32 is outside the subset for this profile: the model states compiler_rt's f32 routine, and this profile … computes it with the CPU's f32 multiply-add instruction" (0.17.1: the same for f16, through the f64 instruction). That rejection is right (docs/floats.md §Targets, `Dialect.mulAddModel`). The committed partial Linux goldens (tests/golden/0.17.1/floatops/air-linux) have the profile CPU `x86_64` without `fma`; scripts/check.sh passes `-mcpu=baseline` only on aarch64-linux, so on x86_64 the export's CPU is the host's. The four Linux cases therefore have no complete schema-12 profile, and `gen-integrity.py compose(require_profile=True)` refuses them. (2) Proofs: all ten committed translations (tests/golden/<v>/floatops/Gen*.lean) differ from the public one in `op16`…`op128` (0.14.1 and 0.15.2 also `divExact64`), and Proofs/Floatops/Proofs.lean (28 theorems, 9 listed) is one text that elaborates against whichever translation is in place: `floatopsTarget` is a `first | exact … rfl | …` over the translation's own `op80`/`op16`/`op64`. A case family keeps the public module where proofs build, so the other ten translations would lose their checks. 2026-12-17 (lane v01-floats3, PR #1120, docs/architecture-audit/export-host-cpu.md): the x86_64-linux goldens record the export host's CPU (697 files `znver4`, 211 `x86_64`), outside floatops the CPU changes only the profile record (normalized AIR bodies and translations equal at native and baseline for every version), and the CI golden jobs reject floatops at every version on their `fma` runners; at `-mcpu=baseline` on a `znver4` host floatops translates and passes check.sh at 0.17.1 and 0.16.0 (host-local). PR #1120 selects baseline for Linux. Re-export from source, including regenerated headers and certificates, before claiming the new profile.

Request: (1) Pass `-mcpu=baseline` for Linux throughout scripts/check.sh, dispatch and conformance. Regenerate the x86_64-linux goldens and dependent artifacts together. (2) The Floatops theorems stated once over the code of `opN` for a `FloatTarget` (as Proofs/Floatconv/Conv.lean states Floatconv's over `Conv.ToByte`), with one instance per golden case proving that case's code equations, and `floatopsTarget` a per-case definition instead of a `first`.

Workaround sites: `Proofs/Floatops/Proofs.lean`, `scripts/check.sh`

Deletion plan: Make the four complete x86_64-linux exports on a CPU the model admits, state Proofs/Floatops once over the code and instantiate it per case (Proofs/Floatops/ProofsCases.lean, which the inventory then derives the listed theorems' case theorems from), delete the `first` in `floatopsTarget`, enroll Floatops and close this row.

<a id="row-layout-types-case"></a>
### #layout-types-case Layout cannot be a case family: its proofs are over the module's own union and packed types, and `setNum_spec` is one text for two translations

Status: **open**. Requester: enrollment batch B5 (lane enroll-b5, 2026-12-05; ledger row case-family-enrollment).

Progress: Three of Layout's four translations differ from the public one (0.16.0): 0.14.1 and 0.15.2 in `headerLen`, `lowByte`, `wordArg`, `wordByte`, `readHeader` and others (parameters read directly, a `Word` by value), 0.14.1 also in the order of `setNum`'s two stores, 0.17.1 in the integer encodings (`intEncExt`) and the vector lane stores (tests/golden/<v>/layout/Gen.lean). Proofs/Layout/Mem.lean: (1) `Num.size_encode`, `Num.decode_encode_int`, `Num.decode_encode_small`, `Num.decode_int`, `Num.decode_of_int`, `Num.decode_set_int` and `instance : LawfulEnc NumTag` (about 150 lines of hand proof) are over the generated union `Num` and its tag `NumTag` of the module; a case module has its own copies of the two types, so a case theorem over Proofs/Layout/Gen/V…/Gen.lean needs each lemma again over the case's types: a copy (the obstruction of row variants-shape-case). (2) `setNum_spec` ends in `first | <tag first: 0.16.0, 0.15.2> | <payload first: 0.14.1>`: one proof text checked against each translation by swapping the public module (the obstruction of row atomics-stack-case). (3) `writeTable_illegal` is a hand `simp [writeTable, zig_unfold, …]` over `mem0`'s block 3. Proofs/Layout/Proofs.lean: equations over the module's packed types `Flags` and `Ctl` and hand `simp [headerLen, zig_unfold, …]` proofs of `headerLen`, `applyOp`, `ctlSum`, whose text elaborates against both shapes of `headerLen`. A case family keeps its public module where the proofs build, so enrolling Layout would stop checking these proofs against the 0.14.1, 0.15.2 and 0.17.1 translations (CI's `lake build Proofs` in each version's build tree checks them today). No Layout theorem is listed. The four goldens are complete x86_64-linux exports and pass the profile gate (`gen-integrity.py compose(require_profile=True)`), so enrollment itself would be data only. Lists (golden family) is enrolled in the same batch.

Request: (1) The encoding laws of a translated union with a hidden tag as a library fact derived from generated layout data, as `PackedLayout.lawful` gives the packed round trips (`lawfulPackedOf?`): decode of encode for a defined payload, the payload from a decoded value, a value from its tag and payload bytes in either store order. Then `numInt_spec` and `setNum_spec` are `fsym` walks in every translation, with no `first`, and Proofs/Layout/MemCases.lean is one-line walks per case. (2) `headerLen`, `applyOp`, `ctlSum` and `writeTable` as `FTriple`/`FTotalTriple` statements walked by `fsym`, in place of `(f …).run m = …` equations proved by unfolding. (3) For statements that name `Flags`, `Ctl` or `Num`: a generated correspondence between the type declarations of a family's case modules (row variants-shape-case, request (b); a translator feature and a maintainer decision).

Workaround sites: `Proofs/Layout/Mem.lean`, `Proofs/Layout/Proofs.lean`

Deletion plan: Add the hidden-tag union laws to the library and derive them from the generated layout, restate the Layout theorems as `fsym`-walked triples, delete the `first` in `setNum_spec`, add Proofs/Layout/{Mem,Proofs}Cases.lean for the 0.14.1, 0.15.2 and 0.17.1 cases, enroll Layout (examples/layout/all-cases, `scripts/gen-integrity.py write`; no export needed) and close this row.

<a id="row-lists-open-cases"></a>
### #lists-open-cases Lists' proofs are over the open-allocator translation, which is not a golden case: `Append` keeps `when_defined`

Status: **open**. Requester: enrollment batch B5 (lane enroll-b5, 2026-12-05; ledger row case-family-enrollment).

Progress: The golden family `lists` (Proofs/Lists/Gen.lean, the translation over the `std` heap model) is enrolled with its three Linux cases; those cases have no per-case proof. The public Open module also enrolls four Linux interface translations. `scripts/gen-integrity.py write` generates Proofs/Lists/Open/V…/H_…/Gen.lean from the actual versioned exports with the public registry and allocator settings. `case-check` verifies them and Proofs/Lists/Cases.lean imports them alongside the three standard cases. Every Lists proof (Proofs/Lists/{OpenInv,Linked,Bounded,AllocNode,AllocInv,Alloc,Append,Container,Policy,Client}.lean; 12 listed theorems) is over Proofs/Lists/Open.lean instead: the 0.17.1 translation of tests/roadmap/interfaces/air/0.17.1/lists with `--allocator-model translated` and the allocator registry. tests/roadmap/interfaces/check.sh checks the same proof text against the 0.16.0 and 0.15.2 translations (and Linked and Bounded against 0.14.1's) by replacing Proofs/Lists/Open.lean in a check tree. Append and Policy done (lane lists-append, coordinator decision on the PR: a contract code structure, not normal forms of std's code, which differs in shape between 0.15.2, 0.16.0 and 0.17.1): `append_cap_spec`, `append_spec`, `append_bounded` and M03's `appendEach_spec` are stated and proved once over `ArrayListCode` (Proofs/Lists/AppendCode.lean, no translation named): the header as `hdr ptr len cap` of its ownership fields (the generated type a field of the instance), the growth request (`Growth`, exact per case in Proofs/Lists/GrowthCases.lean; `Growth.Code.step` is `fsym`'s rule at the call, where the walk derives `n = c + 1` on a full list: from the capacity on 0.15.2, from the length on 0.16.0 and 0.17.1), and the per-function contracts `RemapSpec`, `AllocSpec`, `FreeSpec`, `PrecisePos`, `PreciseZero`, `AppendPos`, `AppendZero`, each proved by `fsym` on the instance's own code. Proofs/Lists/Append.lean and Policy.lean hold the public instance; Proofs/Lists/AppendCases.lean and PolicyCases.lean the 0.15.2, 0.16.0 and 0.17.1 Linux Open cases, generated from the public instance block (`scripts/gen-integrity.py write-instances`; `instances` fails on a missing or stale case). tests/roadmap/interfaces/ListHeader.lean checks each instance's complete header constructor. The `when_defined` block of Append.lean is deleted. Remaining: the case theorems of Linked, Bounded, Alloc, Container (lane lists-linked) and, after both, the `lists_tree` replacement in tests/roadmap/interfaces/check.sh.

Request: (1) Case modules for the interface translations: `scripts/gen-integrity.py`'s case enumeration and `write`/`case-check` extended to tests/roadmap/interfaces/air/<v>/lists with its translator options, giving Proofs/Lists/Open/V…/Gen.lean beside the public Open.lean, and tests/roadmap/interfaces/check.sh building per-case theorems instead of replacing Open.lean. (2) `Lists.Append` stated once over the list's code: the header as its fields in memory (items pointer, length, capacity; 0.17.1's unlocked `pointer_stability` as an extra owned field) instead of a value of the generated header type, and `growTo` with its bound as a field of the code structure, proved per case (0.15.2 from `growCapacity_step`); `fsym` walks each case's `append` and `ensureTotalCapacityPrecise`.

Workaround sites: `tests/roadmap/interfaces/check.sh`

Deletion plan: State Proofs/Lists/Append.lean over the list's fields and a code structure with one instance per case (Proofs/Lists/AppendCases.lean, and the case theorems of Linked, Bounded, Alloc, Container), delete the remaining `when_defined` block and the `lists_tree` replacement in tests/roadmap/interfaces/check.sh, and close this row.

<a id="row-fsym-pure-side-lemmas"></a>
### #fsym-pure-side-lemmas `fsym` proves a postcondition's pure fact only from hypotheses and arithmetic, so a fact that needs a library lemma (`ItemsOk.keep`/`copy`/`push`) is left to a closer after the walk

Status: **open**. Requester: lane lists-append (coordinator decision B, condition 3, 2026-12-20).

Progress: Open. The `ArrayListCode` contract proofs (Proofs/Lists/Append.lean, generated into AppendCases.lean) end with uniform library-lemma closers: after `precise_pos`'s walk, `ItemsOk bs' xs` with `keepsPrefix bs bs'` in the context (the buffer `remap` kept) or `ItemsOk (writeBytes bn 0 (bs.extract 0 m)) xs` (the new buffer after `@memcpy`), closed by `first | exact ItemsOk.keep hit ‹keepsPrefix _ _› … | exact ItemsOk.copy hit …`; after `append_pos_cap`'s walk `ItemsOk (writeBytes bs o (Enc.encode v)) (xs ++ [v])` (`ItemsOk.push`); after `precise_zero`/`append_zero_cap` `ItemsOk _ xs` with `xs.length = 0` (`ItemsOk.of_length`). The closer is one text in the public instance block, copied verbatim into each case by `write-instances`; no case adds a step.

Request: A registration of pure lemmas for `fsym`'s side-goal planner (as `fsym_arith` registers rewrite lemmas): a goal `Q` of a postcondition is closed by a registered lemma whose conclusion unifies with `Q` and whose premises the planner discharges from the context (hypotheses, arithmetic, other registered lemmas, bounded depth). Then `ItemsOk.keep`, `copy`, `push` and `of_length` carry the attribute and the instances end at the walk.

Workaround sites: `Proofs/Lists/Append.lean`, `Proofs/Lists/AppendCases.lean`

Deletion plan: Register the four `ItemsOk` lemmas, delete the trailing `all_goals` closers of `precise_pos`, `precise_zero`, `append_pos_cap` and `append_zero_cap` in the public block, regenerate the cases (`scripts/gen-integrity.py write-instances`) and close this row.

<a id="row-threadsync-code-cases"></a>
### #threadsync-code-cases Threadsync's proofs are one text over the module's own `Tgt`, gated by `when_defined` per OS: no per-case instances

Status: **open**. Requester: enrollment batch B5 (lane enroll-b5, 2026-12-05; ledger row case-family-enrollment).

Progress: At enrollment, Threadsync was covered (three 0.15.2 cases: Linux, Darwin, aarch64-linux), but none of its proofs was per case. Proofs/Threadsync/{Deadline,Futex,ThreadMutex,Event,Cond}.lean (about 2060 lines) and the clients Handoff, Mutex, WaitGroup with WaitGroup/* (about 4050 lines; 8 listed theorems) state everything over `Proto Tgt γ`, `MutexImpl Tgt`, `EventImpl Tgt`, `CondImpl Tgt` with `Tgt` the spawn-target type of whichever Proofs/Threadsync/Gen.lean is in place, and walk that module's functions by name. Variant.lean, Futex.lean, ThreadMutex.lean, Event.lean and Cond.lean hold ten `when_defined` blocks that pick the Linux (`FutexImpl`, `LinuxImpl.wake`) or the Darwin (`DarwinImpl`, `__ulock_wake`) lemmas under the same names (`mutexC`, `mutexOf`, `lock_wp`, `unlock_wp`, `lockPre`; the wake's `threadCond`/`resetEvent`, which on macOS are now one line over the library's `DarwinWakeCode`), and `tryLock_wp` passes both `wp_orLock` and `wp_casWeakLock` to `fsym` for the x86_64 and aarch64 acquire. The Darwin and aarch64-linux translations are checked only by replacing the public module: CI's two `Build threadsync proofs` steps (`check-tree.py --replace Proofs/Threadsync/Gen.lean=tests/golden/0.15.2/threadsync/Gen-darwin.lean` and `…/Gen-linux-aarch64.lean`) and the theorem inventory's swap build. A case theorem over Proofs/Threadsync/Gen/V0_15_2/H_…/Gen.lean needs every one of these files over the case's `Tgt`, `dispatch`, generated `Thread_Mutex`, `Thread_ResetEvent`, `Thread_Condition` types and loop bodies: a copy of about 6000 lines per case (row case-walk-copies forbids it), or the code structures below. No wait-group contract exists (row waitgroup-impl-contract). 2026-12-08 (branch claude/threadsync-code), part (1) for Linux: `ThreadMutexCode` (ZigLean/Sep/Full/ThreadMutex.lean) is `Thread.Mutex`'s `FutexImpl` code as field equations (`mutexOf` with the word as the whole value, `tryLock_eq` over the `or(1)` and the weak `cmpxchg` acquire, `lockSlow`'s loop body, `FutexImpl.lock`/`unlock`, the wrappers, `debug.assert`), and `ThreadMutexCode.impl` proves `MutexImpl` once by `fsym` from them; its `unlock` calls `Thread.Futex.wake`, so the Linux wake is `LinuxWakeCode` (ZigLean/Sep/Full/ThreadFutex.lean, `wake_wp` once). Instances: the public Linux block of Proofs/Threadsync/ThreadMutex.lean and Futex.lean (`mutexCode`, `linuxWake`; the public theorems are their rules) and both Linux golden cases (Proofs/Threadsync/MutexCases.lean, `CaseContracts.V0_15_2.H_6c696e7578.mutex`, `…H_6c696e75782d61617263683634.mutex`). Left: the Darwin `DarwinImpl` (`Thread_Mutex_lock`/`unlock` are one call of `osUnfairLockC`/`osUnfairUnlockC`; open maintainer question on `os_unfair_lock`, so no instance): it would need a second structure (or a shape sum) with `c = 1`, `mutexOf` over `oul._os_unfair_lock_opaque`, the two wrapper equations over those primitives and the `anyPart` lock profile, and its walk (`loopD_body`, `lock_wp_part`, `unlock_wp`) moved there unchanged; Darwin's wake, `Thread.ResetEvent`, `Thread.Condition` (part 2) and the clients (part 3). 2026-12-14 (branch claude/threadsync-cond, draft), part (2) for `Thread.Condition`: `ThreadCondCode` (ZigLean/Sep/Full/ThreadCond.lean) is its code as field equations over normal forms (`wake(.one)`/`wake(.all)` loops and entries, `signal`/`broadcast`, `FutexImpl.wait` with its two loops, `Condition.wait`, `Deadline.init`/`wait`), with the mutex (`M : MutexImpl`) and the program's `Thread.Futex.wake` as fields; instances: public `Threadsync.condCode` and the two 0.14.1 Linux cases (Proofs/Threadsync/CondCases.lean); Proofs/Threadsync/Deadline.lean no longer imports a translation (its `init` facts moved to DeadlineInit.lean). Cond.lean's walk is `ThreadCondCode.impl : CondImpl` (Proofs/Threadsync/CondCode.lean, no translation), taking the wake at the epoch as a hypothesis: Linux discharges it by `LinuxWakeCode.epWake_wp` (ZigLean/Sep/Full/ThreadCond.lean), macOS by Cond.lean's `DarwinImpl` block; `Threadsync.threadCond` and the 0.14.1 cases' `cond` are `condCode.impl`. 2026-12-17 (branch claude/threadsync-handoff), part (2) for `Thread.ResetEvent` and part (3) for `Handoff`: the futex code every primitive calls (`Thread.Futex.wake`, `debug.assert`, `Deadline.init`/`wait`) is `ThreadFutexCode` (ZigLean/Sep/Full/ThreadFutex.lean), which `ThreadCondCode` and `ThreadEventCode` (ZigLean/Sep/Full/ThreadEvent.lean: `FutexImpl.isSet`/`set`/`waitUntilSet`/`wait` and the wrappers as normal forms; `wait`'s step after its error check a continuation, so 0.14.1's payload unwrap is an instance) extend; `ThreadEventCode.impl : EventImpl` (Proofs/Threadsync/EventCode.lean, no translation) takes the setter's wake as a hypothesis (Linux `LinuxWakeCode.swWake_wp`, macOS Event.lean's `DarwinImpl` block); instances: public `Threadsync.eventCode` (Event.lean; `resetEvent` is its `impl`) and the two 0.14.1 Linux cases (Proofs/Threadsync/EventCases.lean, `event`). The `std.Thread` hand-off is `ThreadHandoffCode` (Proofs/Handoff/ThreadCode.lean: `main`'s and the producer's code over the three contracts, `run_spec`/`run_safe` once); Proofs/Threadsync/Handoff.lean's theorems are its results at the public instances `code`/`allCode`, statements unchanged, and Proofs/Threadsync/HandoffCases.lean states `handoff_spec`/`handoff_safe`/`handoffAll_spec`/`handoffAll_safe` for both 0.14.1 Linux cases. The clients `mutexCounter` and `waitGroup` are `ThreadMutexCounterCode` (Proofs/MutexCounter/ThreadCode.lean) and `ThreadWaitGroupCode` (Proofs/Threadsync/WaitGroup/Code.lean; the WaitGroup protocol files take the mutex's contended value and the spawn target as parameters), with the public instances (Proofs/Threadsync/Mutex.lean, WaitGroup.lean; statements unchanged) and the two 0.14.1 Linux cases (MutexCases.lean's `MutexCounter` namespaces, Proofs/Threadsync/WaitGroupCases.lean). 2026-12-17 (branch claude/threadsync-darwin), the Darwin wake: `DarwinWakeCode` (ZigLean/Sep/Full/ThreadFutex.lean) is `DarwinImpl.wake` as field equations over its generated loop (`bodyOf`: tick, `__ulock_wake`, the errno switch; `implOf`: the `UL` word's `modify`, `Zig.loop`, the exit match; the errno decode and the op word as data), and `wake_wp` walks the loop once by the library `WP.loop` rule; `DarwinWakeCode.epWake_wp`/`swWake_wp` (ThreadCond.lean, ThreadEvent.lean) discharge the condition's and the event's wake hypothesis, so Cond.lean's and Event.lean's `DarwinImpl` blocks are one line each and Futex.lean's is the instance `darwinWake` (with `ul_bits`). Left: the Darwin mutex. 2026-12-18 (C14). Both public targets now select `Futex.wakeCode` in Futex.lean. Its type picks the Linux or Darwin proof of `swWake_wp` and `epWake_wp`, so Event.lean and Cond.lean each use one unconditional implementation. Six `when_defined` blocks remain in Variant.lean, Futex.lean and ThreadMutex.lean. The Darwin mutex and per-case clients still need the checked target code before CI can drop the translation swaps. 2026-12-18. All five profiles now have namespaced wake, deadline and ResetEvent instances. FutexCases derives each implementation from the corresponding public Linux or Darwin block. EventCases shares the public setter proof and uses the selected OS wake without a mutex assumption. 2026-12-19. The four Linux profiles (0.14.1 and 0.15.2 on x86_64 and aarch64) now instantiate the condition and all four clients. MutexCounter, WaitGroup and both handoffs derive their result, safety and concrete completion theorems from the public declarations. The generator checks every Linux namespace against its own translation, with named sources for distinct code shapes.

Request: Option A of row case-family-enrollment for Threadsync, as Sync has (`IoCondCode`, `IoSemCode`): generic proofs over code structures that name no translation, with one instance per golden case walked by `fsym`. (1) `ThreadMutexCode` (the lock word's place in the generated value, `c`, the `lock`/`unlock` code with a shape predicate for the Linux `FutexImpl` with strong or weak acquire and the Darwin `os_unfair_lock`), giving `MutexImpl` for every target type; `mutexC`/`mutexOf` become its fields. (2) The same for the futex wake (`LinuxImpl`, `DarwinImpl`), `Thread.ResetEvent` and `Thread.Condition` (their loop invariants `lockInv`, `wusInv`, `inv107`, `inv29`, `wakeInv`, `wakeAllInv` stated over any target type). (3) The clients proved once over the contracts and the program's spawn targets as a parameter (as Proofs/Sync/Mailbox/ is), not per-case walks.

Workaround sites: `Proofs/Threadsync/Variant.lean`, `Proofs/Threadsync/Futex.lean`, `Proofs/Threadsync/ThreadMutex.lean`, `.github/workflows/ci.yml`

Deletion plan: Complete the Darwin mutex code structure under the os_unfair_lock decision. Instantiate the Darwin mutex, condition and clients including concrete runs, require the same namespace coverage across all profiles, then remove the six remaining when_defined blocks, Variant.lean and the CI translation swaps.

<a id="row-code-instance-copies"></a>
### #code-instance-copies A std module's code-structure instance is hand-written text repeated per translation: five copies of the `LinuxWakeCode`/`ThreadMutexCode` instance, three each of `ThreadFutexCode`, `ThreadCondCode` and `ThreadEventCode`, six of `ThreadHandoffCode`

Status: **open**. Requester: lane threadsync-cond (PR 3 of threadsync-0141, coordinator brief 2026-12-14).

Progress: `scripts/gen-integrity.py instances` now checks 14 declarations in the Mutex, Cond, Event, Handoff and WaitGroup cases. The public Handoff and WaitGroup declarations supply their copies. Other cases share a checked source for each distinct implementation, keeping OR and CAS separate. Remaining work includes deriving the source instances from the translation, sharing public and case-specific structures across different generated names, and deriving the Counter and Tally decodes from a general library lemma. Lists (lane lists-append): the per-case contract proofs of `ArrayListCode` (Proofs/Lists/AppendCases.lean, PolicyCases.lean; one `fsym` walk of the case's own code per contract) are generated from the public instance block by `write-instances`. They are the instance text a generator would emit and are tracked here for derivation.

Request: Derive a code-structure instance from the translated code instead of writing it: either the translator (or `scripts/gen-integrity.py`, which already writes every case module) emits, next to each translation that holds a std module with a registered code structure, the instance's field assignments (names of the generated functions, locals, exits and loop predicates, which the translator knows when it numbers them) and the fixed field proofs; or an elaboration-time engine feature that, given a code structure and a translation namespace, finds the generated function of each field by its std source name and proves each equation with the field's normal-form unfolding. Either way the instance is checked by Lean as today; only its text stops being hand-copied.

Workaround sites: `Proofs/Threadsync/Futex.lean`, `Proofs/Threadsync/ThreadMutex.lean`, `Proofs/Threadsync/MutexCases.lean`, `Proofs/Threadsync/DeadlineInit.lean`, `Proofs/Threadsync/Cond.lean`, `Proofs/Threadsync/CondCases.lean`, `Proofs/Threadsync/Event.lean`, `Proofs/Threadsync/EventCases.lean`, `Proofs/Threadsync/Handoff.lean`, `Proofs/Threadsync/HandoffCases.lean`, `Proofs/Threadsync/Mutex.lean`, `Proofs/Threadsync/WaitGroup.lean`, `Proofs/Threadsync/WaitGroupCases.lean`, `Proofs/Lists/Append.lean`, `Proofs/Lists/AppendCases.lean`, `Proofs/Lists/Policy.lean`, `Proofs/Lists/PolicyCases.lean`

Deletion plan: Replace the hand-written instances (`linuxWake`, `mutexCode`, `futexCode`, `condCode`, `eventCode`, the hand-off's `code`/`allCode`/`handoffCode`/`handoffAllCode`, and the case `dinit_eq`/`errno_nonneg`) and the clients' `code` instances of `ThreadMutexCounterCode` and `ThreadWaitGroupCode` (with their `kW`/`finW`/`finM`/`finWG`/`tallyInit`/`*_eq`/`dispatch_*` helpers; the struct decodes `cnt_decode`/`tally_decode` by the library lemma named in the progress) of the thirteen workaround sites by the generated ones, one per translation, delete the copies, and close this row.

<a id="row-1"></a>
### #1 Replace unsafe evalPlanner (implemented_by) by a declared planner table

Status: **closed**. Requester: coordinator (kernel-escape check).

Historical note: READY #199 (d8c670b0)

Request: Replace unsafe evalPlanner (implemented_by) by a declared planner table

<a id="row-2"></a>
### #2 fsym [h]: elaborate rule terms in the main goal context

Status: **closed**. Requester: coordinator for D2/allocator.

Note: merged with PR #289 (fsym-perf)

Historical note: READY-PENDING codex/fsym-perf d65219fbd (evalFsym withMainContext)

Request: `fsym [h]`: elaborate rule terms in the main goal context (local `have`s)

<a id="row-3"></a>
### #3 ruleConcl? recognize generic FLogic.T L … rules (FAllocSpec generic in partial/total)

Status: **closed**. Requester: coordinator for D2/allocator.

Historical note: The selector reads both `FLogic.T L` and its reduced projection. Matching specializes the rule to the sequential goal's logic. `SepAuto.Walk` proves the four former expected failures and checks that a partial contract does not prove a total goal.

Request: ruleConcl? recognize generic `FLogic.T L …` rules (FAllocSpec generic in partial/total)

<a id="row-4"></a>
### #4 unifyKeyed: proof irrelevance and reducible types

Status: **closed**. Requester: one-logic-tactics.

Note: merged with PR #303

Historical note: open

Request: unifyKeyed: Prop-typed args by proof irrelevance; unfold reducible types (MM σ vs StateT σ MemM)

<a id="row-5"></a>
### #5 intCast step rule (a.toNat < 2^n → r.toNat = a.toNat)

Status: **closed**. Requester: one-logic-tactics (Lists.sum).

Historical note: DONE by one-logic-tactics PR2 (`@[fsym] intCast_step` added to AutoRules.lean after `divTrunc_step`; heads-up for merges)

Request: intCast step rule (`a.toNat < 2^n → r.toNat = a.toNat`)

<a id="row-6"></a>
### #6 fsym_arith: toNat / width-change normal forms

Status: **closed**. Requester: one-logic-tactics.

Historical note: READY #237 (arith lane, cd5d17f1): both pass; AutoArith.lean normal forms, intCast_step for every signedness

Request: fsym_arith: `(a-b).toNat = a.toNat-b.toNat` given b ≤ a now PASSES (2026-10-12). Still fails: `(x.setWidth 64).toNat = x.toNat` (x : BitVec 32, widening); `a.toInt = (a.toNat : Int)` given `a.toNat < 100` (a : BitVec 16)

<a id="row-7"></a>
### #7 document/plan rule preconditions ⟪φ⟫ from context facts

Status: **closed**. Requester: one-logic-tactics.

Historical note: CLOSED (triage 2026-11-24): `fsym` plans a pure fact of a rule's precondition as a side goal of the plan: from a hypothesis of the context, by arithmetic from the context's facts, and it fails closed without it. Regressions: tests/roadmap/sep-auto/SepAuto/Walk.lean `rule_fact_ctx`, `rule_fact_arith` and the rejected control after them (also Updates.lean, the caller-contract examples with `hφ`). Documented in docs/proof-automation.md (the bullet on a rule's planned precondition).

Request: document/plan rule preconditions ⟪φ⟫ from context facts

<a id="row-8"></a>
### #8 TLogic record so fsym drives FTTriple/FTTotalTriple (no FTotalTriple rules in TLogic goals)

Status: **closed**. Requester: one-logic-csl.

Note: row status was not updated: the TLogic record and the thread backend landed with PR #289

Historical note: open

Request: TLogic record so fsym drives FTTriple/FTTotalTriple (no FTotalTriple rules in TLogic goals)

<a id="row-9"></a>
### #9 engine support replacing arena_* macros, within (planner rule), unroll_solo (CTriple-backend rule)

Status: **closed**. Requester: arena lane.

Note: umbrella of 9a-9h; all closed

Historical note: arena_* macros gone (#388); `unroll_solo` deleted (L16); the `within` macro is deleted (branch claude/legacy-tactics): its six uses (AllocArena/Core, AllocArena/Reset, AllocFba/Full) are `fsym_entail` on the `Within X P` goal (9g), and its tactic and tactic-use entries left proof-framework.json

Request: engine support replacing arena_* macros, `within` (planner rule), `unroll_solo` (CTriple-backend rule)

Deletion plan: Done: the `within` syntax and its macro_rules (ZigLean/Sep/Full/Extent.lean) are deleted with their last use.

<a id="row-9a"></a>
### #9a Provider backtracking on arithmetic failure

Status: **closed**. Requester: arena lane.

Historical note: READY #239

Request: (detail of #9, measured 2026-10-12 by arena lane: plain `fsym` on arena `free` (ArenaLinux, CTriple) gets through the prefix, loadFirstNode and the end_index load in 50 s.) Provider backtracking on ARITHMETIC failure: at `ptrProject (x.add 24) (elem 1 ei)` fsym takes `Reaches` from `apts (x.add 8)` (K = off+16) and leaves the false side goals `(x.add 24).off ≤ (x.add 8).off+8` to the caller; `Reaches.region` of `up (regionIn (x.add (24+ei)) … tail)` (fact tail.size = sz-24-ei) proves them. Try the next provider when the side goals fail

<a id="row-9b"></a>
### #9b Pair facts of atoms

Status: **closed**. Requester: arena lane.

Historical note: open

Request: Pair facts of atoms: `gauthP γ e M p ⋆ gfrag γ e i g ⇒ M i = some g` (library `gfrag_mem`, Ghost.lean) as a fact source (`@[fsym_facts]` over two atoms, or a `pre_fact` hook taking a lemma `Holds m r rF → (X ⋆ Y ⋆ R) r → φ`). Arena `free`: the `loadFirstNode = none` panic is unreachable only via `M i = some g` and `w.first = none → M = empty`

<a id="row-9c"></a>
### #9c Bool facts to constructor equations

Status: **closed**. Requester: arena lane.

Historical note: open

Request: Bool facts to constructor equations: `¬ o.isSome = true` / `o.isSome = true` should substitute `o = none` / `o = some _` (substCtor), so a precondition `match w.first with …` reduces (arena free, `inr` branch)

<a id="row-9d"></a>
### #9d ptrEqAddr p q into possibly different blocks (O-F

Status: **closed**. Requester: arena lane.

Historical note: READY #239 (engine wrote ptrEqAddr_live)

Request: `ptrEqAddr p q` into possibly different blocks (O-F: arena free/resize compare `buf_ptr + end_index` with `memory.ptr + memory.len`): result `decide (b = b' ∧ p.off = q.off)` when both blocks are LIVE and `0 < p.off ≤ size_b`, `0 < q.off ≤ size_b'` (`Mem.LiveDisjoint.addr_ne`). Needs a liveness provider: a tagged `bshare … t` is live while `t` is active (`Holds.bshare` + `Act`; arena shares are tagged `CI.tag`/`(γ,e)`, activity from `gauthP`/`CI.act_within`). Arena lane writes the library rule (Ops, `FTotalTriple.ptrEqAddr_live`) once the engine has a provider kind for it — say which shape (`Live b K X`, or `Reaches` with an `Act` side goal)

<a id="row-9e"></a>
### #9e Memory use of plain fsym on arena resize

Status: **closed**. Requester: arena lane.

Historical note: open

Request: Memory: plain `fsym` on arena `resize` (refined contract, CTriple) hits the 10 GB RSS guard after 75 s with no result. Likely the undecided ptrEqAddr (9d) plus the `relBytes` `if`, both walked with full contexts. Repro: a file in tests/roadmap/alloc-arena importing AllocArena.ArenaLinux, AllocArena.Core, ZigLean.Sep.Full.AutoConc, AutoClaims with Core's `resize_ct` statement and body `fsym`

<a id="row-9f"></a>
### #9f Returns closed by module EUpd lemmas (free_last_upd, free_other_upd, resize_shrink_upd, resize_grow_upd, re...

Status: **closed**. Requester: arena lane.

Historical note: READY #260

Request: Returns closed by module `EUpd` lemmas (`free_last_upd`, `free_other_upd`, `resize_shrink_upd`, `resize_grow_upd`, `resize_other_upd`, Core.lean): accept an `EUpd P Q` lemma in `fsym [u]` as a planner step (applied when its `P` frames out of the state and `Q` matches the post), so the entries become `fsym [loadBuf_ct, free_last_upd, …]` with no hand steps

<a id="row-9g"></a>
### #9g within goals as planner goals (fsym_entail)

Status: **closed**. Requester: arena lane.

Historical note: READY #239 (fsym_entail on Within)

Request: `within` → planner: a `Within X P` goal is `fsym_entail`'s `EUpd P (X ⋆ ?R)` without the update (accept `Within` as a goal kind); then delete the `within` macro (Extent.lean:727)

<a id="row-9h"></a>
### #9h unroll_solo: concrete counterexample runs

Status: **closed**. Requester: arena lane.

Historical note: closed by PR #697 (on the `zig_run` simp set of #690): ArenaObstruction `client_illegal`/`reset_client_run` and ListsPage's runs name only their own client (`unfold client vt`) and unfold the generated code with `simp only [zig_run]` (singlePass), so no translation's loop numbering appears in a proof; proof-tools/Unroll `even_six_solo` names only its own test definitions.

Request: `unroll_solo` (Unroll.lean:56; users ArenaObstruction.lean:162, tests/roadmap/proof-tools/Unroll.lean): concrete counterexample runs, not program proofs. Proposal: a term-level use of `Unroll.expand` + `Sched.soloRun_apply_le` + `decide`, or a CTriple-backend mode; engine lane decides

Deletion plan: Done (PR #697): the hand-named unfold lists before `decide +kernel` are gone; each proof names only its client.

<a id="row-10"></a>
### #10 Full/Arr rules (arr_load/store/ptrProject, facts_arr, split/join)

Status: **closed**. Requester: one-logic-tactics.

Note: library change (Full/Arr), not an engine feature

Historical note: not engine (library Full/Arr); note only

Request: Full/Arr rules (arr_load/store/ptrProject, facts_arr, split/join)

<a id="row-11"></a>
### #11 CTriple backend on top of FTTriple (T-ctriple

Status: **closed**. Requester: coordinator / CSL.

Note: row status was not updated: the CTriple backend over thread rules landed with CSL S4 (PR #299/#304)

Historical note: open (after #1); exact request below (2026-10-12, approved design R2, docs/sep-threads.md §T-ctriple)

Request: CTriple backend on top of FTTriple (T-ctriple; CSL lane puts exact request here) — with #8

<a id="row-12"></a>
### #12 Precondition planning: region atoms before size-dependent atoms

Status: **closed**. Requester: coordinator for allocator lane.

Historical note: READY #250

Request: precondition planning: plan region atoms before size-dependent atoms (`I.tok p ?bs.size` fixes ?bs to stale bytes after @memset) or re-unify after updates

<a id="row-13"></a>
### #13 optPayload

Status: **closed**. Requester: one-logic-tactics (Lists.sum).

Historical note: Constructor injection already handles the payload and subsequent load. The remaining side condition `s.cur.isSome = true` now follows by rewriting the Boolean test with the caller's constructor equation and checking reflexivity. SepAuto.Facts covers a precondition fact, both orientations of a caller hypothesis and rejection of an absent payload.

Request: optPayload: after `optPayload_step` the fact `s.p = some x` plus precondition fact `s.p = some p` give `some x = some p`, which is not injected/substituted; a later `ptrProject x (·.add 8)` then finds no provider (facts are about `p`). Workaround: state the step on locals `⟨t, some p⟩`. Request: Option.some injectivity (`some a = some b → a = b`, subst) in fact normalisation

<a id="row-14"></a>
### #14 One fsym entry for other front ends

Status: **closed**. Requester: one-logic-vc.

Note: vc_gen (ZigLean/VC/Extract.lean) called Auto.run until it was retired (L15): memory VCs are now fsym's residuals directly; tests/roadmap/sep-auto/SepAuto/Report.lean checks ordinary/reporting proof and residual identity

Historical note: Auto.run is the shared entry of evalFsym (and was memVc's until vc_gen was retired), including introductions, context preparation, run caches and the orphan-proof check; runReport adds residual attribution to that entry

Request: One fsym entry for other front ends: expose `Zig.Full.Auto.run (g) (user : Array Expr) (extra : Array Syntax) : TacticM (List MVarId)` = what `evalFsym` does after elaborating its args (intros, `reduceProjs` of hyps, `withRunCaches`, `arithSimpCtx`, `walk … 400`); `evalFsym` calls it. `vc_gen` (ZigLean/VC/Extract.lean `memVc`) then calls it instead of re-doing `withRunCaches`/`arithSimpCtx`/`walk` and missing intros/reduceProjs

<a id="row-15"></a>
### #15 Quiet stop

Status: **closed**. Requester: one-logic-vc.

Note: vc_gen and its memVc were retired (L15), and tests/roadmap/vcs/Memory.lean now pins fsym's own reports. fsym.quiet then had no caller outside its test and was removed (L19): a reporting walk emits no human stop message, and tests/roadmap/sep-auto/SepAuto/Report.lean captures the stop messages it checks

Historical note: Auto.runReport returns stop reasons without emitting a report message, and fsym.report emits schema-versioned JSON; a reporting walk emits no human stop message. The fsym.quiet option was removed

Request: Quiet stop: at "no rule for the command" the walk `logInfo`s and returns the `FLogic.T` goal; `vc_gen` detects that goal and refuses with its own error, so the info is duplicated (pinned in tests/roadmap/vcs/Memory.lean). A flag or a returned stop reason

<a id="row-16"></a>
### #16 Keep path conditions

Status: **closed**. Requester: one-logic-vc.

Historical note: Closed as not planned (maintainer decision 2026-11-24, D7): presentation only, no proof waits on it. Behaviour unchanged (checked 2026-11-24): `FTotalTriple emp (if b then (if n = 0 then throw .panic else pure ()) else pure ()) (fun _ => emp)` leaves, after `fsym`, `case inl.inl ⊢ FLogic.total.T emp (throw Error.panic) fun x => emp` with an empty context: `b` and `n` are substituted and their equations dropped, so the residual names its branch only by the case tag. The origin of a residual goal is in the report instead (`set_option fsym.report true`, docs/vcs.md: `reachability`, `panic_not_refuted`, with the command). A presentation wish of the retired one-logic-vc lane with no proof waiting on it; an engine change (keep the substituted equations as hypotheses). Candidate to close as not planned: coordinator's decision.

Request: (nice) Keep path conditions: an `if b` on a `Bool` variable is split and `destruct` substitutes `b`, so a VC under it (reachable panic `⊢ False`) shows no `b = true`

<a id="row-17"></a>
### #17 An undecided side condition φ is split by byCases

Status: **closed**. Requester: one-logic-vc.

Historical note: Closed as not planned (maintainer decision 2026-11-24, D7): presentation only, no proof waits on it. Behaviour unchanged (checked 2026-11-24): a checked `add` of a loaded word and an argument with no bound leaves `case h` with `hc : ¬e.toNat + n.toNat < 2 ^ 64 ⊢ e.toNat + n.toNat < 2 ^ 64` (`walk`'s split on the undecided side condition, `g.byCases φ` in ZigLean/Sep/Full/Auto.lean, then the negative branch's rule premise). The obligation is the right one, with a redundant hypothesis; the positive branch is walked once, so there is one walk. A presentation wish of the retired one-logic-vc lane with no proof waiting on it; an engine change (clear `hc` from the residual, or a mode without the split). Candidate to close as not planned: coordinator's decision.

Request: (nice) An undecided side condition `φ` is split by `byCases`; the negative case leaves `hc : ¬φ ⊢ φ` (equivalent to `⊢ φ`). A mode that leaves `φ` unsplit gives one obligation and one walk

<a id="row-18"></a>
### #18 Binder names

Status: **closed**. Requester: one-logic-vc.

Historical note: closed 2026-11-24, no longer reproduces (the fixing commit was not identified): a command's result has the continuation's binder name in a residual goal and the name is accessible. Regression SepAuto/Walk.lean `result_name`: after `let e ← load …; let e' ← add e n`, the side goal that `fsym` leaves is closed by `exact h e`. The facts of an atom keep the walk's names (`right✝`, `w✝`, `h✝`); the request did not ask for those.

Request: (nice) Binder names: command results are `x✝` in residual goals; use the generated local's name (`i2`, …) of the continuation lambda

<a id="row-19"></a>
### #19 (same shape as 9b, second user) Pair facts from the memory

Status: **closed**. Requester: one-logic-alloc (D2).

Historical note: open

Request: (same shape as 9b, second user) Pair facts from the memory: allocator lane (D2) supplies `MemFacts (X ⋆ Y) φ` (`MemFacts P φ := ∀ m r rF, Holds m r rF → P r → m.FSeq → φ`) in `ZigLean/Sep/Full/Region.lean`: `MemFacts.regions_apart`: two separately owned nonempty `up (regionIn …)` lie at disjoint address ranges (`A+p.off+ | bs | ≤ A'+q.off ∨ …`, same block by separation, different blocks by `Holds.apart`). Needed for the `@memcpy` aliasing check `ptrLe(src+n,dst) or ptrLe(dst+n,src)` in the generated `dupe` and `realloc` wrappers. Engine: `addFacts` also tries ordered pairs of distinct atoms against `@[fsym_facts]` `MemFacts (X ⋆ Y) φ` lemmas, applied via the backend's `pre_mfact` (FTotalTriple/FTriple/CTriple: `EUpd (X⋆Y⋆R) (⟪φ⟫⋆X⋆Y⋆R)` then `eupd`). One mechanism for 9b and 19

<a id="row-20"></a>
### #20 Split a match on a symbolic Except result

Status: **closed**. Requester: alloc-param (lists push).

Historical note: DONE codex/fsym-wp (agent 13: a body's match on a variable as the command is split)

Request: split `match x with | .error _ => … | .ok v => …` on a symbolic `Except` result (after a callee rule; pre has the matching `match x`); today manual `cases x <;> fsym`

<a id="row-20a"></a>
### #20a Atoms equal up to arithmetic

Status: **closed**. Requester: one-logic-alloc (D2).

Note: the handoff numbered two rows #20 (this one in the first table, the Except match in the alloc-param table); this one is 20a

Historical note: READY #250 (allocSentinel + realloc drafts close)

Request: **Atoms equal up to arithmetic** (return/planner matching): a state atom `up (regionIn p A S K a B)` with `B = writeBytes (Array.replicate x.toNat .undef) (1 * ↑n.toNat).toNat (Enc.encode 7#8)` (x opaque, fact `x.toNat = n.toNat + 1`) must match the postcondition's `up (regionIn p A S K a (writeBytes (Array.replicate (n.toNat + 1) .undef) n.toNat (Enc.encode 7#8)))`. Today `unifyAtom` fails and the return is left open. Request: when two atoms have the same head and differ only in subterms, accept them with side goals of the differing first-order arguments (`congr` decomposition down to Nat/Int/BitVec equalities) solved by `arith`; same for a fact goal `t = t'` of a non-arithmetic type. Users: the generated `allocSentinel` wrapper (D2; byte array sized by the checked `n + 1`), `realloc` (copy of `min(old,new)` bytes). Repro: `tests/roadmap/alloc-fba/AllocFba/Wrappers.lean` `allocSentinel_spec` on branch codex/one-logic-alloc-w4 Second shape, same mechanism: a hypothesis `hfit : I.fits (n.toNat + 1) 0` must prove the side goal `I.fits x.toNat 0` (fact `x.toNat = n.toNat + (1#64).toNat`): an assumption up to arithmetic in its arguments

<a id="row-21"></a>
### #21 fsym_arith: disjunctive goals, user Nat functions on constructors, constructor injectivity

Status: **closed**. Requester: one-logic-tactics (dispatch, PR #222).

Historical note: DONE (2026-11-25, lane ledger-quick). All three parts are fixed in the engine (checked 2026-11-24, regressions in SepAuto/Arith.lean: (a) `or_goal`, `or_goal_imp`; (b) `rank_of_ctor`, an untagged user function on a constructor, by the `unfoldUserValue` simproc of `fsym_arith`; (c) `ctor_inj`, `ctor_inj_post`). `attribute [local fsym_arith] rank flatRank` is deleted from DispatchTemplate/Template.lean, and `attribute [local fsym_arith] rank` from TokenizerProof.lean; tests/roadmap/dispatch-templates/check.sh passes without them on the 0.16.0 and 0.17.1 exports (all four `Dispatch-loop regressions` fixture units green on arc). The measure `B * data + rank` of `loop_dispatch` stays: it is the rule's statement, not glue.

Request: fsym_arith: (a) disjunctive goals are not proved (`n < n ∨ 1 < 2`, `m ≤ n → m < n ∨ m = n ∧ 1 < 2`): `omega` handles them, the pipeline does not; (b) a user Nat function on a constructor (`rank Phase.count`, a `match` on a constructor) is not evaluated unless tagged `attribute [local fsym_arith] rank`; (c) `machExit.ret acc = machExit.ret N` with `acc = N` in context is not closed (constructor injectivity in the return entailment; same family as #13). Workarounds in PR #222: `loop_dispatch` takes the measure `B * data + rank` (no Prod.Lex disjunction), local fsym_arith tags, unfold the invariant before `cases`

Deletion plan: delete `attribute [local fsym_arith] rank` from TokenizerProof.lean, run tests/roadmap/dispatch-templates/check.sh (Zig 0.16.0 compiler pair) and close the row.

<a id="row-21a"></a>
### #21a a pure generated helper with literal args (mem_Alignment_fromByteUnits 8) is unfolded and sticks at enumOf...

Status: **closed**. Requester: alloc-param (lists destroy).

Note: the handoff numbered two rows #21 (fsym_arith in the first table, this one in the alloc-param table); this one is 21a

Historical note: DONE claude/fsym-casts (2026-11-25, maintainer decision: general normalization): `fsym_norm` evaluates `Zig.intCast` (to `pure` of the value, or its `throw` when out of range), `Zig.ctz`/`clz`/`popcount`/`trunc` and `Zig.val` of word literals to literal widths (AutoRules.lean `reduceLitIntCast`, `reduceLitWordCore`; the value computed, the equation decided on the literal); the manual `fromByteUnits_1/4/8` evaluations are deleted from SentinelSpec.lean, Append.lean and AllocNode.lean (where `destroy_grant` moved from Alloc.lean). Before: reproduced 2026-11-24: `destroy_grant` (Proofs/Lists/Alloc.lean) without `simp only [fromByteUnits_8]` stops at `ConcM.liftMem (StateT.lift (enumOf (mem_Alignment.ofInt? (val false x))))` with `x : BitVec 6` and the fact `x.toNat = (BitVec.ofInt 6 (val false 3#7)).toNat`: the helper is unfolded, its `Zig.intCast false false 6 (Zig.ctz 7 8)` becomes an opaque result with an equation between `toNat`s of closed words, and `enumOf` of it does not evaluate. The second half of the request is fixed: a caller's rule about `StateT.lift (f 8)` applies (probe: `fsym [h]` with `h : FTotalTriple P (StateT.lift (f 8)) …` walks `do let r ← StateT.lift (f 8); pure (r + 1)`). Missing, an engine or simproc-set change (needs a decision, not a client lemma): a result whose equation is `x.toNat = <closed word>.toNat` is substituted by the literal (`x = 3#6`), or `fsym_norm` evaluates casts and `ctz` of closed words before the step.

Request: a pure generated helper with literal args (`mem_Alignment_fromByteUnits 8`) is unfolded and sticks at `enumOf (E.ofInt? (val false x))` with x opaque (fact `x.toNat = 3`); either evaluate pure helpers on literals, or use the `x.toNat` fact to reduce `val false x`; also: a user step rule `FTotalTriple P (StateT.lift (f 8)) …` logs "command unified" but is not applied

Deletion plan: delete the manual evaluation of the pure helper on its literal once fsym evaluates pure generated helpers on literals (or uses the x.toNat fact).

<a id="row-22"></a>
### #22 fold the open arm of an indirect call

Status: **closed**. Requester: alloc-param (mixed closure/env dispatch).

Historical note: DONE in alloc-param PR (a) (M10 library part, 2026-10-12; small Auto/AutoConc edits, heads-up for merges): `callIndirect f arms d` takes the last arm `d` (no MonadExceptOf; args α m f arms d, so indirectWalk reads a[2..4]); `callIndirect_fold_ext` registered in foldCtx; `C.callIndirect_pos/_neg` take implicit `d`, `C.callIndirect_nil f d : callIndirect f [] d = d`; `pullIndirect` pulls `g` from `d >>= g` or keeps `throw e`

Request: fold the open arm of an indirect call

<a id="row-23"></a>
### #23 CTriple rule commands over interface tables

Status: **closed**. Requester: alloc-param.

Historical note: DONE in alloc-param PR (a): `reduceProjs` after `unfoldToHead` (tryRule, CTriple branch)

Request: CTriple rule commands over interface tables: `(CVTable.env (env e) fns).alloc ctx ?n ?k ?ra` unfolds to `extCall ((env e).alloc f (ctx, ?n, …))`; isDefEq against `Ext.call0 f ctx 16#64 …` assigned `?n` the WHNF of the literal (`{toFin := Fin.Internal.ofNat …}`), which arith cannot read

<a id="row-23b"></a>
### #23b row 23 for a table WITH closure arms (CVTable.dispatch (tables e) fns)

Status: **closed**. Requester: alloc-param (Mix create/make).

Historical note: DONE on codex/iface-contracts (PR (b)): `expandMapLits` (List.map over a literal expanded, beta-reduced) between two `reduceProjs` in tryRule's CTriple branch. ACCEPTED by the coordinator 2026-10-13 as an engine edit made outside the engine lane: engine lane, review/own it (Auto.lean `expandMapLits`, `unfoldToHead` headBeta first) and fold it into the general rule-matching normalization when convenient

Request: row 23 for a table WITH closure arms (`CVTable.dispatch (tables e) fns`): `Table.callOr`'s arms `t.map fun g => (g.1, g.2 (ctx, ?n, …))` stayed a `List.map`/beta-redex, so isDefEq met `(ctx, ?n, …).2.1 =?= 4#64` and assigned `?n` the literal's WHNF

<a id="row-24"></a>
### #24 raw Nat literal from unification (BitVec.ofNat 6 ?k =?= 3 assigns raw 3)

Status: **closed**. Requester: alloc-param.

Historical note: DONE in alloc-param PR (a): `normNatLits` on P₀i/P₀/Q₀ in tryRule

Request: raw Nat literal from unification (`BitVec.ofNat 6 ?k =?= 3` assigns raw `3`): `2 ^ ?k` in the rule's precondition no longer matched the state's `2 ^ 3` ("no region of the state holds")

<a id="row-25"></a>
### #25 @[fsym] regionStore0/regionLoadWritten0 (Full/Region, alloc-param WIP) broke sep-auto Region.sentinelAt_tot...

Status: **closed**. Requester: alloc-param.

Historical note: attribute removed (ListsSpec: `attribute [local fsym]`); question for M2: prefer the in-place rule when both apply

Request: `@[fsym] regionStore0`/`regionLoadWritten0` (Full/Region, alloc-param WIP) broke sep-auto Region.sentinelAt_total (a carve instead of regionStoreAdd's in-place update)

<a id="row-26"></a>
### #26 Side goal from an equal hypothesis up to projection and proof irrelevance

Status: **closed**. Requester: mig-tests.

Note: agent 3 reported the arith side-goal part handled by PR #250; the workaround is still in the tree

Historical note: closed 2026-11-24, fixed in the engine (a side goal is closed from a hypothesis equal up to reduction, `assumptionEq`, docs/proof-automation.md): the four `<;> exact hd` after `cases u <;> fsym` are deleted from TryPointers/AliasProofs.lean (`writeAlias`, `cleanup` twice, `coldPayload`), which elaborates as tests/roadmap/try-pointers/aliases/check.sh elaborates it (against the committed TryPointers/Gen.lean).

Request: (was the mig-tests "#21" row below the NEXT list; renumbered, the ledger already had #21) Side goal not closed from an equal hypothesis up to structure projection + proof irrelevance: goal `{ names := #["Bad","Other"], unique := TryPointers.cleanup._proof_1, .. }.names.contains e = true` (domain literal of generated code), hypothesis `Option.all domain.names.contains (errTagOf (.error e)) = true` (or `domain.names.contains e = true` with the test's own `domain` abbrev: other aux proofs). fsym leaves it; `exact h` closes it (defeq). Request: reduce `{..}.field` projections of structure instances in fsym_arith/side goals, and try `assumption` up to defeq (default transparency, proof irrelevance) — same family as #4. Workaround: `cases u <;> fsym <;> exact hd` (tests/roadmap/try-pointers/TryPointers/AliasProofs.lean)

<a id="row-27"></a>
### #27 Planning a user rule whose precondition holds an if-guarded grant (I.owned 0 s.ptr bs = if bs.size = 0 then...

Status: **open**. Requester: one-logic-alloc.

Progress: open, obstruction changed (checked 2026-11-24): `realloc_spec` as `fsym [fun ra => reallocAdvanced_spec ctx vtp I φ s n ra bs hlen hfit hA hM hF]` now fails with `AllocFba/Wrappers.lean:155:2: unknown free variable _fvar.…` (an elaboration error of the whole `fsym` call, no residual goal): the caller's rule term is a `fun` over hypotheses that the walk replaces (the opened state's `s.ptr.block = some b`, substitutions), and the term keeps a free variable of the old context; `refreshUser` does not map a term with a binder through this replacement. The planning failure of the request (the `if`-guarded grant against the opened state) is behind it and not re-checked. Engine fix in `refreshUser` (same family as the closed #current-thread-subst).

Request: Planning a user rule whose precondition holds an `if`-guarded grant (`I.owned 0 s.ptr bs` = `if bs.size = 0 then emp else I.granted …`) against the same, already-normalized state: "state if: split on bs.size = 0", then "entailment: the state has no atom for `bshare ?b q (s.ptr.off.toNat + bs.size) I.tag`" → "no plan for its precondition" (the `pshare`'s block `?b` is not fixed by the fact `s.ptr.block = some b` of the opened state). Repro: `fsym [fun ra => reallocAdvanced_spec ctx vtp I s n ra bs hlen hfit hA hM hF]` on `mem_Allocator_reallocAdvanced… >>= pure` with pre `I.own ⋆ (I.owned 0 s.ptr bs ⋆ vtR …)` (tests/roadmap/alloc-fba Wrappers, branch codex/one-logic-alloc-w10). Workaround: realloc_spec walks the inlined reallocAdvanced with the same rules (no composition)

Workaround sites: `tests/roadmap/alloc-fba/AllocFba/Wrappers.lean`

Deletion plan: state realloc_spec through reallocAdvanced_spec once fsym plans an if-guarded grant against the opened state; delete the inlined walk.

<a id="row-28"></a>
### #28 Field access of a generated struct

Status: **closed**. Requester: interface lane.

Historical note: open

Request: **Field access of a generated struct.** `std.ArrayListUnmanaged(u32)` code (Proofs/Lists/Open.lean: `array_list_Aligned_u32_null_{addOne,ensureTotalCapacity,ensureTotalCapacityPrecise,addOneAssumeCapacity}`) reads and writes its header both whole (`load array_list_Aligned_u32_null 8 p`, `load Slice 8 p`) and by field (`load (BitVec 64) 8 (p.add 8/16)`, `load debug_SafetyLock 8 (p.add 24)`, `store Ptr 8 p`, `store (BitVec 64) 8 (p.add 8/16)`). Neither representation is walkable: (a) header as one typed value `up (pts p 8 (hdr : array_list_Aligned_u32_null))`: "no rule for the command `load (BitVec 64) 8 (p.add 8)`" (`FTotalTriple.field_load` exists but needs the field value `v` and the decode side condition by hand, so it is not `@[fsym]`); (b) header as field atoms (`pts p 8 (s : Slice) ⋆ pts (p.add 16) 8 cap ⋆ pts (p.add 24) 8 lock`): "no rule for the command `load array_list_Aligned_u32_null 8 p`" (no whole-struct load from adjacent field atoms), and no `@[fsym]` store into a stored slice's `ptr`/`len` (only `load_slice_ptr/len`). Request: one general mechanism for generated structs (any `Enc` instance built by the translator from fields): field loads/stores on `pts q a s` with the value `s.f` / `{ s with f := w }` (needs per-field decode facts: translator-emitted lemmas or a generic theorem over the generated `Enc` shape), or folding/unfolding a struct atom into its field atoms on demand. Repro: ~/.cache/air2lean/scratch-iface/lt/A1.lean (a) and A2.lean (b) on branch codex/lists-alloc-contract. Blocks: Proofs/Lists/Append (append for every allocator), hence Container/container-contracts/tutorials/generic-containers

<a id="row-29"></a>
### #29 a user rule term with an explicit argument that fsym later generalizes fails

Status: **closed**. Requester: interface lane.

Historical note: READY-PENDING codex/fsym-perf d65219fbd (refreshUser)

Request: (minor) a user rule term with an explicit argument that fsym later generalizes fails: `fsym [destroy_fields ctx vtp fns I e p z q h]` logs "command unified" then "unknown free variable `_fvar…`" (q is replaced by the loaded value). Workaround: leave the argument to unification (`destroy_fields … (h := h)`). Same family as the stale-local note under 9f

<a id="row-30"></a>
### #30 Views of owned bytes

Status: **closed**. Requester: fold lane.

Historical note: READY-PENDING codex/fsym-views da5df40ec: `@[fsym_view]` registry (unfold at stuck steps, fold back at returns; `regionIn_view`/`regionIn_fold` registered; per-view rule deletion left to the fold lane)

Request: **Views of owned bytes.** `up (region q a bs)`, `up (regionIn …)`, `up (pts q a v)`, `up (ptsR …)`, `up (arr p vs)` are labels and facts over `up (bytesAt q A S K bs)`, but fsym treats each as its own atom, so every view needs its own `@[fsym]` byte rules (Region regionStore/Add/LoadWritten*, Typed region_store/0, Try region_loadBytes/storeBytes, AutoPrim storeBytes_region, Ops pts load/store, Dispatch ptsR_load, Arr arr_*). Library side done: all of them are now instances of one lemma `FTotalTriple.up_view`/`up_view'` (Full/Ops) over the Ops rules (`load_bytesAt`, `storeBytes_bytesAt`, …). Request: a registry of view equations (e.g. `@[fsym_view] up V ↔ ∃ i, ⟪F i⟫ ⋆ up (bytesAt …)`): unfold a view atom of the precondition when no rule applies to it, run the Ops rule, and fold back at returns in the planner (the post names the view). Then the per-view @[fsym] rules become thin corollaries only where callers name them, or go

<a id="row-31"></a>
### #31 G1: typed load from a region whose bytes are a value's encoding

Status: **closed**. Requester: arena (deinit/reset, countListCapacity).

Historical note: READY-PENDING codex/fsym-views (load_reads for every load, `ReadsAt.regionInEnc`)

Request: **G1: typed load from a region whose bytes are a value's encoding.** `load (Option Ptr) 8 (N.add 16)` with `up (regionIn (N.add 16) A S K 8 (Enc.encode nxt))` in the state: "no rule". The region rules want `writeBytes bs o (Enc.encode v)`; `FTotalTriple.load_reads` (+ `ReadsAt.regionInAll`, `Enc.decode (encode v) = pure v`) would do it but is only tried for struct loads (`RunCaches.structs`). Either try `load_reads` for every load whose precondition has a `ReadsAt` provider, or an `@[fsym]` `regionLoadEnc` (scratch: from `regionLoadWritten0` + `writeBytes bs 0 bs = bs`).

<a id="row-32"></a>
### #32 G2: atomic words as plain bytes in a planned region

Status: **closed**. Requester: arena.

Historical note: READY-PENDING codex/fsym-views (`apts_view`/`aptsE_view`, joinOnce relabel, size from the token) — repro D2 closes with `fsym [CAllocSpec.free h, toInt_step, cown_refund]`

Request: **G2: atomic words as plain bytes in a planned region.** The child's `free` takes `I.granted N 3 φ bs` = `up (regionIn N ?A ?S ?K 8 ?bs) ⋆ tok ⋆ pshare ⋆ pclaim`; the node holds `apts N sz ⋆ apts (N.add 8) ei ⋆ up (regionIn (N.add 16) A S K 8 …) ⋆ up (regionIn (N.add 24) A S K 1 buf)`. Planner: "no region of the state holds up (regionIn N …)". Needed: view `apts p v`/`aptsE p v` ⊢ `∃ A S K bs, ⟪(A + p.off) % 8 = 0 ∧ bs.size = 8 ∧ intOfBytes 64 bs = pure v⟫ ⋆ up (regionIn p A S K 8 bs)` (one-way: `up` does not assert the tag; `abytesAt_bytesAt`), then the labels from the adjacent region (`facts_regions_labels`-like MemFacts for apts × region: same block ⇒ same A, K.norm; `EUpd.relabel` for S/K) and the join (`up_region_join`). Instance of #30 (view registry) with a one-way view, or a `@[fsym_plan]` law. Same need in reset's retaining modes (kept node's header).

<a id="row-33"></a>
### #33 G3: update over two atoms of one head with unknown fractions

Status: **closed**. Requester: arena (deinit; reset's child alloc pays half the reservoir).

Historical note: READY-PENDING codex/fsym-views (preassign: one Q atom per state atom)

Request: **G3: update over two atoms of one head with unknown fractions.** At the loop body's return the state has `CI.fee φ ⋆ CI.fee φc` (refund + reservoir, facts `0 < φ`, `0 < φc` in context) and Q wants `∃ χ, ⟪0 < χ⟫ ⋆ CI.fee χ`. User update `cown_refund : EUpd ((⟪0<u⟫ ⋆ CI.fee u) ⋆ (⟪0<v⟫ ⋆ CI.fee v)) (∃ χ, ⟪0<χ⟫ ⋆ CI.fee χ)` (`fsym [cown_refund]`): "the state has no atom for CI.fee φ … update cown_refund: no plan for its precondition" (both `?u`, `?v` seem to go to the same atom). Same with explicit hypotheses `0 < u`, `0 < v`.

<a id="row-34"></a>
### #34 (perf) normPre's refine C.ex_sep _ fun x => ?_ / C.lift_sep whnf's the whole program

Status: **closed**. Requester: interface lane (Proofs/Lists/Append `ensureTotalCapacityPrecise`).

Historical note: READY-PENDING codex/fsym-perf d65219fbd (normPre by mkAppM; exCont)

Request: **(perf) `normPre`'s `refine C.ex_sep _ fun x => ?_` / `C.lift_sep` whnf's the whole program.** After `casesWalk` splits a result `x : Option Slice` (the post of a callee rule mentions `x`; program `if x.isSome = true then …`), the `none` goal's program starts with `if none.isSome = true then … else …`. Each `refine` in `normPre` (elabAppArgs of `Auto.C.ex_sep`/`lift_sep`, `Tgt` as `_`) whnf's the expected type `CTriple P prog Q` → `FTriple … (soloRun n prog)` → `match` on the program and evaluates it symbolically (`none.isSome` decides, then the callee bodies down to `math_mul`'s `BitVec.umulOverflow` by `Nat.rec`): ~24 s per `refine`, 8 of them (the opened grant's `A S K q` and facts) = 6M heartbeats in one `pre` step (`trace.profiler`: `Non-easy whnf: match … Sched.soloTree … if none.isSome`). Fix: build `ex_sep`/`lift_sep` with `mkAppOptM` (no elaboration against the expected type), or simplify the program (`simpProg`) before `normPre` after a split. Repro: `fsym-engine-scratch/lists-append/R34_precise.lean` (`precise_spec`, 200 s with 30M heartbeats; the `fsym` total is 6.0M of which 5.97M is this step).

<a id="row-35"></a>
### #35 Except match inside StateT.run (as 20)

Status: **closed**. Requester: interface lane (Append).

Historical note: DONE codex/fsym-wp (as #20)

Request: (#20 again) `match x with | .error | .ok` on a symbolic `Except` inside `StateT.run (match x with …) default` (a generated body after a callee rule, `alignedAlloc` in `ensureTotalCapacityPrecise`): "no rule for the command `StateT.run (match x with …)`"; workaround `all_goals (cases x <;> fsym [..])`.

<a id="row-36"></a>
### #36 Postcondition if whose condition names an existential of the postcondition

Status: **closed**. Requester: interface lane (Append).

Historical note: READY-PENDING codex/fsym-perf d65219fbd (branch by branch, imp_ite_pos/neg; ordering gap = #44)

Request: **Postcondition `if` whose condition names an existential of the postcondition.** `closeEntail` decides an assertion-level `ite` of the state (`decideIte`) and splits an undecided `ite` of the postcondition only when its condition has no mvars (`!c.hasExprMVar`). `Lists.Append.alist` = `∃ ptr len cap bs, ⟪…bs.size = 4*cap…⟫ ⋆ hdr ⋆ buf I ptr bs` with `buf := if bs.size = 0 then addrKnown ptr else I.granted ptr 2 bs`: at a return the condition `?bs.size = 0` names the existential, so the goal `EUpd (… regionIn ptr' … bs' …) (… appended … (alist …))` is left (no instantiation of `?bs` before deciding). Needed: decide the `ite` after the existential is instantiated by the atom match (match the `else`/`then` branch's atoms, then prove the condition or its negation by arith), or split the state atoms first. Workaround (in Proofs/Lists/Append.lean): `append_pos`/`append_zero` end in `alistG` (no `if`), `append_spec` joins them by `alist_of_G` and a manual case split on `bs.size = 0`.

<a id="row-37"></a>
### #37 CTriple.loop's step post if again r.1 then inv r.2 else post r is not decided

Status: **closed**. Requester: arena.

Historical note: DONE codex/fsym-wp (evalUserCtor; arena loop19_step without Post19 verified)

Request: **`CTriple.loop`'s step post `if again r.1 then inv r.2 else post r` is not decided** when `r.1` is a constructor (`again19 (.rep19, s).fst = true`): the generated `again` is a def by `match` (not reducible), `decideIte` → `arith` fails (closed-term `decide` only without fvars; `isDefEq` reducible). Needed: evaluate such a condition (whnfD/`Meta.reduce` of a match on a constructor to `true`/`false`). Workaround: a step post `Post19 : exit × locals → FAssn` by `match`, converted by `rcases r; cases e <;> exact hr`.

<a id="row-38"></a>
### #38 A precondition ⟪False⟫ from a match that reduces after a case split leaves the goal open

Status: **closed**. Requester: arena.

Historical note: DONE on codex/fsym-wp a2b453ecb (walk: a fact `False` after normPre closes the step; sep-auto Walk false_pre). Arena: drop `all_goals contradiction` after it lands

Request: **A precondition `⟪False⟫` from a match that reduces after a case split leaves the goal open** (`Chain CI true [] (some p)`): goals with `h : False` in context are returned. Workaround `all_goals contradiction`.

<a id="row-39"></a>
### #39 substCtor on a projection of a result

Status: **closed**. Requester: arena.

Historical note: DONE codex/fsym-wp (etaProj, pairs)

Request: **`substCtor` on a projection of a result**: a callee rule's post `⟪r.1 = .br18 ∧ …⟫` leaves `match p.fst with` unreduced. Workaround: posts `⟪r = (.br18, s)⟫` / `∃ s', ⟪r = (.br8, s')⟫` (equation of the variable).

<a id="row-40"></a>
### #40 A match on a generated function of a constructor

Status: **closed**. Requester: arena.

Historical note: DONE codex/fsym-wp (evalUserCtor; verified on arena)

Request: **A `match` on a generated function of a constructor** (`match heap_ArenaAllocator_ResetMode.tag .free_all with …`): "no rule". Workaround `fsym [heap_ArenaAllocator_ResetMode.tag.eq_def]`.

<a id="row-41"></a>
### #41 No rule for Zig.vindex

Status: **closed**. Requester: arena.

Historical note: DONE on codex/fsym-wp a2b453ecb (`@[fsym] Zig.Full.Auto.vindex_step`, framed over any P; sep-auto Walk vindex_item). Arena: delete Core's vindex_step and the `fsym [.., vindex_step]` mention after it lands (name clash only if both are opened)

Request: **No rule for `Zig.vindex`** (vector item). Workaround `vindex_step` in alloc-arena Core (belongs in AutoPrim: `vindex a i` with `i.toNat < n` returns `a[i.toNat]`).

<a id="row-42"></a>
### #42 store 8 (ctx.add 16) (s : heap_ArenaAllocator_State) misfires next to a region at ctx with a size fact

Status: **closed**. Requester: arena.

Historical note: DONE codex/fsym-wp (refutedSide; reset without reset_heads verified)

Request: **`store 8 (ctx.add 16) (s : heap_ArenaAllocator_State)` misfires next to a region at `ctx` with a size fact** (`up (regionIn ctx … 8 CI.bytes)`, `CI.bytes.size = 16` by `fsym_arith`; the words at +16/+24 are `aptsE`): `regionStoreAdd` (a store outside the region) is taken, `fsym` then **splits on its class side condition `LawfulEnc heap_ArenaAllocator_State`** and fails / times out at `whnf`. Without the size fact (sep-auto Parts `reset_state`) or without the region it works. Needed: never split on an instance side goal; reject a region rule whose extent side goal is false. Workaround: rule `reset_heads` proved by `fsym` over the two words only.

<a id="row-43"></a>
### #43 fsym_entail does not unfold the state's definitions

Status: **closed**. Requester: arena.

Historical note: DONE codex/fsym-wp (updHeads, fsym_entail unfoldLeaves; reset without local fsym_atom verified)

Request: **`fsym_entail` does not unfold the state's definitions** (`CI.cown` in P vs its unfolded atoms in Q: "no atom for CI.own"); and Q's `own CI γ (e+1) ctx` (∃ `w : OV`, atoms over projections `w.Ac …`) is unfolded instead of closed by the caller's update `own_empty` ("no region holds regionIn ctx (OV.Ac ?w) …"). Workarounds: `own_empty` by hand; `attribute [local fsym_atom] own`.

<a id="row-44"></a>
### #44 #36's if decided before the atoms that fix the existential

Status: **closed**. Requester: iface.

Historical note: DONE codex/fsym-wp (repro-alist-if green)

Request: **#36's `if` on an existential is decided before the atoms that determine the existential.** Q = `alist I p (xs ++ [v])` = `∃ ptr len cap, ⟪…⟫ ⋆ (up (pts p 8 (hdrVal ptr len cap)) ⋆ (if cap.toNat = 0 then addrKnown ptr else ∃ bs, … ⋆ I.granted ptr 2 bs))`; the state holds `up (pts p 8 {…, capacity := addSat false c g})`. The planner assigns `?cap` to the *old* capacity (a fact of the context) while deciding the `if`, then fails: "no atom for `up (pts p 8 (hdrVal ?ptr ?len c))`". Needed: plan the atoms that bind an `if`'s existentials (here `pts`) before deciding the `if`.

<a id="row-45"></a>
### #45 An existential fixed only by a size fact is not assigned

Status: **closed**. Requester: iface.

Historical note: not needed (#44)

Request: **An existential fixed only by a size fact is not assigned** (`buf` keyed by `bs`: Q `∃ bs, ⟪bs.size = 4 * cap.toNat⟫ ⋆ (if bs.size = 0 then addrKnown ptr else …)` with `cap.toNat = 0`): "undetermined witness". Needed: assign `#[]` for `bs.size = 0` (or report it so a caller update can). Avoided by #44's representation once #44 is fixed.

<a id="row-46"></a>
### #46 Heartbeats (gate assurance/heartbeat-budgets.json, measured with fsym-perf)

Status: **closed**. Requester: iface.

Historical note: DONE codex/fsym-wp (append_pos 855k → 49k, precise_pos 175k → 39k)

Request: **Heartbeats (gate `assurance/perf-budgets.json` section `heartbeats`, measured with fsym-perf):** `append_pos` 861k, `append_zero` 794k, `precise_pos` 284k (default budget 200k); every other list proof fits the default. `append_*` are dominated by the `precise_*` callee rule application and the `cases x <;> fsym` re-walks of #20/#35.

<a id="row-47"></a>
### #47 (was agent 9's "#37", a number collision with the arena row #37) solveBlock of a pointer value

Status: **closed**. Requester: engine / CSL.

Historical note: READY-PENDING codex/fsym-perf d65219fbd

Request: (was agent 9's "#37", a number collision with the arena row #37) `solveBlock` of a pointer value: `(⟨some b, o⟩ : Ptr).block = some ?b` (also through `Ptr.add`) by evaluation; lets CSL delete `ThreadLocal.mremapShrink_at` (Full/Mmap.lean)

<a id="row-48"></a>
### #48 fsym_entail: bytes → region

Status: **closed**. Requester: lists (witness).

Historical note: DONE codex/fsym-wp (viewAtoms + stateFacts in fsym_entail; bytesAt bound lemma is the witness lane's)

Request: **`fsym_entail`: bytes → region.** Plan `up (regionIn …)` from `up (bytesAt …)` (a view: register `@[fsym_view]` bytes→region and let the planner use it, #30 registry). Repro: codex/lists-fba-witness tests/roadmap/lists-fba/ListsFba/Witness.lean (hand library steps)

<a id="row-49"></a>
### #49 fsym_entail: extent lending off the authority

Status: **closed**. Requester: lists (witness).

Historical note: DONE codex/fsym-wp

Request: **`fsym_entail`: extent lending off the authority** (a share/extent lent from `bauth`-like authority in an entailment, not only at rule preconditions); same repro

<a id="row-50"></a>
### #50 fsym_entail: p.add 0

Status: **closed**. Requester: lists (witness).

Historical note: DONE codex/fsym-wp (by unification)

Request: **`fsym_entail`: `p.add 0`** not normalized to `p` in atoms/planning; same repro

<a id="row-51"></a>
### #51 WP: rules about CM steps vs the normal form

Status: **closed**. Requester: engine (Counter).

Historical note: open

Request: **WP: rules about CM steps vs the normal form.** fsym_norm (AutoConc CNorm.run_callC/MC/RC/liftR, `liftM` unfold + StateT.run_lift) turns `(callMC x).run s`/`(liftM x).run s` into `ConcM.liftMem x >>= fun a => pure (a, s)` before the WP walk sees it, so rules stated on CM steps (Lemmas WP.callC/callRC/callMC_*/liftM, AutoWP WP.liftM_fowned(T)/callMC_fowned(T), client wp_io/wp_cnt) never apply. Erasing the step lemmas in wpCtx did not keep `liftM` (reducible: run_lift/run_monadLift still match; tried, reverted). Decide ONE form: (a) state WP rules on `ConcM.liftMem x` (library: WP.liftMem_fowned/_liftR/_pure exist; delete the CM-form duplicates in AutoWP; clients restate), or (b) an adapter applying a CM-step rule to its normal form (needs WP bind/pure inversion lemmas, not in Conc/Logic). Recommend (a).

<a id="row-51b"></a>
### #51b Status of the WIP after the Counter run

Status: **closed**. Requester: engine.

Note: status line of the Counter run, kept for the record

Historical note: —

Request: (status of the WIP after the Counter run) gate w3 GREEN on 091c8b898 (full, 4 suites, others, thread-locals, spawn-failure); then a2b453ecb (+#38, #41, Walk tests; sep-auto green; full gate not re-run)

<a id="row-52"></a>
### #52 WP: ghost choices in protocol rules

Status: **closed**. Requester: engine (Counter).

Note: by design: the client supplies the ghost transition; note only

Historical note: note

Request: **WP: ghost choices in protocol rules.** `wp_cnt`'s `p₁` (the thread's next place) and its `hR`/`hsh` (counter value at p₁) are not fixed by unification; the caller passes `wp_cnt (p₁ := …)` with `hR`/`hsh` lemma terms. By design (the client supplies the ghost transition); note only

<a id="row-53"></a>
### #53 (perf) arith proves a conjunction hypothesis of an update by one omega over every fact

Status: **closed**. Requester: arena.

Historical note: DONE codex/fsym-wp (1.07M → 245k)

Request: **(perf) `arith` proves a conjunction hypothesis of an update by one `omega` over every fact.** Arena `free_ct` (`fsym [toInt_step, free_other_upd, free_last_upd]`, codex/arena-reset after merging arena-free-fsym): the updates' `hv : FV.Facts ctx s` (a conjunction whose parts are facts in context: `w.Facts`, block equations, `M i = some …`) costs 344k + 78k heartbeats of `omegaT`, with ~15 pairwise disjointness disjunctions of the node's atoms (`bs.size = 0 ∨ … ∨ …`) in the fact set; `x = BitVec.ofNat 64 (w.ei - s.len.toNat)` another 208k. Total ~1.07M (default budget 200k; the same on a830e4ee5 with the current library: was 62k when measured on fsym-resize). Needed: close each conjunct by assumption / `fsym_facts` before `omega`, and give `omega` only the facts whose atoms the goal mentions (disjunctions of unrelated atoms out). Workaround: `set_option maxHeartbeats 2000000 in` on `free_ct` (Core, named). Repro: scratch arena-reset5/Free1.lean (`trace.fsym.prof`).

<a id="row-54"></a>
### #54 unifyKeyed compares proof arguments by their head

Status: **closed**. Requester: arena.

Historical note: DONE codex/fsym-wp (regression Walk loop_rule; arena count_spec verified)

Request: **`unifyKeyed` compares proof arguments by their head.** A sequential rule about a loop (`(Zig.loop body again).run s`, `FTotalTriple`) never unifies with the same loop inside a generated function: `Zig.loop`'s `[MonoBind m]` argument is a proof, `heap_…_countListCapacity._proof_1` in the code and the statement's own instance proof in the rule; different heads, not a value type → `unifyKeyed` returns false (the `CTriple` path uses `isDefEq`, so `deinit`'s `loop9_ct` works). Also: a `have`-introduced local named in `fsym [..]` is an "unknown identifier" (theorem binders work). Needed: treat `Prop`-typed arguments as equal (proof irrelevance) in `unifyKeyed`. Workaround: `count_loop` is generic over the loop's instance (`[hm : MonoBind …]`, `@Zig.loop _ _ _ hm _ …`) and passed as `@count_loop CI free`, so the instance is a rule argument (alloc-arena spec files, named). Repro: scratch arena-reset5/Count2.lean history (count_run with `count_loop CI true`).

<a id="row-55"></a>
### #55 Planning and facts whnf-evaluate concrete byte arrays

Status: **closed**. Requester: arena (codex/arena-reset).

Note: a synthetic repro does not reproduce; needs the arena case

Historical note: closed 2026-11-24, not reproducible and no site left: the arena's `reset` is merged without the `cb` variable or the `generalize hbs` (no such step in tests/roadmap/alloc-arena), pair facts no longer evaluate the bytes (Auto.lean: the struct's bytes stay behind their `abbrev`), regression SepAuto/Facts.lean `second_field_bytes_fact`. Earlier note: a synthetic repro does NOT reproduce (agent 14 /tmp/fsym-eng/f14/E55.lean: store/load next to a region over `Enc.encode (some q)`, 10 s). Needs the arena's own case: scratch arena-reset6/L78.lean loop78_step without the `generalize hbs` (needs that file's Reset defs, not on arena-reset)

Request: **Planning and facts whnf-evaluate concrete byte arrays**: a region over `Enc.encode (some p)` or over a user definition of bytes (`Child.bytes = Enc.fields 16 [...]`) next to other regions: `whnf` timeout (4M heartbeats; `Enc.encode`/`Array.map` unfolded ~4M times) in the pair facts/joins. Needed: keep byte arrays opaque (sizes by `LawfulEnc.size_encode`/`fsym_arith` lemmas, never by evaluation). Workaround (arena `reset`, arena-reset-6, scratch arena-reset6/L78.lean): the struct's child bytes are a variable `cb` with `Enc.decode cb = …` and `cb.size = 16` hypotheses (`Cm`), a node's `next` bytes generalized with a decode fact before `fsym`.

<a id="row-56"></a>
### #56 A match on a loop exit variable under StateT.run is not split

Status: **closed**. Requester: arena.

Historical note: DONE by #20/#35 (fsym-wp); regression sep-auto Conc exit_match on codex/fsym-rows e7538f52a. NOTE: the loop rule must be stated at the generated monad (`CM`/`MM`), not `StateT σ MemM` (#4)

Request: **A `match` on a loop exit variable under `StateT.run` is not split**: a `CTriple` loop rule with post `∃ e s', ⟪r = (e, s')⟫ ⋆ P (e, s')` leaves `StateT.run (match e with …) s'` and "no rule" (`casesWalk` fires only when the command itself is a matcher). Needed: split a matcher under `StateT.run`. Workaround: one rule per head value with a constructor exit (`loop78_some`: `⟪r = (.br77 N, s')⟫`, `loop78_none`: `⟪r = (.br68, s')⟫`), the head split before `fsym`.

<a id="row-57"></a>
### #57 Rule order for a store into an owned atomic word

Status: **closed**. Requester: arena.

Note: not reproduced on fsym-wp; stays open until the arena lane confirms the workaround is gone

Historical note: closed 2026-11-24: no proof passes `@FTotalTriple.aptsE_store` / `wpts_store` to `fsym` any more (the arena lane dropped it), regressions SepAuto/AtomicPlain.lean `store_beside_aptsE`, `store_beside_wpts`, `store_beside_packed`, `store_beside_bytes`. Earlier note: NOT REPRODUCED on fsym-wp (agent 14 /tmp/fsym-eng/f14/T57.lean: word after/before regions over `Enc.encode`, plain fsym, <1 s); likely fixed by #42 refutedSide. Arena lane: drop the workaround and report

Request: **Rule order for a store into an owned atomic word**: `regionStoreAdd` is planned before `aptsE_store`/`wpts_store`; its planning joins neighbouring regions (one over `Enc.encode none`) and runs into #55's timeout. Needed: try the word rules of an atom that owns the target first (or #55). Workaround: `fsym [@FTotalTriple.aptsE_store, @FTotalTriple.wpts_store, …]`.

<a id="row-58"></a>
### #58 fsym_entail panics

Status: **closed**. Requester: arena.

Historical note: open

Request: **`fsym_entail` panics** (`PANIC at Lean.Expr.appFn!`, "Unknown constant `_inhabitedExprDummy`") on `EUpd (wpts N … ⋆ wpts (N+8) … ⋆ up (regionIn (N+16) …) ⋆ up (regionIn (N+24) …) ⋆ CI.tok … ⋆ pshare … ⋆ pclaim …) (∃ bs, ⟪bs.size = sz⟫ ⋆ CI.granted N 3 φ bs)`. Repro: scratch arena-reset6/NF.lean history (`node_granted`). Workaround: the same as a `CTriple` rule proved by `fsym [CAllocSpec.free h]` (`node_free`, Core).

<a id="row-59"></a>
### #59 A rule's precondition fact that is an implication

Status: **closed**. Requester: arena.

Historical note: The three loop78_ct proofs now start at any state satisfying Inv78. The six Loop66C0 and Loop66C1 callers discharge the implication at loop entry through fsym, so no start-state adapter is needed. SepAuto.Walk covers the generic implication rule.

Request: **A rule's precondition fact that is an implication** (`⟪s.it = none → x0 = none⟫`) is never planned ("no plan for its precondition"). Workaround: state the rule from the loop's start state (`loop78_ct`, the fact discharged inside).

<a id="row-60"></a>
### #60 (perf) The child's free of a node inside a large state

Status: **closed**. Requester: arena.

Historical note: open

Request: **(perf) The child's `free` of a node inside a large state** costs ~1.1M heartbeats (the planner's entailment and `omega` over ~46 facts with `regions_apart` disjunctions), against ~100k in a small context. Workaround: `node_free` (Core), a rule whose precondition is the node's atoms.

<a id="row-61"></a>
### #61 A rule whose precondition has an if the facts do not decide

Status: **closed**. Requester: arena.

Note: plain case works; the arena case REPRODUCED on codex/arena-reset-retain (2026-10-19): `loop66_c0` with the plain refined `resize` under `FitsUpTo` in place of `resize_shrink`/`resize_grow` walks the dispatch arms inline and stops with "no rule for the command ConcM.liftMem (Os.munmap …)" (scratch arena-retain9/exp/E14.lean). Workaround site: the arena's `reset` (`loop66`, ArenaSpec*.lean) resizes a kept node through `CAllocSpec.resize_shrink`/`resize_grow`.

Historical note: closed by PR #843 (claude/fsym-split): the planner notes the undecided condition of an assertion-level `if` it meets while a frame is to be inferred (`noteSplit`), and when no rule applies (or only one with a refuted side goal) the walk splits the goal on it before inlining the command (Auto.lean `walkCore`, `splitWalk`); a rule argument that only the refuted case mentions (`relBytes … tl` of a growth) takes a default value. Regressions SepAuto/Updates.lean `Split.rule_if`, `Split.rule_if_unused`; `CAllocSpec.resize_shrink`/`resize_grow` deleted for `CAllocSpec.resize_upTo` in the arena's `loop66` proofs.

Request: **A rule whose precondition has an `if` the facts do not decide** (`relBytes s.ptr … n len tl`: `if n < len`) is not applied; `fsym` then walks the `callIndirect` arms inline (into the page allocator's `munmap`) and stops with "no rule". Needed: split on the undecided condition, as for side conditions. Workaround: `resize_shrink`/`resize_grow` (Core), the condition a side goal of each.

Deletion plan: Done (PR #843): `CAllocSpec.resize_shrink`/`resize_grow` deleted; the arena's `loop66` proofs pass `CAllocSpec.resize_upTo`.

<a id="row-62"></a>
### #62 A struct access over several parts in a thread

Status: **closed**. Requester: arena.

Historical note: DONE PR #322 (ownsJoin); the hand lemmas were deleted by PR #350

Request: **A struct access over several parts in a thread** (`CTriple` after S4): the sequential rules `load_reads` / `storeBytes_parts` apply through `FTTotalTriple.ofSeq`, whose `ThreadLocal` side goal needs `OwnsPtr P p n` for the whole struct. `fsym` composes a struct's `ReadsAt` from its parts (Auto.lean) but not its `OwnsPtr`, so the arena struct's 32-byte load (region + two `aptsE`) and the 16-byte store of the list heads fail (`reset(.free_all)` timed out at 2M). Library part DONE on codex/arena-reset: `@[fsym_provider] OwnsPtr.apts`/`OwnsPtr.aptsE` and the plain lemma `OwnsPtr.join` (adjacent ranges), in `Full/AtomicPlain.lean`. WORKAROUND: per spec file `state_load`/`heads_store` (FTTotalTriple.ofSeq (by fsym) (ThreadLocal.load/store (OwnsPtr.join …))), passed to fsym. Engine: compose `OwnsPtr` from the parts as for `ReadsAt` (or `OwnsPtr.join` as a provider with the split at a part's end), then drop the two lemmas.

<a id="row-63"></a>
### #63 planShares' split ignores tags

Status: **closed**. Requester: fba-reset.

Historical note: DONE codex/fsym-share-tags: split keyed by (block, tag); regression sep-auto Walk.tags_apart

Request: **planShares' split ignores tags**: "split, per block" groups state shares by block only, so a block carrying an allocator's untagged share and a grant's tagged share (`some (γ,e)`), both wanted with unknown fractions, counts want=2 against one share and halves the first (q becomes q.half; FBA ledger free/resize/alloc posts fail).

<a id="row-64"></a>
### #64 An update at a return against a state with an undecided if

Status: **closed**. Requester: fba-reset.

Historical note: The state split from PR #843 now handles both resize outcomes in fthread_resize directly. The fixed-buffer proof uses the same two update rules with no manual case split. SepAuto.Updates covers the generic rule.

Request: **An update at a return against a state with an undecided `if`** (FBA `resize`: the spec's `relBytes … n len tl` = `if n < len then region ⋆ claim else emp`): the walk keeps the `if` to the return; `closeEntail` splits it, but `tryUpd` plans the update's P₀ in the unsplit state, so an update that applies in one branch (resize of the last grant: the released region joins the tail) applies in neither. Needed: split the state's undecided `if` before trying the caller's updates (each branch with its own update). WORKAROUND: `by_cases hc : n.toNat < s.len.toNat <;> fsym [...]` in tests/roadmap/alloc-fba/AllocFba/Full.lean `fresize_spec` (codex/fba-reset-ledger).

<a id="row-65"></a>
### #65 An update's Q₀ is compared with library atoms only

Status: **open**. Requester: fba-reset.

Progress: open, reproduction unstable (2026-11-24, scratch probes, not in the tree). With `def Pub64 p : FAssn := fun r => (FAssn.ex fun v => apts p v) r`, `def Fee65 q := apts q 0#64` and the update `pub65 : v.toNat < 10 → EUpd (apts p v ⋆ apts q 0#64) (Pub64 p ⋆ Fee65 q)`, the goal `FTotalTriple (apts q 0#64 ⋆ apts p x) (pure ()) (fun _ => Pub64 p ⋆ apts q 0#64)` under `hx : x.toNat < 5` is left by `fsym [pub65]` as `EUpd (apts q 0#64 ⋆ apts p x) (Pub64 p ⋆ apts q 0#64)`. The same goal with the definitions named `Pub`, `Zero` and the update `pub_zero`, in another file, is closed. The cause of the difference was not found (suspected: an order of heads by name in `tryUpd`); the next step is to find it with `set_option trace` on both.

Request: **An update's Q₀ is compared with library atoms only**: `tryUpd` does not unfold Q₀'s user definitions, so a Q₀ written with a library definition (`allocPost`, `pshare`, `epFee`) does not close against Qv. WORKAROUND (FBA Full.lean): Q₀ written with explicit library atoms (`bshare`, `epTok ⋆ ⟪0 < φ⟫`, explicit tuples).

Workaround sites: `tests/roadmap/alloc-fba/AllocFba/Full.lean`

Deletion plan: restate Q0 with the library definitions (`allocPost`, `pshare`, `epFee`) once tryUpd unfolds Q0's user definitions; delete the explicit-atom form.

<a id="row-66"></a>
### #66 The planner cannot produce an empty region

Status: **open**. Requester: fba-reset.

Progress: open, reproduced minimally 2026-11-24 (SepAuto/LedgerOpen.lean, row 66), two goals: (1) from `regionIn p A S K 1 bs`, the post `(∃ pad, ⟪pad.size = 0⟫ ⋆ regionIn p A S K 1 pad) ⋆ regionIn p A S K 1 bs` is left as one `EUpd` (no empty region is made); (2) a carve at the start to a larger alignment that the start has (`8 ∣ p.off.toNat`, `8 ∣ A`): `regionIn p A S K 8 (bs.extract 0 k) ⋆ ∃ t, ⟪t.size = bs.size - k⟫ ⋆ regionIn (p.add k) A S K 1 t` is left as one `EUpd`. Planner work in the region provider (an empty-region producer, and a carve that raises the alignment from divisibility facts).

Request: **The planner cannot produce an empty region** (a padding of size 0) nor carve a region at its exact start with a different alignment (`2^k ∣ 1`). WORKAROUND (FBA `alloc_upd`): the update takes the whole tail and outputs the grant region and the new tail.

Workaround sites: `tests/roadmap/alloc-fba/AllocFba/Full.lean`

Deletion plan: split `alloc_upd` back into carve and grant once the planner produces an empty region and carves at an exact start with a different alignment.

<a id="row-enum-literal-unify"></a>
### #enum-literal-unify A rule's named enum literal does not unify with the same value in constructor form

Status: **closed**. Requester: m02-fba-older (PR1083, alloc-fba over Zig 0.14.1).

Historical note: closed 2026-12-17 (lane m02-older2): `unifyKeyed` compares two ground arguments of different heads by `isDefEq` when their type is a value type (`isValueType`, ZigLean/Sep/Full/Auto.lean: `BitVec`, `Nat`, `Int`, an enumeration, a structure whose fields are values or proofs, not through itself), in place of the fixed list `BitVec`/`Nat`/`Int`/`Bool`; ground only, so no pattern is matched by unfolding. Chosen over emitting the literal definitions `@[reducible]`, which covers only a value named by a generated literal: a value of the same type through another definition (`Align.ofLog2 0#6` against `Align.«1»`, both irreducible heads) still fails, and it changes every Gen file of every version. Regression tests/roadmap/sep-auto/SepAuto/Unify.lean (`literal_rule_ctor_call`, `ctor_rule_literal_call`, `literal_rule_defined_call`, another value rejected, `isValueType` on value and non-value types). alloc-fba's 0.14.1 check tree builds and audits Wrappers and Client; the `⟨0#6⟩` restatements of `hA` in `reallocAdvanced_spec` and `realloc_spec` are deleted. Found 2026-12-17 (PR #1083): 0.14.1's std computes the vtable call's alignment at run time (`Alignment.fromByteUnits(1)`, which `fsym` evaluates to `{ bits := 0#6 }`), the caller's rule `hA` is stated at the generated literal `mem_Alignment.«1»` (a plain definition), and `unifyKeyed` fell back to `isDefEq` only for `BitVec`, `Nat`, `Int` and `Bool`, so 0.14.1's `alloc_spec`, `alignedAlloc_spec`, `create_spec`, `dupe_spec` and `allocSentinel_spec` stopped at `ptrAddr ctx` (`fsym: no rule for the command`).

Request: **Unify a ground value with a named literal of the same value.** In `unifyKeyed`, two ground arguments of a value type (a structure, enum or packed type whose fields are values) with different heads are compared by unfolding the generated literal definition (or by `isDefEq` at default transparency, ground only, as for `BitVec`); alternatively the translator emits the literal definitions `@[reducible]`. Either way a rule stated at `mem_Alignment.«1»` applies to a call at `{ bits := 0#6 }` and back.

<a id="row-67"></a>
### #67 updHeads keeps a user head folded only at Qv's top level

Status: **open**. Requester: fba-reset.

Progress: open, no discriminating repro yet (2026-11-24, scratch probes): with `Pub64` as in row 65 and `pub67 : v.toNat < 10 → EUpd (apts p v) (Pub64 p)`, the nested goal (post `Own67 p q`, `def Own67 p q := apts q 0#64 ⋆ Body67 p`, `def Body67 p := Pub64 p ⋆ emp`) is left as `EUpd (apts q 0#64 ⋆ apts p x) (Own67 p q)`, but so is the control with the head at the top level (post `apts q 0#64 ⋆ Pub64 p`): a one-atom update beside a framed atom is not applied in this form at all, so the probe does not isolate the nesting. FBA's `fown` is still written out (AllocFba/Full.lean). Next step: a control that passes (the shape of FBA's own update), then nest it.

Request: **`updHeads` keeps a user head folded only at Qv's top level**: a head nested under another definition (`fbody`) is unfolded. WORKAROUND: FBA `fown` written out (no `fbody`).

Workaround sites: `tests/roadmap/alloc-fba/AllocFba/Full.lean`

Deletion plan: write `fown` with `fbody` once updHeads keeps a nested user head folded.

<a id="row-68"></a>
### #68 WP walk: a side goal whose unknown is fixed by a LATER conjunct is not re-solved

Status: **closed**. Requester: L9.

Historical note: The WP solver retries conjuncts that share a witness if the first order leaves goals. Both `workPost` definitions now put the equality first. The two mutex modules build and `SepAuto.WP.and_witness` covers the symbolic case.

Request: **WP walk: a side goal whose unknown is fixed by a LATER conjunct is not re-solved**: post `∃ k, s.local1.toNat = k ∧ k ≤ 2 ∧ P.inv (upd G t (gOut k)) m` — the walk defers `s.local1.toNat = ?k` / `?k ≤ 2`, `P.inv` fixes `k` by unification, and the deferred goals (`s.local1.toNat = 2` from `¬ lt false a 2 = true`, `0 = 0`, `0 ≤ 2`) are left unsolved although `fsym_arith` proves each in the same context. Needed: retry deferred side goals with the arithmetic solver once their unknowns are assigned. WORKAROUND (deletion plan: reorder back once fixed): Proofs/Sync/Mutex.lean (and Threadsync/Mutex) `workInv`/`workPost` state the conjunct that fixes `k` (`P.inv …`) first. Repro: swap the conjunct order in `Sync.MutexCounter.workInv`.

<a id="row-68d"></a>
### #68d Full/ThreadCall (WP.call_fowned): used by fsym's WP backend

Status: **closed**. Requester: engine.

Note: dead-module row 68 of agent 17; the handoff also numbered the L9 row 68; this one is 68d

Historical note: DONE PR2; PR #354 merged

Request: `Full/ThreadCall` (`WP.call_fowned`): USED — fsym's WP backend applies it as a caller rule (`fsym [WP.call_fowned hf …]`); regression sep-auto WP `call_contract` (every protocol meeting hinv/hloc, f known only by CTriple). Next: real client (CAllocSpec entry in a thread protocol)

<a id="row-69"></a>
### #69 WP rules are tried on a command with a different head; the failed unification unfolds both generated functions

Status: **closed**. Requester: L9.

Historical note: closed 2026-11-24, fixed by the keyed WP rules (`wpRule` compares a rule's command with the goal's by head, `wpKey`, and unifies under the key only, `unifyKeyed`; batch PR #407, 707346c9a): `attribute [local irreducible] Thread_Mutex_lock Thread_Mutex_unlock` is deleted from Proofs/Threadsync/Mutex.lean and `loop4_body` walks at the default heartbeats (module built in 9.3 s). The walk still passes the instance's `ThreadMutex.lock_wp`/`unlock_wp`, stated on the program's names; that is the contract's rule for this instance, not glue.

Request: **WP rules are tried on a command with a different head; the failed unification unfolds both generated functions**: in `Threadsync.MutexCounter.loop4_body` the rule `ThreadMutex.lock_wp …` (conclusion on `Thread_Mutex_lock p`) is tried on `Thread_Mutex_unlock cPtr` (and other rules on other commands); `isDefEq` unfolds the big generated loops and every rule hits the heartbeat limit (passes only with maxHeartbeats 2M). Needed: key WP rules by the command's head constant / unify generated functions at reducible transparency. WORKAROUND (deletion plan: drop it once keyed): `attribute [local irreducible] Thread_Mutex_lock Thread_Mutex_unlock` in Proofs/Threadsync/Mutex.lean (2.5 s at default heartbeats). Also: the contract form `threadMutex.lock_wp` (`threadMutex.lock p io`) does not match `Thread_Mutex_lock cPtr`, so the walk passes `ThreadMutex.lock_wp`/`unlock_wp` (the instance's proofs on the program's names).

<a id="row-69d"></a>
### #69d Conc/Spec/MutexToy: witness of the legacy MutexSpec

Status: **closed**. Requester: sync lane.

Note: dead-module row 69 of agent 17; L9 row 69 keeps 69; this one is 69d

Historical note: DONE (L21): deleted with ZigLean/Conc/Spec and MutexSpec. Its relaxed-unlock counterexample against MutexImpl is row mutex-impl-relaxed-witness.

Request: `Conc/Spec/MutexToy`: witness/counterexample of legacy `MutexSpec` (legacy-to-retire). PLAN: delete together with MutexSpec (docs/proof-framework.md row); restate relaxed-unlock counterexample against MutexImpl if wanted

Deletion plan: delete Conc/Spec/MutexToy together with the legacy MutexSpec (docs/proof-framework.md row); restate the relaxed-unlock counterexample against MutexImpl if wanted.

<a id="row-70"></a>
### #70 Holder field steps as one library rule (coordinator item (a)) not landed yet

Status: **closed**. Requester: L9.

Historical note: DONE codex/fsym-wp-hold: the `WP` walk applies `FLock.Fits.wp_hold` itself (`fsym [hF.wp_hold (g' := gH x'), …]`, one term per place the walk reaches): a rule for every `MemM` step is tried after the others and applies only completely; the segment's precondition comes from `hpa`, the side goals from the first one about the segment's post on (`hR`, `hg'`, `hU`) are solved after the segment; `hR` by the post's atoms (`assnByHyp`: equal or provably equal values, AC), `hU` by the protocol's lemma applied backwards (`wpChain`), arithmetic facts of the protocol's shape forwards (`wpForward`); ghost values of products normalized (`upd_snd`, `upd_ne`, data fields of user values). All per-field instances are deleted; the walks of SnapshotCache (`update_spec`, `main`'s snapshot to the free), MutexCounter (both versions' `loop4_body`), Iogroup (`add_spec`) and Handoff (both versions' producer, `ready` loop and `main`'s tail from the spawn) are `fsym` calls. Regression sep-auto WPHold.

Request: **Holder field steps as one library rule (coordinator item (a)) not landed yet**: `Proofs/Sync/SnapshotCache.lean` needs the holder's load/store of the lock's resource for its two fields, so it carries one more hand copy of the `wp_cnt` family: `wp_hold` (generic holder step, as `MutexCounter.wp_cnt` / `Iogroup.wp_cnt`) and its four instances `wp_ldA`, `wp_ldB`, `wp_stA`, `wp_stB` (the ghost transition `wk k false → wk k true → wk (k+1) false` passed as the rule's place, #52). `update_spec` is one `fsym` call over them and `MutexImpl.lock_wp`/`unlock_wp`. Also `main_spec` (hand walk, as `Sync.MutexCounter.main_spec`) rewrites `(liftM x).run s` to `ConcM.liftMem x >>= …` with a local `rfl` equation to apply `wp_ldA`/`wp_ldB`. DELETION PLAN: when the engine lane's single `@[fsym]` holder rule lands, delete `wp_hold` and the four instances (state the field transitions as that rule's ghost argument) together with `MutexCounter.wp_cnt`/`wp_load`/`wp_store` and Iogroup's copies; the `liftM` rewrite goes when `main_spec` is walked by `fsym`.

<a id="row-70d"></a>
### #70d Conc/Returns: no client yet

Status: **open**. Requester: csl/T-term.

Note: dead-module row 70 of agent 17; L9 row 70 keeps 70; this one is 70d

Progress: plan. Triage 2026-11-24: unchanged, needs a maintainer decision (keep for T-term, or delete with `Proto.cost`). No module imports `ZigLean.Conc.Returns` and no proof uses `Proto.returnsWithin`; it is built only by name and cited by docs/sep-threads.md (Termination), docs/premises.md (THR-08, SEM-04: assurance/premises.json maps the module to them) and research C13. `Proto.cost` itself has users (every sync rule takes `P.cost = none`), so deleting the pair is a change to `Proto`, not a file removal.

Request: `Conc/Returns` (`Proto.returnsWithin`, turn-cost adequacy, ROADMAP current goal text): target leaf result, no client yet. PLAN: first client = a turn-counting protocol proof (T-term, research C13); if T-term is dropped, delete with `Proto.cost`

Deletion plan: first client: a turn-counting protocol proof (T-term, research C13); if T-term is dropped, delete with Proto.cost.

<a id="row-71"></a>
### #71 Conc/OsRules: premise evidence, standalone by design

Status: **closed**. Requester: os lane.

Historical note: plan; the full-state rules of the OS futex rows landed in `ZigLean/Sep/Full/OsFutex.lean` (STD-05 step A, PR #437), the target for OsRules' futex facts. CLOSED (triage 2026-11-24): the module is no longer standalone. `ZigLean/Sep/Full/OsFutex.lean` imports it and its rules `WP.osFutexWait`/`WP.osFutexWake` are proved from its facts (`wakeSize`, `wakeCount_pos`, `wakeSets_mem`, `wakeAt_frame`, `waitCount_eq`; `wakeSize` also in Full/WordRules), so it is a library module of the one framework with users (regression: tests/roadmap/sep-auto/SepAuto/WPOsFutex.lean); it holds no legacy judgment and is no workaround. What the plan still names, moving the file next to its user, is the mechanical directory step of the roadmap (ROADMAP.md, Current state, step 5), not an engine item.

Request: `Conc/OsRules`: proof-only premise evidence for OSF-01/02, OST-01/02, OSG-01 (docs/premises.md "Derived from", docs/os-threads.md); standalone by design (not dead). PLAN: its facts move into the full-state futex rules (the `Io` futex slots as `CTriple` rules when those land, docs/thread-specs.md), then the module is absorbed

Deletion plan: move its futex facts into the full-state OS futex rules (ZigLean/Sep/Full/OsFutex.lean) and the `Io` futex-slot CTriple rules when those land (docs/thread-specs.md, STD-05), then absorb the module.

<a id="row-72"></a>
### #72 PageAllocator as an environment of an open std.mem.Allocator

Status: **closed**. Requester: L4 (Controls).

Historical note: DONE: part 1 #369 (CTriple.toSoloThread: no Tgt map needed; alloc/free/resize thread triples); part 2 codex/l4-page-env (remap thread triple after #368, PageThread.cAllocSpec); the page-backed Lists.Open env chore/l4-controls (tests/roadmap/alloc-translated/ListsPage.lean: ext, env_runs, page_spec)

Request: **PageAllocator as an environment of an open `std.mem.Allocator`**: the translated PageAllocator's entries as thread triples (FTTriple, the FBA `fthread_*` pattern), `alloc` generic over the program's `Tgt` (PageLinux's alloc is a `CTriple` over `ConcM PageLinux.Tgt`; its RawVTable form wraps it in `Sched.soloRun 16`), then `CAllocSpec.ofRaw`/`env_ofRaw` → `CAllocSpec (CVTable.env (Lists.Alloc.env e) fns)` for a page-backed `Lists.Open.Ext`. Library + alloc-translated, no new judgment

<a id="row-73"></a>
### #73 Run-level adequacy to .illegal

Status: **closed**. Requester: L4 (Controls).

Historical note: DONE: part 1 #364 (KFact.dead, free_dead, munmapWhole_dead, Holds.dead); part 2 codex/l4-page-env (FAllocInv.freed in free's post, coordinator decision B; the page allocator's freed = dead, PageThread.fthread_free). The Controls restatement (chore/l4-controls) needs no run-level theorem: with #77 fixed the kernel evaluates the runs (`.illegal` and the leak) from the start memory

Request: **Run-level adequacy to `.illegal`**: a library theorem over the existing judgments that reads a `CTriple` run (soloRun) down to "the block the client gave back with `munmapWhole'` is dead", so that a later access/munmap is `.illegal` (`Os.munmap_whole_then_illegal`, `access_illegal`, ZigLean/Os/MmapRun.lean). Kernel evaluation is not an option: `decide +kernel`/`unroll_solo` on `soloRun (setup; Open.push …)` with a page env exceeds maxRecDepth and, raised, 11 GB RSS as soon as a memory op follows `mem_Allocator_create`. If this needs a new judgment: stop and report

<a id="row-74"></a>
### #74 PLAN (legacy-to-retire)

Status: **closed**. Requester: L4.

Historical note: DONE chore/l4-controls: tutorials/memory-safety/Controls.lean is deleted; its refuted clients are restated over Proofs/Lists/Open.lean and the translated PageAllocator in tests/roadmap/alloc-translated/ListsPage.lean (`controls`: unconditional refutations of Main.lean's properties from the program's start memory, the runs evaluated by the kernel after #77), and it left `legacy_users`

Request: PLAN (legacy-to-retire): `tutorials/memory-safety/Controls.lean` stays a legacy user (imports `Proofs.Lists.Cost`, std heap model) until #72 + #73 + #77; then its three refuted clients are restated over `Proofs/Lists/Open.lean` with the page-backed env (existential refutations: an admissible start memory in which push succeeds, from #77, and the double free / use after free `.illegal` there via `freeAll_freed`, `PageTok.deadOf`, `Holds.dead`, `Os.munmap_dead`/`access_illegal`) and it leaves `legacy_users`

<a id="row-75"></a>
### #75 Thread backend: undecided side condition blocks a sequential rule's ofSeq

Status: **closed**. Requester: L4.

Historical note: DONE codex/fsym-thread-split (solveSides: a provider hypothesis with unknowns waits for the later provider goal that fixes them; one equal to an undecided goal of the rule is that goal, so the walk splits); regression sep-auto Threads resizeTo_thread; the PageAllocator's remap is a thread triple by plain fsym

Request: **Thread backend: undecided side condition blocks a sequential rule's `ofSeq`** (blocks L4 #72). `fsym` proves the translated PageAllocator's `free` and `resize` as thread triples (`FTTotalTriple`, plain `fsym`), but not `remap`: at `Os.mremap … MAYMOVE` the sequential walk (`PageSpec.remap_spec`) tries `FTotalTriple.mremapMoveC`, gets the side goal `S - lo < newLen` left and **splits on it**; the thread walk tries the same rule through `ofSeq`, and its `ThreadLocal` side goal (provider `ThreadLocal.mremapMove_of`, which needs that same `hn`) fails first, so the rule fails. Repro: branch `scratch/l4-remap-thread`, `scratch-l4/RemapThread.lean`. A provider without `hn` (`ThreadLocal.mremap_of`) was not picked up either. Request: in the thread backend, split on the undecided arithmetic side goals before solving the `ThreadLocal` goal, or try providers after the split

<a id="row-76"></a>
### #76 Read of a read-shared io prefix in a protocol: hand copies of wp_io

Status: **closed**. Requester: critic run 15 (coordinator).

Historical note: DONE (closed with the legacy-chain deletion, 2026-11-24): `FLock.Inv.loadRest` (ZigLean/Sep/Full/LockSteps.lean) proves the exact plain-load/read-record fact once, from invariant-rest bytes and the caller's NoRace premise. `FLock.Fits.wp_readRest` derives its existing shared-reader statement from that fact with ReadShared.noRace_read; its duplicated primitive proof is removed. The full-state copies in Iogroup/Counter, Handoff/Ops and MutexCounter/Protocol are deleted; their walks pass the protocol's obligations to the rule; SemCounter's copy is gone with its migration (PR648, `wp_readRest`). WaitGroup (#640) uses `FLock.Fits.wp_hold`; its legacy holder copies `wp_cntLoad`/`wp_cntStore` are gone. The last two copies went with their files: the legacy-layer `Proofs/Sync/RwLock.lean` (`wp_io`) and `Proofs/Sync/Semaphore.lean` (`wp_cnt`) are deleted (docs/legacy-retirement.md stage D-d); no workaround site is left. The RwLock clients that replace them (`Proofs/RwRead/Ops.lean`, `wp_io`) take the read from the library rule (`FRw.Base.wp_readIo`).

Request: **`wp_io` has hand copies**: the read of the `io` prefix (read-shared bytes in the protocol's rest, `FLock.Inv.recordX`, no race by `ReadShared.noRace_read`) is proved by hand once per protocol: `Proofs/Iogroup/Counter.lean`, `Proofs/Handoff/Ops.lean`, `Proofs/MutexCounter/Protocol.lean`, `Proofs/Sync/SemCounter.lean`, `Proofs/Sync/RwLock.lean`. Needed: one `@[fsym]` library rule over every protocol with a lock whose rest keeps read-shared bytes, each protocol discharging only its obligations (the bytes in the rest, the invariant kept by a read record).

Deletion plan: when each legacy-layer file migrates to the full-state logic (docs/legacy-retirement.md), replace its `wp_io` copy with `FLock.Fits.wp_readRest` and its holder copies with `FLock.Fits.wp_hold`. Keep the primitive load/record proof shared through Inv.loadRest. Close this row only when every listed legacy workaround site is gone. Done: every listed site is gone.

<a id="row-return-bool-split"></a>
### #return-bool-split A return whose Boolean value the postcondition matches on is not split

Status: **closed**. Requester: arena-gen (arena macros -> fsym).

Historical note: closed by PR #843 (claude/fsym-split): a return that neither the entailment nor an update closes, of a value of a non-recursive inductive type that is not a constructor and that the postcondition depends on, is split by cases on the value (generalized with its equation), each case a return of a constructor (Auto.lean `walkCore`, `splitValue`). Regressions SepAuto/Updates.lean `Split.return_bool`, `Split.return_bool_match` (the former LedgerOpen repros); the arena's `resize_ct` (ArenaSpec*.lean) dropped its `rcases Nat.lt_trichotomy`.

Request: **A return of an undecided Boolean expression that the postcondition matches on is not split**: the arena's `resize` returns `pure (le false n len)` on the path of a grant that is not the first node's last; the postcondition `rresizePost … (le false n len)` matches on it, and with `n` against `len` undecided (`n ≥ len` known, `n = len` or `n > len` not) no update closes the return (`resize_other_upd` needs `n ≤ len`, `resize_false_upd` needs `n > len`). Needed: at a return, split on an undecided `Bool`/`Prop` that the postcondition matches on, as on an `if` of the program.

Deletion plan: Done (PR #843): the `rcases Nat.lt_trichotomy` in each arena `resize_ct` is gone.

<a id="row-arena-resize-update-cost"></a>
### #arena-resize-update-cost (perf) whole-state updates at every return: the arena's resize

Status: **open**. Requester: arena-gen (arena macros -> fsym).

Progress: The planner tries matching postcondition heads and constructors first, retaining alternatives for views and frames. In `ArenaSpec/Entries.lean` the resize walk fell from 852,375 to 730,351 reported heartbeats (`trace.fsym.total`, baseline 20d761fb3). Free was essentially unchanged at 269,121 and 269,124. Matching updates with different preconditions can still trigger expensive failed planning. Use `trace.fsym.prof` to count attempts and rejections before tuning further.

Request: **(perf)** the arena's `resize_ct` takes ~160 s and 8M heartbeats per module (free ~40 s), against ~13 s with the hand tactics it replaces: four whole-state updates (a 30-atom state) are planned at each return until one closes it, and a failed plan costs seconds. Candidates: try only the updates whose postcondition head matches the return's (P09-E5's registry keyed by heads), and reject a precondition early when an atom head of `P₀` is missing from the state.

<a id="row-update-result-unknowns"></a>
### #update-result-unknowns An update's result unknowns and the bundle projections of its postcondition

Status: **closed**. Requester: arena-gen (arena macros -> fsym).

Historical note: DONE: landed with the arena (#279) and its macro replacement (#388) (Auto.lean `tryUpd`, `reduceCtorProjs`)

Request: **`tryUpd` solved an update's side goals before it compared `Q₀` with the return's postcondition**, so an unknown that only `Q₀` names (the result `r` of the arena's `rresizePost … r`, constrained by `r = true`) was taken from any fact of the side goal's shape (`Rat.blt 0 φ.val = true`), and the projections of an expanded bundle (`v.A'` of `v : FV`) were reduced in `P₀` and the side goals but not in `Q₀`, so `acEq` with the return's postcondition failed. Fixed: `Q₀` (projections of constructor applications reduced, `reduceCtorProjs`) is unified with the return's postcondition (same head, reducible) before the side goals.

<a id="row-update-plan-views"></a>
### #update-plan-views An update's precondition planned through views of the atoms the planner did not find

Status: **closed**. Requester: arena-retain (retaining reset over wpts headers).

Historical note: DONE on codex/arena-engine (Auto.lean `closePre`); regression `tests/roadmap/sep-auto/SepAuto/Updates.lean` (`upd_view`)

Request: **An update's precondition was planned without views of its own**: `tryUpd` gave up where the planner did not find an atom of the update's precondition, and only a stuck return viewed the state, by the atoms that every plan of the return had missed. So where another update's plan (or a branch of an `if`) had missed a region of the same block, the `apts` that an atomic op left was viewed as the bytes of a region (`apts_view`), and the update that names the word as a `wpts` (the arena's node headers, any tag constraint) no longer applied (the arena's `resize` over `wpts` headers). Fixed: `closePre` plans the precondition, views the state's atoms as the atom that plan missed last (`viewAtoms`, the wanted cache scoped to the plan: `apts_wpts_view`) and plans again.

<a id="row-carve-size-probes"></a>
### #carve-size-probes A carve's size probes searched the case facts of other regions

Status: **open**. Requester: arena-retain (retaining reset over wpts headers).

Progress: PR481's isolated A/B confirms the added ordinary size attempt regressed unchanged Region.free_large_sized at its original800000 cap: current attempt times out; disabling only that attempt passes the identical control. Demand n can equal the partial24-byte header under24<=n, so failed equality search explores unrelated region-disjointness cases. Claude6280049836 approved dropping fix3: the entire carve function is restored byte-for-byte to integrated main, including protected cases=false probes; fixes1-2 remain. The new small case-fact positive goal is retained unchanged inside an explicit expected-failure control in Structs, with its original hypotheses and default cap. That obstruction remains open; no new search heuristic, budget increase or production theorem weakening. The fallback whole Structs and full29-file official sep-auto suite PASS on f9505e4e/main578aa3b2 with Auto5614ed37; guards b8bf14f3/e6cbb205 bind current source and artifacts. Earlier passes/failures keep their original bindings. Reproduce with tests/roadmap/sep-auto/check.sh; discussion6280040941, ruling6280049836 and actual report6280488414 record the bounded stop.

Request: **The planner's size probes of a carve (`n = sz`, `n ≤ sz`, `sz ≤ n`) ran `omega` through the case facts** (the pairwise disjointness of the owned regions, disjunctions). Those facts never bound a region's size, and a failed search through them is exponential: a node of `n ≥ 24` bytes given back against its 24 joined header bytes in a state of three blocks took 1.8M heartbeats per probe (the arena's `loop78`, a node given back to the child while the next node is in the state). Fixed: the probes run the solver without the case facts (`cases := false`); the plain facts still decide them.

<a id="row-arith-implications"></a>
### #arith-implications The arithmetic solver on implications

Status: **closed**. Requester: arena-retain (retaining reset over wpts headers).

Historical note: DONE on codex/arena-engine (Auto.lean `arithGoals`, `arithSimpCtx`, `arithCore`); regressions `tests/roadmap/sep-auto/SepAuto/Arith.lean` (`implies_refuted`, `implies_fact`, `implies_fact_target`, `implies_post`)

Request: **A fact that is an implication was not proved, and not used.** A loop invariant's `⟪s.it = none → x0 = none⟫` at the next iteration (`some N = none → x0 = none`, the arena's `loop78`) was left to the caller, and at an exit (`none = none → x0 = none` among the facts, the target `x0 = none`) the fact was not reduced to its conclusion, and a target that is no arithmetic was not closed by the fact. Fixed: an implication's premise becomes a fact for its conclusion (`arithGoals`, all or nothing); `true_implies`, `false_implies`, `implies_true` in the normal form; a fact in normal form that is the target closes it before `omega` (`arithCore`).

<a id="row-rule-instances-first"></a>
### #rule-instances-first A rule whose instance arguments have no instance is planned anyway

Status: **closed**. Requester: arena-retain (retaining reset over wpts headers).

Historical note: DONE on codex/arena-engine (Auto.lean `instArgsMissing`, before the precondition's plan); regression `tests/roadmap/sep-auto/SepAuto/AtomicPlain.lean` (`ptr_beside_word` within 250k heartbeats; without the check it hits the limit in `wpts_loadPacked`)

Request: **A rule was planned before its instance arguments were synthesized**: the packed load rule (`wpts_loadPacked`, `[Packed T 64]`) on a pointer load (`T := Ptr`, no instance) planned its precondition through views (26k heartbeats per vtable load in the arena's `reset`) and failed only at `synthInstArgs`. Fixed: the instance arguments that the unified command determines are synthesized first; a missing instance rejects the rule.

<a id="row-probe-case-budget"></a>
### #probe-case-budget A probe's search through the case facts is unbounded

Status: **closed**. Requester: arena-retain (retaining reset over wpts headers).

Historical note: DONE on codex/arena-engine (Auto.lean `omegaFacts (budget)`, `probeCaseBudget`, `withBudget`; probes: `quick` arith, the discharger's side conditions, the offsets of two pointers in `proveEqGoal`). Follow-up on fix/fsym-probe-budget: `withBudget` catches the heartbeat exception wherever in the probe the budget is hit (`mkAppM`, the split-term rewrite, not only `omega`) and fails the probe; it binds within the context's `maxHeartbeats` (the smaller limit; past that one the exception is rethrown); one rule for every cache of the run: nothing obtained under a limit (the heartbeat limit, `heartbeatsOut`, or a search's fuel, `outOfFuel`) is cached as a failure (`limitedRun`: `probe`, `detProbe`, `encFieldOf?`, `structLayoutOf?`, `lawfulEncOf?`, `lawfulPackedOf?`), so a later query with more room (an unbudgeted obligation, another query order) retries it. Regressions `tests/roadmap/sep-auto/SepAuto/Arith.lean` (`budget_outside_omega`, `budget_no_failure_cache`, `budget_within_limit`: the budget spent at once), `tests/roadmap/sep-auto/SepAuto/Structs.lean` (a field of `N2` after `N9`'s, past the nesting budget) and `tests/roadmap/sep-auto/SepAuto/Packed.lean` (`nested_inner_after_outer`); the end-to-end probe (two nodes in blocks of unknown addresses among 27 disjointness facts) arises in the retaining reset's reallocation path, whose proof adds it

Request: **A probe searched the case facts without bound**: `val.off ≠ nd.N.off` (a node the child just granted against the old node, blocks of unknown addresses: no fact decides it) took 303k–1.4M heartbeats in one `omega` over 27 disjointness disjunctions, in the arena's `reset` (retaining modes, reallocation path). Fixed: a probe (a quick `arith`, a rewrite's side condition in the discharger, the offsets' equation of a pointer comparison) searches the case facts within `probeCaseBudget` heartbeats of its own; past them it fails, which is sound (a probe that fails only withholds a step). Obligations (rule side goals, `fsym_arith`) are not bounded.

<a id="row-thread-local-exlift"></a>
### #thread-local-exlift The locality of a rule over a region carved to a size

Status: **closed**. Requester: arena-retain (retaining reset over wpts headers).

Historical note: DONE on codex/arena-engine (AutoThread.lean `ThreadLocal.exLift`, `@[fsym_provider]`); regression `tests/roadmap/sep-auto/SepAuto/Threads.lean` (`headerWord`; without the provider: `fsym: no rule for the command store 8 p x`)

Request: **A sequential rule whose precondition is `∃ bs, ⟪bs.size = n⟫ ⋆ up (regionIn p … bs)` had no locality in a thread** (`region_store_wpts`, `region_storePacked_wpts`, `region_storeAll`: a node header over the bytes the child granted, in the arena's `reset`): no provider looked through the existential and the fact. Fixed: `ThreadLocal.exLift` (local if local for each witness, with its fact).

<a id="row-packed-bits-steps"></a>
### #packed-bits-steps A packed struct's bits: fromInt steps and the size of its encoding

Status: **closed**. Requester: arena-retain (retaining reset over wpts headers).

Historical note: DONE on codex/arena-engine (AutoRules.lean `packedOfBits_step`, AutoArith.lean `reduceEncodeVia`); regressions `tests/roadmap/sep-auto/SepAuto/AtomicPlain.lean` (`packed_encode_size`, `packed_ofBits`)

Request: **`Packed.ofBits?` of valid bits had no step rule** (`Node.Size.fromInt` in the arena's `reset`: "no rule"), and **the size of a packed value's encoding** (`(Enc.encode s).size`, an `Enc` through `Packed.toBits`, no `LawfulEnc`) stayed an atom of `omega`. Fixed: `packedOfBits_step` (`valid b` a side goal); `reduceEncodeVia` unfolds an `encode` that the instance defines by another type's (`unfoldProjInst?`), whose size applies.

<a id="row-packed-roundtrip"></a>
### #packed-roundtrip A packed struct's bits read back: toBits (ofBits b) = b

Status: **closed**. Requester: arena-retain (retaining reset over wpts headers).

Historical note: DONE on codex/packed-roundtrip (ZigLean/PackedLayout.lean `LawfulPacked`, `PackedLayout.lawful`, `EnumTags.lawful`; Auto.lean `lawfulPackedOf?`, simproc `packedRoundTrip`, and the other direction `packedValRoundTrip`/`packedValidToBits`, by which the per-type round trips of `Proofs/Layout/Proofs.lean` and `Proofs/Threads/Proofs.lean` are proved); regression `tests/roadmap/sep-auto/SepAuto/Packed.lean` (bool/int/enum/signed-enum/non-exhaustive/float/nested/empty packed structs, a stored `fromInt`, both directions, a packed union field fails closed; the round trips fail on the previous engine: `fsym_arith: not proved`). Review follow-ups on fix/fsym-probe-budget: the context's instance first (`trySynth?` before the closed-type check, as `lawfulEncOf?`: a generic client over `[LawfulPacked T n]`, regressions `generic_bits`, `generic_val`); a derivation past the nesting budget caches no failure for the types inside it (`limitedRun`, ledger #probe-case-budget; regression `nested_inner_after_outer`). The fuel stays: a Lean structure may be recursive and an instance family may nest without end, so termination does not follow from the type. Vector and packed-union fields: ledger #packed-lawful-split

Request: **`Packed.toBits (Packed.ofBits b : T) = b` (for valid `b`) has no rule.** The arena's `reset` stores a node's size as `Node.Size.fromInt(adjusted)` (`store 8 N (Packed.ofBits adj)`), so the word is `wpts N (Packed.toBits (Packed.ofBits adj))`; the next epoch's invariant (`Kept`, `Header`) names it `wpts N (BitVec.ofNat 64 sz)` with `sz` the node's size. The arithmetic normal form unfolds the instance to its fields (`setWidth 64 (if b.toNat >>> 0 % 2 = 1 then 1#1 else 0#1) <<< 0 ||| setWidth 64 (extractLsb' 1 63 b) <<< 1`), which `omega` cannot read (`|||`); a failed search costs 727k heartbeats. Needed: the round-trip law for every packed struct (fields tile the backing integer; enums by `valid`), as a law the translator emits with each `Packed` instance (a `LawfulPacked` class) or one the engine derives per type (as `lawfulEncOf?` derives `LawfulEnc`), then a conditional `fsym_arith` rewrite. The retired per-module rule was `size_toBits_ofBits` (Core, 45b83ccf5).

<a id="row-packed-lawful-split"></a>
### #packed-lawful-split LawfulPacked for vector and packed-union fields: the law split by direction

Status: **closed**. Requester: critic 32 (review of #450, packed-roundtrip).

Historical note: LIBRARY DONE on claude/l08-packed (ZigLean/PackedLayout.lean): the directional classes `LawfulPackedBits` (`toBits_ofBits`) and `LawfulPackedVal` (`ofBits_toBits`), `LawfulPacked` both (its fields unchanged; instances `LawfulPacked.bits`/`LawfulPacked.val`, `LawfulPacked.of`); `PackedLayout.lawfulBits`/`lawfulVal` over the fields' laws per direction (`PField.LawfulBits`/`LawfulVal`), `PackedLayout.lawful` unchanged; one generic instance per direction (and both) for `Vector α k` and `Vec α k`, every lane type and width; every packed union's bits direction `PackedU.bitsOf_intBytes`. Regressions tests/roadmap/sep-auto/SepAuto/Packed.lean (`vec_bits`, `vec_val`, `floats_val`, `generic_lanes_bits`/`_val`, `reg_bits`, and `reg_no_val`: a union value with every bit determined that does not read back). ENGINE DONE on claude/packed-engine (lane fsym-engine): `lawfulPackedOf?` takes each of the three classes (`isPackedLaw`); a direction is projected from `LawfulPacked` where the type has both, else derived on its own (lanes of that direction, `PackedLayout.lawfulBits`/`lawfulVal`, a packed union's bits by `PackedU.bitsOf_intBytes`); `lanes?` derives the lane's law first and synthesizes the generic `Vector`/`Vec` instance over it; `struct?` proves a vector field's `valid`/`mask` steps by the new `Packed.valid_lanes_of`/`valid_vec_of`/`mask_lanes_of`/`mask_vec_of` (ZigLean/PackedLayout.lean); `packedRoundTrip` asks `LawfulPackedBits`, `packedValRoundTrip`/`packedValidToBits` ask `LawfulPackedVal`. Regressions Packed.lean: `wrap_bits` (proved), the `Wrap` value direction fails closed, `vf_bits`/`vf_val` (the 0.15.2 VectorFields `VF`), `vec_enum_bits`/`vec_enum_val`. Review follow-up (a vector field next to a float, packed-union or enum field got no law: `LawfulPacked of VR: mask not proved`, `LawfulPacked of MV: valid not proved`, and for the float a `whnf` heartbeat timeout in the `rfl` of the written mask against the vector's): `PackedLayout.mask_full_of` takes a mark per field (`full`, in the fields' order) for the fields whose bits the instance's `mask` writes as all ones, with each such field's determined bits as a hypothesis (`hf`), so the written mask is the fields' by definition for every mix of field kinds; `struct?` reads these marks from the instance, picks each field's fact by its type (`laneFact`: by definition, or an array's or vector's from its lanes' in any depth, no trial), and its `valid` step by `simp` knows an array's validity as its lanes' (`Vector.all_eq_true`). Regressions Packed.lean: `vr_bits` (value direction fails closed), `fv_bits`/`fv_val`, `mv_bits`/`mv_val`, `mix_bits`/`mix_val` (enum, vector, float, vector of floats, enum lanes, bool), `zf_bits`/`zf_val` (a `void` field at the float's offset), `vn_bits`/`vn_val` (lanes of lanes), and `BadMask` (all ones written for a float field) fails closed. The needs were: (1) `lawfulPackedOf?` derives each direction (a packed union: `LawfulPackedBits` by `PackedU.bitsOf_intBytes`; a struct: `PackedLayout.lawfulBits`/`lawfulVal` over its fields' laws of that direction), `packedRoundTrip` asks only `LawfulPackedBits` and `packedValRoundTrip`/`packedValidToBits` only `LawfulPackedVal` (with `Packed.toBits_ofBits_of`/`ofBits_toBits_of`/`valid_toBits_of` over the directional class); (2) lanes of a derived type (an enum, a packed struct): `lawfulPackedOf?` finds a vector's law only by synthesis, so the lane's law must be derived first; (3) `struct?`'s `valid` and `mask` steps for a vector field: its `PField.Valid` is `(lanesOf k b).all valid`, not `rfl`, and the struct's default `mask` is not its fields' (`LawfulPacked of VF: valid not proved` for the 0.15.2 VectorFields `VF`).

Request: **A packed struct with a vector field or a packed-union field gets no `LawfulPacked`** (`lawfulPackedOf?` derives enums, structs and types whose bits are their value; `tests/roadmap/sep-auto/SepAuto/Packed.lean` `Wrap` fails closed in both directions). The two directions of the law differ for a packed union: `toBits (ofBits b) = b` holds for every `b` (`ofBits` writes the bits as integer bytes, `bitsOf` reads them back), but `ofBits (toBits u) = u` with every bit of `u` determined does not: a byte whose bits are all defined in a form other than `.int` (`.mask 0xFF x`) reads as `x` and is rebuilt as `.int x`. Plan: split `LawfulPacked` (ZigLean/PackedLayout.lean) into the bits direction (`toBits_ofBits`, which `packedRoundTrip` needs) and the value direction (`ofBits_toBits`, which `packedValRoundTrip`/`packedValidToBits` need), `LawfulPacked` their conjunction; a packed union gets the bits direction by definition; a struct gets each direction its fields all have (`PackedLayout.lawful` per direction); a `Vector`/`Vec` of lanes gets each direction of its lanes by one generic instance, proved once.

<a id="row-chain-case-unfold"></a>
### #chain-case-unfold A recursive list predicate unfolded by the case the loop tests

Status: **open**. Requester: arena-retain (loop78 of the retaining reset).

Progress: open, unchanged (checked 2026-11-24): `loop78_step` still splits the list by hand (`rcases ns with _ | ⟨nd, _ | ⟨nd2, ns⟩⟩ <;> cases it`, ArenaSpec.lean) in the three arena specs. The uniform walk is the list-walk engine work of row list-walk-step (owned by running work); this row closes with it.

Request: **A loop over a linked list whose invariant names the rest of the list as one recursive predicate is not walked uniformly.** The arena's `loop78` keeps the last node: its invariant is `Chain CI true (ns.map NodeV.full) s.it` (`Chain` recursive over the list, its next pointer null at the last node). `fsym` needs the list's cases split by hand (`rcases ns with _ | ⟨nd, _ | ⟨nd2, ns⟩⟩ <;> cases it`), `Chain` kept folded (`attribute [local fsym_atom] Chain FreeCl`) and, per case, a hand unfolding of the first node and the folded rest (`chain_one`, `chain_full_cons2`, Reset.lean) with its own rule list. Needed: unfold a recursive predicate of the state by one constructor at the step that tests its pointer (the `if next == null` of the body), keeping the rest folded where the invariant names it again; then `loop78_step` takes the shape of `loop19_step` (one `cases … <;> simp only … <;> fsym`).

Workaround sites: `tests/roadmap/alloc-arena/ArenaSpec/Retain.lean`, `tests/roadmap/alloc-arena/ArenaSpecMacos/Retain.lean`, `tests/roadmap/alloc-arena/ArenaSpecFixed/Retain.lean`

Deletion plan: replace the per-case bullets of `loop78_step` (ArenaSpec/Retain.lean, ArenaSpecMacos/Retain.lean, ArenaSpecFixed/Retain.lean) with one uniform `fsym` walk, drop the local `fsym_atom` attribute and delete `chain_one`, `chain_cons2`, `chain_full_cons2` and `chain_head` (Reset.lean) if no other proof uses them, once fsym unfolds a recursive list predicate by the case the step tests.

<a id="row-77"></a>
### #77 Kernel evaluation of runs over a page-sized block: deep recursion / >11 GB

Status: **closed**. Requester: L4 (Controls).

Historical note: DONE (one form shared by PR #392 and chore/l4-controls, coordinator decision 2026-10-18): `writeBytes` (ZigLean/Mem/Basic.lean) is irreducible and shares the unchanged list suffix (`take` ++ bytes ++ `drop`), which the kernel reduces lazily; the unconditional `writeBytes_eq` keeps the array-splice equation for the lemmas and a checked `@[csimp]` keeps native array execution. The cause was the array form: `Array.extract`/`++` build each part by repeated `push`, a nested `List.concat` chain the kernel unfolds by deep recursion. Open's `push` with the page env now decides from the program's start memory in under a second (tests/roadmap/alloc-translated/ListsPage.lean)

Request: **The kernel cannot evaluate a run that writes into a block of 4096 bytes.** `decide +kernel` on `do let p ← Zig.alloc .heap 4096 8; Zig.memset (α := BitVec 8) 1 p 16 none; Zig.store (α := BitVec 32) 4 p 7` from `{}` fails with "(kernel) deep recursion detected" (0.9 GB); the same with 16 bytes decides in 0.6 s. The L4 Controls hit it through the translated PageAllocator (every grant is a 4 KiB mapping): Open's `push` with a page-backed env (`create` -> `allocBytesAligned` memsets the 16 bytes, then `push` stores the fields) does not decide from a concrete start memory; raising `maxRecDepth` (4000 to 200000) makes `decide +kernel` and `unroll_solo` exceed 11 GB RSS (build-guard rss_limit). The page `alloc` alone decides (`PageAlloc.alloc_top`), and so do runs that only read the page or write it without a prior `memset`. Needed: one concrete admissible start memory in which `push` returns `.ok p`, evaluated (kernel-checked), so that the refutations of #74 are existential (natively right: `mmap` may fail, so no triple promises `.ok`). Likely cause: the kernel's representation of the 4096-byte `Array Byte` (list-backed; `writeBytes`/`extract`/`append` are linear recursions) under `memset` + `store`. Options: a bytes representation the kernel reduces with bounded depth (e.g. chunked or `ByteArray`-like with kernel-friendly ops), or a run lemma family that rewrites the memset/store effect on a symbolic block (`simp`/`fsym_norm` equations) instead of evaluating the array. Repro files: `~/.cache/air2lean/scratch/l4/T36.lean` (minimal), `T32.lean` (Open push with the page env from a precomputed memory, rss_limit), `T34.lean` (page alloc + memset + store).

<a id="row-78"></a>
### #78 LawfulEnc instances for generated structs

Status: **closed**. Requester: L6 (FBA client).

Historical note: DONE codex/eng-78-79: no translator change. One generic theorem `StructLayout.lawfulEnc` (ZigLean/Sep/Full/Struct.lean: a struct whose encoding holds its fields' encodings, all lawful, reads back) and the engine's `lawfulEncOf?` (Auto.lean: the layout from the decoding, `structLayoutOf?`; the parts of the encoding, `encParts?`/`fields_extract_sz`; each field's instance synthesized or derived again), used where `fsym` synthesizes instances (`synthInstArgs`, `solveSides`). The folds `pts_fold_encode`/`pts_fold_write` (`@[fsym_view]`) turn owned bytes of a lawful value's encoding into its `pts`. Packed structs, unions, storage-wrapped fields and encodings that do not write each field where the decoding reads it get none (fail closed). Global `LawfulEnc Slice`. A store piece by piece that applies now beats a split on another rule's undecided side condition (a region store that the derived instance enables). Regression: sep-auto Structs.

Request: **The translator's generated structs have no `LawfulEnc` instance** (`Enc` only), so `decode (encode w) = pure w` and `(encode w).size = Enc.size T` are not available for them. Effect: after `FTotalTriple.storeBlock` stores a struct into a stack block (`store 8 s1 (sv : heap_FixedBufferAllocator)`), the state holds `up (bytesAt s1 A 24 .stack (writeBytes undef 0 (encode sv)))`, and `fsym` cannot fold it back into `up (pts s1 8 sv)` at a return (the fold needs the decode equation). The legacy FBA client proved `slice_decode_encode` and the struct's field decodes by hand. Needed: the translator emits a `LawfulEnc` instance for each generated struct (or a generic theorem for the struct `Enc` shape it builds), and an `@[fsym_view]` fold `bytesAt` -> `pts` for a `LawfulEnc` value. Repro: tests/roadmap/alloc-fba/wip/ClientStart.lean on codex/l6-client-wip.

<a id="row-enum-lawful-enc"></a>
### #enum-lawful-enc LawfulEnc of generated exhaustive enums

Status: **closed**. Requester: M04 enum sentinel items (lane m04-finish, 2026-12-09; coordinator decision: derive on demand, no emitted instance).

Historical note: DONE on claude/m04-enum (PR #1082): no translator change. One generic theorem `LawfulEnc.ofTag` (ZigLean/Mem/Lemmas.lean: an enum whose encoding writes its tag with a lawful tag encoding and whose decoding reads the tag and names each value's own) and the engine's `enumLawfulEnc?` (Auto.lean, a case of `lawfulEncOf?`): the tag encoding and tag function are read off the enum's own `Enc` instance, the decoding's continuation by `rfl`, each value's tag by cases, and the tag's law is an instance or `intEncOf_lawful`/`intEncExt_lawful` (every width, signedness, zero or extended padding, byte order and alignment cap the emitter writes). Non-exhaustive enums (structures of their bits), enums whose decoding reads the tag with another encoding than the one that writes it, and enums whose decoding does not name each value's tag get none (fail closed). `closeWith`/`closeSeq` now run without error recovery: before, a failing step closed its goal with a synthetic `sorry` and a logged error instead of failing (the first version of this case returned such a term for a wrong decoding). Cost at the use site (p0, synthetic `enum(u8)` in the emitted shape, heartbeats in units of 1000): 3 items 91 (10 ms), 32 1417 (155 ms), 64 4409 (421 ms), 120 13514 (1.3 s); a whole `fsym` store of the enum 409, 1720, 4693, 13769. Regression: sep-auto Structs (stores of `Tri`, `Sign`, `Pent`, `Ext6`, `Wide`; `Skew`, `Mixed`, `Loose` get none); KindsIntSpec's hand-written `LawfulEnc E` removed. Open translator gap (not the engine): an exhaustive enum of 128 or more items does not elaborate (the emitted `ofInt?` if-chain reaches the maximum recursion depth; real 0.17.1 export of an `enum(u8)` of 128 items).

Request: **The translator's exhaustive enums have no `LawfulEnc` instance**, so a sentinel or item of an enum type stored through a region rule needs a hand-written instance per enum (`Interfaces/KindsIntSpec.lean`'s `instance : LawfulEnc E`).

<a id="row-79"></a>
### #79 Struct pts to field words entailment

Status: **closed**. Requester: L6 (FBA client).

Historical note: DONE codex/eng-78-79: `StructLayout.split` and `StructLayout.join` (ZigLean/Sep/Full/Struct.lean: a struct's `pts` is its fields' `pts` and its padding's bytes `padBytes`, the join reading the pieces' labels from the memory) for every struct with a layout; `fsym` takes them as views at a stuck step (`viewAtoms`: `splitFor` for a wanted field of a struct atom's block, `joinView?` for a wanted struct whose pieces are in the state). `ListsFba.struct_words` is deleted (its use is `fsym_entail`). Regression: sep-auto Structs.

Request: **No entailment from a struct's `pts` to its field words.** `fsym_entail` leaves `EUpd (up (pts s1 8 (sv : heap_FixedBufferAllocator))) (up (pts s1 8 sv.end_index) ⋆ up (pts (s1.add 8) 8 sv.buffer))` open (FBA's invariant holds the struct as two words, `wEnd`/`wBuf`). lists-fba proves the same split by hand from the bytes (`ListsFba.struct_words`, via `bytesAt_split` and per-field decodes). Needed: one library rule (`@[fsym_view]` or planner step) that cuts a generated struct's `pts` into its fields' `pts` and joins them back, for any struct the translator generates (the field offsets and decodes from `structFields?`, as the field load/store rules of row 28 do). Then `struct_words` goes. Repro: tests/roadmap/alloc-fba/wip/ClientStart.lean on codex/l6-client-wip.

<a id="row-p09-e1"></a>
### #P09-E1 residual-goal attribution

Status: **closed**. Requester: invariant-synthesis (P09).

Historical note: AutoReport collects each residual's program point, judgment, rule, condition and stop reason in schema-versioned JSON; Report.lean checks incomplete sequential, thread, concurrent and protocol proofs, exact ordinary/reporting parity and speculative rollback

Request: residual-goal attribution: each goal fsym leaves names its origin (postcondition conjunct, side condition of rule r); stop reasons machine-readable from `Auto.run` (extends #14, #15)

<a id="row-p09-e2"></a>
### #P09-E2 strongest-postcondition inference at returns for FTotalTriple/FTriple and the thread backends, as inferPost...

Status: **closed**. Requester: P09.

Historical note: DONE (R1, PR #717; approved with P09 2026-10-15). An unknown post at the top of a goal is inferred as before (`inferPost`, now over `strongestPost`, which takes any arguments). New: a return into an unknown that the walk infers (a registered loop's exit post that the engine created, the goal's postcondition also after a case split, `?Q true v`) applied to computed arguments is noted by the entailment (`noteExit`, after `decidePost` takes the decided conditions; an undecided exit condition is split on, so the exit's post carries it), never unified. When the unknown's walk ends (end of `Auto.run`; before a registered loop's continuation), it becomes the join of the returns' strongest posts, each with equations for its arguments (`finishExits`, `upd_join_l`/`upd_join_r`, checked before the assignment). A registered loop without `B.post` continues from the strongest post of its step's exits only if the step's walk closed every path (`⟪False⟫` if no exit is reached); a stopped step leaves the exit post unknown and the continuation a residual (`exit_post_not_inferred`), in every backend with a loop rule. The report lists the inferred posts (`posts`, `kind` `return`/`loop_exit`). Regression tests/roadmap/sep-auto/SepAuto/Infer.lean: total, partial and thread logics, function ends and loop exits, a too-strong caller post rejected, a step that stops before an exit, an exit post assigned before its join, a return without a strongest post, an undecided exit condition; LoopInv's concurrent loop without a post.

Request: strongest-postcondition inference at returns for FTotalTriple/FTriple and the thread backends, as `inferPost` does for WP segments

<a id="row-p09-e3"></a>
### #P09-E3 abduction report

Status: **closed**. Requester: P09.

Historical note: DONE (R1, PR #717; approved with P09 2026-10-15). Each plan of a rule's precondition collects the atoms it misses (`noteWanted` into `planNotes`, `withPlanNotes`: only while a report is collected, each plan its own notes). A rule whose plan fails is kept for the step once (`notePlan`, in `tryRule` and `tryBindRule`; a retry with the same missed atoms adds no row). A stop with no rule, or an invariant that does not hold at a loop's entry (the loop rule's plan), lists them in its origin's `plans`: the rule, and each missed atom with its unknowns (`?u0`, … and their types). A view's walk that is rolled back restores the step's plans. Regression tests/roadmap/sep-auto/SepAuto/Infer.lean: a load from a state without the cell; a loop invariant that needs a cell the entry lacks.

Request: abduction report: at "no plan for its precondition", return the missing atom with its unknowns

<a id="row-p09-e4"></a>
### #P09-E4 @[fsym_inv] loop-invariant registry

Status: **closed**. Requester: P09.

Historical note: Approved by the maintainer 2026-11-05 (this engine case only: no new tactic, no new judgment). Generator done (lanes E4b/E4c, #701): `air2lean-invgen` emits `F.loopN.inv`, `F.loopN.meas` and an exit post `F.loopN.post` with `@[fsym_inv]`; the hand step and loop lemmas of loop-tactics/nested (`inner_step`, `inner_loop`) and loop-tactics/counted (the five `F_step`/`F_loop` pairs) are deleted, the callers' walks are bare `fsym`, and the mutants name the callers' theorems. Engine (lane E4, #688): the `@[fsym_inv]` registry of `B.inv`/`B.meas`/`B.post` (ZigLean/Sep/Full/AutoAttr.lean) and the loop case of `walkCore` (`loopInvRule?` in Auto.lean): at a loop no rule is about, the backend's loop rule (`FTotalTriple.loop_measure`, `FTriple.loop`, the thread forms, `CTriple.loop`) applied by `tryRule` with the registered definitions, unknowns planned at entry, frame inferred, the body's step walked as a goal of its own (regression tests/roadmap/sep-auto/SepAuto/LoopInv.lean; docs/proof-automation.md, §Loops). The exit post is registered too (`B.post`): without one the walk continues from the strongest post of the step's exits (P09-E2, closed), which keeps the exit's label and test. DONE (2026-11-25, lane p09-shapes, S2c′): the generator emits nested's outer invariant over `tsum` from the generated inner loop's exit post (`execInner`); `outerI`, `outerPost`, `outer_step` and `outer_loop` are deleted and `pairs_total` (unchanged statement) is a bare `fsym` that applies both loops' registered definitions; the nested mutants fail inside `pairs_total`.

Request: `@[fsym_inv]` loop-invariant registry: apply the backend's loop rule with a registered invariant and measure; parameters by the planner, frame inferred

<a id="row-p09-e5"></a>
### #P09-E5 @[fsym_upd] ghost-update registry keyed by heads, tried at returns

Status: **open**. Requester: P09.

Progress: pending maintainer approval

Request: `@[fsym_upd]` ghost-update registry keyed by heads, tried at returns; generalizes caller updates (9f); replaces #64–#67 workarounds with the bump-ledger family

<a id="row-residual-air-site"></a>
### #residual-air-site a residual goal names its AIR instruction, so a failed obligation maps to its Zig file and line

Status: **open**. Requester: P08 lane p08-diag (2026-12-08; report only, nothing built).

Progress: Phase 1 done (branch claude/p08-diag; coordinator decision 2026-12-17: option (b), name-preserving normalization). The rewrites of the program normal form that rebind a continuation (`StateT.run_bind`, `lift_bind`, `bind_assoc`, `bind_map_left`, `map_bind`) are `fsym_norm` simprocs that keep the generated binder `i<id>` (the lemma's proof, a binder name differs); the report's `origin.air` (additive to schema 1) names the command's instruction ID and the locals structure of its function, or gives a reason (`unnamed_binder`, `no_continuation`, `unknown_function`), never a guessed ID; the sidecar `air2lean-source-map-v4` lists every instruction's span (`sites`), and `scripts/residual-sites.py` maps a report to the AIR instruction and Zig line (docs/counterexamples.md §Residual goals; tests/roadmap/residual-sites, mutants ax/ay/az). Open: phase 2, the emitter names unit commands (`let _i5 ← Zig.store …`), so a residual at a `Zig.store` or a local's `modify` names its instruction too (today `unnamed_binder`); a regenerated tree, sequenced by the coordinator.

Request: Each residual's origin carries the canonical AIR instruction id (and function) of the command it stopped at, from provenance the walk does not have to guess: for example the emitter names every command's binder `i<id>` (also a `Unit` one, which changes no term up to binder names) and the report reads the binder of the command's continuation, or the emitter marks commands with a reducible identity the rules see through. Which carrier is a design choice (translator output vs engine); a tool then maps id -> AIR `dbg_stmt`/`src` span as counterexample bundles do.

<a id="row-golden-schema-12"></a>
### #golden-schema-12 the committed schema-11 goldens migrate to schema 12, so their residual goals and counterexample sites get Zig source spans

Status: **open**. Requester: P08 lane p08-diag (2026-12-17; coordinator: not part of P08, sequenced separately).

Progress: Open. 153 of the 199 AIR files under `tests/golden/*/air` are schema 11 (Zig 0.15.2/0.16.0 exports without `src`; only `threadsync` is schema 12 with `src`). Their sites are `unavailable_in_AIR`: `scripts/residual-sites.py` and the counterexample bundles give the instruction and the AIR's `nearest_dbg_line` (relative to the declaration), no Zig line (docs/counterexamples.md §Residual goals). This is not an exporter change: the patched compilers already emit `src` (schema 12). It is a migration of the goldens, and it changes (1) every golden's profile: schema 11 selects `legacy-abi64-le` (docs/profiles.md), so the translations, their `-- air2lean-profile:` headers, the `--profile legacy-abi64-le` flags of the scripts that translate goldens and `scripts/check.sh`'s schema-12/profile-to-schema-11 comparison receipts change; (2) the generated `Proofs/*/Gen.lean` headers, the AIR certificates and the theorem inventory; (3) the exported files and their pins.

Request: Re-export every golden example with the newest patched compiler of its version at schema 12 (with `src`), regenerate the translations and certificates by `scripts/regen.sh`, and retire the schema-11 receipt path where no committed input needs it.

<a id="row-naming-simprocs-cost"></a>
### #naming-simprocs-cost the name-keeping normalization costs no more than the lemmas it replaces

Status: **open**. Requester: P08 lane p08-diag (2026-12-17; coordinator: record, do not work around).

Progress: Open. The five naming simprocs of `ZigLean/Sep/Full/AutoRules.lean` (`runBindNaming`, `liftBindNaming`, `bindAssocNaming`, `bindMapNaming`, `mapBindNaming`, ledger #residual-air-site) replace the `fsym_norm` lemmas `StateT.run_bind`, `lift_bind`, `bind_assoc`, `bind_map_left`, `map_bind`. Each firing instantiates its lemma (`rewriteNaming`: telescope, `isDefEq` at instances transparency, instance synthesis), also where no generated name is involved, while the lemmas were matched by the simp set's discrimination tree. Measured on arc, 3 interleaved rounds (PR #1169): the sep-auto suite costs +1.9% (median; mean +3.6% with one outlier round, min +2.5%); Proofs/Lists/Append and Proofs/Slices/Sep are not slower. A cheap fallback that keeps the lemmas for ungenerated binders is impossible in the post phase: `Simp.postDefault` tries lemmas before simprocs, so a lemma would rewrite first and drop the name.

Request: Give the naming rewrites a cheaper place: pre-simprocs (`simproc ↓`) that run before the post lemmas, so the plain lemmas stay in `fsym_norm` for every binder that is not generated, which needs `lazyMethods`' `pre` in `Auto.lean` to run the set's pre-simprocs; or an instantiation of each lemma that is built once (`SimpTheorem`) instead of per firing.

<a id="row-lock-start-anywhere"></a>
### #lock-start-anywhere a lock's start at any point of a program: the clock, waiter and atomics premises of `FLock.Inv.make` range over the whole machine

Status: **closed**. Requester: critic run 43 (2026-11-24) on #770-#773; every lock start: `FLock.Inv.make`/`make_word` (Lock.lean), `FLock.Pair.start` (LockProd.lean), `RwProd.start` (RwProdStart.lean).

Historical note: CLOSED by branch claude/lock-start (kernel-checked: full build). `LockWord.WInv.make`, `FLock.make_word`, `FLock.Inv.make` and `FLock.Pair.start` now take (1) `hall : AllLeOn (fun u => L.ph (G u) ≠ .gone) m (m.clocks[t]!)` (the pair: not gone at either lock); (2) `hq : ∀ w ∈ m.waiters, w.2 ≠ L.key m ∧ L.ph (G w.1) = .away`, with `hph` admitting `.away` beside `.out` (the word invariant's queue `fq` asks a waiter at another key to be `away`, so the plan's `no waiter at the lock's key` alone is not enough); (3) `hat : ∀ l ∈ m.atomics, l.block = L.b → L.o + 4 ≤ l.off ∨ (l.off < L.o ∧ l.off + l.len ≤ L.o)`; (4) doc comments say `t`'s clock happened before the others'. Every old premise implies the new one; no conclusion changed; the seven `FLock.Inv.make` callers pass `.on _`, `.inl rfl` and the empty queue. `RwProd.start`/`start_bytes` take the no-overlap form over the lock's 40 bytes; they keep `AllLe` and `m.waiters = #[]` because the condition's start needs them (row cond-start-anywhere). The original finding (by reading): (1) `hall : AllLe m (m.clocks[t]!)` ranges over joined threads: after `main` spawns and joins a helper, `clocks[t]` is the merge and `clocks[u]` stays, so `hall` is false and no lock can start afterwards. Plan: `AllLeOn` over the threads that are not `gone`, as `Word.Ok.init` already takes. (2) `hq : m.waiters = #[]` is the whole machine's queue: a lock created while any thread waits at any futex cannot start. Plan: no waiter at the lock's keys. (3) `hat : ∀ l ∈ m.atomics, l.block ≠ b` is block-wide: `struct { hits: std.atomic.Value(u32), lock: RwLock }` with `hits.store(0)` before the start, or two locks in one block, fails it although no atomic location overlaps the lock. Plan: `LockWord.WInv.make` takes the no-overlap form `Word.Ok.init` has. (4) The doc comments of these lemmas say `t`'s clock is above every thread's; the premise says at or below. Also recorded there: the rwlock's layout and width are fixed (`Word 64 8`, offsets 8/16/20/24/32; fails closed on a 32-bit target), and the spawn and join lemmas take a protocol whose invariant is exactly one rwlock's pair (a program with a second primitive needs the product of invariants).

Request: A lock, a pair of locks and a reader/writer lock start at any point of a program: after earlier threads were joined, while other threads wait at other futexes, and next to other atomic locations in the same block.

<a id="row-cond-start-anywhere"></a>
### #cond-start-anywhere a condition's start at any point of a program: `FCond.Inv.start` asks an empty futex queue and the condition's words `Ok` at every thread

Status: **open**. Requester: lane lock-start (2026-11-25), the rest of #lock-start-anywhere; `FRw.Base.start` (RwLockStart.lean) and `RwProd.start` (RwProdStart.lean) inherit it.

Progress: OPEN, by reading (not kernel-checked). `FCond.Inv.start` (CondInv.lean) takes `hq : m.waiters = #[]`, and `FRw.Base.start` takes the condition's words as `C.S.Ok m` / `C.Ep.Ok m`, whose live set is every thread (`Word.Ok`'s default `A`). After `main` spawns and joins a helper `u`, `main`'s plain store of the condition's word has `main`'s clock, which is not below `clocks[u]` (a join sets only the joiner's clock), so the word is not `Ok` at every thread and no condition can start. Plan: the condition's words `Ok` at the threads that are not `gone`, and no waiter at the condition's keys, as `FLock.Inv.make` now takes; then `RwProd.start` drops its `AllLe` and empty-queue premises. CondInv.lean and Cond.lean belong to lane c14-broadcast at the time of writing.

Request: A condition (and so a reader/writer lock) starts after earlier threads were joined and while other threads wait at other futexes, as a lock does since #lock-start-anywhere.

<a id="row-list-walk-step"></a>
### #list-walk-step a list walk's step from its invariant: split the ghost list by the cursor's test, unfold and fold the list

Status: **closed**. Requester: invariant-synthesis (P09, S2d: Proofs/Lists/Linked.lean, Proofs/Lists/Alloc.lean freeAll, loop-tactics/Queue.lean).

Historical note: Found by R1 (2026-11-06, PR #717). The generator rejects the loops: `air2lean-invgen Proofs.Lists.Gen Lists` records reverse.loop6 and sum.loop6 as "an unsupported term: i8.isSome", and freeAll.loop5 as "an unsupported term: i7.isSome" (the S2d reading). The engine side is this row. ENGINE PART DONE (PR #720, 2026-11-06): a ghost argument of a recursive type of a stuck state atom is split at a branch whose condition each case decides (`ghostSplit?`: the cursor's test splits `zs`, the cons case unfolds the list to the node and the rest); the planner folds a postcondition atom stuck on an unknown of a recursive type constructor by constructor (`closeEntail`, at most `maxCtorFolds` nested: the repetition folds the node into the list at `prev`, the entry the empty prefix); `@[fsym_inv]` takes a ghost measure (`B.inv … s n`, no `B.meas`; `loop_ghost_ex`, the partial rule with `∃ n`); ghost lists are compared in the `fsym_arith` normal form of lists. A node joins a segment at its end by the caller's update `lseg_snoc_upd` (`fsym [lseg_snoc_upd]`), until a registry of updates (P09-E5, pending) takes it. Regression `tests/roadmap/sep-auto/SepAuto/ListWalk.lean`. Clients: `Proofs/Lists/Linked.lean`'s `reverse_thread` and `sum_total` are bare `fsym` over registered invariants; `reverse_tstep_*`, `revInv`, `revPost`, `reverse_step`, `reverse_loop`, `sum_step_*` and `sum_loop` are deleted, and `sum_step` is a bare `fsym [lseg_snoc_upd]`. GENERATOR DONE (PR #725, 2026-11-07): `air2lean-invgen` reads `Option.isSome`/`some`/`Zig.optPayload` on an optional-pointer cursor and a node's field loads and stores (`Zig.ptrProject` offsets), recognizes a list walk (a visit, or a reversal that points each node back to a prefix local; accumulators adding the item or a constant) and emits its invariant with a ghost measure over the library list family `Zig.Full.listSeg` (ZigLean/Sep/Full/ListSeg.lean, S3: `listSeg_snoc`, `listSeg_cons`, `listSeg_snoc_upd`) at the node layout read off the body (`F.loopN.node`, a reducible definition: `next`, the item field if read, the rest as a parameter `D p v`/`X p`); its facts are Houdini candidates, the step's walk with the exit post (`floopNext`) decides. Proofs/Lists/OpenInv.lean (a `scripts/invgen.py` target) holds `reverse.loop6`/`sum.loop6`'s; Linked.lean's hand invariants are deleted and its `node`/`lseg`/`list` are reducible instances of the family, the theorems unchanged. OPEN: (1) `sum_exact`: its credit-counted loop is `FTotalTriple.loop_exact` over `sumInv`/`sumPost`/`sum_loop_exact` (used by Proofs/Lists/Bounded.lean). A cost-carrying invariant fits the existing `loop_ghost_ex` (credits are resources: `credits (n + 1) ⋆ spent (xs.length - n)` in place of `plain`), but `@[fsym_inv]` registers one invariant per loop body, and `sum.loop6`'s registered (generated) one is the plain-mode invariant that `sum_total` uses; the registry has no selection by mode or use, so these stay. (2) (DONE 2026-11-24, see FREEALL below) freeAll (Proofs/Lists/Alloc.lean, `CTriple`): the generator rejected `freeAll.loop5` ("not a loop body of `Zig.MM`": it reads `MM` bodies only; the body also calls `destroy`, whose contract is a caller's rule, layer 3 abduction). A hand registered invariant was tried (`∃ k zs, ⟪xs.length = k + zs.length⟫ ⋆ I.own ⋆ list I φ s.p zs ⋆ fees I φ k ⋆ freedSeg I s0.p s.p k ⋆ vtR …`, with `fees`/`freedSeg` snoc updates): `fsym` stops at the loop's entry with `invariant_not_established`, missing atom `fees I φ ?u0` (`?u0 : Nat`): the planner's constructor fold excludes unknowns of type `Nat` (`stuckUnknown?`), so a `Nat`-indexed atom (`fees` = `sepN`, `freedSeg`) at an unknown count (`0` at entry, `k + 1` at a repetition) has no plan. Missing engine rule: a fold of a stuck `Nat`-indexed atom by `Nat.zero`/`Nat.succ` (or the updates registry P09-E5 with `fees_succ`/`freedSeg_snoc` and argument equality modulo arithmetic: `fees I φ xs.length` against `fees I φ k` under `xs.length = k`). FREEALL DONE (R1, 2026-11-24, branch claude/p09-walk): a list walk with a call, by the call's contract, with no new engine rule, no `Nat`-indexed fold and no P09-E5. The generator reads `Zig.CM` bodies too (the check is a `CTriple`) and takes the contract of the call as input (`air2lean-invgen … --spec MODULE FILE --contract RULE`, `scripts/invgen.py` `CONTRACTS`; the specification's source is a recorded input): from `∀ ys, T P (f as) (fun _ => Q)` it reads the node's layout (the atoms of `P` that name the node, `F.loopN.node`), the frame (the atoms `Q` returns unchanged) and what the call leaves of a node (the rest of `Q`, `F.loopN.done`). The invariant is `∃ ys zs, ⟪xs = ys.reverse ++ zs ∧ zs.length = n⟫ ⋆ listSegRev done s0.cur s.cur ys ⋆ listSeg node s.cur none zs ⋆ frame ⋆ plain`, the exit post `listSegRev done s0.cur none xs.reverse ⋆ frame ⋆ plain`; the only rule the check and the client pass is the contract. `listSegRev` (ZigLean/Sep/Full/ListSeg.lean, with `listSeg_of_listSegRev`) is the segment told from its end, so a passed node joins it by the constructor, which the planner's constructor fold does. ENGINE FINDING (kernel-checked experiments): the snoc update cannot do this fold, because `tryUpd` rejects a caller's update whose arguments its precondition does not determine, and the layout a freeing call leaves (`I.fee φ ⋆ I.freed p`) names neither the item nor the next pointer of `listSeg_snoc_upd`'s `N p v q`. Proofs/Lists/AllocInv.lean (a `scripts/invgen.py` target, specification Proofs/Lists/AllocNode.lean with `destroy_fields`) holds `freeAll.loop5`'s; Alloc.lean's `freeAll_step_nil`/`freeAll_step_cons`/`freeInv`/`freeAll_step`/`freeAll_loop` are deleted, `freeAll_done` is `fsym [destroy_fields …]`, and `freeAll_freed`/`freeAll_spec` are unchanged statements (by `fees_freed_of_done`, an induction over the list). STILL REJECTED, fail closed: a walk with two calls, a call before the last access of the node or with a store, a call on another node or taking a value of the body, a contract that does not return its frame or owns more than one value besides `next`, a call whose result is used. REMAINING (until 2026-11-24): (1) only, and the exact-count form of freeAll (`freeAll_exact`, the same one-invariant-per-body limit). CREDIT MODE DONE (2026-11-24, branch claude/p09-credits; maintainer decision of that day: a loop body registers a second invariant selected by mode; rejected: one mode-generic invariant with a higher-order parameter `K : Nat → FAssn`, which the planner cannot assign, and keeping the hand loops; a registry extension only, no new tactic, judgment or attribute, and no P09-E5). The `@[fsym_inv]` registry is keyed by the loop body and the walk's mode (`LoopMode`, ZigLean/Sep/Full/AutoAttr.lean): `B.inv`/`B.meas`/`B.post` are the plain mode's, `B.credits.inv … s n` (ending in the exact count of the body runs left before the last one; no measure) and `B.credits.post` the credit mode's. `fsym` reads the mode off the state at the loop (`loopModeOf`: a `credits` atom and neither `plain` nor `unmetered`) and applies the counted loop rule (`FTotalTriple.loop_exact`, `CTriple.loop_exact`; `loopRuleOf`, `loopInvRule?`), which adds `credits (n + 1)` and returns `spent (n + 1)`. A credit walk at a body that registers only a plain-mode invariant is an error naming the missing definition (fail closed, never the plain-mode invariant), as is a credit walk in a logic without a counted rule (`FTriple`, the thread logics) or without a registered exit post. The generator derives the credit parts from the plain ones for every family (`Cand.creditOutput`, `creditOf` in Air2Lean/InvGen.lean): the kept facts and resources without `plain`, at the count `n` (a list walk's `zs.length = n`; a counted loop's `n = meas`), checked by a walk of the counted rule's step; a failing check gives no credit parts and the reason in the record (`"credits": {"none": …}`). Clients: `sum.loop6`/`reverse.loop6` (Proofs/Lists/OpenInv.lean), `freeAll.loop5` (Proofs/Lists/AllocInv.lean), the counted fixtures. Linked.lean's `sumInv`/`sumPost`/`sum_step` are deleted, `sum_loop_exact` and `sum_exact` are `fsym` walks with unchanged statements; Alloc.lean's `freePost`, `freeAll_step_nil_exact`, `freeAll_step_cons_exact`, `freeInvExact`, `freeAll_step_exact` and `freeAll_loop_exact` are deleted, `freeAll_done_exact` is `fsym [destroy_fields …]` and `freeAll_exact` is an unchanged statement over it (by `fees_freed_of_done`). Regression tests/roadmap/sep-auto/SepAuto/LoopCredits.lean (both modes of one body, `CTriple`, a wrong count, one credit too few, a credit walk with only a plain invariant, rejected registrations) and the counted fixture's `down_exact`/`upNe_exact` with three seeded mutants. NOT DONE: a counted loop rule for `FTriple` and the thread logics (none exists in Cost.lean; a credit walk there is an error).  DESIGN LIMITS (review of PR #720, kept, revisit with P09-E5): (a) the constructor fold is a bounded search over the unknown's constructors, not a registered fold rule: a failing entailment with a stuck unknown pays up to 2 + 4 extra whole plans (two constructors, `maxCtorFolds` = 2) before the ordinary plan, and a fold that needs three nested constructors (a body that passes two nodes per repetition while the prefix is empty) is out of reach; registering folds by head with the updates registry (P09-E5) would replace the search. (b) the list lemmas are in the global `fsym_arith` set, so they normalize every list term `fsym`'s arithmetic sees (`(xs ++ xs).length` becomes `xs.length + xs.length`, which made `SepAuto/Views.lean`'s `fact_left` provable and was replaced); a separate list set would not reach the arithmetic facts that mix lists and numbers (`s.toNat = (ys.map toNat).sum`). (c) the ghost measure is recognised by the signature (a last `Nat` after the locals, locals other than `Nat`), not by a marker: unambiguous for the translator's locals (structures); a loop whose locals are a bare `Nat` cannot register a ghost measure (it is read as the locals, and the use asks for `B.meas`: fails closed). (d) `ghostSplit?`'s probe reads a case as deciding the branch when the program's head after `simpProg` is not an `if`; a taken branch that itself begins with an `if` on another condition that the case's facts do not decide is read as undecided (incomplete, never unsound: the walk then splits the condition instead). (e) (PR #725) the planner does not match an update's atom `?N p v q` whose head unknown it assigned to a lambda earlier in the plan (the instantiated atom is a separating conjunction, not split into atoms), so the generator names each node layout (`F.loopN.node`, reducible) and a client's node is a reducible definition in the same field order; splitting such an instantiated atom in the planner would let the layout be a lambda.

Request: At a list walk's step `T (∃ ys zs, ⟪xs = f ys zs⟫ ⋆ list X s.prev ys ⋆ list X s.cur zs ⋆ …) (B.run s) …` whose body tests the cursor (`s.cur.isSome`, a `match` on `?*Node`), `fsym` should case-split the ghost list `zs` (`[]`, with `cur = none`; `z :: zs'`, with `list X cur (z :: zs')` unfolded to `node X p z q ⋆ list X q zs'`, `list_cons`). At the repetition it should fold `node X p z q ⋆ list X prev ys` back into the invariant's list (`lseg_snoc` of the S3 list family). Today the hand steps `reverse_step`, `sum_step` and freeAll's step do the split, the unfolding and the fold by hand around `fsym`-proved fixed-shape steps (`reverse_tstep_nil`/`_cons`, `sum_step_nil`/`_cons`, `freeAll_step_nil`/`_cons`).

Deletion plan: Done (#796, closed 2026-11-25 on branch claude/legacy-last): no hand invariant, step or loop lemma of the plan is left in Proofs/Lists/Linked.lean or Proofs/Lists/Alloc.lean. When `fsym` walks these steps from the invariant and the generator emits the list-walk family (S2d), delete `revInv`/`revPost`/`sumInv`/`sumPost`/`freeInv`/`freePost` and the `*_step`/`*_loop` lemmas (done for the plain-mode loops: reverse, sum, freeAll). The credit-counted loops (`sumInv`/`sumPost`/`sum_step` in Linked.lean, the hand invariant, step and loop lemmas of the section "`freeAll` with its exact step count" in Alloc.lean, `freeInvExact`/`freePost`) are deleted too (2026-11-24: a loop body registers a second invariant for the credit mode, maintainer decision of that day). The files hold statements proved by `fsym` over the generated `@[fsym_inv]` definitions, and loop-tactics/Queue.lean builds on top unchanged. Nothing of this plan is left: the row is closable once the coordinator has merged and verified the branch.

<a id="row-arith-atom-congruence"></a>
### #arith-atom-congruence arithmetic congruence of library atoms (counter-dependent sums)

Status: **closed**. Requester: invariant-synthesis (P09, S2c′: `counted.tri`, `nested`'s outer loop).

Historical note: DONE (E5, 2026-11-05): `arithCore` runs `omega` again, unless a probe, with the relevant facts each normalized against all the facts (`renormFacts`: a conditional rewrite whose side condition a later fact proves, `tsum_sub_of_lt` under the loop test) and the congruence of atoms (`atomCongr`: an atom `f t` of a function the solver does not read, a constant or a local, with `t` containing the side `l` of a fact `l = r` that is itself an atom, equals `f t[r/l]` in `fsym_arith` normal form; one step per equation, at `Nat`/`Int`). The library sum is `Zig.Full.tsum` (`ZigLean/Sep/Full/TSum.lean`, imported by `AutoAll`) with `tsum_zero`, `tsumSucc` (a bound `n + 1`, not a numeral) and the non-recursive differences `tsumSubLt` (`tsum_sub_of_lt` where the term `g x` is not `0`, whose right side would normalize back) and `tsum_sub_of_le`. Regression `tests/roadmap/sep-auto/SepAuto/AtomCongr.lean` (the side goals of `tri.loop5`'s step; negatives: a step of two, a bound, a missing loop test). Clients: `tri.loop5`'s step walks by bare `fsym` under `v + (tsum n id - tsum i id) = v₀ + (tsum n id - tsum i₀ id)` (checked in a scratch walk over counted's translation, not committed: the generator lane emits it); nested's outer loop is stated over `tsum` and `outer_step` is a bare `fsym [inner_loop]` (`cnt`, `cnt_mono` and the hand rewrite deleted; its hand invariant `outerI` stays until the generator emits it, S2c′ in docs/invariant-synthesis.md). Found by R1d (2026-11-05). The difference forms are non-recursive because a recursive conditional unfold (`x < b → S x b = x + S (x + 1) b`) hits the maximum recursion depth: in a context whose facts are contradictory the discharger proves every side condition.

Request: **Congruence of the arithmetic's atoms, as `modCongr` does for remainders**: the counter's step leaves a fresh word `x` with the fact `x.toNat = s.i.toNat + 1`, and the invariant's atom `sumBelow x.toNat` is unrelated to `sumBelow (s.i.toNat + 1)` (which `fsym_arith` rewrites to `sumBelow s.i.toNat + s.i.toNat`), so `omega` leaves `v' + (sumBelow n - sumBelow x.toNat) = w + (sumBelow n - sumBelow i₀)`. Needed in `arithCore`: for an application `f a` of a `Nat`/`Int`-valued function in the target or the facts, an argument `a` that the facts equate to a term `b` (by `congrEq`), rewrite it to `f b` (or add `f a = f b`) before `omega`, so the `fsym_arith` lemmas of `f` apply.

<a id="row-atom-args-normal-form"></a>
### #atom-args-normal-form an existential's witnesses against a state atom's unnormalized arguments (`List.set` of a literal list)

Status: **closed**. Requester: invariant-synthesis (P09, S2c′: `counted.pairAt`).

Historical note: DONE (E5, 2026-11-05): the planner's `matchArgs` matches a constructor application of a pattern with metavariables (an existential's list `[?w₀, ?w₁]`) against a state value that is not one (not a number: the solver's) by the value's head normal form (`whnfD`, within `probeCaseBudget`), recursively, so the final match assigns `?w₀ := x`, `?w₁ := y`; the match is then proved by `proveEq` and checked by the kernel. Regression `tests/roadmap/sep-auto/SepAuto/AtomArgs.lean` (two stores into `arr p [a, b]` into `∃ w₀ w₁, … ⋆ up (arr p [w₀, w₁])`; negatives: swapped witnesses, a list of another length). Client: `pairAt.loop5`'s step walks by bare `fsym` under an invariant owning `arr p [w₀, w₁]` (scratch, for the generator lane). Found by R1d (2026-11-05). The item rules through the array's own pointer (`FTotalTriple.arr_load_zero`/`arr_store_zero`, merged with this row) make `fsym` walk `pairAt.loop5`'s body (`acc[0] += 1; acc[1] += 2`) under an invariant owning `arr p [w₀, w₁]`. A concrete target list already matches (`docs/proof-tools.md`: `arr p [x, y, z]`, store at `p.elem 4 1`, post `arr p [x, w, z]`); tagging `List.set_cons_zero`/`List.set_cons_succ` `fsym_norm`/`fsym_arith` does not change the residual.

Request: **Witnesses of an existential against an atom argument that needs normalizing**: `arr_store`'s post `arr p (vs.set i.toNat w)`, instantiated at a literal list and index, stays `arr p (([w₀, w₁].set 0 x).set (1#64).toNat y)` in the state, and the update into the invariant's `∃ w₀ w₁, ⟪…⟫ ⋆ up (arr p [w₀, w₁])` fails (`EUpd` residual): the witnesses `?w₀ ?w₁` are not found by unifying `[?w₀, ?w₁]` with that list. Needed: the walk puts the arguments of the state's atoms in `fsym_arith` normal form (literal `toNat`, `List.set` of a literal list at a literal index) before planning, or the planner unifies an existential's atom with a state atom up to that normal form.

<a id="row-recursive-group-total"></a>
### #recursive-group-total Generic total correctness of a recursive function group

Status: **open**. Requester: L8b-1 tick coverage (Task 09); P03/stack.

Note: Decision: https://github.com/riventic/air2lean/pull/393#issuecomment-6211327766 . The displayed goal identifies the missing generic entry point. The exploratory input containing per-program inductions elaborated, but that is not generic total-recursion coverage and no bare-fsym failure is claimed. The rejected scaffolding was removed. The separately scheduled feature closes the P03 memory-recursion/stack-budget gap.

Progress: The sequential group rules merged in PR #433 and the finite compiler-member/contract-only engine slice in PR #557, including the existing stronger thread-total companions. Parity (PR #597), all-input gcd (PR #613) and bounded factorial fact_total in Proofs/Recursion/Proofs.lean use rec_group with one fsym step per group; factorial retains n.toNat <= 12 and the separate 13! overflow boundary. The parity group closes by fsym alone since the arithmetic reads an equation of two Bool results as the equivalence of their propositions (p03-loops: `Bool.beq_eq_decide_eq`, `not_decide_eq`, `decide_eq_decide` in fsym_arith, ZigLean/Range.lean); its dispatch lemmas parity_step0/1 are deleted. The gcd and factorial groups close with `fsym [gcd_zero, gcd_value_step]` and `fsym [fact_mul_bound, fact_value_step]`. The walker uses the supplied equations (`chain-equation-conclusion`), normalizes the literal in the factorial predecessor hypothesis (`arith-literal-tonat-hyp`) and bounds the remainder for the gcd rank (`arith-rem-divisor-bound`). The per-item lemmas relate factValue and gcdValue to natFact and Nat.gcd. The isEven_isOdd_aux, gcd_spec_aux and fact_ok_aux compatibility projections are deleted (maintainer decision 2026-12-17, recommended option A of the p03-recursion memo): each was a k-indexed corollary of a kept contract theorem (isEven_spec/isOdd_spec, fact_ok, gcd_spec) with no consumer. Proofs/Pointers/Sep.lean addDown_total proves the current generated MemM program with its exact accumulator result, current-thread token, original stack depth and unmetered mode: one fsym step, a strictly smaller input, nonoverflow and room for n+1 frames, including the base case. Its concrete start-memory witness has a real 32-byte stack reserve. addDown_group closes by fsym alone after one per-item hint (`sumDown_ge`: the added n is at most the sum). The engine now matches the arithmetic-equal post value itself, so lane p03-recursion deleted the hand congruence (EUpd.of_imp/of_eq, separation reordering, congrArg) and its helpers sumDown_step, addDown_sum_step and addDown_bound_step. The addDown AIR correspondence is certified (lane p03-recursion, PR #1130): Sem.execFunc charges the same frame as the generated code from one shared policy (Program.framed), and Pointers.AirCert proves addDown_step and addDown_sound; the native differential runs addDown (tests/diff/pointers). tests/roadmap/loop-tactics/Recursion.lean (cited by docs/proof-tools.md) now consumes the public gcd, parity and bounded factorial contract projections, preserving its three theorem statements, each under a standard-axiom guard, without per-program generated-code induction. Unknown initial conditionals, protocol clients and legacy retirement remain open. This row stays open.

Request: One general library rule per emitted recursive partial_fixpoint group: a contract for each member and a well-founded measure on the arguments. fsym must discharge each recursive call through the callee's contract at a smaller measure, with recursive frames charged to the stack-depth token (#402, STK-01). The same full-state framework must support sequential, thread and protocol clients without a new judgment, tactic, proof template or per-program induction. Exact exploratory goal: for `def recur (n : Nat) : MemM Unit := do Zig.tick; if n == 0 then pure () else recur (n - 1)` with `partial_fixpoint`, prove `FTTotalTriple (R ⋆ plain) (recur n) (fun _ => R ⋆ plain)` from a supplied invariant/contract and argument measure, with fsym walking the body. The existing `FTriple.admissible_fun` supplies partial correctness only; `FTotalTriple.loop_ghost`/`loop_measure` and their thread forms apply to Zig.loop, not recursive call groups. Per-instance `Nat.strongRecOn; rw [recur.eq_def]; fsym [ih]` is explicitly not the required API and is not retained as a workaround.

Deletion plan: The manual addDown_group proof block and the gcd and factorial dispatches are gone. Keep this row open for the generic recursive-group entry point and protocol clients.

<a id="row-t1"></a>
### #T1 credits n is not split for tick_credit

Status: **closed**. Requester: stack-ac lane (codex/stack-ac-ticks).

Historical note: see request text (tick rows, plans/tick-cost.md). 2026-11-25 (queue-adt lane): the same gap at a call. A contract with declared step counts (`QueueImpl`: `push_spec` takes `credits (pushSteps C xs v)`) cannot be called from a state that holds the credits as one sum (`credits (a + b)`), and receipts of several calls are not merged into the post's `spent (a + b)`. Observed: `rotate`'s walk with `credits (rotateSteps …)` finds no plan for `push`'s `credits (pushSteps …)` and inlines the body; a loop whose invariant holds the credits of the calls left cannot pay one call per repetition. Also: a fact equating two list constructors (`[] = x :: xs'`, `h :: t = x :: xs'`) is neither refuted nor split into argument equations, so a client cannot case-split the abstract list before the walk. 2026-12-04 (fsym-engine lane, branch claude/fsym-engine3-sums): ENGINE PART DONE. `@[fsym_plan]` also takes a sum law `X … (a + b) … = X … a … ⋆ X … b …` (`SumLaw`, AutoAttr.lean; `credits_add` and `spent_add` are tagged in Tick.lean), and the planner's sum pass after the range laws (`planSums`, Auto.lean) joins the state's atoms of the head and splits off each count the postcondition names: the rest by the addends, else `c - n` under `n ≤ c` by the arithmetic solver. The request's goal and calls by contracts with declared counts are regressions (SepAuto/Sums.lean); `rotate_spec`/`rotateShift_spec` are proved by `unfold rotate rotateSteps; fsym [S.push_spec, S.pop_spec]`, and `RotatedPaid`/`rotated_of_paid` are deleted. Open: the `pushAll` part of the deletion plan (a restatement of the P06 fixture with the declared counts of the pushes; its loop invariant then holds `credits` of a sum over the items left, which the sum pass splits once the client states that sum's step equation). Not planned: a count of zero where the state holds no atom of the head (`credits_zero`, `spent_zero`: a contract of count 0 called without credits still goes through `FTotalTriple.credits_zero_iff`). 2026-12-09 (p06-bounds lane): the `pushAll` statement for every implementation is proved, in a new module: `QueueAdt.pushAll_spec` (tests/roadmap/queue-adt/QueueAdt/Bounds.lean) pays exactly `pushAllSteps S C xs ys` (one body run and the declared count of the push per item, the final test or the push that fails on a full queue) for every `S : QueueImpl`, without `h0` and without a capacity premise, and `pushAll_room` is its capacity-premise form (`ys.length + 1 + pushesSteps S C xs ys`). Its loop is the library's ghost-measure rule (`FTotalTriple.loop_ghost`) with an invariant that holds `credits` of the steps left; each body run is one `fsym` walk from the credits split by the step equation (`restSteps_succ`). Left: the deletion itself, which changes the public statements of `pushAll_exact`/`pushAll_total`/`pushAll_steps`/`pushAll_not_within` (maintainer decision).

Request: HIT (open): `FTotalTriple (R ⋆ credits 2) (tick; tick) (fun _ => R)` -> fsym leaves the goal unsolved: the planner does not split `credits 2` into `credits 1 ⋆ credits 1` for `FTotalTriple.tick_credit`. Needs counted atoms (`credits`, `spent`: `spent_add`/`spent_zero`, `credits_add`/`credits_zero` exist in Full/Ghost + Full/Tick). Leftover `spent n`/`credits n` drop already works (`@[fsym_drop] EUpd.spent_drop`, `EUpd.credits_drop`).

Deletion plan: Done 2026-12-04: `RotatedPaid`/`rotated_of_paid` (Clients.lean) deleted, `rotate_spec`/`rotateShift_spec` by `fsym [S.push_spec, S.pop_spec]` directly. Done 2026-12-09 (claude/p06-t1, maintainer decision on the restated statements): `QueueImpl.PushStepFree` and `QueueImpl.push_spec_stepFree` (Queue.lean) deleted; `pushAll_exact`/`pushAll_total`/`pushAll_steps`/`pushAll_not_within` are restated in tests/roadmap/queue-adt/QueueAdt/Bounds.lean without the `h0` premise, for every implementation, for `ys.length + 1` plus the declared counts of the pushes (`pushesSteps`), as corollaries of `pushAll_spec`; the ring's instances keep their statements.

<a id="row-branch-end-hyp-contradiction"></a>
### #branch-end-hyp-contradiction a branch whose fact contradicts a context hypothesis is not refuted at its end

Status: **closed**. Requester: p06-bounds lane (claude/p06-bounds, QueueAdt/Bounds.lean all_step_full).

Historical note: Found 2026-12-09. Done 2026-12-14 (lane fsym-engine5): wherever the sequential walk (`walkCore`, ZigLean/Sep/Full/Auto.lean) would stop on a branch (a return that neither the planner nor the caller's updates close, a command without a rule, a loop invariant without a plan at the entry), it closes the branch by `of_false` when its context is contradictory (`unreachable`): `refute` (hypotheses read reducibly, as the `WP` walk's unreachable-case check), else the arithmetic solver's probe (`arith` with `quick`) on `False`. Only a stop pays for the check. The panic check shares the `of_false` step (`ofFalse`) and keeps its reading (`contradiction`, then the full solver). Regressions `SepAuto.Walk` `branch_hyp_refuted`, `branch_arith_refuted`, `branch_no_rule_refuted` and a rejected reachable branch.

Request: In `QueueAdt.all_step_full` the context holds `hc : ¬ (xs ++ ys.take s.n.toNat).length < C`, and the walk of `pushAll.loop5` calls `S.push_spec`, whose `.ok` outcome (`QueueImpl.Pushed`) adds the fact `(xs ++ List.take s.n.toNat ys).length < C`. `fsym` walks that branch to its end and stops with an `EUpd` goal to the loop's repeat post (no credits are left to pay it), instead of refuting the branch from the fact and `hc` (the same atom, `P` and `¬ P`). Needed: the walk refutes a branch whose new facts contradict a hypothesis of the context (by the arithmetic solver over the context, at the case split or at the branch's end). Related: #1020 (the unreachable-case check reads hypotheses reducibly).

Deletion plan: Done: the trailing `all_goals exact (hc ‹_›).elim` after `fsym [S.push_spec]` in `all_step_full` (QueueAdt/Bounds.lean) is deleted; the statement is unchanged.

<a id="row-t2"></a>
### #T2 plain atom: tick_plain receipt dropped (bare fsym)

Status: **closed**. Requester: stack-ac lane (codex/stack-ac-ticks).

Historical note: see request text (tick rows, plans/tick-cost.md)

Request: OK: `plain` is `attribute [fsym_atom] plain`; `FTotalTriple (R ⋆ plain) (tick; tick) (fun _ => R ⋆ plain)` is a bare `fsym` (tick_plain gives `plain ⋆ spent 1`, the receipt is dropped). Also one-logic Block.stackCycle_spec (`allocStack` + `free` under `R ⋆ plain`) is a bare `fsym`. No `@[fsym_persistent]` was needed because the rules return `plain` in their post.

<a id="row-t3"></a>
### #T3 credits 1 consumed by tick (bare fsym)

Status: **closed**. Requester: stack-ac lane (codex/stack-ac-ticks).

Historical note: see request text (tick rows, plans/tick-cost.md)

Request: OK: `FTotalTriple (R ⋆ credits 1) tick (fun _ => R)` is a bare fsym (tick_plain/tick_unmetered are skipped).

<a id="row-t4"></a>
### #T4 ticks in the CTriple backend (not attempted)

Status: **closed**. Requester: stack-ac lane (codex/stack-ac-ticks).

Historical note: The existing rules walk callMC Zig.tick in sep-auto/Ticks.cbody_spec and its loop in cloop_spec, in the plain mode; no backend-specific tick rule was needed (a historical probe against 958596cfc, 2026-10-16, first showed it; sep-auto/check.sh now checks Ticks). The CTriple evidence covers the plain mode only: a metered (credits) tick under CTriple has no control yet.

Request: not attempted (CTriple backend, phase 2).

<a id="row-t5"></a>
### #T5 tick_run kept opaque in fsym_norm

Status: **closed**. Requester: stack-ac lane (codex/stack-ac-ticks).

Historical note: see request text (tick rows, plans/tick-cost.md)

Request: OK so far: `tick_run` is `@[zig_unfold]` (Mem/Lemmas) but fsym's rule match on `Zig.tick` fires first in the repro; keep `tick` opaque in fsym_norm when the emitter (L8b) inserts `callM tick`.

<a id="row-fowned-bridges"></a>
### #fowned-bridges Step through the WP.liftMem_fowned* / callMC_fownedS bridges

Status: **open**. Requester: coordinator.

Note: Task02 nested-frame follow-up: closeEntail resolves every fresh frame occurrence before constructing its final AC proof. The first independent head receives the exact remainder and later independent heads receive emp; repeated, source-owned and already assigned heads are checked without assignment. Applied fresh heads use the existing bounded constant-abstraction pattern. The frame transaction restores metavariables and arithmetic caches together, and final AC reconstruction cannot infer a frame from a source atom. SepAuto.Updates checks the ordinary caller-contract path, bare/applied/dependent frames, shared-head refusal, explicit frames, empty remainders, source aliases, genuine False residuals and explicit kernel checking of completed direct EUpd proofs. This is a bounded planner correction, not global backtracking or heap contraction. Full TLS/Leak and client/bridge retirement remain open; the separately tracked current-context caller-proof transport must land before claiming the unchanged TLS exit walk.

Progress: part 1 (codex/fsym-fowned): the WP walk takes a thread's own stack block before its spawn through the registered `WP.liftMem_fowned` segments: allocation, field pointers (`Reaches.bauth`: the block's size from its extent), stores at byte offsets (`FTotalTriple.storeBytesAt`, Int offsets as generated code writes them), closed sizes of encodings (`reduceClosedSize`, kernel evaluation; closed side goals by `decide +kernel`); regression sep-auto WP `block_fields`; on Sync/Mutex `main` the walk reaches the spawn. Part 2 (codex/fsym-fowned2): the protocol's start at the spawn, so each `main` is one `fsym` call from `FOwned.start0_facts`: facts of a step's run (`@[fsym_run]`, `wpRunFacts`: `store_runFacts`, `alloc_runFacts`, `allocStack_runFacts`, `ptrProject_runFacts`, `load_runFacts`, `load_clocksLe`; a caller's run lemma such as `inv_spawn`), `inv_start` backwards with unknowns (`assnByHyp` unifies atoms up to unfolding), the child's ghost value from the protocol's `init` (a projection reduced, an equation that assigns the unknown), `inv_of_box` forwards (`wpForwardEx`: an `∃` conclusion at a stop), `wpAssumptionArgs`, `numAliases` (ThreadId), Boolean facts in `fieldEqs`, a conjunction's first part again after its second fixed an unknown; the hand bridges of Sync/{Mutex,Handoff,SnapshotCache} and Threadsync/{Mutex,Handoff} `main` are gone; regressions sep-auto WP `run_facts`, `thread_bound`, `same_pred`, `bool_case`, `and_retry`, `main_start`, `main_start_ex`. Open: the hand bridge sites of the other clients (Atomics/{MessagePassing,Relaxed,Stack}, Cancel/Group, Detach/Worker, Iogroup/Counter, Sync/{Cond,RwLock,RwLockSnapshotPair,SemCounter,Semaphore}, Threads/{Counter,Disjoint}, Threadsync/{Cond,WaitGroup}, tests sep-auto Threads, spawn-failure Group/Pair, thread-locals Counters), then the CM-form bridges and the alloc FTT ofSeq forms in Block.lean. Threads/Disjoint (PR #621): the post-join tail (two loads, the add, four frees) is one fsym call; the allocation/store prefix of main_spec still uses the hand bridges. That call passes `Array.size_setIfInBounds` (not registered in fsym_arith, so thread-count facts after a join need it) and `joinedAll_of_threads` (no fsym attribute transports a thread-only hypothesis across a step; Sync/{Mutex,Handoff,SnapshotCache} and Threadsync/{Mutex,Handoff} pass it the same way) as hints; both are open. Task 18 library follow-up (2026-10-19, change PR #461; approval PR #390 https://github.com/riventic/air2lean/pull/390#issuecomment-6259257096 and https://github.com/riventic/air2lean/pull/390#issuecomment-6260745106): the existing allocation/store run facts now expose the returned old block index, one-block allocation growth, store block-count preservation, and unchanged current/threads/atomics/waiters/woken/groups/clock count. All 19 positive sep-auto WP controls pass, including strengthened run_facts, two_blocks and two_blocks_loop through the existing WP.loop body inference; no engine change or missing generic-loop rule is claimed. Iogroup/Counter remains open: its unchanged main_spec diagnostic walks both allocations, owned projections 16/20 and all four initialization stores, then stops before the initial protocol invariant is admitted. wpForwardEx needs the invariant constructor's resource atom up (bytesAt gPtr ?A' 16 .stack ?bg), but the current atom uses the allocated pointer with block m_after_first.blocks.size, whose equality to 1 uses FOwned.start0_facts (no blocks at start), allocation growth and store block-count preservation together; the allocation facts alone allow arbitrary initial block counts. assnByHyp attempts only definitional matching when an atom contains any unknown witnesses; it uses proveEq only for a fully determined atom, so the known pointer equality is not used while inferring address/bytes. This mixed-atom match is the exact remaining step; later fixed-body matching is not isolated. The full extent is preserved (bext is bauth with Frac.one). The remaining clients, bridges and retirement conditions stay open; this library follow-up retires none. Follow-up from coordinator review https://github.com/riventic/air2lean/pull/461#issuecomment-6265159666 (not implemented in this PR): registered WP.liftMem_fowned in ZigLean/Sep/Full/ThreadOwned.lean currently forwards only current and threads from FStepIn. A load after alloc/store loses the groups equality in the coordinator's control; load_runFacts forwards only blocks. Forward the groups, woken, clocks.size and waiters equalities, plus the existing FStepIn.atomics AMap relation, through the generic wrapper for every MemM step, rather than adding per-primitive copies. This does not assert atomics equality for arbitrary steps: atomic stores can change that state. Keep operation-specific atomics equalities where their semantics justify them; the per-primitive current/threads conjuncts are redundant and can be removed with the generic follow-up. The two_blocks/two_blocks_loop controls and private Counter diagnostic select the final allocation with FTriple.allocStackDrop 16 8: this size/alignment hint is layout-sensitive, so review its generic mode-selection boundary before relying on it in migrated clients. These wrapper and hint follow-ups remain open and add no code to this PR. Task18 generic wrapper follow-up (approval https://github.com/riventic/air2lean/pull/461#issuecomment-6265159666): WP.liftMem_fowned and the existing total wrapper now forward the same actual FStepIn hF m m' alongside the ownership post and the guaranteed current/threads/waiters/woken/groups/clocks.size equalities. Atomic transport remains the exact frame-indexed existential AMap relation, not arbitrary atomic-array equality. All 28 explicit narrow callbacks are adapted without changing client statements. Four forwarding WP controls and the actual direct-caller modules compile. This implements only the generic-wrapper slice; Counter, mixed-atom matching, the layout-sensitive Plain/drop boundary and all last-user/client retirement conditions remain open. Task18 mixed-atom matcher follow-up (approved https://github.com/riventic/air2lean/pull/461#issuecomment-6278476415): the existing assnByHyp first preserves its whole-context original search, then uses existing matchArgs plus a checked whole-atom proveEq for mixed unknown witnesses. Source occurrences are indexed and transported by typed congruence, so identical atoms retain multiplicity and one occurrence can be rewritten without changing another. Matcher candidates and whole-hypothesis refusals restore the same-start Meta state and existing five arithmetic cache fields; actual main's public fsym entries already prepare the arithmetic context before the walk. This is a finite matcher boundary, not a global repair of proveEqGoal internal restore paths. Eleven identical canonical WP controls were checked against old main8bb and the candidate: four old refusals (single-occurrence rewrite, mixed duplicates, Counter-style initial-index equation, failed-first/later-valid candidate) now pass, while old-priority and wrong pointer/address/bytes/resource/multiplicity controls remain passing. The unchanged Counter and all 409 official ROOT targets compile. The real Counter migration still needs start0_facts' zero-initial-block fact together with allocation/store counts; no empty-memory seed or new client proof is added. The wrapper-forwarding follow-up (#551) is merged. Actual client migrations, Plain/drop mode selection and every last-user/bridge retirement criterion remain open; no row closure or legacy retirement is claimed. Task18 actual-main Counter diagnostic (2026-11-04, after merged #551/#555 at b8b302c5): an unchanged-statement one-fsym candidate seeded real FOwned.start0_facts and selected only the final 16-byte allocation with existing FTriple.allocStackDrop 16 8. The actual module walk passed both allocations, owned projections and all initialization stores. Supplying existing WP.loop/spawnInv/spawnPost/loop13_body still refuses the fixed loop-body contract: the command uses a group pointer with block m_after_first.blocks.size, while loop13_body uses gPtr (block1), although the context contains the checked allocation equation m_after_first.blocks.size=1. A documented trace isolates Auto.wpRule command matching (unifyKeyed) refusing this non-definitional contextual equality; WP.loop itself unifies, then its fixed-body step remains. This is fail-closed incompleteness, not a soundness finding or absence of a generic loop rule. Recommend general kernel-checked contextual command-argument equality transport before WP contract matching, preserving speculative rollback and unknowns; reject per-client pointer rewrites or wrapper proof walks. Initial spawnInv/resource inference and subsequent await/join/free obligations remain unqualified. The three failed candidates' original source snapshots, guard reports and full logs were preserved before worktree archival, on the maintainer's development host only (not reachable from a checkout or CI), at `~/.cache/air2lean/handoffs/task18-counter-blocker-20261104/` (original 39-file manifest `ea4825b7d2a6d4ec5423eb8a2701ba0646d16ba62ddc80b077aa48e1d0f27baf`; separate `ready-phase/manifest.json` `92768308550700834272f136a1b9fa45c6359807323003be170f2ce323572331` covers five further files). The later `~/.cache/air2lean/handoffs/merged598-cleanup-20261104/` supplement (manifest `81a359910dc8896d11643814ed658617459c43358bef178f2cba29bb88e36622`) references those retained files. PR #598 records the measurement (the candidate, the refused contract and the equation); it and this row are the public account of the obstruction. No engine change, new premise, weakened statement or failed proof is committed, and the working Counter source of that date was restored. Counter's proof has changed since, so the diagnostic describes the 2026-11-04 source; a re-measurement starts from the current Counter statement and re-checks whether the command-argument mismatch still occurs. This row and all client/bridge/legacy retirement obligations stay open.

Request: fsym should step through the WP.liftMem_fowned*/callMC_fownedS bridges (~20 hand call sites) so the 4 remaining alloc FTT ofSeq forms in Block.lean can be deleted (#329 body has details).

<a id="row-ofseq-one-liners"></a>
### #ofseq-one-liners Seven remaining hand ofSeq one-liners

Status: **open**. Requester: coordinator (critic run 9).

Progress: PR #352 (merged 2026-10-15) deleted the term-level copies in Block.lean and Local.lean; one remains: `FTTotalTriple.storeBytes_bytesAt` (ZigLean/Sep/Full/Ops.lean, section OwnedBytes: `ofSeq` plus `ThreadLocal.storeBytes`). Triage 2026-11-24: still there, and not deletable yet. Its users are the term-level thread store rules `FTTriple.storeBytesAt`/`storeAt`/`storeAt'` (ZigLean/Sep/Full/Local.lean), which the hand `WP.bind (WP.liftM_fowned …)`/`WP.callMC_fownedS …` walks call: Proofs/Threads/Disjoint.lean, Proofs/Iogroup/Counter.lean, Proofs/Detach/Worker.lean, Proofs/Cancel/Group.lean, Proofs/Threadsync/Deadline.lean, tests/roadmap/spawn-failure/SpawnFailure/Group.lean, and ZigLean/Sep/Full/ThreadTls.lean. `fsym` already applies the sequential rule in a thread goal itself (AutoThread), so the one-liner goes when those walks are `fsym` walks (rows fowned-bridges and errok-native); nothing to do in the engine for this row.

Request: 7 remaining hand ofSeq one-liners (Block.lean:378/383/391, Local.lean:164/169, Ops.lean:664/671) -> AutoThread providers, then delete.

<a id="row-stack-child-budget"></a>
### #stack-child-budget A spawned thread's stack budget, reserve and sp token

Status: **open**. Requester: stack-region lane (codex/stack-pr5).

Progress: main's budget, the token rules, cur t and its thread rules are done (Full/Stack, Full/Init run_init_stack, FOwned.noCur); open: the model side. Triage 2026-11-24: unchanged. `Mem.reserveAt?` (ZigLean/Mem/Basic.lean) is called for thread 0 only (`Mem.withStack`, Full/Init); no fork or clone path reserves a child's stack, so a spawned thread still has no `sp` token. A model change (memory model, premises STK-01/02), not an fsym rule: needs its own lane.

Request: `Thread.forkWith`/`Os.Linux.clone` give a child no budget (MM-18 step 5): a spawned thread has no stack token, so its stack pushes are plain-mode only. Needed: the child's budget at fork (environment parameter first, `SpawnConfig.stack_size` later) with its reserve (`Mem.reserveAt?`; no fit: `SystemResources` where the spawn policy allows a failure, else `.stackOverflow`), the reserve released at thread end, the lifetime cells reserved up front; then a spawn rule that hands the child `sp c S_c k_c` (with `StackAuth` of the forked memory) and `FOwned.start` with a budgeted main (`sp 0 S 0` in main's part).

<a id="row-stack-wp-cur"></a>
### #stack-wp-cur The WP walk hands cur t to a thread's segment (WP.liftMem_fownedCurS)

Status: **open**. Requester: stack-region lane (codex/stack-pr5).

Progress: the rule exists (Full/ThreadOwned `WP.liftMem_fownedCurS`), not registered. Triage 2026-11-24: unchanged and blocked on row stack-child-budget: no protocol client has a budgeted thread (only main gets a budget, and no protocol proof starts from a budgeted main), so there is no walk to register the rule for or to test it on. Registering it now would add an `@[fsym]` WP rule that every WP walk tries with no user.

Request: fsym's WP backend applies `WP.liftMem_fowned` (@[fsym], AutoWP) with the segment's precondition the thread's part; a segment that pushes a stack block from a budget needs `cur t` (`FTTriple (Pa ⋆ cur t) x (fun a => Qa a ⋆ cur t)`). Register `WP.liftMem_fownedCurS` (or a `liftMem_fowned` form of it) once a protocol client has a budgeted thread (needs row stack-child-budget for any thread but main), and walk such a segment.

<a id="row-pick-bind"></a>
### #pick-bind Pick-bind rules: bind rules over pick >>= op >>= g

Status: **closed**. Requester: CSL (#19, #20) / coordinator.

Historical note: DONE: PR #352 (merged 2026-10-15) registered `CTriple.weakCasPtr_bind` as `@[fsym]` (AutoConc.lean ~363); `publishWeak_spec` and `publishWeak_frame` are a bare `unfold publishWeak; fsym`

Request: fsym pick branch (Auto.lean ~4410) should also try @[fsym] CTriple rules stated on a pick-bind sequence `pick f >>= fun c => liftMem (op c ..) >>= g` (needed for weak cmpxchg choice 1). Coordinate with the CSL lane, which may write the rule first.
- CSL #20 (2026-10-14): the rule exists on codex/csl-s4-followups: `CTriple.weakCasPtr_bind` (ZigLean/Sep/Full/AtomicRules.lean,
  end): `CTriple (aptsE p v) (pick (weakCasPtrCount 8 p v) >>= fun c => liftMem (cmpxchgWeakPtrAt c succ fail 8 p v new) >>= g) S`
  from `hn : CTriple (aptsE p new) (g none) S` and `hs : CTriple (aptsE p v) (g (some v)) S` (side triples, not facts). Not
  @[fsym] yet. Regression sep-auto/Conc publishWeak_spec applies it by hand (WORKAROUND comment); when the pick branch tries
  pick-bind rules, register it and make the regression a bare `fsym`.
- CSL #20 (2026-10-14) CORRECTION: NOT a flake. The one failure of sep-auto Views `fact_left` ("unknown metavariable"
  at `fsym_entail`) in the S4 gate ran against a stale Auto.olean right after a merge (check.sh does not build);
  green once built. No engine issue. (Lesson: build before running checks after a merge.)

<a id="row-allocator-creation-admissibility"></a>
### #allocator-creation-admissibility Bind allocator creation admissibility to the visible instance claimed

Status: **open**. Requester: Task10 allocator-creation soundness review.

Note: Existing family/proof-binder controls remain in Fixture.lean. AllocatorApplications.lean now kernel-checks225theorems and passes actual extraction assertions for exact/mismatched dependent arguments, False/Holds/scoped lets, local type aliases, higher-order/polymorphic forwarding, direct projections, type/conclusion indices, raw recursor branches and unknown callbacks. Named foreign creation diagnostics identify zero-based contract argument positions, including the [2,0,1] visible-role mapping; a direct admitted spec0 cannot mask hidden spec1. Memo identity retains exact local scope, closed expression and pending arguments/projection context. Full proposition-alias arity and checked projection-lambda authentication prevent speculative premises and duplicate holder scans. Unsupported parameterized type-valued projector cases conservatively reject; fresh applications remain unbound until actual created-result binding. Dynamic acceptance still requires the real fsym-produced FAdmit exact-argument versus differing-argument pair (coordinator PR400 comment6214104509); arbitrary local Holds/False cannot bind it. The independent Page constant-precondition companion does not implement that future engine hook. No new judgment or tactic. Arena creation remains a subsequent instance obligation.

Progress: Maintainer chose exact applied-argument admission (PR400 comment6209913710, 2026-10-16). Only an exact original root FAdmit hypothesis or closed checked let binds parameter-dependent admission; False/Holds contexts do not suffice. Native sequential/concurrent Page creation and actual PageLinux.mem0 admission compile for every placement and arbitrary input stream. The preserved183-theorem/73-module audit and missing-companion controls retain their original source bindings; the main3d4 changed-root refresh passes197theorems and clean complete proof/type closures for all new native/Page helpers. Unused per-start wrappers were removed after PR434 MAIN. An actual187-theorem application audit exposed a draft memo collision that skipped let/lambda bodies; original evidence is preserved. The repaired scope/context-aware collector passes a fresh225-theorem kernel audit and all application controls, including exact direct/let/projection positives and mixed admitted-zero/unadmitted-one rejection. These are metadata controls, not kernel-unsoundness evidence or real FBA acceptance. After actual PR477/397 MAIN, native existing FStepIn.bumpAllocs/push bodies preserve both original statements. Source8f1eff842 on main68b8 passes fresh9/17-root kernel audits, raw sequential/concurrent Page complete BODY+TYPE closures9128/9232nodes with no legacy judgment, Strength or step adapter, exact companion positive/absence controls and strict17nonruntime/zero skips/source gaps. All direct Mmap importers compile; historical failing raw-closure evidence remains separately bound. Real FBA creation, exact fresh-result binding, ListsPage client-root coverage and the paired real producer/checker gate remain open. F2 require-fixed remains nonzero until real positive FBA AND Page acceptance are wired. No Auto/registry change, hand seed or per-FBA facts lemma; F2 is not fixed.

Request: Keep the existing FTotalTriple/FAdmit framework. An existential nonvacuity witness for a parameterized creation theorem does not establish admissibility for every visible instance: admissionFamilySpec n has own = lift(n=0), a total creation triple from lift(n=0), and a valid witness choosing zero, while FAdmit(lift(1=0)) is impossible. Retain the actual applied visible contract arguments and require checked FAdmit of the creation precondition at those exact arguments. A parameterized client carries that same admission predicate, not a second hand-stated domain. Derive actual arguments/resources from translated initialization with general fsym and start-memory rules; PR409 owns generic struct encoding/splitting support. Do not require admission for invalid raw pointers, silently select one convenient family member, erase impossible or dependent premises, hand-write client admission walks/seeds, or weaken the contract.

<a id="row-admission-at-state"></a>
### #admission-at-state Expose exact FAdmit side goals from the currently held full state

Status: **open**. Requester: Task10 / coordinator PR400 comment6211941344, 2026-10-16.

Note: Coordinator decision https://github.com/riventic/air2lean/pull/400#issuecomment-6211941344. Current memFactsOf considers single atoms and ordered pairs and atomFacts matches exact head keys; pre_mfact is only an ordinary rule. The approved target-aware feature reuses the existing state planner instead of changing that registry. Keep unbound_admissibility fail closed until real instance evidence verifies.

Progress: APPROVED general engine feature; no existing hook. PR409, fsym part2 and arena-retain are on main3d4. Implement as a separate fresh-main small engine PR, without stacking/copying those branches. The independent native Page global-start companion uses existing Init/At rules and a constant precondition, so it does not supply this target-aware side-goal feature. Dynamic FBA initializer/fresh-result admission and the real paired producer/checker regression remain pending. Source/API analysis is not a new kernel-checked failure of a translated FBA proof; no Auto edit has been made.

Request: Add ordinary library lemma FAdmit.of_holds with exact goal Holds m r rF -> (P ⋆ R) r -> m.FSeq -> FAdmit P. When existing fsym encounters FAdmit X as a contract-use side goal, plan X ⋆ ?R against the CURRENT held assertion using the existing planner and frame rule, retaining the actual dependent arguments and context. Add a sep-auto regression with actual state/frame and mismatched-argument rejection. After this feature reaches main, require a paired real contract-call regression: fsym-produced FAdmit(P actualArgs) through FAdmit.of_holds must be accepted by the existing extractor at exactly those arguments, while admission for differing arguments and arbitrary local Holds/False contexts must reject. This producer/checker integration gate is required for dynamic initializer-dependent instance acceptance (coordinator PR400 comment6214104509); an independent constant-precondition Page global-start proof does not discharge it. No wildcard MemFacts, new registry, judgment, tactic, proof template, per-allocator facts lemma, fabricated seed or permissive claim-gate fallback. Implement only on main after PR409, fsym part2 and arena-retain have landed; do not stack or copy those branches. F2 remains open until real FBA/Page acceptance and all binding controls pass.

<a id="row-conc-base-owned"></a>
### #conc-base-owned Direct full-state ownership facts and pure concurrency vocabulary

Status: **closed**. Requester: Codex Task 01 / L12.

Historical note: FOwned.legacy and both applications of the legacy Owned rules are removed; full-state fork/join use generic memory, heap and access-clock facts. Conc.Base contains pure vocabulary. LocsKeep and its consumers remain legacy-to-retire in Conc.LockBase and the lock modules; BlkStep, Keep and Grows also remain legacy. The legacy Owned.fork/join proofs still duplicate facts now available from Conc.Base.Threads and should reuse them in the follow-on retirement work. Stage D-d (branch claude/legacy-chain): Conc/{LockBase,Lock,LockRules,Word,Csl,Own} are deleted with LocsKeep, BlkStep, Keep, KeepK and the legacy Owned rules; nothing was restated, no consumer was left. LEFT of this row: `Grows` (ZigLean/Conc/Lemmas.lean, used by Proofs/Atomics and idle-loops) stays `legacy-to-retire`.

Request: Task 01 stopped because Full/ThreadOwned derived fork/join through the legacy Owned judgment from Conc.Csl. PR #390 records the coordinator's approval to replace that dependency with generic memory/heap/access-clock facts, derive the existing FOwned rules directly, and relocate pure vocabulary into Conc/Base. Owned remains in the retiring layer; WP.liftMem_setTls remains on the WP side. This is distinct from fowned-bridges, which concerns fsym stepping through WP.liftMem_fowned* and remaining ofSeq call sites.

Deletion plan: Closed 2026-11-25: the maintainer re-statused `Grows` `target` (memory-model vocabulary, the stability condition of Proto.WP invariants, a field of the target structure GrowsAt), so nothing is left to retire; the plan below was what the row waited for. Left after the legacy-chain deletion (LocsKeep, Conc.Csl and the legacy Owned rules are gone): retire `Grows` in ZigLean/Conc/Lemmas.lean by restating its users (Proofs/Atomics, idle-loops) on the full-state facts, statements unchanged, then close the row. Original plan: Retire LocsKeep through the existing FStepIn/RestStep machinery and restate its lock consumers on FStepIn without weakening their contracts. Reuse the generic Conc.Base.Threads facts in the remaining legacy Owned.fork/join proofs while that layer remains, then delete those rules with Conc.Csl. If the lock migration needs a contract change, stop and post the exact obstruction with a counterexample for the maintainer. Keep LocsKeep legacy-to-retire and every real consumer in the structural gate until actual retirement.

<a id="row-thread-loop"></a>
### #thread-loop Loop rule for a Zig.loop in a thread (FTTriple)

Status: **closed**. Requester: lists (aebd7d147de788626).

Historical note: DONE PR #319 (codex/fsym-thread-loop: Full/ThreadLoop)

Request: the thread backend has no loop rule for a `Zig.loop` in MemM. The tutorial needs `FTTriple (list X hd xs) (reverse hd) (fun r => list X r xs.reverse)`; `fsym [reverse_loop]` (FTotalTriple via loop_ghost, Proofs/Lists/Linked.lean) stops at `StateT.run (loop reverse.loop6 ...)`. Wanted: FTTriple.loop / FTTotalTriple.loop_ghost (TLogic loop rules, same invariant), or ThreadLocal of `loop` from the body's locality under an invariant.

<a id="row-errok-native"></a>
### #errok-native WP walk of raw MemM steps in a partial protocol: the error leaf (Proto.ErrOk) from library *_native facts

Status: **open**. Requester: S4 (audit soundness-2026-10-14) / critic run 15.

Progress: ThreadLocals.Leak now walks main and the worker with fsym. Full ownership of the slot transfers at spawn and join, and TLS exit supplies the dead-block knowledge for the non-returning load. The remaining raw-memory walks still need error discharge.

Request: Since S4 a partial protocol's step may throw only errors at which the native program stops (`Proto.ErrOk`: `nativeStops` or `.stackOverflow`). A step through an ownership bridge (`WP.liftMem_fowned*`, `callMC_fownedS`) gets this from its thread triple, so `fsym` walks need nothing new. The protocol mains that step over memory the invariant describes directly (raw `WP.liftMem`/`WP.liftM`/`WP.callMC`, no `FOwned`) are hand walks, and each step passes `ErrOk.of_run rfl <fact>` with a library outcome fact (`alloc_native`, `store_native`, `free_native`, `load_native_of_decode (Decodes.of_curBytes …)`, `atomicStoreAt_native_single`, `atomicLoadAt_native_single`, `futexWait_native_of_curBytes`, `tlsEnter_native`, …) whose premises come from the invariant. Wanted: `fsym` walks these mains (raw `liftMem` steps as WP rules), solving the error premise by `ErrOk.of_run` with the library `*_native` facts as side-condition rules and the invariant's facts as their premises. Also: `WP.liftMem_liftR` does not unify with `ConcM.liftMem (StateT.lift boom)` for a user `Result` constant (trace: `WP rule @WP.liftMem_liftR: command`), so its `herr` premise is not exercised by any walk.

Workaround sites: `Proofs/Atomics/Relaxed.lean`, `Proofs/Cancel/Group.lean`, `tests/roadmap/futures/Futures/Proofs.lean`

Deletion plan: when fsym walks raw liftMem steps of a protocol main and discharges `Proto.ErrOk` from the library `*_native` facts, replace the hand `WP.bind (WP.liftM (ErrOk.of_run rfl …))` chains in the workaround sites with `fsym` and delete the explicit `ErrOk.of_run` arguments; the invariant facts (`flag_single`, `flag_vals`, `status_bytes`) stay as the proofs' invariant.

<a id="row-premise-runtime-fallback"></a>
### #premise-runtime-fallback Conservative runtime-source premise fallback

Status: **open**. Requester: Task 04 premise attribution / coordinator.

Note: Coordinator decision: https://github.com/riventic/air2lean/pull/418#issuecomment-6214104038. This records an assurance-tooling approximation, not a new proof judgment, tactic or per-client exception.

Progress: PR #419 restores conservative source estimates without premise reductions. Declaration-level precision remains separate from this repair, tracked by draft PR #418 and its future fresh-main precision split.

Request: Please add an engine-ledger row (slug id, e.g. `premise-runtime-fallback`), open, citing the precision PR as the plan, and label the tutorial additions as conservative estimates, as you propose.

Workaround sites: `scripts/premises.py`, `tutorials/allocation-failure/README.md`, `tutorials/concurrent-clients/README.md`, `tutorials/cross-target/README.md`, `tutorials/external-contracts/README.md`, `tutorials/first-proof/README.md`, `tutorials/generic-containers/README.md`, `tutorials/memory-safety/README.md`, `tutorials/mutable-arrays/README.md`

Deletion plan: Track replacement in https://github.com/riventic/air2lean/pull/418 and its fresh-main precision split. Remove broad runtime-source token attribution and the corresponding conservative tutorial additions only as reviewed family-complete declaration attribution replaces them, with fresh kernel-checked dependency graphs and source fingerprints. Every modeled semantic route needing a removed premise must reach an authenticated carrier; unresolved, new or changed routes retain fallback. A reachable carrier absent from the coarse baseline is a hard error. Regenerate the index through the official pipeline, update the exact tutorial premise lists and run scripts/tutorials.py lint, validate retained-premise and dropped-premise controls, and remove resolved workaround sites. Keep this row open while the broad fallback remains.

<a id="row-current-thread-subst"></a>
### #current-thread-subst A substituted `m.current = t` breaks the caller's rule terms (kernel type mismatch)

Status: **closed**. Requester: STD-05 step A (codex/std-retire-futex-rules, PR #437).

Historical note: closed 2026-11-24, no longer reproduces (the fixing commit was not identified): the `subst hc` before `fsym` is deleted from SepAuto/WPOsFutex.lean `event_wait`, which passes `hc : m.current = t` to `FEvent.wp_osWait` again and is the regression. A caller's term that is a `fun` over replaced hypotheses is still not mapped: row 27.

Request: `fsym [r]` elaborates the caller's rule term `r` in the goal's context, then `destruct` substitutes a hypothesis `hc : m.current = t` away (`t := m.current`). A rule term that took `hc` (e.g. `FEvent.wp_osWait hE rfl hg hgo hc hi hlive`, whose premise is `m.current = t`) is then applied at the substituted type, and the kernel rejects the proof ("application type mismatch: argument has type m.current = t but function has type m.current = m.current → …") instead of `fsym` re-elaborating the term against the substitution (`refreshUser`, `substs`) or failing cleanly. Wanted: `refreshUser` maps the caller's terms through every substitution of the run, including one that eliminates a variable a term's argument mentions.

<a id="row-word-family-views"></a>
### #word-family-views A word's plain rules are reached only under the word's own head

Status: **open**. Requester: arena-retain (coordinator review of #446).

Progress: open (workaround: 14 instances)

Request: **The plain-access rules of an owned word are stated once, for `tptsE p tg v` (`AtomicPlain.lean`), but `fsym` cannot reach them from the words `aptsE`, `apts` (`tptsE` at `some (p.off.toNat, 8)`, definitionally) and `wptsE`, `wpts` (`∃ tg, tptsE p tg v`) through views.** Tried on codex/arena-engine: the five `tptsE_*` rules `@[fsym]`, the views word → `tptsE` and `tptsE` → word `@[fsym_view]` (the existential one as `FAssn.ex fun tg => tptsE p tg v`), no instances. A store at an offset next to another word of the block fails: in `aptsE p x ⋆ aptsE (p.add 8) y`, at `store 8 (p.add 8) a`, `regionStoreAdd` is tried before `tptsE_store` and notes `up (regionIn p ?A ?S ?K ?a ?bs)` as wanted before `tptsE (p.add 8) ?tg ?v`; `viewAtoms` takes the wanted atoms in that order and gives both words of the block the one-way region view (`aptsE_view`), so the store goes on over regions and the return's `aptsE p none` has no atom (the tag is lost). Probe of 15 cases: the same for a store of a value, of a packed struct and of bytes (`storeBytes_region`) at `p.add 8` into each word, a load of an `Option Ptr` from a `wptsE`, a packed load from `apts`/`wpts` (`regionLoadWrittenAdd`, heartbeat limit) and a load after a store into an `aptsE` (12 of 15 fail; only the `BitVec 64` loads from `apts`/`wpts` and a `BitVec 64` store then load into a `wpts` pass). Needed: `viewAtoms` applies a view that loses nothing (one whose converse is a registered view: word ↔ `tptsE`) before a one-way view (a word as a region), whichever wanted atom comes first; or the rules of the atom that owns the target before the region rules (#57). Workaround: each word has the family's rules under its own head, `<word>_<rule>` (`aptsE_load`, `aptsE_storeBytes`, `aptsE_store`, `apts_load`, `apts_store`, `apts_loadPacked`, `apts_storePacked`, the same for `wptsE`/`wpts`), each one to three lines from the `tptsE_*` rule.

Workaround sites: `ZigLean/Sep/Full/AtomicPlain.lean`

Deletion plan: once `viewAtoms` prefers the views that lose nothing (regression: the offset cases `store_beside_*`/`load_beside_*` of `tests/roadmap/sep-auto/SepAuto/AtomicPlain.lean` pass with only the `tptsE_*` rules registered), register `tptsE_load`, `tptsE_storeBytes`, `tptsE_store`, `tptsE_loadPacked`, `tptsE_storePacked` as `@[fsym]`, add the views word ↔ `tptsE` (`@[fsym_view]`), register `tptsE_view`, a `facts_tptsE` and `OwnsPtr.tptsE` as a provider, and delete the 14 instances and `wptsE_of`.

<a id="row-fold-recursive-pred"></a>
### #fold-recursive-pred Fold a recursive user predicate to match a call rule's precondition instead of unfolding the callee

Status: **open**. Requester: chore/l4-controls (PR #449, critic 27).

Progress: open (no workaround: ListsPage's right client is `Lists.Client.buildThenFree [7]`, proved by the library theorem)

Request: A client `match ← push a none 7 with | .error _ => pure () | .ok p => freeAll a (some p)` (from `I.own ⋆ (fees I φ 1 ⋆ vtR vtp fns.toList) ⋆ plain` back to itself) is not walked by `fsym [push_spec ctx vtp fns I e φ none 7 hfit h, freeAll_spec ctx vtp fns I e φ (h := h)]` (Proofs/Lists/Alloc.lean). After `push`, the state holds the new node `node I φ p 7 none` as its unfolded atoms (`bclaim`, `bshare`, `regionIn`, `I.tok`, `pts p 8 none`, `pts (p.add 8) 4 7`); `freeAll_spec`'s precondition is the recursive list predicate `list I φ (some p) [7]` (`Lists.Linked.list`: `∃ q, ⟪q = none⟫ ⋆ node …` for one item). `fsym` does not fold the atoms into `list I φ (some p) [7]` to apply the call rule; it unfolds `freeAll` and stops at `StateT.run (loop (freeAll.loop5 ⟨ctx, vtp⟩) freeAll.again5) { p := some p }` (unsolved goal, no loop rule chosen). Wanted: when a call's rule has a precondition that is a user predicate (a recursive `list`/`seg` instance at a concrete list, or any `abbrev`/`def` of atoms), fold the matching state atoms into it (unfold the rule's precondition to atoms for the match, as the planner does for postconditions) and apply the call rule before unfolding the callee. Reproduction: the snippet above as an `example` with `import Proofs.Lists.Alloc` and `unfold pushThenFree; fsym […]` (scratch F1.lean on chore/l4-controls).

<a id="row-seen-floor-sync-retirement"></a>
### #seen-floor-sync-retirement Finish sync multi-waiter contracts and retire retained old Word exports

Status: **open**. Requester: Task06 / PR #397.

Note: Historical foundation reports showed Zig.Full.FEvent.MStep.nextMsg, Zig.Full.FEvent.MStep.atomics, Zig.Full.FCond.MStep.nextMsg and Zig.Full.FCond.MStep.atomics reaching Zig.Conc.Word.Op, BlkStep or Conc.LocsKeep. Those reports retain their original bindings. Current source derives these helpers from actual runs and the native frame/map boundary. AMap/shapes alone cannot imply full outside-record preservation on malformed overlapping arrays; native Step.locs uses actual array equations instead. The kernel controls expand the two former obligations without importing the old record and reject changed, retired and reindexed overlapping records. Handoff invariant mathematics is factored once into native lemmas. Takeover6277249661 authorizes deleting the six unused preservation wrappers; no external retention reason was found. The residual old Word-contract roots must remain unfiltered and separately disclosed; no whole-module strict-zero claim hides them. Corrections6269584785 and6273571981 supersede after-foundation ordering6268589114: no transitional exception, native producer/consumer and shared Step/Fits retirement in this PR before READY. Source-only non-implication and ABA scenarios remain distinct from checked runtime counterexamples. Earlier decisions6264023136/6264821278 and source-only ghost-support proposal6265341146 remain recorded.

Progress: PR397 implements permanent AMap/Word floor and Fresh transport, actual native primitive producers, WordRules callbacks and Event/Cond MStep consumers. The approved joint LockWord.Step.locs cut uses its actual unchanged/first-address replacement/first-address append equation, with native first-index/full-record and new-record lemmas; every direct producer and internal locIdx result migrates together. The native modules and actual Sync/Threadsync Handoff clients compile, and malformed overlapping/duplicate-record controls check. The source/artifact-bound a0fe64d8a audit established zero registered legacy or adapter dependencies for native producer/consumer and real Handoff client paths, retaining all roots including thirteen old exports. Takeover6277249661 removed six exports with no external callers: Protocol.U_frame/U_own/keepK_of and Word.keepK_fstep/keep_lockWordStep/keep_waiters. Fresh source/artifact-bound qualification at65138df91 retains all2364 declaration roots,1703 theorem records and89 fresh kernel replays; every native producer/consumer and real Handoff client remains legacy-free, and all retained theorem statements match the prior report. Exactly seven old roots remain visible: Word.BlkStep.eq_set, Word.Op.block/fpAt/lockLoc/rest/word and FLock.Inv.wordOp. The earlier thirteen-root count is historical. Generic actual read/fork validity-history lemmas and direct FStepIn.afterAlloc fields preserve their headers. Existing Event/Cond singleton contracts and remaining old Word contracts stay open debt; this is not whole-module strict-zero, completion or reclassification. The source-only epoch-ABA schedule fact that ruling6264821278 requires first is kernel-checked: `FCond.epoch_aba` (`ZigLean/Sep/Full/CondEpoch.lean`) runs the model's actual epoch load, state RMW, weak CAS, epoch RMW and futex wake/wait ops of one round, not the mutex's unlock and lock between them (the waiter registers, the signaller posts and bumps the epoch, the waiter's futex wait returns and it consumes), proves the round's effect on (state, epoch) as `(1, 0), e -> (1, 0), e + 1`, iterates it `2^32 - 1` times, and a last signal leaves the state `(1, 1)` with the epoch back at the saved value, so the saved waiter's futex wait sleeps with its signal pending. The newest-choice op lemmas it uses (`Word.Ok.load_newest`, `rmw_newest`, `weakCas_newest`, `futexWait_newest`, `apart_run`, `Thread.futexWake_run_idle`) are general (`ZigLean/Sep/Full/WordNewest.lean`). It is a fact about op runs, not a scheduler run, and does not refute the singleton theorem. Next: the general Cond admission/accounting contract with the `< 2^32` save-to-enqueue window, then the singleton instance. The semaphore is off the one-waiter workaround (PR #575, on #599's multi-waiter `CondImpl`): `SemImpl` has no `hone`; `FSem.Inv` tracks takers (waiters back from the condition that relock the mutex) and a snapshot at `pst`, so a sleep with permits has a `pst` holder or a taker that runs (`FSem.Fits.live`); `FSem.Fits` carries the window `win` as `FCond.Fits` does, and `ioSem` proves the contract for any number of waiters and posters. `ZigLean/Sep/Full/Sem.lean` and `Proofs/Sync/IoSemaphore.lean` are no longer workaround sites. L8j (2026-11-04) split Conc/Word: the legacy-independent word vocabulary is ZigLean/Conc/Base/Word.lean, which Full/Word now imports instead of Conc/Word, so no full-state module reaches the legacy layer through it. The old Word-contract family stays in the legacy ZigLean/Conc/Word.lean, statements unchanged: Word.Op with its legacy LocsKeep field and producers, the step records BlkStep/AtomsStep/Keep/KeepK with their lemmas, and the seven old roots Word.BlkStep.eq_set, Word.Op.block/fpAt/lockLoc/rest/word and FLock.Inv.wordOp, moved there from Full/Word. It leaves with Conc/Lock (stage D-d). Stage D-d (branch claude/legacy-chain): ZigLean/Conc/Word.lean is deleted with Conc/Lock, so the old Word-contract family and its seven retained roots are gone; no retained old export is left.

Request: Complete the existing full-state Event/Cond multi-waiter contracts using caller-local seen floors, selected-subset wakes and sufficient actual broadcast counts. Derive general Cond admission/accounting over all en/ld/reg phases and finite ghost-admitted support. PR397 ruling6264821278 selects fewer than 2^32 epoch increments during save-to-enqueue, discharged by existing client cost/admission resources, with unconditional safety and the exact singleton instance. First kernel-check the source-only epoch-ABA one-round/iteration schedule fact; it is not a checked singleton refutation. Do not require every translated implementation to prove the rejected sleeping-thread liveness assumption. Keep existing client results and derive singleton/owned-ledger instances. Native-ID capacity, reservation and physical-exit accounting are the separately approved D2 change. Before READY, qualify the coherent native producer/consumer boundary required by corrections6269584785 and6273571981: actual primitive-run RestStep, actor-normalized AMap, counter, validity, history, result, exact-index and raw-block facts; WordRules callbacks; both Event/Cond MStep families; every affected Handoff client. Preserve exported Event/Cond/Impl/Handoff statements and strength. No client premise, weaker result, adapter, renamed record, reclassification or module-specific proof walk; do not hide capacity in Fits.

Workaround sites: `ZigLean/Sep/Full/LockWord.lean`, `ZigLean/Sep/Full/Word.lean`, `ZigLean/Sep/Full/WordRules.lean`, `ZigLean/Sep/Full/Event.lean`, `ZigLean/Sep/Full/Cond.lean`, `Proofs/Handoff/Protocol.lean`

Deletion plan: Before PR397 is READY, remove the obsolete Word.Op/LocsKeep/BlkStep dependency from every actual new native producer and consumer path, including the shared Fits.stable -> Full.LockWord.Step boundary. Cover preparation, load, all signed/unsigned RMW orders, strong and weak CAS including spurious failure, wait and OS-wait, every WordRules/Event/Cond consumer and retained Handoff result. Check every changed root's actual body and full type, including inherited dependencies, against fixed source/artifact bindings. The inline native Step.locs field must retain both former obligations; retained producers prove its stronger actual array equation. No AMap-to-LocsKeep conversion is allowed. The six unused Word/Protocol preservation exports identified in6277249661 are removed now, rather than deferred as frozen compatibility wrappers. Remaining Word.BlkStep/Op projections and FLock.Inv.wordOp are reported as the old Word-contract family, never as native; retire that family together with its shared legacy producer contracts after their other old consumers migrate. This boundary does not close the row: remove Event/Cond one-waiter/newest-HB workarounds only after general contracts, singleton/owned-ledger instances and multi-waiter regressions are kernel checked. Close only when all listed workarounds and retained old exports are gone and the applicable strict new-fact graph passes.

<a id="row-cond-epoch-load-floor"></a>
### #cond-epoch-load-floor The condition waiter's epoch load has a floor, so contended clients can prove the window

Status: **closed**. Requester: L10j SemCounter on SemImpl (helper SC, after #575; coordinator decision 2026-11-04).

Note: Coordinator decision 2026-11-04 (approved as fix steps 1-2, same class as #599's SigStep tightening: stronger for clients, implementations prove more, no statement weakened). The per-client bound (at most one epoch write per registration) is each client's proof, starting with SemCounter.

Historical note: CLOSED by option (a) (coordinator decision 2026-11-04, PR #631): the `FPrim.ofWords` Move step carries the lock's word invariant `L.WInv (L.pl G) m` at the state before the step; `Fits.back`/`Fits.wStep` take it and every word rule passes stopW's `hiL.w` to its callback. `U` itself cannot carry holder uniqueness, because `FLock.Fits.stable` admits a lock step of an `ok` thread to any ghost place, so `U` must tolerate two ghost holders; the pre-state `WInv` at Move gives it instead. New `FCond.ld_newest`: with `FLock.WordHB L C.Ep` before the step, an `en -> ld i e` step saves the newest epoch write (`i = size - 1`) and keeps the epoch's writes. #630's `FCond.EpHB` lemmas became the word-generic `FLock.WordHB`, `.last`, `.step`, `.lstep` (ZigLean/Sep/Full/Word.lean; review of #630). No contract statement (MutexImpl/CondImpl/EventImpl/SemImpl) changed its text; their `Fits` premise now gives a client's `kstep` the lock's word invariant before a step (stronger for clients; every implementation supplies it through the word rules). Before it, #630 gave `en -> ld i e` the load's floor in `FCond.SigStep` and pinned the registration `ld -> reg i jr`, both proved inside the library rules. Remaining: two or more registered waiters, row `cond-window-multi-waiter`.

Request: `FCond.prim` did not constrain the waiter's epoch load `en -> ld i e` (`SigStep` covered only `out -> sl` and `sl -> inc`), and `FCond.Inv.ld` asked only `i < size`, the value and write `i` before the waiter. Counterexample: A waits while B holds the permit; B posts, signals (`epoch += 1`) and unlocks; A consumes, relocks, finds count 0 and loads the epoch, saving write `0` by a ghost choice; it registers and unlocks; B relocks and posts again. After `2^32 + 1` rounds A is at `reg 0` with more than `2^32` epoch writes. So `FCond.Fits.win` (and `FSem.Fits.win` via `Fits.toC`) failed for every client in which a waiter registers again under contention (SemCounter: 2 threads, 4 posts); no invariant could bound `size - i`. It is not unsound: merged proofs stay valid, but `CondImpl`/`SemImpl` were unusable by such clients.

Deletion plan: Closed: `FCond.prim` gives the load its floor, every condition implementation proves it from `Word.Ok.load` (#630), and the step carries the lock's word invariant before it, so a client with every epoch write before the mutex's holder (`FLock.WordHB`) gets `i = size - 1` at `ld` (`FCond.ld_newest`).

<a id="row-lock-stable-inv"></a>
### #lock-stable-inv A lock step's U-stability may use the lock's invariant before the step

Status: **closed**. Requester: L8p two-lock product (LockPair.lean), review of #683; maintainer decision 2026-11-05.

Note: Maintainer decision 2026-11-05: the client gets more (the lock's invariant), and no rule or statement it relies on is weakened; every library site that applies `stable` has the pre-state invariant. Maintainer decision 2026-11-05 (option (a), L8q's obstruction 5): `stable` also gets the transfer the rule makes. With `h` universally quantified a two-lock product's `U` cannot place lock A's held resource in lock B's rest, which B's invariant needs after A's critical-section step (`FOwned.move`). Counterexample: at A's acquire take `h := {d ↦ w}` with `d` outside B's rest; the coupling is false, yet `stable` demanded `U`. Rejected: (a2) the post-step invariant (pins `h` only for a precise `R`), (b) a ghost free resource (changes `FLock.Inv`), (c) fixed footprints and (d) strict nesting only (not general).

Historical note: CLOSED in #667: `FLock.Fits.stable` takes `L.Inv G rX m` (the state before the step) beside `U G rX m`, and so do `Fits.ofLock`/`ofLockAll`'s `stable` argument. `Fits.step`/`Fits.stay` take it, and every rule that applies them passes the lock invariant it already has. `FSem.Fits`/`FCond.Fits` extend `FLock.Fits`, so they inherit it. Clients that do not need it ignore the binder. Second step, decision (a) on #693 (L8r): `stable` also takes `L.Transfer G rX m m' t p h`, the resource the step moves: without the lock afterwards `h = rnil`, a holder that stays one keeps `L.held (G t)`, at an acquire the lock was free and `h` is its resource before the step (`L.Free G ∧ L.FreeRes G rX m h`; `FreeRes` is now `Inv.rest`'s body), and at a release the free resource after the step is the old held one. `Inv.acq`/`Inv.rel` return those `FreeRes` facts, `Transfer.none`/`stay`/`acquire`/`release` build it, and every rule that applies `Fits.step` passes it; `ofLock`/`ofLockAll` and the seven client `stable` lemmas take the binder.

Request: In a two-lock product the client's `U` for lock A must stay over a step of lock B's code, and that needs B's facts such as `B.BlkOk m` (the other lock's blocks), which live in `B.Inv`, not in `U`. Without the hypothesis the product's `U` would have to repeat `B.BlkOk` and every step kind (lock, primitive, part tick, stop) would have to re-prove it, duplicating `FLock.Inv`.

Deletion plan: Closed: no workaround; the hypothesis is part of the final `Fits` contract.

<a id="row-cond-window-multi-waiter"></a>
### #cond-window-multi-waiter The condition's epoch window with two or more registered waiters

Status: **open**. Requester: L10k (review of #630/#631, 2026-11-04).

Note: Not unsound: `win` is a client obligation, so merged proofs stay valid. No client in the tree has two or more registered waiters on a `CondImpl`/`SemImpl` yet.

Progress: PARTLY DONE. Maintainer decision 2026-11-04: premise + narrow `win`. Narrowing DONE ([PR641](https://github.com/riventic/air2lean/pull/641)): `FCond.Fits.win` / `FSem.Fits.win` ask `(C.Ep.hist m).size <= i + 2^32` only for a waiter on its way to its futex wait, `reg i jr false e` with `C.qd m u = false` and `m.woken.contains u = false` (the one use, `waitEpFacts`' sleep, has both); a queued waiter, a woken one (a wake moves it from the queue to `woken` while its place stays `reg i jr false e` until its return) or one back from its wait (`sn`) is not asked, which closes the second case. With at most one registered waiter at a time a client bounds it per registration (`FCond.ld_newest`, row `cond-epoch-load-floor`). OPEN: the quantitative premise for the first case has no sound way into a proof yet. Any form of it as a fact about the protocol's states (`U`, a `Fits` field, a hypothesis on `U`) is false in the model: `U` is closed under every step the primitive admits, and the counterexample's states are reached by such steps, so a claim with that hypothesis would be vacuous. A premise on runs (an obligation on schedules) needs one of: (M1) an opt-in futex window in the model (with it, a futex wait by `t` on a word that has had `2^32` or more writes after `t`'s last access (`Mem.seen`) ends the run as a premise stop, as STK-01 does for the stack, and the sleep's `hwin` comes from the model; claims with the opt-in list the premise); or (M2) an opt-in `Proto` field whose `run_sound`/`run_safe` quantify over the runs whose futex waits satisfy the window, with `Proto.Step .wait`'s sleep obligation only under it. Both change the framework or the model: maintainer decision. Re-checked 2026-12-17 (lane c14-multiwaiter, after [PR1028](https://github.com/riventic/air2lean/pull/1028)): the goal of a long-running client with two or more registered waiters is still `FCond.Win U` (`ZigLean/Sep/Full/Cond.lean`), `∀ G rX m, U G rX m → ∀ u i jr e, C.ph (G u) = .reg i jr false e → C.qd m u = false → m.woken.contains u = false → (C.Ep.hist m).size ≤ i + 2^32`, a field of `FCond.Fits` and `FSem.Fits`; `gatePair` proves it only because `main` posts once (its `U` bounds the epoch writes by 5). No library lemma for every waiter count can give it without M1 or M2.

Request: A client with two or more registered waiters and no bound below `2^32` on its total posts (a long-running one) cannot give `win`; one with fewer posts bounds the epoch writes by them. Counterexample: waiters A and B registered, a poster P; A is not scheduled after its registration, or it reloads the epoch in its wait loop (`reg i -> reg i'` outside the mutex) keeping `i' = i`; P signals, B consumes and registers again, P signals again; after `2^32` rounds A is at `reg i`, not queued, with more than `i + 2^32` epoch writes. This is the ABA of std's comment in `Condition.signal`. Second case: under an unfair wake a queued waiter can stay queued while the others take more than `2^32` signals. Narrowing `win` to waiters not yet queued closes only the second case (A is not queued); an eventual-fairness premise gives no bound.

Deletion plan: Closes when the quantitative premise (a registered waiter reaches its futex wait before `2^32` further epoch writes) has an ID in docs/premises.md and assurance/premises.json and a mechanism (M1 or M2 above, maintainer decision) by which a client with two or more registered waiters meets the narrowed `win` and lists the premise.

<a id="row-sem-go-code-moves"></a>
### #sem-go-code-moves The semaphore's holder moves (`FSem.Go`) are not tied to its code

Status: **closed**. Requester: L10k (SemCounter over SemImpl, 2026-11-04).

Note: Coordinator decision 2026-11-04 (approved: a contract tightening, stronger for clients, no statement weakened). Not unsound before: `Go` was too permissive for clients, not for implementations; no in-tree client of `SemImpl` existed.

Historical note: DONE ([PR636](https://github.com/riventic/air2lean/pull/636)): `FSem.Go` admits `.wt` only from `.out`, `.pst` only from `.out` or from `.wt` with `S.cnt G != 0`, `.out` from `pst` as before, and staying in place. `wp_lockWt` (from `out`, new premise `S.ph g = .out`), `Fits.wp_take` (from `wt`, its `hnz`) and `Fits.wp_give` (from `out`, new premise `S.ph g = .out`) meet it through `U_pst`'s source premise; `ioSem` passes `SemImpl`'s existing `S.ph g = .out`. The per-registration bound (at most one epoch write while a waiter is registered) is each client's proof. The first is SemCounter's migration over `SemImpl` (legacy user `Proofs/Sync/SemCounter.lean` in assurance/proof-framework.json).

Request: `FSem.Go` (ZigLean/Sep/Full/Sem.lean) admits `s = .wt` and `s = .pst (C.S.hist m) clk` from any place, and `Move.hold` and the condition's steps keep the client's ghost `x`, so the count stays. Counterexample for a client `U` that must hold `win` (`S.Fits`): threads u and v, v holds the permit (count 0), u registered at `reg i` with `i` the newest epoch write, v holding the mutex in `post`. v repeats: `Move.hold` with `Go .pst`; signal (`out -> sl -> inc -> wk -> out`, one epoch write); `Move.hold` with `Go .wt`; `Move.enter` at count 0; `en -> ld -> reg`; consume a signal (`reg -> out`). Every step is admitted by `S.prim` with both invariants after it (`Inv.hold`, `Inv.enter`, `Inv.cstep`), and its start state is reachable (the poster after `MutexImpl.lock_wp`), so `U` contains the states after `2^32 + 1` rounds, where `(C.Ep.hist m).size > i + 2^32` with u at `reg i`. The real `Io.Semaphore` code never makes these moves. Proposed: `.wt` only from `.out` (wait's lock), `.pst` only from `.out` (post's store) or from `.wt` with `S.cnt G != 0` (wait's take), `.out` from `pst` as now, and staying in place.

Deletion plan: Closed: `FSem.Go` is restricted to the code's moves (stronger for clients). The semaphore rules meet it with premises their callers already have: `SemImpl`'s `S.ph g = .out`, now also a premise of `wp_lockWt` and `Fits.wp_give`, and the take's count not 0.

<a id="row-sem-wait-role"></a>
### #sem-wait-role The semaphore's wait is open to every thread, so a permit's holder may sleep at the condition

Status: **closed**. Requester: L10l (SemCounter over SemImpl, `hlive`, 2026-11-04).

Note: Coordinator decision 2026-11-04. Not unsound before: `hlive` is a client obligation, and no in-tree client of `SemImpl` existed.

Historical note: DONE ([PR639](https://github.com/riventic/air2lean/pull/639)): `FSem.wx : γ → Prop` is the client's waiting role next to the condition's `sx`, with the iff laws `wx_l`, `wx_part`, `wx_c`, `wx_s` (the lock's, the part's, the condition's and the semaphore's updates keep the role, like `FEvent.wx_set`). The role is a property of the ghost value, not of the op: a client keeps every thread it counts on to post out of it, also in `post`'s tail. `FSem.Go` admits `.wt` only from `.out` with `wx (G t)`, and `Move.enter` needs `wx (G t)`. `wp_lockWt`, `wp_cwait`, `SemImpl.wait_wp_resource` and `SemImpl.wait_wp` take `wx g`; `post` is unchanged. `ioSem` passes it on. A client names the threads that may wait (SemCounter: the client part `work k false`, not the permit's holder).

Request: `FSem.Go` admits `.wt` from `.out` for every holder of the mutex, so `SemImpl.wait_wp`'s `hlive` (a waiter's sleep at count 0 is no deadlock) is not provable by any client in which a thread that will post can hold the mutex. Counterexample (two threads, one permit held by v, count 0): u waits in `wait`, registers and sleeps at the epoch; v calls `post` and holds the mutex at `out` (after `MutexImpl.lock_wp`); v takes `Go .wt` (`Move.hold`), `Move.enter` (holds, condition `out`, `wt`, count 0), loads the epoch and registers; v unlocks (a calm lock step: `ok` cannot tell `wt` from `out`) and sleeps at the epoch. Both threads sleep, no signal is pending, nobody signals, the count is 0 and `P.inv` holds, so `hlive` would need `P.Live u`, which is false. No `U` excludes it: the client part is untouched by the lock's and the primitive's steps. Proposed: a client-chosen waiting role `wx` that `Go .wt` and `Move.enter` need.

Deletion plan: Closed: the waiting role is part of the semaphore's contract (stronger for clients, no statement weakened). Rejected alternative: a separate `SPh` place for `post`; the permit's holder would still take `Go .wt` from `out`.

<a id="row-sem-hold-rest-inv"></a>
### #sem-hold-rest-inv The semaphore holder's step keeps the rest but does not give the lock's invariant after it, so no client's rest keeps the condition's cells

Status: **closed**. Requester: L10n (SemCounter over SemImpl, `kstep` at `Move.hold`, 2026-11-05).

Note: Coordinator decision 2026-11-05 (approved on PR644). Not unsound: `FSem.Fits` is a hypothesis of the semaphore's rules, and `IoSemaphore` proves the rules against it (the contract was unusable, no theorem was wrong).

Historical note: DONE ([PR644](https://github.com/riventic/air2lean/pull/644)): `FSem.Move.hold` takes `(∃ G'', L.Inv G'' rX m')` after its `FStepIn` premise. Its three producers already have it: `Fits.move` (the same memory, `hL`), `Fits.wp_cnt` and `U_pst` (their `hL'`). `Sem.lean` and `Proofs.Sync.IoSemaphore` build unchanged otherwise.

Request: `FSem.prim.Step` by `Move.hold` keeps the rest `rX` while the memory goes to any `m'` with `FStepIn (wordR ∪ rX) m m'` and the condition words' cells equal to `m`'s only up to `Cell.norm` (which drops the block size and normalises the kind). `FStepIn` does not constrain heap contents outside the atomics and the footprint. `FLock.Fits.sub` makes every `U` imply `S.prim.Sub`, whose `(C.prim L).Sub` needs `rX = rsum (W.cellsR m') rY` with the exact cells (`cellsAt` keeps size and kind). Counterexample (not kernel-checked): a reachable state in which thread `t` holds the mutex with the condition at `out` (after `post`'s lock); `m'` is `m` with block 0's byte array one byte longer. `FStepIn` holds (threads, waiters, clocks, footprint and atomics unchanged with `σ = id`; message coverage kept, blocks only grow); the word cells are equal up to norm; `Go` stays; `S.Inv` and `C.Inv` hold after it (they read places, histories, clocks and waiters). `Sub` fails at `m'` (`rX` has the old size's cells, `cellsR m'` the new ones), so `kstep` needs `U` at a state where it cannot hold: no client can instantiate `FSem.Fits` with a state where a thread holds the semaphore's mutex. Every other step that keeps the rest has the lock's invariant after it (`FPrim.ofWords`' own-part step, the lock's steps), from which a client pins its block through the extent in the rest (Handoff `blk_of`, `cells_same`).

Deletion plan: Closed: the lock's invariant after the step is part of the semaphore's contract (stronger for clients: fewer steps for `U` to keep; no statement weakened). It does not replace the step's cells premise, which also needs `Sub` at `m` (`FCond.cells_of_inv`), not a premise of `Move`. Rejected alternatives: change the rest to the new cells as `FPrim.ofWords` does (`rX' = rsum (W.cellsR m') rY`): it needs the rest's split at the step, which `Move` does not have, and the lock's invariant after the step is still needed for the client's other cells; ask `FStepIn` to keep heap contents: a change of the memory model's step relation used by every triple.

<a id="row-sem-take-index"></a>
### #sem-take-index The semaphore's wait fixes the taken resource and the waiter's new ghost value before the call

Status: **closed**. Requester: L10m (SemCounter over SemImpl, the take, 2026-11-04).

Note: Coordinator decision 2026-11-05. Not unsound before: the fixed `T`/`gx` was only too weak for clients, and `ioSem` was the only implementation.

Historical note: DONE ([PR642](https://github.com/riventic/air2lean/pull/642)): `SemImpl.wait_wp_resource` and `SemImpl.wait_wp` take `gx : (ThreadId → X) → γ` and `T : (ThreadId → X) → FAssn`, indexed by the client parts at the take, `Y = S.xs (upd G t g)` with `G` the take's state (the one the premises quantify); `hcnt`, `hpool` and `hU` are at `gx Y` and `T Y`, the `gx` premises hold for every `Y`, and the post returns `Y`. `ioSem` proves it. `post` is unchanged. A client with a fixed `gx`/`T` passes constant functions.

Request: `SemImpl.wait_wp_resource` fixed `T : FAssn` and `gx : γ` before the call, but the pool's contents at the take depend on the other threads' steps since the call. Counterexample (SemCounter, the pool owns `n = sum X`): `T` must admit every value (`∃ v, pts n v`); thread 1 did one round (`work 1 false`), thread 0 takes `r = pts n 0` while `sum = 1`, and `P.inv` holds after it because `U` cannot see `n` (a thread's part is not `U`-stable: `FPrim.ofWords`'s own-part step admits any part; `Move.hold`'s frame leaves `n` unconstrained). Thread 0 loads 0, stores 1 and posts `rT = pts n 1`, so `post`'s `hpool` needs `pts n 1 ⊢ pts n 2`, with a satisfiable premise. No `U` makes both `wait`'s `hU` and `post`'s `hpool` provable.

Deletion plan: Closed: the index is part of the semaphore's contract (stronger for clients, no statement weakened). Rejected alternatives: index only `T` (nothing links `Y` to the state at the post); give `hU` the pool premise (`U` cannot keep facts about a thread's part); a ghost token (`Res.gh` has no user ghost state).

<a id="row-thread-store-sized"></a>
### #thread-store-sized A store of a packed struct into an owned word in a thread

Status: **closed**. Requester: arena-retain (loop66 of the retaining reset).

Historical note: DONE on codex/arena-reset-retain: provider `ThreadLocal.store_sized` (AutoThread.lean); regression `tests/roadmap/sep-auto/SepAuto/Threads.lean` (`packedWord`, `packedAtomicWord`: both fail without the provider)

Request: **A store of a packed struct into an owned word had no thread rule** (`CTriple`/`FTTotalTriple`: `wpts_storePacked` through `FTTotalTriple.ofSeq`): its `ThreadLocal` side goal had no provider, since `ThreadLocal.store_lawful` needs `LawfulEnc` (a packed struct's encoding is its bits', with none) and `ThreadLocal.store` asks for `OwnsPtr P p (Enc.encode v).size`, which the word's provider (`OwnsPtr.wpts`, 8 bytes) does not unify with. The arena's `reset` stores a kept node's new size (`Node.Size.fromInt`) into its `size` word: the rule over a region (`region_storePacked_wpts`) applied instead, through the one-way view of every word of the node's block as a region, so the `end_index` word stayed a region and the node's parts owned bytes (`bytesAt`). Fixed: `ThreadLocal.store_sized`, the store's bytes the `n` the precondition owns, with `(Enc.encode v).size = n` an arithmetic side goal after `n` is fixed (`reduceEncodeVia`).

<a id="row-final-match-greedy"></a>
### #final-match-greedy The planner's final match takes the first atom that unifies, also for an existential a later atom fixes

Status: **closed**. Requester: arena-retain (reset's retaining modes).

Historical note: After a missing final match, a single retry defers ambiguous witnesses for one pass. SepAuto.Plan checks linked witnesses, arithmetic alternatives and token reuse. All six retaining reset proofs across the stock Linux, fixed Linux and macOS arenas now use count_spec directly without a local FreeList atom or count_free.

Request: **The final match of a plan (`closeEntail`, Auto.lean "final match") is greedy**: each atom of the target is matched with the first state atom that unifies, and an assignment is never undone when a later atom then finds none. The arena's `loop66_ct` asks for `Inv66 … ⟨ok, 0, it⟩`, whose two lists unfold to `aptsE pu xu ⋆ (∃ ns, Chain CI true (ns.map NodeV.full) xu ⋆ FreeCl CI ns)` and the same for `pf xf`; against a state that holds both lists opened (`Chain … ns x ⋆ aptsE pf x ⋆ Chain … ns' x' ⋆ aptsE pu x' ⋆ FreeCl CI ns ⋆ FreeCl CI ns' ⋆ …`) the plan fails with "the state has no atom for `Chain CI true (ns.map NodeV.full) x'`": the used list's existential is already the free list's `ns` when its `Chain` is matched (inferred: its `FreeCl CI ?ns` took the free list's `FreeCl CI ns` first). With the state's two `FreeCl` atoms swapped the same entailment closes; the same shape over two opaque predicates closes in either order. Reproduction: `fsym_entail` on that `EUpd` (scratch arena-retain9/exp/GMX.lean on codex/arena-reset-retain). Needed: match the atoms whose candidates are fewest first (most constrained), or retry a failed atom first with the assignments of the atoms before it undone.

<a id="row-undecided-eq-branch-cost"></a>
### #undecided-eq-branch-cost (perf) A walk through an undecided equality branch of a computed value exceeds the budget

Status: **open**. Requester: arena-retain (loop66 of the retaining reset).

Progress: open (workaround: the limit split before the walk)

Request: **(perf)** The arena's `loop66` body computes a kept node's size `adj = (24 + v) &&& ~1` from a list's limit `v` and branches on `adj == 24` (give the node back) before the long keep path (resize in place, or a new node from the child). Walked once with the branch undecided, both list indices time out at 4M heartbeats each (one file, 428 s, 11 GB peak) and one index alone is killed at 16M (12 GB guard, 315 s); split before the walk on `v.toNat < 2` (which decides the branch) both paths of both indices take 247 s and 7 GB together. Suspected: the negative branch's fact `¬ adj = 24` (a disequality of a masked value) makes every later `omega` problem of the keep path split. Needed: the walk's cost with an undecided branch near that of the split cases (a disequality fact that `omega` does not split when the goal does not need it).

Workaround sites: `tests/roadmap/alloc-arena/ArenaSpec/Loop66C0.lean`, `tests/roadmap/alloc-arena/ArenaSpec/Loop66C1.lean`, `tests/roadmap/alloc-arena/ArenaSpecMacos/Loop66C0.lean`, `tests/roadmap/alloc-arena/ArenaSpecMacos/Loop66C1.lean`, `tests/roadmap/alloc-arena/ArenaSpecFixed/Loop66C0.lean`, `tests/roadmap/alloc-arena/ArenaSpecFixed/Loop66C1.lean`

Deletion plan: delete the `by_cases hsm : v.toNat < 2` before `fsym` in `loop66_c0` and `loop66_c1` of each ArenaSpec*/Loop66C0.lean, Loop66C1.lean once one walk of the body with the undecided branch stays within the budget.

<a id="row-per-translation-walks"></a>
### #per-translation-walks The same std code translated for several targets is proved once per translation

Status: **open**. Requester: coordinator (critic run 31, arena retaining reset).

Progress: open (workaround: each ArenaSpec*.lean repeats the statements and walks)

Request: **The arena's three translations (`AllocArena.ArenaLinux`, `ArenaMacos`, `ArenaFixedLinux`) are separate Lean modules with their own constants and types**, even where the source is the same: `heap_ArenaAllocator_reset`, `.loop66`, `.loop78`, `heap_ArenaAllocator_deinit`, `countListCapacity` are byte-identical text in the three files (diff of the `reset` section: empty), but `heap_ArenaAllocator_resetLocals`, `heap_ArenaAllocator_resetExit`, `heap_ArenaAllocator_deinitLocals`, `heap_ArenaAllocator_State` are three distinct structures and inductives, and the generated functions three distinct constants. A specification is stated over a module's own types (`Inv66 … (s : heap_ArenaAllocator_resetLocals)` reads `s.local55`; `Exit66`/`Exit78`/`Exit9`/`Exit19` match the module's exit constructors `.br65`, `.br77`, `.br8`, `.br18`; `tables` names the module's entries) and proved by `fsym` unfolding the module's concrete body, so it cannot be stated once and instantiated: there is no common type to state `Inv66` over, and no shared code for one walk. After renaming the namespaces, `ArenaSpecMacos.lean` and `ArenaSpecFixed.lean` differ only in their doc comments (17 lines), and from `ArenaSpec.lean` only in its extra M01 statements; the module-independent layer (invariant, updates, ghost part, kept nodes) is already shared (`AllocArena/Core.lean`, `AllocArena/Reset.lean`). Needed: the translator emits std code that does not depend on the target once, in a module the target translations share (target constants as parameters, ledger mechanism M10-style generic code), or a module-generic presentation of a translation (a record of its types and functions with the defining equations, which `fsym` walks and each translation proves by `rfl`), so that a specification and its walk are stated once over it.

Workaround sites: `tests/roadmap/alloc-arena/ArenaSpecMacos.lean`, `tests/roadmap/alloc-arena/ArenaSpecMacos/Entries.lean`, `tests/roadmap/alloc-arena/ArenaSpecMacos/Retain.lean`, `tests/roadmap/alloc-arena/ArenaSpecMacos/Loop66C0.lean`, `tests/roadmap/alloc-arena/ArenaSpecMacos/Loop66C1.lean`, `tests/roadmap/alloc-arena/ArenaSpecFixed.lean`, `tests/roadmap/alloc-arena/ArenaSpecFixed/Entries.lean`, `tests/roadmap/alloc-arena/ArenaSpecFixed/Retain.lean`, `tests/roadmap/alloc-arena/ArenaSpecFixed/Loop66C0.lean`, `tests/roadmap/alloc-arena/ArenaSpecFixed/Loop66C1.lean`

Deletion plan: state once, in a shared module over the generic translation, the defs and theorems that ArenaSpecMacos.lean and ArenaSpecFixed.lean (with their modules ArenaSpecMacos/*.lean, ArenaSpecFixed/*.lean) repeat from ArenaSpec.lean (with ArenaSpec/*.lean) (main's 24: `free_ct`/`free_spec`, `resize_ct`/`resize_granted_ct`/`remap_ct`/`resize_spec`/`remap_spec`, `al`, `tables`, `child_decode`, `count_loop`/`count_spec`, `Inv19`/`Exit19`/`loop19_step`/`loop19_ct`, `Lists9`/`Inv9`/`Exit9`/`loop9_step`/`loop9_ct`, `deinit_ct`, `reset_free_all_ct`/`reset_free_all_spec`; and the retaining reset's 15: `count_free`, `Inv78`/`Exit78`/`loop78_step`/`loop78_ct`, `Inv66`/`Exit66`/`loop66_c0`/`loop66_c1`/`loop66_step`/`loop66_ct`, `reset_retain_capacity_ct`/`reset_retain_with_limit_ct`/`reset_retain_capacity_spec`/`reset_retain_with_limit_spec`), and make each ArenaSpec*.lean an instance (only a walk over code that differs between translations, the patched `free` and `resize`, stays per module), once the translator emits the shared std code once or fsym walks a module-generic presentation.

<a id="row-arena-retained-capacity"></a>
### #arena-retained-capacity The retaining reset's retained capacity is not stated

Status: **open**. Requester: coordinator (takeover review of PR #468).

Progress: open (M01 register row)

Request: **`reset_retain_capacity_spec` and `reset_retain_with_limit_spec` have the same postcondition as `reset_free_all_spec` (`own (e+1) ⋆ epTok`), so they prove that both retaining modes preserve the arena's ownership contract and nothing about the capacity kept.** The internal `loop66_ct` gives every node back to the child except at most one per list (kept as it is, shrunk or grown in place, or replaced), but `Kept`'s `sz` is existential with no link to the limit `l` or to the list's capacity, and the specs forget it. Needed: strengthen `Kept` to link `sz` to `l` and the list's capacity (`capOf`), and state the retained capacity in `reset_retain_capacity_spec` / `reset_retain_with_limit_spec` (what Zig's `reset(.{ .retain_capacity })` and `.{ .retain_with_limit = l }` promise), for every translation. No statement is weakened meanwhile: docs and the README claim only the ownership contract.

Workaround sites: `tests/roadmap/alloc-arena/ArenaSpec.lean`, `tests/roadmap/alloc-arena/ArenaSpecMacos.lean`, `tests/roadmap/alloc-arena/ArenaSpecFixed.lean`

Deletion plan: state the retained capacity in `reset_retain_capacity_spec` and `reset_retain_with_limit_spec` of each ArenaSpec*.lean (after the per-translation-walks row, once in the shared module) by linking `Kept`'s `sz` to the limit and the list's capacity, then close this row and drop the 'not stated' wording from docs/alloc-arena.md (also its section Allocator identity and arenas), tests/roadmap/alloc-arena/README.md and register row M01.

<a id="row-region-end-opt-in"></a>
### #region-end-opt-in The owned-region end bound is a per-file opt-in fact

Status: **open**. Requester: coordinator (takeover review of PR #468).

Progress: open (performance opt-in)

Request: **`attribute [local fsym_facts] MemFacts.region_end` (ArenaSpec.lean, ArenaSpecMacos.lean, ArenaSpecFixed.lean, before `Inv66`) lets `fsym` derive that an owned region ends at an offset of at most `2 ^ 63` (`ZigLean/Sep/Full/OwnedBound.lean`).** The retaining reset's `loop66` additions need it for the overflow-checked sums, and it is switched on by hand per file because making it a default fact costs every other walk. Needed: `fsym` derives or demands the bound only where an arithmetic side goal asks for it (on-demand facts from the state's owned regions), so no proof opts in.

Workaround sites: `tests/roadmap/alloc-arena/ArenaSpec.lean`, `tests/roadmap/alloc-arena/ArenaSpec/Loop66C0.lean`, `tests/roadmap/alloc-arena/ArenaSpec/Loop66C1.lean`, `tests/roadmap/alloc-arena/ArenaSpecMacos.lean`, `tests/roadmap/alloc-arena/ArenaSpecMacos/Loop66C0.lean`, `tests/roadmap/alloc-arena/ArenaSpecMacos/Loop66C1.lean`, `tests/roadmap/alloc-arena/ArenaSpecFixed.lean`, `tests/roadmap/alloc-arena/ArenaSpecFixed/Loop66C0.lean`, `tests/roadmap/alloc-arena/ArenaSpecFixed/Loop66C1.lean`

Deletion plan: delete the nine `attribute [local fsym_facts] MemFacts.region_end` lines (ArenaSpec.lean, ArenaSpecMacos.lean, ArenaSpecFixed.lean and the Loop66C0.lean, Loop66C1.lean modules of each) once `fsym` supplies the owned-region end bound on demand (or as a default fact without a measurable cost).

<a id="row-l10-native-lock-step-contract"></a>
### #l10-native-lock-step-contract Native lock-step contract before semaphore resource-transfer walks

Status: **open**. Requester: L10 semaphore migration (Task 07; coordinated with L11 and Task 06).

Note: Program-walk qualification also requires a native full-state primitive-rule closure; no legacy frame-relation adapter may remain in the proof dependency graph.

Progress: open. Native invariant repartitioning is provided. #397 replaces `LockWord.Step.locs : LocsKeep` with native array equations (row seen-floor-sync-retirement). The semaphore contract and the translated clients remain.

Request: A generic semaphore fsym holder-transfer wrapper over FLock.Fits would inherit Fits.stable -> LockWord.Step.locs : Conc.LocsKeep. The complete resource can already be repartitioned natively at FLock.Inv, but adding a new Step-typed wrapper would grow the legacy proof closure. Replace the native primitive producers and their Full consumers together with permanent native frame/location facts preserving all original guarantees, including location retirement/reindexing and unaffected histories. Do not rename or adapt the legacy record, delete fields without replacement, add a premise, or hand-walk the semaphore. Task 06 PR #397 separately retires coherent Word/WordRules and Event/Cond MStep boundaries before READY; that does not by itself promise retirement of LockWord.Step.locs. The final held/outside condition-signal rule must retain a holder's complete resource. After the actual native APIs land on main, Task 07 supplies SemImpl and translated instances/clients using fsym, retaining all six SemCounter/Mailbox spec, safety and completion statements and their mutation controls.

Deletion plan: Close after native lock primitive producers and Full consumers preserve the original Step guarantees without registered legacy dependencies, the generic fsym resource-transfer and held/outside signal walks pass strict actual term-and-type closure, and Task 07's translated Semaphore/SemCounter/Mailbox migration is complete. This row authorizes no transitional code.

<a id="row-typed-region-release"></a>
### #typed-region-release Release a complete block from typed fields while preserving the native stack refund

Status: **closed**. Requester: Task14 full-state allocator client.

Note: The qualified controls release arbitrary typed word/slice fields using physical authority metadata, preserving the original stack depth. Existing substitutions not recorded by unifyBlocks can leave a stale matching hint; such hints are skipped safely, with original side proofs retained. This does not claim complete matching for every case-based size consequence. A demanded size selects or joins whole state regions and never splits one (carve whole): splitting let memcpyRegionsAll take prefixes of both buffers in Proofs/Lists/Append.lean precise_pos instead of memcpyRegions, and the walk then exhausted its heartbeats at the following free (fix-forward after PR481). Full client and legacy retirement remain open.

Historical note: Native typed-region/extent/release lemmas and approved size-aware matching use data-only hints, witness rollback, shared bounded substitution refresh, unresolved-token inference and independent original side premises. Comments6279182210/6279202049 approved active-path view progress and applied explicit-frame unification. Actual fallback whole Structs, including free_fields_stack with its exact original goal, and the full29-file official sep-auto suite PASS on f9505e4e/main578aa3b2, Auto5614ed37, guards b8bf14f3/e6cbb205. The five unchanged Proofs callers retain their earlier afc52032a/Auto f13fb21a PASS binding69afbe3b; an accepted fixed-size causal audit supports reuse, not a fresh current-source claim. Isolated A/B proved the added ordinary size attempt caused the large-state regression, so Claude6280049836 dropped fix3 and restored the whole carve function exactly to main. The separate case-fact positive remains an explicit expected failure tracked by open carve-size-probes. Fixes1-2 and all other controls remain; no cap increase, broader planner or weakened production statement. Reproduce with tests/roadmap/sep-auto/check.sh; actual report6280488414.

Request: Close by plain fsym the generic goal FTotalTriple (((up (pts p 8 e) ⋆ up (pts (p.add 8) 8 sl)) ⋆ bext b 24 .stack) ⋆ (ent t (some b) D c ⋆ sp t S (D+c))) (Zig.free p) (fun _ => sp t S D), for arbitrary e : BitVec 64 and sl : Slice, p.block = some b and p.off = 0. Reproduction: tests/roadmap/sep-auto/SepAuto/Structs.lean free_fields_stack. A typed value hides independent byte labels; actual Owns.block/Holds.bauth metadata, not a caller premise, binds these labels to the physical extent. Do not hand-walk a client, add a struct-specific free rule, drop stack tokens or weaken its resources.

<a id="row-region-memset-read"></a>
### #region-memset-read Infer a region read after a defined-value memset

Status: **closed**. Requester: Task14 full-state allocator client.

Note: The generic providers retain positive encoding size, nonnegative whole-item offset and exact fit; ordinary load alignment checks remain. Memset itself supports zero-sized/count cases. Full FBA client and legacy retirement remain open.

Historical note: Implemented by ReadsAt.regionMemset/regionMemset0 through the existing region/extraction/decode lemmas. Reproduce with tests/roadmap/sep-auto/check.sh: Region.memset_read and Region.memset_word_reads cover byte and multibyte initial/interior loads. No new provider kind or engine change.

Request: Close tests/roadmap/sep-auto/SepAuto/Region.lean memset_read by fsym: for arbitrary p,A,S,K and bs.size=4 and v:BitVec8, FTotalTriple (up(regionIn p A S K 1 bs)) (do memset 1 p 4 (some v); load (BitVec8) 1 (p.add 3)) (fun r => ⟪r=v⟫ ⋆ up(regionIn p A S K 1 (memsetBytes 4 (some v)))). The generic fix must cover every lawful encoding/value/count and aligned in-bounds item offset using the existing ReadsAt.regionIn, Array.extract_flatten_replicate and decode_encode path, including fail-closed empty/zero-size read guards. Do not add a byte/client-specific load rule, new provider kind, Auto edit, premise or manual code walk.

<a id="row-known-bytes-on-demand"></a>
### #known-bytes-on-demand Derive requested block-address knowledge from raw bytes without changing global store results

Status: **closed**. Requester: PR481 coordinator takeover review.

Note: The on-demand view extension records the full current requested-known multiplicity with the intact failed target on the right of a combined FAssn demand. The selected view proves only missing copies from its own nonempty byte/region source; actual-state occurrence coverage preserves original and committed-residual baselines, full frames, zero-size/no-request behavior and the true known-only/opaque/multi-atom target. Source probes pair rejected/exceptional Lean rollback with existing saveArith while propagating real errors. Corrected public Structs controls derive their ordinary Fba encoding-size obligation once without adding a caller premise: the same five controls fail old-engine baseline ab9c67973/Auto0957 (report7145add4) and the whole canonical module passes at c8bc49e91/Autof947 (report46fffc28,7.905 workload seconds). Candidate-only viewDemand assertions are compatibility checks, not baseline-failure evidence. The original underspecified-control failures remain bound to c03/d96. The one official409-target ROOT phase at79be4efb2 also passes all578 Lake jobs (report60e150a5,99.758 workload seconds); proof/native sources remain unchanged. Supported focused prepush remains pending at this note. This generic result is not a passed real FBA client, real-start strength, F2 or legacy retirement; unchanged-client execution waits for actual PR550 merge and current-main rebinding. PR550 (merged first): Follow-up from actual FullClient on main8bb62cdd/Auto0957: a positive arithmetic-cache proof outlives its auxiliary theorem and Lean rejects reuse (report67864631, PR521 comment6302152515). The exact creator call site and invalidating snapshot were not sampled. Existing RunCaches.saveArith now pairs with closeEntail's failed outer transaction and all12 tryRule outer restores; successful attempts stay unchanged. Private unchanged FullClient87f87 with candidateAuto8229 reaches the same failed-plan/retry path without the missing auxiliary (reportf524f3df, completeleaf0636d9ee). Its generic fold/split then supplies both fields; later known-address knowledge remains unresolved, so no client theorem or legacy retirement is claimed. Whole Updates and official409-target ROOT (128Proofs) pass at1b6bccf7/main8bb62cdd, reports6da5d281/ab8dc939. Updates.failed_rule_retry is ordinary full-bytes/frame behavior, not an old-fail auxiliary reproducer. Other nested/provider/walk/selected-state rollback owners remain outside this finite repair; no global cache-lifetime closure is claimed.

Historical note: The original storeBlock/storeBlock_finite posts are restored; one requested-knowledge planner precedes region planning and uses known_of_bytesAt. Approved committed-descendant retry, snapshots/fallbacks, source-first determined-block address selection, unknown-block matching and direct-update shape checks remain. Whole actual Structs, including concrete/existential/idempotence/no-request/fail-closed controls, and the full29-file official sep-auto suite PASS on f9505e4e/main578aa3b2, Auto5614ed37, guards b8bf14f3/e6cbb205. The five actual unchanged Proofs callers PASS at their original afc52032a/Auto f13fb21a binding69afbe3b; the accepted causal audit supports retaining that evidence after the final change only restores main's carve. The isolated A/B and Claude6280049836 removed the ordinary size probe while preserving fixes1-2 and the explicit case-fact expected failure. No current-source fresh-five claim or blanket full-build repeat for a head move. Reproduce with tests/roadmap/sep-auto/check.sh; actual report6280488414.

Request: Close the generic store_fields_keep_address control in tests/roadmap/sep-auto/SepAuto/Structs.lean by deriving requested known b A from nonempty bytes before typed views hide their metadata. Do not eagerly add known to global store posts: the exact old result shape is required by Proofs/Threadsync/Mutex.lean, Proofs/Sync/Mutex.lean, Proofs/Sync/SnapshotCache.lean, Proofs/Threadsync/Handoff.lean and Proofs/Sync/Handoff.lean. Use only the existing knowledge-planning mechanism and known_of_bytesAt, with exact block/address and positive-byte guards; no per-proof glue or broader leftover-resource framing. Validate the completed global-rule repair with scripts/full-build.sh.

<a id="row-wp-local-hypothesis-application"></a>
### #wp-local-hypothesis-application Apply current local proof functions during bounded WP side proofs

Status: **closed**. Requester: Task07 condition-signal and semaphore migration; coordinator481/6279583751 and confirmed order6279729681.

Note: The bounded local-hypothesis path retains stable conclusion-head filtering plus full argument unification, current-context candidates once per level, shared depth/fuel, complete proof/data closure and failed-choice rollback. It performs no new case search and preserves ordinary case-enabled behavior. The generic incoming-fact normalization uses proof-producing existing simp/False.elim, not a division-specific contradiction rule. The assigned-update synthetic control checks its raw assigned-mvar shape and completed proof; it alone does not detect the old recovered PANIC. Captured fresh actual Full compiler output must establish absence of that PANIC. Global computational definition hints use addExtra's existing named-unfold path; proof terms and specific rules/updates retain their prior classification. Task14's distinct missing-field/auxiliary and Task23 conditional-post remainders are not claimed fixed. No new judgment, tactic, premise, cache schema, provider, caller wrapper or protected carve-size probe is introduced. Main515 demanded whole-region fix remains baseline. The exact seven-file restoration remains unapplied after automatic execution review rejected it despite human approval; preserved source/recovery and no-bypass requirements remain.

Historical note: Qualified in PR529: at2f1b/main737, Auto/AutoWP fe270e1f/b9839887, whole canonical WP100 jobs, both actual condition modules161 jobs and exact407-target ROOT pass. Guardf07c262a/unit16d97d42 binds1005 unchanged source/command rows; physical ROOT8e2f1fa3/logdc09702f is reused for inventory. Official SepAuto31 builds206 jobs and replays203 modules/2111 theorems with standard axioms; OneLogic8 builds132 jobs and replays129 modules/108 theorems. SepAuto's general assurance output retains3 unchanged-class float-key/test-opaque policy findings; its documented fixture gate passes, not general policy. Currentnessfc737e7a renews only3 supported stale swap recipes, retains13 runs/49 qualified artifacts, and passes official inventory write/check. At a3a634ab8/main737, focused preflight and independent framework both pass (guardb3e8ad24, logs3b2b8c45/d4af7583), fixed inputs/artifacts unchanged. Final review/simple find no actionable issue. One structural walk retains raw/normalized evidence, forwarding priority, proof-local Eq substitution and exact-type own-equation exclusion; observable controls check actual substituted data. Assigned-update/global-definition controls compile; actual fresh FBA Full/no-PANIC evidence retains its35d8 binding. All original failures/source/artifacts remain archived; no new premise, cap, provider or manual walk is introduced.

Request: At an existing Proto.WP pure side goal, use a current local h : R -> forall u, A u -> B after current facts supply R and A u. Keep whole-hypothesis matching and caller-lemma priority; try each current local function once at the current chain level only after its final stable conclusion head matches, then unify every conclusion argument, prove every premise through the existing bounded backward side-proof path, close all data metavariables and restore failed choices. Share existing fuel/depth3; no new case search, forward saturation, provider search or unsupplied nested program walk. Scope-valid already-built proof reuse is permitted; case-free proof ancestry is not promised.

Deletion plan: Completed in PR529: all four actual translated signal walks (Sync.sig_body, Sync.ioCond_signal_wp, Threadsync.wake_body and Threadsync.cond_signal_wp) use one fsym each with exact initial ghost, hseen, complete holder resource and unchanged six public result/safety/completion statements. Current ROOT/all Proofs/Append, official fixture/axiom gates, genuine inventory renewal and focused metadata/framework pass with their original source bindings. The all-width Result run fact preserves zero-width, zero-divisor and signed-overflow errors through unchanged Basic semantics; no legacy VC rule or manual WP walk remains for this capability. Wait-family, general condition accounting and SemImpl/L8 obligations remain separately open.

<a id="row-l11-waitgroup-rwlock-impl"></a>
### #l11-waitgroup-rwlock-impl Word rules for gone threads, then WaitGroup and RwLockImpl on the full-state logic

Status: **closed**. Requester: L11 RwLock/WaitGroup migration (maintainer decision 2026-11-03).

Note: Rejected alternatives: a new lock place `.done` that keeps `WInv.live` (existence and unjoined) for a thread past the lock: it cannot hold for a detached thread (joined while running), so such a thread could never use an FEvent or FCond. A per-protocol premise `Runs P t g` (existence from each protocol's invariant): every protocol with a gone or detached thread would restate what the scheduler already knows. No new judgment, tactic or premise.

Historical note: Maintainer decision 2026-11-03: (1) the lock-word atomic rules get the stepping thread's existence without a non-gone lock place, and `FEvent`'s set path admits a lock-gone setter; (2) the L10/L11 implementation gate is released: `SemImpl` (L10) and `RwLockImpl` are built like `MutexImpl`/`CondImpl`. Step 1a (branch claude/l11-safe-exists): the concurrent logic itself hands the existence to every resumption, once and generically: `Proto.Safe`'s and `PausedOk`'s resumption and `WP.sync`/`WP.syncC`'s continuation get `t < m₁.threads.size`, which the scheduler discharges (`go_spec`, `go_some`: main is thread 0, kid i is thread i + 1, `SInv.size`). This supersedes the per-protocol premise `Full.Runs P t g` of PR #579's first version. Step 1b (PR #579): the derived stop rules the lock and word rules use pass that fact on (`WP.pickC_exists`, of which `WP.pickC` is the corollary without it; `WP.osFutexWait`, `WP.osFutexWake`); the word rules (`wp_word*`) and `FLock.Fits.pick` lose their lock-place premise, `FLock.Fits.atStop` takes the existence, and `FEvent`'s set path (`wp_peek`, `wp_xchg`, `wp_xchgAs`, `wp_wake`, `wp_osWake`, `EventImpl.set_wp`) admits a setter at `out` or `gone` of the lock (`Inv.swex` keeps a setter at `sw` existing for `Fits.liveSet`). `WP.futexWaitC`/`WP.futexWakeC` keep their statements: no rule over them needs the fact yet. WaitGroup (#640): on fsym over `MutexImpl` and `EventImpl` with its statements unchanged; the whole `Tally` read is `FLock.Inv.loadMem` (over `Inv.loadAll`) by the only non-gone thread; `Proofs/Threadsync/WaitGroup.lean` left `legacy_users`. LEFT: `RwLockImpl` and the three RwLock files. 2026-11-07: the contract `RwLockImpl` landed (B2, #723). B3 step 1 (branch claude/b3-rwlock-instance): `FRw.Fits` gains `mnap`/`munnap` (the writer at `ww` holds the outer mutex while it may sleep in the semaphore's code; a `holds` holder is never in the futex queue, `LockWord.WInv.notQ`, so the instance naps `M` around `SemImpl.wait_wp`, and `FLock.Fits.nap`'s `hU` is the nesting protocol's obligation; maintainer decision 2026-11-07 on #724: `mnap`/`munnap` accepted as the nesting protocol's obligation, consistent with the decision on #667, not derived from `FLock.Fits.stable`, since a nap is no step of the outer mutex's code and meets no release premise; every client discharges it, no proven statement changes); the facts for every implementation `Fits.inRest`, `Fits.napW`, `Fits.unnapW`, `Fits.wstep`, `Owns.step` and the one-thread counts; `Word.atomicRmw_fpNew` (an RMW's new access is the recorded one: `FStepIn.fpc` admits a narrowing of an old access, which does not keep `Owns`' reader clause). B3 step 2 (#727): the 8 atomic word rules (`wp_wordLoad`, `wp_wordRmw`, `wp_wordCas`, `wp_wordWeakCas` and their `As` forms) hand the continuation the stop's whole `FLock.Inv` instead of its `WInv` (stronger for every caller; `FRw.Step` states `M.Inv` before the step), `Word.cmpxchgWeak_fpNew` (the weak CAS's counterpart of `atomicRmw_fpNew`) and `FRw.Fits.atWord` (an atomic op at the state word keeps the protocol, given the rwlock's invariant after it). B3 step 2b (#728): the rwlock's op lemmas (`Inv.load`, `addW`, `enterW`, `takeW`, `giveW`, `addR`, `subR`, `Owns.toThread`/`toReader`). B3 walk lane (2026-11-08, branch claude/b3-rwlock-walk): `RwState.Family.checked_add_reader_stale` (the fast path's checked add to a value read earlier: `r < countBound` only, the spare bit keeps it in range); the generated code of the four entry points is the same in 0.17.0 linux and 0.16.0 linux/macos. BLOCKED, contract gap (maintainer decision): `lock_wp`'s drain path and `unlockShared_wp`'s post path call the semaphore (`SemImpl.wait_wp_resource`, `post_wp_resource`), whose premises the instance cannot discharge from `FRw.Fits`: (i) `hU` of the take and of the give is the stability of the semaphore view's rest predicate `US` over the caller's change at `pst`, and that change must move the rwlock place: the take moves the writer `ww -> wr` with `R` into its part (staying at `ww` keeps `RwPosted`, so `cnt_posted` gives count 1, not `hcnt`'s 0), the give moves the last reader `rp -> out` with `R` out of its part (at `rp` it is not `RwPosted`, count 0, not 1); `FRw.Fits` states nothing about `US` (only `UM`'s `mnap`/`munnap`), `M.Fits.kstep` covers only `FRw.Step` (no `L.held` change, no count store), and `FLock.Inv` does not determine its rest (`know`/`gh` do not cancel), so the `M` view cannot supply `US` at the same `rX` either; (ii) the take's condition room `hroom` (`C.nreg < 65535`) needs that a thread registered at the semaphore's condition is the writer at `ww` (then `Inv.one` bounds it by 1), but neither `FSem.Inv` (`wt`: a waiter at the condition is at `wt`) nor `FRw.Inv` relates `wt` to `ww` (`wx_iff` holds only at the entry, `Go`). Recommended: (A) two `FRw.Fits` fields `utake`/`upost` (`US` stable over those two changes), the nesting protocol's obligation as `mnap`/`munnap` (decisions on #667, #724), which the two-lock product (row `two-lock-product`, item (5)) discharges for its `US`, and for (ii) an `FRw.Fits` field that a thread at the semaphore's `wt` is at `ww` (or `lock_wp` takes the condition room as a premise, as `SemImpl.wait_wp` does). Rejected: (B) fixing `US` to `LockProd`'s `Pair.U` inside `FRw.Fits` (ties the contract to one construction before item (4)'s fixture exists); (C) proving only `unlock_wp` and `lockShared_wp` (no `RwLockImpl` instance without all four). DECIDED (maintainer 2026-11-08 on #729, issuecomment-6723968121): option A. `FRw.Fits` gains `utake`, `upost` (US stable over the take and the give) and `wtw` (a thread at the semaphore's `wt` is at `ww`), the nesting protocol's obligations as `mnap`/`munnap`; no other proven statement changes. LEFT after the decision: the op wp rules at the word (over `Fits.atWord` and the op lemmas), the walks of the four entry points (one proof over the shared code shape, instantiated for 0.17.1 and 0.16.0), then the three RwLock clients. PR #730: the writer's rules `FRw.wp_addW`, `wp_decW`, `wp_giveW` and `wp_loadW`, with `FLock.Inv.partApart` (a live thread owns its part, apart from the rest) and `FRw.Inv.congr`. PR #731: the reader's rules `FRw.wp_casR`, `wp_addR` (both over `Fits.enterR`) and `wp_subR`; the fast weak CAS and the slow add take a share into a part that may already hold shares of the same bytes, by `FLock.Inv.takeRestR` (the take with `Mem.OwnsRes` of the sum, of which `takeRest` is the corollary) and `FLock.Inv.ownsShare`/`FOwned.ownsShare` (the sum is owned because the rest keeps a positive share of every byte); the sub's `rp` case takes the rest's share with `Mem.Owns` and joins the whole (`EUpd.shareRes_unwhole`). LEFT: the walks of the four entry points and the clients. B3 walk lane 2 (2026-11-08, branch claude/b3-rwlock-walks): BLOCKED, contract gap (maintainer decision): `lock_wp`'s post states the writer's resource at the client parts of the return, `W.R (W.xs (upd G' t g)) r`, which the drain path cannot prove. The resource joins the writer's part at the semaphore's take (state `Gt`: `pool_posted` gives `R (xs Gt)`), and the wait has stops after the take (the count reload, the signal, the semaphore mutex's `unlock`; `SemImpl.wait_wp_resource` returns only `T Y r` for the take's client parts), while at `wr` the rwlock's invariant keeps nothing of `r` (`FreeRes`: `Busy -> rF = rnil`) and no field keeps `R (xs ·)` over the other threads' steps. Failure scenario: `R xs := l ↦ xs u` and a protocol in which `u` increments its `x` while a writer is at `wr` (`P.inv` holds: `FreeRes` asks nothing while `Busy`, the pool is `emp` off `RwPosted`); the writer takes `l ↦ 0` at the take, `u` steps before the semaphore mutex's unlock, and the post claims `l ↦ 1`. Not affected: `lock_wp`'s fast path (no reader at the `-1`: the RMW is its last stop), `lockShared_wp` (a reader's `R (xs G') ⟨H, …⟩` at the return is `FreeRes`'s third clause), `unlockShared_wp` and `unlock_wp`. Options: (A, recommended) `lock_wp`'s post states `r` at the client parts of some state, `∃ G₀, W.R (W.xs (upd G₀ t g)) r`: the dual of `unlock_wp`'s premise `∀ G, W.R (W.xs (upd G t g)) r` (a client that can unlock holds an `r` whose `R` ignores the other threads' parts, so it transports the fact itself); the fast path takes the RMW's state, the drain path the take's (`T _ r := ∃ G₀, W.R (W.xs (upd G₀ t g)) r`); (B) an `FRw.Fits` field that `R (xs ·)` of the writer's resource survives every step while a writer is at `wr` (an obligation over two states, unlike every other field); (C) `FRw.R` reads only the holder's own part (the readers' shares are of one `R` for all). Rejected: proving `lock_wp` for the fast path only (no instance). Not a decision: `SemImpl`'s wait admits only a Plain caller (`wait_plain_*`, the stack-block rationale of `LockRules`), `lock_wp` an unmetered one; the shared code shape takes, next to its `SemImpl`, the facts that its wait admits a positive unmetered fragment and keeps that part exactly (`ioSem`: `payUnmetered`/`keepPart`, by `rfl`), a per-item obligation of the program's `Io.Semaphore`. The walk also needs `wp_decW` to state `R` at `W.xs (upd G₁ t g)` (it states `W.xs G₁` without `G₁ t = g`). DECIDED (maintainer 2026-11-08 on #732): option A. SECOND GAP found before implementing it (maintainer decision): `unlockShared_wp`'s `rp` path. The last reader takes the resource `rT` at its `-2^32` (state `G₁`, `R (xs G₁) rT`) and gives it at `SemImpl.post_wp_resource`'s give, after the semaphore mutex's lock (stops). The give's `hpool` must show `S.Pool (S.xs (upd G t gx)) rT` at the give's state `G`, and there the state is `RwPosted` (the writer at `ww`, no reader, `t` out), so `pool_posted` asks `R (xs G) rT`; at `rp` the invariant keeps nothing of `rT` (`Busy`). Failure scenario: as above, with `u` incrementing its `x` while the reader is at `rp`: the post's `P.inv` (`pool_posted` after the give) is false, so `unlockShared_wp` is false for that protocol, which `FRw.Fits` admits. Options: (R-C, recommended) the place records the carried resource, `RwPh.rp (r : Res)` (as `rd q H` records its heap), and `FRw.Inv` gains `∀ u r, W.ph (G u) = .rp r → W.R (W.xs G) r`: a one-state fact the implementation sets at the sub (`Inv.subR` has `R (xs G₁) r`) and the give reads at `t`'s own place; a protocol that breaks it could not keep `pool_posted` after the give anyway, so no client the contract serves loses anything; `Inv.congr`, `upost`, `RwPosted` and the op lemmas follow the new place; (R-A) `pool_posted` states the pool up to the client parts, `fun r => ∃ G₀, W.R (W.xs G₀) r`, which also weakens option A's post to `∃ G₀, W.R (W.xs G₀) r` (the writer's own part no longer fixed); (R-B) an `FRw.Fits` field that `R (xs ·)` of a carried resource survives the steps while a reader is at `rp` (two states, rejected as B). Option A stays valid under R-C. DECIDED (2026-11-08 on #732, delegated by the maintainer): R-C. PR #732: `lock_wp`'s post is `∃ G₀, W.R (W.xs (upd G₀ t g)) r` (A); `RwPh.rp (r : Res)` with `RwPh.isRp`, `FRw.Inv.rpR` (`∀ u r, W.ph (G u) = .rp r → W.R (W.xs G) r`, set by `Inv.subR` through `Inv.ofRmwMv`'s `hrpR`), `upost` at `.rp rc` (R-C); `wp_decW` states `R` at `W.xs (upd G₁ t g)`. Checked against the three clients' resource (`NPts` of the writer's count, `Proofs/Sync/RwLock.lean`): A's post fixes the writer's own part, which is all `NPts (cnt (x writer))` reads, and `rpR` holds while the reader is at `rp` since the writer at `ww` takes no client step. CORRECTION (decision 2026-11-08, coordinator under the maintainer's delegation, B3 shape lane): `FRw.Fits.munnap`'s premise moves from `W.ph g = .ww` to `W.ph g = .wr` and `Fits.unnapW`'s `hw` follows (correcting the form of #724). The writer naps at `ww` and is back from the semaphore's wait at `wr` (its take moves it `ww -> wr`, `utake`, whose `gx` is `W.set g .wr`; staying at `ww` keeps `RwPosted`, so the count could not drop), so the drain path's unnap is at `wr` and `munnap` at `ww` was used by no path. Rejected: (A') `(W.ph g).isW` (asks clients for more than any path needs); (E) `lock_wp`'s post at `holdsAway` (changes the client rule; `unlock_wp` needs `holds`); (N) no nap (`LockWord.WInv.notQ` makes the semaphore's `Fits` unsatisfiable while the writer sleeps at `holds`). The two-lock product discharges either form place-independently (`LockProd.U_setA`).

Request: WaitGroup's last `finish` sets the ResetEvent after its `fetchSub` left the lock's protocol (lock place `gone`). The word rules required `L.ph g != .gone` only to get `t < m.threads.size` at the scheduler's resumption; the scheduler cannot supply liveness (`Thread.detach` sets `joined` on a running thread), only existence, which `Safe` now states at every resumption. Then: a general FLock plain-read rule spanning the rest, the lock word and the free lock resource, by the only non-gone thread (WaitGroup's waiter reads the result after the event); WaitGroup on fsym with ThreadMutex and ResetEvent `EventImpl`; `RwLockImpl` over L10's `SemImpl`; the three RwLock files on it.

Deletion plan: Done (closed 2026-11-25, branch claude/legacy-last): WaitGroup left `legacy_users` in #640; the three RwLock files were deleted in #797, whose clients' theorems are re-proved over `RwLockImpl` (`Proofs/Sync/RwLockFixture.lean`, instance `Proofs/Sync/IoRwLock.lean`) with unchanged statements; `legacy_users` is empty. Plan: closes when Proofs/Sync/RwLock.lean, Proofs/Sync/RwLockContract.lean, Proofs/Sync/RwLockSnapshotPair.lean and Proofs/Threadsync/WaitGroup.lean leave `legacy_users` with their statements unchanged.

<a id="row-literal-pointer-rebase"></a>
### #literal-pointer-rebase Store or load through a literal pointer into a region of the state

Status: **closed**. Requester: L6 FBA client over FAllocSpec (PR #567, blocker 3: `buffer[15] = u[11]`).

Note: One mechanism for every command and rule: a closed pointer of the command that no atom names is restated as `p.add k` from the one state region of its block whose extent holds it (block by `blockOf`, bounds by the arithmetic solver, `k` in the arithmetic's normal form). The rules and providers about derived pointers then apply unchanged (`regionStoreAdd`, `ReadsAt.regionIn`). Disjoint regions mean at most one region holds it. Rejected alternative: literal-pointer variants of the region rules, one per rule.

Historical note: Branch claude/fsym-literal-pointer: `rebaseLitPtr?` (Auto.lean) in the walk's no-rule fallback, before views and unfolding, with `ptr_eq_add_off_sub` (AutoRules.lean). Tests: SepAuto.Region `literal_store_load` (a region at a literal base) and `literal_store_offset` (a region at `p.add (bs.extract 0 12).size`, its block and offset from facts).

Request: Generated code evaluates the address of a global's item to a literal pointer (`⟨some 0, 15⟩`). The state holds the global's bytes as a region at a pointer derived from the global's (`regionIn (bufp.add 12) …`). The planner matches pointers syntactically, so no rule's precondition found the literal: "the state has no atom for up (region ⟨some 0, 15⟩ …)".

<a id="row-read-through-bytes"></a>
### #read-through-bytes Read region bytes through stores to other bytes, memset items and a kept prefix

Status: **closed**. Requester: L6 FBA client over FAllocSpec (PR #567, blocker 2: reads of t[0] and t[3] after `t[7] = v +% 1` on reallocated bytes).

Note: Engine fix found on the way: every conditional `@[fsym_arith]` rewrite whose side condition contains a `dsimproc`-reduced term (`Enc.size (BitVec 16)`) failed with simp's "failed to assign proof": the discharger's proof had the reduced statement, which reducible unification does not match. Rejected alternatives: one load rule per byte source (store, memset, reallocation), which the provider already decomposes; reading a kept prefix by a user-supplied update, which every client would repeat.

Historical note: Branch claude/fsym-read-through. Region.lean `@[fsym_arith]`: `extract_writeBytes_other`, `extract_memsetBytes_item`, `extract_replicate_le`, `decode_byte`, `LawfulEnc.decode_encode`, `Array.replicate_one`, `Array.size_replicate`, and the simproc `keptExtract` (with `extract_of_keepsPrefix`). Auto.lean: `arithCore` closes an equation with an unknown side by reducible unification of the normalized sides; `omegaDisch` states a discharged side condition as itself. Tests: SepAuto.Region `read_unwritten`, `read_unwritten_word`, `read_kept`.

Request: The provider `ReadsAt.regionIn` asks `Enc.decode (bs.extract lo hi) = pure ?v` of a region whose bytes are `writeBytes (memsetBytes n (some v)) o (Enc.encode w)`, or bytes `bs` with a fact `keepsPrefix old bs` (a reallocation's). The arithmetic normalization did not read through a disjoint write, an item of a memset or a kept prefix, and did not assign `?v`.

<a id="row-literal-pointer-provider"></a>
### #literal-pointer-provider A literal pointer in a state region, found by the planner instead of a walk rewrite

Status: **open**. Requester: coordinator (2026-11-04, /simple on #604: the walk rewrite is shallow).

Note: Recorded with the L6 D-b PR, which lands the coordinator's decision on #604.

Progress: open

Request: Row `literal-pointer-rebase` (#604) restates a command's literal pointer (`⟨some 0, 15⟩`) as `p.add k` from the state region that holds it, by rewriting the command in walk's no-rule fallback (`rebaseLitPtr?`, Auto.lean). The end state is a pointer-in-region provider in the planner: when a rule's precondition wants a region or a `pts` at a literal pointer, the planner finds the region whose block and extent hold it and supplies `q = p.add k` (`ptr_eq_add_off_sub`), so that every rule and provider about derived pointers applies without rewriting the program.

Workaround sites: `ZigLean/Sep/Full/Auto.lean`

Deletion plan: Transitional: delete `rebaseLitPtr?` and its call in walk's no-rule fallback once the planner's pointer-in-region provider lands; the tests SepAuto.Region `literal_store_load` and `literal_store_offset` stay green through the switch.

<a id="row-client-glue-copies"></a>
### #client-glue-copies Sync clients copy the memory glue of their protocol's rest (cells of the words in the rest, the block, start and fork facts)

Status: **open**. Requester: L10p (/review of PR648, 2026-11-05).

Note: Not a soundness issue: every copy is kernel-checked. Recorded instead of done in PR648 because the change rewrites the merged Handoff and MutexCounter proofs.

Progress: Open. Moved to the library and deleted in every client: `heap_ne_*` (now `rsum_heap_ne`, `rsum_heap_ne_l`, `rsum_heap_ne_r` next to `rsum` in `ZigLean/Sep/Full/ThreadOwned.lean`) and `inv_cur` (now `FLock.Fits.inv_cur` in `ZigLean/Sep/Full/LockRules.lean`, used by Iogroup, MutexCounter, SnapshotCache, Handoff, WaitGroup, Mailbox, SemCounter and Gate). The rest family is row `struct-rest-copies`; lane c14-structlo moved Handoff, MutexCounter and SemCounter onto it, which deleted their copies of `res_eq`, `Rest.*`, `blk_ofG`, `blk_of`, `heap_blk`, `cell_eq`, `cells_same`, `frame_rest`, `frame_word`, `apart_of`, `BlkOk.of_block`, `BlkOk.lstep`, `word_init`, `clk_fork`, `le_nil` (the library's `StructLo.le_nil` too: `VClock.le_default`) and `split_at`. A client's family of words in the rest is stated once (`StructLo.Words` with `.box`, `.apart`, `.word`, `.b`, `.fp`: SemCounter's and Gate's `two_box`/`two_cw`, `two_apart`, `two_word`, `two_b`, SemCounter's `two_fp` and Handoff's `three_box`, `three_apart`, `three_word`, `three_b` deleted; each client proves `twoW`/`threeW`), the alignment step once (`StructLo.mod_of_dvd`: Gate's and Handoff's `mod4` deleted), and the read of `io` once (`FLock.Fits.wp_readIo`: `FLock.Fits.wp_readRest` with `io_rest`/`io_cov` discharged; every client's `io_rest`/`io_cov` deleted). Lane c14-structlo2 (branch claude/c14-glue) moved the start and fork glue: `upd0_1`/`upd1_0` are `Zig.Conc.upd0_1`/`upd1_0` (`ZigLean/Conc/Logic.lean`; the Handoff, SemCounter and Mailbox copies deleted); `cinv_out` is `FCond.Inv.out_upd` at its call sites (Handoff, SemCounter and Mailbox copies deleted); `einv_out` is the new `FEvent.Inv.out_upd` (`ZigLean/Sep/Full/Event.lean`; Handoff's copy deleted); `hb_fork` is `FLock.HB.fork` and `sinv_grow` is `FSem.Inv.grow` (both already in the library; SemCounter's copies deleted); `spawners` is stated once for every thread shape (`spawners_of_recs`, `ZigLean/Sep/Full/ThreadFacts.lean`: each index's record names `main`; the client's shape gives the records), with the one-spawn instance `spawners_of_two` (`main` alone or `main` and one child), so the `spawners` of Handoff, MutexCounter, SemCounter, Mailbox and SnapshotCache is a one-line instance from the client's `Shape`. Judged per-item obligations, not copies: `projI` (a two-line instance of `StructLo.proj` from the client's invariant), `box_live` (the client's case split of its layout into its words, then `Word.Ok.cellIn`) and Handoff's `ewait_ok` (from the client's `Shape`). Still to move onto `spawners_of_recs`: the hand-rolled `spawners` of Gate (`Proofs/Gate/Ops.lean`), RwRead (`Proofs/RwRead/Threads.lean`) and Iogroup (`Proofs/Iogroup/Counter.lean`). Still copies: WaitGroup's (lane threadsync-cases2): `einv_out` (now `FEvent.Inv.out_upd`), `spawners` (now `spawners_of_recs`), `ewait_ok`, and the rest family (Mailbox and SnapshotCache are `StructLo` instances since lane c14-structlo2).

Request: Each client of the full-state sync contracts proves its own copy of the same lemma family, which differs only in the layout (the block, the words in the rest, the `io` prefix). Copies: `Proofs/SemCounter/Mem.lean` (`res_eq`, `Rest.split`/`step`/`congr`, `blk_ofG`, `blk_of`, `heap_blk`, `cell_eq`, `cells_same`, `frame_rest`, `apart_of`, `BlkOk.of_block`, `box_notL`, `io_notL`, `BlkOk.lstep`, `Shape.congr`) and `Proofs/SemCounter/Start.lean` (`word_init`, `heap_ne_l`/`heap_ne_r`/`erase_ne_r`, `clk_fork`, `cinv_out`, `split_at`, `box_split`, `sep_box`, `upd0_1`/`upd1_0`) against `Proofs/Handoff/Protocol.lean` (same names), `Proofs/Handoff/Start.lean`, `Proofs/Handoff/Steps.lean` and `Proofs/Handoff/Ops.lean`; `blk_of` also in `Proofs/MutexCounter/Protocol.lean`. `Proofs/SemCounter/Start.lean`'s `hb_fork` and `sinv_grow` are generic over `FLock`/`FSem` (`sinv_grow` repeats `FSem.Inv.mono` with a growing thread array). WaitGroup (#640) copies the rest family (`Rest.split`/`step`/`congr`, `res_eq`, `heap_blk`, `BlkOk.of_block`, `word_init`, `newest`/`newest_push` next to `FEvent.newest`) in `Proofs/Threadsync/WaitGroup/Protocol.lean`, the start glue (`heap_ne_*`, `split_at`, `spawners`, `inv_cur`, `projI`, `wp_free`) in `Proofs/Threadsync/WaitGroup/Start.lean`, `clk_fork` and `einv_out` (Handoff's `einv_out`, generic over `FEvent`) in `Proofs/Threadsync/WaitGroup/Main.lean` and `ewait_ok` (Handoff's, generic over `FEvent.Inv` with one waiter) in `Proofs/Threadsync/WaitGroup/Wait.lean`. A next client would copy them again.

Workaround sites: `Proofs/Gate/Ops.lean`, `Proofs/RwRead/Threads.lean`, `Proofs/Iogroup/Counter.lean`, `Proofs/Threadsync/WaitGroup/Protocol.lean`, `Proofs/Threadsync/WaitGroup/Start.lean`, `Proofs/Threadsync/WaitGroup/Main.lean`, `Proofs/Threadsync/WaitGroup/Wait.lean`

Deletion plan: Done for the rest family (`StructLo`, row `struct-rest-copies`) and for the start and fork glue of every client but WaitGroup. Remaining: Gate, RwRead and Iogroup state their `spawners` by `spawners_of_recs`; WaitGroup uses `StructLo`, `FEvent.Inv.out_upd` and `spawners_of_recs` and deletes its copies; then close this row together with `struct-rest-copies`.

<a id="row-fsym-split-nested-struct-subst"></a>
### #fsym-split-nested-struct-subst fsym's split of a user-structure fact leaves a stale local when a field is a structure whose split substitutes a local

Status: **closed**. Requester: L10p (SemCounter over SemImpl, PR648, 2026-11-05).

Note: Not a soundness issue: the engine failed closed (the walk did not elaborate). The cause was not the nesting: any structure fact whose field's split substitutes a local the fact mentions broke at the next field (`destruct` projected the reverted fact); at the top level `wpSplit` projects all fields first, which hid it.

Historical note: closed by the branch claude/fsym-fvar: `destruct`'s structure branch takes each field from the fact as the previous field's substitution reintroduced it (`liveFVar?`). `Zig.SemCounter.U` is a structure again. Regression: SepAuto.Facts `nested_struct_subst`.

Request: When `fsym` splits a hypothesis of a user structure into its fields and one field is again a user structure whose own split substitutes a local (an equation `x = e` with `x` a local), the next continuation fails with `unknown free variable`. Repro (on PR648 before the workaround): `structure T3 (G rX m) : Prop where um : UM G rX m; ci : C.Inv L G m` with `Zig.SemCounter.UM` (its field `rest : Rest rX m` holds `rX = rsum (cellsAt BoxW m) rIO`), as the hypothesis of a continuation of a rule built from `FLock.Fits.wp_tick_plain`, fails even with post `True`. `UM` alone, `Lg` alone, a nested structure without the `rX` equation, `Rest` as a direct field, and the plain conjunction all pass. Same class as row `fsym-unknown-fvar-mutex-loop` (a substitution inside the engine while a pending goal still mentions the local); the fix is in the structure branch of the engine's split (`ZigLean/Sep/Full/Auto.lean`).

<a id="row-fsym-unknown-fvar-mutex-loop"></a>
### #fsym-unknown-fvar-mutex-loop fsym leaves an unknown free variable on the macOS ThreadMutex lock loop body

Status: **closed**. Requester: L8f/L8g (#562, coordinator decision 2026-11-04: ledger row with repro, hand walk kept with a deletion plan).

Note: Recorded with #562 (L8 ticks). The loop's test `if id r.1` reduces by `id_eq` in the WP simp set. `lockInvD`'s order of parts: row `fsym-or-witness-order`.

Historical note: closed by the branch claude/fsym-fvar: each branch of a split is walked with the substitutions of its own branch (`eachBranch`); the second branch's substitution of `g₀` had replaced the first's. The row's original call elaborates (checked); `loopD_body` is the shorter call without the `hset`/`hph`/`hok₀` glue, swap-built against the darwin translation. Regression: SepAuto.WP `sibling_values`.

Request: `Proofs/Threadsync/ThreadMutex.lean` `loopD_body` (the macOS `osUnfairLockTry` repeat) walked by `fsym [wp_casD hP hc1 (g := g₀), wp_waitD hP, hset, L.ph_set, L.set_set, hP.ok_set, lockInvD, lockPostD]` fails with `unknown free variable _fvar.…` at the `fsym` call; `hset : ∀ q h, L.set g₀ q h = L.set g q h` is a local hypothesis about `g₀`, which the walk's case split of `hg₀ : g₀ = g ∨ g₀ = L.set g .spin rnil` (or a `subst` inside the engine) removes from the context while a rule instance still mentions it. Only the darwin translation elaborates this branch (Linux uses the futex path). Repro on #562 (before the hand walk): restore the `fsym` call above in `loopD_body`, then `python3 -B scripts/theorem-inventory.py swap-build --lake "$(elan which lake)" --swap threadsync=tests/golden/0.15.2/threadsync/Gen-darwin.lean -- Proofs.Threadsync.ThreadMutex`. Reproduced with and without #562's `eqFixesUnknowns` change. Needed: every term fsym installs is re-abstracted over (or checked against) the local context it runs in after a case split or substitution, and a local hypothesis whose fvars leave the context is re-instantiated or dropped from the rule set, never kept dangling. Regression: a sep-auto test with a local equation hypothesis over a variable that a disjunction case split substitutes.

<a id="row-fsym-or-witness-order"></a>
### #fsym-or-witness-order fsym's post solver chooses an existential's witness by a disjunction before the conjunct that determines it

Status: **closed**. Requester: claude/fsym-fvar (found closing row fsym-unknown-fvar-mutex-loop, 2026-11-05).

Note: Not a soundness issue (the walk fails closed). The workaround states an equivalent invariant (the conjuncts swapped), not a weakened one.

Historical note: `wpGoal` retries the shared witness in the opposite order when an early disjunct gives an unusable witness. `SepAuto.WP.or_witness` and the Darwin swap build of `Proofs.Threadsync.ThreadMutex` pass with the disjunction first.

Request: A post `∃ x, (x = a ∨ x = b) ∧ Inv x` with a hypothesis `Inv b`: `wpGoal`'s `And` case proves the first part first, its `Or` case proves the side `?x = a` whole (`wpAtom`, `eqFixesUnknowns`: the unknown is a side) and commits `?x := a`, and `Inv a` is then left open. The `And` case retries a first part left open, but not a first part closed with a choice the second part refutes. Repro: `Proofs/Threadsync/ThreadMutex.lean`'s `lockInvD` with its original order `∃ g₀, (g₀ = g ∨ g₀ = L.set g .spin rnil) ∧ P.inv (upd G t g₀) m`, swap-built against `tests/golden/0.15.2/threadsync/Gen-darwin.lean`: the wait branch leaves `P.inv (upd G₁ c g) m'` with `P.inv (upd G₁ c (L.set g .spin rnil)) m'` in context. Needed (a separate engine PR): a conjunction whose second part fails after its first part committed an unknown is retried in the other order (the general form of the existing retry, not one more ordering special case); regression in SepAuto.WP next to `and_retry`.

<a id="row-callocspec-partial-step-count"></a>
### #callocspec-partial-step-count The allocator contract CAllocSpec is partial, so a client's exact step count holds only for runs that return

Status: **open**. Requester: L8g/L8h (#562, coordinator decision 2026-11-04: accepted as a recorded obstruction).

Note: Recorded with #562 (L8 ticks): freeAll_steps takes the returning run as a premise.

Progress: open

Request: `CAllocSpec` (ZigLean/Sep/Full/Dispatch.lean) states each allocator call as a `CTriple`, a partial judgment: an implementation whose `free` never returns meets it. So `Lists.Alloc.freeAll_exact` (`CTriple`, `xs.length + 1` credits in, as many receipts out) gives `Lists.Alloc.freeAll_steps` only for a run that returns (the run's result `pure (v, m')` is a premise). The legacy `Proofs/Lists/Cost.lean` `freeAll_cost` counted unconditionally because it used the hand-written total `Allocator` model, which the trusted-base rule retires. Counterexample to the unconditional count under the present contract: an allocator whose `free` loops forever meets `CAllocSpec` (its triples hold vacuously) and makes `freeAll` diverge on a one-node list, so no run returns and there is no final memory whose `ticks` could be `m.ticks + 2`. Needed: a total allocator contract (each call, at least `free`, terminates), proved by every translated allocator; with it `freeAll_steps` drops the returning-run premise and also gives the run's existence, as `FTotalTriple.ticks_eq_post` does for sequential code.

<a id="row-rwlock-reader-admission-room"></a>
### #rwlock-reader-admission-room Derive reader and pending-writer admission room from actual RwLock handles

Status: **closed**. Requester: Original Task08 RwLockImpl migration (2026-11-04).

Note: The room question is decided (hroom premises, permanent; no tokens). The value family does not enforce admission or reserve bit 63 for out-of-range encodings; the kernel controls in tests/roadmap/sync-contracts/RwLockState.lean show both carry boundaries. The contract `RwLockImpl` is stated (B2, RwLockImpl.lean); the translated methods' instance proof, complete-resource/progress proofs and unchanged clients on the contract remain open (B1, instance lane).

Historical note: Resolved by the maintainer decision of 2026-11-06 (#714): the room is a permanent `hroom` premise of `RwLockImpl.lockShared_wp` (preReaders + 1 < 2^31) and `RwLockImpl.lock_wp` (preWriters + 1 < 2^31), the same mechanism as the condition's 65535-waiter limit in `CondImpl.wait_wp` / `SemImpl.wait_wp`. A client with a fixed set of threads discharges it from its thread count. Init-minted admission tokens are not built. What remains of this row is the legacy retirement in the deletion plan. 2026-11-06 scope (#714): `RwState.Family` covers the operations of all eight 0.17 `Io.RwLock` entry points (`set_writing` for tryLock's `state | is_writing`, `sub_writer` for the cancel path's `Sub writer`, `clear_writer` for `And ~is_writing`, `readers_ne_zero` for both `reader_mask` guards), but `RwLockImpl` states only the four uncancelable ones. Open obligations before tryLock, tryLockShared and the cancelable lock/lockShared enter the contract: tryLock sets writing without a counted intent (no `wi` phase, so the invariant's writing count cannot rely on the holder's own -1), and a canceled `lock` clears writing while readers may be draining, so the semaphore invariant must admit the stale permit that the `waitUncancelable` after `prev_state & reader_mask == 0` consumes. Until then those entry points have no contract rule and a client calling them is rejected (no rule, the walk fails closed). 2026-11-07 (B2, claude/b2-rwlock-impl): the contract is stated in `ZigLean/Sep/Full/RwLockImpl.lean` (`FRw`, `FRw.Inv`, `FRw.Fits`, `RwLockImpl` with both `hroom` premises, `FRw.Inv.start`). The deletion plan is not yet reachable: the clients' public theorems are about the 0.16.0 program, whose `Io.RwLock` calls need a `RwLockImpl` instance of that code (instance lane, after B1), and each client must build `FRw.Fits` for its protocol, whose two views are the two-lock product (row `two-lock-product`, item (5)). Until both exist the legacy proofs and `sv3`/`RM` stay; no client statement changes.

Request: In the ABI64 std layout, readerUnit=2^32, readerMask=2^63-2^32 and both counts have 31 bits. At preReaders=2^31-1 with no writer, the low-word guard holds and checked 64-bit addition succeeds, but adding readerUnit sets reserved bit 63 and the reader mask decodes 0. A successful expected-value fast CAS and the slow-path reader RMW need actual preReaders+1<2^31. Writer intent adds 2 BEFORE taking the outer mutex: encode(0,2^31-1,false)+2=encode(1,0,false), so one extra pending writer carries into reader units. The mutex does not itself bound pending intents. That RMW needs preWriters+1<2^31. Neither bound follows from a modular value equation or 64-bit arithmetic safety; both require correspondence with actual admitted handles/resources at their respective native transition. Original finite-client public statements must remain unchanged.

Deletion plan: Done (closed 2026-11-25, branch claude/legacy-last): `sv3`, `sv3_*` and `RM` were deleted with the legacy RwLock files in #797; the clients use `RwLockImpl` over the family, and the `hroom` premises stay (permanent, maintainer decision 2026-11-06); the kernel controls in tests/roadmap/sync-contracts/RwLockState.lean stay. Plan: RwState.Family and its ABI64 instance supersede legacy Sync.RwLockRead.sv3, sv3_* and RM; delete that duplicate algebra with the RwLock/RwLockContract/RwLockSnapshotPair migration when their real contract consumers use this family, then close this row. Keep the native-operand and count-boundary kernel controls.

<a id="row-mutex-held-foreign-wait"></a>
### #mutex-held-foreign-wait Keep mutex ownership across a wait at an independent sync object

Status: **open**. Requester: Original Task08 RwLockImpl migration (2026-11-04, PR #637).

Note: This is a source-level incompatibility of the present invariant with the required native control flow, not a kernel-checked reachable execution or public soundness counterexample. Serialization S and protected payload R remain distinct; the complete outer held resource must stay framed during the inner wait. The shared Lock/Word/Cond/engine writer remains with the coordinator.

Progress: Source-level interface obstruction isolated while composing the existing MutexImpl and SemImpl. No shared invariant, implementation contract, premise, tactic or generated-body walk has been changed. The RwLock implementation gate is already released; this is a distinct existing-library boundary. 2026-11-06 (claude/rwlock-impl): the Queue part is resolved on main by #668: `LockWord.Queue` admits a holder at `holdsAway` at a key of the lock's `nest` (`WInv.nap`/`unnap`, `WInv.waitNest`), and its progress obligation is `FLock.Fits.holdLive` (LockOrder.lean names the RwLock writer's semaphore wait as a nest futex discharged by the semaphore's liveness). What is left is the product invariant of the outer mutex and the semaphore's mutex over one ghost value (row two-lock-product, its parked item (5)); the RwLockImpl draft takes the outer mutex's nest to be the semaphore's mutex word and condition epoch and discharges holdLive from the protocol's writer liveness.

Request: Full/LockWord.lean Queue requires every thread waiting at another futex to have lock phase away. WInv includes that Queue, while its word field equates a zero lock word with Free (no holds phase). The real Io.RwLock writer retains the outer mutex while SemImpl.wait blocks at its embedded mutex or condition epoch (0.17 Gen lockUncancelable: outer lock then semaphore wait). A queued (writer, foreignPtr) with foreignPtr != outer.ptr and outer phase holds contradicts Queue. Relabeling that sole owner away makes Free true while the outer word remains locked, so it cannot preserve WInv or the retained serialization resource. WInv.waitOff and FLock.Inv.waitOff admit away, not a retained holder. With an additional outer contender, WInv.wit also requires a busy thread absent from every futex queue; the real progress source can instead be the last reader outside this mutex's code. Needed: a permanent generic representation/rule for holding one mutex while waiting on another object, preserving actual owner/held resources and deriving progress through the existing protocol's Live. Decide the shared Queue/WInv/MutexImpl boundary before changing statements; a generic apart-Step preservation lemma without those conditions is false.

Deletion plan: Close after the generic existing mutex contract and its translated instance support the actual nested wait, and RwLock consumes that support with unchanged public clients. Do not add a local semaphore contract, omit the blocking branch, assume a waiter never sleeps, or hand-walk the outer mutex as a replacement for MutexImpl.

<a id="row-fsym-forward-bool-fact"></a>
### #fsym-forward-bool-fact fsym does not forward a hint term's Bool-equation fact, so a rule's autoParam guard cannot use it

Status: **closed**. Requester: S6 (#649, futex address validation).

Note: Recorded with #649 (S6 address validation).

Historical note: Done 2026-12-17 (lane fsym-engine8): `evalFsym` (ZigLean/Sep/Full/Auto.lean) makes a caller's closed Boolean fact (`isBoolFact`: `b = true`/`b = false`, no binders, no unknowns, such as `hP.wordAt hi : m.wordAt p = true`) a hypothesis of the walk from its start, if the context does not have it, besides its simp role; an autoParam guard's `assumption` (`hword` of the OS rules) then finds it. The term needs no premise to be matched, so `wpForwardEx` (an `∃` from the newest hypothesis) is not the place. The six `have hw` workarounds of SepAuto.WPOsFutex are deleted (the terms are in the `fsym` lists) and the LedgerOpen example is gone; a rejected case: a closed fact about another word does not discharge the guard. Earlier: open (workaround), reproduced 2026-11-24 (SepAuto/LedgerOpen.lean, row fsym-forward-bool-fact): the lock's futex wait with `fsym [hP.wordAt hi, wp_osWait hP rfl hg hok hi]` and no `have hw` leaves the address-error case `⊢ P.ErrOk er` and the wait result's side goals with unassigned unknowns (`⊢ ¬ ?w = WaitResult.timedOut`): the OS rule's guard did not see `m.wordAt p = true`, so the walk took the unguarded path. Engine change in the WP backend's forwarding (`wpForwardEx`), as the request says.

Request: The OS futex rules `WP.futex_4arg_of_aligned`, `WP.futex_3arg_of_aligned`, `WP.ulock_wait2` and `WP.ulock_wake` (ZigLean/Sep/Full/OsFutex.lean) select on the autoParam guard `hword : m.wordAt p = true := by first | assumption | decide`, which `runAutoParam` closes in the goal's local context. A protocol supplies the fact as a hint term, `fsym [hP.wordAt hi, …]` (`FLock.Fits.wordAt`, `Fits.wordWordAt`), but fsym forwards a hint term's conclusion as a hypothesis only when it is an `∃` (`wpForwardEx`) or arithmetic (`wpForward`), and `wpChain` proves side goals backwards only for a conclusion that is not an equation. So the guard sees no `m.wordAt p = true` and the rule does not apply. Needed: a hint term whose conclusion is a fact about the current memory (a Bool equation such as `m.wordAt p = true`) is forwarded like an `∃` fact, at the stop where its premises hold, so that an autoParam guard's `assumption` finds it. Regression: SepAuto.WPOsFutex with the `have hw` lines removed and `hP.wordAt hi` in the list.

Deletion plan: Done: the `have hw := …` before each `fsym` in SepAuto.WPOsFutex are deleted, the terms are passed in the `fsym` lists.

<a id="row-word-ok-live-set"></a>
### #word-ok-live-set Word.Ok asks every plain access to happen before every thread, so a whole-struct read next to a futex word breaks it

Status: **closed**. Requester: L11e/L11f (WaitGroup over FEvent, #640 comment 6643815474; coordinator decision: option (A)).

Note: FEvent's live set is `FEvent.Live`: a thread that may wait or set, unless a setter that has set (`sw`, `sd`). A setter at `sw` still wakes, but a futex wake records no access, so it needs no clock below a plain access (counterexample to keeping it until it leaves the event's code: main's cas writes waiting, the setter's xchg reads waiting and goes to sw, main's futex compare reads is_set and returns, main reads the whole struct while the setter is still at sw).

Historical note: closed by PR646, which gives Word.Ok a live set

Request: `Word.Ok.wfp` required each plain access to a word's bytes (a footprint entry) to be at or below the clock of every thread (`AllLe`). Counterexample: in the WaitGroup proof (Zig 0.15.2's code, Proofs/Threadsync/WaitGroup), main loads the whole 24-byte `Tally` after its wait, one plain read covering the counter word (bytes 0..8) and the event word (bytes 8..12). The read's entry carries main's clock, whose main component is above every task's clock (main's add, wait and read come after the tasks' last synchronization), and the tasks stay in `m.threads`, also after their joins (a memory has no ended flag). So from the read on, `WG.Ok` and `EV.Ok` are false in every later memory, while `FPrim.ofWords.Sub` and `Word.InRest` ask `W.Ok` in every state of the protocol's rest: no rest holds after the read, and main's theorem is unprovable although the program is race-free (only threads that may still access the word must be above the plain access). The lock word does not have this: `LockWord.WInv.wfp` already uses a live set (`LiveLe`). Needed: `Word.Ok m A` with a protocol-supplied live set `A` (`AllLeOn A`); every word rule whose op by thread t accesses the word takes `A t` (a futex wake is no access); the default `fun _ => True` keeps the statements of the word lemmas, and the contracts (MutexImpl, CondImpl, SemImpl, EventImpl) and their clients keep theirs (FEvent's rules take the live-set premise and discharge it).

<a id="row-fevent-live-exit"></a>
### #fevent-live-exit A thread with FEvent's waiter role stays in the event word's live set after its last access

Status: **open**. Requester: L11f review of PR646 (pass 2, cross-file angle).

Note: Not a soundness gap: a thread outside the live set cannot access the word (every access rule takes the live-set premise); the gap is what can be proved.

Progress: PR908: the exit is proved generically in `FEvent` (`Inv.leave`: a thread at `out`/`sd` gets any ghost value there, also one without its waiter role, with the client's witness of each `waiting` write; `Inv.leaveTo`: the witness moves to a thread that may wait and covers it, e.g. one that joined it; `Live.ok_upd`: the word is fine for the smaller live set; `Inv.moveW` is the shared core of `Inv.move` and `Inv.leave`). In the scenario the order is: after the join, main takes the waiter role (`Inv.toOut`), then the worker gives its role up (`Inv.leaveTo`, with the join's clock order), then `Live.ok_upd`. No client uses it yet: the row stays open until the scenario's program is a proved fixture. Considered, not done: dropping `Inv.wby`/`Inv.hb` for `waiting` writes below an `is_set` write, which would make the exit need no witness; it changes the invariant and needs a check against the wait path's use of `hb`.

Request: `FEvent.Live g := (wx g ∨ sx g) ∧ ¬ (ph g).Setting` takes the live set from the roles, and the invariant keeps the waiter role (`Inv.wx`, `Inv.wby`; `Inv.toOut` asks `E.wx (G t) → E.wx g`), so a waiter that returned to `out` stays live for good. Scenario: a worker waits and main sets; the worker returns and ends; main joins it and then reads the struct that holds the event with a plain read (or reinitializes it). The read's clock is main's after the join, not below the worker's, so `E.W.Ok m (Live ∘ G)` is false from then on although the program is race-free. WaitGroup (#640) is not affected: its only waiter is main, the reader. Needed: a way out of the live set for a thread that will not access the word again (a protocol-chosen exit, kept by `Inv.wby` through another witness of each `waiting` write), proved generically in `FEvent`.

<a id="row-run-witness-loop-names"></a>
### #run-witness-loop-names Kernel run witnesses name the functions on the run's path to its loops, and the path differs between Zig versions and targets

Status: **closed**. Requester: L17 (retiring unroll_sched).

Note: The `zig_run` witnesses were built against every translation `lake build Proofs` runs them on: 0.16.0 linux, and the theorem-inventory swap builds (0.17.1 sync, 0.15.2 darwin and aarch64 threadsync, 0.15.2 atomics and threads), PR #697.

Historical note: closed by PR #697 on the `zig_run` simp set of #690 (docs/proof-automation.md, kernel-run witnesses): every former workaround site unfolds the run's path with `zig_run` and names only hand-written definitions; `Sync.Handoff.handoff_completes` no longer uses `unroll_sched`.

Request: Kernel run witnesses name the functions on the run's path to its loops, and that path differs between the translations `lake build Proofs` runs against (docs/proof-tools.md, concrete runs of programs with loops). The names are AIR loop ids (`f.loop<id>`) and anonymous-instance hashes, which a new compiler or std patch can change. `Sync.Handoff.handoff_completes` (Proofs/Sync/Handoff.lean) has no list at all: it reaches `Io.Condition`'s wait loops, which 0.16.0 holds in `Io_Condition_waitInner` and its body `loop23` (absent in 0.17.0) and 0.17.1 in `Io_Condition_waitUncancelable` and its body `loop22` (absent in 0.16.0), and `lake build Proofs` runs against the 0.17.1 sync translation (`0.17.1-linux-goldens`). It keeps `unroll_sched`, which finds the loops itself. Needed: a version-neutral way to reach a run's loops. Candidate: the opt-in `--proof-api` (docs/generated-code.md, stable proof interface) already emits `<B>_unfold` and `<B>_loop<k>_step` lemmas under names from the source identity and the loop's pre-order position, never AIR ids; tagging them with one simp set declared in ZigLean (with the model functions that hold a loop, `Zig.osUnfairLockC`) would make every witness `simp only [<set>, Zig.loop.eq_1]` with no names. Rejected: `when_defined` (legacy-to-retire) and `first | delta <0.16.0 names> | delta <0.17.1 names>` (version glue that the next release breaks again). Possible but weaker: moving the theorem out of `Proofs` into a 0.16.0-pinned fixture, as `mailbox_completes` moved to tests/roadmap/sync-contracts/Runtime.lean; it keeps the theorem but drops its 0.17.1 run.

Deletion plan: Done (PR #697): Sync/Handoff dropped `unroll_sched` (the tactic goes with its last use, docs/legacy-retirement.md section 5) and the others dropped their hand-written `delta` lists.

<a id="row-waitgroup-impl-contract"></a>
### #waitgroup-impl-contract No generic wait-group contract (`WaitGroupImpl`) on the full-state logic

Status: **open**. Requester: L21 (retirement of ZigLean/Conc/Spec, PR677).

Progress: open

Request: The retired `WaitGroupSpec` was stated for every client (its instance was a hand transcription of `Io.Threaded`'s private `WaitGroup`). On the full-state logic, the same algorithm (0.15.2's generated `Thread.WaitGroup`) is proved only inside one program (`Proofs/Threadsync/WaitGroup.lean`, `waitGroup_spec`/`waitGroup_safe`), as a client of `MutexImpl` and `EventImpl`. Needed: a `WaitGroupImpl` contract (start/finish/wait for every protocol that has the group: the waiter sees every finisher's writes, every token taken, no deadlock) with 0.15.2's `Thread.WaitGroup` proved against it once for every program, the threadsync program a client. 0.16.0 and 0.17.1 have no public `WaitGroup`; `Io.Threaded`'s pool counter joins this when `Io.Threaded` is translated (`IoSpec`).

Deletion plan: Closes when `WaitGroupImpl` is on main with 0.15.2's `Thread.WaitGroup` proved against it and `Proofs/Threadsync/WaitGroup.lean` uses only the contract (docs/thread-specs.md, "What has no replacement yet").

<a id="row-mutex-impl-relaxed-witness"></a>
### #mutex-impl-relaxed-witness No kernel-checked witness that `MutexImpl` rejects a relaxed `unlock`

Status: **closed**. Requester: L21 (retirement of ZigLean/Conc/Spec, PR677).

Historical note: closed by tests/roadmap/sep-full/RelaxedUnlockCX.lean, checked in CI's full-state step: `relaxed_unlock_not_wp` refutes `MutexImpl.unlock_wp` (c = 2, `Io.Mutex`'s states) for `Io.Mutex.unlock` with a relaxed swap; `no_relaxed_mutexImpl`: no `MutexImpl` has that unlock. The state (thread 0 holds the lock after writing the resource, thread 1 live) is reached from the start memory by real code and proved rules (`FLock.Inv.make`, `FLock.wp_casOn`, `Fits.wp_hold`, `Fits.ofLockAll`), so it does not build `Mem` or ghost values by hand. The WP inversions it uses are library lemmas (`ZigLean/Conc/RunInv.lean`).

Request: The retired `Conc/Spec/MutexToy.relaxed_not_spec` showed that `MutexSpec` rejects a spin mutex whose `unlock` writes with `monotonic` (the next holder misses the previous holder's write). No statement shows the same of `MutexImpl`. Needed: a test (`tests/roadmap/sep-full/*CX.lean` style) that refutes `unlock_wp` for a `monotonic` unlock: a concrete memory satisfying `FLock.Inv` with a holder that wrote the lock's resource, a protocol with `FLock.Fits` (e.g. via `Fits.ofLock`), and the step after which `LockWord.Owns` fails for a live thread.

Deletion plan: Closes when the witness is in tests and checked by its fixture's check script.

<a id="row-guard-lifeline-mirror"></a>
### #guard-lifeline-mirror build-guard mirrors a lifeline ticket in `merge/` for guards of checkouts before PR #661

Status: **open**. Requester: P1c (elastic build-guard admission, PR #661).

Progress: open: transitional compatibility with guards of older checkouts (not an fsym engine gap; recorded here as the deletion plan CLAUDE.md asks for). Triage 2026-11-24: DUE. The plan's date (2026-11-19) has passed; `Admission.mirror`/`mirror_lifeline` are still in scripts/build-guard.py. What is left is the plan's check at a main-health run (every running build-guard on arc and on the Mac comes from a checkout that contains #661's merge) and then the deletion in one infrastructure PR. Not done in the triage: the check must run on both hosts at one moment and the change touches the guard every running lane shares.

Request: PR #661 moved an elastic workload's lifeline ticket from `<lock>.d/merge/` (where guards before #661 read every ticket as a drain ticket, so a lifeline there drained the shared host beside free memory) to `<lock>.d/lifeline-tickets/`. Guards before #661 do not see that directory, so one of them as a large or exclusive queue head could keep the queue from a lifeline until its --lock-wait. Until no such guard runs, a lifeline whose turn it is mirrors its ticket in `merge/` under a time-0 name (`Admission.mirror_lifeline`) while no `lifeline_aware` head publishes a reservation.

Workaround sites: `scripts/build-guard.py`, `tests/roadmap/build-budgets/test_guard.py`, `docs/build-budgets.md`

Deletion plan: Delete `Admission.mirror` and `mirror_lifeline` (and the `lifeline_aware` mark, which only it reads), the mirror part of `test_the_lifeline_goes_ahead_of_every_exclusive_ticket` and the mirror paragraph of docs/build-budgets.md#elastic-workloads in the first PR after 2026-11-19 whose check shows no older guard running: at one main-health run, on arc and on the Mac, for every running build-guard process (`ps -eo pid,args | grep build-guard.py`), its checkout (the script path when absolute, else the process's working directory: `readlink /proc/PID/cwd` on arc, `lsof -a -p PID -d cwd -Fn` on the Mac) contains #661's merge commit (`git -C <checkout> merge-base --is-ancestor <merge> HEAD`). Then close this row.

<a id="row-fstepin-addrs"></a>
### #fstepin-addrs FStepIn does not keep the blocks' addresses, so a futex key of another block is lost across a frame step

Status: **closed**. Requester: S6e (audit finding S6, futex keys, #668); maintainer decision 2026-11-05: option A.

Note: Rejected: option B, a field `a : Nat` (the word's address) in `LockWord` with a memory-independent key. It is a per-object special case that FCond, FSem and FEvent would each repeat, and every LockWord construction would supply the address. Option A strengthens what every client of `FStepIn` gets and weakens nothing.

Historical note: closed by PR #681: `FStepIn.addrs : m.SameAddrs m'` (ZigLean/Conc/Clock.lean) replaces the field `blocks` (now the theorem `FStepIn.blocks`), with the library lemmas `Mem.SameAddrs.refl/trans/of_blocks/of_push/of_set/size/addrIn_eq` and `Mem.sameAddrs_write` (ZigLean/Mem/Lemmas.lean)

Request: With the futex queue keyed by `FutexKey` (#668), a lock word's invariant names keys: its own (`Mem.wordKey`), and in `LockWord.nest` the keys of other blocks' words (a nested lock's word). `FStepIn` kept only `m.blocks.size ≤ m'.blocks.size`. The word's own key still transports through its cells (the step keeps the word's bytes and block), but a key of another block does not. Counterexample: a frame step by the lock's owner that replaces block `b'` (another lock's word, not in the frame) by a block at another address satisfies every old `FStepIn` field, and `LockWord.nest k` read in `m` (`m.keyAt ⟨b', o⟩ false = some k`) is false in `m'`; so `WInv` is not stable under a frame step and the FLock rules cannot be proved. The model never does this (a block never moves; every `addr :=` is a new block: `Mem.afterAlloc`, a mapping, a moving `mremap`), so the step relation can say it. Needed: a field `addrs : m.SameAddrs m'` of `FStepIn`, discharged at every producer by general lemmas.

<a id="row-two-lock-product"></a>
### #two-lock-product The generic two-lock product over FLock (lock nesting) is not built yet

Status: **open**. Requester: L8q/L8r lock-order work (Step 2), #693; parked by the coordinator 2026-11-05.

Note: Not unsound: no client relies on a two-lock product yet; a nesting client today proves its own `U` (`Fits.nap`/`unnap` hypotheses).

Progress: PARTLY DONE. Landed: `Fits.stable` gets the step's `FLock.Transfer` (decision (a), #696); `Holds.regroup`, `FOwned.move` (ThreadOwned.lean) and `FLock.Pair`/`Pair.symm`/`part_ba`/`Pair.otherInv` (LockPair.lean, #693). PARKED (coordinator, 2026-11-05: finish open work, start nothing new): (1) the product invariant: one lock's rest is the other's word, the other's resource (free or held) and a common rest, with the `Off` facts and their mirror; at A's acquire B's `FOwned` is rebuilt from `Transfer`'s `A.FreeRes G rX m h` by moving each B-held resource into its holder's part (`FOwned.move`), because `Res.know`/`gh` do not cancel, so an existential free resource in `U` cannot be matched to `A.Inv`'s witness; per-witness forms of `Inv.restIn`/`lockResIn` (Word.lean) help; (2) the FLock version of `Sem.Inv.partTick`; (3) `waitNest` at FLock level; (4) a two-mutex client fixture over `MutexImpl`, generic over every `MutexImpl`; (5) the product API on #637 (RwLockImpl). 2026-11-06 (B1, #715): item (1) built in LockProd.lean without a stored witness: a lock's `U` keeps only the other lock's `FLock.Facts` and `FLock.Keeps` (its free resource, its holders' resources as `sepN` with `Mem.Owns`, the `Off` facts), never its `FOwned`; `Pair.swap`/`Pair.inv_iff` rebuild either lock's invariant from the other's (`FOwned.out`/`into`), so one protocol invariant serves both `Fits.inv`. `Keeps.otherStep`/`Keeps.cur`, `Pair.U_stable`/`U_atStop` give the other lock's `stable`/`atStop`. 2026-11-07 (B1, #715, after F4 #713): item (1) done: `Keeps.setA`/`U_setA` (nap/unnap relabel), `Keeps.partStep`/`U_partStep` (a step on a part; `Inv.wp_liftMem`'s continuation now gets the rest's `FStepIn` with its read shares, `FStepIn.dropMid`, since `.heap.erase` loses the other lock's share bytes), read shares (`Keeps.owns`/`Facts.free` are `OwnsRes`; moving the held resources into the parts needs `FLock.NoGatherHeld`, `NoGatherHeld.of_R`). Item (2) done: `Pair.U_partTick` (the other lock kept under `PartTick`, for `Fits.kstep`). Item (3) done: `FLock.Inv.waitNest` (a holder's private wait at a shared word of its nest; a nest futex that is another lock's word is that lock's code, `Pair.otherInv`). Left: (4) the two-mutex client fixture over every `MutexImpl` (it builds both locks' `Fits` from `Pair.U`; its part steps reach `U_partStep` only through a rule whose continuation gets the rest's `FStepIn` with its read shares: `Fits.wp_hold`/`wp_holdParts`'s `hU` and `wp_liftPartW`'s continuation still get the cells frame and must forward it as `Inv.wp_liftMem` does), (5) the RwLock product (B2). 2026-11-07 (B2): item (5)'s interface is fixed by `FRw.Fits` (`ZigLean/Sep/Full/RwLockImpl.lean`): one protocol with `M.Fits W.prim P UM okM` (the outer mutex, with the rwlock and the semaphore's places as its primitive) and `S.Fits P US okS` (the semaphore next to its mutex `L`), `M.Pair L`; the product must build both for a client protocol. 2026-11-09 (cond-frame, #735): the frame gap of (4)/(5) closed: `Fits.wp_hold`/`wp_holdParts`'s `hU`, `wp_liftPartW`/`wp_liftPartWCur`'s continuation, `FPrim.ofWords`' own-part step (`Fits.wOwn`, so `FCond`/`FEvent.wp_liftPart*`) and `FSem.Move.hold` carry `FStepIn (wordR ⋆ rX).owned … (wordR ⋆ rX).shared` as `Inv.wp_liftMem` does; clients take the cells with `FStepIn.cells`. Left: (4) the builder of both locks' `Fits` from `Pair.U` and the two-mutex fixture; the other lock's `Keeps` over the other lock's primitive steps (an atomic op at a word, a pool move); (5) the RwLock product. 2026-11-09 (two-lock-builder, #736): item (4) done: `FLock.Pair.fits` builds one lock's `Fits` at the product rest `Pair.U` from the client's obligations at its own rest (`ok`, `noGather`, `holdLive`, and `away`: a thread whose step in A's code queues it is away from B, `LockWord.Queue`), `fitsEmpty` for `FPrim.empty`, and `fitsOrder` both locks' `Fits` for a lock order (`holdLive_inner`/`holdLive_none`); `Fits.unaway` (away -> out, on `Inv.ghostOff`/`WInv.ghostOff`) is the relabel back. The fixture `Proofs/Sync/NestedMutex.lean` (lock A; lock B; unlock B; unlock A over every `MutexImpl`, instance `FLock.prodA`/`prodB`/`prodPair`). The other lock's `Keeps` over a primitive's own steps: `Keeps.stepIn` (any `FStepIn` whose frame covers the kept side; `Keeps.partStep` is an instance), `Keeps.wordStep`/`U_wordStep` (an atomic op at another word: `RestStep` and the `FStepIn` family `Inv.wordStep` takes). Left: (5) the RwLock product, blocked by the `RwLockImpl` contract: `S.Fits` extends `L.Fits`, so `P.inv` has `L.WInv`, whose `Queue` admits a waiter at another futex only at `L.away`/`holdsAway`; `lock_wp`/`lockShared_wp` take `W.Out g` (`L.ph g = .out`) and their outer-mutex lock may sleep at `M`'s futex, so `M.Fits.stable` at that step is false for every protocol (and an `okM` that excludes it makes the rules vacuous); mirror: `unlockShared_wp`'s semaphore-mutex lock with `M.ph g = .out` (the writer's semaphore wait at `M.holds` is covered by `mnap`/`munnap`). Options (maintainer): callers at `L.away` (and `M.away` for `unlockShared`) in the contract, or `FRw.Fits` carrying the `away` relabels' `U`-stability (`Fits.goAway`/`unaway`'s `hU`, as `mnap`/`munnap` carry the nap's). Also `FRw.Step`'s memory relation (`m' = m ∨ RestStep`) needs the `FStepIn` family for `U_wordStep` to keep the other lock. DECIDED (maintainer 2026-11-09 on #737): option (b), `FRw.Fits` carries the relabels' `U`-stability (`laway`, `lunaway`, `maway`, `munaway`; callers stay at `W.Out`), and `FRw.Step`'s memory relation is `RestStep` with the per-frame `FStepIn` facts (`Inv.wordStep`, `Keeps.wordStep`). SECOND OBSTRUCTION (found implementing (b)): `FRw.Fits`'s views had `okM`/`okS` at any place of the other lock, so the outer mutex's futex wait at `L.out` would break `L.WInv`'s `Queue` (counterexample: after `lock`'s `+2` at `L.out`, the outer mutex's failed first try, then its futex wait). DECIDED (maintainer 2026-11-09 on #737): option (i), each view at the place its code runs: `m : M.Fits W.prim P UM (okM ∧ L.ph = away)`, `s : S.Fits P US (okS ∧ (M.ph = away ∨ holdsAway))`; rejected (ii) callers' `okM`/`okS` at the relabelled ghost value, (iii) impossible. THIRD OBSTRUCTION: the relabel back after `M.lock` (`L.set (M.set (L.set x .away rnil) .holds rL) .out rnil`) equals the contract's `M.set x .holds rL` only if the two locks' `set`s commute, which no `FLock.Pair` law gave. DECIDED (coordinator 2026-11-09, delegated): option (A), field `FLock.Pair.set_comm` (the two locks' coordinates of one ghost value are independent; `Pair.symm`, `prodPair` by `rfl`), with `Pair.set_around`; rejected (B) an `FRw`-only field (every exact-ghost two-lock client needs it), (C) existential ghosts in the posts (weaker). PR #737: decisions (b), (i), (A); `Fits.lAway`/`lUnaway`/`mAway`/`mUnaway`, `Fits.okM_m`/`okM_part`; `IoRwLockCode`'s walks relabel `L` around each outer-mutex call (`lock`, `unlock`, `lockShared`'s slow path) and `M` around the last reader's post. Left for (5): `FRw.Inv` at `L`'s side (`⋆ rX₀`) and `FRw.Fits.ofProduct` (both views from `Pair.U`) with a generic fixture. 2026-11-09 (rw-product2): `FRw.Inv.frame` (the invariant at the common rest gives it next to either lock's side). FOURTH OBSTRUCTION (contract, maintainer): `FRw.Step` admits steps no word op takes, and `M.Fits.kstep` must keep `P.inv` over all of them, so no protocol whose invariant holds where `lock`/`lockShared` run meets `FRw.Fits` (independent of the product). Counterexamples: (A) the writer at `ww` in the semaphore's wait (`S.wt`, a reader in) relabels itself `wi` with the code's `+1`-shaped RMW: every `Step` conjunct holds, then `wtw` fails; (B) the writer at `wi`, holding `M`, no reader, takes the free resource with the code's `-1` but at `ww` (not `wr`): `RwPosted` turns true, `S.cnt` 0 -> 1 (`cnt_posted`) while the count cell still holds 0, so `L.Inv` (`L.R = count ⋆ Pool`) fails; (C) any word op whose `Step` split puts `L`'s free resource (the count cell) into `rF` and `t`'s part (`rX = cells ⋆ (rF ⋆ rO)` is any split): `L.Inv` after fails. Proposed: `Step` adds `S.place.ph (G t) = (.out, .out)` (word ops run out of the semaphore's code), `RwPosted W.ph G' ↔ RwPosted W.ph G` (a word op neither posts nor takes), and the split is the invariants' own (`W.FreeRes` of `rF` at `G, m` and of `rF'` at `G', m'`, with `rest`'s off-word facts), with a library uniqueness lemma for the rest's witness (`R_fixed`, `R_plain`); every op lemma meets them (M exclusivity for the writer ops, the CAS's writing bit for the fast reader). DECIDED (coordinator, 2026-11-09 on #738, under the maintainer's long-term delegation): the proposal as stated; rejected (2') a per-move list of `W.ph` (less abstract: it enumerates the code) and (3') a frame form of the split (every instance would prove the split's uniqueness). Landed on #738: `FRw.Split` (rest's split without ownership), `FRw.Moves` (what an op keeps of the rest), the `Step` conjuncts, `Split.unique` (the generic rest-witness uniqueness, over `rsum_cancel` and `Ghost.sharesOf_cancel`), every op lemma (`Inv.load`, `addW`, `enterW`, `takeW`, `giveW`, `addR`, `subR`) giving `Moves`, `Fits.atWord` turning it into the `Step` facts, and the word rules taking `S.place.ph g = (.out, .out)` (`splace_out`, `Fits.splace_m`, `Fits.splace_l`), discharged in the `IoRwLock` walks from `Out`. Next PR: `FRw.Fits.ofProduct` (both views from `Pair.U`, the semaphore view `⟨hp.symm.fits …, ok_s, win⟩` with `C.Win` lifted from the base `U₀`) and the generic fixture next to `Proofs/Sync/NestedMutex.lean` with the base invariant (a thread in `L`'s lock code, at `S.wt` or waiting at `C` is at `M`'s `away`/`holdsAway`; `S.wt` only at `ww`). 2026-11-09 (rw-product3, #739): the outer mutex's view landed in `ZigLean/Sep/Full/RwLockProd.lean`: `FRw.U_step` (a `Step` keeps `Pair.U L U₀` at `M`: `L` kept by `Keeps.wordStep`, its resource unchanged since `Step` keeps `RwPosted` (`FRw.lR_eq`), `t`'s new part apart from its `L`-held resource by `M`'s invariant after the step, `L`'s side owning no state-word byte by `FOwned.rest_noShare`; `Split.unique` puts `L`'s side in `Step`'s rest of the rest, so the common rest after the step is the new cells, the new free resource and the same rest of the rest, with `W.Inv` there by `Inv.unframe`/`owns_split`; the client keeps `U₀` given `W.Moves` at the common rest) and `FRw.fitsM` (`M.Fits W.prim P (Pair.U L U₀) (okM ∧ L.ph = away)` by `Pair.fits`; the product gives `away`, `noGather`, `ok_calm`, `lR`, `sub` by `Inv.frame`, `kstep`). Left for item (5): the semaphore's view (`hp.symm.fits` at `S.prim`: `M` kept over `FCond.MStep` at the condition's words, including the futex sleep at `C.Ep`, where `M`'s queue admits `t` only at `away` or at `holdsAway` with `C.Ep` in `M`'s nest (the base invariant, stated at `U₀` like `Pair.fits`'s `away`), and over `FSem.Move` (`Keeps.stepIn`); `FPrim.ofWords`' `Sub` next to `M`'s side), then `FRw.Fits.ofProduct` (the relabel fields by `Pair.U_setA`, `wtw`/`wlive` from `U₀`, `win` from `C.Win U₀`) and the generic fixture next to `Proofs/Sync/NestedMutex.lean`. 2026-11-09 (rw-product4, #740): `ZigLean/Sep/Full/CondProd.lean`, once for every lock `B` and condition `C`: `B` kept over every step of the condition's code (`FLock.Pair.Keeps.mstep`: `same`, `resume`, `woken` by `Keeps.cur`/`Keeps.queue`; `op` by `Keeps.wordRun` over `Word.actualRun_rest`/`actualRun_fstep`; the futex sleep at `C.Ep` by `Keeps.sleepAt` over `LockWord.WInv.push`, `t` `away` from `B` or at `holdsAway` with the epoch's key in `B`'s nest, as `Keeps.otherStep`; `wake` by `Keeps.wakeAt` over `WInv.wakeOff`), with `Keeps.relabel` (new ghost values keeping `B`'s places), `Keeps.queue`, `Keeps.wordRun`, `Keeps.sleepAt`, `Keeps.wakeAt` and `WInv.push` in `LockProd.lean` for any lock and futex word, and `FPrim.ofWords_sub_rsum` (a primitive over futex words keeps its `Sub` next to `B`'s side). FIFTH OBSTRUCTION (the semaphore's view; decision needed): `Pair.U B U G rXA m` pins `B`'s word cells in `A`'s rest to the memory's exactly (`side B m`), but a step on a thread's own part keeps the frame's cells only up to `Cell.norm` (the block's size and live start: `munmapTail'`, `mremapShrink'` of a mapping whose extent the thread owns, `ZigLean/Sep/Full/Mmap.lean`), and `FSem.Move.hold` (`rX' = rX`) and `FPrim.ofWords`' own-part case (`rX' = W.cellsR m' ⋆ rY`) fix the rest after the step. Counterexample: the rwlock in a two-page mapping whose extent `t` (holding `L`) owns; a `Move.hold` that unmaps the second page changes the size field of `M`'s word cells in `m'` while the step's `rX'` keeps the old cells, so `Pair.U M U₀ G' rX' m'` is false for every `U₀`, and `S.Fits P (Pair.U M U₀) _`'s `kstep` cannot hold (`Keeps` itself is kept: `Keeps.stepIn`, with `side` up to `FHeap.Sim`). Options: (A, recommended) `Pair.U` with `B`'s side as stored in the rest, equal to `side B m` up to `Cell.norm` (heap `Sim`, same knowledge and ghost): a library change in `LockProd.lean` (`swap` through `FOwned`'s congruence over `Sim`, the `U_*` lemmas, `fits`, `fitsOrder`), `RwLockProd.lean` and the fixture; no contract changes; (B) the primitives' steps rebuild their rest at the new memory (`FSem.Move.hold`, `FPrim.ofWords`): changes `FSem.Fits`/`FCond.Fits`' step relations (contracts), rejected; (C) a `Sim`-closure of `Pair.U` for the semaphore's view alone with a second `Pair.fits`: rejected (two mechanisms). DECIDED (coordinator 2026-11-09): option (A). 2026-11-09 (rw-product5, #741): `Pair.U B U G rXA m := ∃ sB rL rH rX, rXA = sB ⋆ rX ∧ Res.Sim sB (side B m rL rH) ∧ B.Keeps G m rL rH rX ∧ U G rX m` (`Res.Sim`: the same bytes up to `Cell.norm` with the same tags, knowledge and ghost state; `LockProd.lean`); `Pair.inv_side`, `FLock.FreeRes.congrX` and `Transfer.congrX` give the exact side back, so `Pair.fits`' `stable` statement is unchanged and its `sub` is at the stored side; `Keeps.partStep` (any new rest beside the stored side), `Keeps.stepAt`, `Keeps.cellsOf`; `swap`, `inv_iff`, the `U_*` lemmas, `fitsOrder`, `FRw.U_step`/`fitsM` and `Proofs/Sync/NestedMutex.lean` over it. The semaphore's view: `FLock.Pair.U_semStep` (`CondProd.lean`, every lock `B`, condition and semaphore: `FSem.prim`'s steps keep `Pair.U B U₀`: the condition's code at a word by `Keeps.mstep` then `Keeps.relabel` beside the word's new cells, `rest_words`/`Keeps.words`; the own-part step by `Keeps.partStep`; `Move.enter` by `Keeps.relabel`; `Move.hold` by `Keeps.stepAt` with `B`'s cells from `L`'s invariant after it), and `FRw.fitsS` (`RwLockProd.lean`: `S.Fits P (Pair.U M U₀) (okS ∧ M away/holdsAway)` by `W.pair.symm.fits` at `S.prim`; `M.R = emp` and the layout (`c_apart`) give that `M`'s side owns no byte of the condition's words, and the layout that the epoch's key is not `M`'s (`ep_key_ne`); the client gives `U₀`'s obligations, that `U₀` keeps the condition and the semaphore, and that a waiter of the condition is `away` from `M` or holds it at `holdsAway` with the epoch in `M`'s nest). Left: `FRw.Fits.ofProduct` (the relabel fields `mnap`/`munnap`/`laway`/`lunaway`/`maway`/`munaway` by `Pair.U_setA`, `utake`/`upost` by `Keeps.relabel` at `M`'s side, `wtw`/`wlive` from `U₀`) and the generic fixture next to `Proofs/Sync/NestedMutex.lean`. 2026-11-09 (rw-product6): `FRw.Fits.ofProduct` (`RwLockProd.lean`): `FRw.Fits` from the two views (`fitsM`, `fitsS`) and the client's obligations at `U₀`; the relabels around the other lock's code by `Pair.U_setA`, the writer's take and the last reader's give (`utake`, `upost`) by `FLock.Pair.U_relabel` (`LockProd.lean`: a relabel of one thread that keeps its place and held resource at `B`; `M` holds no bytes, `FLock.Facts.held_heap`), `wtw` at `U₀`. SIXTH OBSTRUCTION (blocks the fixture, so the closing condition; framework, maintainer): `S.Fits`' `kstep` keeps `P.inv`, so `U₀` and with it `FRw.Inv` (`fitsM`'s `hsub`), over every `FSem.Move.hold` and `FPrim.ofWords` own-part step, whose frame `FStepIn (wordR ⋆ rX).owned m m' (wordR ⋆ rX).shared` (the `FTTriple` step relation, `WP.liftMem_fownedR`; #735) admits a new read by the stepping thread of any byte of the rest's partial shares. `FRw.Owns` needs every access to the free resource's shared bytes ordered before every live thread or the word's newest release, or a read below a reader's clock (the writer's take turns the share exclusive, `Owns.toThread`). Counterexample: a reader `u` at `rd (1/2) H`, the free resource `shareRes H (1/2)` in the common rest, the writer `t` at `ww` holding `M` at `holdsAway` and `L` in the semaphore's wait; a `Move.hold` that stays and whose step reads a byte of `H` (in the rest's `.shared`) records an entry at `t`'s bumped clock, after the word's newest release and not below `u`'s clock, and `t` is no reader, so `FRw.Owns` fails after it: `U₀ G rX₀ m'` holds for no `U₀` with `hsub`. The same holds for a non-reader's step on its own part (`Inv.wp_liftMem`) while readers hold shares, so no protocol in which a reader and the writer's drain path meet satisfies `FRw.Fits` today. Options: (A, recommended) the frame admits a read only of bytes the stepping resource itself shares (`hR := frame.shared ∩ own.shared`; a load needs a positive fraction, `Mem.BytesRead`), from `WP.liftMem_fownedR` through `Inv.wp_liftMem`, `Move.hold`, `FPrim.ofWords` and the `wp_liftPart` family, so a base invariant 'only readers hold shares of `H`' keeps `FRw.Owns`; (B) `FRw.Owns` orders only writes of shared bytes (option R, as `LockWord.OwnsRes`): rejected, the writer's take needs every earlier read ordered (`ShareRaceCX`); (C) `Move.hold`/`ofWords` without read shares alone: rejected, client part steps hit the same and the rules get their frame from `Inv.wp_liftMem`. DECIDED (maintainer 2026-11-09, option (A), "the most long-term clean version"; rejected (B), (C) as above). 2026-11-09 (frame-reads, #743): the frame admits a read only of bytes the stepping resource itself shares: `FTTriple`'s step relation is `FStepIn rF.owned m m' (rF.shared.inter r.shared)` (`Heap.inter`), as are `ThreadLocal`'s and `CTriple.Run`'s (which now carries the segment's start part); `WP.liftMem_fownedR`/`fownedCurR` hand on `rO.shared.inter (own t).shared`, and `Inv.wp_liftMem` and its family, `Fits.wp_hold`/`wp_holdParts`' `hU`, `wp_liftPartW(Cur)`, `FPrim.ofWords`' own-part step (`Fits.wOwn`) and `FSem.Move.hold` the rest's shares that the stepping thread's part and held resource share (`rsum (part g) (held g)`); `Keeps.stepAt`/`partStep`/`U_partStep` keep the other lock over any read set. Every rule and client discharges it from facts it had (a load reads frame bytes only where the resource holds a partial share, `Holds.frame_shared`; a later step of the same thread reads shares its start part has, `FStepIn.transPart`). Left for item (5): the generic RwLock fixture next to `Proofs/Sync/NestedMutex.lean` (the base invariant 'only readers hold shares of `H`' now keeps `FRw.Owns` over own-part steps). SEVENTH OBSTRUCTION, part (a) (rw-fixture lane, 2026-11-09): `FRw.Fits.m`'s `ok` was `okM ∧ L.away`, and `okM` is blind to the rwlock's place (`okM_set`), so the writer at `wr` holding `M` (the post of `lock_wp`), relabelled `away` from `L` (`laway`), is `ok`; `FLock.Fits.stable` then asks `UM` after any release step of `M` from there, and `UM` keeps `FRw.Inv` (`prim.Sub`), whose `wm` (a writer holds `M`) is false after it. So `P.inv` holds at no post of `lock_wp` and the writer's rules are vacuous (kernel control tests/roadmap/sync-contracts/RwLockFitsCX.lean, `writer_release`). DECIDED (maintainer 2026-11-09, option A): the outer mutex's view runs only at the primitive's calm places, `m : M.Fits W.prim P UM (fun g => okM g ∧ L.ph g = .away ∧ W.prim.calm (W.place.ph g))`. Rejected: (B) drop or weaken `Inv.wm` (writer exclusivity needs it); (C) `laway` only at calm places (a `Step` `wi → wr` at `L.away` still reaches the bad state). 2026-11-09 (rw-calm, #744): `FRw.Fits.m` at the calm places; `IoRwLockCode` calls `M` only there (`lock` at `wi`, the slow lock at `out`, `unlock` at `out` after `and ~1`, the slow reader's unlock at `rd`: `FRw.Fits.okM_awaySet`, `Fits.okM_away`'s calm premise); `Fits.okM_m`/`okM_part` take `t` out of the semaphore's code; `FRw.fitsM` (its client `stable` gets the calm fact) and `FRw.Fits.ofProduct` at the new filter; `RwLockImpl`'s rules unchanged. Part (b) (`FLock.Fits.stable` at the code's place transitions) is lane lock-transitions. Part (b), `cx_nap_wait`: the writer naps `M` (`holdsAway`) asleep in the semaphore's wait at `C.Ep` (in `M`'s nest); the slow reader at `M.out`, `rd`, `L.away`, `okM` (just after its `M.unlock`) may step straight into `M`'s futex queue, since `FLock.Fits.stable` quantified over every place change; with both asleep `M.holdLive` at the writer and `FRw.Fits.wlive` are false for every RwLock protocol. DECIDED (maintainer 2026-11-09, option (A)): `stable` quantifies only over the lock code's place transitions plus an entry premise for a step from `out`; rejected (B) liveness only if strict (weakens `noDeadlock`/`not_ABBA`), (C) a liveness premise (false), (D) a new lock place after unlock (`stable` still admits the step from it into the wait). 2026-11-10 (lock-transitions, #745): `LPh.next` (the rules' transitions: `out` to `out`/`spin`/`wait`/`holds`, `spin` to `spin`/`wait`/`holds`, `wait` to `wait`/`spin`, `holds` to `holds`/`wake`/`out`, `wake` to `wake`/`out`); the entry is a field `FPrim.enter` (the primitive's places where its code calls `lock`, as `calm`; not a `Fits` parameter: every rule and contract is generic in `K` already) and `stable` gets `(L.ph (G t)).next p` and `L.ph (G t) = .out → K.enter (K.pl.ph (G t))` in place of `≠ gone/away/holdsAway`; the rules from `out` and `MutexImpl.lock_wp` take the entry place; `FPrim.empty`, `ofWords` and the semaphore enter everywhere, `FRw.prim` only at `out` and `wi` (`IoRwLock` proves it at its two `M.lock` calls). 2026-11-10 (rw-fixture, item (5) groundwork): `FRw.Owns.lockStep`/`FRw.Inv.lockStep` (the rwlock's invariant over a step of another lock word's code) and `FRw.Inv.otherStep` (at the product's common rest over either lock's `Fits.stable` step: the rest owns no byte of the stepping lock's word, not even a share). Still open for the fixture `Proofs/Sync/RwLockFixture.lean`, found while scoping its `U₀` (no contract change): (i) `FSem.Fits.win` needs an epoch bound in `U₀` (the window facts of `Proofs/SemCounter/Protocol.lean`'s `Lg`: `ehb`, `f0`, `rc`, `f2`, `f3`, `f4`, `incS`, kept over the condition's steps), best as a library window lemma for a condition with one waiter; (ii) `FRw.Inv` and `(C.prim L).Sub` state the words' cells exactly, and a hold or own-part step (`FSem.Move.hold`, `FStepIn`) keeps frame cells only up to `Cell.norm`, so `U₀` pins the rwlock's block (its extent in the common rest, as `SemCounter`'s `IoRest`, `cells_same`); (iii) an `FRw.Inv.stepIn` over an `FStepIn` whose frame holds the common rest: an old access may be narrowed, and `Owns`' reader clause needs `e.Touches r.shared`, so it uses that the free resource has no exclusive byte while a reader is in (`FreeRes`); (iv) liveness (`M.holdLive` at `C.Ep`, `wlive`) needs in `U₀` that every futex waiter is at `M`'s, `L`'s or the epoch's key and that a reader at `rd` is in neither lock's wait. 2026-11-10 (rw-stepin, #748): (iii) done: `FRw.Inv.stepIn` (with `FRw.Owns.stepIn`, `FRw.FreeRes.bytes`; `FRw.Inv.keep` is its and `Inv.lockStep`'s shared part) over an `FStepIn` whose frame holds the rest, reading only shares: the word's cells exact (the pin of (ii)), the rest's bytes live, and a step that may read a byte of a reader's heap is a reader's (the client's "only readers share the readers' heap", sixth obstruction's decision). 2026-11-10 (rw-takepost, #749): the semaphore's rest over the rwlock's own steps and the take/post relabels: `FRw.semSub_step` (an `FRw.Step` keeps `FSem.prim`'s `Sub` at the common rest, for `fitsM`'s `kstep`, given the client's `hRoff`: no resource with `R` has a cell of the condition's words), on the generic `FSem.Sub.fstepOut`/`Sub.otherLock` and `FCond`/`FSem` `Inv.outStep`/`otherLock`/`fstepOut` (CondProd.lean; `Sub.otherLock` for `fitsM`'s `stable`), `FSem.Inv.monoTk`, `LockWord.Step.waitersAt`, `LockWord.WInv.before_fstep`, `cellsAt_swap`; `FRw.Inv.relabelBusy`/`take`/`post` for `FRw.Fits`' `utake`/`upost`. Left for the fixture: (i) the window lemma for a one-waiter condition, (ii)/(iv) the cells pin and the liveness/placement facts in `U₀`, then `Proofs/Sync/RwLockFixture.lean`. 2026-11-10 (rw-window, #750): (i) done: `ZigLean/Sep/Full/CondWindow.lean`, once for every condition and lock: `FCond.Win1` (SemCounter's window facts `ehb`, `f0`, `rc`, `f2`, `f3`, `f4`, `incS`, plus `one`: at most one registered waiter, which `rc` keeps since a registration comes from the load), `Win1.win` (a rest that keeps it has `FCond.Win`), `Win1.step` (over every `FCond.prim` step, word and own-part, given that a signaller holds the mutex), `FSem.Win1.semStep` (over every `FSem.prim` step, given the client's `hent`: no waiter is registered at `Move.enter`), `Win1.keep`/`enter`/`of_out`, `FLock.WordHB.relabel`/`fstep`. `Proofs/SemCounter`'s `Lg`/`cstep` can move onto it (optional, separate PR). Left for the fixture: (ii)/(iv) the cells pin and the liveness/placement facts in `U₀`, then `Proofs/Sync/RwLockFixture.lean`. 2026-11-23 (rw-shares): the fixture's base cannot keep `Inv.stepIn`'s `hrd` (only readers hold shares of the readers' heap) as a bare clause: `Pair.fits`' `tick` gave the client an arbitrary new part without the tick's evidence, and `FRw.Step` does not constrain the stepping thread's new part, so a thread leaving `rd` needs counting. No contract change: (a) share conservation in `LockProd.lean`: `Holds` accounts every share exactly, so over a step that changes one thread's ghost value the sum of that thread's and the rest's shares of a location is kept (`FOwned.share_sum`, `FLock.Inv.share_sum`; `Inv.share_keep` at an unchanged rest, `Inv.own_share`); (b) `Pair.fits`/`fitsEmpty`/`fitsOrder` (`tickA`, `tickB`) and `FRw.fitsM`/`fitsS` take the client's `tick` as `FLock.Pair.TickKeeps`: the other lock's side and `Keeps` as in `stable`, and the lock's invariant before and after the tick (the client gets more). A product client that shares a heap therefore keeps the exact-share clause in its `U₀` (each thread's part holds exactly its place's fraction of each shared byte). Left: that clause, the cells pin and the liveness/placement facts in the fixture's `U₀`, then `Proofs/Sync/RwLockFixture.lean`. 2026-11-23 (rw-fixture): the clause is `FRw.Shares` (`RwLockProd.lean`: while a reader is in, each thread owns, at the outer mutex, exactly its place's fraction of each cell of the readers' heap), with `Shares.rd` (`Inv.stepIn`'s `hrd`), `Inv.rest_share` (the rest holds a positive share then), `Shares.keep` (a tick, a step on a thread's own part) and `Shares.congr` (a relabel); `LockProd.lean` gains `FOwned.share_others` (the other parts' share of a byte, with the part's and the rest's the byte's total, none where the rest holds the byte as a cell), `share_of_cell` (the first reader's share) and `share_zero_of_cell`, lifted to `FLock.Inv`. OPEN QUESTION (ninth obstruction, maintainer): `Shares` over the rwlock's own `Step`. With a reader before the step it follows from `Inv.share_sum`; for the first reader from a free resource it follows from `share_of_cell` (the rest held the bytes as cells, so no thread held a share). But `Step` also admits a thread at `wr` or `rp` moving straight to `rd` (no op of the code does that): before it the resource is away (`Busy`, the free resource `rnil`), the invariant does not say where its bytes are, and after it the new reader's share and the other threads' are fixed only up to their sum, so a non-reader that holds a share of those bytes may read them and `Inv.stepIn`'s `hrd` fails. Failure scenario (reasoned by hand, not kernel-checked yet): writer `t` at `wr`; thread `v` holds a share of a byte `l` of a heap with `R` (its own bytes; nothing in `FRw.Inv` or a base kept over ticks excludes it while the resource is away); `Step` `wr -> rd q H` with `H l` a cell; then `v`'s read of `l` on its own part breaks `Owns` (no reader's clock covers it). Options: (B, recommended) `Step` states that a thread enters `rd` only from `out` and a reader keeps its fraction and heap (`W.ph (G' t) = .rd q H -> W.ph (G t) = .rd q H or W.ph (G t) = .out`), true of every op (`Inv.addR` is `out -> rd`), in the family of the 2026-11-09 decisions on #738; every instance op lemma gives it. (A) no contract change: the client's base keeps an ownership closure of the protected bytes (owned only by the free resource, the readers, the pool or the thread at `wr`/`rp`) over every step kind, which needs ownership accounting over allocation and is not derivable for a thread that frees them. Left: that decision and `Shares.step`, the cells pin and the liveness/placement facts in the fixture's `U₀`, then `Proofs/Sync/RwLockFixture.lean`. 2026-11-24 (rw-fixture-2): the fixture's base starts as a library structure, for every `W`: `FRw.Base` (RwLockBase.lean: `winv`, `sub`, `win` as `FCond.Win1`, `shares`, `pin`) with `Base.atStop` and the tick obligation of both views (`Base.tickM`, `Base.tickL`; in the semaphore's view the outer mutex's invariant before and after the tick comes from `Pair.swap`, at rests that differ by the semaphore's mutex's side, which holds no share: `FLock.Keeps.side_share`, `lR_share`, and `FLock.Inv.share_keep`/`Shares.keep` now take rests with equal shares). The cells pin is generic (LockRest.lean): `Res.Pins` (the rest holds the block's extent authority), `FLock.Inv.pinned`, `Inv.cell_pinned`, `Inv.cells_pinned` (`Inv.stepIn`'s `hcells`), `Inv.rest_live` (`hbl`). 2026-11-24 (rw-fixture-3): `FRw.Shares` is stated on the parts of the threads that are not joined (not on `M.own`: a relabel of a lock's place gets no `M.Inv`, so the held resource's share could not be shown zero; `FLock.Inv.held_share`, `Inv.own_share` convert). `Base` gets the place couplings `wt` (only the writer at `ww` is at the semaphore's `wt`: `wtw`) and `nap` (a thread in the semaphore's mutex's code or the semaphore's is `away` from the outer mutex or at `holdsAway`: `hsleep`); every obligation keeps both. Done: `Base.stableM`, `Base.stableS`, `Base.relabel` with the six relabels (`mnap`, `munnap`, `maway`, `munaway`, `lmove` for `laway`/`lunaway`), `Base.hsleep`, and `fitsM`'s `kstep` as `Base.wstep` with the share clause after the step as a premise (it waits for the decision above; `FRw.Step.frame`, `FreeRes.extent` for the pin). Left in the base: the steps on a part, `fitsS`'s `kstep`, `utake`/`upost`, liveness. 2026-11-24 (rw-fixture-4): `fitsS`'s `kstep` is done as `Base.sstep`. The client's `kstep` (`U_semStep`'s `hcl`, `fitsS`'s `kstep`) now gets the rest after the step in the form the step fixes it, `FCond.StepRest` (CondProd.lean): the rest is unchanged, or it is one of the condition's two words' cells at the memory before next to a part that owns no byte of the word, and after the step the same with the cells at the memory after (no weaker than before: both call sites had exactly these facts and dropped them; with an arbitrary `rX'` the rwlock's invariant could not be carried, since a step of the condition's code has no lock invariant to read the rest from). `Base` gets `live` (the rest's owned bytes are live; `FLock.Inv.off_side`). `Base.sstep` is one assembler (`Base.ofStepRest`) fed by the four cases of `FSem`'s step (a move of the condition's code, a step on the own part, an enter, a hold), the rwlock's invariant carried by `FRw.Inv.stepRest` (`Inv.mstep`, `Inv.wordStep`, `Inv.dropCells`, `Inv.queue`; `cellsAt_inj`, `cellsAt_out` in LockPair.lean), the cells exact from the pin where the rest keeps them. Left in the base: the steps on a part, `utake`/`upost`, liveness (`holdLive`, `wlive`). 2026-11-24 (rw-fixture-5): `utake` and `upost` are done (`Base.utake`, `Base.upost`, from `Base.handover`: the holder of the semaphore's mutex changes its place at the rwlock and its part in the same memory; the rwlock's invariant by `Inv.take`/`Inv.post`; the resource is posted before or after, so no thread is a reader and the shares' clause is empty). The steps on a part need no theorem of their own: a tick is `tickM`/`tickL`, a native step on a part is a case of `sstep`. Left in the base: liveness (`holdLive` at both mutexes, `wlive`), for which the base gets the places of a reader at the outer mutex; then `Proofs/Sync/RwLockFixture.lean`. 2026-11-24 (rw-fixture-6): liveness, and the TENTH OBSTRUCTION (open, maintainer decision): `FRw.Step` does not say where the stepping thread is at the outer mutex, so the writer's liveness (`Fits.wlive`, `fitsM`'s `holdLive`) is false for every protocol. Failure scenario (every step is admitted by the contracts, every invariant holds in each state): (1) the writer `v` locks `M`; (2) `u` at `W.out` enters `M.lock`, `M.out -> spin` (`out` is an entry place of `FRw.prim`); (3) at `M.spin`, `u` takes a `Step` `out -> rd` (the reader's fast-path RMW; `Step` keeps `M.ph (G u)` and asks nothing of it); (4) `v` takes `out -> wi -> ww` (it sees the reader); (5) `FLock.Fits.stable` at `M` admits `u`'s `spin -> wait` at `rd` (a calm place: the slow reader's unlock runs there), and `u` sleeps at `M`'s futex; (6) `v` naps (`holdsAway`) and sleeps in the semaphore's wait with the count `0`. Both sleep: `wlive` and `holdLive` at `v` are false. In the code a fast-path reader is out of `M`'s code and a slow one holds `M`. Options: (B2, recommended) `Step` states the stepper's place at the outer mutex, `M.ph (G t) = .out or M.ph (G t) = .holds`, true of every op (the fast paths run out of `M`'s code; the slow paths and the writer's ops hold `M`), given by each op rule through `Fits.atWord`; the family of (B) of the ninth obstruction, and both clauses can land in one change of `Step`. (C) `FLock.Fits.stable` admits `spin`/`wait` steps only at the primitive's entry places: a change of every lock's contract for one client, and a thread awake at `wait` could still take the `Step`. (A) no contract change: not derivable, since `kstep` must keep the client's base over every `Step` and the `Step` of (3) is admitted whatever the base says. Meanwhile `Base.wstep` takes the clause as a premise (`hmt`), as `hsh`. Done with it: `Base` gets `rdm` (a thread at `rd` or `rp` is not at the outer mutex's `spin` or `wait`) and `mal` (a thread `away` from the outer mutex is not `away` or `holdsAway` at the semaphore's mutex), kept by every obligation (`stableM` takes `fitsM`'s entry premise; `maway` takes `L.ph g = .out`, which `Fits.ofProduct` gives); `Base.wlive` (with the count `0` the resource is not posted, so a reader is at `rd` or `rp`; asleep it would wait at the semaphore's mutex, whose waiter is live, or be the registered writer) and `Base.holdLiveM` (the holder sleeps at the semaphore's mutex or at the epoch as the registered writer: `FLock.Fits.liveC`, `FSem.Fits.live`, `wlive`), for a client whose outer mutex's nest is the semaphore's mutex and the epoch. `holdLive` at the semaphore's mutex is `FLock.holdLive_none` (no nest). DECIDED 2026-11-24 (maintainer): both clauses go into `FRw.Step`, (B) of the ninth obstruction and (B2) of the tenth. Done (rw-fixture-7): `Step` states `M.ph (G t) = .out or M.ph (G t) = .holds` and `forall q H, W.ph (G' t) = .rd q H -> W.ph (G t) = .rd q H or W.ph (G t) = .out`; `Fits.atWord` takes both from the op rule (`hmo`, `hrd`), and the rules at the word (`wp_giveW`, `wp_addW`, `wp_loadW`, `wp_casR`, `wp_subR`, `Fits.enterR`) take the thread's place at the outer mutex in place of `M.ph g != .gone` (`wp_decW`, `wp_addR` hold it); the `Io.RwLock` instance gives it at each call. `Base.wstep` has no `hmt`. Done (rw-fixture-8): `Shares.step`, the readers' shares over every `Step` (with a reader of the heap before it, `FLock.Inv.share_sum` and the free share `1 - sum q` before and after; with none, the first reader: the rest held the heap's bytes as cells by `R_fixed`, `FLock.Inv.share_zero_of_cell`, `share_of_cell`, the new `rest_zero_of_cell`, `own_outside`); `Base.wstep` has no premise beyond `fitsM`'s `kstep` facts. Both obstructions are closed. Done (rw-fixture-9): `FRw.Base.fits`, the protocol `FRw.Fits P (U L Base) (U M Base) okM okS` from `fitsM`, `fitsS` and `Fits.ofProduct` with every obligation discharged by the base's theorems, for every client that gives the invariant as the product at the base, where an ended or joining thread is, the laws of `okM`/`okS` (with `okS` out of the condition's busy code and at the semaphore's `out` or `wt`) and of the places, the nests (`M`'s: the semaphore's mutex and the epoch; `L`'s: none) and that the resource has no byte of the condition's words; axioms `propext`, `Classical.choice`, `Quot.sound`. Done (rw-fixture-10): the instance every client can take, `ZigLean/Sep/Full/RwLockGhost.lean` (as `FLock.prod` for one lock): the ghost value `FLG2 x RwX Xc`, `RwProd.M`/`L` (`FLock.prodA`/`prodB`), `RwProd.C`, `RwProd.S`, `RwProd.W` for a reader/writer lock at byte `o` of block `b` in `Io.RwLock`'s layout over any resource `R` (`R_plain`, `R_fixed`), and `RwProd.fits`: `FRw.Fits` from `Base.fits` with the laws of the places, of `ok` and of the nests by `rfl`. A client gives only the invariant as the product at the base, where an ended or joining thread is, and that `R` has no byte of the condition's words; so the premises of `Base.fits` are met together. Done (rw-fixture-11): the base carries the program's own facts, so a program proves no step lemma of its own (`SemCounter`, `MutexCounter`, `Handoff` and `Iogroup` each prove theirs: `UM.lstep`, `UM_stepIn`, `UM_own_native`, …). `ZigLean/Sep/Full/Client.lean`: `FClient X` (the threads' fact `T` over the client parts and the thread table, the read-shared region `Rg` and its bytes `Io` in the rest) and `FClient.Holds`, kept by a step that keeps the thread table, lowers no clock and whose new accesses touch the rest only at the primitive's bytes (`Holds.keep`; `Holds.fstep` for an `FStepIn`, `Holds.lstep` for a lock's step, `Holds.read` for a read's record). `FRw.Base` takes `E : FClient X` and has the field `cl`; every obligation keeps it, with one client premise `hIo` (the read-shared bytes are none of `FRw.Lk`: the state word's, the condition's words' and the protected resource's). For it the word ops' footprint lemmas (`Word.record_fpAt`, `actualRun_fpAt`, `FCond.MStep.fp`, `FEvent.MStep.fp`) state the new entry's length. Done (rw-fixture-12): a read of the program's read-shared bytes, once for every program: `FRw.Base.read` (the base over the read's record), `Base.readU` (the two-lock product at the base over it) and `Base.wp_readIo` (the read under the reader/writer protocol, from `FLock.Fits.wp_readRest`); `FClient.pre` is the read-shared prefix of a shared object (the first `n` bytes of a block), with `pre_covers` for the read's `hcov`. Done (rw-fixture-13): the start of two locks from one thread's part, `FLock.Pair.start` (`A`'s invariant with `B`'s side in its rest, and `B` kept), over `FOwned.restCells` (a resource of the rest read as the memory's cells) and `FLock.make_word` (the word's invariant and the free resource's ownership at the start), which `FLock.Inv.make` now uses too. Done (rw-fixture-14): the start of a program with a reader/writer lock, once for every program: `FRw.Base.start` (the base at a fresh lock, `ZigLean/Sep/Full/RwLockStart.lean`, with `Word.Ok.init` for a word before its first atomic op and `FRw.Owns.of_allLe`), `FLock.Pair.start` with the protocol's own words entering the rest as the memory's cells (`cellsAt_or`), and `RwProd.start` (`ZigLean/Sep/Full/RwProdStart.lean`): the invariant from one thread's part that holds the lock's five words, the count, the protected resource and the program's own rest. Done (rw-fixture-15): the spawn, the end and the join, each once for every program: over the pair `FLock.Keeps.fork`, `Pair.U_fork`, `Pair.fork` (`LockProdThreads.lean`) and `Keeps.ghost`, `Keeps.join`, `Pair.inv_ghost`, `Pair.inv_join` (`LockProdEnds.lean`); over the rwlock's base `FRw.Base.fork`, `Base.forkInv`, `Base.forkProto` (`RwLockThreads.lean`) and `Base.ghost`, `Base.join`, `Base.inv_ghost`, `Base.inv_join`, `Base.wp_join` (`RwLockEnds.lean`). Their general helpers (`Conc.fork_mem_clocks`, `Word.Ok.forkLive`, `FLock.HB.fork`, `FSem.Inv.grow`/`keep`, `FClient.Holds.fork`/`relabel`/`join`, `FRw.Inv.grow`/`keepR`, `joinedB_join`, `FLock.Facts.ghost`/`join`) still sit in these four files and move to their families' files. Left: the program's end (the last thread takes the lock's bytes back), once for every program; then a program's protocol over it (`Proofs/Sync/RwLockFixture.lean`), then the three legacy RwLock clients; then `SemCounter`, `MutexCounter`, `Handoff` and `Iogroup` take `FClient` for their own copies.

Request: A thread that holds one lock while it runs another lock's code (a lock order, RwLockImpl's writer, hand-over-hand) needs both locks' invariants at once over one ghost value, with each lock's held resource placed in the other lock's rest, proved once for every pair of `FLock`s and every `MutexImpl`.

Deletion plan: Closes when the product invariant, the partTick and waitNest rules at FLock level, the generic two-mutex fixture (all landed by #736) and the RwLock product (item (5), `FRw.Fits` from the product) land; no workaround is in the tree.

<a id="row-second-pass-speculative-cost"></a>
### #second-pass-speculative-cost the arithmetic's second pass runs on the failed side goals of rules that do not apply

Status: **open**. Requester: coordinator (main red on alloc-translated since #699, PR #703).

Note: Cost only: the second pass adds facts, never a premise; a goal it fails on fails as before.

Progress: Since #699, `arithCore` normalizes the relevant facts again after every failed `omega` that is not a probe (`renormFacts`, then `atomCongr` and a second `omega`). The side goals of rules tried in turn (`mremapShrinkR` and its siblings, `ptrEqAddr_live`'s cases) fail by design, and each failure pays the pass. #702 caches the discharger's failures by fact set (ArenaSpec `free_ct`: 12M heartbeats a call to 0.35M); #703 makes a normalized fact state its simp result (`mpResult`): simp's proof stated the side before its last proof-less folds, so the second pass read `bs.size ≤ 18446744073709551616 - 4096` and folded it again (PageSpec `remap_spec`: 41 times, each rerunning `extraFacts` and a second `omega`). What remains is `renormFacts`' own `fsimp` of every relevant fact: PageThread `fthread_remap` 19.7M heartbeats over 25 failed goals, about 10% of its cost (180k-200k heartbeats before #699, 200k-220k with #703).

Request: Run the second pass only for a side goal the walk needs: a rule's premise that decides whether the rule applies runs it within a probe's budget (or not at all), the walk's own obligations in full.

Workaround sites: `tests/roadmap/alloc-translated/PageThread.lean`

Deletion plan: Delete `fthread_remap`'s `set_option maxHeartbeats 300000` when a failed rule premise no longer pays the second pass and `fthread_remap` elaborates within 180k heartbeats (a margin under the default 200k, which it reached before #699).

<a id="row-share-gather"></a>
### #share-gather gathering partial read shares of different owners into a whole share fails closed

Status: **open**. Requester: coordinator (F4 read shares, option R, PR #713).

Note: Fail closed, not a weakening: without the premise the rules reject the gathering step; every share-free resource discharges it by `Res.excl_eq_erase` (autoParam) or `NoGather.of_R`. Counterexample to dropping it: tests/roadmap/sep-full/ShareRaceCX.lean (`twoReaders`).

Progress: Option R (maintainer 2026-11-06): a thread owns its cells and whole shares (`Mem.Owns`: every access before its clock) and only reads its partial shares (`Mem.OwnsR`: every write before its clock); the free lock likewise (`LockWord.OwnsRes`). Where two partial shares held by different owners become one whole share, the byte turns exclusive and needs every read of it ordered before the gatherer, which no clock records. The rules fail closed there: `FOwned.join` and `FCapture.join_regain` (`hg`, discharged by an autoParam for share-free parts), `FLock.Inv.join` (`hgat`), and a lock acquire (`FLock.Inv.acq`, `Inv.take`: `FLock.NoGather`, from `NoGather.of_R` for a resource without partial shares). `FOwned.take` and `FOwned.move` take the gatherer's `Mem.OwnsRes` (with `Mem.OwnsRes.addOwns` when the clock owns the taken bytes). Lost: joining two reader threads to recover a whole share, and a mutex-protected partial share whose complement the acquirer holds. RwLock does not need it: its readers return their shares through the state word's RMWs, whose release/acquire orders their reads.

Request: An explicit `Mem.Owns` premise at the gathering join (or acquire) in place of the no-gather premise, which the client discharges once every holder's reads are ordered before the gatherer (for a join: each reader thread's reads happen before its end, which the join acquires; for a lock: the protocol's release/acquire chain).

Workaround sites: `ZigLean/Sep/Full/ThreadOwned.lean`, `ZigLean/Sep/Full/ThreadSpawn.lean`, `ZigLean/Sep/Full/Lock.lean`

Deletion plan: Replace the no-gather premises `hg`/`hgat`/`NoGather` of `FOwned.join`, `FCapture.join_regain`, `FLock.Inv.join`, `FLock.Inv.acq` and `FLock.Inv.take` by the `Mem.Owns` premise of the gathered bytes (`Mem.OwnsRes.addOwns` shape), and delete `FLock.NoGather`.

<a id="row-fsym-abstract-shape"></a>
### #fsym-abstract-shape fsym walks over an abstract code shape (continuations as hypotheses)

Status: **open**. Requester: B3 lane (Io.RwLock as RwLockImpl, PR #734).

Note: Not a weakening: the shapes' statements are the contracts' (`MutexImpl`, `RwLockImpl`); only the proof style is transitional.

Progress: Open. `IoMutexCode` and `IoRwLockCode` state a std module's code once for every program as a shape: the program's functions with unfolding equations over a normal form, the generated matches on the code's own exits as continuations of which only their values at the taken exits are known (hypotheses such as `kW lmid = pure lret`), and the callee contracts (`MutexImpl`, `SemImpl`) as fields. `fsym` walks only code it can unfold: it cannot step through a continuation by its local equation, so the walks of these shapes are rule-by-rule term proofs (`WP.bind` with the contracts' rules). Two kernel hazards shape `IoRwLockCode.body_wp`'s term walk: the checked add `Zig.add false state 2^32` of an open `state` unfolds its overflow test unary on the literal whenever it is reduced, so `bodyOf` takes the add as a parameter `addR` (`body_eq` instantiates it) and the walk generalizes it; and `simp only [StateT.run_bind, StateT.run_get, pure_bind]` over the body containing the weak CAS leaves its `rfl` steps to the kernel, which times out (bisected 2026-11-09), so the walk rewrites with `rw` only. Observation (C14 lane, 2026-12-04): `fsym` does walk a shape whose continuations are fields of the code structure rather than existentially bound: in `IoHandoffCode` (Proofs/Handoff/IoCode.lean) the generated matches `k`, `fin` and `pfin` are fields with field equations (`k_stop`, `fin_ret`, `pfin_ret`), and `producer_wp` and `main_wp` are plain `fsym` walks of the normal form with those equations among the rule terms (`fsym [..., K.k_stop, tailOf, K.fin_ret]`), with no `WP.bind`/`WP.mono` junction step. The equations of an `obtain`ed `k` are local hypotheses about a free variable; a field's equation has the constant head `IoHandoffCode.k`.

Request: Let `fsym` walk a code shape whose functions are given by unfolding equations (`lock_eq`, `body_eq`) and whose continuations are hypotheses with equations at their exits: rewrite the entry by the shape's equation, step through the normal form with the registered rules (the callee fields' contract rules, the protocol's op rules), and close a continuation step by its local equation, as it closes a generated `match` today.

Workaround sites: `ZigLean/Sep/Full/IoMutex.lean`, `ZigLean/Sep/Full/IoRwLock.lean`, `ZigLean/Sep/Full/IoCond.lean`, `ZigLean/Sep/Full/IoSem.lean`

Deletion plan: Replace the term walks of `IoMutexCode` (`body_wp`, `lock_wp`, `unlock_wp`), `IoRwLockCode` (`wp_frame`, `lock_wp`, `unlock_wp`, `body_wp`, `lockShared_wp`, `unlockShared_wp`), `IoCondCode` (`entry_wp`, the entry of `signal` and `broadcast`; `core_wp`, `wait_wp_unmetered`; the wait's loop bodies `inner_body` and `outer_body`, hand walks before this structure too, as `loop56_body`/`loop23_body` of Proofs/Sync/Cond.lean) and the continuation junctions of `IoSemCode` (`wait_wp`, `post_wp`: the `WP.bind`/`WP.mono` steps at `k` and `fin`) by `fsym` walks with the same statements, and delete the hand steps; with them goes `bodyOf`'s `addR` parameter once the walk's steps are proof steps that do not reduce the checked add against an open term (`kernel-proj-ctor`).

<a id="row-s6-futex-hand-rows"></a>
### #s6-futex-hand-rows Audit S6 finding 4: the hand rows of std's futex interface still in use, each with its deletion step

Status: **open**. Requester: maintainer decision 2026-11-24 (soundness-2026-10-14 §S6 finding 4; lane claude/s6-futex).

Note: Kernel-checked counterexample of the hand wake: tests/roadmap/architecture-audit/soundness-1014/futex-wake/WakeCount.lean (`hand_wakes_more`, `hand_leaves_one`).

Progress: Approved end state: (D) `Thread.Futex` (0.14.1, 0.15.2) translated down to the OS rows; (E) `Io.futexWait*`/`futexWake` (0.16.0, 0.17.1) a contract that `Io.Threaded`'s translated code proves; (F) `os_unfair_lock` an OS row (OSL-01). Rejected: proving the hand rows a refinement of the OS rows. DONE: D1, the OS wake rows are bound (`os.linux.futex_3arg`, `os.linux.futex_wake` for 0.14.1, `extern:__ulock_wake`; OSF-02), and the OS wake rules (`FLock.wp_osWake`, `FEvent.wp_osWake`, `FCond.wp_osWakeEp`) state the woken count within the request, which the translated `LinuxImpl.wake` needs (its result is not an errno); `__ulock_wake`'s code after a wake of nobody is `-ENOENT` or `0` (`Darwin.wakeCode`, an oracle stop before the wake: xnu returns `0` while the key's `ull` lives; review finding, soundness-2026-10-14 §S6 finding 4), so the macOS clients take `FLock.wp_pick` before `wp_osWake`. DONE: D2, the row `Thread.Futex.wake` and `ThreadFn.threadFutexWake` are deleted; `Proofs/Threadsync` walks the translated `Thread.Futex.wake` (`Proofs/Threadsync/Futex.lean`: Linux `futex_3arg`, macOS the `__ulock_wake` loop) in `Thread.Mutex.unlock` (Linux), `Condition.signal`/`broadcast` and `ResetEvent.set`. OPEN: D3 (`Thread.Futex.wait`), F, E. D2 OBSTRUCTION AND DECISION (maintainer, 2026-11-24, option (a)): the translated macOS `DarwinImpl.wake` is a loop (it repeats on `EINTR`), so it ticks, and `ResetEvent.set` reaches it. (1) `EventImpl.set_wp` stated no caller part (`ZigLean/Sep/Full/LockRules.lean` §Caller parts), so the contract gets `set_pre`/`set_post` with `set_unmetered_pre` like `wait` and `CondImpl.signal`, and every implementation and client (`Proofs/Handoff/Ops.lean`, `Proofs/Threadsync/WaitGroup/Task.lean`) is re-proved. (2) WaitGroup's last `finish` sets the event at the lock place `gone` (decision 2026-11-03, row l11-waitgroup-rwlock-impl), where the tick rule (`FLock.Fits.wp_tick_exact`, over `Inv.wp_liftPartLive`) had no thread facts (`Inv.ht` needs a place that is not `gone`). Approved with (a), as the coordinator reads the option: `FLock.PartTick` inside the `Fits` contract admits the ticking thread when it is not `gone` OR exists and was not joined (`L.ph (G t) ≠ .gone ∨ (t < m.threads.size ∧ joinedB m t = false)`), which strengthens the `kstep` obligation of every protocol (`U` is kept over the tick of a gone thread that was not joined). DONE for this part: the widened `PartTick`, `FLock.Inv.ht_or`, the rules `Inv.wp_liftPartUnjoined`, `Fits.wp_tick_exactUnjoined` and `Fits.wp_tick_unmetered_exactUnjoined` (existence and not joined as premises; `wp_liftPartLive`/`wp_tick_exact` are their instances at a place that is not `gone`), `FLock.Pair.TickKeeps` with the same admission, and every `kstep`: Iogroup, MutexCounter, SnapshotCache, Handoff, Mailbox, SemCounter, `FSem.Inv.partTick`, `Pair.U_partTick` and the rwlock's `Base.tickM`/`tickL` did not use the place (the last two take the thread's existence from `Inv.ht_or`); WaitGroup's `tickStable` used it for the new accesses of a native step and now uses that a tick records none (`U_own` takes `not gone, or the footprint stays`). No protocol's `U` changed. A hand row cannot stay for macOS only: `stdModel?` has no target, and the filter of `examples/threadsync` is shared. The gone setter's tick needs that it was not joined, which neither `P.inv` nor the scheduler gives (`Thread.detach` marks a running thread joined): maintainer decision 2026-11-25, option (ii'): `EventImpl.set_wp_resource` takes it as an explicit hypothesis for a `gone` setter (`L.ph g = .gone → ∀ G₁ m₁ q, G₁ t = E.set g q → P.inv G₁ m₁ → joinedB m₁ t = false`, premise THR-12); WaitGroup discharges it from its `Shape` (task 1 is joined only at `j1`, after its end); rejected: widening `PartTick` to every gone thread.

Request: No engine feature for D3, F, E. For D2 (decided, see progress): the tick rule for a thread at the lock place `gone` that still owns its part (`Fits.wp_tick_exactUnjoined`; existence comes from the scheduler's resumption, `WP.sync`) and the `set` caller part in `EventImpl`. This row is also the deletion plan of the transitional items: the Lean definitions `Zig.threadFutexWakeC` with the row `Thread.Futex.wake` (until D2; then used only by the STD-06 model `Zig.osUnfairUnlockC` and by the legacy `ZigLean/Conc/LockRules.lean`), `Zig.threadFutexWaitC` with the row `Thread.Futex.wait` (until D3), `Zig.osUnfair*C` with the rows `Thread.Mutex.DarwinImpl.*` (STD-06, until F), and `Zig.futexWaitC`/`futexWaitCancelableC`/`futexWakeC` with the rows `Io.futex*` (STD-05, until E).

Workaround sites: `ZigLean/Conc/Call.lean`, `Air2Lean/StdModels.lean`

Deletion plan: D2: delete the row `Thread.Futex.wake` and `ThreadFn.threadFutexWake` once `Proofs/Threadsync` (Linux, aarch64-linux and macOS translations) walks the translated `Thread.Futex.wake` over `futex_3arg`/`__ulock_wake` (needs the decision above for macOS). D3: delete the row `Thread.Futex.wait`, `ThreadFn.threadFutexWait`, `Zig.threadFutexWaitC`, `threadFutexWaitCOf` and `wp_waitD`'s use of it once `Proofs/Threadsync` and the big-endian 0.15.2 concurrency fixture walk the translated `Thread.Futex.wait` over `futex_4arg`/`__ulock_wait2` (the OS wait rows then need a byte order for the big-endian targets, or those targets reject the call). F: delete the rows `Thread.Mutex.DarwinImpl.*`, `Zig.osUnfair*C`, `Zig.threadFutexWakeC`, `wp_casD`/`wp_waitD`/`wp_xchgRel` and premise STD-06 once `os_unfair_lock_lock`/`unlock`/`trylock` are OS rows under OSL-01 and `Proofs/Threadsync/ThreadMutex.lean` (macOS half) is proved against them. E: delete the rows `Io.futexWait`/`Io.futexWaitUncancelable`/`Io.futexWake`, `Zig.futexWaitC`/`futexWaitCancelableC`/`futexWakeC`, the rules over them and premise STD-05 once the `Io` futex slots are a contract (docs/interfaces.md) that the translated `Io.Threaded` proves over OSF-01/02 and OSG-01 and every client is proved against it. Then close this row.

<a id="row-io-future-contract"></a>
### #io-future-contract No generic contract for the future slots of `std.Io` (`async`, `await`, `cancel`, `checkCancel`); futures rest on the STD-09 hand model

Status: **open**. Requester: C08 lane c08-futures (2026-12-17).

Progress: Open. Today `Io.async`, `Future(T).await`/`.cancel` and `Io.checkCancel` are the hand model STD-09 (`ZigLean/Conc/Future.lean`), proved through `futureProto`'s `Proto.WP` rules (`ZigLean/Conc/FutureLemmas.lean`). C08's remaining items R2 (a `Future.cancel` request reaches only `Io.checkCancel`), R3 (only the spawner may consume a future) and R4 (no Io operations) stay rejected until this contract exists: extending the hand model was rejected (coordinator 2026-12-17, option B).

Request: A future contract in the form of the other concurrent contracts (`MutexImpl`, `CondImpl`: a `*Impl` structure of `Proto.WP` rules for every protocol that fits the future's resources), not `FnSpec`: `CTriple.Run` fails closed at a spawn or a join (`SyncOp.Solo`, `ZigLean/Sep/Full/Seq.lean`), so `async`/`await` have no `CTriple`. Clients of the futures fixture are then proved against the contract only; `Io.Threaded`'s translated `async`/`await`/`cancel`/`checkCancel` prove it once the translated thread model exists (STD-02, STD-08, B11 of docs/thread-io-translation.md).

Workaround sites: `ZigLean/Conc/Future.lean`, `ZigLean/Conc/FutureLemmas.lean`, `Air2Lean/StdModels.lean`

Deletion plan: When `Io.Threaded`'s translated future slots prove the contract: delete the STD-09 rows, `Zig.asyncWithPolicyC`/`asyncC`/`awaitC`/`cancelC`/`checkCancelC`, `Ty.future`, the hand-model instance of the contract, THR-11 and STD-09 (docs/std-models.md, Retiring the hand models); then lift R2/R3 (`checkFutureCancelation`, `join_foreign_illegal` for futures).

<a id="row-returns-within-adequacy"></a>
### #returns-within-adequacy Proto.returnsWithin concludes ReturnsWithin directly

Status: **open**. Requester: legacy-flip lane (maintainer decision 2026-11-25: ReturnsWithin, EventuallyReturns, EventuallyReturnsUnder are `target` outcome vocabulary of Sched.run, proved through Proto.WP + Proto.returnsWithin).

Note: Design: handoffs/claude-legacy-design.md sections 2-4. Lane returns-within (#829) refuted the original two lemmas; handoffs/claude-returns-within.md.

Progress: OPEN, BLOCKED on a maintainer decision. `Proto.returnsWithin` (ZigLean/Conc/Returns.lean) has no client and its conclusion is written out (`∀ o fuel, cr (G0 0) ≤ fuel → ∃ r, run = some r ∧ (ok ∧ QM ∨ r = .error .stackOverflow)`), so it does not conclude `ReturnsWithin`; the only producers of the Conc/Total predicates are the hand `countdown` proofs and the idle loop's direct scheduler proof. The two library lemmas this row first asked for are FALSE, kernel-checked in #829 (Returns.lean): (a) `returnsWithin_sharp_false`: `cr (G0 0) - 1` turns are not enough, since a thread with `c` credits needs depth `c` (the segment after its last stop runs at depth at least one, and a `ConcM` may depend on the depth: `cxShallow` under the strict `cxProto` meets every hypothesis and has no result with `cr - 1` turns); (b) `returnsWithin_noStack_false`: `m0.NoStack` does not exclude `.stackOverflow`, since `alloc` throws it when the address space has no room (`Mem.allocOk`, STK-01) without any stack budget, and `Safe`'s error leaf admits it in every mode. So `returnsWithin` keeps its statement, and `countdown_total`/`countdown_within` (ZigLean/Conc/Total.lean) keep their direct scheduler proofs.

Request: `Proto.returnsWithin` concludes `ReturnsWithin` (ZigLean/Conc/Total.lean) directly, with no new judgment or tactic. Needs a maintainer decision on one of: (1) a refinement of `Safe`'s error leaf or of STK-01 that lets a program without stack allocation exclude `.stackOverflow` (e.g. the address-space room as an explicit premise of the run; `ReturnsWithin` itself is not weakened to admit `.stackOverflow`); and (2) for the bound, either `ReturnsWithin (cr (G0 0))` (the bound `returnsWithin` proves today) or a depth premise on the program (its depth is spent only by its stops, as `countdown`'s is). Then re-prove `countdown` through a Proto with `cost := some cr` and `strict := true`, or delete it as a toy. `EventuallyReturnsUnder` needs C13 phases 1-3 (SCH-01 WeakFair), not this row.

Deletion plan: Not a workaround: the hand `countdown_total`/`countdown_within` proofs in ZigLean/Conc/Total.lean are replaced by the Proto route once the decision above is taken and `returnsWithin` concludes `ReturnsWithin`.

<a id="row-timed-budget-concm"></a>
### #timed-budget-concm TimedBudget *_sound theorems are over the opt-in TimedSched interpreter

Status: **open**. Requester: legacy-flip lane (maintainer decision 2026-11-25; design file note on TimedBudget).

Note: Belongs to C04/C13; recorded so the interpreter is not mistaken for end-state.

Progress: Open. The `*_sound` theorems of ZigLean/Conc/TimedBudget.lean (`pausedLoop_sound`, `loop_sound`, `within_sound`, `solveWithin_sound`, `pausedWithin_sound`) are statements over the opt-in `TimedSched` interpreter (`Program`, no translator adapter, `resume_sound` as its invariant rule), which none of FTriple, FTotalTriple or CTriple covers. Their postconditions `SolverPost`/`BudgetPost` are plain predicates on a solver `Verdict` and are not judgments.

Request: Move the deadline futex wait into `ConcM` as a `SyncOp` and prove it through `Proto.WP` under a clock-progress premise (C04/C13 scope); `SolverPost`/`BudgetPost` survive the move unchanged.

Deletion plan: When the deadline wait is a `SyncOp` of `ConcM` the `TimedSched` interpreter and its `resume_sound` rule are deleted and the `*_sound` theorems are restated over `ConcM`.

<a id="row-device-read-rules"></a>
### #device-read-rules full-state rules for volatile device accesses and the device trace

Status: **closed**. Requester: device-proofs lane (fix-forward of tests/roadmap/volatile-effects/check-device.sh, 2026-11-24).

Note: Not a weakening: the run equations fix the whole final memory (trace, tick count, everything else unchanged), which is stronger than a triple with a frame; only the proof style is outside the framework. The restated triples say less than the run equations in two respects, kernel-checked in tests/roadmap/sep-auto/SepAuto/DeviceRunCX.lean (`not_exact`: the final memory's other fields are not fixed; `not_every_memory`: a memory that is not `Mem.FSeq` is not covered); the run equations stay beside the triples (PR #877). What the triples give about a run, for every `Mem.FSeq` memory that holds a resource without a device fragment (`FTotalTriple.run_dev_val`, `run_dev_steps`): the returned value, the final device state and the exact step count (`elapsed_run`, `statusTwice_run`, `clearStatus_run`, `sendThenStatus_run`, `putc_run`, `putc_eventually_run`); `elapsed_start` and `putc_steps` are the runs from program start.

Historical note: DONE claude/device-read (2026-11-26), on the device ghost component of PR #839 (`devOwn`): `ZigLean/Sep/Full/Device.lean` states `FTotalTriple.vload`/`vstore`/`vasm`/`vasmEffect`/`ptrProjectDevice` (`@[fsym]`, instances of the one step rule `FTotalTriple.devStep`) for every declared device and device state, with the oracle's answer as the read rules' premise; `devOwn` is an `fsym` atom; `ZigLean/Sep/Full/Init.lean` has the start memory with a device state (`initRes_holds_dev`, `FTotalTriple.run_init_dev`). The L13 clients now have `_total` triples walked by `fsym`, including `putc_trace_total` with exactly `vs.length + 1` credits. All six mutants must break both the exact and compositional proofs (check-device.sh). Library regression for every device: tests/roadmap/sep-auto/SepAuto/Device.lean. What the walk still needs from the statement's shape is row `trace-eq-up-to-arith`. Before: Open. The full-state logic has no rule for `Zig.vload`, `Zig.vstore`, `Zig.vasm`, `Zig.vasmEffect` or `Zig.ptrProjectDevice` and no assertion about `Mem.dev` (oracle, asm oracle, trace): `ZigLean/Sep/Full` does not mention them, so `fsym` cannot walk the generated UART driver or the rdtsc client. The L13 device proofs are therefore run equations over the whole memory (`(putc uart c).run m = pure ((), …)`) closed by `simp` with `zig_unfold`. Since the step ticks (f0f5ece09, 2026-11-03) the polling loop's body starts with `Zig.tick`; the run equations state the count in the final memory (`ticked m (vs.length + 1)`: one step per poll) instead of paying it with the framework's credits. The statements before that commit claimed an unchanged tick count and were false (red on main until 2026-11-24).

Request: `@[fsym]` rules for the device operations and an assertion for the device state: a trace resource (the events so far, with the oracle's answer to the next read as the rule's premise, DEV-01) so that `vload`/`vasm` append one read/asm event with the oracle's answer, `vstore`/`vasmEffect` append one write/asm event, and `ptrProjectDevice` forms an offset inside the declared window; total (`FTotalTriple`), with the loop's steps paid by `credits`/`unmetered` as for every other loop.

Deletion plan: Retain the exact run equations alongside the new total triples (PR #877). Retire the direct run proofs and their local `after`/`ticked` helpers only when a reusable proof recovers the same whole-memory equalities for every memory, with both mutant checks preserved.

<a id="row-trace-eq-up-to-arith"></a>
### #trace-eq-up-to-arith a ghost list equal up to arithmetic in its items, and hypotheses matched through reducible heads

Status: **open**. Requester: device-read lane (2026-11-26).

Note: Smallest goals: tests/roadmap/sep-auto/SepAuto/Device.lean (`trace_shape`: the form that walks today; the two examples after it, "Open (1)" and "Open (2)", are the two other forms as expected failures).

Progress: Open. Two matches that `fsym` does not make, both met at the device trace (`devOwn { D with trace := … }`) after a store of a widened byte (`Zig.intCast` gives an opaque word `x` with the fact `x.toNat = c.toNat`). (1) `proveEqGoal` (Auto.lean) proves a `List` equation by `simp only [fsym_arith]` alone and then by congruence on the terms as written: the state's `D.trace ++ [.write a 32 x.toNat] ++ [e]` against a postcondition's `D.trace ++ [.write a 32 c.toNat, e]` fails (the normal form needs `x.toNat = c.toNat`, and the two sides have different shapes), so the return is left as `EUpd (devOwn …) (devOwn …)`. It is proved when the postcondition is written in the state's shape (`D.trace ++ [.write a 32 c.toNat] ++ [e]`: congruence item by item, the number by the solver). (2) `congrEq` (`assumptionEq`: a rule's premise closed by a hypothesis equal up to arithmetic) compares the heads as written: a hypothesis `D.oracle (D.trace ++ [wr c]) a 32 = some v` with a reducible abbreviation `wr c := .write a 32 c.toNat` does not close the premise `D.oracle (D.trace ++ [.write a 32 x.toNat]) a 32 = some ?v` (`wr` against `DevEvent.write`); it does with the event written out.

Request: In `proveEqGoal`, a `List` equation that `simp only [fsym_arith]` does not close: bring both sides to the normal form of lists and compare them item by item up to arithmetic (the existing congruence, on the normalized sides). In `congrEq` and `proveEqGoal`, unfold reducible heads (`whnfR`) before comparing the heads of two applications.

Workaround sites: `tests/roadmap/volatile-effects/DeviceEffects/Proofs.lean`

Deletion plan: `sendThenStatus_trace_total` states its trace as `D.trace ++ [.write DATA 32 c.toNat] ++ [rd v]` and its oracle hypothesis with the write event written out. Once both parts land: state the trace as `D.trace ++ [wr c, rd v]` with an abbreviation `wr` beside `rd`, in the hypothesis too; the proof stays `fsym`.

<a id="row-contract-stack-room"></a>
### #contract-stack-room a declared stack need in an interface contract, for both modes

Status: **open**. Requester: queue-adt lane (P04/P06, ZigLean/Sep/Full/Queue.lean, 2026-11-25).

Progress: Open. `QueueImpl`'s specifications hold no stack resource and not the plain mode, so an implementation whose operation pushes a stack block is not an instance. A function that needs `k` bytes is stated at every depth of one thread under a budget (`∀ D, D + k ≤ S → FTotalTriple (cur t ⋆ sp t S D ⋆ P) …`) or in the plain mode (`⋆ plain`), and no assertion holds in both: `sp` does not exist where `noStack` is held and `plain` cannot be made under a budget. A contract that fixed one mode would have its clients proved for that mode only.

Request: A room assertion of the library that both modes provide (a budget's `sp` and the plain mode), with the push rules of `fsym` over it, so that a contract (`QueueImpl`, `SeqImpl`, the allocator and sync contracts) declares its operations' stack need once and a client is proved for both modes.

<a id="row-queue-length-fact-loop"></a>
### #queue-length-fact-loop a length fact over a representation's list makes the arithmetic simp loop

Status: **closed**. Requester: queue-adt lane (tests/roadmap/queue-adt/QueueAdt/Ring.lean, observed 2026-11-24 at f75425bf1).

Historical note: Reproduced the recursive rewrite during the pointer equality fallback for an array store. The simplifier skips cyclic local rewrites while arithmetic retains the equations. `QueueAdt.Ring` builds with an explicit length fact and no local `length_window` attribute. `SepAuto.Unify` exercises direct cycles, indirect cycles and a terminating chain.

Request: Facts whose two sides normalize into each other (a variable and a term that rewrites to it under a side condition) are oriented or dropped instead of looping, so that a representation may state its length as a fact.

<a id="row-upd-precondition-user-def"></a>
### #upd-precondition-user-def an update whose precondition names a user value definition is not planned

Status: **closed**. Requester: queue-adt lane (tests/roadmap/queue-adt/QueueAdt/Ring.lean, observed 2026-11-24 at f75425bf1).

Historical note: The ring invariant and both update rules use the same reducible ringHeader. The existing matcher accepts the generated structure against this definition in the push and pop proofs.

Request: The planner unfolds a reducible value definition (or matches up to `whnfR` of the value) in an update's precondition atom.

<a id="row-arith-word-ne-cons-length"></a>
### #arith-word-ne-cons-length the walk's arithmetic leaves update premises that need a word disequality fact or a cons length

Status: **closed**. Requester: queue-adt lane (tests/roadmap/queue-adt/QueueAdt/Shift.lean, 2026-11-25).

Historical note: Done 2026-12-17 (lane fsym-engine7). Reduced: not the normal form. The facts after the walk are in the solver's normal form (`¬len.toNat = cap.toNat`, `xs.length + 1 = len.toNat`, `(1#64).toNat` as `1`; `fsym_arith` closes the residuals after the walk). The cause was the order of the update's hypotheses: `tryUpd` solves them in order (`solveSides`), and `pushed_upd`'s `hn : len.toNat < cap.toNat` and `hn'` come before `hj : j = len.toNat`, the only one that fixes `len` (no atom of the precondition names it); `popped_upd`'s `hz' : z < items.length` comes before `hz : z = 0`. Each was tried while it had the unknown, failed, and was left, though the later hypothesis then fixed it. Fix: `solveSides` (ZigLean/Sep/Full/Auto.lean) tries a failed hypothesis again (by the arithmetic, not an instance) once the later ones have fixed all its unknowns. Regression SepAuto.Updates `ret_later_fixed` (an update whose first hypothesis names a variable only its second fixes) and a rejected one whose fixed hypothesis is false. History: After `fsym [pushed_upd v]` on `Shift_push`, the update's count premises (`len.toNat < cap.toNat`, `len'.toNat = len.toNat + 1` with `len' = len + 1#64`) stay open although the branch fact `¬len = cap` and the representation's `len.toNat ≤ cap.toNat` decide them; after `fsym [pop_loop_exact, popped_upd]` on `Shift_pop` with `xs := x :: xs`, the front cell's bound `0 < items.length` stays open over the facts `(x :: xs).length = len.toNat` and `len.toNat ≤ cap.toNat = items.length`. Both close by `bv_omega` (after `List.length_cons` for the second), so the arithmetic's one normal form (`x.toNat`, then `omega`) does not reach a word disequality fact, the `(1#64).toNat` literal of an increment, or a cons length in a fact. Ring.lean's update premises of the same shape close inside the walk (its branch facts are orderings, not disequalities).

Request: fsym's arithmetic brings a word disequality fact (`¬a = b`, `a ≠ b` over `BitVec w`) and a list-constructor length (`(x :: xs).length`) in facts to the `toNat` normal form before `omega`, so the side goals close in the walk.

Deletion plan: Done: the two `all_goals … bv_omega` lines (and their comments) after the walks in `Shift.push_spec` and `Shift.pop_spec` are deleted; the statements are unchanged.

<a id="row-arith-rem-divisor-bound"></a>
### #arith-rem-divisor-bound the arithmetic has no bound for a remainder by a divisor that is not a literal

Status: **closed**. Requester: p03-loops (P03 gap list, 2026-12-08): the gcd recursion of Proofs/Recursion/Proofs.lean.

Historical note: Done 2026-12-17 (lane fsym-engine7): `extraFacts` (ZigLean/Sep/Full/Auto.lean) adds, for every remainder `x % y` of natural numbers in the facts and the target whose divisor is neither a literal (which `omega` reads) nor a symbolic power of two (handled before), `x % y ≤ x` (`Nat.mod_le`) and, where `omega` shows `0 < y` from the facts (a cached probe), `x % y < y` (`Nat.mod_lt`). Regressions SepAuto.Arith `rem_lt_divisor` and a rejected bound for a divisor that may be zero. History: `rem_step` (AutoRules.lean) states `r.toNat = a.toNat % b.toNat` under `b ≠ 0`, and so do the new `mod_step` (IntSteps.lean); `omega` reads `%` only by a literal, and the solver adds bounds only for remainders by `2 ^ x`. Smallest goal (SepAuto/LedgerOpen.lean): `(hy : ¬y = 0#32) (hr : r.toNat = x.toNat % y.toNat) ⊢ r.toNat < y.toNat` by fsym_arith fails. In the walk: gcd's smaller-call rank `(a.snd, r).snd.toNat < a.snd.toNat` is left.

Request: For every term `x % y` of the facts and the target whose divisor `y` is not a literal and that the facts show nonzero, the solver adds `x % y < y` (and `x % y ≤ x`), as it does for `2 ^ x`; or the unsigned remainder rules state the bound in their postcondition. Either is an engine change (AutoArith/AutoRules, owned by the fsym lane).

Deletion plan: Done: `gcd_rank_step` and its arm of the dispatch in `gcd_pair_total` (Proofs/Recursion/Proofs.lean) are deleted, the rank goal closes in the walk; the LedgerOpen example is the theorem SepAuto.Arith `rem_lt_divisor`.

<a id="row-chain-equation-conclusion"></a>
### #chain-equation-conclusion fsym leaves a per-item equation goal that a supplied lemma with an equation conclusion closes

Status: **closed**. Requester: p03-recursion (P03 item 4a, 2026-12-17): the gcd and factorial groups of Proofs/Recursion/Proofs.lean.

Historical note: After the walk, `fsym` tries supplied lemmas on residual equations without unknowns. It accepts a match only when every premise is proved. `Proofs.Recursion.Proofs` builds without the factorial and GCD dispatches. `SepAuto.Arith` checks both a successful step and a missing premise.

Request: `fsym [l₁, …]` (or the walk's leftover pass) closes a leftover goal `lhs = rhs` by a supplied lemma whose conclusion is an equation that unifies with it. Its hypotheses are discharged as for an inequality conclusion (assumption, fsym_arith). The goal is closed only when every hypothesis is discharged, and an equation lemma is never used as a rewrite of other goals. Then `fsym [fact_value_step, fact_zero]` and `fsym [gcd_zero, gcd_value_step]` close the goals above without a dispatch.

<a id="row-arith-literal-tonat-hyp"></a>
### #arith-literal-tonat-hyp a hypothesis with an unnormalized literal `(k#w).toNat` blocks a supplied lemma whose premise has `k`

Status: **closed**. Requester: p03-recursion (P03 item 4b, 2026-12-17): the factorial group of Proofs/Recursion/Proofs.lean.

Historical note: The final pass reuses bounded premise solving, including arithmetic normalization. The factorial overflow case builds with `fsym [fact_mul_bound, fact_value_step]`. The independent 8-bit test in `SepAuto.Arith` checks literal normalization and rejects a missing bound.

Request: When fsym chains a supplied lemma, a premise that a hypothesis matches up to `BitVec.toNat` of a literal (`(k#w).toNat = k` for `k < 2^w`) or another fsym_arith normalization is discharged: either the walk normalizes literal `toNat` in the hypotheses it introduces, or premise discharge tries fsym_arith (omega over the facts) before it gives up. Then `fsym [fact_mul_bound]` closes the goal above.

<a id="row-fba-0171-wrapper-stack"></a>
### #fba-0171-wrapper-stack std.mem.Allocator wrapper contracts with stack room for Zig 0.17.1's result slots

Status: **closed**. Requester: fba-0171 lane (2026-11-25).

Historical note: DONE claude/fba-0171-flip (2026-11-25, after ledger 21a): the retained AllocFba/Gen.lean is the 0.17.1 translation (scripts/gen-integrity.py), and tests/roadmap/alloc-fba/check.sh builds and audits the whole library over it and again over the 0.16.0 translation in its check tree. Before: open, a statement decision. Zig 0.17.1's `mem.Allocator.alloc`, `reallocAdvanced`, `allocSentinel` (24 bytes) and `create` (16 bytes) keep their error-union result in a stack slot (`Zig.allocStack`); 0.16.0's return it as a value. tests/roadmap/alloc-fba/AllocFba/Wrappers.lean states the wrapper contracts as `FTotalTriple`s with no stack resource, which do not hold for the 0.17.1 translation (the push may throw `.stackOverflow`: `FTriple.allocStack` is partial, the total rule `FTotalTriple.allocStack_sp` needs `cur t ⋆ sp t S D` with room), and `Client.client_spec`'s room `D + stackCharge 24 8 ≤ S` covers the client's frame but not a wrapper's slot behind it. Build of the library over the 0.17.1 translation (p0, 2026-11-25): only AllocFba.Wrappers fails (alloc_spec, create_spec, dupe_spec, allocSentinel_spec, reallocAdvanced_spec, realloc_spec; free_spec, freeSentinel_spec, destroy_spec fail at ledger 21a). Options: (a) one statement for every version with the stack room as an owned resource (`cur t ⋆ sp t S D ⋆ ⟪D + need ≤ S⟫` in the precondition, `sp t S D` back), true for 0.16.0 too but a stronger precondition than its current statement; (b) the stack need per translation (`when_defined`, as `Proofs/Lists/Append.lean`'s `hdrVal`), which keeps 0.16.0's statement but still needs the `sp` token in it; (c) partial-correctness wrapper contracts in the plain mode (as `Interfaces/SentinelSpec.lean`), a weakening: rejected. Decided 2026-11-25 (maintainer): option (a). Done (lane wrapper-stack): every wrapper contract that may push a slot owns `cur t ⋆ sp t S D ⋆ ⟪D + need ≤ S⟫` and gives `cur t ⋆ sp t S D` back, total, one text for both versions; `need` is one constant per wrapper (`stackCharge 24 8`, `create`: `stackCharge 16 8`), the largest slot any supported version pushes (0.16.0 pushes none and frames the token); `Client.client_spec`'s room grew to `D + stackCharge 24 8 + stackCharge 24 8 ≤ S` (its frame and a wrapper's slot behind it), `client_start`'s budget likewise. Over 0.17.1 (p0 check tree, 2026-11-25): alloc_spec, alignedAlloc_spec, create_spec, dupe_spec, allocSentinel_spec build; reallocAdvanced_spec and realloc_spec now pass the slot and stop, like free_spec, freeSentinel_spec, destroy_spec, at ledger 21a (`enumOf (mem_Alignment.ofInt? (val false x))`, `fromByteUnits`' intCast). Remaining, after 21a: flip the retained translation to 0.17.1 and check the whole library over 0.16.0 in check.sh's tree, then close this row.

Request: Decide how the generated std.mem.Allocator wrapper contracts state stack room, so that one Wrappers.lean/Client.lean text holds over the 0.16.0 and 0.17.1 translations.

Deletion plan: The wrapper contracts are restated (2026-11-25); once ledger 21a is closed: the retained AllocFba/Gen.lean becomes the 0.17.1 translation, and check.sh builds and audits the whole library over the 0.16.0 translation in its check tree instead of only Full/Creation/CreationDomain/Eval over 0.17.1's.

<a id="row-conc-call-total"></a>
### #conc-call-total no total judgment and no fsym walk for a call of a concurrent function (PageAllocator.alloc, M01)

Status: **open**. Requester: m01-page-total lane (2026-11-26; needs a maintainer decision on the framework).

Progress: Open, BLOCKED on a framework decision. M01's `total correctness of alloc` is the statement `FTotalTriple (ainv.own ⋆ ainv.fee φ) (vt.alloc c len k ra) (ainv.allocPost len.toNat k φ)` with `vt.alloc c len k ra = Sched.soloRun 16 (heap_PageAllocator_alloc c len ⟨BitVec.ofNat 6 k⟩ ra)` (tests/roadmap/alloc-translated/PageAlloc.lean; its partial half is `alloc_spec`, from `alloc_ct : CTriple …` by `CTriple.toSolo`). Three things are missing. (1) A judgment: `CTriple` is partial correctness by definition (`CTriple.Run … (.leaf none) = True`, ZigLean/Sep/Full/Conc.lean), so a `CTriple` proof gives no `FReturns`; the framework has no total judgment for a `ConcM` call. (2) A walk: on the `FTotalTriple` goal above `fsym` stops at once with `fsym: no rule for the command Sched.soloRun 16 (heap_PageAllocator_alloc c len { bits := BitVec.ofNat 6 k } ra)` (the same after `unfold heap_PageAllocator_alloc`; neo, 2026-11-26, at f25e43f09), and no library equation can turn the reading into a `MemM` program that the sequential backend walks: in `soloRun n (x >>= f)` the rest `f` runs at the depth at which the run of `x` ended (`Sched.soloTree_bind`: `∃ b k, … soloTree (G b k)`), which is not a function of `n` for an arbitrary `ConcM`. (3) Two rules: `FTTriple.atomicLoadUnorderedEnc` and `FTTriple.cmpxchgPtr` (ZigLean/Sep/Full/AtomicPtr.lean) are partial (`FTTriple.of_step` leaves a run without a result unconstrained); they have no `FTTotalTriple` form. `alloc`'s path has no loop, no recursion and no stack slot (`Zig.allocStack` occurs only in page.zig's wrappers), so the statement needs no extra resource; at depth 16 the reading passes its two picks.

Request: A total reading of a `ConcM` call that `fsym` walks. Options for the maintainer: (a) a total stop-wise run (`CTriple.Run` with `False` at `leaf none`, the depth a resource: `∀ n, d ≤ n → …`), `CTriple.toSolo` giving `FTotalTriple` at a depth `≥ d`, and the `CTriple` backend counting picks; this is a new judgment or a second mode of `CTriple`; (b) a depth-returning reading `soloRunD n x : MemM (α × Nat)` with the exact equations `soloRunD n (x >>= f) = soloRunD n x >>= fun p => soloRunD p.2 (f p.1)`, `soloRunD n (liftMem c) = (·, n) <$> c`, `soloRunD (n + 1) (sync (.pick _)) = pure (0, n)`, and an `fsym` normalization that pushes it through the generated `CM` code (matches, `StateT.run`) with the depth as a fact: no new judgment, but an engine feature in Auto*.lean; (c) leave `alloc` partial and record it. With (a) or (b): the total forms of the two atomic rules in AtomicPtr.lean (their `none` case: `locIdx`, `unorderedPrep` and the decode return).

Deletion plan: No workaround in the tree: `PageAlloc.fallocSpec` and `PageAllocMacos.fallocSpec` stay `FAllocSpec FLogic.partial`. After the decision: `alloc_spec` becomes an `FTotalTriple` and both `fallocSpec`s `FAllocSpec FLogic.total`, with the invariant unchanged.

<a id="row-page-alloc-large-align"></a>
### #page-alloc-large-align PageAllocator.alloc for alignments above a page: the walk does not pass map's tail and prefix munmap for a symbolic 2 ^ k

Status: **open**. Requester: m01-page-total lane (2026-11-26).

Progress: Open. `PageAlloc.ainv.fits` requires `k ≤ 12` (`PageAllocMacos.ainv`: `k ≤ 14`) since `alloc` moved to the invariant and `fsym` (772d762a6, 2026-10-12); the hand-walked legacy proof for every alignment (8e1dbfec5: `alignPointer_gen`, `munmap_drop`, `munmap_rest`) went with it, while docs/alloc-page.md, docs/allocator-model.md and the M01 register kept saying `every alignment` until this row. Reproduced on neo, 2026-11-26 (18a733306): `alloc_ct`'s statement with `PageSpec.inv PageAlloc.own` (the unrestricted `fits n k := n + 2 ^ k + P ≤ 2 ^ 64`, hypothesis `k < 64`), `unfold heap_PageAllocator_alloc; fsym`: with the default 200000 heartbeats `fsym: heartbeat limit in the rule @FTTotalTriple.ptrProject_elem_of on the command ConcM.liftMem (ptrProject (a.ptr.elem 1 x) fun x => x.elem 1 (x' &&& ~~~4095#64))` (the pointer to the pages above the granted ones, `result_ptr[aligned_len..remaining_len]`); with 3000000 heartbeats the walk passes it and stops with `fsym: heartbeat limit in the rule FTotalTriple.munmapTailR` on that tail's `munmap` (1002 s). The same on aarch64-macos (`FTTotalTriple.ptrProject_of`, `~~~16383#64`). In these branches the mapping's length is `alignUp len P + (2 ^ k - P)` and the aligned address is `alignUp A (2 ^ k)`, terms in a symbolic `2 ^ k` that the arithmetic solver (omega after normalization) does not decide. The walk stops at its first failure, so the branch with a nonzero drop (`munmap(slice[0..drop_len])`) is not observed; its rule `FTotalTriple.munmapPrefix'` (ZigLean/Sep/Full/Mmap.lean) is not an `@[fsym]` rule and is stated over `bytesAt`: only the tail has a region form (`munmapTailR`).

Request: (1) A region-form step rule for the prefix `munmap` (`FTotalTriple.munmapPrefixR`, as `munmapTailR`: the unmapped first pages' region and the extent in, the extent with the live start moved out), `@[fsym]`, with its thread provider. (2) The side conditions of `ptrProject`, `munmapTailR` and the prefix rule for offsets that are multiples of a symbolic power of two: either arithmetic lemmas for `alignUp _ (2 ^ k)` with `P ∣ 2 ^ k` in `fsym_arith`, or a contract of the translated `mem.alignPointer` that states its result as `p.add d` with `d < 2 ^ k`, `(A + p.off + d) % 2 ^ k = 0` and `d % P = 0` as facts the solver can use linearly.

Workaround sites: `tests/roadmap/alloc-translated/PageAlloc.lean`, `tests/roadmap/alloc-translated/PageAllocMacos.lean`

Deletion plan: Drop `∧ k ≤ 12` / `∧ k ≤ 14` from `PageAlloc.ainv.fits` and `PageAllocMacos.ainv.fits` (then `ainv = PageSpec.inv own`), and the `.1` projections of `hfit` in both `fallocSpec`s and in `PageThread.cAllocSpec`.

<a id="row-typed-cell-other-elem"></a>
### #typed-cell-other-elem a store or load at another element type under a typed cell (`*u32` as `*[4]u8`; L04 payload view)

Status: **open**. Requester: fsym-engine lane for L04 (2026-12-04; report only, nothing built).

Progress: Open, reproduced 2026-12-04 on main 042987de8 with PR #921 (cc13d7450), each `fsym: no rule for the command`: (1) `Zig.store 1 q (y : BitVec 8)` under `up (pts q 4 (x : BitVec 32))`; (2) `Zig.load (BitVec 8) 1 (q.add 1)` under the same cell; (3) `Zig.load (BitVec 32) 1 q` under `up (pts q 1 (v : Vector (BitVec 8) 4))`; (4) `Zig.load (BitVec 8) 1 (errPayloadPtr (BitVec 32) q)` under `up (pts q 4 (Except.ok x))`; (5) `Zig.store 1 q y` under `up (regionIn q A S K 4 bs)` with `bs.size = 4`. Cause of 1-3: the step rules exist (`FTotalTriple.encField_load`, `_store`, `_load0`, `_store0`, Typed.lean, over `EncField T U o get set`), but their side goal `EncField T U o ?get ?set` is proved only by `encFieldOf?` (Auto.lean), which answers for a generated struct and `Slice` (`structFields?`: `fields of T: not a struct's decoding`), and the library has no `EncField` of a scalar's representation. Cause of 4: an owned union is one atom `up (pts q a (Except.ok x))`; the rules at its payload pointer are for the payload's own type (Try.lean), and the views that make a part of a `pts` a `pts` of its own (`splitFor`, `splitView?`, `joinView?` in `viewAtoms`) are `StructLayout` only: `viewAtoms` skips a state atom of the wanted head `pts` unless `splitFor` holds. Cause of 5: `regionStore0` and `regionLoadWritten0` (Region.lean) are deliberately not `@[fsym]`: as default rules they carve a region at a store through a formed pointer where `regionStoreAdd` updates in place. 2026-12-17 (lane l04-payload, on batch AE 2d07a6cbf): the library half of B2 exists, `errPayload_split` and `errPayload_join` (ZigLean/Sep/Full/TryPayload.lean, kernel-checked, for every payload type with any `Enc`, every union alignment `a` and payload alignment `a'` dividing `a` and the payload offset): `up (pts q a (.ok x))` is `up (pts (errPayloadPtr α q) a' x) ⋆ up (errOkRest α q a)`, and a payload cell holding any `y` with that rest is `up (pts q a (.ok y))` again (labels from the memory). They are not `@[fsym_view]`: the attribute takes a one-atom `X` (the join has two), and `viewAtoms` skips a state `pts` atom for a wanted `pts` atom unless `splitFor` (a struct's layout), so neither would be tried. The compiler-exported L04 functions `payloadBytes32` (`*u32` as `*[4]u8`) and `payloadHalves64` (`*u64` as `*[2]u32`) of tests/roadmap/try-pointers/lifetimes/try_payloads.zig (all four versions) are checked by kernel-evaluated native values on concrete memories only (`payloadBytes32_native`, `payloadHalves64_native` and the `_error` cases, TryLifetimes/V*/Payloads.lean, with two mutants), until A, B1 and B2 land. Like the rules of Try.lean, both are for the default 16-bit error code (`errPayloadPtr`, `errUnionOffsets`); a union under another `--error-limit` (`errPayloadPtrW`, ErrWidth.lean) has no such rule yet.

Request: A. Library rule family (no new rule shape, no engine change): the representation fields of the encodings, each an `EncField` proved once for the family. (a) Integers, little-endian (every supported target): `EncField (BitVec (8 * n)) (BitVec (8 * m)) o (fun x => x.extractLsb' (8 * o) (8 * m)) (fun x w => <x with those bits replaced by w>)` for `o + m ≤ n`. (b) Arrays: `EncField (Vector α n) α (i * Enc.size α) (·[i]) (·.set i)` for `i < n`, and with (a) through `EncField.comp` the views `EncField (BitVec (8 * n)) (Vector (BitVec 8) n) 0 …` and `EncField (Vector (BitVec 8) n) (BitVec (8 * m)) o …`. (c) Floats through their bits (ReprCast.lean). Fail closed, no instance: pointers, optional pointers and slices as bytes (their bytes carry provenance), and a `set` into a type that not every byte pattern decodes to (`bool`, an enum, an error code): `EncField` bundles `get_dec` and `set_dec`, so a read-only view (a `bool` cell read as `u8`) needs `EncField` split into its two halves (each field rule uses one half; the statements keep their strength). B. Engine features: (1) `encFieldOf?` must find a library-proved `EncField` of a type that is not a struct, with `o` given and `get`/`set` as outputs. Without a new registry this is `EncField` as a class with `get`/`set` as `outParam`s found by instance synthesis, or `EncField` as a side-goal kind of the existing `@[fsym_provider]` table (not checked whether its lookup admits a kind without `of_within`); which of the two is an engine design question for the maintainer. (2) Payload views: the split and join of `viewAtoms` generalized from `StructLayout` (`structLayoutOf?`) to the layout of an error union and an optional of a known constructor, so that a wanted `up (pts (errPayloadPtr α q) a' x)` splits `up (pts q a (Except.ok x))` into the payload's cell and the rest, and a return's wanted union joins them (L04: `expose the payload of an owned union as a cell of its own`); `errPayloadPtr α q` must be read as `q.add k` there (`ptrAt`). The rules exist for the error union (`errPayload_split`/`errPayload_join`, TryPayload.lean: the split's side goals `a' ∣ a` and `a' ∣ (errUnionOffsets …).2` are decided on numbers, the wanted cell's alignment fixes `a'`, else `Enc.align α`); the engine part is to call them from `splitFor`/`splitView?` and `joinView?` (an optional needs the same pair of rules first). Design alternative to weigh with B1 (review of PR1114): one generalization of `StructLayout` to the values of a known constructor with a constrained piece (the error code `0`) would make `errPayload_split`/`_join` instances of `StructLayout.split`/`join` and give the optional for free, instead of a per-container branch next to the struct one; and the rest atom `errOkRest` should then be related to `errOkSlot` (Try.lean), so a union reached by `errSetOk` can be split too; that generalization absorbs `unionPart` and the hand-written byte bookkeeping of `errPayload_split`/`_join`, and a width variant (`errPayloadPtrW`) would not repeat them. With A, an access at another element type under the payload then walks by the field rules. (3) A store or load at a region's own start pointer: `regionStore0`/`regionLoadWritten0` as `@[fsym]` rules need the rule choice to prefer the rule whose precondition atom the state holds as stated over one that carves (how the walk orders the candidate rules today was not traced for this row).

Deletion plan: No workaround in the tree: L04's register entry lists `the fsym walk of a payload accessed at another element type` under Remaining. When closed: fixtures for `*u32` as `*[4]u8` under an owned union in tests/roadmap/sep-auto; in the L04 lifetimes fixture, `payloadBytes32`/`payloadHalves64` get `_owned` triples next to their kernel-checked native values (Payloads.lean, README "What is not covered"), and that line of assurance/register/L04.md goes.

<a id="row-struct-rest-copies"></a>
### #struct-rest-copies Per-client copies of the struct-on-the-stack rest plumbing

Status: **open**. Requester: C14 lane c14-gate2 (2026-12-08, PR 2b of the two-waiter broadcast client).

Progress: Open. `ZigLean/Sep/Full/StructRest.lean` states the plumbing once: `StructLo` (size, alignment, `io` prefix, the futex words in the protocol's rest), `IoR`, `IoRest`, `Rest`, `BlkOk`, `Rest.split`, `Rest.step`, `Rest.congr`, `blk_of`, `cells_same` and `BlkOk.lstep`, for every layout and every lock in block 0, and the reads of `io` and the field pointers (`io_rest`, `io_cov`, `proj`) with `LockWord.before_atomics`. `FCond.Inv.out_upd` (`ZigLean/Sep/Full/CondInv.lean`) states once a client's relabel out of the condition's code: the clients' `cinv_out` wrappers are deleted and their call sites apply it (lane c14-structlo2). `Proofs/Gate` (`gatePair`) is the first client. The struct's start is stated once too (`StructLo.off_add`, `clk_fork`, `split_at`, and `word_init` for a word of every width); `Proofs/Gate/Start.lean` uses them. A sum's cells (`rsum_heap_ne_l`/`rsum_heap_ne_r`, `ZigLean/Sep/Full/ThreadOwned.lean`) and the invariant at a thread's stop (`FLock.Fits.inv_cur`, `ZigLean/Sep/Full/LockRules.lean`) are stated once and every client's copy is deleted. Lane c14-structlo: `Proofs/Handoff` (`Layout.st`), `Proofs/MutexCounter` (`Layout.st`, no words in the rest: its rest is `st.IoRest`) and `Proofs/SemCounter` (`st`) are instances now and their copies are deleted; the read of `io` is one rule (`FLock.Fits.wp_readIo`, with `Rest.ioPart` and `IoRest.io_rest`), a client's family of words one predicate (`StructLo.Words`), the alignment step one lemma (`StructLo.mod_of_dvd`). Lane c14-structlo2: `Proofs/Sync/Mailbox` and `Proofs/Sync/SnapshotCache.lean` are instances with no `io` prefix (`io := 0`; one library lemma for every such struct, `StructLo.IoRest.of_bext`: the extent alone is `io`'s part); the mailbox's padding (bytes 20 .. 24, its former `PadRest`) is `main`'s part, as every other client's padding, so `StructLo` needs no padding range; their copies (`PadRest`, `Rest`, `BlkOk`, `res_eq`, `Rest.*`, `blk_ofG`, `blk_of`, `heap_blk`, `cell_eq`, `cells_same`, `BlkOk.lstep`, `BlkOk.of_block`, `rest_box`, `frame_rest`, `frame_word`, `two_box`, `two_apart`, `two_word`, `word_init`, `split_at`, `clk_fork`, `cPtr`) are deleted. Remaining copies: WaitGroup (`Proofs/Threadsync/WaitGroup/*`, lane threadsync-cases2).

Request: Each client protocol of a struct in block 0 with sync words in the protocol's rest uses `StructLo` and drops its copies of these definitions and lemmas (and of `res_eq`, now `Res.eq_of`).

Workaround sites: `Proofs/Threadsync/WaitGroup/Protocol.lean`, `Proofs/Threadsync/WaitGroup/Start.lean`, `Proofs/Threadsync/WaitGroup/Main.lean`

Deletion plan: Migrate each site to `StructLo` (its layout gives `st : StructLo`, as `Gate.Layout.st`), one client per PR; the row closes when no site keeps its own `IoRest`, `Rest`, `BlkOk`, `blk_of`, `cells_same`, `res_eq`, `word_init`, `split_at`, `clk_fork` or `le_nil`.

<a id="row-structlo-blkok-start"></a>
### #structlo-blkok-start fsym cannot show `StructLo.BlkOk` from `main`'s allocation before the protocol starts

Status: **open**. Requester: C14 lanes c14-structlo / c14-structlo2 (2026-12-17, PR #1125 and its Mailbox follow-up).

Progress: Open. Observed in `Proofs/Sync/Mutex.lean` (`main_spec`) and `Proofs/SemCounter/Code.lean` (`Counted.main_wp`): their `fsym` hint lists keep `Mem.Freeable.of_clocksLe` with the definitions `StructLo.BlkOk` and the layout `st` (`Layout.st`) unfolded, where Handoff (`Proofs/Handoff/ThreadCode.lean`, `Proofs/Threadsync/Handoff.lean`), the mailbox and the snapshot cache use `StructLo.BlkOk.freeable` and `StructLo.BlkOk.of_blocks`. Experiment (Sync.Mutex at 7bb6e7f3a with the hints `StructLo.BlkOk.freeable, StructLo.BlkOk.of_blocks, joinedAll_of_threads` in place of `Mem.Freeable.of_clocksLe, joinedAll_of_threads, StructLo.BlkOk, Layout.st`): the free is not the obstruction. The first unsolved goal is `⊢ lo.st.BlkOk m'`, the premise of `StructLo.proj (S := lo.st)` at `main`'s field projection (`ptrProject sPtr (·.add 16)`, the store of the mutex) right after `allocStack 24 8` and the store of `io`, before `inv_start`: there is no protocol invariant yet, only `FOwned (upd (fun _ => rnil) 0 r') rnil m'`, `((up (bytesAt sPtr A 24 .stack bs) ⋆ bext 0 24 .stack) ⋆ plain) r'`, `A % 8 = 0` and `FStepIn hF m₀ m'`. With `StructLo.BlkOk` unfolded fsym closes the existential from the allocation's facts; folded, no rule concludes `S.BlkOk m` from an owned extent.

Request: One library rule for every `StructLo`: `S.BlkOk m` from `FOwned own rest m` with `(… ⋆ bext 0 S.size .stack) (own t)` (the same reading as `FOwned.bytesOf`), registered for fsym; then the two clients drop the unfolding hints and use `StructLo.BlkOk.freeable` as the others.

Workaround sites: `Proofs/Sync/Mutex.lean`, `Proofs/SemCounter/Code.lean`

Deletion plan: Add the rule (fsym-engine lane or the next StructLo lane), replace the hints `Mem.Freeable.of_clocksLe, StructLo.BlkOk, Layout.st`/`st` in the two sites by `StructLo.BlkOk.freeable`, `StructLo.BlkOk.of_blocks`, and close the row.

<a id="row-prim-step-live"></a>
### #prim-step-live A primitive's code step does not say that the stepping thread is live

Status: **closed**. Requester: C14 lane c14-gate4 (2026-12-08, PR 2b of the two-waiter broadcast client, #1028); lane prim-step-live (2026-12-08).

Historical note: DONE for the condition (claude/prim-step-live, #1036; coordinator decision on #1036, option (A)): `FCond.prim`'s `Move` states `C.ph g = .out → L.ph g ≠ .gone`, a step of the condition's code from `out` is by a thread that is not gone from the lock, so with the lock's word invariant before it (`LockWord.WInv.live`) it exists and was not joined: `FCond.prim_step_unjoined` (every step of `C.prim L` by a thread at `out`, code or own part) and `FCond.prim_step_not_joined` (a joined thread at `out` takes none), the facts `gatePair` keeps between its two joins. The rules discharge it from their premises: from `out` the lock place is `out` or `holds` (`enterSl`); every other rule steps from a place inside the code (`en`, `ld`, `reg`, `sl`, `inc`, `wk`). The unconditional `L.ph g ≠ .gone` was not taken: the registered waiter's rules (`wp_loadEp`, `afterReadS`, `afterConsume`, `wp_osWaitEp`) take no lock place, and `FCond.Inv` states none for `reg` (only `crit` -> `holds`, `sig` -> `out ∨ holds`), so they would need a new premise or an `Inv` field that `Inv.other`/`Inv.lstep` (client lemmas) would have to carry. No contract or public rule gained a premise; the internal step lemmas `FLock.Fits.backC` and `FLock.Fits.afterReadC` (all callers in Cond.lean) take the fact. Remaining, sound and recorded, not taken: the event (`FEvent.prim`) still admits a code step of a joined thread at lock place `gone` (an over-approximation: it makes `U` harder to keep, it admits no behaviour). Options for it if a client needs it: (B) the generic conjunct `joinedB m t = false` on `FPrim.ofWords`'s code step with THR-12's fact as a new premise of `FEvent.wp_peek`, `wp_xchgAs`, `wp_xchg`, `wp_wake`, `wp_osWake`, `FLock.Fits.doneSet`; (C) a model fact that a finished thread takes no step (a framework change). History: blocks `gatePair`'s second join and its read of `n` (C14 item 2). `main` reads `n` after both joins without the mutex, so at the second join it takes the mutex's free resource (`FLock.Inv.take`), whose premise is that every thread's clock is below `main`'s; for the first joined waiter `clocks[u] <= clocks[0]` must stay in the rest `U` between the two joins. The code step of `FPrim.ofWords` (`ZigLean/Sep/Full/WordRules.lean`) does not say that the stepping thread is live: for the condition, `CPh.Next .out .out` with `FCond.MStep.op` (a load of the state, the fast path of `signal`/`broadcast`) is admitted for the joined waiter 1 (lock place `gone`, as `LockWord.WInv.live` forces for a joined thread), raises `clocks[1]`, and `U` cannot be kept. The proposed fix (coordinator decision on #1028: `t < m.threads.size ∧ joinedB m t = false` on the code-step alternative, no public rule gaining a premise) is blocked (lane prim-step-live, main bb39f9143): `t < m.threads.size` comes from the walk (`FLock.wp_wordLoad` etc. pick `t` with `ht`; `MStep.op` has `t < m.clocks.size`), but `joinedB m t = false` at lock place `gone` comes from no premise of the event's rules that take a gone setter's code step: `FEvent.wp_peek`, `FEvent.wp_xchgAs`, `FEvent.wp_xchg`, `FEvent.wp_wake`, `FEvent.wp_osWake`, `FLock.Fits.doneSet` (and the internal `afterPeek`, `afterXchg`, `afterWake` under them) take `hgo : L.ph g = .out ∨ L.ph g = .gone` and reach `Fits.backOut`/`Fits.back`/`kstep` without a join fact. It is not derivable: `Thread.detach` marks a running thread `joined` (`ZigLean/Mem/Thread.lean`, `detach`), so a detached setter gone from the lock is running, `joinedB` true, and its `set` is a real step; `FLock.Fits.doneSet`'s conclusion (a ghost step `out -> sd` with `MStep.same`) is then not implied for a `U` that is stable only under live threads' code steps. THR-12 (`FEvent.GoneUnjoined`) supplies the fact only to `EventImpl.set_wp_resource` and the implementation proofs under it (`ZigLean/Sep/Full/ThreadEvent.lean`: macOS `DarwinWakeCode.tickSw`, `DarwinWakeCode.swWake_wp`, Linux `LinuxWakeCode.swWake_wp`; `ThreadEventCode.fset_wp`, `Proofs/Threadsync/EventCode.lean`), not to the library rules. The condition's rules never admit lock place `gone` (signal/broadcast take `out ∨ holds`), so there `FLock.Inv.ht` discharges both facts.

Request: A primitive's code step states that the stepping thread is live, as `PartTick` and the own-part step do. Done for the condition (option (A)); the event's form (B) or (C) only on a client's need, each a maintainer decision.

Deletion plan: Closed for the condition by #1036. `Proofs/Gate` (#1028) keeps the joined waiters' clocks in `U` with `FCond.prim_step_unjoined`.

<a id="row-p09-closed-form-entry"></a>
### #p09-closed-form-entry a loop invariant with an atom in closed form (`arr p (arrMove a x₀ d x)`) is not planned at the loop's entry, nor its list equation at a return

Status: **closed**. Requester: P09 lane p09-move (S2e item moves, client `Shift_pop.loop22` of tests/roadmap/queue-adt; observed 2026-12-08 on branch claude/p09-invgen, PR #990).

Historical note: Open. Library (ZigLean/Sep/Full/ArrMove.lean: `arrMove`, `arrMove_self`, `arrMove_step`, `arrMove_set_eq`, `arrMove_upd`, `arrMove_exit_upd`) and generator (header struct read off the AIR sidecar's canonical types, slice field as `arr`, index-check guards, the move recognizer) are built; two real attempts stop in the engine. (1) Direct atom: invariant `up (pts p0 8 h0) ⋆ up (arr h0.items.ptr (arrMove a0 s0.i.toNat 1 s.i.toNat)) ⋆ …` with facts `1 ≤ s0.i`, `s0.i ≤ s.i`, `s.i ≤ h0.len`, `h0.len ≤ h0.items.len`, `a0.length = h0.items.len.toNat`. The step and exit walk close with `fsym [arrMove_upd, arrMove_exit_upd]` (residuals none), but the client's walk (`pop_spec`) stops: `Shift_pop.loop22.credits.inv has no plan in the state at the loop's entry`, state `up (arr (buf.elem 2 0#64) items) ⋆ up (pts q 8 { items := { ptr := buf, len := cap }, len := x✝ }) ⋆ credits (xs.length + 1)`, loop `StateT.run (loop (Shift_pop.loop22 q) Shift_pop.again22) { i := 1#64 }`. The wanted atom `arr ?h0.items.ptr (arrMove ?a0 1 1 1)` needs `?a0 := items` through `arrMove_self : arrMove w x₀ d x₀ = w` (an unknown under a defined function in an atom argument) and `buf.elem 2 0#64` read as `buf`. An `@[fsym_view]` `arr p w → arr p (arrMove w x₀ d x₀)` never fires: `viewAtoms` skips a state atom with the wanted atom's head (Auto.lean, same-head views). (2) Existential form `∃ ws, ⟪ws = arrMove a0 s0.i.toNat 1 s.i.toNat⟫ ⋆ up (arr h0.items.ptr ws)` (so that `ws := items` at entry): the step's return leaves `(arrMove a0 s0.i.toNat 1 s.i.toNat).set j (arrMove a0 s0.i.toNat 1 s.i.toNat)[s.i.toNat] = arrMove a0 s0.i.toNat 1 x.toNat` under `j + 1 = s.i.toNat`, `x.toNat = s.i.toNat + 1` and the invariant's facts, although `arrMove_set_eq` (exactly this equation, with those hypotheses) is passed as `fsym [..]`: a return's pure facts go through `closeEntail`/`solveSides`, which do not use the caller's lemmas (no `wpChain` step in the trace). Done 2026-12-17 (lanes fsym-engine5/6), by (1), the direct atom: the planner's `matchArgs` (ZigLean/Sep/Full/Auto.lean) reads a pattern argument that is a closed form with unknowns (a non-constructor constant application, not a number; `closedFormNorm?`) in its `fsym_arith` normal form, at a new metavariable depth (simp assigns no unknown, and a normal form with an unknown of its own is not taken), so `arrMove ?a 1 1 1` is `?a` by `arrMove_self` (now `@[fsym_arith]`) and `?a := w`; `proveEq` proves the match in the same normal form and the kernel checks it. `buf.elem 2 0#64` against `buf` needed nothing new. (2) and request (b) are not needed for the direct form. The generator reads an index check lifted on its own (`Zig.callM (Zig.checkIndex len i) >>= fun _ => …`, Air2Lean/InvGen.lean `exec`) as the guard it is, so `Shift_pop.loop22` gets its invariant. Regression tests/roadmap/sep-auto/SepAuto/LoopMove.lean (`entry_return`, `shift_spec` over a registered closed-form invariant, a rejected `arrMove ?a 1 1 2`).

Request: Either of: (a) P09-E5's update registry tried at a loop's entry too, with entry equations of a closed form (`arrMove_self`) registered by the head of the atom argument, so that `arr p w` plans `arr ?p (arrMove ?a c d c)` by `?a := w`; or same-head `@[fsym_view]`s in `viewAtoms` (a view whose conclusion has the state atom's head, tried after the direct match fails). (b) Caller and registered equations used by `solveSides` for a return's pure facts, as `wpChain` uses them for side goals. Plus, not checked: whether the planner identifies `p.elem sz 0` with `p`.

Deletion plan: Done: tests/roadmap/queue-adt/QueueAdt/Inv.lean is a `scripts/invgen.py` target that queue-adt/check.sh reproduces; Shift.lean's `popInv`, `popPost`, `pop_step`, `pop_loop_exact`, `moved_upd`, `moved_exit_upd` and Moved.lean's `moved` lemmas are deleted; `pop_spec` is `fsym [popped_upd, arrMove_upd, arrMove_exit_upd]` with its statement unchanged; the seeded mutants shift-pop-no-move and shift-pop-steps-short run against the generated invariant.

<a id="row-p09-prefix-compare-test"></a>
### #p09-prefix-compare-test the prefix comparison's test (`memcmp`: `@as(c_int, a[i]) -% @as(c_int, b[i]) != 0`) stays a raw `subWrap … != 0#32` over two widened items in the walk, so no prefix rewrite meets it

Status: **open**. Requester: P09 lane p09-search (prefix family, second instance; client compiler_rt `memcmp` of lane x01-libc, Zig 0.17.1 x86_64-linux; observed 2026-12-17 on branch claude/p09-search).

Progress: Open. The first instance (sentinel search, `std.mem.findSentinel` at u8/u16/u32) walks with library rules only (ZigLean/Sep/Full/Prefix.lean). Probe of `memcmp`'s loop (`i < n`, loads `p0.elem 1 i`, `p1.elem 1 i`, `intCast false true 32`, `subWrap`, `!= 0#32` → `ret`) under a hand-shaped invariant `s.i ≤ p2 ∧ p2 ≤ as.length ∧ p2 ≤ bs.length ∧ s.i ≤ prefixLen (fun k x => bs[k]? = some x) as ⋆ up (arr p0 as) ⋆ up (arr p1 bs)`: the loads and widenings walk, and both residuals keep the test raw. Side exit: hypotheses `x✝².toNat = (BitVec.ofInt 32 (val false as[s.i.toNat])).toNat`, `x.toNat = (BitVec.ofInt 32 (val false bs[s.i.toNat])).toNat`, `hc : (subWrap x✝² x != 0#32) = true`, goal the exit post over `s.i.toNat = prefixLen … as`. Repeat: `hc : ¬(subWrap x✝⁴ x✝² != 0#32) = true`, `x.toNat = s.i.toNat + (1#64).toNat`, goal `x.toNat ≤ prefixLen (fun k x => bs[k]? = some x) as`. Neither the `(a.toNat : Int) - b.toNat ≠ 0` form nor `as[k] = bs[k]` appears, so a pair rewrite on `as[k] = bs[k]` cannot fire. Nothing is worked around: the generator does not recognize the comparison yet.

Request: Arithmetic normal forms for the general operations, not for memcmp: (1) `subWrap a b = 0#w` ↔ `a = b` (a wrapping difference is zero exactly at equality; any width), reached from `(subWrap a b != 0#w) = true`; (2) the toNat of an unsigned value widened to a signed word, `(BitVec.ofInt m (val false v)).toNat = v.toNat` for `v : BitVec n`, `n < m` (the reader's `intCast false true`); (3) with (1) and (2), two words whose toNat equal the toNats of `as[k]` and `bs[k]` are equal iff `as[k] = bs[k]`, then the pair rewrite `as[k] = bs[k]` ↔ `k = prefixLen (fun k x => bs[k]? = some x) as` under `k ≤ prefixLen …` (Prefix.lean, as the scalar one). (1) and (2) are `@[fsym_arith]` library rules; (3)'s first step needs the solver to equate the two `BitVec` items from equal toNats (`BitVec.eq_of_toNat_eq`) inside a hypothesis, which may be an engine feature.

Deletion plan: When closed: the generator reads the comparison (two loads at one index, a counter test, a side exit on their difference) as the prefix family's pair instance, `tests/roadmap/loop-tactics/search` gets a `std.mem.eql`/`memcmp` client with mutants, and lane x01-libc's compiler_rt `memcmp` proof uses the generated invariant.

<a id="row-sched-turn-copy"></a>
### #sched-turn-copy `Sched.next`/`Sched.start` (ZigLean/Conc/Fair.lean) copy the turn body of `Sched.go` and the prelude of `Sched.runTrace`

Status: **closed**. Requester: C13 lane c13-fair (2026-12-08, PR #1024).

Historical note: `Sched.nextWith` implements the turn for `go` and `next`. `Sched.startWith` implements the prelude for `runTrace` and `start`. The two fairness lemmas retain their public statements and prove the correspondence between the continuations.

Request: Define `Sched.go` as `next` repeated and `Sched.runTrace` through `start` in `ZigLean/Conc/Sched.lean` (same results by `rfl`), so the turn is written once.

<a id="row-unify-binder-ill-typed"></a>
### #unify-binder-ill-typed `unifyKeyed` accepts an ill-typed assignment under a binder (a `BitVec 32` value in a `BitVec 64` unknown); only the kernel rejects the proof

Status: **closed**. Requester: T02 lane t02-alloc32 (2026-12-09, PR #1077); lane t02-widthrules (2026-12-14).

Historical note: DONE (lane t02-widthrules, PR #1086): `unifyKeyed`'s final fallback unifies a rule's term that is not a bare unknown by `isDefEqChecked` (Auto.lean): `isDefEq`, then the rule's term with its assignments type-checked (`Meta.isTypeCorrect` at every transparency), and the goal's term too when it had unknowns; an ill-typed assignment fails the unification and is undone (`commitWhen`), so the next rule is tried. A bare unknown keeps plain `isDefEq`, which type-checks its own assignment. No rule changed. Regressions in tests/roadmap/sep-auto/SepAuto/Unify.lean: `unifyKeyed` rejects the pair below and leaves `?i` unassigned, and `fsym` walks a 32-bit `ptrProject p (·.elemOf 1 n)` past the 64-bit `ptrProject_elem_of` by `ptrProject_of`. History: under a binder `unifyKeyed` (ZigLean/Sep/Full/Auto.lean) falls back to `isDefEq`, which unfolds both sides. The 64-bit item-pointer pattern `fun x => x.elem 1 ?i` (`?i : BitVec 64`, the command of `FTotalTriple.ptrProject_elem_of`) against the 32-bit item pointer `fun x => x.elemOf 1 (4 : BitVec 32)` of a wasm32 translation unfolds to `x.add (1 * ?i.toNat)` and `x.add (1 * (4 : BitVec 32).toNat)`, and structure eta assigns `?i := { toFin := ⟨4 % 2 ^ 32, _⟩ }`: its type is `BitVec 64` by `inferType`, but its field is a `Fin (2 ^ 32)`. `unifyKeyed` returns true, the rule applies, and the kernel rejects the finished proof (`application type mismatch … Fin (2 ^ 32) … Fin (2 ^ 64) → BitVec 64`) far from the step that caused it. Not a soundness hole (the kernel checks every proof), but `fsym` fails late and obscurely instead of trying the next rule. The reproducer was an expected failure in tests/roadmap/sep-auto/SepAuto/LedgerOpen.lean (the assignment `unifyKeyed` made, which `Meta.check` rejects).

Request: `unifyKeyed` rejects an ill-typed assignment where it makes it: after its fallback `isDefEq` under a binder, every unknown of the two sides that it assigned is type-checked, and a mismatch is a failed unification (so the next rule is tried).

Deletion plan: Nothing to delete: no workaround was in the tree; the reproducer moved from LedgerOpen.lean to Unify.lean as a regression.

<a id="row-zero-size-access"></a>
### #zero-size-access A load or store of a zero-size value (`Enc.size T = 0`, `(Enc.encode w).size = 0`) had no rule: every byte rule needs `0 < size`

Status: **closed**. Requester: C08 lane c08-futures2/c08-futures3 (2026-12-17, PR #1144): the task of a `void` future stores its `Unit` result at one past the end of its runtime record (`Future.complete`), and the awaiter loads it (`Future.take`).

Historical note: DONE (lane c08-futures3, PR #1144): `FTotalTriple.store_zeroSize`/`load_zeroSize` (ZigLean/Sep/Full/Ops.lean, `@[fsym]` in AutoRules.lean), beside `store_bytesAt`/`load_bytesAt`, whose `0 < size` stays. Goal shape: `FTotalTriple (bauth b S K f ⋆ known b A) (Zig.store al q w) _` with `(Enc.encode w).size = 0` (load: `Zig.load T al q`, `Enc.size T = 0`, `Enc.decode #[] = pure v`). The precondition is the model's check `Mem.accessW q 0 al` conjunct by conjunct: `q.block = some b`, liveness, size and kind from the extent authority (`bauth`, any fraction, `Holds.bauth`), the address from `known b A`, `0 ≤ q.off`, `q.off.toNat ≤ S`, `(A + q.off.toNat) % al = 0`, `K.mappedLo ≤ q.off.toNat`, and `K ≠ .constGlobal` for the store only. A share (`bshare`) does not suffice: it fixes neither the kind nor the first live offset. Natively a zero-size access touches no memory, so the model is stricter than native code: a fail-closed over-approximation (docs/sep-full-state.md §Zero-size accesses). Regression tests/roadmap/sep-auto/SepAuto/ZeroSize.lean: `fsym` walks a `Unit` store and load at one past a block's end; the model throws `.illegal` past the end and in a dead block.

Request: Rules for zero-size loads and stores from an existing assertion that gives the block's liveness, extent and address without owned cells (no new resource).

Deletion plan: Nothing to delete: the rules are the permanent library rules for this goal shape.

<a id="row-ctor-eq-injection"></a>
### #ctor-eq-injection a callee's constructor value against a hypothesis's (`some w = some v`) is not split into its fields

Status: **closed**. Requester: coordinator note 2026-12-04 ("fsym does not discharge a call rule's pure premises from context": p04 MapAdt clients); reproduced by lane fsym-engine6.

Historical note: Found 2026-12-04, reproduced 2026-12-17 (lane fsym-engine6, a probe on the unfixed tree). The map clients of tests/roadmap/map-adt by the contract's steps alone (`fsym [Map_get_spec hg, Map_put_spec hp]`, no hand-made premise): the `get` step's fact `r = m k` and the match's case `r = some v` meet the theorem's hypothesis `m k = some w` as `ha : some w = some v`, which the walk kept whole: an equation of two constructor applications is neither a local's (`substRecorded`) nor a field's (`substCtor`). So `v` stayed apart from `w`: bump_present stopped at `EUpd (R (FMap.put m k (addWrap v 1))) (… R (FMap.put m k (addWrap w 1)))`, swap at the same shape after two `put`s, and a small sep-auto case at `v + 1 = w + 1` (arithmetic over a fact the normal form does not split) and `[v] = [w]`. That is why the clients went through the specialized steps `Map_get_eq` (the step restated at `m k = o`, `subst`) and `Map_put_present` (the present-key step, with a hand-made `m k ≠ none`). The coordinator's reading (an equation premise of a rule treated as a rewrite, not a caller lemma's conclusion) was this: the rewrite happened, its result was not split. Done 2026-12-17 (lane fsym-engine6): `destruct` (ZigLean/Sep/Full/Auto.lean), the split of every new fact of a walk, injects an equation of two applications of one constructor of a type with several constructors (`isCaseCtorApp`, not `Nat`/`Bool`) by `injection`, and splits the fields' equations again (`destructAll`: `v = w` of a local is substituted). Different constructors were already refuted (`normFacts`). Regressions `SepAuto.Walk` `present_value`, `present_list` and a rejected wrong value. `Mem.Freeable` (ZigLean/Sep/Full/WPSteps.lean) is not this row: it states a free's precondition as a proposition of its own, which is its specification, not glue.

Request: An equation between two values of one constructor that a walk's facts produce (a callee's `some v` against a hypothesis's `some w`) is split into the fields' equations, so that the values are identified.

Deletion plan: Done: `Map_get_eq` and `Map_put_present` (tests/roadmap/map-adt/MapAdt/Clients.lean) are deleted; `swap_spec`, `swap_absent_left`, `swap_absent_right`, `bump_present` and `bump_absent` are `fsym [Map_get_spec hg, Map_put_spec hp]` (the absent ones `fsym [Map_get_spec hg]`) with their statements unchanged; `swap_spec` drops `m a ≠ none` and (row ctor-term-two-ctors) `FMap.put m a vb b ≠ none`; `bump_present` drops `m k ≠ none`.

<a id="row-ctor-term-two-ctors"></a>
### #ctor-term-two-ctors a term that the facts equate to two different constructors (`m b = some vb`, `m b = none`) does not refute the branch

Status: **closed**. Requester: lane fsym-engine6 (2026-12-17), found closing ctor-eq-injection.

Historical note: Open. Found 2026-12-17 (arc job fsym-engine6-7, at 0d97eb8bd). With `FMap.put_eq_none_iff : FMap.put m k v j = none ↔ j ≠ k ∧ m j = none` in `fsym_arith` and `swap_spec`'s hand-made fact `hb' : FMap.put m a vb b ≠ none` removed, `fsym [Map_get_spec hg, Map_put_spec hp]` stops on the second `put`'s `false` outcome (`CTriple … (throw Error.unreachable) …` with the outcome's fact `FMap.put m a w b = none`) although the context has `m b = some vb`: neither `refute` (reducible contradiction, constructor equations) nor the arithmetic sees `m b = none` against `m b = some vb`, two equations of one non-local term to different constructors. The library lemma was withdrawn again (no user without the engine part). Done 2026-12-17 (lane fsym-engine6): the arithmetic's facts (`normFacts`, ZigLean/Sep/Full/Auto.lean) end with `ctorClash?`: two facts in normal form (conjunctions looked into) that equate one term, syntactically, to different constructors of a type with several are a contradiction by `noConfusion`; so every probe and refutation that reads the facts (a panic's branch, `unreachable`, a decided `if`) sees it. `FMap.put_eq_none_iff` is `@[fsym_arith]` (ZigLean/Sep/Full/MapIface.lean). Regression `SepAuto.Walk` `present_after_put`.

Request: The walk refutes a branch whose facts equate one term to two different constructors of a type (`t = c₁ …` and `t = c₂ …`), after normalizing the facts (e.g. by rewriting the later fact with the earlier equation of the same term), so that a library equation such as `FMap.put_eq_none_iff` in `fsym_arith` refutes a present key's absence.

Deletion plan: Done: `FMap.put_eq_none_iff` (ZigLean/Sep/Full/MapIface.lean) is `@[fsym_arith]` and `swap_spec`'s `have hb' : FMap.put m a vb b ≠ none` (Clients.lean) is deleted; the statement is unchanged.

<a id="row-env-host-resource"></a>
### #env-host-resource The full-state logic has no assertion about the installed environment (`Mem.host`, ENV-01/03) or the clock-read count (`Mem.os.clockReads`, OSK-01), and no rule for their primitives

Status: **open**. Requester: E03 lane e03-stdio (2026-12-17).

Progress: Decided 2026-12-17 (option (B) of PR #1135). Step 1 done (lane env-resource, branch claude/env-resource): the device cell is one environment-fragment family (`EnvKey` `.dev`/`.host`/`.clock`, `Mem.env`, `Mem.putEnv` in ZigLean/Mem/Lemmas.lean; `EnvCell`, `MemAuth.env`, `MemAuth.Keep.env` (one equation `m'.env = m.env` for every component, also in `Mem.Aux`), `MemAuth.putEnv`/`putEnv_free`/`dropEnv`/`addEnv`; `envOwn` with the instances `devOwn`/`hostOwn`/`clockOwn`, `Holds.env`/`envOwn_excl`/`putEnv`/`addEnv`), each proved once; docs/sep-full-state.md §Environment fragments. Step 2, scalar host rules in `ZigLean/Sep/Full/EnvHost.lean`: `@[fsym]` handles `write`, `read` and `close` for every installed host, including zero counts. Clock and vector rules remain open. Obstruction found for deriving them by `FTriple.of_contract`: the registry contracts of `Env.Linux.write`/`read` fix only `after.blocks` and `after.host` (close fixes `after`), so an implementation that also changes `after.ticks`, `after.stacks` or `after.os.clockReads` meets them and no rule can re-establish `Holds` (`TickAuth`, `StackAuth`, `MemAuth.env`) from the contract alone; the contracts' posts must state the whole `after` (the load's or store's memory with `Mem.putEnv .host`), a strengthening of the evidence, not of a premise. The registry contracts of `write`/`read` now state the whole `after` (PR #1165; coordinator 2026-12-17: a stronger proved theorem, no premise change). ENV-01's abstract `Zig.Env.Contract` has no such hole: it is about `Ops` results over `σ`, not about `Mem`, so it stays. The clock rule waits for ENV-02's restatement (PR #1138), and with it a design point: after #1138 the clock state lives in two places, `Mem.host` (`Ops.clock`, ENV-02) and `Mem.os.clockReads` (OSK-01's read index), and nothing ties them along a run, so a client proved against `Contract` says nothing about translated `clock_gettime`. Options: (a) the bound clock primitive reads `Host.ops.clock`, OSK-01's index becomes the instance's state, and the `.clock` member of `EnvKey` is removed (one constructor); (b) keep both and add an invariant tying them. (a) is one mechanism, but it changes what `Os.readClock` (OSK-01's model) reads; if that changes OSK-01's or ENV-02's text or a proved statement's meaning, it goes to the maintainer. Checked against #1138's texts (lane env-resource2, before #1138 is in a batch): restated ENV-02 says OSK-01's `clock_gettime` model is an instance of `Ops.clock` whose state is the run's read count and that the bound primitive stays OSK-01's row, one clock model; (a) contradicts that text (a premise change) and drops OSK-01's `clock_lt` bound (a bound read could exceed a `timespec`, which `Contract` allows). Revised recommendation: keep `.clock`; the clock rule is over `clockOwn n` and reads `env.clock k n`, and ENV-02's facts reach a client through `Ops.withOsClock` at state `n`. Decided after #1138 is in a batch. For a concrete `File.Writer` instance (none yet), the host fragment's expected client shape is `hostOut fd out` with an update rule for one bound `write`/`writev` appending the accepted prefix, built on `hostOwn` when the client exists; `readv`/`writev` have models in `ZigLean/Env/Linux.lean` but no host rules yet. `pwritev` still needs a model. Step 3 (`writeAllClose`/`readClose` as `FTotalTriple`s) follows the rules. **Concurrency limit (design point, not built).** An exclusive `hostOwn`/`clockOwn` is held by one thread. Failing program H: thread 1 `posix.write(fd1, "a")` and thread 2 `posix.write(fd2, "b")`, spawned together, no lock: the fork gives `hostOwn` to one side, so no `CTriple` proves both writes (with a lock it is provable today: `hostOwn` in the lock's resource). Failing program C: two threads each call `std.time.Instant.now()` without a lock: same obstruction on `clockOwn`. Options: (1) per-handle host fragments: needs ENV-01 to say a request on one handle leaves every other handle's results unchanged (today only `isOpen` is framed: `readFrame`/`writeFrame`/`closeFrame`), a premise statement change, and a split of the one interleaved event log; (2) a monotone clock lower bound `clockAtLeast n` (a duplicable fact `n ≤ m.os.clockReads` read by `MemAuth`, kept by every step since only reads change the count and only upward), whose read rule gives `env.clock k i` for some `i ≥ n` and `clockAtLeast (i + 1)`; with OSK-01's monotone clocks that is a value at least `env.clock k n`, no premise change. Recommendation: (2) when the first concurrent clock client exists; the host stays exclusive (a lock or protocol carries it) until a client needs (1), which then goes to the maintainer with the ENV-01 statement change. Before: Open; a framework change (a component of `Res`/`Holds`), so the maintainer's decision. `Holds m r rF` (ZigLean/Sep/Full/Triple.lean) ties a resource to the heap, the knowledge and the ghost state (`GOk`: ledgers, extents, claims, the counter cell, the device cell); nothing in `ZigLean/Sep/Full` mentions `Mem.host` or `Mem.os.clockReads`, and no rule covers `Zig.Env.Linux.{read,write,close}` (ENV-03) or `Zig.Os.Linux.clock_gettime`/`Os.Darwin.clock_gettime` (OSK-01). `FTriple.of_contract` reads a registry model's contract, but the post of `Env.Linux.writeContract` is about `after.host`, which no `FAssn` can carry. So the E03 theorems on translated std I/O (`writeAllClose_spec` for 0.15.2, `readClose_spec` for 0.16.0 and 0.17.1) are run equations over the whole memory (`∃ r m', (f args).run m0 = pure (r, m') ∧ …`) closed by `simp` with `zig_unfold` and the run-level loop lemmas (`loop_spec_mm`, `loop_run_mm`), the style row `device-read-rules` describes for L13; and a clock client (OSK-01 monotone reads) has no rule at all. The precedent for the fix is the device cell (`Ghost.dev`, `devOwn`, `MemAuth.dev`; maintainer decision 2026-11-25).

Request: An exclusive environment fragment in the device-cell family (generalize `Ghost.dev`/`MemAuth.dev` from `Mem.dev` to the environment components `Mem.dev`, `Mem.host`, `Mem.os.clockReads`; `MemAuth.Keep` keeps each unless the step is that component's primitive), with `hostOwn H` holding `m.host = H`, and `@[fsym]` rules derived from the registry evidence: `FTotalTriple (hostOwn H ⋆ bytes p buf ⋆ ⟪OpenAt fd H h⟫) (Env.Linux.write (fd, p, n)) (fun v => ⟪v = (H.afterWrite h buf).1⟫ ⋆ hostOwn (H.afterWrite h buf).2 ⋆ bytes p buf)` and likewise `read` (the received bytes stored at `p`), `close` (`hostOwn (H.afterClose h)`), and `Os.Linux.clock_gettime` (the clock-read count and the `timespec` stores). Then `fsym` walks `posix.write`/`fs.File.writeAll`/`posix.read`/`Io.Threaded.closeFd` like every other std code.

Workaround sites: `tests/roadmap/env-boundaries/StdIo.lean`, `tests/roadmap/env-boundaries/ReadClose/EnvStd17.lean`, `tests/roadmap/env-boundaries/ReadClose/EnvStd16.lean`, `tests/roadmap/env-boundaries/EnvStdIo.lean`

Deletion plan: Restate `writeAllClose_spec` and `readClose_spec` as `FTotalTriple`s over `hostOwn` (same content: the result, the log `H.log ++ evs ++ [.closed h]`, the handle closed and the others unchanged, the buffer bytes; `m'.blocks = m0.blocks` becomes the triple's frame), walked by `fsym`; delete the run lemmas `write_loop_body`, `posix_write_run`, `fs_File_write_run`, `writeAll_body_*`, `writeAll_step`, `writeAll_run`, `fs_File_close_run`, `read_loop_body`, `posix_read_run`, `closeFd_run`, the run-level helpers of EnvStdIo.lean (`tick_apply` and the other lemmas about `Mem` runs; the `OnlyWrites`/`written` list lemmas stay if the new statements use them) and the run-level primitive lemmas of ZigLean/Env/Linux.lean that only they use (`write_run`, `read_run`, `close_ok`, `BytesAt.*`). The mutants of mutations.py keep their expected failures against the new statements.

<a id="row-checkparent-owned-cells"></a>
### #checkparent-owned-cells No rule for `checkParent` (`@fieldParentPtr`): the parent object's access check from owned cells that cover it

Status: **closed**. Requester: E03 lane e03-writer (2026-12-17, PR #1151).

Historical note: Closed. FTTotalTriple.checkParent_live and its sequential form use live extent and alignment from owned cells. SepAuto.Providers.parent_fields and parent_bytes passed with controls rejecting wrong sizes, alignment and blocks. This establishes the parent check only. See docs/architecture-audit/2026-12-18-writer-discarding.md for the separate arithmetic obstruction.

Request: fsym stops with `no rule for the command checkParent 40 8 (w.add (-8))` in an `FTriple` walk whose precondition holds `up (pts (w.add (-8)) 8 cnt)`, `up (pts w 8 vt)`, `up (pts (w.add 8) 8 buf)` and `up (pts (w.add 24) 8 end)` (`writerAt`): four owned cells of one block that together cover the 40 bytes at `w.add (-8)`, the first at alignment 8. Needed: a generic rule `checkParent size align q` keeps the state and every resource when the precondition owns cells (`pts`/`regionIn`/`bytesAt`) of one block covering `q .. q + size` with `q` aligned to `align` (`checkParent` is `Mem.access q size align` without a record), so every `@fieldParentPtr` of an owned parent walks.

<a id="row-ptrle-bytes-region"></a>
### #ptrle-bytes-region No `ptrLe` rule for the `@memcpy` aliasing check between owned bytes of any block kind (`bytesAt`, a `[]const u8` argument that may be a constant global) and a region

Status: **closed**. Requester: E03 lane e03-writer (2026-12-17, PR #1151).

Historical note: Closed. #1191 supplies MemFacts.bytes_apart, the bytesAt address provider and memcpy rules. SepAuto.Region.aliasCheck_bytes and aliasCheck_bytes_bytes check the alias test and copy.

Request: fsym stops with `no rule for the command ConcM.liftMem (ptrLe s.ptr buf.ptr)` in a `CTriple` walk whose precondition holds `up (bytesAt s.ptr A' S' K' bs)` (any `K'`) and `up (regionIn buf.ptr A S K 1 pend) ⋆ up (regionIn (buf.ptr.add pend.length) A S K 1 rest)`. Needed: the `AddrOf` provider for a `bytesAt` atom (as for `regionIn`), and `MemFacts` that a `bytesAt` and a separately owned region lie at disjoint address ranges (the `regions_apart` fact for one side `bytesAt`), so `ptrLe(src + n, dst) or ptrLe(dst + n, src)` is decided true; then `@memcpy` from `bytesAt` (any kind) into the start of a region (a `memcpyRegions` form with a `bytesAt` source).

<a id="row-callc-ext-vtable-pointer"></a>
### #callc-ext-vtable-pointer A caller's `FnSpec` rule about an environment call through a vtable entry does not apply after the walk renames the loaded entry pointer

Status: **closed**. Requester: E03 lane e03-writer (2026-12-17, PR #1151).

Historical note: Closed. #1190 retries failed CTriple rule matching with a componentwise argument tuple. SepAuto.Conc.callTuple_spec checks the loaded vtable call. The failure was an unassigned argument tuple, not the renamed function pointer. The next precondition problem is drain-data-array.

Request: After `i61 ← load Ptr 8 w` and `i63 ← load Ptr 8 i61` against `up (pts w 8 vt) ⋆ cpts vt 8 dF ⋆ …`, the state reads `up (pts w 8 x✝¹) ⋆ cpts x✝¹ 8 x✝ ⋆ …` (the user's `vt`, `dF` substituted away by the loads' equations) and fsym stops with `no rule for the command extCall (Ext.call0 x✝ w { ptr := s64, len := 1#64 } 1#64)`: the rule's command `extCall (Ext.call0 dF …)` names the eliminated `dF`. Needed: the substitution keeps the caller's variables (`refreshUser` maps `dF` to `x✝`), or eliminates the loaded value in favour of the precondition's term. Behind it (not reached yet): the stack-local one-slice array `&.{bytes}` is `up (bytesAt s64 A 16 .stack (writeBytes (replicate 16 .undef) 0 (Enc.encode s)))` while `writerDrainPre`'s `dataAt s64 [d]` wants `up (pts s64 8 s) ⋆ up (bytesAt s.ptr …)`: the `pts_fold_write` view must fire for a rule's precondition planned against a stack block, and the block must come back as bytes for `free`.

<a id="row-owned-ranges-total-size"></a>
### #owned-ranges-total-size No memory fact that two separately owned byte ranges have total size below 2^64 (the checked `end + len` of a write loop)

Status: **closed**. Requester: E03 lane e03-writer (2026-12-17, PR #1151).

Historical note: Closed. #1191 supplies the opt-in MemFacts.bytes_region_total, bytes_total and regions_total rules. SepAuto.Region.total_add checks the arithmetic bound.

Request: A `@[fsym_facts]` `MemFacts` lemma: two separately owned nonempty ranges (`regionIn`/`bytesAt`, any kinds) in live blocks satisfy `size₁ + size₂ < 2 ^ 64` (disjoint address ranges inside the address space, address 0 never live; from `Holds.apart` as `regions_apart`), so the checked `Zig.add false end len` of `Io.Writer.write` is proved at every iteration from the state.

<a id="row-drain-data-array"></a>
### #drain-data-array Infer the element descriptors of an owned array of slices at a contract call

Status: **closed**. Requester: E03 lane e03-writer (PR #1151).

Historical note: Closed. The constructor fold reuses etaStructArgs for the element descriptor. SepAuto.Views.stored_slice_array passed from a stored slice and separate payload bytes, with a negative control omitting the payload. This checks argument ownership, not the complete write or writeAll theorem.

Request: At Io_Writer_write instruction i69 (tests/roadmap/env-boundaries/expected/EnvWriter17.lean), match dataAt s64 ?D against the stack-local slice stored at i66 and the separately owned source bytes. Infer the slice descriptors and expose the stored slice as pts s64 8 s, preserving its ownership when the call returns. Generalize to owned arrays and their element assertions. Test that an unrelated slice or missing source ownership is rejected.

<a id="row-libm-legacy-key"></a>
### #libm-legacy-key A legacy (schema 11) profile records no target, so its transcendental functions get the version's legacy key `"<ver> legacy (x86_64 reference model)"` (legacy-to-retire)

Status: **closed**. Requester: T05 lane t05-onestmt (2026-12-17, PR #1152; coordinator conditions 2026-12-17).

Historical note: The floatops overlays have been re-exported with schema 12, their translations regenerated, and the legacy fallback removed. Profile CLI tests reject legacy transcendental calls.

Request: Re-export the legacy floatops overlays with a current (schema 12) profile per version (x86_64-linux), regenerate their Gen files, and delete the legacy branch of `BuildProfile.libmKey`; then a legacy profile with a transcendental fails closed in the translator.

<a id="row-libm-key-libc-mode"></a>
### #libm-key-libc-mode The libm key (`BuildProfile.libmKey`) does not separate libc linkage or the build mode: builds of one target that differ only there share one transcendental function

Status: **closed**. Requester: T05 lane t05-onestmt, review of PR #1152 (2026-12-17); maintainer decision 2026-12-17: option B.

Historical note: The exporter records both linkage fields. The model key includes libc linkage, build mode, backend and link mode. The translator rejects dynamic calls without runtime identity. Profile CLI tests compare static keys and reject dynamic calls across the operation family.

Request: The export profile records `link_libc` and `link_mode` (the build mode and backend are already recorded) and the reader rejects a current export without them; `BuildProfile.libmKey` includes all four, so two builds that may call different routines have unrelated `Zig.Float.libm` functions (field list: PR #1158 comment 7815422038).

<a id="row-tuple-field-views"></a>
### #tuple-field-views `fsym` has no field view of a tuple in memory: a load or store through a field pointer of a `pts` of a right-nested `Prod` with a tuple dictionary (`Zig.Enc.tupleCons`) has no rule

Status: **open**. Requester: L07 lane l07-tuple17 (2026-12-17, PR #1146).

Progress: Open. The translator stores a tuple by a dictionary bound at the access (`letI : Zig.Enc (A × B × C) := Zig.Enc.tupleCons 0 _ (Zig.Enc.tupleCons 4 _ (Zig.Enc.tupleLast 12 4 8 _))`), lawful by `Enc.tupleCons_lawful_of`/`tupleLast_lawful` (ZigLean/Mem/TupleLaws.lean). With that dictionary and its `LawfulEnc` in context, `fsym` walks a whole-tuple `Zig.store 4 q w` and `Zig.load (A × B × C) 4 q` from `up (pts q 4 v)`. A field access does not go through: `fsym: no rule for the command load (BitVec 32) 4 (q.add 4) with the precondition up (pts q 4 v)` (v : BitVec 8 × BitVec 32 × BitVec 8), and `Zig.store 4 (q.add 4) x` ends in `EUpd (up (regionIn q A S K 4 (writeBytes bs 4 (Enc.encode x)))) (up (pts q 4 (v.1, x, v.2.2)))`. The struct path (`structFields?`, Auto.lean) needs a Lean `structure` with a registered `Enc` whose decode is a bind chain; a tuple is a `Prod` whose dictionary is local, so it is not found. The generic `FTotalTriple.field_loadAt`/`field_storeAt` (ZigLean/Sep/Full/Typed.lean) apply once their `hv`/`hw` premises are discharged. Reproducer: whole and field load/store of `struct { u8, u32, u8 }` with `t3Enc`, `t3_lawful` as in tests/roadmap/tuple-memory/TupleMemory/V0_17_1/Model.lean. The tuple-memory fixture's results are kernel-checked by evaluation (`decide +kernel`) meanwhile, not walked by `fsym`.

Request: Library lemmas `Enc.tupleCons_decode_extract` (the decode of a tuple's bytes at field k's offset is field k) and `Enc.tupleCons_decode_write` (a field written into a tuple's bytes decodes to the tuple with that field replaced), stated once over `tupleCons`/`tupleLast` with the `ReadsOnly`/`rangesMiss` side conditions of TupleLaws.lean, and `@[fsym]` field-view rules that instantiate `field_loadAt`/`field_storeAt` with them for a `pts` whose dictionary unfolds to `tupleCons` (the field offset from the dictionary, the field from the right-nested projections).

Deletion plan: Nothing to delete: no workaround is in the tree (no tuple-specific tactic or rule was added); the fixture's evaluation proofs stay as differential checks.

<a id="row-alloc-addr-nonzero"></a>
### #alloc-addr-nonzero The allocation rules do not state that a new block's address is nonzero, so `fsym` cannot decide a null test (`ptrToOptional`, `ptrIsNull`, a C-ABI non-null check) of a local's or a heap block's pointer

Status: **open**. Requester: X01 lane x01-libc3 (2026-12-17, PR #1157).

Progress: Open; reproducer tests/roadmap/c-libc/CLibc/Gen.lean (entry): strfns.c's `memset(buf, …)` coerces the stack buffer `char buf[16]` to `?*anyopaque` (`ptrToOptional`). With `FTotalTriple.ptrToOptional_of` (ZigLean/Sep/Full/Abi.lean: `AddrOf b A P`, `(A : Int) + q.off ≠ 0`) the side goal `A ≠ 0` has no fact: `FTriple.allocStack`/`allocStack'`/`alloc'` (ZigLean/Sep/Full/Block.lean) give `p.block = some b ∧ p.off = 0 ∧ A % align = 0` although the model only places a block at `0 < A` (`Mem.placeOk`, ZigLean/Mem/Basic.lean; `0 < A` in the placement lemmas of ZigLean/Mem/Lemmas.lean). Not an engine feature: a library statement that drops a fact the model guarantees.

Request: The allocation rules' postconditions state `0 < A` with `A % align = 0` (all of `FTriple.alloc'`, `FTriple.alloc`, `FTriple.allocStack'`, `FTriple.allocStack`, `FTriple.allocStackDrop`, `FTriple.allocStackC` and the thread forms), from `Mem.allocAddr` under `allocOk`; the hand proofs that destructure the conjunction are updated (a strengthening: no statement weakens). Alternatively a `known`-style provider `AddrPos b P` from the block's authority, if the maintainer prefers no change of the rules' shape.

Deletion plan: No workaround to delete. Check that the first null test in `CLibc.entry` follows from stack allocation and that the same fact for a string literal follows from global placement (`Mem.ofGlobals`). The fixture evaluates concrete inputs only. A general client proof and proofs of the implementations remain open.
