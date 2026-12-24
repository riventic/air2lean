# Legacy retirement plan (planner 2026-10-14, read-only analysis)

This is the recorded deletion plan for the `legacy-to-retire` entries of `assurance/proof-framework.json`
([proof-framework.md](proof-framework.md)). Lanes L1-L13 and the stages D-a to D-e are the IDs that PRs and
the ROADMAP cite; edit the lane text in the PR that changes the lane. Moved here from the coordinator's
handoff directory on 2026-10-15 without changes to the text below; "engine rows #N" there are rows of the
[engine ledger](engine-ledger.md) (the first `#20` is row `20a`, the atoms equal up to arithmetic).

**Status (2026-11-24, stage D-d and the modules of D-e): no `legacy_users` left.** The last 13 files
and their hidden users are deleted in one step ("The chain's deletion" below); the "Dependency
map" records what each one used and what replaces it.
The numbered sections are the 2026-10-14 plan, and their tables still list files that are gone.
`assurance/proof-framework.json` is the current list. What is left of the retirement: the strength
log's deletion (stage D-e, step 2). The `legacy-to-retire` judgments and tactics outside the
legacy layer (section 5) are all gone; the last, the command `when_defined`, went on 2026-12-21.

| lane | state | PRs |
| --- | --- | --- |
| L1 gate hygiene | done | #295 |
| L2 strength examples | done | #335 |
| L3 Sep/Base split | done | #342 |
| L4 lists and dead-end modules | done (Controls: restated over the translated `PageAllocator` in `tests/roadmap/alloc-translated/ListsPage.lean`, the tutorial file deleted) | #365 (Lists/Sep, AddrReuse), #353 (Mmap, Try, TryAlias, Discard), #357, #449 |
| L5a sentinel/realloc chain | done | #406 (in #412) |
| L5b owned/arena | done | #338 |
| L5c alloc/policy | done; `Sep/Alloc` deleted with its last users (L8) | #404 (in #412) |
| L6 wrappers and FBA client | done: client over `FAllocSpec` (Bridge, legacy Client, Fba deleted); stage D-b deleted Sep/AllocSpec, Wrap, Wrappers, Dispatch, Automation; `Sep/Step` deleted early | #384 (in #407), #567, D-b |
| L7 witness and claims tooling | done: claims fixture, `tools/Assurance`, `Sep/Witness` and `Witnesses/Conc`; `Conc/Witness` deleted with RwLockContract (the chain's deletion); `Witnesses/Sep` deleted (L8) | #340, #435 |
| L8 tick-cost model | done: emitted step ticks, `Core/Cost`, Lists/Bounded restated, Lists/Cost, Sep/{Cost,Bounded,Alloc}, `ZigLean/Sep.lean`, Witnesses/Sep deleted | #568, #580, #562 |
| L9 mutex clients | done; `Sync/RwLockContract` moved to L11 | #341, #346, #349 |
| L12 Sync/Lock, Threadsync/Lock, Conc/Witness | done: the legacy `MutexContract`, `SemContract`, `CondContract` removed from `Proofs/Sync/Contracts`; Threadsync/Lock deleted (its last importer WaitGroup is on `MutexImpl`, #640); Sync/Lock, Conc/Witness and the Conc library chain deleted (the chain's deletion) | #653, #640, L11i |
| L10, L11 | the legacy files are deleted (the chain's deletion); the contracts `SemImpl` (#575) and `RwLockImpl` (#723) and their `Io` instances are on main; the RwLock clients' theorems are re-proved over `RwLockImpl` | |
| L13 final deletion | Sep/{Total,Loop} deleted early (no importer left, #655); Sep/{Triple,Block} deleted with the chain (no importer left once Conc/Own went); the strength log stays compiled until stage D-e, step 2 | #655 |
| L15 VC layer | done: `vc_gen`, `#vc_extract(_all)`, the `vc_contract` registry, the `ResultProgram` AST and `scripts/vc-report.py` deleted; P02's VCs are `fsym`'s residual goals (`docs/vcs.md`) | #657 |
| L21 `Conc/Spec` | done: `ZigLean/Conc/Spec/` deleted with its 5 judgments; the replacements and open items are in `docs/thread-specs.md` | #677 |

Stage D-a (section 4) is done.

### The chain's deletion (2026-11-24, stage D-d and the modules of D-e)

The last 13 `legacy_users` formed one chain behind the three RwLock client files, so they went in
one step (`legacy_users` 13 → 0, judgments 85 → 67):

- **Deleted, 16 Lean files.** The 13 users of the map below: Proofs/Sync/{RwLock, RwLockContract,
  RwLockSnapshotPair, Semaphore, Lock}, ZigLean/Conc/{Witness, Word, LockRules, Lock, Csl, Own},
  ZigLean/Sep/{Block, Triple}. The hidden users: `Proofs/Sync/Contracts` (`RwContract`/`rwLock`
  had no user outside the file), `ZigLean/Conc/WeakWord` (users: RwLock, Semaphore) and
  `ZigLean/Conc/LockBase` (`LocsKeep`; its only importer was Conc/Lock).
- **Nothing was relocated.** No surviving module imported a deleted one or used a name of one:
  the vocabulary had already moved to `Sep/Base/{Pts,Block,Alloc}` (L3) and
  `Conc/Base/{Word,Lock,Heap,Threads,Tls,WeakCas}` (L8j, L12), and Sync/Word's seven old `Op` roots
  had moved into Conc/Word (L8j), so they went with it. The one use of a deleted name outside the
  chain was `Sync.RwLockRead.rw0` (the `Io.RwLock` start value) in
  `tests/roadmap/rwlock-contracts/Runtime.lean`, which now writes the value out.
- **Judgment entries gone** (18): `Triple`, `TTriple`, `TLive`, `Lock`, `Fits`/`FitsOn`/`Step`
  (Conc/Lock), `LocsKeep`, `BlkStep`, `Keep`, `KeepK`, `Op` (Conc/Word), `Sem`, `Fits`, `Step`
  (Sync/Semaphore), `Sem.Spec`, `Frame` (Sync/RwLock), `ProtectedFacts` (Sync/RwLockContract).
- **The RwLock clients.** `rwLockRead_spec`/`_safe`/`_completes` and
  `snapshotPair_spec`/`_safe`/`_completes` are re-proved over `RwLockImpl` in
  `Proofs/Sync/RwLockFixture.lean`, statements unchanged.
  The step lemmas of the legacy proofs (`RwLockContract.held_pair_wp`, `acquire_shared`,
  `RwLockSnapshotPair.result_of_same_snapshot`, `MutexOps.lock_spec`/`unlock_spec`) are gone
  from `assurance/theorem-list.json`: the rules of `RwLockImpl` and `MutexImpl` replace them.
- **The strength log** (decision 4, stage D-e). `tests/roadmap/strength-log/` and `Core/Strength`
  stay compiled. Both import no legacy module: each legacy statement is written out as the body of
  the legacy definition (#497), which is how Sep/{Total,Loop} could go early (L13 step 1). The
  definition of `Triple` that the log unfolds is last present in `ZigLean/Sep/Triple.lean` at
  a1fe81f8a. Stage D-e's step 2 (delete the log and `Core/Strength` with the recorded output) is
  what is left of the final PR.
- **No judgment is `legacy-to-retire` any more** (maintainer decision 2026-11-25, section 5). The
  seven that were left are `target`: `Grows` (memory-model vocabulary, the stability condition of
  `Proto.WP` invariants and a field of `GrowsAt`; engine-ledger row `conc-base-owned` is closed), the
  `Conc/Total` outcome predicates `EventuallyReturns`, `EventuallyReturnsUnder` and `ReturnsWithin`
  (vocabulary of `Sched.run`, proved through `Proto.WP` + `Proto.returnsWithin`; follow-up row
  `returns-within-adequacy`), the test-only counterexamples `FTripleCell` and `FTripleExact`, and the
  claims tool's negative test `FWrapped`. The two `TimedBudget` entries were gone earlier
  (`SolverPost`/`BudgetPost`, 2026-11-25; row `timed-budget-concm`), and so were the futures and
  asm-wrappers fixtures' entries. The command `when_defined` was the last `legacy-to-retire` entry;
  it is deleted with `ZigLean/VersionGate.lean` (2026-12-21, engine-ledger row
  `case-family-enrollment`, closed), so the register has no `legacy-to-retire` entry left.
- **The gate** (`scripts/proof-framework.py`). `LEGACY_MODULES` keeps the modules of the legacy
  concurrent chain. It no longer matches the modules of the legacy sequential logic by name
  (`ZigLean.Sep.{Triple,Loop,Block,Try,Cost,Witness,Mmap,AllocSpec,…}`): the directory step
  moves `ZigLean/Sep/*` to these names. A legacy triple stays gated by its name
  (`LEGACY_NAMES`) and as a new judgment.

### Dependency map of the last users (2026-11-05, after #648, #643, L13, #640 and Threadsync/Lock)

One row per `legacy_users` entry before the chain's deletion (13). "Reason" is what
`scripts/proof-framework.py` matched. Every replacement named below is on main.

| file | reason | legacy items it uses | full-state replacement | waits for |
| --- | --- | --- | --- | --- |
| Proofs/Sync/RwLockSnapshotPair | names `TTriple` | `TTriple.{alloc,storeAt,load}` under `WP.liftM_owned`; RwLock's protocol (`RwContract`) | `FOwned` + fsym WP mode; an `RwLockImpl` contract (none on main) | RwLock |
| Proofs/Sync/RwLockContract | imports Conc/Witness | `TLive` (Conc/Witness), RwLock's protocol and `E.Spec` (`acquire_shared`, `read_with_facts`) | `CLive` (Core/Witness); `RwLockImpl` (none) | RwLock |
| Proofs/Sync/RwLock | names `TTriple` | legacy `Lock`/`Proto` protocol, Conc/Word `Word.Op`/`Keep`, WeakWord, `TTriple.load/store`, local `Sem.Spec` (the semaphore as an abstract part `E`) | `FLock`/`MutexImpl` for its inner `Io.Mutex`; **`SemImpl` (#575, open)** for its semaphore; `RwLockImpl` (none) | #575 SemImpl |
| Proofs/Sync/Semaphore | names `TTriple` | Sync/Lock's `MutexOps.lock_specOn`, Conc/Word, WeakWord, legacy `Lock.Fits` | `SemImpl` on `CondImpl` (multi-waiter, #599) + `MutexImpl`: `Proofs/Sync/IoSemaphore.ioSem` | its importer RwLock (`Sync.Sem.{wait,post}_spec`, `spec₀`); `Contracts.semaphore` removed, L12 |
| Proofs/Sync/Lock | imports Conc/LockRules | legacy `Lock.FitsOn`, LockRules | `MutexImpl` instance `Proofs/Sync/IoMutex.ioMutex` | its consumer Semaphore, which waits for RwLock (`Contracts.mutex` removed, L12) |
| ZigLean/Conc/Witness | imports Conc/Own | `TLive` | `CLive` (Core/Witness) | RwLockContract |
| ZigLean/Conc/Word | imports Conc/LockRules | `Lock`, `Lock.Step`, `Lock.Inv.wordOp`, `LocsKeep`; defines the old Word-contract family `Op` (its producers `Ok.record`/`prep`/`rmwAt`/`rmw`/`read`/`load`/`cas`/`futexWait`, and Sync/Word's old `Op` roots) | Sync/Word, Sync/WordRules, Sync/WordNewest over the base vocabulary `Conc/Base/Word` | RwLock, Semaphore, WeakWord |
| ZigLean/Conc/LockRules | imports Conc/Lock | legacy `Lock` rules | Sync/LockRules, Sync/LockSteps | Sync/Lock, Conc/Word |
| ZigLean/Conc/Lock | imports Conc/Csl | `Lock`, `Fits`, `FitsOn`, `Step` | `FLock` (Sync/Lock, Sync/LockWord) | LockRules |
| ZigLean/Conc/Csl | imports Conc/Own | `Owned`, `WP.liftM_owned` | `FOwned` (Thread/ThreadOwned), `Proto.WP` (target, D-WP) | Conc/Lock |
| ZigLean/Conc/Own | imports Sep/Block | `TTriple` | `FTriple`/`FOwned` | Csl, Witness |
| ZigLean/Sep/Block | imports Sep/Triple | `Triple.alloc`, `Triple.free` (`Mem.SameThreads` is base vocabulary, Sep/Base/Block) | `FTriple.alloc'`/`allocStack'` (Mem/Block) | Conc/Own (`TTriple.alloc/free`); then D-e |
| ZigLean/Sep/Triple | names `Triple` | `Triple` | `FTriple` | D-e (decision 4). Its only importer is Sep/Block (imported by Conc/Own); once Conc/Own is gone it is an island. Sep/Total and Sep/Loop are deleted (L13, below). |

**Hidden users** (not in `legacy_users`, because the scanner matches only direct imports of
`LEGACY_MODULES` and the legacy names):

- `Proofs/Sync/Contracts`. It imports RwLock and keeps only `RwContract`/`rwLock`
  (RwLock's specs), which has no user outside the file. L12 removed the legacy `MutexContract`,
  `SemContract` and `CondContract` (no users since L9 and #643); their full-state replacements
  are `MutexImpl` (`ioMutex`), `SemImpl` (`ioSem`) and `CondImpl` (`ioCond`).
- `ZigLean/Conc/WeakWord` imports Conc/Word. Its users are RwLock and Semaphore.
- `ZigLean/Witnesses/Conc` is the base concurrency witness module (L12): it imports
  `Conc/Base/Word` instead of Conc/Word and witnesses the full-state `LockWord.States` instead of
  the legacy `Lock.States`, so it reaches no module of the legacy layer (`LEGACY_MODULES`). It
  stays: its non-vacuity witnesses of the base lemmas (Proto, Total, TimedBody, `Word.enc_val`)
  keep their premise citations (THR-08, SEM-02 in `assurance/premises.json`). Its `Total`
  witnesses go with Conc/Total at D-d.
- **Conc/Word split (L8j).** Sync/Word used to import Conc/Word, so every full-state concurrency
  module transitively imported Conc/LockRules → Conc/Lock → Csl → Own → Sep/Block → Sep/Triple.
  The split resolves this:
  - `ZigLean/Conc/Base/Word` holds the legacy-independent vocabulary: `Word`, `Ok`, `hist`,
    `Entry`, `Prefix`/`Extends`, `Ok.ticked`, the records and locations of the ops, the no-error
    lemmas, …. The generic thread and clock facts (`fork_eq`, `fork_clocks`, `recordAt_le`,
    `allLe_mono`, `someLe_mono`) moved from Conc/Lock and LockRules to `Conc/Base/Lock`, which
    also replaces the copies that Sync/LockWord had.
  - Sync/Word imports only the base module and reaches no legacy module.
  - Conc/Word keeps what depends on the legacy layer:
    - the `Lock`-typed part (`Apart (L : Lock γ)`, `keep_lockStep`, `Lock.Inv.wordOp`, `offWord`);
    - the step records `BlkStep`, `AtomsStep`, `Keep` and `KeepK` with their lemmas, including
      the `StepIn` consumers (`keep_stepIn`);
    - the old Word-contract family: `Op`, whose `locs` field is the legacy `LocsKeep`, and its
      producers;
    - the seven old roots of row `seen-floor-sync-retirement` that were in Sync/Word:
      `Word.BlkStep.eq_set`, `Word.Op.{block,fpAt,lockLoc,rest,word}` and `FLock.Inv.wordOp`.

    It leaves with Conc/Lock.

**Retirement order** (each step needs only the steps before it):

1. Semaphore: SemImpl (#575, L10i); SemCounter done (#648), Mailbox done (#643). WaitGroup done (#640).
2. RwLock (needs SemImpl, plus a new `RwLockImpl` contract with `Io.RwLock` as its instance), then
   RwLockContract and RwLockSnapshotPair as clients of `RwLockImpl` (for every implementation),
   and `Contracts.RwContract`; then Semaphore (its only importer is RwLock).
3. Sync/Lock: after Semaphore (`Contracts.mutex` is gone, L12). Threadsync/Lock: deleted (WaitGroup done, #640).
   Conc/Witness: after RwLockContract.
4. Conc/Word: split (above). Its legacy part goes once RwLock, Semaphore and WeakWord are gone.
5. LockRules → Lock → Csl → Own: each one after its only importer above.
6. Sep/{Block,Triple}: stage D-e (Sep/{Loop,Total} are deleted, L13).

**Nothing in the cluster could be retired before #575** (merged; SemCounter and Mailbox are its
clients now, #648, #643). The RwLock cluster waits for an `RwLockImpl` over `SemImpl`.
`Io.RwLock`'s writer waits on an `Io.Semaphore`, and its last reader
posts. A separate semaphore spec for RwLock would duplicate #575's contract, which
CLAUDE.md rules out ("one mechanism"). Sync/Lock waits for an L10i file (Semaphore). The Conc
library chain waits for those.

Goal: ONE proof framework on main. Delete the legacy layer after migrating its users.
Sources: origin/main d2072ce1e (`assurance/proof-framework.json`: 96 `legacy_users`), the READY-PENDING
branch tips of `_coordinator.md` "POST-LANDING MERGE ORDER", Plan A, migration-brief, lane handoffs.

## 0. Baseline after the merge train

Branches whose tip removes legacy users (diffed against origin/main's list, base-recent branches only;
`mig-sync-iogroup-wip`, `lists-alloc-contract`, `iface-model-bridge`, `csl-mmap` have stale bases and are ignored):

| branch | removes |
| --- | --- |
| lists-append (+ lists-fba-witness) | Proofs/Lists/{Append,Container}, container-contracts/Clients, tutorials/memory-safety/{Main,Negative,Solution} (6) |
| mig-sync-handoff4 | Proofs/Iogroup/Counter, Proofs/Sync/Handoff, Proofs/Threadsync/Handoff, Full/ThreadBridge (4) |
| csl-s1-atomic / csl-s1-const / csl-s4* | Full/{Atomic,AutoClaims,Conc,Mmap,Pinned,ThreadBridge}, alloc-arena/AllocArena/Core (7) |
| fold-delete-bridge / fold-mmap | same set minus Atomic (ofTriple/ofTotal deleted; Core/Logic and Core/Triple lose their `TotalTriple`/`Triple` names) |

Union = 16 files done. **96 - 16 = 80 files remain** (this plan covers all 80).
`ZigLean/Sep/Fsym/AutoRules.lean` shows up as a 97th entry on pf-structural's tip, but only through an older
base (legacy lemma `pts_slice_field_load`); it is not a user on main. Verify after the merge train, no lane.

Findings about the ratchet itself (lane L1):
* **False positives.** `LEGACY_NAMES` scans the `import` lines, so `import ZigLean.Sep.Core.Triple` counts as
  "names Triple". Core/Ghost, Core/Tame and (after fold-delete-bridge) Core/Logic are listed for that reason alone;
  Atomic/Atomic was too. One-line scanner fix (strip `import` lines before the name scan); no proof work.
* **False negatives.** `LEGACY_MODULES` omits `Conc.{Csl,TlsLemmas,Witness,Lock,LockBase,LockRules}` and the
  other legacy Conc modules. Their importers are invisible: Conc/{Detach,Lock,Transfer,Unroll},
  Full/{ThreadOwned,ThreadTls}, Proofs/Threads/Disjoint, spawn-failure/Runtime, thread-tuples/ThreadTuples/Proofs,
  thread-locals/ThreadLocals/Leak (10 files; spawn-failure/Runtime and thread-tuples moved to `FOwned` with #520). "Ratchet empty" is not enough to delete Conc/Csl. L1 extends the regex
  (needs maintainer approval, +10 entries) so the list is exact.
* Legacy-status entries outside `legacy_users` that also must reach zero (`legacy-to-retire` in
  `assurance/proof-framework.json`, 2026-10-20): 41 judgments (Sep.Triple `Triple`, Sep.Total
  `Returns/TotalTriple/TotalTripleIn`, Sep.Bounded `TotalTripleWithin`, Sep.Cost `Mem.SameAllocs`, Sep.AllocSpec
  `AllocInv/AllocSpec/Logic`, Conc.Own `TTriple`, Conc.TlsLemmas `TTripleIn`, Conc.Word `BlkStep/Keep/KeepK`, Conc.Lock
  `Lock/Fits/FitsOn/Step`, Conc.Spec.* (5 specs, deleted L21), Conc.Total (3), Conc.TimedBudget (2), Conc.Clock `StepIn`, Conc.Lemmas
  `Grows`, LockBase `LocsKeep`, Conc.Witness `TLive`, Proofs.Sync.{RwLock,Semaphore} (4), tests: futures `CancelSpec`,
  asm-wrappers `Spec`, claims.Fixture `FWrapped`, sep-full `FTripleCell/FTripleExact`) and 22 tactic entries
  (Automation `sep_frame/sep_normalize`, Wrappers `sep_from/tame_prim`, Full.Conc `conc_norm` (deleted, L16), Full.Tame
  `tame` (deleted, L16), Full.Extent `within`, Full.Unroll `unroll_solo` (deleted, L16), Conc.Unroll `unroll_sched`, Conc.Lemmas `blkat_alloc`, Spec.Count
  `tomega`, VC.Extract (3), VersionGate `when_defined`, Threadsync.Variant `if_decl`, AllocFba 3, Assurance/audit
  commands 3). Section 5 assigns them.

## 1. Legacy library modules and their importers

Not imported by `ZigLean.lean` (proof-only), not by Air2Lean (exe/lib) and not by any script at run time. Importers are
Lean files in `ZigLean/`, `Proofs/`, `tests/`, `tools/`, `tutorials/`, plus names in the files listed below.
Direct importers on main, minus the 16 done files:

| module | direct importers left |
| --- | --- |
| Sep/Triple (Triple, `pts`, `arr`, `copyItems`) | Automation, Block, Discard, Loop, Try, Core/Res, tools/Assurance |
| Sep/Total (TotalTriple, Returns, TotalTripleIn) | Lists/Sep, AddrReuse, AllocSpec/{Norm,Region}, Bounded, Core/Logic (until bridge), Mmap, Step, Witness, tools/Assurance; transitively 200 files (strength-log via Full.Strength) |
| Sep/Loop | Sep.lean, Cost, Total |
| Sep/Block (`Mem.SameThreads`) | Conc/Own, Sep.lean, Alloc, Base/Ops, Core/Triple, resize-remap/Check |
| Sep/Alloc | Sep.lean, AddrReuse, Cost, Mmap, Owned, Remap, Sentinel, allocation-policy/Check |
| Sep/{Owned,ArenaClient,RawAlloc,Remap,Sentinel,SentinelRealloc} | each other, Sep.lean, allocator-identity/{Check,Kernel}, sentinel-realloc/Check, resize-remap/Kernel, byte-sentinel/Check |
| Sep/Cost, Bounded | Lists/Cost, Lists/Bounded, Witnesses/Sep, claims/Fixture, tools/Assurance |
| Sep/AllocSpec (+Wrap, Wrappers, Dispatch) | each other, Alloc/AllocSpec, Iface/Dispatch, alloc-fba/{Bridge,Fba}, PageObstruction |
| Sep/AllocSpec/{Region,Ops,Norm} | **kept as base**: Full/{AutoRules,Reclaim,Region,Malloc}, Wrappers; they import Total/Block and hold legacy `TotalTriple` rules (strip) |
| Sep/Witness, Conc/Witness | Lists/Sep, Witnesses/{Sep,Conc}, claims/Fixture, RwLockContract, SnapshotCache (Conc/Unroll and Proofs/Threads/Disjoint moved to Conc/RunResult, L12) |
| Sep/{Try,TryAlias,Discard,Step,Automation,Mmap(Sep),AddrReuse} | Sep.lean, each other, Lists/Sep, Wrappers, tutorials/Controls (AddrReuse); Sep/Mmap: none |
| Conc/Own (TTriple) | Conc/Csl, Conc/Witness, claims/Fixture, tools/Assurance |
| Conc/Csl (TlsLemmas and Transfer deleted, Detach off it, L12) | Conc/Lock |
| ZigLean/Sep.lean (umbrella) | Lists/Sep, Witnesses/Sep |

Non-Lean references that must be edited in the deletion lanes: `.github/workflows/ci.yml` (about 20 `lake build` lines
name `ZigLean.Sep.{Automation,Total,Cost,Bounded,Step,AllocSpec*,Mmap,Try,Discard,Loop}` and `ZigLean.Conc.{Csl,TlsLemmas}`),
`assurance/claim-heads.json` (heads at Sep.Triple, Sep.Total, Sep.Bounded, Conc.Own), `assurance/policy.json`,
`assurance/premises.json`, `assurance/register/{L04,M05,P01,P06}.md`, `scripts/mutate.sh` (comment on Csl),
`scripts/proof-framework.py` (regexes), `tests/roadmap/{alloc-fba,alloc-translated,allocation-policy,allocator-identity,
byte-sentinel,claims,resize-remap,sentinel-realloc,thread-locals}/check.sh|static.py|mutant.sh`,
`tests/roadmap/proof-framework/test_proof_framework.py`, `tests/roadmap/thread-tuples/mutation-tests.py`.

## 2. Totals and blocker counts (80 remaining files)

Codes: NONE (plain migration or deletion), TOOL (gate/claims tooling, no proofs), TICK (tick-cost model), D2 (hand-written
allocator model to retire), ENG (fsym engine gap), CONC (CTriple/WP/seen-floor), STAY (strength-log: stays, compiled
against legacy defs, until the final PR).

| blocker | files | which |
| --- | --- | --- |
| NONE | 20 | Lists/Sep, Controls, Sep/{AddrReuse,Mmap,Try,TryAlias,Discard,Step,Automation}, Sep.lean, 3 strength relocations, Base split (Full/{Res,Triple,AllocSpec,Dispatch}, AllocSpec/{Region,Ops,Norm}) |
| TOOL (gate/claims/witness tooling) | 9 | Full/{Ghost,Tame,Logic}, Assurance, Fixture, Witnesses/{Sep,Conc}, Sep/Witness, Conc/Witness |
| TICK | 4 | Lists/Bounded, Lists/Cost, Sep/Bounded, Sep/Cost |
| D2 (hand-written allocator / std model) | 19 | Sep/{Alloc,Owned,RawAlloc,Remap,Sentinel,SentinelRealloc,ArenaClient}, 7 model tests, Sep/AllocSpec, Wrap, Wrappers, Sep/Dispatch, alloc-fba/Bridge |
| ENG (fsym engine rows #12 realloc, #20 atom arithmetic, FBA reset design) | 2 | alloc-fba/{Fba,Client} |
| OTHER | 1 | alloc-translated/PageObstruction (obsolete finding, becomes a doc record) |
| CONC (CTriple/WP, seen-floor, Impl instances) | 13 | 10 Sync/Threadsync clients, Conc/{Own,Csl,TlsLemmas (deleted)} |
| STAY (strength-log / last-PR core) | 12 | 8 strength-log files + Sep/{Triple,Total,Loop,Block} |
| total | 80 | |

Class (approximate): strength-log 8 (stay until the final PR), proofs about 19 (Lists 3, sync/threadsync 10, alloc-fba 3, relocations 3), tests 9 (7 model checks, Fixture, PageObstruction), tutorial 1 (Controls), tools 3 (Assurance, Witnesses/Sep, Witnesses/Conc), the rest (about 40) library modules.
Effort by lane: S lanes L1, L2; M lanes L3, L4, L7, L9; M-L lane L5; L lanes L6, L8, L10, L11, L12.

## 3. Lanes (parallel inside a group, easiest first). Lanes in one group touch disjoint files.

Group 1 (start now, independent)

### L1. Gate hygiene (S, 1 agent, 1 day). Blocker TOOL.
| file | what | uses | blocker | eff | class |
| --- | --- | --- | --- | --- | --- |
| ZigLean/Sep/Core/Ghost.lean | ghost-resource FTriple rules | none (listed through `import Full.Triple`) | TOOL false positive | S | library |
| ZigLean/Sep/Core/Tame.lean | `Tame` (program keeps layout) | none (same false positive); the `tame` tactic is deleted (L16) | TOOL | S | library |
| ZigLean/Sep/Core/Logic.lean | `FLogic`, `FReturns`, FTotalTriple | `Sep.Total` import + `TotalTriple` until fold-delete-bridge; false positive after | TOOL (after fold chain) | S | library |
Work: strip `import` lines in the name scan; extend `LEGACY_MODULES` to the Conc cluster (maintainer approval, adds 10
entries, section 1); re-run `--write`. Also decisions memo (section 7).
Deletable after: nothing.

### L2. Strength examples out of finished proofs (S each, 1 agent, 1 day). Blocker NONE.
| file | proves | legacy pieces | eff | class |
| --- | --- | --- | --- | --- |
| tests/roadmap/dispatch-templates/TokenizerProof.lean | total correctness of `countTokens` (labelled switch) with fsym | `TotalTripleIn` strength example | S | proof |
| tests/roadmap/loop-tactics/nested/Proof.lean | nested loops by fsym | `TotalTriple`, `TotalTripleIn` strength example | S | proof |
| tests/roadmap/vcs/Extract.lean | memory VCs = FTotalTriple contracts (addTo, swap, ...) | `TotalTripleIn` strength examples | S | proof |
End state: move the examples into new `tests/roadmap/strength-log/{DispatchTemplates,LoopTactics,Vcs}.lean` (class pre-approved);
the three proof files leave `legacy_users`. Also needed for 3 more files with the same pattern checked in section 6 (none found).
Deletable after: nothing.

### L3. Sep/Base split (M, 1 agent, keystone, 4-5 days). Blocker NONE. Must be ONE owner (same Base files).
Create `ZigLean/Sep/Base/*` (Plan A): vocabulary only, no judgment: `pts`/`arr`/`copyItems` + `_run` lemmas (from Sep/Triple),
`Mem.SameThreads` (Sep/Block), `RawVTable/AllocInv/granted/keepsPrefix/allocPost/resizePost/remapPost` and the pure
`Logic` record (Sep/AllocSpec), `VTableFns/dispatch/vtR` (Sep/AllocSpec/Dispatch, used by Iface/Dispatch), `mapping` if still
needed by Os/Mmap.
| file | what it holds | change | eff | class |
| --- | --- | --- | --- | --- |
| ZigLean/Sep/Core/Res.lean | FAssn resources (1860 lines) | `import Sep.Triple` -> Base | S | library |
| ZigLean/Sep/Core/Triple.lean | FTriple, Tame, Holds (1195) | `Sep.Block` -> Base (`SameThreads`); `ofTriple` already gone with fold-delete-bridge | S | library |
| ZigLean/Sep/Alloc/AllocSpec.lean | FAllocSpec, FAllocInv | `import Sep.AllocSpec` -> Base vocabulary | M | library |
| ZigLean/Sep/Iface/Dispatch.lean | CAllocSpec, FnSpec dispatch | `AllocSpec.Dispatch` vocabulary -> Base | S | library |
| ZigLean/Sep/Base/Region.lean | region algebra (kept) | `Sep.Total` import; strip legacy `TotalTriple` rules (Alloc/Region has the native ones) | M | library (kept) |
| ZigLean/Sep/Base/Ops.lean | region ops (kept) | `Sep.Block` import; strip `TotalTriple` rules | M | library (kept) |
| ZigLean/Sep/Base/Norm.lean | `gen_norm` normalization (kept) | `Sep.Total` import; `gen_norm` tactic -> `fsym_norm` (legacy tactic entry) | S | library (kept) |
Risk: AllocArena.Core, Alloc/Reclaim and AutoRules import Region/Ops/Norm and are owned by arena/engine lanes; the split moves
names, not statements (re-export shim until Group 3). Run alloc-arena, sep-auto, sep-full, alloc-fba checks.
Deletable after: nothing yet, but **no file under `Sep/Full/` imports a legacy module any more.**
L3 RESULT (codex/sep-base, 2026-10-14): Base = Sep/Base/{Pts,Block,Alloc}. No re-export shim: legacy Sep/Triple and
Sep/Block import Base and keep only the judgment. Region/Ops/Norm TotalTriple rules moved into legacy Sep/AllocSpec.lean
(deletion plan: go with Sep/AllocSpec in L6, stage D-b). AllocInv/granted/*Post/Logic stay in legacy Sep/AllocSpec (Full
uses FAllocInv; Logic.ofTotal is a TotalTriple field). gen_norm deleted (alloc-fba uses `simp only [fsym_norm]`).
Remaining Full -> legacy imports are the Conc cluster only: Full/{ThreadOwned,ThreadTls,ThreadFacts,LockWord} (L12).

Group 2 (after Group 1 L3; independent lanes)

### L4. Lists + dead-end modules (M, 1 agent, 4 days). Blocker NONE (lists-append landed).
| file | what | uses | eff | class |
| --- | --- | --- | --- | --- |
| Proofs/Lists/Sep.lean | `push_spec`, `reverse_spec`, `freeAll_spec` over `create(Node)` (321) | `Triple`, `TotalTriple`, `sep_step(s)`, Sep.Witness | M | proof |
| tutorials/memory-safety/Controls.lean | refuted clients (push/freeAll/sum buggy) | AddrReuse facts, builds Proofs.Lists.Sep | M | tutorial |
| ZigLean/Sep/AddrReuse.lean | legacy `Triple.withPlacement` | Alloc, Total | S | library (delete) |
| ZigLean/Sep/Mmap.lean | legacy mapping rules (821) | Alloc, Total | S | library (delete; Os/Mmap native on fold-mmap) |
| ZigLean/Sep/Try.lean, TryAlias.lean, Discard.lean | pointer-try / discard ownership (native in Mem/Try) | Triple | S each | library (delete) |
reverse/sum are done in Proofs/Lists/Linked (full-state). push/freeAll need an Allocator-parameter proof: lists-append's
`CAllocSpec` = 4 FnSpecs + generic bridge provides it. The strength example for each theorem goes to `strength-log/ProofsLists.lean`
(exists). Controls: restate the three refuted clients with FTotalTriple/negative controls (Main/Negative/Solution already moved).
Done (chore/l4-controls): the refutations are of the tutorial client's two properties (`NoIllegal`, `NoLeak`, `Proofs/Lists/Client.lean`), each by one run inside
their premises (the translated `PageAllocator`, the program's start memory holding the precondition), evaluated by the kernel
once `writeBytes` shared its unchanged list suffix (engine ledger #77); `tests/roadmap/alloc-translated/ListsPage.lean`, checked by its check.sh.
The loop runs unfold the generated code and `Zig.loop` with the `zig_run` simp set before the kernel runs them; no `unroll_solo`.
**Deletable after L4:** Sep/AddrReuse, Sep/Mmap, Sep/Try, Sep/TryAlias, Sep/Discard (prune Sep.lean; drop CI lines 1845, 1870).

### L5. Hand-written allocator models, D2 (M-L, 3 agents in parallel). Blocker D2.
5a Sentinel/realloc chain: Sep/{Sentinel,SentinelRealloc,RawAlloc,Remap} + tests byte-sentinel/Check, sentinel-realloc/Check, resize-remap/{Check,Kernel}.
5b Owned/arena: Sep/{Owned,ArenaClient} + allocator-identity/{Check,Kernel}.
5c Alloc/policy: Sep/Alloc + allocation-policy/Check.
| file | proves | legacy pieces | eff | class |
| --- | --- | --- | --- | --- |
| Sep/Sentinel.lean (81) | `allocSentinel` owns n+1 bytes | Triple, Alloc | M | library (delete) |
| Sep/SentinelRealloc.lean (441) | byte realloc / sentinel realloc owns `remapBytes` | Triple | M | library (delete) |
| Sep/RawAlloc.lean (252) | raw vtable interface contracts (M04) | Triple | M | library (delete) |
| Sep/Remap.lean (231) | remap whole-block facts | Alloc | S | library (delete) |
| Sep/Owned.lean (281) | cross-allocator free/reset (M01) | Alloc | M | library (delete) |
| Sep/ArenaClient.lean (386) | request-scoped arena client `session_spec` | Owned | M | library (delete; replaced by AllocArena Core + reset) |
| Sep/Alloc.lean (258 -> 141) | run lemmas of the hand-written heap, `Triple.freeSentinel` (L5c: rest retired) | Block | M | library (delete after L8, L5a, L4 users) |
| tests/roadmap/allocation-policy/Check.lean | executable regression of `AllocPolicy` | none (L5c: test-local `releaseAttempts`) | S | test (deleted 2026-12-17: the cases run over the translated page allocator, allocator-model.md step 5) |
| tests/roadmap/allocator-identity/{Check,Kernel}.lean | executable + kernel check of M01 client | ArenaClient | S, M | test |
| tests/roadmap/byte-sentinel/Check.lean, sentinel-realloc/Check.lean | executable regressions | Sentinel, RawAlloc | S each | test |
| tests/roadmap/resize-remap/{Check,Kernel}.lean | executable + kernel check of remap | Block, Remap | S each | test |
End state: executable checks stay (they test the `Mem` model); the helper defs they import (`releaseAttempts`, `sentinelBytes`,
`remapBytes`, `dupeBytes`...) move into `ZigLean/Mem/*` as plain defs (no triples); each retired theorem gets a documented
replacement over translated allocators/FAllocSpec or is listed as dropped in `docs/alloc-spec.md` "Retired claims" (register M01/M04/M05).
Kernel.lean files (`session_spec`) become full-state statements over the translated arena. ENG dependencies:
byte `realloc`/`allocSentinel` contracts need engine rows #12 and #20 (draft `scratch-alloc/w5-realloc-draft.lean`) and the translator
gap "mem.Allocator.allocSentinel rejected in translated 0.17 mode"; the arena replacement needs `arena-reset` + `arena-free-fsym` merged.
Deletable after 5a/5b: Sentinel, SentinelRealloc, RawAlloc, Remap, Owned, ArenaClient; after 5c AND L8: Alloc.
**L5a note (2026-10-15):** Sep/Sentinel, Sep/SentinelRealloc, Sep/RawAlloc, Sep/Remap deleted on
codex/l5a-sentinel. M04's sentinel invariant is restated over the translated code for every allocator:
`Interfaces.SentinelSpec` (`tests/roadmap/interfaces`, the open translation of
`tests/roadmap/sentinel-realloc/source.zig`, Zig 0.17.1/0.16.0/0.15.2/0.14.1, `fsym` from `CAllocSpec`);
allocSentinel by the wrapper contract `allocSentinel_spec` (alloc-fba) and `make_spec`; the raw vtable
contracts by the four `FAllocSpec` fields, the remap whole-block facts by `FAllocSpec.remap` of the translated
allocators. The byte-sentinel, sentinel-realloc and resize-remap Check/Kernel files import `ZigLean/Mem/Alloc`
only (std-mode regressions; `appendSentinel` is test-local). Engine row #21a cites the new workaround site.
**L5b note (2026-10-14, coordinator ruling):** Sep/Owned, Sep/ArenaClient, allocator-identity/Kernel deleted on
codex/l5b-owned; M01 (a) `Zig.node_granted` (`Core.granted_in_node` until 2026-12-24), (b) `ArenaSpec.reset_free_all_frame` (tests/roadmap/alloc-arena; since 2026-12-21 `Code.reset_free_all_frame`, once for every translation).
(c) session_spec & co. = "replaced (pending)". **Planned lane (not started):** ONE generic session client over
`FAllocSpec` + a `ResetLedger` reset (translated Zig client, proved once for every allocator meeting both), instances:
FixedBufferAllocator after codex/fba-reset-ledger merges; patched arena after its `alloc` is proved (wpts headers).
Blocker for the arena instance: stock arena has no `alloc` (`not_fallocSpec_arena`, O-E/O-B), patched `alloc` unproved.
**L5c note (2026-10-15):** `AllocPolicy.asOracle`, `allocDenied_asOracle`, `rawAlloc_asOracle` moved to `ZigLean/Mem/AllocLemmas`
(model vocabulary), plus `mapDenied_asOracle` (`Os/MmapRun`) for the translated allocators' `mmap`/`mremap`; the
translated page allocator runs under list/oracle/cap policies with several failures (`alloc-translated/AllocTranslated/Eval.lean`).
`Triple.create`/`destroy` (+ witnesses) and `releaseAttempt(s)_run` deleted (alloc-spec.md "Retired claims").
allocation-policy/{Check,Oracle} keep `releaseAttempts` as a test-local def; Check leaves `legacy_users`.
**Legacy-to-retire remainder:** `Sep/Alloc` keeps only `rawAlloc_run`, `heapBlock_access`, `rawFree_run`, `poisonFree_run`,
`newBlock`, `create_run`, `Mem.heap_allocs` and `Triple.freeSentinel`, for its legacy users: Sep/Cost + Proofs/Lists/Cost (L8),
Sep/{Sentinel,SentinelRealloc,RawAlloc,Remap} (L5a; gone). Deletion plan: the PR that removes
the last of these users deletes `Sep/Alloc` (and its `ZigLean/Sep.lean` import, `assurance/premises.json` entry and
`proof-framework.json` row). Nothing new may import it.

### L7. Witness and claims tooling (M, 1 agent, 3-4 days). Blocker TOOL.
| file | what | uses | eff | class |
| --- | --- | --- | --- | --- |
| ZigLean/Sep/Witness.lean (74) | `Admit`/`Live` witnesses for `Triple` | Total | S | library (delete) |
| ZigLean/Conc/Witness.lean (72) | `TLive` for TTriple | Conc.Own, Sep.Witness | S | library (delete; FTTAdmit/FTTLive exist in Core/Witness) |
| ZigLean/Witnesses/Sep.lean (229) | witnesses for Lists/Sep and Cost theorems | Sep, Witness, Cost | S | tool (delete) |
| ZigLean/Witnesses/Conc.lean (151) | witnesses for TTriple theorems | Conc.Witness | S | tool (delete; since L12 it stays as the legacy-free base witness module, see "Hidden users") |
| tests/roadmap/claims/Fixture.lean (271) | claim-strength classifier fixtures over `Triple`, `TotalTripleWithin`, `EventuallyReturns`, `TTriple`, `Wrapped` | Witness, Bounded, Own | M | test |
| tools/Assurance.lean (342) | imports every claim head so a module cannot shadow it | Triple, Total, Bounded, Own | M | tool |
End state for Fixture and Assurance (long-term, no loss of the anti-spoofing property): `claim-heads.json` keeps the legacy head names as
**reserved names** (no import needed) and `claims.py` rejects any theorem whose head resolves to a reserved or unknown name; Fixture is rewritten
against `FTriple/FTotalTriple/CTriple` heads plus reserved-name negatives. Order: Witnesses/* can only go after their users
(Lists/Sep in L4; TTriple clients in L9-L11), so L7 first removes the claim-head import dependence, then deletes witness modules as users disappear.
Deletable after: Sep/Witness (after L4, Fixture), Conc/Witness (after Fixture, Witnesses/Conc, RwLockContract, SnapshotCache in L9).
**L7 step 1 (codex/claims-reserved, 2026-10-14):** claim-heads.json `reserved` holds the 8 legacy head names. claims.py rejects them by name and blocks them in hypotheses. tools/Assurance.lean imports only the Full heads. Fixture uses the Full heads plus 3 Conc.Total spoofs, approved by the coordinator 2026-10-14. Fixture, tools/Assurance and `Wrapped` leave the ratchet. No witness module was deleted, because every candidate still has users:
- Sep/Witness: Proofs/Lists/{Append,Sep}.lean, Conc/Witness, Witnesses/Sep.
- Conc/Witness: Proofs/Sync/{RwLockContract,SnapshotCache}.lean, Proofs/Threads/Disjoint.lean, Conc/Unroll.lean, Witnesses/Conc.
- Witnesses/{Sep,Conc}: the companions of the Sep/* and Conc/* library lemmas, so they go with those modules (D-c, D-d).
Witnesses/{Mem,VC} are not legacy. L7 step 2 deletes Sep/Witness after L4, and Conc/Witness after L9 and L12 (Disjoint, Unroll). The claim `bound` and under-premise mechanisms have no registered head now. They are tested through the spoofs in a test-only registry. If L8 ends up with no bounded head, the final PR removes them.
**L7 step 2 (chore/l7-witness, 2026-10-16):** a companion of a rule whose head is reserved backs no claim (claims.py rejects the head whatever its witnesses), so the companions of the `Triple`, `TotalTriple` and `TTriple` rules (and `alloc_next`) are deleted ahead of their rules; their statements end in the legacy `Admit`/`TAdmit` telescopes and cannot be restated with `FAdmit`/`FTTAdmit`. The companions of non-legacy lemmas stay: `alloc_run_eq` and `remapByteBuffer_{default,inPlace}_run` move to Witnesses/Mem, the protocol, lock-state and word lemmas stay in Witnesses/Conc. Result:
- Sep/Witness: deleted. Proofs/Lists/Cost imports `Mem.Witness` (it used only `mem1`, `p0`, `blk`), Conc/Witness imports `Sep.Full.Witness` and loses `TAdmit/TLive.of_empty` (no users).
- Witnesses/Conc: no legacy import or name left, out of the ratchet.
- Witnesses/Sep: keeps only the `LoopRuns.run` companion; it goes with Sep/Cost in L8.
- Conc/Witness: still used by Proofs/Sync/RwLockContract.lean (`TAdmit/TLive.mem1`; L11, #395). It goes with that file. The run readers `okVal`/`errOf` moved to the non-legacy `Conc/RunResult` (L12), so Proofs/Threads/Disjoint.lean and Conc/Unroll.lean left the ratchet.

Group 3 (needs design or engine work; start the design now, implement as unblocked)

### L6. Allocator wrappers and the FBA client (L, 2 agents). Blocker ENG + D2.
| file | proves | legacy pieces | blocker | eff | class |
| --- | --- | --- | --- | --- | --- |
| Sep/AllocSpec.lean (218) | `AllocSpec` judgment over a `Logic` | Triple, TotalTriple | D2/judgment (vocabulary moved in L3) | S | library (delete) |
| Sep/AllocSpec/Wrap.lean (188) | `Wrap.*` hand-written step semantics of std `mem.Allocator` wrappers | AllocSpec | D2 (hand-written std model) | M | library (delete) |
| Sep/AllocSpec/Wrappers.lean (746) | wrapper contracts for any `AllocSpec` (`sep_from`, `tame_prim`) | Wrap, Automation | D2 | M | library (delete; Alloc/Wrappers is the native one) |
| Sep/AllocSpec/Dispatch.lean (158) | vtable dispatch, `vtR` | Wrappers | D2 (vocabulary to Base in L3) | S | library (delete) |
| tests/roadmap/alloc-fba/AllocFba/Fba.lean (1268) | translated FixedBufferAllocator meets `AllocSpec` | Dispatch, TotalTriple (146) | ENG #12 realloc contract, #20, FBA reset design (ResetLedger second instance) | L | proof (deleted, #567) |
| tests/roadmap/alloc-fba/AllocFba/Client.lean (691) | `fba_client` returns OOM code or `v+v+(v+1)`, realloc keeps prefix | TotalTriple (89), `sep_from`, TotalTripleIn | ENG (same), `roomFor` full-state form | L | proof (replaced by the full-state `Client.lean`, #567) |
| tests/roadmap/alloc-fba/AllocFba/Bridge.lean (161) | translated wrappers = `Wrap.*` | Wrap, Dispatch, Norm; tactics `bridge_norm`, `bridge_close` | D2: disappears when Client is proved over the translated wrappers (alloc-param lane) | M | proof (deleted, #567) |
| tests/roadmap/alloc-translated/PageObstruction.lean (193) | why the legacy `AllocSpec` cannot hold for the page allocator | AllocSpec, Triple | OTHER | S | test |
End state: FBA and Client move to `FAllocSpec`/`CAllocSpec` (lists-append's four `FnSpec`s) with the translated `Allocator` code walked
directly (no `Wrap.*` model); `Bridge.lean` and the `bridge_*`/`pure_norm` tactics are deleted. PageObstruction becomes a doc record
(`docs/alloc-page.md`, the obstruction is what motivated FAllocSpec) plus a kernel-checked counterexample if one is wanted; it cannot stay compiled
after `AllocSpec` goes, so it is deleted in the same PR as AllocSpec with the finding preserved in the docs.
Deletable after L6: Sep/AllocSpec, Wrap, Wrappers, Dispatch, Automation (and Step once L4 is in).
**L6 status (2026-10-15, codex/l6-wrappers):**
- Sep/Step is deleted. After L4 nothing imported it.
- ENG #12, #20, #20a and #28 are closed. FBA's `FAllocSpec` and reset ledger are in
  `AllocFba/Full.lean`. The generated wrappers are proved over `FAllocSpec` by `fsym` in
  `AllocFba/Wrappers.lean`, with no `Wrap.*`. Bridge and `Wrap.*` are left only for Client.
- Remaining blocker: `Client.client_spec` begins with a stack push (`allocStack 24 8`), and the
  full-state logic has no total stack push yet. The `sp` token rules are stack-region PR5 and
  belong to the stack lane.
- Approved restatement (coordinator 2026-10-15): the precondition takes
  `sp 0 S D ⋆ ⌜D + stackCharge 24 8 ≤ S⌝` in place of the start-memory premise `allocOk`. The
  strength example derives the token from the program-start adequacy (`Core/Init`), and the log
  records the change as "premise → resource".
- Automation's only importer left is Sep/AllocSpec/Wrappers, so it goes with D-b.
- `PageObstruction.lean` no longer imports the legacy logic: the heap-only negative theorem is
  recorded in `docs/alloc-page.md`, while the equal-heap counterexample and allocation outcomes
  stay kernel-checked in the fixture, alongside its real-run executable guards.

**L6 status (2026-11-04, claude/l6-fba-client, #567):**
- `AllocFba.Client.client_spec` proves the translated client through the generated wrappers'
  contracts over `FBA.fallocSpec`, walked by `fsym`; the stack push is the `sp` token resource
  (premise → resource, as approved). `client_start` derives the token and the buffer's parts from
  the actual program start (`FTotalTriple.run_init_stack_claims`): the strength example.
- Engine rules it needed, as general `fsym` rules with sep-auto regressions: a token does not fix
  the bytes of the region whose size it names (#578, `sizedRegionBytes`/`sizeField`), a block
  variable equal to a value is that value (#585, `unifyBlocks`), a literal pointer is restated
  from the region that holds it (#604) and reads through stores and kept prefixes (#605).
- Bridge, the legacy Client and Fba are deleted, with the `bridge_close`/`bridge_norm`/`pure_norm`
  tactics. Sep/AllocSpec, Wrap, Wrappers, Dispatch (and Automation) have no importer left: stage
  D-b deletes them next (their `legacy_users` rows in `assurance/proof-framework.json`).

**L6 stage D-b (2026-11-04, claude/l6-db-allocspec):** Sep/AllocSpec, Sep/AllocSpec/{Wrap,Wrappers,Dispatch}
and Sep/Automation are deleted, with the judgments `AllocSpec`, `AllocInv`, `Logic` and the tactics
`sep_from`, `tame_prim`, `sep_frame`, `sep_normalize` (`legacy_users` 36 → 31). The base vocabulary
Sep/AllocSpec/{Region,Ops,Norm} stays (L3: it imports only Sep/Base; `proof-framework.py` does not
count it as legacy). L6 is done.

### L8. Tick-cost model (done).
| file | proves | legacy pieces | eff | class |
| --- | --- | --- | --- | --- |
| Proofs/Lists/Bounded.lean | restated: `sum_not_within`, `sum_loop_not_within` (tight), `sum_steps` (exactly `xs.length+1` steps, the sum, the frame untouched and the list in the final memory: `sum_cost`'s value and memory conjuncts) | none | done | proof |
| Proofs/Lists/Cost.lean | deleted: exact loop counts restated (`sum_cost`: `Lists.Linked.sum_exact`, `sum_steps`; `freeAll_cost`'s loop-step count: `Lists.Alloc.freeAll_exact`, `freeAll_steps`, for every allocator); `append_run` restated for every allocator (`Lists.Append.append_spec`, checked against the 0.15.2, 0.16.0 and 0.17.1 translations by `tests/roadmap/interfaces/check.sh`); allocation counts (`push_cost`, `pushAll_cost`, `append_capacity`, `freeAll_cost`'s freed blocks) retired (`docs/alloc-spec.md`) | — | done | proof |
| ZigLean/Sep/Bounded.lean | deleted (`TotalTripleWithin` reserved in `assurance/claim-heads.json`) | — | done | library |
| ZigLean/Sep/Cost.lean | deleted (`Mem.SameAllocs`, `LoopRuns`) | — | done | library |
The translator puts a `Zig.tick` at every loop-body run and recursive entry (#562); the cost rules are `ZigLean/Sep/Core/Cost.lean`
(#568). Sep/Bounded, Sep/Cost, Sep/Alloc, the umbrella `ZigLean/Sep.lean` and Witnesses/Sep are deleted.
Conc.Total (`EventuallyReturns`, `ReturnsWithin`) still needs the same mechanism with turn credits (L12).

### L9-L11. Concurrent clients (CONC). Fixed ruling: no new `*Impl` until fsym WP mode (#290, merged) and seen-floor.

PR397 supplies the permanent frame/floor transport foundation: `AMap`,
`Word.ownPos`/`Fresh`, actual-operation callbacks and Event Fresh preservation.
The multi-waiter prerequisite remains open. Event still needs sufficient-count
selected wakes; Condition needs general admission/accounting, finite support and
liveness. The existing singleton implementation contracts are preserved, so this
foundation alone does not release the L10/L11 implementation gate.

**Gate released (maintainer decision 2026-11-03).** `SemImpl` (L10) and `RwLockImpl` (L11) are
built like `MutexImpl`/`CondImpl`; `RwLockImpl` sits on `SemImpl`. WaitGroup's setter, which sets
its event after leaving the lock's protocol, takes its existence from its resumption
(`Proto.Safe`), so the word rules need no lock place for it. Ledger
[`l11-waitgroup-rwlock-impl`](engine-ledger.md).

Common recipe (as Handoff on handoff4): statements verbatim, `CTriple`/`FOwned` + Full/Lock/Mutex/Cond/Event `*Impl`, thin walks over
`Proofs/Shared/Handoff/*`-style generic protocol lemmas, `fsym` WP mode, one strength note (none: these are `∀ schedule` theorems, not triples), Native/aarch64/0.17 check rows
of the old fixture. Premise of the old files: they use `TTriple` only via `WP.liftM_owned (TTriple.load …)`, hand `unroll_sched`, and the legacy `Conc/Lock` library.

L9 Mutex-based clients (M each, 1 agent, 1 week). Existing `MutexImpl`/`IoMutexCode`/`Proofs/Sync/Contracts` suffice.
| file | proves | eff | class |
| --- | --- | --- | --- |
| Proofs/Sync/Mutex.lean (970) | `mutexCounter` = 4 under every schedule, no race/deadlock (Io.Mutex, 0.16) | M | proof |
| Proofs/Threadsync/Mutex.lean (149) | same, `Thread.Mutex` (0.15.2) | M | done: client of `MutexImpl` over the code structure `ThreadMutexCounterCode` (`Proofs/Shared/MutexCounter/ThreadCode.lean`), 0.14.1 cases in `MutexCases.lean` |
| Proofs/Sync/SnapshotCache.lean (803) | reader sees consistent snapshot (`MutexContract`), `cache_spec`/`cache_safe`; imports Conc.Witness | M | proof |
| Proofs/Sync/RwLockContract.lean (217) | restricted shared-lock contract adapter (`ProtectedFacts`); imports Conc.Witness | M | proof |

L10 Condition/semaphore clients (L, 1 agent, 2 weeks): needs a `SemImpl` on `FCond`+`MutexImpl` with multi-waiter support after seen-floor; no new implementation before it lands.
| file | proves | eff | class |
| --- | --- | --- | --- |
| Proofs/Sync/Semaphore.lean (2916) | `Sem.wait_spec`/`post_spec` of translated Io.Semaphore; `Sem.Fits` | L | proof |
| Proofs/Sync/SemCounter.lean (1482) | `semaphoreCounter` = 4 under every schedule | M | done: client of `SemImpl` (`Proofs/Sync/SemCounter/*`, `ioSem`); completes by kernel evaluation (#648) |
| Proofs/Sync/Mailbox.lean (1173) | producer/consumer, result 34 | M | done: client of `SemImpl` for every implementation (`Proofs/Sync/Mailbox/*`, `ioSem`), `mailbox_spec`/`mailbox_safe` verbatim; completes by kernel evaluation (#643) |

L10's remaining semaphore migration and native contract blocker are tracked by ledger `l10-native-lock-step-contract`.

L11 RwLock and WaitGroup (L, 1-2 agents, 3 weeks): need `RwLockImpl` (readers/writer, state word) and `WaitGroupImpl` + Event; seen-floor lifts the one-waiter limit.
| file | proves | eff | class |
| --- | --- | --- | --- |
| Proofs/Sync/RwLock.lean (4707) | `rwLockRead` result in {2,12,22}, safe; `Sem.Spec` legacy judgment | L | proof |
| Proofs/Sync/RwLockSnapshotPair.lean (224) | snapshot-pair client of the RwLock contract (0.16/0.17 tree) | M | proof |
| Proofs/Threadsync/WaitGroup.lean (3561) | `waitGroup` result 2 under every schedule (Thread.WaitGroup + ResetEvent + Mutex, 0.15.2) | L | done: client of `MutexImpl` (`threadMutex`) and `EventImpl` (`resetEvent`) (`Proofs/Threadsync/WaitGroup/*`), `waitGroup_spec`/`waitGroup_safe` verbatim; the whole `Tally` read by `FLock.Inv.loadMem`; completes by kernel evaluation (`waitGroup_completes`, in every 0.15.2 translation) (#640, #675) |

Remaining shared-prefix and holder proof copies are tracked in [engine ledger #76](engine-ledger.md).

### L12. CSL layer retirement (L, CSL agent, after L9-L11 and the D-WP decision). Blocker CONC.
| file | what | uses | eff | class |
| --- | --- | --- | --- | --- |
| ZigLean/Conc/Own.lean (408) | `TTriple` thread-local heap triple, `TTriple.{load,store,alloc,free,storeAt,..}` | Block | M | library (delete) |
| ZigLean/Conc/Csl.lean (537) | `Owned` parts of the heap, `Owned.{step,fork,join,keep,start,shrink,add}`, `WP.liftM_owned` | Own | L | library (delete or re-state over FOwned) |
| ZigLean/Conc/TlsLemmas.lean (629) | `TTripleIn`, TLS lemmas | Csl | M | library (deleted: Leak used nothing from it; Thread/ThreadTls is native) |
Consumers to move first (invisible to the ratchet today, listed by L1): Conc/{Detach,Lock,Transfer,Unroll}, Full/{ThreadOwned,ThreadTls}, Proofs/Threads/Disjoint,
spawn-failure/Runtime, thread-tuples/ThreadTuples/Proofs (`unroll_sched` tactic, legacy `Lock/Fits/Step`).
Open decision D-WP: `Proto.WP` is `legacy-to-retire` in the ratchet but all migrated sync proofs (Handoff, Counter) use it with FOwned. Recommended: the maintainer re-statuses
`Proto.WP` as `target` (it is the all-schedules adequacy engine under `CTriple`, with fsym WP mode as its backend), and retires only `TTriple`, `Owned`, `TlsLemmas`, `Conc.Lock`, the Conc specs
(`MutexSpec` ...; deleted, L21) and `Conc.Total`. Without this decision L12 has no end state.

### L13. Final deletion (see section 4)
| file | role at the end |
| --- | --- |
| ZigLean/Sep/Triple.lean (453) | `Triple` judgment (strength examples need it); vocabulary already in Base |
| ZigLean/Sep/Total.lean (167) | `TotalTriple`, `Returns`, `TotalTripleIn` |
| ZigLean/Sep/Loop.lean (127), Block.lean (239) | loop rules / `SameThreads` (Total imports Loop) |
| ZigLean/Sep/Step.lean (541), Automation.lean (113) | `sep_*` tactics (delete in Group 3 once L4 and L6 are in; they have no strength dependency) |
| ZigLean/Sep.lean (12) | umbrella: shrink with every deleted module, delete last |
| tests/roadmap/strength-log/*.lean | off `legacy_users` (#497 and part 2): each legacy statement is written out as the body of the legacy definition (`TotalTripleIn Mem.FSeqPlain P c Q`, `Triple P c Q`) and proved by `Core/Strength` as before, so no file imports `Sep/{Triple,Total}`; the files stay until the final PR |

**L13 step 1 (2026-11-05, #655): Sep/Total and Sep/Loop deleted** (`legacy_users` 17 → 15), with the
judgment entries `TotalTriple`, `TotalTripleIn` and `Returns`. No Lean file imported Sep/Total, and
only Sep/Total imported Sep/Loop. Decision 4 (keep them compiled until the final PR) served the
strength check; that check no longer needs them, because the strength log writes each legacy
statement out (#497) and `Core/Strength` imports neither. The definitions the strength log
unfolds are last present in `ZigLean/Sep/Total.lean` at 6672f4058. The claim heads
`Zig.TotalTriple` and `Zig.Returns` stay reserved names ([claim-strength.md](claim-strength.md)),
so guaranteed-return still needs `FTotalTriple` or `FTTotalTriple`.

## 4. Final deletion PR (stages)

Stage D-a (after L4): delete Sep/{Try,TryAlias,Discard,Mmap,AddrReuse}. Done (#353, #365).
Stage D-b (after L6): delete Sep/AllocSpec* (Wrap, Wrappers, Dispatch, AllocSpec), Automation, Step; `sep_*`, `sep_from`, `tame_prim`, `sep_frame/normalize` tactic entries go.
Stage D-c (after L5, L7, L8): delete Sep/{Alloc,Owned,RawAlloc,Remap,Sentinel,SentinelRealloc,ArenaClient,Cost,Bounded,Witness}, Witnesses/Sep.
Stage D-d (after L9-L12): delete Conc/{Own,Csl,TlsLemmas,Witness,Lock,LockBase,LockRules,Word,WeakWord,Unroll,Total,Spec/*,TimedBudget} (not Witnesses/Conc: it stays, see "Hidden users")
(its witnesses of base lemmas move to a base witness module; Transfer is already deleted; Detach and Share stay, off the legacy layer, L12).
Done for Conc/{Own,Csl,TlsLemmas,Witness,Lock,LockBase,LockRules,Word,WeakWord,Unroll,Spec/*} (the chain's deletion, above); Conc/Total stays, its three judgments re-statused `target` as `Sched.run` outcome vocabulary (2026-11-25, section 5); Conc/TimedBudget stays as a library of `*_sound` theorems over the opt-in `TimedSched` interpreter, its two former allow-list entries renamed to the postconditions `SolverPost`/`BudgetPost` (2026-11-25).
Stage D-e = the **final PR** (needs the strength log). `Sep/{Triple,Block}.lean` are already deleted (the chain's deletion: no importer was left, and the strength log does not import them); steps 1 to 4 below are what is left, for the log and `Core/Strength`:
1. Run every `tests/roadmap/strength-log/*.lean` (the legacy statements, written out) and `Core/Strength.lean`; attach the output and the per-theorem precondition-delta table (D1) to the PR body.
2. Delete `tests/roadmap/strength-log/`, `Core/Strength.lean` (`toTriple_on`, `toTotal_on`), `Sep/{Triple,Block}.lean` (Sep/{Total,Loop} and `Sep.lean` are already deleted).
3. `assurance/proof-framework.json`: `legacy_users: []`, no `legacy-to-retire` judgment or tactic entries; `scripts/proof-framework.py` regexes and `test_proof_framework.py` reduced to the target set; `claim-heads.json` legacy heads become reserved names.
4. Acceptance (Plan A): (a) ratchet list empty and the extended regex finds nothing; (b) `git grep -wE "Triple|TotalTriple|TotalTripleIn|TTriple|TTripleIn|TotalTripleWithin|Returns"` outside `ZigLean/Sep/Base` (and docs) is empty; (c) full build of default targets + `Proofs` + `AssuranceTools`, no raised `maxHeartbeats` (`git grep maxHeartbeats` unchanged vs main); (d) `scripts/claims.py` shows no strength loss against the recorded inventory (re-record `docs/theorem-inventory.md`, `assurance/claim-heads.json`); (e) strength log attached; (f) `assurance/premises.json`, `docs/premises.md`, `assurance/register/{L04,M05,P01,P06,M01,M04}.md` updated, `scripts/register.py generate`; (g) ci.yml `lake build` lines and the `check.sh`/`mutant.sh` files of section 1 point at surviving modules; (h) docs mention no deleted module (`docs/sep-full-state.md`, `alloc-spec.md`, `proof-framework.md` migration table becomes history); (i) `scripts/regen.sh --pr`, `preflight.sh`, native Docker rows (x86_64 Rosetta, aarch64) of the parts touched (alloc-arena, alloc-fba, sync fixtures, thread-locals).

## 5. Per-item ownership of the legacy-status judgments/tactics outside `legacy_users`
* Sep.* judgments (`Triple`, `TotalTriple`, `Returns`, `AllocSpec`, `Logic`, `AllocInv`, `TotalTripleWithin`, `Live`, `Mem.SameAllocs`, `Mem.SameThreads`, `ArenaClient.Grows`): disappear with L3-L8 and the final PR (`SameThreads`, `AllocInv`, `Logic` survive as Base vocabulary and must then be re-statused `target` or renamed).
* Conc.* (`TTriple`, `TTripleIn`, `TLive`, `Lock*`, `Spec.*`, `Total`, `TimedBudget`, `Clock.StepIn`, `Lemmas.Grows`, `WP`): L12 + D-WP; `Conc.Total` also needs the L8 tick mechanism (`TimedBudget` has no judgment left: `Spec`/`WithinSpec` are now `SolverPost`/`BudgetPost`, postconditions). `Clock.StepIn` is deleted (2026-11-25, branch claude/legacy-last-stepin): its users were `FStepIn.of_stepIn`'s three callers (`returnAddress`, `stacksStep`, `FStepIn.ticked`), each a change of fields `FStepIn` does not read, now `FStepIn.of_same`; its own lemmas, `Mem.OwnsC/Owns/OwnsRC.frame` and `StepIn.afterAlloc` had no users.
* Proofs.Sync.{Semaphore,RwLock} local `Fits/Sem/Step/Sem.Spec`: vanish with L10/L11.
* Tests: `CancelSpec` (futures), `asm-wrappers Interp.Spec`, `FTripleCell/FTripleExact` (sep-full CX files), `Wrapped/FWrapped` (Fixture, L7): pure-result or counterexample fixtures; re-status as target when they are `FTriple` instances, or rewrite (needs maintainer approval for any status change). Rewritten 2026-11-25 (branch claude/legacy-last), statements definitionally unchanged: `Interp.Spec` was a data structure (one AIR `assembly` instruction), now `Interp.Insn`; `CancelSpec` was `cancelProto`'s result predicate in a `Proto.WP` statement, now written out like the file's other protocols'. Decided 2026-11-25 (maintainer): all three are re-statused `target` as test-only fixtures (`FWrapped` a negative test of the claims tool, `FTripleCell`/`FTripleExact` kernel-checked counterexamples about the old models). Before that, each was a maintainer decision: `FWrapped`, the claims tool's negative test that a wrapper definition does not inherit total strength (`fwrapped_total`, `test_claims.py`), where any rewrite stays a structural candidate; `FTripleCell` and `FTripleExact`, the old models' triples of one counterexample each (`cell_size_old`, `no_plain_atomic_triple`), which no full-state rule restates (they are about the old models). Writing them out in the theorem, as the strength log does (#497), would only hide the old triple from the gate. The options are re-status `target` as counterexample fixtures, or delete the counterexamples with their CI steps.
* Tactics: the 12 AllocArena.Core `arena_*` macros are gone (general `@[fsym]` rules, #388). `blkat_alloc` (Conc.Lemmas) is gone: its uses are term proofs over `BlkAt.alloc`/`BlkAt.afterAlloc` (L14). `tomega` (Spec.Count) is gone: its uses are `Nat` library lemmas (L18). `if_decl` (Threadsync.Variant) is gone: its blocks became `when_defined` blocks, the one translation gate (L18), which is deleted in turn: each version- or host-specific proof is one proof over a code structure with one instance per golden case (engine-ledger #case-family-enrollment, closed 2026-12-21). `unroll_sched` (Conc.Unroll) is gone: the `completes` run witnesses unfold the run's path with the `zig_run` simp set and let the kernel compute the run (`docs/proof-tools.md`; L17, #690, #697, which closed ledger rows `run-witness-loop-names` and 9h; the RwLock witnesses in #705), and `ZigLean/Conc/Unroll.lean` is deleted with its test; the `partial_fixpoint` group runs it checked are in tests/roadmap/proof-tools/SoloRun.lean by `unfold`. `within` (Full.Extent) is gone: its uses in AllocArena/Core, AllocArena/Reset and AllocFba/Full are `fsym_entail` on the `Within X P` goal (ledger rows 9g and 9, closed), and with it the last `tactic_uses` entries; `unroll_solo`, `conc_norm` and `tame` are deleted (L16). The module glue for pure/float/version-gated proofs (`Air2Lean.Sem` `mono_step/ok_step`, `Floatops` `fma_case/spec_case`, idle-loops `nn_step`) belongs to Codex task 17 (glue tactics, #439). None of it is in this plan's 80 files.

## 6. Execution order and critical path

```
Group 1: L1 (1d) ; L2 (1d) ; L3 (4-5d)                         [parallel; L3 gates all Full-free deletions]
Group 2: L4 (4d) ; L5a/b/c (1-2w, parallel) ; L7 (4d) ; L9 (1w)   [parallel after L3 (L9/L7 independent of L3)]
Group 3: L6 (2-3w, needs engine #12/#20/#28 + FBA reset) ; L8 (design now, impl 2-3w) ; L10 (2w) ; L11 (3w)
Group 4: L12 (1-2w) ; D-a..D-e
```
Critical path (longest, with unknowns): **CSL/seen-floor -> SemImpl -> Semaphore/SemCounter/Mailbox (L10) -> RwLockImpl/WaitGroupImpl + RwLock/WaitGroup (L11, about 8.4k lines) -> L12 CSL layer -> Conc cluster deletion -> final PR**
(about 8-10 weeks of one sync agent plus the CSL agent). Riskiest: **L8 tick model** (design not yet decided; blocks Sep/Cost, Bounded, Alloc, Lists/Bounded, Lists/Cost, Fixture heads and Conc.Total) and **D-WP** (a status decision without which L12 has no target). Third chain: engine rows #12/#20 -> FBA (Fba 1268 + Client 691 lines) -> L6 -> D-b, about 4 weeks, parallel to the others.
Quick wins (one week, 14 files out of the ratchet or retargeted): L1 (3), L2 (3), L3 (7), plus L4 deletions (5 library modules).

## 7. Decisions needed from the maintainer before the lanes start
1. Extend `LEGACY_MODULES` to the Conc cluster (adds 10 visible users; "only shrinks" rule).
2. D-WP: re-status `Proto.WP` as target (recommended) or require a CTriple-only replacement.
3. Tick-cost design: ticks in `Mem`/GOk, one credit currency (matches the ruling "credits not mintable") and who owns it (stack-region lane vs CSL lane).
4. Strength-log end state: keep `Core/Strength` + `Triple/Total/Loop/Block` compiled until the final PR (this plan), or snapshot the legacy statements as frozen `theorem` text in the PR body and delete earlier. Recommended: keep until the final PR; it is the only check that migrated statements are not weaker.
5. Claim heads: reserved-name mechanism in `claims.py` instead of importing deleted modules.

## 8. Per-file table (80 files, one line each: lane / blocker / effort / class)
Proofs/Lists/Sep L4 NONE M proof | Lists/Bounded L8 TICK L proof | Lists/Cost L8 TICK M-L proof |
Proofs/Sync/Mutex L9 CONC M proof | Sync/SnapshotCache L9 CONC M proof | Sync/RwLockContract L9 CONC M proof | Threadsync/Mutex L9 CONC M proof |
Sync/Semaphore L10 CONC L proof | Sync/SemCounter L10 CONC M proof | Sync/Mailbox L10 CONC M proof |
Sync/RwLock L11 CONC L proof | Sync/RwLockSnapshotPair L11 CONC M proof | Threadsync/WaitGroup L11 CONC L proof |
Conc/Own L12 CONC M lib | Conc/Csl L12 CONC L lib | Conc/TlsLemmas L12 deleted | Conc/Witness L7 TOOL S lib |
Witnesses/Conc L7 TOOL S tool | Witnesses/Sep L7 TOOL S tool | Sep/Witness L7 TOOL S lib |
Sep.lean L13 NONE S lib | Sep/{Triple,Total,Loop,Block} L13 STAY L/M lib | Sep/{Step,Automation} L6/L13 NONE S lib | Sep/{Try,TryAlias,Discard,Mmap,AddrReuse} L4 NONE S lib |
Sep/{Alloc,Owned,RawAlloc,Remap,Sentinel,SentinelRealloc,ArenaClient} L5 D2 S-M lib | Sep/{Cost,Bounded} L8 TICK M lib |
Sep/AllocSpec L6 D2 S lib | AllocSpec/{Wrap,Wrappers,Dispatch} L6 D2 M/M/S lib | AllocSpec/{Region,Ops,Norm} L3 NONE M/M/S lib (kept) |
Full/{Res,Triple,Dispatch} L3 NONE S lib | Alloc/AllocSpec L3 NONE M lib | Full/{Ghost,Tame,Logic} L1 TOOL S lib |
tests: allocation-policy/Check, allocator-identity/{Check,Kernel}, byte-sentinel/Check, resize-remap/{Check,Kernel}, sentinel-realloc/Check L5 D2 S-M test |
alloc-fba/{Fba,Client} L6 ENG L proof | alloc-fba/Bridge L6 D2 M proof | alloc-translated/PageObstruction L6 OTHER S test |
claims/Fixture L7 TOOL M test | dispatch-templates/TokenizerProof, loop-tactics/nested/Proof, vcs/Extract L2 NONE S proof |
strength-log x8 L13 STAY - strength-log | tools/Assurance L7 TOOL M tool | tutorials/memory-safety/Controls L4 NONE M tutorial.

Handoff notes: nothing in the repo was edited. Branch order assumptions: fold-delete-bridge before L3 (Logic/Triple lose their legacy names), lists-append before L4, mig-sync-handoff4 + fsym-wp before L9-L11, arena-reset + arena-free-fsym before L5b.

## COORDINATOR DECISIONS (2026-10-14)
1. Extend LEGACY_MODULES to the Conc cluster (honest gate; +10 visible users). Fix the import-line false positives at the same time (L1).
2. Proto.WP -> target (the migrated Handoff/Counter proofs use it; WP mode is in fsym).
3. Tick-cost model: owned by a design agent now (ticks as the memory-authority mode of the generic ACell counter, as in the stack lane's PR3 design); design note first, then implementation lane L8.
4. Keep Core/Strength + Sep/{Triple,Total,Loop,Block} compiled until the final PR (only check that migrated statements are not weaker). (Sep/{Total,Loop} deleted early, L13 step 1.)
5. claims.py: reserved-names mechanism for legacy claim heads, approved (L7).
Start now: L1, L2, tick design. L3 (Sep/Base split, keystone) starts after merge waves 7 (csl) and 8 (fold) land, to avoid conflicts with queued branches. Group 2 after L3.

## PLANNED LANE (coordinator 2026-10-14, from L5b)
Generic session client over FAllocSpec + ResetLedger reset (replaces retired Sep/ArenaClient session_spec/session_restores/handleRequest_spec). Instances: FBA after codex/fba-reset-ledger; patched arena after its alloc proof. Start after FBA ResetLedger lands.
