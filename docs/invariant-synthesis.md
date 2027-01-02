# Invariant synthesis (P09)

Status: design, approved as part of the end state by the maintainer on 2026-10-14. The first
generator slice (counted loops, stage S2) is implemented: see "Implemented: counted loops" below.
Register entry: `assurance/register/P09.md`. Spike:
`tests/roadmap/invariant-synthesis/Vacuity.lean` (kernel-checked, not in CI).

## Goal

A module proof states only its **specification**: the generic contract (written once, e.g.
`FAllocSpec`) instantiated for the module, plus the few client-visible choices that belong to the
contract instance (below). Everything else is **generated**: the implementation's invariant (its
shape, numeric facts and ghost state), its loop invariants and measures, and its range bounds.
`fsym` and the Lean kernel check the result. The generator is untrusted. A wrong guess fails to
check and is reported. It can never make a wrong proof.

This is the same split as everywhere else in the project (CLAUDE.md, "Build generic, prove
individual items against it"): the contract and the families of invariants are generic library
parts, and a module instantiates them. P09 moves the instantiation from hand-written code into a
generator.

P09 adds no judgment and no tactic. It adds an offline generator, which is a program and not a
tactic, plus two `fsym` registries and three engine outputs (stage S1, "Engine ledger rows").

## Where the proofs are today

Measured on `origin/main` at `d77a7b768`. "Lemmas" counts `theorem`/`lemma` declarations, and
"defs" counts `def`/`abbrev`/`structure`.

| Module | Lines | Lemmas | Defs | Macros | Shape of the proof |
|---|---|---|---|---|---|
| FBA `tests/roadmap/alloc-fba/AllocFba/Full.lean` | 166 | 6 | 14 | 0 | invariant `fown` by hand; the four entries are plain `fsym` |
| FBA with reset ledger (`codex/fba-reset-ledger`, then unmerged; merged later in [#337](https://github.com/riventic/air2lean/pull/337)) | 782 | 15 | 20 | 0 | adds six hand ghost updates (`alloc_upd` … `reset_upd`) and `FCov` lemmas, passed as `fsym [u]` (since 2026-12-24 `Full.lean` is 53 lines, the statements over a generated invariant: "Implemented: allocator states") |
| Arena `tests/roadmap/alloc-arena/AllocArena/Core.lean` | 2769 | 95 | 68 | 11 tactic + 1 command | invariant `own`/`OV`, ghost updates `free_last_upd` …, hand `CTriple` walks inside macros (since 2026-12-24 54 lines, no lemma: the generated `AllocArena/Inv.lean` named, and the shapes of the retaining loops: "Implemented: allocator states") |
| Arena `AllocArena/Reset.lean` | 668 | 23 | 8 | 0 | chain split/join, coverage and release lemmas (deleted) |
| Arena `ArenaSpec.lean`, `ArenaSpecFixed.lean`, `ArenaSpecMacos.lean` | 328 / 214 / 211 | 13 / 12 / 12 | 7 each | 0 | loop invariants `Inv9`, `Inv19`, `Lists9` by hand; `count_loop` by hand induction (since 2026-12-24 the entries and the resets are bare `fsym` or `fsym` with the contracts of their calls; since 2026-12-26 at most 40 lines each, all loop invariants generated) |
| Lists `Proofs/Lists/Linked.lean` | 269 | 15 | 7 | 0 | `revInv`, `sumInv` and their `*_step`/`*_loop` lemmas by hand (measured at S0; since S2d the loop invariants are generated, `Proofs/Lists/OpenInv.lean`, and since 2026-11-24 `sum_exact`'s too: the credit-mode invariant) |
| Lists `Proofs/Lists/Alloc.lean` | 377 | 22 | 11 | 0 | `freeInv`, `freePost`, `freeAll_loop` by hand (measured at S0; since 2026-11-24 the loop invariant is generated from `destroy`'s contract, `Proofs/Lists/AllocInv.lean`, and `freeAll_exact`'s too: the credit-mode invariant) |

Of the 95 arena lemmas, 11 are declared by the `arena_spec_statements` command. At that measurement the 12 macros
were the `legacy-to-retire` entries of `assurance/proof-framework.json` for `AllocArena.Core`;
the file lists none of them now.

The FBA on main is close to the target: a hand invariant, and `fsym` for every entry. The ledger
version shows where the cost goes. Once ghost state enters, every entry needs hand-written
`EUpd` lemmas. These are the same families the arena writes again (free the last grant, free
another grant, shrink, grow, reset), each restated over the module's own invariant.

## What is specification and what is generated

**Specification (hand-written, reviewed, part of the claim):**

1. The generic contract, once: `FAllocSpec`/`CAllocSpec`, `ResetLedger`, the sync contracts, the
   container contracts.
2. Per instance, the theorem statements. These are one line each where the contract is generic
   over the implementation (`FAllocSpec L vt ctx I`, with `vt` the generated vtable).
3. Per instance, the **client-visible choices**:
   - the request bound `fits`. A client must establish it, so a stronger `fits` is a weaker
     contract.
   - the **creation triple's precondition**: the raw resources from which the instance is created
     (the FBA's buffer region and its struct bytes; the arena's struct and a child allocator that
     meets `CAllocSpec`).
   - the instance parameters that clients see. For the arena this is the child (`Child`, whose
     contract is an explicit premise).

**Generated (untrusted, kernel-checked, never read for soundness):** the invariant's body
(`FAllocInv.own`, the facts in `tok`, the variable record such as `OV`/`FW`), loop invariants and
measures, range facts, the dispatch tables of the closure (`tables` in `ArenaSpec.lean`), and
which library family the ghost state instantiates.

### Non-vacuity: why the creation triple is part of the specification

The kernel checks that the generated invariant makes the triples true. It does not check that the
invariant is ever reached. `Vacuity.lean` shows this:

* `vacuous_spec`: every vtable meets `FAllocSpec` (total logic included) for
  `falseInv := { own := ⟪False⟫, … }`. Each entry's precondition starts with `I.own`.
* `creation_admits`: a total triple from an admissible precondition (`FAdmit`,
  `docs/claim-strength.md`) ends in an admissible state.
* `no_creation_falseInv`: so a creation triple from an admissible precondition cannot end in
  `falseInv.own`.

Every instance therefore comes with (i) an ordinary total creation triple from its hand-stated
raw precondition, proved by `fsym`, and (ii) the existing `FAdmit` companion for that precondition.
`FAllocInv.creationPost` states the obligation once: an inhabited accepted request domain,
`I.own` and an available fee `I.fee φ` for some positive fraction `φ`. The fee excludes the audit's second
counterexample, whose state is `emp` but whose fee never holds; the request excludes `fits := False`.
This is an assertion over the existing judgment, not a new judgment or proof framework.

The contract theorem `T` names its total companion `T.creation`; `nonvacuity_witness T.creation`
provides its admissibility theorem. The claims extractor compares the post with the exact
invariant family of `T`. Plain `T.creationParameters` specification data distinguishes visible
instance parameters from fresh ghost parameters. Creation quantifies and preserves the visible
parameters (`ctx` and `B` for the FBA) and existentially binds only the fresh ones (its ledger and
epoch). The roles are hand-stated specification, not inferred ghostness; parameters captured by
the executable contract or request bound cannot be hidden as fresh. Unused impossible premises
cannot be erased. The extractor then audits both companion proofs. Claims fail closed on missing,
mismatched or unaudited
companion, including contracts used inside client proofs and anonymous inline instances.
The FBA starts from its initialized struct words, free buffer and raw claim (`bumpInit`);
the page allocator starts from its null hint word. The arena follow-up is recorded as
`arena-creation` in the soundness audit.

Visible-parameter matching does not prove that every member's raw precondition is admissible.
The maintainer chose exact applied-argument admission on 2026-10-16
([PR400](https://github.com/riventic/air2lean/pull/400#issuecomment-6209913710)):
a parameterized client carries `FAdmit` of that same creation precondition, and the audit keeps
the actual contract application and its complete dependent context. An existing exact admission
hypothesis from the original theorem or a closed checked local proof supplies the evidence.
An exact local proof under unbound semantic Holds/False premises is insufficient; its context
must be bound to the root or actual initialization, not merely serialized. Unbound uses remain
`unbound_admissibility` (engine ledger #allocator-creation-admissibility). Actual creation
resources and arguments must follow translated initialization through general `fsym` and
start-memory rules; the FBA's manually built seed does not complete that obligation. No second
hand-stated domain is added, and one existential witness never stands for all capacities or
contexts. F2 remains open pending the real FBA/page proofs and negative controls.

For a parameterized instance, that existential companion alone does not bind admission to every
visible argument. `tests/roadmap/invariant-synthesis/CreationFamily.lean` proves total creation
from `⟪n = 0⟫` into the exact state and fee, with an accepted request. Its companion chooses zero;
the kernel also proves that the member at one cannot be admitted. Moving the condition into a
proof binder preserves the restriction. Engine ledger #allocator-creation-admissibility tracks
the chosen exact applied-argument protocol, whose implementation remains open. The mechanism must
automatically derive admission from translated initialization/program start using the general
full-state rules. A manually selected seed buffer or per-instance hand proof engine is not
acceptance, and Task10 has not closed F2 for FBA or page.

`fits` is the other way a contract can go vacuous: `fits := fun _ _ => False` makes `alloc`,
`resize` and `remap` vacuous, while `free` still has to be proved. That is why `fits` is
specification, not generated. A generator may *propose* a bound (from the overflow side
conditions that `fsym` reports), but the committed `fits` is hand-stated. A library lemma like
`FAllocInv.FitsUpTo` relates it to what clients and parent allocators need.

## Research, and what transfers

Our setting differs from most of the literature in three ways:

* The proof object is generated Lean (`MemM`/`CM` programs from Zig AIR), not source code.
* The checker is a proof-producing symbolic executor (`fsym`) whose failures are visible goals
  and planner messages, not an SMT verdict.
* The kernel check makes every inference engine untrusted.

The third point is the main lever. Any heuristic, solver or model may propose; nothing it
proposes needs to be sound.

### Bi-abduction and shape analysis

*Work.* Smallfoot-style symbolic execution with separation logic (Berdine, Calcagno, O'Hearn,
APLAS 2005). List-segment abstraction to a fixpoint (Distefano, O'Hearn, Yang, TACAS 2006).
SpaceInvader (Yang et al., CAV 2008). Bi-abduction, which infers the missing precondition (the
anti-frame) and the frame at once, so procedures get specs bottom-up (Calcagno, Distefano,
O'Hearn, Yang, POPL 2009 / JACM 2011; the Abductor tool, then Infer: Calcagno et al., NFM 2015).
SLAyer (Berdine, Cook, Ishtiaq, CAV 2011) for systems code with composite structures and
higher-order list predicates (Berdine et al., CAV 2007). Predicate inference: from data-structure
checkers or type declarations (Chang, Rival, Necula, SAS 2007; Chang and Rival, POPL 2008, Xisa),
and second-order bi-abduction that synthesizes the inductive predicates themselves (Le,
Gherghina, Qin, Chin, CAV 2014, S2). Infer's later Pulse engine is under-approximate
(incorrectness logic; Le et al., OOPSLA 2022), which answers a different question.

*Transfers.*

* **Frame inference is already `fsym`'s planner** (`EUpd P (P₀ ⋆ ?R)`).
* **Abduction maps onto `fsym`'s failures.** When a rule's precondition has an atom that the state
  lacks, the planner reports "no atom for X" and records the wanted atom (`viewStep`'s notes).
  This is the abduced anti-frame, so a bi-abduction loop can be built on `fsym` without a second
  engine:
  1. Start from the atoms the types give.
  2. Walk the entry.
  3. Add the missing atom with fresh existentials.
  4. Repeat.

  This needs the engine to report the missing atom in machine-readable form (row P09-E3).
* **List-segment abstraction with a fixpoint** is how loop invariants for list walks are found:
  run the body from a candidate, fold `lseg ⋆ node → lseg` with library lemmas (`lseg_snoc`;
  range laws `@[fsym_plan]`), and join until stable.
* **Predicates from types.** AIR types, as translated (structs with `Enc` field layouts,
  `?*Node` self-references, slices), give the candidate predicates. This is SLAyer's and Xisa's
  move, with the generated `Enc` instances in place of C declarations.

*Does not transfer.* Infer's procedure summaries are disjunctive and unchecked. We need one
invariant per module that the kernel accepts. Second-order predicate synthesis is not needed: the
library supplies the predicate families (list, segment, chain of headed nodes), and synthesis
only instantiates them.

### Abstract interpretation for ranges and relational numeric invariants

*Work.* Abstract interpretation (Cousot and Cousot, POPL 1977). Polyhedra (Cousot and Halbwachs,
POPL 1978). Octagons (Miné, HOSC 2006). Congruences (Granger, 1989). Wrapped intervals for
machine integers (Navas et al., APLAS 2012). Astrée (Blanchet et al., PLDI 2003): no false
alarms on its target family through domain specialization. IKOS (Brat, Navas, Shi, Venet, SEFM
2014). The Apron library (Jeannet and Miné, CAV 2009). Numeric abstraction of heap programs:
numeric variables for the sizes and fields of the shape abstraction (Magill, Tsai, Lee, Tsay,
POPL 2010).

*Transfers.* The facts that allocators need are octagonal or congruence facts over the values of
words and the sizes of regions:

* `ei ≤ cap`, `24 + ei ≤ sz`, `tail.size = sz - 24 - ei`;
* `sz % 2 = 0`, `(A + off) % 8 = 0`;
* `off + sz < 2 ^ 63`.

The checker is `fsym_arith` (`omega` over `x.toNat` facts, with literal moduli), so the domain only
has to propose facts in that fragment. Intervals, octagons and congruences, applied to the
numeric variables of the shape (Magill et al.), cover every fact of the FBA and the arena
invariants. Polyhedra are affordable at these sizes and are a fallback. Widening thresholds come
from the program's constants (24, `2 ^ 63`, alignments). Every word is read as its unsigned value
`x.toNat` (`docs/proof-automation.md`, "The arithmetic solver"), so the domain works on naturals
with explicit `< 2 ^ w` bounds, the wrapped-interval view.

*Does not transfer.* Astrée-style domain engineering for floating point and digital filters
is not needed for this scope. Soundness of the analysis is never needed: its results are
candidates (below, Houdini).

### Loop-invariant synthesis: templates, ICE, CHC, Houdini

*Work.* Template and constraint-based synthesis (Colón, Sankaranarayanan, Sipma, CAV 2003;
Gulwani, Srivastava, Venkatesan, PLDI 2008). Linear ranking functions (Podelski and Rybalchenko,
VMCAI 2004: complete for single-path linear loops). ICE learning from positive, negative and
implication examples (Garg, Löding, Madhusudan, Neider, CAV 2014; with decision trees, POPL 2016).
Constrained Horn clauses (Bjørner, Gurfinkel, McMillan, Rybalchenko, 2015), solved by Spacer in
Z3 (Komuravelli, Gurfinkel, Chaki, CAV 2014) or Eldarica (Hojjat and Rümmer, FMCAD 2018).
Houdini: candidate conjuncts pruned to the largest inductive subset (Flanagan and Leino, FME
2001). Daikon proposes candidates from runs (Ernst et al., 2001/2007).

*Transfers.*

* **Houdini fits `fsym` exactly.** Take a candidate invariant that is a conjunction of facts and
  atoms. Walk the body with it. Every conjunct that the post does not re-establish remains as its
  own residual goal (`fsym` leaves side conditions it cannot prove as visible goals). Drop those
  conjuncts and walk again. The fixpoint is the largest inductive subset, and its last walk is
  the proof. The checker is the oracle, so pruning is deterministic. This needs residual goals to
  name the conjunct they came from (row P09-E1).
* **Measures.** A list walk has the length of the ghost list under the cursor (what
  `Linked.lean` uses with `loop_ghost`). A counted loop has a linear ranking function
  (Podelski–Rybalchenko). A labelled-switch dispatch loop has `B * data + rank` (`loop_dispatch`).
  All three are template instances that the shape and the loop's exit test determine.
* **Positive examples** come from concrete runs that the project already has: the Lean interpreter
  over generated code (`goal-search`, P08) and the differential harness rows. Daikon-style
  candidates from them seed the template set. Negative and implication examples are weaker here:
  `omega` gives no models.
* **CHC solvers** are an optional hint source for the numeric layer once the shape is fixed: encode
  the loop over the numeric variables as Horn clauses, solve offline, and read the interpretation
  back as candidate facts. They never run in CI or in a build (layer 4).

*Does not transfer.* ICE's learner-teacher loop with an SMT teacher. Our teacher is `fsym`, and
it returns goals, not states.

### Ghost-state and ledger invariants

*Work.* Iris: ghost state from resource algebras and invariants (Jung et al., JFP 2018). Diaframe:
goal-directed proof search with bi-abduction hints as library lemmas; the user gives the
invariants (Mulder, Krebbers, Geuvers, PLDI 2022; linearizability, OOPSLA 2023). RefinedC:
refinement types annotate structs and loops, and Lithium search does the rest (Sammler et al.,
PLDI 2021). VeriFast: annotations, auto-open/close of predicates, "auto lemmas" (Jacobs et al.,
NFM 2011). Viper (Müller, Schwerhoff, Summers, VMCAI 2016). Permission inference (Ferrara and
Müller, VMCAI 2012; Dohrau, Summers, Urban, Müller, CAV 2018, arrays). Prusti derives the core
permission invariants from Rust's ownership types (Astrauskas et al., OOPSLA 2019).

*Transfers.*

* **Updates as registered library lemmas** (Diaframe's hints, VeriFast's auto lemmas) is the shape
  of row P09-E5: generic ghost updates (`ledger_return`, `ledger_shrink`, `ledger_regrow`, lend
  and return of shares, junk growth) registered once and tried at returns. Today a module passes
  them as `fsym [u]`.
* **Prusti's point carries over.** Ownership that a type system already tracks needs no
  inference. In Zig it is not in the types, but the interface contracts carry it: a pointer that
  the code got from `alloc` comes with `granted`, and a node that the code later `free`s must keep
  its token. That is abduction over the contract's pre/postconditions (layer 1).
* **What none of these systems infers is the ledger itself.** Iris, Diaframe and RefinedC all take
  the ghost invariant from the user. Our answer is the library: the ledger families are written
  once (`ResetLedger`, the grant map and receipts, claims, the pool of lent shares, coverage by
  junk), and synthesis picks and instantiates a family (layer 3). A new kind of allocator (a pool,
  a size-class allocator) means one new library family, not a new generator.

### LLM-based invariant generation with a checker in the loop

*Work.* Lemur: LLM proposals checked by a verifier, with a sound calculus around them (Wu,
Barrett, Narodytska, ICLR 2024). LaM4Inv: LLM proposals filtered by bounded model checking (Wu et
al., ASE 2024). Loopy (Kamath et al., 2023), and ranking of LLM candidates (Chakraborty et al.,
EMNLP Findings 2023). For Lean: LeanDojo/ReProver (Yang et al., NeurIPS 2023), Lean Copilot (Song,
Yang, Anandkumar, 2024), DeepSeek-Prover (2024, 2025), AlphaProof (Google DeepMind, 2024). For
verification-aware languages: AutoVerus (Yang et al., 2024).

*Transfers.* The common pattern, propose with a model and accept only what the checker accepts,
is exactly our trust model. The useful unit for us is a **candidate term** (an invariant, a fact,
a measure, a family choice) in the module's vocabulary, not a proof script. Ranking by the number
of residual goals after one `fsym` walk is cheap. A model never writes tactics: the proofs stay
`fsym`.

*Does not transfer.* Running a model in the build. Outputs are committed as hints (layer 4), so
builds are deterministic and need no network.

## Design

### (a) Where it sits in the framework

Options:

| | Engine feature (synthesis inside `fsym` at proof time) | Offline generator (definitions committed, like `Gen.lean`) |
|---|---|---|
| Module invariant | impossible as a definition: it occurs in the theorem's **statement** (`FAllocSpec … (inv …)`), so it must exist before the theorem. The only way around this is an existential package `∃ I, FAllocSpec … I ∧ creation`, which is a new judgment-like structure (rejected below) | a `def` in a committed file; the statement names it |
| Loop invariants | possible (the loop rule's `inv` is a metavariable) | possible |
| Cost | every elaboration repeats the search (Houdini is many walks); breaks the 200k heartbeat budget | search once at generation; a build pays only the final check |
| Determinism and review | invariants invisible in diffs; an engine change can silently change proofs | diffs show every invariant change; byte-identical regeneration is checked |
| Allow-list | the search has to live in a tactic or the engine | no tactic; the generator is a program |

**Recommendation: the offline generator for all synthesized content, plus small permanent engine
features that consume it and serve as its oracle.**

* The generator `air2lean-invgen` is a Lean program (a `def main`, no `syntax`/`macro`/`elab`).
  It imports the generated module and the library, calls `fsym` through its single entry point
  for checking and pruning, and writes `<Module>/Inv.lean`. Engine row #14 (open) is to expose
  that entry point as `Zig.Auto.run`.
  The driver prepares private overlays one at a time and runs independent generators
  concurrently within the guard's job and memory limits. It finishes ordinary targets
  before preparing specifications, since `AllocNode` imports `OpenInv` through `Linked`.
  A failed phase publishes no files from that phase.
  The file holds only `def`/`abbrev`/`structure` declarations and registry attributes: no
  theorems, no tactics, no commands. Its first line is a record
  `-- air2lean-invgen: {…}` with the generator revision, the hash of every input (the generated
  modules it reads, the spec header, the hints file) and the semantic fingerprints of the
  generated functions it covers (`docs/stable-generation.md`). Like a `Gen.lean`, it is never
  edited by hand.
* The proof file is the specification: theorem statements naming `Inv.*`, each proved by `fsym`
  with no module lemma arguments.
* Engine features (fsym lane; rows below):
  1. `@[fsym_inv]`: a registry from a generated loop (`body`/`again` constants) to its invariant and
     measure. At a `Zig.loop` with no rule, `fsym` applies its backend's generic loop rule
     (`FTotalTriple.loop_ghost`/`loop_measure`/`loop_dispatch`, `FTriple.loop`, `CTriple.loop`,
     `WP.loop`) with the registered invariant. The invariant's parameters are unknowns that the
     planner assigns at loop entry, and the frame is inferred. The body is a subgoal walked by
     `fsym`. This replaces the hand `*_loop` lemmas and `fsym [loop_ct]` arguments.
  2. `@[fsym_upd]`: a registry of library ghost updates (`EUpd` lemmas keyed by the heads they
     change), tried at a return that the planner does not close, as caller updates are today
     (`tryUpd`, row 9f).
  3. Oracle outputs for the generator: residual goals attributed to the conjunct they came from,
     strongest-post inference at returns for the sequential and thread backends (as the `WP`
     backend's `inferPost` already does for segments), and machine-readable stop reasons with the
     atom the planner missed.

  These are registries (data, like `@[fsym_plan]`) and outputs of the one engine. They are also
  useful without P09: a hand-written loop invariant gets registered instead of wrapped in a
  lemma.

**What the allow-list (`assurance/proof-framework.json`) sees.** No new `judgments`: invariants
are `FAssn`-valued; facts are `Prop`-valued over values, not over programs; the generator never
emits a structure with program and assertion fields. No new `tactics` or commands: the generator
is an executable, and the generated file uses only built-in commands. No new `legacy_users`. The
list **shrinks**: stage S4 deleted the 12 `AllocArena.Core` entries (11 tactics,
`arena_spec_statements`). `scripts/proof-framework.py` stays the gate. A generated file that
declared a tactic would fail it like any other file.

Rejected: an existential package `structure AllocInstance … : Prop := ∃ I, FAllocSpec … I ∧ …` is a
new judgment by shape. Two theorems (contract, creation) and the `FAdmit` companion give the same
guarantee with existing heads. A tactic such as `fsym_infer` is a new tactic and would repeat the
search on every build.

### The generator

Input: a generated module (one or more `Gen*.lean`), the **spec header** (the hand-stated
contract instance: which contract, the vtable, `fits`, the creation function and its precondition,
the visible parameters), and an optional hints file. Output: `Inv.lean`, or a report of the best
candidate's residual goals (the remaining premises, P03's acceptance wording). Phases:

1. **Read** the generated module at the meta level: structure types and their `Enc` field
   layouts (as `encFieldOf?` reads them), loops (`Zig.loop body again` and their locals
   structures), calls through vtables (`callIndirect`), atomic ops per field offset, constants.
   The generator works on the same terms `fsym` walks. It needs no second semantics of AIR.
2. **Propose** candidates per layer (below), cheapest first.
3. **Check and prune** with `fsym`. A Houdini fixpoint per entry and per loop: walk, drop the
   conjuncts whose goals remain, repeat. The bi-abduction loop adds missing atoms reported by the
   planner. Candidates are tried in a fixed order, and all limits are heartbeats, never wall
   time, so a run is deterministic.
4. **Emit** the surviving invariant, or report.

The arena's three modules (stock and patched x86_64-linux, aarch64-macos) read the same layout.
The generator writes one invariant module for them when the fingerprints of the types it read
agree, as `arena_spec_statements` shared statements before stage S4 deleted it.

**Staleness and reproducibility.** `scripts/gen-integrity.py check` recomputes the input hashes in
the record. Equal hashes mean the file is current (the generator is deterministic). Different
hashes mean it is stale, and `scripts/regen.sh` reruns the generator (a new `pr`-scope step in
`scripts/regen.py`, cached through `AIR2LEAN_CAS_DIR`). The nightly unrestricted run regenerates
everything and requires byte-identical output. The build itself is the soundness gate: a stale
but still checking invariant is still a correct proof.

### (b) Layers, cheapest first

Each layer proposes candidates. Only the check decides.

**1. Data-structure predicates from Zig types and AIR.**
* A struct reached by a pointer gives `up (pts p a s)`. A field that the module accesses
  atomically gives `apts`/`aptsE` (access-mode scan per offset). Fields owned by different
  parties give one atom per field (`docs/proof-automation.md` §Parts).
* A slice field `[]T` gives a region `up (regionIn ptr A S K al bs)` with `bs.size = len * size`,
  the block's `known` address and an extent share up to its end (the FBA's `wBuf`, `ftail`,
  `bshare`).
* A self-referential `?*Node` gives an instance of the library's list family (`lseg`/`Chain`,
  parameterized by the node layout and by `X`, the rest of what each node's owner keeps, as in
  `Proofs/Lists/Linked.lean`). A node with a header and trailing bytes (the arena's
  `size`/`end_index`/`next` and its buffer) is the headed-chain instance. The length relation
  between the header word and the trailing region is a layer-2 fact.
* Memory obtained through an interface (`alloc` through a vtable) keeps what the contract's `free`
  will need: the child's token and fee (the arena's `Child.ntok`, `Child.cown`). This is abduction
  over the contract's pre- and postconditions.
* The closure's dispatch tables (`tables`) are read off the generated vtables.

The arena's `Chain`/`ChainH` and the lists' `lseg` become one library family. Its split, join,
snoc and owned-bytes lemmas (`chain_split`, `chain_join`, `lseg_snoc`, `chain_owns`,
`chain_ownsList`) are stated once.

**2. Numeric and range invariants and measures.** Intervals, octagons and congruences over the
numeric variables of the layer-1 shape (word values, region sizes, offsets, addresses mod
alignment), with constants from the program as widening thresholds. Candidates are facts in
`fsym_arith`'s fragment. Measures come from the loop's shape (layer-1 ghost list length, linear
ranking, dispatch rank). Bounds that hold because owned bytes fit in the address space come from
`OwnedBound` (`Holds.owned_length_le`), as for the arena's `countListCapacity` (`chain_capOf_le`),
and enter as candidate facts with their library lemma.

**3. Ghost and ledger invariants composed from the generic pieces.** The contract determines which
components the invariant needs. Grants need a token and a fee (`FAllocInv`). A reset contract
needs the epoch ledger (`ResetLedger`: `gauthP`, `LedgerRcpts`, `epFee`). Grants carved from
owned regions need coverage by junk (`JunkAt`, `Reclaim`) and byte-range claims. Shares lent to
grants need the pool accounting. The shape determines where grants come from: one region (FBA), a
chain of nodes with an active first node (arena), whole mappings (page allocator). P09 adds the
**bump-ledger family** to the library, written once: the variable record, the facts (grant map
bound, grants inside nodes, per-block fraction accounting, coverage) and the generic updates
(carve a grant, free the last grant or another, shrink, grow, reset). These are the updates the
FBA ledger branch and the arena write by hand today. FBA is the one-node instance and the arena
the chain instance. The generator picks the family and maps the shape's parts to its parameters,
from a finite set of candidates, each checked.

**4. Guess-and-check fallback.** When layers 1–3 leave goals, the hints file is consulted: a
committed `<Module>/Inv.hints.json` of candidate *terms* (invariants, facts, measures, family
choices) as Lean source text, each with its provenance (`heuristic` or `chc:<solver>@<version>`).
Producers are offline local tools (heuristics, CHC solvers) that write hints; by maintainer
decision 4 no producer is an external AI service and no repository code or data leaves the
machine, so the generator rejects any other provenance (fail closed). They never run in
`scripts/regen.sh`, in CI or in a build. The
generator treats hints like any other candidate: pruned by `fsym`, dropped and reported if they do
not check. Hints count as hand-written lines in the acceptance metrics.

### Fail closed

If no candidate checks, the generator emits no invariant for the item and prints the best
candidate's residual goals. The proof file then does not build: no `sorry`, no axiom
(`scripts/no-sorry.sh`), no admitted premise. A conservative invariant (too strong) cannot be
vacuous, because of the creation triple. It can only make an entry unprovable, and that is
reported.

A generated file never loses an invariant silently: `scripts/invgen.py write` (so `scripts/regen.sh`) keeps a file
and fails, with the loop and the new reason, when a loop that has an invariant there would become a refusal
(`--allow-lost LOOP` for an intended loss). A walk that ends at the heartbeat or recursion limit is reported as a limit,
not as a reason against the loop.

## (c) Acceptance

Measured as in the table above. "Hand-written" means lines in files that are neither generated
(`Gen*.lean`, `Inv.lean`) nor library. Hints count as hand-written.

* **FBA** (`tests/roadmap/alloc-fba`): the invariant (`fown`/`finv` and, with the reset ledger,
  its variable record, facts and updates) is generated with no hints. The hand-written proof file
  is at most 60 lines: the statements of `fallocSpec`, the creation triple, `reset` when the
  ledger has landed, and `fits`. 0 module-specific lemmas. Every proof body is `fsym` with no
  arguments naming module lemmas. An `FAdmit` companion for the creation precondition.
* **Arena** (`tests/roadmap/alloc-arena`): `Core.lean` shrinks to the specification instance (the
  `Child` record, the creation precondition, `fits`, the statements), at most 150 lines, with 0
  module-specific lemmas (95 today). `Reset.lean` is deleted (its general lemmas go to the
  library families, the rest is generated). The three `ArenaSpec*.lean` files hold statements
  only, at most 40 lines each: no hand loop invariants (`Inv9`, `Inv19`, `Lists9`, `count_loop`).
  The 11 arena tactic macros and the `arena_spec_statements` command are deleted, and their 12
  entries leave `assurance/proof-framework.json`. A creation triple and its `FAdmit` companion are
  added (none exists today). No proof above the 4M heartbeat gate. 0 hints.
* **Lists and queue loops**: `Proofs/Lists/Linked.lean` (`revInv`, `revPost`, `sumInv`, `sumPost`
  and the `*_step`/`*_loop` lemmas), `Proofs/Lists/Alloc.lean` (`freeInv`, `freePost`,
  `freeAll_loop`): invariants and measures generated and registered, so these files hold the
  statements and `fsym`, and the queue instance `tests/roadmap/loop-tactics/Queue.lean` builds
  unchanged on top. 0 hints.
* **Upstream robustness**: retranslating the arena or the FBA for another Zig version, or a
  fixture with permuted struct fields, needs a regeneration and no hand edit to build.
* **Mutants fail closed**: seeded bugs in the translated FBA and arena entries (in the style of
  `tests/roadmap/alloc-arena/mutants.py`: an `alloc` that reserves nothing, a `free` that moves
  `end_index` back for a slice that is not the last one) get no invariant that checks. The generator reports residual goals and the
  build fails.
* **Determinism**: `scripts/regen.sh` twice gives byte-identical `Inv.lean` files, with the
  network disabled. Checked: `scripts/invgen.py check --offline` reproduces every committed
  `Inv.lean` inside a sandbox without network (macOS `sandbox-exec`, Linux `unshare --net`, as
  root, in a user namespace or through `sudo -n`), after probing that no route leaves the machine,
  runs as it is where none leaves already (a container without network), and fails otherwise; preflight,
  `regen.py`'s `invgen` check and the fixture checks run it so.
* **Cost**: generation at most 15 minutes per module on the development Mac with a warm cache;
  proofs within their current heartbeat budgets.

## (d) Staging

Each stage is a permanent part of the end state, and none adds a shim.

| Stage | Content | Removes |
|---|---|---|
| S0 (this PR) | design, register P09, vacuity spike | — |
| S1 (fsym lane) | engine oracle outputs: residual-goal attribution and machine-readable stop reasons (P09-E1, extends #14/#15), strongest post at returns for the sequential and thread backends (P09-E2), the missed atom of a failed plan (P09-E3) | — (also improves diagnostics of hand proofs) |
| S2 | `@[fsym_inv]` (P09-E4); generator skeleton with layers 1–2 for loops; the `invgen` regen step and the gen-integrity record | hand invariants and step/loop lemmas of `Linked.lean`, `Alloc.lean` (`freeAll`), `loop-tactics/Queue.lean` |
| S3 | library list/chain family (lists' `lseg` and the arena's `Chain` in one); struct, slice and access-mode atoms; the numeric domain; FBA invariant generated (main's version, no ledger) | FBA hand `fown`; the duplicate chain lemmas of `Reset.lean` |
| S4 | `@[fsym_upd]` (P09-E5); the bump-ledger family with its generic updates; FBA ledger and arena invariants generated; creation triples and companions | FBA ledger hand updates (`alloc_upd` … `reset_upd`, `FCov.*`); arena `OV`/`FV`, updates (`free_last_upd` …), `Reset.lean`; the 12 arena macros and their allow-list entries (with the arena lane's move of macro steps into general rules, row #9) |
| S5 | layer 4: hints file format, provenance, offline producers | — |
| S6 | acceptance measured; P09 complete; P03's "invariants and measures are not inferred" closed | — |

P09-E1 is implemented: `Auto.runReport` returns residual attribution, and `fsym.report` emits
the documented JSON schema. P09-E2 and P09-E3 are implemented
(`docs/proof-automation.md`, §Inferred posts and §Machine-readable residual reports), so S1 is
complete:

* **P09-E2.** An unknown postcondition is inferred as the strongest post of the walk's returns,
  in the sequential, thread and concurrent backends. This includes an unknown applied to computed
  arguments, such as a loop step's exit `(label, s)`, whose returns are joined when its walk
  ends. A loop with a registered invariant and no registered `B.post` continues from the
  strongest post of its step's exits. The report's `posts` lists each inferred post (`return`,
  `loop_exit`).
* **P09-E3.** A stop with no rule, or an invariant that does not hold at a loop's entry, lists in
  its origin's `plans` the rules whose precondition had no plan. Each comes with the atoms it
  missed and their unknowns: the abduced anti-frame.

The generator does not read either output yet. It still emits `B.post` from its reading, which
the callers' walks check. Reading the inferred exit post instead, and the bi-abduction loop over
`plans`, are generator work of S2 and later, not engine work.

P09-E4 is implemented (`docs/proof-automation.md`, §Loops): `@[fsym_inv]` registers `B.inv`,
`B.meas` and the exit post `B.post` of a loop body `B`, and `air2lean-invgen` emits all three
with the attribute. The exit post was registered because the invariant alone forgets the exit's
label and test, which a translated caller matches on. Since P09-E2, `fsym` infers the strongest
post at a loop's exits when no `B.post` is registered. Since 2026-11-24 the registry is keyed by
the body and the walk's mode: a body also registers `B.credits.inv` and `B.credits.post` for a
walk that pays its steps with credits ("Implemented: the credit mode" below).

### Implemented: counted loops (S2, first slice)

`air2lean-invgen` (`Air2Lean/InvGen.lean`, executable `Air2Lean/InvGenMain.lean`, lake target
`air2lean-invgen`) is the generator of decision 5: a Lean program in this package, with
no `syntax`, `macro`, `elab`, tactic or command. `scripts/invgen.py` runs it by `lean --run` with the library's
native code (`scripts/lean-deps.py`, as the proofs' checks do), because the executable interprets `fsym`: a walk
there takes about ten times as long. `air2lean-invgen MODULE NAMESPACE --source SRC -o FILE`, run
under `lake env`, imports the translated module (and `ZigLean.Sep.Fsym.AutoAll`, for the
pruning walks of S2f), finds every `Zig.loop body again` in its
definitions and reads the body as the elaborated term that `fsym` walks: a symbolic run over
`bind`, `pure`, `get`, `modify`, `ite`, the lifted `Zig.load`/`Zig.store`/`Zig.add`/`Zig.sub`/
`Zig.intCast`, the unsigned comparisons and `!=`, `Zig.tick` and a `match` on a known exit gives
each path of one iteration with its guard, its result, the adds and subtractions it ran and its
changes to the locals and to the cells behind pointer parameters. This reading only proposes; it
is not a semantics anything relies on, and `fsym` decides inside the generator which of its
candidate facts stay (Houdini pruning, S2f below). It writes `Inv.lean`: a first line
`-- air2lean-invgen: {…}` recording the generator's revision (its Lean version and the SHA-256 of
each of its modules, as `translator_revision%` records the translator's), the inputs it read (the
translated module's source, `--source`, with its SHA-256), the module, its namespace and, per
loop, the family or why the loop has none; then the `def`s, registered with `@[fsym_inv]`. A module with no loop, or a loop
body outside the given namespace, is an error. `scripts/invgen.py check|write` regenerates every
committed `Inv.lean` (its `TARGETS` table); it is the `invgen` step of `scripts/regen.py`, right
after `gen`, so a retranslation regenerates the invariants with it.
Each loop's entry in the record names the function that runs the loop and that function's
**semantic fingerprint** (S2b, `docs/stable-generation.md`): `scripts/invgen.py` translates the
module's committed AIR again (its case of `scripts/gen-integrity.py`) with `--source-map-json`,
computes the fingerprints of its functions (`scripts/semantic-fingerprints.py`) and passes them to
the generator (`--fingerprints`). The fingerprint is the documented one without the translator's
and the runtime's revisions: those change every fingerprint at every translator or runtime
change, and would make every `Inv.lean` change with them, while the input hash already covers a
change of what the translator emits and `scripts/invgen.py check` a change of the library's
pruning. So a recorded fingerprint changes when the function's translated AIR, a callee's, the
target profile or the translation options change, for example on a retranslation for another
Zig version. When a file is stale, `scripts/invgen.py check` names the functions whose
fingerprints changed and their loops.
The record also holds the SHA-256 of the rest of the file. `scripts/gen-integrity.py invgen`
(preflight, also without a translator) checks each target's record against the checkout without
running Lean: a changed generator module, toolchain or input makes the file stale, a hand edit
below the record or a record of another module (or of another generator) fails, and so does a
record outside the targets. (The record's `loops` summary, with the pruning decisions, is not
hashed: an edit there changes no definition.) The `invgen` regen step still always runs the
generator: a runtime (`ZigLean`) change can change how an unchanged translation elaborates and
which candidates `fsym` prunes, which the record does not hash (hashing the runtime would mark
every `Inv.lean` stale at every runtime change). So a library change can make a committed
`Inv.lean` stale without `gen-integrity.py invgen` noticing; `scripts/invgen.py check` (the
`invgen` regen step, and each fixture's `check.sh`) finds it.

The slice's family is the **counted loop** (widened in S2c, below): one repeating path, guarded by an unsigned `x < b`
(`b` a local the loop does not write, a loop parameter or a literal), that adds 1 to the local
`x`, adds a constant `cₖ` to each cell `*pₖ` it writes (an unsigned word behind a loop
parameter), writes no other local and runs no add other than partial sums of these; and exit
paths, guarded by `¬ x < b`, that touch no memory and no local. For the loop body `F.loopN` the
generator writes `F.loopN.inv params s0 v₀ … s` (the other locals pinned to the entry locals
`s0`, `s0.x ≤ x ≤ b`, each cell `vₖ + cₖ * (x - s0.x)` and the no-overflow fact
`vₖ + cₖ * (b - s0.x) < 2 ^ w` of its checked adds, and `plain` when the body ticks) and
`F.loopN.meas params s := b - x`, and the exit post `F.loopN.post params s0 v₀ … r` (the exit's
label, the other locals at their entry values, the counter at its exit value `b` and each cell at
`vₖ + cₖ * (b - s0.x)`).
`fsym` applies `FTotalTriple.loop_measure` with the three at the loop (P09-E4), so a caller's walk
needs no loop lemma. The invariant needs `s0.x ≤ b` at entry: the client
establishes it (a loop entered past its bound is not an instance). Every other loop gets no definition and the reason (a nested
loop, a call, a signed test, a second test, a cell at an offset, an increment that is not a
constant, an uncovered add, a literal that wraps, a parameter named like a generated binder, …): a
proof that needs it does not build.

First client: the inner loop `pairs.loop14` of `tests/roadmap/loop-tactics/nested` (the
translated `while (j < i) : (j += 1) acc.* += 1`). Its hand-written `innerI` and measure are
deleted; `Proof.lean` imports the committed `Nested/Inv.lean`, and the walk of the outer body
(`outer_step`, by `fsym`) applies the inner loop's registered invariant, measure and exit post:
no inner step or loop lemma (P09-E4 deleted `inner_step` and `inner_loop`), and `pairs_total` is
unchanged. `nested/check.sh`:

* regenerates `Inv.lean` from the committed translation and compares it byte for byte
  (as `scripts/invgen.py check` does);
* checks the proof against it;
* checks three seeded mutants of the generated file (a wrong cell relation, a dropped bound `x ≤ b`,
  a measure that does not decrease): each still elaborates, and the proof then fails with an
  elaboration error inside `pairs_total`, the theorem whose walk runs the inner loop (until S2c′,
  the hand-written `outer_step`).

The outer loop `pairs.loop5` runs a loop in its body. Since S2c′ (below) its invariant is generated
too, from the inner loop's exit post; the hand `outerI` is deleted, and so are `outer_step` and
`outer_loop`: `pairs_total` is a bare `fsym`, whose walk of each outer iteration applies the inner
loop's definitions, so the mutants above now fail inside `pairs_total`.

### Implemented: the counted family widened (S2c)

The counter may go up or down by 1 (`Zig.add`/`Zig.sub`), under any unsigned test of it that
moves towards the bound: `x < b` and `x <= b` going up, `x > b` and `x >= b` going down, and
`x != b` either way, with the counter on either side of the test and either branch of an order
test repeating (`¬ x < b` repeating is `x >= b`; `==` is outside the family, as are a `>= 0` and a
`<= maxInt` test, which hold until the step wraps). As in S2, the invariant holds at entry only for
a counter that starts on the repeating side of its exit value or at it; the client proves that.
The bound may also be the length of a slice parameter (`p.len`) or a cell the loop only reads
(`*p`, read in every iteration); a read-only cell is owned at its entry value `vₖ`, and a measure
with it as bound takes `vₖ`. The invariant bounds the counter between its entry value and the
value it exits at; for `<=` and `>=` that value is one past the bound, so the invariant carries the
fact that the counter's step there does not wrap (`b + 1 < 2 ^ w`, resp. `1 ≤ b`): `upLe(n)` with
`n` the largest `u32` panics, and its proof must exclude it. Each written cell is
`vₖ + cₖ * d` (`d` the iterations so far: `x - x₀` going up, `x₀ - x` going down) with the
no-overflow fact `vₖ + cₖ * n < 2 ^ w` (`n` all iterations); the measure is the iterations left.

Client: `tests/roadmap/loop-tactics/counted`, the retained Zig 0.17.1 AIR of `counted.zig`, one
exported function per shape (`down`: `i > 0`, `i -= 1`, `acc.* += 3`; `upNe`; `upLe`; `lenCount`
over `xs.len`; `readBound` over `lim.*`). `Proof.lean` proves each function's total triple
(`F_total`) by `fsym` alone, with the generated invariant, measure and exit post: no hand
invariant and no step or loop lemma. No other loop in the corpus has these shapes in the full-state logic: the translated
counted loops of `Proofs/` (`sum`, `find`, `sumDigits`, `advance`, `totalWeightedTardiness`,
`dot`) are pure-layer loops (`Zig.loop_spec` over `M`, not `MM` over memory) whose invariants are
prefix sums over array items, and `Proofs/Slices/Sep.lean`'s `reverse` swaps items (S2e).
`check.sh` (shared with `nested` through `../invgen-fixture.sh`) regenerates and compares the
translation and `Inv.lean`, checks the proof, and runs the seeded mutants of `mutants.json`
(`../invgen_mutants.py`): a wrong down-counting relation, a dropped `x ≤ b` under `!=`, a dropped
`x ≤ b + 1` of a `<=` counter, a measure that does not decrease over a slice length, a
dropped read-only cell and an exit post that is too strong (`down`'s counter at `1`, which its
caller does not need, so only the loop rule's exit obligation rejects it) each fail inside their
function's theorem. (A dropped no-wrap fact of the
`<=` counter is not among them: the walk runs in `upLe_total`'s context, whose premise
`n + 1 < 2 ^ 32` restores it.)

### Implemented: array items, counter-dependent sums, inner loops (S2c′)

Three more shapes of the counted family, each a general reading (no per-loop case):

* **Items of an array parameter.** A body that indexes a parameter `p` with a literal index
  (`Zig.ptrProject p (·.elem size k)`; `p` itself is item `0`) accesses an array (`arraysOf`
  finds such parameters before the reading; every access through `p` is then an item). The
  invariant owns it as one atom, `up (arr p (x₀ :: … :: xₘ :: tₚ))`: the items up to the last one
  the body reaches, each written item `xₖ = wₖ` an existential with its facts (as a written cell:
  `wₖ = vₖ + cₖ * d`), each item it only reads at its entry value `vₖ`, and the rest `tₚ` (a
  parameter of any length, so the invariant fits every array at least that long). `fsym` walks
  the items by `FTotalTriple.arr_load`/`arr_store` (item `0` by `arr_load_zero`/`arr_store_zero`)
  and matches the stored list against the invariant's constructors (closed ledger row
  #atom-args-normal-form). Client: `counted.pairAt` (`acc[0] += 1; acc[1] += 2`), `pairAt_total`.
* **A cell that goes up by a value of the counter.** In a loop that counts up, an increment may be
  a value `g u` of the counter's value `u` at the iteration's start (also of the parameters, the
  locals the body does not write and the cells it only reads; the constant part joins `g`). With
  the library sum `tsum n g` (`ZigLean/Sep/Inv/TSum.lean`, `g u` over `u < n`) the invariant is
  linear: `v + (tsum e g - tsum x g) = vₖ + (tsum e g - tsum x₀ g)` (`e` the counter's exit
  value: the increments still to come plus the cell stay at the entry value plus all of them),
  with the no-overflow fact `vₖ + (tsum e g - tsum x₀ g) < 2 ^ w`, and the exit post
  `v = vₖ + (tsum e g - tsum x₀ g)`. `fsym` walks the step: the counter's step relates
  `tsum x.toNat g` to `tsum (i.toNat + 1) g` by the congruence of atoms (closed ledger row
  #arith-atom-congruence), and `tsum_sub_of_lt` under the loop test bounds the add. Client:
  `counted.tri` (`acc.* += i`), `tri_total`. A loop that counts down with such an increment is
  outside (recorded): its sum runs over the values above the counter, a form the arithmetic has
  no regression for.
* **An inner counted loop** (`execInner`). A body that runs `Zig.loop inner again` reads the inner
  body as a counted loop over the same locals and continues after it with the inner loop's exit
  post as values: the inner counter at its exit value, each cell it writes up by its constant
  increment times the distance its counter goes. A cell that the inner loop moves by a distance
  that depends on the outer counter is then a counter-dependent sum (above). The inner counter is
  a **scratch local**: the body sets it before it reads it, so no path reads its value at an
  iteration's start, and the invariant and the exit post do not state it. The generator
  generates the inner loop first (`generate` orders the loops by the loops their bodies run) and
  puts its generated definitions in front of every walk of the outer loop's step (`Cand.deps`),
  which applies them at the inner loop as a client's walk does. Client: `nested.pairs.loop5`; its
  hand invariant `outerI`, `outerPost`, `outer_step` and `outer_loop` are deleted and
  `pairs_total` (unchanged statement) is a bare `fsym`. An inner loop with an increment that is not
  a constant, with a loop of its own or with several exits is outside (recorded).

An outer body that runs an inner loop which takes steps gets no credit-mode definitions (the record
says why): one run of it takes more than the one step that the counted loop rule pays with one
credit, so its exact count is not the outer measure.

A file whose definitions name `arr` or `tsum` imports `ZigLean.Sep.Mem.Arr` or
`ZigLean.Sep.Inv.TSum` (`Cand.imports`), and only then.

### Implemented: Houdini pruning (S2f)

The reading proposes candidate facts, and `fsym` decides which of them stay (`houdini` in
`Air2Lean/InvGen.lean`). Every candidate holds at loop entry (`s = s0`, each cell at its entry
value) or is an entry obligation of the family that the client discharges:

* the pinned locals;
* the counter on either side of its entry value (`x₀ ≤ x` and `x ≤ x₀`);
* the counter on the repeating side of its exit value (the family's entry condition);
* the no-wrap and no-overflow facts (constraints on the entry values only, so no walk can drop
  them);
* each written cell counted both up and down from its entry value (`v = vₖ + cₖ * (x - x₀)`
  and `v = vₖ + cₖ * (x₀ - x)`; a cell that goes up by `0` keeps both, so it gets only the one
  of the reading's direction).

So the reading no longer chooses the side of the counter or the direction of a cell's count;
the checker does. Pruning works in four steps:

1. The generator writes a check (`Cand.check`): each kept candidate as a definition
   `F.loopN.candᵢ`, the invariant over them, the measure, and one iteration's step triple. From
   the invariant, a repeating iteration ends in the invariant with a smaller measure, and an
   exiting one ends in the invariant (in the counted family, an exit changes no local and no
   memory).
2. It elaborates the check with `Lean.Elab.process` in its own environment, with the opens of
   the generated file. `InvGenMain` imports the translated module and
   `ZigLean.Sep.Fsym.AutoAll`, so the step's proof is `unfold …; fsym` with `fsym.report` on:
   `Auto.runReport`, the single entry point.
3. It reads the report (P09-E1). A residual whose origin is the postcondition and whose goal is
   a candidate's definition names that candidate: a candidate named as a definition stays folded
   when `fsym` cannot prove it, while an inlined conjunct comes back split, over fresh names, and
   could not be traced to its candidate. The walk drops those candidates.
4. It repeats until a walk leaves no residual. That walk is a proof of the step with the kept
   candidates, kernel-checked inside the generator.

The following mean no invariant (fail closed), and the loop is recorded with the reason:

* a residual that no candidate explains (the measure, an overflow, a missed atom);
* any error besides those residuals' unsolved goals (an ill-typed candidate is such an error,
  never a pruned fact);
* a walk that does not give exactly one report.

Each walk drops at least one candidate, so the fixpoint takes at most one walk per candidate,
plus one. Each loop runs with its own heartbeat budget.

The output is the definitions with the kept facts written out, in the S2c text, registered
with `@[fsym_inv]` beside the exit post `F.loopN.post` (P09-E4). The post is no candidate: after
the fixpoint the generator walks the output once more, with the post at the exit as the loop rule's
step has it, and a residual there means no invariant (fail closed, at generation). The callers'
proofs check the post again. The proofs of the
fixtures, which are the kernel checks that count, are bare `fsym` walks of the callers. Every pruning decision is
in the record: each loop's entry in `loops` lists, under `pruned`, the dropped fact, the walk
that dropped it and its residual goal there. On every loop of `counted` and on `nested`'s inner
loop, the first walk drops the wrong side of the counter and the wrong direction of the cell's
count, and the second walk proves the step: about 20 s for both targets, with `fsym` in Lean's
interpreter. Two seeded mutants of `counted/mutants.json` check the pruning against the proof:

* `houdini-pruned-kept` puts the pruned `s0.i ≤ s.i` back into `down`'s invariant;
* `houdini-kept-dropped` drops the kept `s.i ≤ s0.i`, which the proof needs.

Each fails inside `down_total`, whose walk applies `down`'s registered invariant. A generated invariant is only as strong as the candidates. A loop
whose proof needs a fact that is not a candidate gets an invariant that is too weak, and its
proof fails.

### Implemented: the consuming walk (list walks that give each node away by a call)

`while (p) |n| { p = n.next; a.destroy(n); }`: a cursor walks a singly linked list, and each iteration
gives its node away. Such are `freeAll` (`Proofs/Lists/Open.lean`), and the walks of
`std.heap.ArenaAllocator` that return an arena's nodes to its child: `deinit.loop19`, and `reset.loop78`,
which stops at the last node and keeps it. What the call takes and leaves only its contract says, so the
generator takes contracts:

    air2lean-invgen MODULE NAMESPACE --source FILE --spec SPEC SPECFILE --contract RULE... -o FILE

`SPEC` is a hand-written specification module (it is imported, and its source is an input of the record).
The contracts are specification, the invariant between them is generated. `scripts/invgen.py` lists such a
target's module and rules in `CONTRACTS`, and `scripts/gen-integrity.py invgen` checks them and the
specification's hash in the record. A file generated with contracts holds the loops that call by one of
them; the module's other loops stay in its file without contracts.

The family (`Air2Lean/InvGenConsume.lean`) takes two rules, told apart by their type:

* **the node's assertion** `N`, a definition `params → Ptr → V → Option Ptr → FAssn`;
* **the call's contract**, a triple of the call `f as` whose precondition is one such node next to other
  assertions, **the frame**, and whose postcondition returns the frame and holds besides what the call
  **leaves of the node** (`F.loopN.done`; nothing for a `free`, the fee and `I.freed p` for `destroy`).

It knows no predicate, function or field by name. The frame is read off the contract (in the arena the
child's state and its vtable), and so are the parts of the loop's parameters that the contract names. The
two calls are compared argument by argument (`equate`): where the loop passes `p0.child_allocator` and the
contract `⟨CI.cctx, CI.vtp⟩`, the invariant says that the parameter is the structure with these fields, and
its other fields are parameters of the invariant. If the loop loads the value from a parameter's memory
(`reset` has a pointer to its arena), the invariant owns these bytes with their labels, and says what they
decode to. The call may be a function of the module or an indirect call; the contract of an indirect call is
about the call through the module's table (`CVTable.dispatch`), and its frame owns the vtable. Hypotheses
of the contract (`h : CAllocSpec …`) are binders of the step's check only; a client's walk passes the
contract itself, as for any call.

The invariant owns the nodes left. If the contract leaves nothing of a node, it says only that they are a
suffix of the list:

    F.loopN.inv … xs s0 s n = ∃ zs, ⟪zs <:+ xs ∧ zs.length = n ∧ unchanged locals ∧ facts⟫ ⋆
      listSeg N s.it none zs ⋆ frame ⋆ plain

There is no list of the nodes passed, since nothing in memory says what it was. Any bound on a sum over the
nodes left follows from the suffix, for every measure of the item (`left_sum`,
`ZigLean/Sep/Inv/Consumed.lean`; `NodeLayout.cap_left` is the instance for the arena's capacity), so the
generator states no such bound and asks for none. If the contract leaves something, the nodes passed stand
next to the others, `xs = ys.reverse ++ zs` with `listSegRev (F.loopN.done …) s0.it s.it ys`.

Two properties are read off the loop:

* **Exits at a node.** A path may leave the loop at a node, before the call (the node is kept) or after it.
  The exit post is then a `match` on the exit, and the exit at a node has the node and those after it:
  `.br77 e => ∃ z, ⟪[z] <:+ xs ∧ …⟫ ⋆ N e z none` where the path has seen that the next pointer is null,
  `∃ z zs q, … ⋆ N e z q ⋆ listSeg N q none zs` where it has not. If every iteration that goes on has seen that the next
  pointer is not null, a null cursor means that the list was empty; the invariant says so
  (`s.it = none → s0.it = none`, and the same for the lengths).
* **Accumulators.** A local that goes up by the item (widened or not) or by a constant is a fold over the
  nodes left: `s.k.toNat + inc zs = s0.k.toNat + inc xs`. The client proves at the entry that the whole sum
  fits (`s0.k.toNat + inc xs < 2^w`). A walk that adds to a local and also exits after the call is rejected.

**Why `listSegRev`.** The nodes passed are the segment at the `done` layout *told from its end*
(`ZigLean/Sep/Inv/ListSeg.lean`: `listSegRev N hd tl (v :: vs) = ∃ p, N p v tl ⋆ listSegRev N hd
(some p) vs`, and `listSeg_of_listSegRev`: it is `listSeg N hd tl vs.reverse`). A visit without a
call joins a node to `listSeg` at its end by the update `listSeg_snoc_upd`, whose arguments (the
item `v`, the next pointer `q`) `fsym` reads from the node's atoms. What `destroy` leaves of a
node names neither, and the update is then rejected (`tryUpd`: an argument that its precondition
does not determine). Told from its end, the node joins by the *constructor*, as the prefix of a reversal
does. So this needs neither a fold over an unknown `Nat` (the count of fees) nor the updates registry
(P09-E5).

Outside the family, each recorded with its reason (fail closed): an iteration that goes on without the call
(it keeps its node), two calls in one iteration, a call that is not at the cursor's node or that takes a
value which neither the contract nor the parameters fix, a cursor that goes on to something else than a
pointer loaded from its node, a store, an inner loop, a local that changes in another way than an
accumulator, an exit that changes a local, two exits with one label that leave the list differently, and
more than 64 paths; and of the contract: one that is not about every node, that takes something next to
the node which changes with it, that does not return its frame, or whose postcondition reads the call's result
(such a call is read by the offer family, below).

Clients:

* the arena's walks in all three translations (`tests/roadmap/alloc-arena/ArenaSpec{,Macos,Fixed}/WalkInv.lean`).
  The node's assertion and the contract are proved once for every child (`AllocArena/Walk.lean`,
  `free_node`); `ArenaSpec*/Walk.lean` states the walks' contracts, `loop19_ct` and `loop78_ct`. `Inv19`,
  `Exit19`, `loop19_step`, `Inv78`, `Exit78` and `loop78_step` are deleted. The client reads the capacity and
  the size of the kept node off the exit post (`NodeLayout.cap_left`);
* `freeAll` (`Proofs/Lists/AllocInv.lean`, specification `Proofs/Lists/AllocNode.lean`, contract
  `Lists.Alloc.destroy_fields`, for every allocator that meets `CAllocSpec`): `freeAll_done` in
  `Proofs/Lists/Alloc.lean` is a bare `fsym [destroy_fields …]`;
* `tests/roadmap/loop-tactics/consume` (`consume.zig`: another node and callee; a whole list, all but the
  last node, up to a key, with a sum, and a call that clears the node and leaves it; two loops outside
  the family; mutants of the invariants and of the translation).

### Implemented: the offer family (loops that offer the rest of a slice to a call)

`while (i < xs.len) i += try f(xs[i..])`: the loop offers the items from `i` on, the call says how many
it took, and `i` goes on by that count. Such is std's `Io.File.writeStreamingAll`. Nothing in the loop
says what the call did, so the family needs the callee's contract (`--contract`, as above), and it
reads the contract by its shape. It knows no relation and no function by name
(`Air2Lean/InvGenOffer.lean`). The invariant is what the contract says of **one call on the whole
slice with the index as its result**:

    F.loopN.inv … s0 s = ∃ l', ⟪pinned locals ∧ i ≤ len ∧ len = xs.length ∧ facts l l' xs (ok i)⟫ ⋆
      frame ⋆ State l' ⋆ (slotAt q al n) ⋆ offered R sz base xs (⋆ plain)

with `l` the state at the loop's entry and `l'` the state now. The parts come from the contract: its
list of items is the one that its atom at the pointer `base.elem sz i` names, its state is the variable
that its postcondition returns as a new value, and the rest of its precondition is the frame. The exit
post is a `match` on the exit: the facts at `ok i`, with `i = len` where the loop's test failed, and
after an error of the call the facts at that error.

The step holds if the contract's relation composes. Its laws are pure lemmas next to the relation
(`@[fsym]`): `start` (nothing is taken at index 0), `next` (a call on the whole that took `i`, then one
on the rest that took `n`, is one that took `i + n`) and `fails` (the same with an error at the end):
`StreamWrote` in `ZigLean/Sep/Iface/FileIface.lean`, `Fed` and `Spent` in the fixture. The
contract states the bound of its result as a fact of its own (`AtMost r xs.length`, or `r.toNat ≤
xs.length` for a plain count), because the walk opens no relation for arithmetic. `fsym` unfolds a
specification's own definitions, so such a relation is a structure or an inductive proposition there.

The library gives the resources (`ZigLean/Sep/Inv/Offer.lean`, `Slot.lean`). `offered R sz p xs` is the
whole slice as one atom, owned as `R` (a block of bytes, or an array of items with an `ItemLayout`).
Its views cut out the part that the call takes, and the parts join again. `slotAt q al n` is a
local's stack slot with any contents, for a call that takes the rest's slice from memory
(`&.{xs[i..]}`); a value stored over all of it is a `pts` (`pts_fold_readsBack_region`).

**The measure** is the number of items left, `F.loopN.meas = len - i`. A contract may allow a call that takes
nothing, so the generator emits it only if the step's walk under total correctness proves that each repetition
leaves fewer: the loop leaves when the call took nothing, or the contract states progress (`SomeOf r xs.length`:
a call that was offered items took one or more, or failed). Progress is said of a call and does not hold of the
index 0, so it is no fact of the invariant: a fact of the contract that the walk does not prove at the loop's
entry (`F.loopN.start`) is left out and recorded (`pruned`). Without a measure the invariant is of partial
correctness, and the record says why (`credits`). A concurrent loop's rule takes none (`CTriple`). There is no
credit mode: the steps of the call are not counted.

Outside the family, each rejected with its reason: an index that goes on by something else than the
result, a call that is not offered the items from the index on, a call whose contract's facts are not
invariant (no bound of the result, no composing relation: the step check fails), two calls or two
repeating paths in one iteration, an inner loop, a store that the call does not read, a contract that
does not return what it takes, and any statement that the family does not know.

Clients: `tests/roadmap/loop-tactics/offer` (`offer.zig`: 32-bit items with a plain count, with and
without an early end; bytes with an error union, offered directly and through a slot; four loops
outside the family; nine mutants), std's `fs.File.writeAll` of Zig 0.15.2 and 0.14.1, for
x86_64- and aarch64-linux, with its measure (`tests/roadmap/env-boundaries/EnvStd15/Inv.lean` and the other
three translations' `Inv.lean`; `FileClose/`: `writeAllClose_exact`, total, for every host that
meets ENV-01's contract), and std's `Io.File.writeStreamingAll` of Zig 0.17.1 and 0.16.0
(`tests/roadmap/io-open/IoOpen/IoFileInv.lean`, `IoFileAll.lean`: `writeStreamingAll_spec`, for every
`Io` whose `operate` slot meets the write contract). A specification module may be a module of the
fixture (`spec_root` in `scripts/invgen.py`).

### Implemented: the fill family (loops that let a call fill the rest of a buffer)

`while (i < buf.len) { const n = try f(buf[i..]); if (n == 0) break; i += n; }`: the loop hands the rest of an owned
buffer to a call, which stores items at its start and says how many. Such is std's `fs.File.readAll`. It is the offer
family with one difference: the contract does not return the items that it was given, but new ones, a further variable
of its postcondition. The reading, the atoms and the checks are the same (`Air2Lean/InvGenOffer.lean`), and so is the
invariant, what the contract says of one call on the whole buffer with the index as its result:

    F.loopN.inv … s0 s = ∃ l' ys, ⟪i ≤ len ∧ len = xs.length ∧ facts l l' xs ys (ok i) ∧ ys.length = xs.length ∧
      Untouched i (l' = l ∧ ys = xs)⟫ ⋆ frame ⋆ State l' ⋆ offered R sz base ys (⋆ plain)

with `xs` the buffer's items at the loop's entry and `ys` those now. The contract must say that the call keeps the
number of items (`ys.length = xs.length`), or the loop is rejected. A call from `i` on that returns the items `zs`
leaves `ys.take i ++ zs` (`offered_arr_refill`, `offered_bytes_refill`, `offered_raw_refill`), so the laws of the
relation are about that list: `next` is `facts l l₁ xs ys (ok i) → facts l₁ l₂ (ys.drop i) zs (ok n) → facts l l₂ xs
(ys.take i ++ zs) (ok (i + n))`.

`Untouched` (`ZigLean/Sep/Inv/Offer.lean`) says that at index 0 nothing has changed. It holds where each repeating
path has tested that the call's result is not 0, and only there it is emitted. A relation needs it when a result of 0
has two meanings: no call yet, and a call that met the end of the input.

There are three kinds of exit: the loop's test (the buffer is full), a call that returned 0, and the call's error. The
first two may leave the loop by the same exit, so its arm of the exit post has the facts before the last test, at a state
`l₁` and items `ys₁` of their own, and `Refilled` for how the loop ended: `full` (`i = len`, nothing changed since) or
`stop` (`i < len`, the facts of a call that returned 0, and the items `ys₁.take i ++ zs`). The client splits on it:
only its relation says whether a call that returned 0 took part (an end-of-file event in the log). The measure is the
number of items left.

Outside the family, each rejected with its reason: a contract that does not say that the items keep their number, a
call that is given the buffer from another place than the index on, an index that goes on by something else than the
result, an exit that is none of the three, and what the offer family rejects.

Clients: `tests/roadmap/loop-tactics/fill` (`fill.zig`: 32-bit items with a plain count, bytes with an error union and
the other loop test; three loops outside the family; ten mutants) and std's `fs.File.readAll` of Zig 0.15.2 and
0.14.1, for x86_64- and aarch64-linux (`tests/roadmap/env-boundaries/EnvStd15/Inv.lean` and the other three translations'
`Inv.lean`; `FileClose/`: `fs_File_readAll_spec`, total, for every host that meets ENV-01's contract). The bytes there
need not be initialized (`offered` over `bytesAt … ys.toArray`).

### Implemented: the keeping walk (list walks whose locals keep nodes)

A cursor walks a singly linked list to its end, and the loop's pointer locals keep nodes that it has
passed: the best fit and its predecessor, the last node, the first match. Such is the search of the
free list in the patched `std.heap.ArenaAllocator.alloc`. The list-walk family has no place for the
kept nodes: the client needs to know which nodes the locals point to, in order to unlink one.

The invariant holds the nodes passed as one library assertion (`ZigLean/Sep/Inv/Walked.lean`):

    F.loopN.inv … xs s0 s n = ∃ ys zs, ⟪xs = ys.reverse ++ zs ∧ zs.length = n ∧ pinned locals ∧ facts⟫ ⋆
      walked N F.loopN.step s0.it s0 s.it s ys ⋆ listSeg N s.it none zs (⋆ plain)

`walked N R hd s₀ tl s vs` says that the nodes `vs`, last first, lead from `hd` to `tl`, and that the
locals went from `s₀` to `s` by one step `R C s' s` for each node `C`. It is stated for every node
assertion `N` and every relation `R`. The generator (`Air2Lean/InvGenKeep.lean`) runs the body on
expressions, as the offer family does, and reads `R` off it: `F.loopN.step` says what each repeating
path sets the pointer locals to, one disjunct per way. For the arena's search it is

    s.it_prev = some C ∧ (s.best_fit_prev = s'.it_prev ∧ s.best_fit = some C ∨
      s.best_fit_prev = s'.best_fit_prev ∧ s.best_fit = s'.best_fit)

The generator gives no local a role. A client reads what it needs off the exit post by lemmas about
`walked` for every `N` and `R`: the whole list (`walked_seg`), the last node (`walked_last`), a kept node
with the nodes before and after it (`walked_kept`), and also its predecessor (`walked_kept_prev`). A node
joins `walked` by its constructor, so `fsym` needs no update for the step. Rejected were a predicate with
fixed roles (cursor, last, chosen, predecessor), which fits one search only and needs two updates and a
case split per loop, and one with optional roles, whose unused ghosts nothing determines.

The specification gives its inputs by `--contract`, told apart by their type: **the node's assertion**
(a definition `params → Ptr → V → Option Ptr → FAssn`), the contracts of the functions that the body calls,
and **conditions** on the loop's parameters (a definition `params → Prop` whose parameters have the names
and types of the loop's; the invariant states it, so the client proves it at the loop's entry). Three kinds of
facts are candidates, which Houdini pruning drops where the walk of the step does not keep them:

* `Known s.c` for each pointer local: it is null or not `undefined`, so a null test may read it;
* `s.c = none → s.k = e` for a local `k` that changes only when `c` is set to the node, with `e` the one
  constant that the function assigns to `k` outside of the loop (else the value at the loop's entry);
* `s.c = none → ys.length = 0`, so at the exit `c` is null only for the empty list.

A fact that does not hold is left out and named in the record (`pruned`), also from the exit post (`Fact.post?`). In the arena the last one needs
the condition `Fits` (a request that wraps around would leave the first node unchosen).

Outside the family, each with its reason: an exit at a node (`break`, `return`), an exit that changes a
local, a cursor that goes on to something else than a pointer loaded from its node, an inner loop, and
more than 64 paths. A walk that keeps nothing and adds up nothing is the list-walk family's. The relation is about the
pointer locals only: that the kept node is the *best* one is not stated.

**A sum over the items** (`countListCapacity`): a word local that every iteration adds to or leaves. What it adds may be
any function of what the node holds (the arena's node has a packed size word, and the summand is that size less the
header; `above` of `keep.zig` adds the values from a parameter on), so the generator does not read it off the body: the
specification names the sum, a definition `M : params → List V → Nat` given by `--contract`, whose parameters before the
list have the names and types of the loop's or the node's. A sum with other parameters is another loop's; one over
other items than the node's gives the loop no invariant, with that reason, and a number of no list is refused. The
candidate is `s.k.toNat + M zs = s0.k.toNat + M xs` over the nodes left, with `s0.k.toNat + M xs < 2 ^ w` as an entry
obligation, so no checked addition overflows. Pruning drops the equation of a sum that is not the local's, and **the bound with it** (`Fact.for?`; the
record names the fact that it was for): every iteration keeps the bound, so on its own it would stay and
a client would have to prove it of the wrong sum (`total` of `keep.zig` counts in a `u32` what it adds up in a `u64`). A walk that only sums keeps no pointer: its nodes passed are `listSegRev N s0.it s.it ys`, which the exit
post gives back as the whole list (`listSeg_of_passed`).

Clients: the arena's `countListCapacity` in the three translations (`ArenaSpec*/WalkInv.lean`, from the node and the
sum `Core.capacity`), where the induction `count_loop` is deleted; its search (`tests/roadmap/alloc-arena/ArenaSpecFixed/SearchInv.lean`, specification
`SearchSpec.lean`, theorem `search_ct`), where `Inv375`, `Exit375`, `loop375_step`, `loop375_ct` and the
library's `NodeLayout.Search` with its two updates are deleted; and `tests/roadmap/loop-tactics/keep`
(`keep.zig`: the last node, the largest item, the best fit with its predecessor, which `take` unlinks; two sums
in words of two sizes, and the sum of the items from a parameter on with the last such node; two loops outside the family; mutants of the invariants).

### Implemented: the sweep (counted loops over items, handled by contracts)

A counted loop reads item `i` of a fixed vector, or of a slice in memory, and handles it by calls or by an inner
loop. Such are `std.heap.ArenaAllocator.deinit`'s loop over its two lists and the loop of `Io.Threaded`'s
`fileClose` over a slice of files. The slices family
offers one call the *rest* of a slice; here the item is a value, a call may own any assertion of it,
and several calls may handle it one after another.

**The items of a vector** (`n` a literal). The invariant is `swept n A B i ⋆ frame` (`ZigLean/Sep/Inv/Swept.lean`): `A` of the items below the
index and `B` from it on, for any `n` and any two assertions `A` ("after") and `B` ("before") of an
item. Two registered updates move it: `swept_next` puts the handled item with the others and takes the
next one, and `swept_all` is the exit (`sweptAll n A`). An item names its own bound
(`inBounds n i fun h => …`) and a vector's item as the program does (`v[i]`). The item at the index stands behind the loop's own
test `i < n`, so no proof splits the index into its values: at the entry (index `0`) and at the exit
`swept` and `sweptAll` evaluate to the items' assertions.

The generator (`Air2Lean/InvGenSwept.lean`) reads `A` and `B` off the contracts of the commands that
an iteration runs, given by `--contract`: a call's, or an inner loop's (a theorem about
`(Zig.loop B again).run s`), which makes the inner loop opaque. It composes them in the order of the
iteration: what a command requires is what the earlier ones left, or else it is required of the item.
What is about the item's value or a variable of its own is the item's; a resource that comes back
unchanged and is not about the item is the frame. A contract's variable per item (the value of a
cell, a list) is a ghost: a parameter per item, packed as a vector (`#v[⟨v0⟩, ⟨v1⟩, …]`, at most 64),
or an existential inside `B` where nothing after the item names it. If every contract is total, so is the
loop, with the measure `n - i`.

#### Items by a specification: several ways and a result flag

An iteration may handle its item in several ways (`if (resize) … else if (alloc) … else ok = false`), and
what it leaves may depend on a local. No single composition of the contracts says what the item becomes
then. The specification says it, as a definition of type `Zig.ItemSpec φ α γ` given by `--contract`:

* `before a g` and `after f a g`: the item `a` (what the body reads at the index: a tuple with a component
  per vector) with its ghost value `g`, before and after it is handled;
* `f : φ` is a local on which `after` depends, as the result `ok` of a loop that goes on after a failure
  (`Unit`: none). `weaker f f'` says which changes an iteration may make, with the proof `weakens` that
  every item handled before stands them. A Boolean that only falls is `ok' = true → ok = true`;
* `frame`: what the loop uses for every item and gives back.

The flag fits because `swept_next` lets the handled items weaken in the step that adds the next one: its
hypothesis `Weakens n A A'` is `∀ i < n, EUpd (A i) (A' i)`. For `S.done f` and `S.done f'` it is
`S.weaker f f'` (`ItemSpec.done_weakens`) or `f' = f` (`ItemSpec.done_same`).

The generator matches by types alone: each component of `α` with the one vector of that type which the body
reads at the index, `φ` with the one local of that type which an iteration changes, and the specification's
parameters with the loop's; an ambiguity is a rejection. A specification whose items are not the loop's is
passed over. The other contracts are the rules that `fsym` walks the step with. Their hypotheses that say
nothing of an iteration are the step's, and an equation among them is a fact. A definition that is a
proposition is a condition of the step. `fsym` checks every way through the body, so the invariant needs no
bound on their number. The invariant is of partial correctness.

#### The items of a slice

The items of a slice, or of an array behind a pointer, have any number. An item is loaded in the iteration
(`Zig.load T a (base.elem size i)`) from a base that the loop does not change; several bases side by side
(`for (xs, ys) |x, y|`) give a tuple. The items are a list `xs`, which is a parameter of the invariant, and so are the
ghosts of the contracts: an element of `xs` is what the loop loads together with the item's ghosts
(`Io_File × FileLog`). The invariant splits the list at the index:

    xs = zs ++ ys ∧ s.i.toNat = zs.length ∧ bound.toNat = xs.length ∧ slice.len.toNat = xs.length
    eachItem (handled A) zs ⋆ eachItem B ys ⋆ itemCells slice.ptr align (xs.map (·.1)) ⋆ frame

`itemCells p a l` (`ZigLean/Sep/Mem/ItemCells.lean`) owns the items `l` in memory, one `pts` per item; `eachItem P l`
(`ZigLean/Sep/Inv/Swept.lean`) is `P` of every item, a definition by recursion that `fsym` unfolds at a
constructor. The loop's test takes the next item off `ys` (`zs.length < (zs ++ ys).length`), and the updates
`handled_next` and `handled_all` move it to `zs` and close the exit. The invariant holds at the entry with `zs = []`. No
lemma about the client's list is needed. A loop that only reads its items (no contract requires or leaves anything of them)
gets the index and the cells alone. A fact that a call needs of an item is one of the handled item too. A slice that a
proof owns as an array (`up (arr p v)`) converts by `EUpd.itemCells_of_arr`, which `fsym` uses by itself, and
`EUpd.arr_of_itemCells`, which the proof names.

#### Outside the family, and its clients

Outside the family, each rejected with its reason: an exit before the last item (`break`, `return`), a bound that
the loop changes, a contract that depends on the item's index, calls that take an item's resources and leave nothing of it
(a `free` per item of a slice: no such client yet),
an item handled in several ways without a specification of it (an `ItemSpec` is about the items of a vector), a flag
that may change as `weaker` does not allow, a resource that is not about the item and that the iteration changes (an
accumulator), a contract that names a computed value or another local, fewer items than the loop counts,
and an inner loop without a contract.

Clients: `deinit` in the three translations of the arena (`tests/roadmap/alloc-arena/ArenaSpec*/HeadsInv.lean`,
from the inner loop's contract `loop19_ct`), where `Inv9`, `Exit9`, `loop9_step`, `loop9_ct` and
`Lists9` are deleted; the retaining `reset` in the same translations (`RetainInv.lean`, from `Core.retained`),
where `Inv66`, `Exit66`, `Lst` and the walks of its body per index (`Loop66C0`, `Loop66C1`) are deleted; and
`tests/roadmap/loop-tactics/sweep` (`sweep.zig`: four cells with one call
each, three cells with two calls each, three lists with an inner loop each, three cells with limits handled in
three ways with a result that falls; three loops outside the family; mutants of the invariants and of the
translation). Of slices: `Io.Threaded`'s `fileClose` in eight
translations (`tests/roadmap/env-boundaries/EnvThr*/Inv.lean`, from `closeFd`'s contract), where the hand-written
`loop21.inv` and `.post` and the lemmas about a split list of files (`filesWith`, `filesWith_snoc`,
`filesWith_split`) are deleted; and `tests/roadmap/loop-tactics/items` (`items.zig`: one call and two calls per item, an item
that is a struct, two slices side by side, an inner loop, an array behind a pointer, a call that needs a fact of
the item, a call that only reads; three loops outside the family).

### Implemented: arrays written by index (ledger #invgen-indexed-fill)

A counted loop that stores item `i` of an array in iteration `i` (`Air2Lean/InvGenIndexed.lean`): `w[i] = f(i)`,
`w[i] = w[i - 1] + w[i - 2]`, `s[i] += v[i]`, for every length, every type of the items and every bound that the loop does
not change. It is the sweep over the items of one memory: the reading (`Offer.steps`) and the definitions
(`Swept.output`) are the sweep's, and only the assertions differ. The body's stored value, as a term over the index `u` and
the array's items, is the loop's step `t`; the library states the array (`ZigLean/Sep/Inv/Fill.lean`).

* **No item is read, or items at `i - c` only.** The array may be undefined before the loop, so the invariant owns its bytes:

      F.loopN.inv … h s0 s = ∃ w, ⟪… ∧ w.size = h.size ∧
        FirstItems (fillUp t s0.i s.i (itemAt T h)) w s.i⟫ ⋆ up (regionIn p A S K al w) ⋆ …

  with `h` the bytes at the loop's entry, which the caller's atom gives, and `al` the alignment of the store: the caller's
  region may have a stronger one, and the walk weakens it. `fillUp t lo hi f` is the items `f` after the stores
  of `t u` at the places `lo ≤ u < hi`. So nothing is asked of the caller about what the items are, only that those below
  the first index are there. A checked difference `i - c` gives the entry condition `c ≤ s0.i`.
* **The item at the index is read.** The array is a value then (a `Vector` where the index is checked against a literal,
  else a list), and it is folded as a local is: `Folded (fun u y => y.setIfInBounds u (t u y)) s0.i h s.i w`.

`fsym` walks them by the pure rules `FirstItems.fill_start` and `FirstItems.fill` (the entry and one store) and by those of
the fold. A client says what the items are where it reads the exit post: `fillUp_eq` (and the rules over it,
`FirstItems.of_fillUp`, `EUpd.region_fillUp`) asks that each step gives the item of its own function `g` from the
earlier items of `g`, and `foldUp_set_getElem` gives an updated array item by item. These are statements about the
values only; the walk of the memory is the generated part.

The locals that an iteration keeps are one equation of structures, `s = { s0 with i := i' }`, in the invariant and in the
exit post (`Swept.output`, so in the sweep too). The caller's walk replaces the locals by it. With one equation a field, a
caller with several pointers in its locals is left with two names of each, and `fsym`'s arithmetic does not rewrite with
equations of pointers (ledger #fsym-pointer-equation).

What the body reads besides is owned as it is. A load of several items at once (`p[4 * i ..][0..4]`) reads a list of
single ones (`vectorFrom`), and a store of several bytes at a computed index (`4 * i`) is an item of that size. A call in
the stored value needs an equation (`--contract`), unless its definition is its value.

Clients: SHA-2's `round` and `final` (`tests/roadmap/std-sha2`, 8 loops of SHA-256 and SHA-512 in two translations: the
block's words, the message schedule, the sum with the hash value, the digest's bytes; the 24 hand-written definitions,
`Added` and `Digested` are deleted), and `tests/roadmap/loop-tactics/indexed` (`indexed.zig`, Zig 0.17.1 and 0.16.0). Outside,
each with its reason in the record: two stores to one array in an iteration (`twice`), an exit before the last item
(`upTo`), and an item read at an index that is not known to be written (`shifted`). A stored value in a local that the loop
changes (`powers`) belongs to the next family.

### Implemented: values folded over items (ledger #invgen-fold-by-crc)

A loop that goes through items and moves locals or cells by a value of themselves and of the items passed: a checksum, a
hash, a digest (`Air2Lean/InvGenDigest.lean`). The items are passed by an index that goes up by 1 below a bound, or at the
front of a slice in a local that gets shorter by `c` items (`while (next.len >= c) next = next[c..]`). The new value of
each changed place is read off the body as a term `f u x` over the number `u` of the iteration (or the index), the value
`x` before and the items `v`; its calls and operations stay as they are, so the function that is folded may be any. The
invariant of the slice form, with `n = (s0.next.len - s.next.len) / c` iterations made, is

    F.loopN.inv v s0 s = ⟪s.next.len ≤ s0.next.len ∧ (s0.next.len - s.next.len) % c = 0 ∧
      s.next.ptr = s0.next.ptr + size * (s0.next.len - s.next.len) ∧ … ∧ Folded f 0 s0.h n s.h⟫ ⋆ up (arr s0.next.ptr v) ⋆ …

and with an index `Folded f s0.i s0.h s.i s.h`. A folded cell has its value under a quantifier. `Folded f lo x₀ n x`
(`ZigLean/Sep/Inv/Fold.lean`) says that `x` is `x₀` after the steps `lo ≤ u < n`; a step that reads another changed value
has that one's fold up to `u` in its place. `fsym` proves the entry by `Folded.start` and the iteration by `Folded.step`.

The generator knows no specification function. A client turns the exit's fold into its own: `Folded.foldl` where the step
is `g x v[u]!`, `foldUp_vectorFrom` where it reads `c` items at once, `foldUp_congr` and `foldUp_pair` before them.

The ≤0.16 casts between a word and its bytes (`Zig.reprCast`) are read as the 0.17 `BitCast` by equations of the library
(`ZigLean/VecCast.lean`), which the walks use too (`fsym_norm`), so the invariants need no contract file for them.

Clients: `tests/roadmap/asm-crc32` (the CRC-32 and CRC-32C loops: the `crc32x` instruction over eight bytes at once and
std's table lookup over single ones; the 12 hand-written definitions are deleted), and
`tests/roadmap/loop-tactics/digest` (`digest.zig`, Zig 0.17.1 to 0.14.1). Outside, each with its reason in the record: two
values computed from each other (`crossed`), an exit before the last item (`until`), two ways through an item (`either`),
two iterations that store at one place (`halves`), and a value stored into the items that are read (`into`).

**Arrays stored from their end, or from a local that the loop changes** (ledger #invgen-store-from-end). An iteration may
also store an item into an array that it does not read, at `c * i` bytes or at `a - i` for a distance `a` that the loop does
not change. The array's bytes are one more folded value:

    Folded (fun u w => writeBytes w (size * (a - u)) (Enc.encode (t u))) s0.i h s.i w ∧ w.size = h.size

with `t u` the stored item; a folded local in it is that one's fold up to `u`. The invariant owns the bytes
(`regionIn`), so the array may be undefined before the loop. Its facts are about the first iteration, which stores at the
greatest place: that place is inside the array, and `a - i` does not wrap. A client reads the exit by
`Folded.writes` or `EUpd.region_writes` (`ZigLean/Sep/Inv/Fill.lean`): the places differ, so each item is the one that its
iteration stored, and the bytes at no place are unchanged. Refused: items that overlap, a place that goes neither up nor
down with the index, a distance that the loop changes, two stores into one array, and an item of the array that is read.

Clients: the length's bytes that `final` of SHA-2 stores from the buffer's end (SHA-256 and SHA-512, the two hand-written
invariants are deleted), `digits` and `reversed` of `loop-tactics/digest`, and `powers` of `loop-tactics/indexed`.

**Values folded by operations that may fail.** A checked product (`p *= x`) or a flagged float operation (`s += x * y`
under `@setFloatMode(.optimized)`) has a value only under a premise: that the product does not overflow, that the
expression `Fits`. The family takes the value from an equation with premises (`--contract Zig.mul_unsigned_of_lt`, or the
equations of `ZigLean/Sep/Inv/FastFold.lean`), so the step of the fold is a term as before. The invariant does not state
the premises, because the generator cannot know why they hold. The check of the step assumes them at the locals of the
iteration, and the invariant's doc comment lists them. A client owes them: its walk goes through the iteration, stops at
each operation with the premise as a goal, and the client closes it from the premise of its own statement. If it cannot,
its theorem fails. The generated file adds no assumption to any proof.

A client's premise speaks of its specification function, the goal of the value so far. `Folded.eq_rec` says that a fold
whose step is the function's recursion is the function; `Folded.dot` is the instance for `FExpr.dot`.

The items may be owned as a region of bytes with known first items (`regionIn` and `FirstItems`, the form of a statement that
says nothing of the bytes behind the items). The family owns every array that the loop only reads like this if the load rule
`Zig.FTotalTriple.regionLoadFirst` is given as a contract, and as `arr` otherwise. Refused with it: the front of a slice
that gets shorter, and several items loaded at once.

Clients: `run` of `tests/roadmap/fast-math` at four Zig versions (a running dot product; the 12 hand-written definitions are
deleted, the statements are unchanged), and `tests/roadmap/loop-tactics/partial` (`partial.zig`, Zig 0.17.1 to 0.14.1): a
checked product, one in memory with a hash beside it, a float dot product and Horner's rule. Outside, each with its reason in
the record: the front of a slice (`front`), an exit before the last item (`until`), two ways through an item (`either`), an
operation without an equation (`quotients`), and two values computed from each other (`crossed`).

### Implemented: values folded by a call (ledger #invgen-fold-by-call)

The loop goes through an array in blocks of `c` items, and a call with a contract (`--contract`) computes the new value
from the old one and the block (`Air2Lean/InvGenCalls.lean`): a hash's block function, or a callee that returns the new
value. The value is in the cell that the call writes, or in a local. The contract owns the **whole** array `arr p xs`; it
names the block by a pointer `q` into it, with the pure premises that place `q` (the same allocation, at or behind `p`, a
whole block left), and its value reads `xs` at `(q.off - p.off).toNat`. So one contract serves every iteration, and the
array needs no split in the invariant.

The generator opens the contract at the iteration's pointer `p1 + size * i`, and the postcondition's value gives the step
of the fold: with `x` for the old value and `c * u` for the distance from the first block,

    F.loopN.inv … xs h s0 s := ∃ w, ⟪… ∧ (s.i - s0.i) % c = 0 ∧ s.i ≤ bound ∧
      Folded (fun u x => step x ((xs.drop (s0.i + c * u)).take c)) 0 h ((s.i - s0.i) / c) w⟫ ⋆ up (pts state w) ⋆ up (arr p1 xs) ⋆ …

for whatever `step` the contract states. The contract's other premises become facts of the invariant where they are about
the parameters. The generator names no function, and the walk checks the step from the same contract. A client turns the
fold into its own function by induction (`foldUp_succ`) or `Folded.foldl`.

Refused, each with its reason in the record: a test that leaves less than a block, an exit before the last block, two ways
through an iteration, and a value that a call computes from another one that the iteration changes.

Clients: `update` of SHA-2 (SHA-256 and SHA-512: `StdSha2/BlocksInv.lean` from `round_blocks`, whose hand-written
definitions are deleted), and `tests/roadmap/loop-tactics/blocks` (`blocks.zig`, Zig 0.17.1 to 0.14.1: a value in a cell, a
value in a local, two values over the same blocks).

### Implemented: the order of a binary heap (ledger #invgen-heap-order)

A loop that exchanges item `i` of an array with another one and goes on from there (`Air2Lean/InvGenHeap.lean`): with its
parent, the item at `(i - 1) / 2`, until it is not before it (**sift up**), or with a least child, at `2 * i + 1` or
`2 * i + 2` below a bound, until none is before it (**sift down**). The paths of the body say which one it is. The
comparison `lt` is read off the test of the two items on a path that repeats: an operation on the items or their
fields, or a call whose value an equation says (`--contract`).

The invariant says what the exchanges have done, not that there is a heap (`ZigLean/Sep/Inv/Sift.lean`):

    F.loopN.inv … h s0 s = ∃ w, ⟪… ∧ SiftUp lt (itemAt T h) s0.i (itemAt T w) s.i ∧ s = { s0 with i := i' }⟫ ⋆ up (regionIn p A S K al w) ⋆ …

So it holds for any comparison function and any items, and it asks nothing about the order of the caller, who does not
have to name the length of its heap either. The exit post says that the item is in its place (`SiftedUp`, `SiftedDown`). A
client gets a heap from it by a pure rule: `SiftedUp.heap` and `SiftedDown.heap`, for a weak order (`WeakOrder lt`) and items
that were a heap but for the one at `s0.i` (`HeapUp`, `HeapDown`), at any length above `s0.i`; `SiftedUp.perm` and
`SiftedDown.perm` say that the items are the same ones.

The items are a function of their index, in two forms. Where the indices are checked against a literal, the array is a region
of bytes, whose items may be undefined from some index on; the invariant asks for the ones that the loop may read
(`HasItems`). Otherwise it is the list behind a slice (`listAt`). `fsym` checks that the tests of an iteration make its child a
least one, by one rule for each way of comparing: each child against the least item so far, or the children first and the
lesser one against the item.

Clients: the event queue of `tests/roadmap/wasm-correspondence` (`des_queue_drain`, two of its four loops in 8 translations:
events of 16 bytes in a local array, ordered by a call), and `tests/roadmap/loop-tactics/sift` (Zig 0.17.1 to 0.14.1; both
directions, both ways of comparing, signed and unsigned words, a greatest item first, a local array). Outside,
each with its reason in the record: a child that is not compared (`leftOnly`), the greater child (`wrongChild`), an item that is
moved and not exchanged (`lost`), and a heap with four children an item (`wide`). Zig 0.15.2 and 0.14.1 read each item of a
local array through a copy of the whole array, so `least` has an invariant from 0.16.0 on only.

### Implemented: the contents of a structure (ledger #invgen-heap-order)

A loop that moves items: it pushes the items of its input on a structure, or pops them off, or both
(`Air2Lean/InvGenContents.lean`). The **structure** is an array with its length in a local; the items below the length are
the **contents**. All of this is read off the body's paths:

* the length: a local that a path raises by 1 where it stores an item at the old length (a **push**), or lowers by 1
  where it loads one at the new length (a **pop**, of that item or of the first one, whose place it takes);
* the order: an inner loop of the heap family makes the structure a **heap** by that loop's comparison. Without one it is a
  **stack**;
* the input: an index that goes up by 1 below a bound, and the items of one other array that are loaded at it;
* the measure: the iterations left if there is an index, else the length;
* the bound of the length: from the program's own test, else from the iterations left.

What the loop computes comes from the specification: **a function of the contents**, given by `--contract`. It says what the
program's result is from there on. Its last parameter is the list of the contents. The others are, by their types, the
items of the input that are left (a list), the number of iterations left (a `Nat`), and locals that the iterations move, in
order. The invariant says that its value has not changed since the entry (`ZigLean/Sep/Inv/Contents.lean`):

    F.loopN.inv … r0 s0 s = ∃ ws, ⟪… ∧ HeapOrder lt (itemAt T ws) s.n ∧ Contents R (f (listFrom xs s.i) s.x) (itemAt T ws) s.n r0⟫ ⋆ up (regionIn p A S K al ws) ⋆ …

`Contents R g items n r0` says that `g` has the value `r0` at every list that is the contents by `R`: the items themselves
for a stack, the last one first (`Eq`), and any order of them for a heap (`List.Perm`). An exit says the same of the value
returned; where the loop's test has found the structure empty, `f` is taken at no contents. So the function is the only
link between the loops of a function: the exit of the loop that pushes is the entry of the one that pops.

`fsym` checks the step by one library rule for each way of moving an item (a push, a push that a sift up repairs, a pop of the
last item, a pop of the first one that a sift down repairs), over a region of bytes and over a list. Each leaves an equation
between two values of the specification's function, which the client's own equations decide (`@[fsym_arith]`: one for each
way of moving an item). A pop from a heap may use that the item is a least one (`Least lt x c`), and the client says
that its function does not depend on the order (`Respects List.Perm f`). The generator knows no function, no element type and
no comparison: it takes the first given function whose parameters fit and with which `fsym` checks the step.

Clients: the two outer loops of `des_queue_drain` (`tests/roadmap/wasm-correspondence`, 8 translations: events in a local array,
pushed from a generator's state and popped into a hash), whose hand-written invariants and lemmas are deleted, and
`tests/roadmap/loop-tactics/moves` (Zig 0.17.1 and 0.16.0: a stack in a slice, a stack that one loop pushes on and pops
from with exits in between, and a heap whose first item is a greatest one, in a slice and in a local array). Outside,
each with its reason in the record:

* an iteration that moves two items (`twice`), or a length that is computed;
* a pop where no test and no index says that there is an item (`blind`), and pushes that nothing bounds;
* a store outside the structure (`unload`: popped items that go to another array), two input arrays, and an input read at
  another place than the index;
* a program that computes another value than the function (`skewed`): the record has the equation that `fsym` could not
  prove.

Not covered: a queue that takes items out at a second index (first in, first out: the contents then start at that index), and
a structure behind functions (`push(q, x)` as a call, whose contract says what becomes of the contents). Both change what the
contents are read from, not the invariant's shape. The arithmetic compares a word argument of the function as it is written
(ledger #arith-word-argument), so a client writes a word that the program computes by checked arithmetic or a cast by
its value (`Order.lean`: `BitVec.ofNat 64 e.seq.toNat`).

### Implemented: loops of a labelled `switch` (ledger #invgen-switch-loop)

The translation of a labelled `switch` is a loop whose selector is the local `dispatchValueN` and whose exit
`.dispatchN` repeats it with the next state. The family (`Air2Lean/InvGenSwitch.lean`) runs the body once for each
state, so each path is a transition of a state machine. It reads off the transitions

* the **data**: an index that goes up by 1 below a bound, or a local that goes down. A transition that moves it passes an
  item;
* the **rank** of a state: the longest way from it by transitions that pass no item. A cycle of them is refused, with the
  states on it, because the loop may not end there. The measure is `B * data + rank`, with `B` above every rank;
* the facts of a state: what every transition to it has tested of locals that it leaves alone.

What the loop computes comes from the specification: **a function of the state and of the items left**, given by
`--contract`. The invariant says that its value has not changed since the entry (`ZigLean/Sep/Inv/Switch.lean`):

    F.loopN.inv … xs s0 s = ⟪… ∧ Pending (fun l => (s.count.toNat + f s.dispatchValueN l) % 2 ^ 32) xs r0 s.i⟫ ⋆ up (arr p xs) ⋆ …

where `r0` is the same value at `s0`. The function's first parameter is the state. The others are locals that the
iterations move, by their types in order, and the items left: a list, or their number. If the function is a number and
one word local is moved that it does not take, that local counts, and the function is what is still to be added: modulo
the word's size, or exactly if the program checks the sum. The caller then owes that the whole sum is a word. An exit says that the value is
the one returned or the one in the local. The generator tries the given functions of a fitting type and takes the first
one with which `fsym` checks the step.

An enumeration's states are its values. An integer's are the constants that some transition goes to, and any other
word. A `switch` inside a state may continue the outer one: the inner loop is read first, and its exit to the
outer `switch` says what the outer one's function has still to compute there. If both have states of one type, the
generator tries each given function of it for the outer one.

A next state may be **computed**, in two ways:

* by a transition that passes an item (`continue :sw input[i]`, an interpreter's dispatch): the next state is any state,
  and the measure goes down by the item;
* where no item is passed, the selector itself has to **count** (`else => |v| continue :sw v - 1`): each transition
  takes a number away from it, or each adds one below a bound that the loop tests. The selector is then the data. The
  measure is the selector, or the bound less the selector, and the states have no ranks. A local that the
  iterations set to the computed next state holds the selector at the start of each iteration (a **mirror**): the invariant
  says `s.f = s.dispatchValueN`, and the function takes the state instead of it.

A function of the specification has to be written so that the walk's arithmetic can read it: by the state and the first
item, with `if` rather than a Boolean `&&` of a test and a recursive call. A state whose value needs no item (a dead state)
needs a lemma that says so (`@[fsym_arith]`, `SwitchSpec.accepted_dead`).

Clients: `countTokens` of `tests/roadmap/dispatch-templates` (Zig 0.17.1 and 0.16.0), whose rank, invariant, measure,
exit post and step proof were written by hand and whose theorem is now one `fsym` walk, and
`tests/roadmap/loop-tactics/switch` (the same versions: an enum and an integer selector, a state that is entered only
where an item is left, nested switches with a checked count, a pure function that counts down, a next state read from the
input, selectors that count down and up, a nested one with a mirror), and the two loops of `countdown` in
`tests/roadmap/dispatch` (hand-written AIR, both selectors words), whose invariants, measures and step proofs were written by
hand. Outside, each with its reason in the record:

* a cycle that passes no item (`spin`);
* a next state computed without an item passed, by anything but a number added or taken away (`halve`: `v / 2`);
* a selector that counts, with a transition to a constant state against its direction (`bounce`);
* a loop in a state that is no labelled `switch`, a store, an item read at another place than the index, and a step of
  more than 1.

One shape is accepted by the family and not yet proved by `fsym`: a function that takes a word which the program computes by
other operations than the specification (`value * 10 + (c - '0')` widened by casts). The arithmetic compares such an
argument only as it is written.

### Implemented: loops over a protocol's shared state (ledger #invgen-protocol-loop)

A thread that waits for others runs a loop such as `while (!ready) cond.wait(&mutex)`. Its proof is a `WP` in a protocol
(`Zig.Conc.Proto`), and its invariant is about the ghost state that the threads share. The part that matters is the thread's
**place**, its ghost value.

**Input.** The specification is the protocol, by its **steps**: the theorems `P.WP t (call …) Q G m d` that say from which
place the thread may make a call (a premise `P.inv (upd G t place) m`) and at which place it is after it (the post). They
are the protocol's own operations (`Proofs/Shared/Handoff/Ops.lean`), given by `--contract`. A step may also be a
definition of a proposition, for one that a later module proves. A step is any command: a call, a store under a mutex, an
atomic operation, a spawn or a join. Its post may give the place at an earlier memory (`∃ m₁, P.inv (upd G₁ t place) m₁ ∧ …`):
between a spawn and the store of the thread's handle, the invariant does not hold of the memory now.

**What is read off the code** (`Air2Lean/InvGenProtocol.lean`). The loops are those of a **code structure**, which stands
for the generated code of several translations: its fields are the parts (`body`, `again`), with their equations over
normal forms (`body_eq`, `main_eq`). `scripts/invgen.py` lists the modules (`STRUCTURES`); no export is behind one, so
the hash of the module is the fingerprint of its loops. The loops of a translated function are read the same way. The generator reads the paths through the body, the exit test at the end of
each one, and the steps on it.

**The invariant.** A path that repeats the loop ends at the place that its last step gives. The invariant is that step's
post, without what it says of the call's value and of the stops left:

    K.body.inv … (_ : σ) G m _ = m.current = t ∧ ∃ rL, P.inv (upd G t (gH rM rL { ph := .run })) m

The variables of the step that it names are its parameters. The generator proves nothing by the steps and does not walk the
body, because their premises (which mutex, which environment) are the arguments of the module's proof: the record says so
(`unwalked`), and a wrong invariant fails in that proof.

**A place that a local counts.** If the steps of an iteration move the thread, its place may be a function of a local that
the iteration changes: `work` of `mutexCounter` is at `gOut ids rp k` after `k` rounds, and its local `i` is `k`. The generator
follows the locals along each path that repeats the loop and takes the ones that the path adds a number `d` to. In the last
step's post it looks for the natural-number variable `k` such that every path leads from the place at `v` to the place at
`v + d`. The invariant is the post with the local's value for it:

    K.count.inv … (s : K.σ) G m _ = m.current = t ∧ ∃ k, (K.i s).toNat = k ∧ k ≤ 2 ∧ P.inv (upd G t (gOut ids rp k)) m

The bound comes from the steps' premises (`k < 2` of the increment). Another local that counts together with the first one
gets its own equation, so a checked sum of it does not overflow. The number at the entry (the local's start, if the code
tells it) has to be the place's at the last step before the loop. Without a step before the loop, the walk's own premise says
where the thread is.

The walk uses `Zig.Conc.Proto.WP.loop_count`: `WP.loop_on` for a loop that ends when the local is a given number, so what
follows the loop starts at the place of that number.

**A step whose operation is a parameter of the code.** A code structure can take an operation as a parameter, as the
receiver of a hand-off takes its condition wait (`ReceiverCode`): any wait will do that leads `main` from its place to its
place. The step is then a theorem for **every operation that meets an obligation** (`Zig.Handoff.wp_wait`), the theorem
over the structure has the obligation as a hypothesis, and each implementation proves it. A command whose head is a part of the
code takes such a step only. The step says nothing of a name, so a code with a second operation of that type is refused.
What the post says of the thread's part (`T rM'`) becomes a fact of the invariant:

    ReceiverCode.body.inv Lo prodOf T (_ : σ) G m _ =
      m.current = 0 ∧ ∃ rM' rL', T rM' ∧ (proto Lo prodOf).inv (upd G 0 (gH rM' rL' { ph := .run })) m

**A place that the value read last gives** (`Air2Lean/InvGenFollow.lean`). A load of a futex word or a compare-exchange has more
than one outcome, and each one leaves the thread at another place. Such a step is stated in continuation form, for every post `Q`:
`(∀ …, facts → P.inv (upd G₁ t place) m' → Q (v, s) G₁ m' k) → P.WP t (cmd.run s) Q G m n`, with a case for each outcome
(`FEvent.wp_load`, `FCond.wp_post`). The generator reads each outcome as a way of its own. Its value decides the tests that
follow, so the outcomes with which the code leaves the loop fall away. The generator follows the place from step to step. The place at the
end of a way that goes round again is a place of the loop:

* a value of the outcome that a local holds is that local (`K.sst s`), any other is an existential. What the outcome says of
  it is a fact, and so is what it says of the memory, if no command follows the step;
* the place at which the loop is entered is one more place, if it is not an instance of the others. The invariant is then
  `∃ g, (g = place₁ ∨ g = place₂) ∧ P.inv (upd G t g) m`.

The signaller's loop of `Thread.Condition` and the loop of a pusher of the lock-free stack:

    ThreadCondCode.sbody.inv K P t C g sh c (s : K.σs) G m _ =
      m.current = t ∧ FCond.SOk (K.sst s) ∧ (… → ∀ all, C.SigPost sh c all m) ∧
        P.inv (upd G t (C.set g (FCond.afterSRead sh c (K.sst s)))) m
    StackCode.pbody.inv pushOf u (_ : σ) G m _ =
      m.current = u ∧ ∃ g, ((∃ h, g = .cas h) ∨ g = .start u) ∧ (proto pushOf).inv (upd G u g) m

The generator then follows the body again from each of these places: a step that is not from there, or an iteration that ends
at none of them, refuses the loop. Two places are compared up to equations that are given with the steps
(`FPlace.set_set`: `E.set (E.set g p) q = E.set g q`). A step's other premises (`E.ph g = .w0`) are not checked: an invariant that
does not meet them fails in the proof, as for the other loops of the family.

**A bound on the stops left.** A function whose post says `d' ≤ d` needs no such bound in the invariant:
`Zig.Conc.Proto.WP.loop_within` is `WP.loop_on` that gives `d' ≤ d` at the exits (from `WP.depth`).

**No exit post, no step theorem.** `Zig.Conc.Proto.WP.loop_on` (`ZigLean/Sep/Inv/Protocol.lean`) is the loop rule with the
goal's own post: an iteration that ends the loop goes on with what follows it. So one `fsym` walks the function through
the loop, and what the thread learns in its last iteration (`ready = true`) stays in the context.

**Outside**, each with its reason in the record (`tests/roadmap/loop-tactics/protocol` and `places` have one loop of each):

* a path that repeats the loop without a step (`spin`): nothing says where the thread is;
* a step from another place than the thread is at (`drop`: the second iteration waits out of the mutex);
* steps that lead from the place to another one which no local counts (`swap`, `loose`), or by another number than the one
  that the iteration adds to the local (`skip`);
* a counting local that starts at a value which the code does not tell (`sinceArg`: an argument), or at another number than
  the thread's place (`ahead`);
* a loop that is entered at another place (`late`), or that no step precedes (`bare`);
* where the steps have several outcomes (`tests/roadmap/loop-tactics/outcomes`): no step on a path that repeats the loop
  (`blind`) or before the loop (`bare`), a second iteration that starts with a step from another place than the first one ends
  at (`leave`), and a loop entered at a place that its step is not from (`late`);
* a loop in the body (`outer`), an exit that the equations do not tell, a call by two of the given steps;
* a call of an operation that is a parameter, where the code has two of its type (`twin`).

**The 18 loops** that had a hand-written invariant over a protocol, and where each part of it comes from:

| Loop | The invariant says | From | Generated |
|---|---|---|---|
| `Shared/Handoff/ThreadCode`, `IoCode`; `Shared/Late/Code` | `main` holds the mutex at `run` | the wait's post | yes (3) |
| `Sync/Gate/IoCode` | waiter `t` holds the mutex at `wl` | the wait's post | yes |
| `Shared/Handoff/CancelCode` (its clients: `cond-cancel`, `cond-timeout`, `io-threaded`) | the same place as `ThreadCode`, with a part in `T` | the post of the wait's step (`wp_wait`, for every wait that meets the obligation), since the wait is a parameter of the code | yes |
| `cond-timed` `receive`, `receiveUntimed` | the same place, with the clock's state | an instance of `CancelHandoffCode`, so the loop above | yes (2) |
| `Threadsync/EventCode` `waitUntilSet` | the waiter at `w1` with its deadline block, and `d ≤ D` | the posts of the wait and of the load, whose value says that the loop repeats; the loop's rule bounds the stops | yes |
| `Shared/MutexCounter/ThreadCode` | the place after `k` rounds, where a local is `k` | the steps' posts, and the local that counts | yes |
| `Iogroup/Counter`, `Threads/CounterCode` (`bump`, the spawns, the joins) | the increments done, the threads spawned or joined so far | the steps' posts, and the local that counts | yes (4) |
| `Shared/Counted/Loop` | the client's own fact `I k`, where a local is `k` | the statement of `work` for every `I` (`I 0` to `I 2`), at the count | yes, by the counted statement in a protocol |
| `Threads/CounterCode` (the contexts) | the slots below `i` are written, and no thread is spawned | what the protocol asks for at its start (`start_ok`), at the count: `main` runs alone before it, so there is no place | yes, by the counted statement in a protocol |
| `Atomics/StackCode` | a place where the push is still to do (`g.pushing u`) | the outcomes of the `cmpxchg`, and the place at the loop's entry | yes |
| `Threadsync/CondCode` (2 loops, one invariant) | the place that the last read state gives (`afterSRead h c (st s)`) | the outcome of the last read, whose value the local holds | yes (2) |
| `event-reuse` | the round `s.i` of the run, with the states of the clock and of the event | the function's statement, at the count | yes, by the counted statement in a protocol |

So the statement of the protocol is enough where each iteration ends at the place at which it started, or at one that a local
counts, also for an operation that is a parameter. The same holds where the
value read last gives the place. These are 15 of the 18 loops. The specification of what holds after the loop gives the other
three ("The counted statement in a protocol").

### Implemented: the retry loop (loops that try until a compare-exchange succeeds)

A loop of the family is `while (true)` around an attempt that returns when it succeeds and goes round
again when it does not. Each iteration starts from the state that the function starts from, and each exit
is the function's return. So the invariant and the exit post come from **the function's statement**: a
definition `params → Prop` that says a triple about the function (`--contract`; the generator does not need
its proof). The family (`Air2Lean/InvGenRetry.lean`) names no function, allocator or local:

* the invariant is the statement's precondition. The generator opens it one definition at a time, by `fsym`'s own
  step (`Zig.Auto.unfold1`, so an `@[fsym_atom]` stays closed), until every local that the function loads before the
  loop equals an existential of its type. Which one is tried, not guessed from a name;
* a local that the loop assigns and that starts with a constant or a parameter keeps that value if the walk
  proves it (else the fact is left out and named in `pruned`), and one that the loop does not assign keeps its value from
  the entry;
* a variable of the statement that only the precondition names, such as the old link of a node that every
  attempt writes, is an existential;
* the exit post is the statement's postcondition at the value returned;
* a variable that only the postcondition names is tied to the local that holds it (`s.local2 = s'`: a function that
  copies its argument into a local before the loop). Without one it is refused, since nothing tells the loop's rule its
  value.

A statement of **total correctness** has a measure too, `0`: the walk must prove every path that goes round again
contradictory, so the family takes exactly the loops whose iterations never repeat. That is a call that is asked again
only at an answer that its contract excludes, such as a system call at `EINTR`, which no answer of the host model is. A
loop with a path that can repeat gets no invariant ("nothing shows that no iteration repeats").

The walks use the rules (`@[fsym]`) of the specification module: a fact of a pure function that the body calls on the
answer (`posix.errno` of a count is `SUCCESS`) is stated there, and the proofs use the same rule.

The check is the walk of the whole function against the statement. For a member of a recursive group (the arena's
`alloc`, whose child can be another arena) the generator does not have the contracts that the calls in the body
need. It then walks the entry and the return with the loop's triple as a hypothesis, and the record says so
(`unwalked`): the step is proved in the module, and an invariant that is not inductive fails there.

Outside the family, each with its reason: a function whose loop does not start from the statement's state,
a loop whose iterations change what the postcondition names, a statement of total correctness whose loop can repeat
(or whose body belongs to a recursive group, where the generator does not walk the step), a loop reached with arguments that
the parameters do not determine.

Clients: the arena's `alloc` (`ArenaSpecFixed/SearchInv.lean`, statement `AllocStmt` in `SearchSpec.lean`), where
`Inv31` is deleted; the loops of std's `posix.write` and `posix.read` around the system call, of total correctness, in
the eight translations of `tests/roadmap/env-boundaries` (12 loops; statements in `<NS>/PosixSpec.lean`, invariants in
`<NS>/PosixInv.lean`); and `tests/roadmap/loop-tactics/retry` (`retry.zig`: a counter with a limit, a push whose weak
exchange may fail every time, a request of total correctness, and three loops outside the family: one that counts what
it did, one that can repeat forever, one that terminates but changes its state; mutants of the invariants and of the program).

### Implemented: the counted statement (a function's promise at the count)

A loop of the family counts a local up to a bound and does one thing per iteration that only a contract describes: a call
through a pointer, a step on an abstract state. What `i` iterations did is what the function that runs the loop
promises for the bound `i`, so the invariant is read off **the function's statement** (`--contract`, as for the
retry loop) and no relation is guessed. The family (`Air2Lean/InvGenCount.lean`):

* finds the local that every repeating path raises by 1 after a test that it is below a bound that no iteration changes,
  and requires that the function enters the loop with 0 there;
* runs the function after the loop for each exit, which gives the value that it returns there;
* takes the statement's postcondition at the value for the exit of the loop's test, with the count in the place of the
  bound. Where a hypothesis says that the bound is a list's length (`items.len.toNat = ys.length`), the list's first
  items stand for the list. An assertion that the precondition has word for word is a frame and stays as it is;
* takes the postcondition at the value returned as the exit post, for each exit, and `bound - count` as the measure;
* reads a fact that gives the number of iterations (the function returns the count, and the statement says `r = N`) as the
  bound `count ≤ N`, with the count in the place of `N` in the rest.

**A statement that counts its steps** (credits `T` in the precondition and no plain mode, receipts `T` in the
postcondition) gets the credit mode's definitions, `B.credits.inv` and `B.credits.post`. The exact count is `N - count` (the bound
for `N` where the loop's test is its only exit), and the counted loop rule pays one credit for each run of the body. When `T` is more than
`N + 1`, the iterations cost more, and the invariant holds the rest: the credits that the function needs **from the state after `i`
iterations**, which is `T` with the precondition's variables as the postcondition gives them at the count (`xs` is now
`xs ++ ys.take i`) and the part of the bound that is left (`ys.drop i`), and the receipts of what is spent. The laws
that the walk needs are about `T`: how it splits into a credit for each run and the rest, and what one iteration takes
off the rest (`pushAllSteps_eq`, `ranSteps_at`). The statement may be about every logic `L : FLogic`.

Why the postcondition at the count is an invariant is said by laws of the statement's relations (`@[fsym]`), next to their
definitions: they hold of no iteration and of one more, and an exit gives what the function promises
(`Budget.Post.none`, `.more`, `.then_solved`, `.then_expired`, `.at_cap`). The check is the walk of the whole
function against the statement, with the rules of the calls. A call through a pointer has a rule about the module's table
(`Table.callOr`).

Outside the family, each with its reason in the record: a count that does not start at 0, a function that does more after
the loop than return, a postcondition that does not depend on the number of iterations, a statement whose
postcondition at the count is no invariant, and a statement that counts its steps and does not say how many
iterations of a loop with two exits run.

Clients: `solveUntil` (`tests/roadmap/deadline-budget`, statement `SolveStmt` in `DeadlineBudget/Spec.lean`), whose
hand-written invariant is deleted: a solver of any kind, called through a pointer until a clock's deadline or a
cap; and `tests/roadmap/loop-tactics/upto` (`upto.zig`: a number of steps, a search with a cap, items sent while there is room,
and four loops outside the family; mutants of the invariants and of the program); and `pushAll`
(`tests/roadmap/queue-adt`, statement `PushAllStmt` in `QueueAdt/PushSpec.lean`), whose hand-written invariant is deleted: the pushes
of a slice's items to any queue, in every logic, with the exact steps of a push of any cost, until the queue is full.

### Implemented: the counted statement in a protocol (ledger #invgen-protocol-loop)

Three loops over a protocol are in no family above, since no step gives the thread's place: what an iteration does is
the client's (`I k` leads to `I (k + 1)`, for every `I`), or the function's own relation says it (a run of `k` rounds), or the
protocol has not started. In all three the program says how often the loop runs, and the specification says what holds after
that many iterations. So the invariant is **the specification at the count** (`Air2Lean/InvGenCountProtocol.lean`), as for the
counted statement of a triple. The specification (`--contract`) is one of two:

* **a statement about the function that runs the loop**, `params → Prop`, whose conclusion is `P.WP t (F …) Q G m d`: the
  postcondition at the value for the exit of the loop's test. The function is a translated one or a field of a code structure;
* **a theorem that starts the protocol**, `… → P.inv G m`, for a loop that makes none of the protocol's steps and that none
  precedes: its premises, and the ghost values `G`. Such a loop passes no stop, so it has a measure too (`WP.loop_meas`).

For example, with the statement that `work` leads from `I 0` to `I 2`, and with the start that asks for four filled contexts:

    Code.body.inv K t I s G m _ := m.current = t ∧ ∃ k, (K.cnt s).toNat = k ∧ k ≤ 2 ∧ I k G m
    CounterCode.l9.inv K n hOf s G m _ :=
      K.hOf s = hOf ∧ G = G0 ∧ PreA m ∧ PreB m ∧ … ∧
        ∃ k, (K.l6 s).toNat = k ∧ k ≤ 4 ∧ ∀ blk, m.blocks[1]? = some blk → ∀ j < k, SlotOk n blk.bytes j

**Where the count goes.** A bound that is a term of the parameters (`cap`) is replaced where it occurs. A bound that is a
number of the program (`4`) may be a size in another place, as in `curBytes m 0 0 4`. So it is replaced where a quantifier
ranges over it (`∀ j < 4`), or if the specification has it once; else the loop is refused. The local has to start at 0 and to go
up by 1 on every path that repeats the loop, after a test that it is below the bound. A local that every iteration keeps is a
parameter. A bound on the stops left (`d' ≤ d`) is the loop rule's (`WP.loop_within`).

The generator does not walk the step (`unwalked`), as for the other loops over a protocol. What makes the statement an
invariant are the laws of its relations (`EventReuse.Paused.Answer.more`, …).

Outside, each with its reason in the record (`tests/roadmap/loop-tactics/promises`): a specification that has the number twice
without a quantifier (`twice`) or not at all (`silent`), a count that does not start at 0 (`late`), a postcondition that counts
the stops (`paid`), and for a code structure one about the value that the function returns (`valued`).

Clients: `solvePaused` (`tests/roadmap/event-reuse`, statement `SolvePausedStmt`), the worker of the counted clients
(`Proofs/Shared/Counted`, `Code.WorkStmt`; its users are `MutexCounter/IoCode`, `Sync/RwRead` and `Sync/SemCounter`) and the first
loop of `Proofs/Threads/CounterCode` (`start_ok`). Their hand-written invariants are deleted.

### Implemented: the wait (loops that ask until the answer ends them)

A loop of the family asks again until the answer is the one that it waits for: `while (status.* & 1 == 0) {}` on a device's
register, `while (!move(q)) {}`. An iteration is one call, or one load that a rule describes, and changes no local. The rule
(`--contract`) says what one question does, by cases on the answer. In the case that asks again, what the rule asks for
holds of other values of its variables, a count has gone down by one (`k = k' + 1`), and some terms are the
same as before (`kept' = kept`). The family (`Air2Lean/InvGenWait.lean`) reads off the rule which case that is, which
variables change, the count and the kept terms:

* the invariant at the count `n` is what the rule asks for, of some values whose count is `n` and at which each kept term
  has its value from the loop's entry, which is a parameter;
* the exit post is the rule's other case, with the kept terms by these parameters.

The count is a value of the ghost state and not of a local, so the definitions are those of the credit mode, and the proof counts
one step for each question. The check is one iteration by the rule.

Outside the family, each with its reason in the record: an iteration that changes a local or does more than ask, and a rule
that says of no count that it goes down.

Clients: `putc` (`tests/roadmap/volatile-effects`, rule `status_poll` in `DeviceEffects/Spec.lean`), whose hand-written
invariant is deleted together with the relation behind it (the trace after some of the polls): one read of the status
register under the polling contract `Answers`, whose premise `Ends` names the state in which the wait ends; and `tests/roadmap/loop-tactics/wait` (`wait.zig`: units moved one at a time, an answer that is
returned, and three loops outside the family; mutants of the invariants and of the program).

### Implemented: the credit mode (a second invariant per loop body)

A statement with an exact step count (`sum_exact`, `freeAll_exact`) walks its loop while paying
each body run with a credit. Its invariant is the plain-mode one without `plain`, at the exact
count of the body runs left. `@[fsym_inv]` held one invariant per loop body, the plain-mode one,
so these loops stayed hand-written (`sumInv`, `freeInvExact`, hand-applied `loop_exact`).

**Maintainer decision (2026-11-24): a loop body registers a second invariant, selected by mode.**
Rejected: one mode-generic invariant with a higher-order parameter `K : Nat → FAssn` for the
mode's resources (the planner cannot assign a higher-order unknown at the loop's entry), and
keeping the hand-written loops. This is an extension of the `@[fsym_inv]` registry only: no new
attribute, tactic or judgment, and the updates registry (P09-E5) is not needed.

* **The registry's key** is the loop body and the mode (`LoopMode`: `plain`, `credits`), read off
  the registered name: `B.inv`, `B.meas`, `B.post` are the plain mode's, `B.credits.inv` and
  `B.credits.post` the credit mode's (`ZigLean/Sep/Fsym/AutoAttr.lean`).
* **Selection** (`docs/proof-automation.md`, §Loops): the walk is in the credit mode at a loop
  when its state holds `credits n` and neither `plain` nor `unmetered`. `fsym` then applies the
  counted loop rule (`FTotalTriple.loop_exact`, `CTriple.loop_exact`) with the credit parts; the
  rule adds `credits (n + 1)` and returns `spent (n + 1)`, so the invariant names neither.
* **One mode registered.** Plain walks are unchanged. A credit walk at a body with only a
  plain-mode invariant is an error that names the missing definition. `fsym` never falls back to
  the plain-mode invariant, which would change what the walk means.
* **The generator derives the credit parts from the plain ones**, for every family alike
  (`Cand.creditOutput`, `creditOf` in `Air2Lean/InvGen.lean`). After the Houdini fixpoint and the
  check of the exit post:
  1. the credit candidate is the plain one's kept facts and resources without `plain`, with the
     count `n` as last parameter. The count is the family's measure read exactly: a list walk's
     ghost measure is the count already (`zs.length = n`, the nodes left), and a counted loop's
     measure `B.meas` (the iterations left) becomes the fact `n = meas`;
  2. the generator walks the counted rule's step with it (`Cand.creditCheck`): from the invariant
     at `n` and one credit, a body run returns one receipt and repeats at exactly `n - 1` or
     exits at `n = 0` with the exit post;
  3. a walk with no residual gives `B.credits.inv` and `B.credits.post` (registered), and the
     record's loop entry gets `"credits": {"count": …}`. Any residual or error gives no credit
     parts and `"credits": {"none": why}` (a body that takes no step has nothing to count). The
     plain parts are emitted either way.

  The measure is exact for both families because each body run moves it by exactly one and the
  exit is at zero: a counted loop's counter moves by 1 towards its exit value, and a list walk
  passes one node. A family whose measure is only an upper bound would fail step 2 and get no
  credit parts.

The counted fixture proves two of its functions with their exact step counts too (`down_exact`,
`upNe_exact` in `tests/roadmap/loop-tactics/counted/Proof.lean`: `n + 1` credits in, `n + 1`
receipts out, by `fsym` alone), and three seeded mutants of the credit-mode definitions fail
inside them: a wrong count (`n = 2 * meas`), a dropped count, and a credit-mode invariant that
keeps `plain`. Because a loop's two invariants repeat their facts, a mutant of `mutants.json`
may name the definition it changes (`def`); `old` then occurs exactly once in that definition.

Clients (instances, not special cases): `Proofs/Lists/OpenInv.lean` (`sum.loop6`,
`reverse.loop6`), `Proofs/Lists/AllocInv.lean` (`freeAll.loop5`, a `CM` body with a call),
`tests/roadmap/loop-tactics/counted` and `nested` (the counted family). `sum_exact`,
`sum_loop_exact` and `freeAll_exact` are unchanged statements proved by `fsym` over them;
`sumInv`, `sumPost`, `sum_step`, `freeInvExact`, `freePost`, `freeAll_step_nil_exact`,
`freeAll_step_cons_exact`, `freeAll_step_exact` and `freeAll_loop_exact` are deleted.

### Implemented: the prefix family, first instance: searches (S2e)

A loop that runs an index over the items of a region and tests the item at the index keeps a
fact about the items below it. Examples are a sentinel search `while (p[i] != 0) i += 1`
(`std.mem.findSentinel`, so `std.mem.len` and the C `strlen`), a scalar search, and a prefix
comparison with a side exit (`memcmp`, `std.mem.eql`, `boundedOrderZ`). The family's library is
`ZigLean/Sep/Inv/Prefix.lean`. It is stated once for every item type (any `α`, so an `arr`'s
items of any `Enc` type, width and stride) and every test `P : Nat → α → Prop`:

* `prefixLen P ws` is the length of the longest prefix of `ws` whose items satisfy `P` at their
  index. It is computable (`[∀ k x, Decidable (P k x)]`).
* `le_prefixLen_iff` gives the meaning: `k ≤ prefixLen P ws` iff the items below `k` satisfy `P`.
* `prefixLen_step`: below the prefix's end, the item at `k` satisfies `P` iff `k < prefixLen P ws`.
* `prefixLen_stop`: the item at the end fails `P`.
* `prefixLen_lt_length_iff`: the prefix ends inside `ws` iff some item fails `P`. For a sentinel
  search, this means the sentinel occurs.

The content fact is therefore **arithmetic**: `i ≤ prefixLen P ws` is linear over an atom that
the arithmetic solver reads as an opaque number. So no closed form in an atom is needed (engine
row `p09-closed-form-entry`), and no caller lemma is needed for a return's pure facts. Two
library rules feed the existing registries:

* `le_prefixLen_of_pass` and `le_prefixLen_of_fail` (`@[fsym_arith]`, conditional rewrites whose side
  conditions the solver's discharger proves), for every test `P` and `k < ws.length`: where the item
  at `k` satisfies `P`, `k ≤ prefixLen P ws` is `k < prefixLen P ws`; where it fails `P`, it is
  `k = prefixLen P ws`. They rewrite the family's fact, not the test, so the solver reads the
  outcome off the items' values in whatever form the code computed the test, and a goal about an
  item that no test read stays as it is.
* `MemFacts.arr_size` (`@[fsym_facts]`, from `Holds.owned_length_le`) states that an owned array
  takes at most `2 ^ 63` bytes. For items of non-zero size, an index below the length, plus one,
  then does not wrap a 64-bit `usize`, with no premise. A 32-bit `usize` needs another bound.

**The generator** reads a load through `p.elem sz i`, where `p` is a loop parameter that is not
a header and `i` is a value (`Sym.pitem`, `Sym.pval`, `St.scans`). A body that loads such an
item is a **search** (`scanCand`) when all of the following hold:

* the one local it writes (the index `x`) goes up by 1;
* its one test is `!=` of the item at `x` against a literal or a loop parameter `s`, and the loop
  repeats while they differ;
* it loads only that item, at one type whose width is the item size, at the item's natural
  alignment;
* it runs no other add, accesses no other memory, checks no index and makes no call;
* its exits change nothing.

The invariant owns the region as `up (arr p a)` at its items `a`. Its Houdini candidates are:

* the other locals pinned;
* `x` on either side of its entry value;
* the content fact `x ≤ prefixLen (fun _ v => v ≠ s) a`;
* the entry obligation `prefixLen … a < a.length`: `s` occurs, which the client proves.

The measure is `prefixLen … a - x`. The exit post has `x = prefixLen … a`. The credit-mode
definitions follow from these as for every family. A store through such an item pointer or a test
that is not `!=` is outside this instance: the loop gets no invariant, and the
record says why. So is such a load in a list walk or in a nested loop.

Client: `tests/roadmap/loop-tactics/search` (`search.zig`: `std.mem.len` at `u8`, `u16` and
`u32`, Zig 0.17.1; variant 0.16.0, whose loops are the same, so the same `Proof.lean` checks
against its translation). `Proof.lean` proves
`len8_total`, `len16_total`, `len32_total` and the exact step count `len8_exact` by bare `fsym`,
with no hand invariant. `check.sh` regenerates and compares the translation and `Inv.lean`,
checks the proof, and runs seeded mutants. Six are of the searches. Each must fail inside its
theorem:

* the content fact dropped;
* a content fact about another sentinel;
* a measure that does not decrease;
* an exit one past the sentinel;
* a strict index bound, which fails at the entry;
* a wrong step count.

Zig 0.15.2 and 0.14.1 name the function `indexOfSentinel` and give it a vector path on
x86_64/aarch64. That path is outside the family (like `findScalarPos` below); those versions are
not variants of the fixture yet. The spec owns the items as `up (arr p ws)`, which excludes a
const global, so a search over a string literal needs a read-only item atom first. Not yet covered
(next increments):

* `boundedOrderZ`'s compound guard, a third test in one iteration;
* the scalar search's vector blocks (`findScalarPos`);
* fill and copy, which write the region.

### Implemented: the prefix family below a bound (ledger #p09-prefix-compare-test)

The second instance has two tests in one iteration: the index against a bound, `x < b` (or
`x != b`), and then the item at `x`, whose failure is a **side exit** (`cmpCand`, recorded as
`prefix-bounded`). The items' test is one of:

* **a pair**: the items of two regions at `x` are equal, tested directly (`std.mem.eql`'s loop) or
  as a wrapping difference that is 0 (`memcmp`'s `@as(c_int, a[i]) -% @as(c_int, b[i]) != 0`). `P` is
  `fun k v => a1[k]? = some v`, so `prefixLen P a0` is the length of the longest common prefix;
* **a scalar**: the item differs from (or equals) a literal or a loop parameter (a bounded search
  with `break` or a `return` of the index). The items are a region's, or an array parameter's of a
  pure function (`Zig.index p x`).

The invariant has `x ≤ b`, `x ≤ prefixLen P a` and, as entry obligations, `b` within each region's
length. The measure is `min b (prefixLen P a) - x`, which is also the exact count for the credit
mode. The exit post is a `match` on the exit: at the bound, `x = b ≤ prefixLen P a`; at the side exit,
`x = prefixLen P a < b`, with the exit's payload as a value of the items there. Both facts are a
disjunction when the two exits have one label (`break`).

The rules are general operations at every width (`@[fsym_arith]`): `sub_eq_zero_iff_eq` (a wrapping
difference is 0 exactly for equal words), `toNat_ofInt_toNat` (an unsigned value widened to a signed
word keeps its value), for the pair test at an index inside both lists `le_prefixLen_of_eq`,
`le_prefixLen_of_ne` (the two rewrites above with the two items in the side condition) and
`getD_eq_item`, and `le_prefixLen_of_length_le` (a prefix that reaches the end of the list ends
there). The engine needed three corrections:

* The solver selects the facts for a goal by shared atoms. It now compares item reads up to their
  in-bounds proof, as `omega` does (`eraseReadProofs`): a rule's side condition about `ws[k]` carries
  its own proof of the bound.
* A local that a split replaces by a constructor (the exit of the loop) now has the facts that match
  on it split again (`destruct`), so the exit post's arm reaches the solver.
* The congruence of atoms now rewrites the index of an item read, which the read's in-bounds proof
  mentions (`atomCongr`, `rewriteDep?`).

Clients: `cmp8_total`, `cmp8_exact`, `eql16_total` and `find32_total` in
`tests/roadmap/loop-tactics/search`, with seven seeded mutants (`compare-…`), and compiler_rt's own
`memcmp` and `strlen` in `tests/roadmap/c-libc` (`Proof.lean`), the libc functions that a translated C
program calls. `Proofs/Options/Inv.lean` is the scalar instance over an array parameter: `find_total`
walks it, and `find_spec` (unchanged) follows from it, so its hand-written invariant and step proof
are deleted. The whole of `std.mem.eql` is not a client: it first compares the two pointers
(`Zig.ptrEqAddr`), and at byte-like item types it takes a vector path.

### Implemented: stride loops

A loop whose counter moves by something else than 1 (`strideCand`, recorded as `stride`; `strideOf?`
reads the step). Three kinds of step:

* **a literal** `k ≥ 2`, up under `<`/`<=` or down under `>`/`>=` (`while (i < n) : (i += 4)`,
  `while (r >= 8) r -= 8`);
* **a value the loop does not write**, up (`while (i < n) : (i += step)`);
* **a chunk**, `@min` of what is left to the bound and a cap (the counter of a chunked copy), under
  `<` or `!=`. The cap is a literal or a value the loop does not write.

The facts are the counter's side of its entry value `x₀`; for a literal, that its distance from `x₀` is a
multiple of `k`; that it has not moved or passes the bound by less than one stride (`x = x₀ ∨ x < b + k`),
so a counter may start past its bound; and for a chunk `x ≤ b`, with the distance a multiple of the cap
until the last chunk. The entry obligations are that the step does not wrap (`b + k ≤ 2 ^ w`) and that a
stride that is not a literal is not 0. The measure is the iterations left, `(b - x + (k - 1)) / k`, which
gives the exact count of the credit mode; for a stride that is not a literal it is the distance left. A
cell that goes up by a constant `c` per iteration is `v₀ + c * ((x - x₀ + (k - 1)) / k)`, with a literal
stride or cap only: otherwise the number of iterations is not linear in the counter.

Clients: six functions of `tests/roadmap/loop-tactics/counted` (`blocks`, `roundUp`, `above`, `rest`,
`chunks`, `chunksOf`; the exact step count `blocks_exact`) with ten seeded mutants (`stride-…`). The
facts about the parameters only (no wrap, a cap above 0, a bound within a region) are mutated to
stronger ones, which the entry rejects. Dropping such a fact is accepted: the step is walked in the
theorem's context, whose premise restores it. Not
covered: the regions that a chunked copy reads and writes (its `@memcpy` of a slice per iteration),
a region's items at a stride, a stride that the loop changes, and for a stride that is not a literal
the fact that the exit's counter is a multiple of it (`roundUp_total` bounds the result only).

### Implemented: loops of pure functions (ledger #pure-loop-invgen)

A pure function (`Zig.Result`) runs its loops over `Zig.M σ ε`, which has no memory; a caller
runs such a loop lifted into memory, `StateT.lift ((Zig.loop body again).run s)`, and `fsym` steps
it with the lifted loop rules (`FLogic.liftLoop_measure`, `ZigLean/Sep/Core/Loop.lean`) and
the same `@[fsym_inv]` registrations as a memory loop's. The generator reads such a body too
(`candLoop`: a body whose declared type is `Zig.M σ ε`), and its step check is the lifted run
(`Cand.lift`, `Cand.cmd`). It reads `Zig.call` of a pure computation: an item of an array
parameter (`Zig.index p i`, with the index below `p.size` as a guard), and a translated function
of one parameter (`Sym.pcall`, whose value a family reads). Besides its counter, a counted loop may
then have two kinds of locals (`Counted.accs`, `Counted.steps`), each a function of the counter's
distance `D` from its entry value:

* **A local stepped by a pure function** (`a := f a`), of an enum whose tags (`E.toBits`) are
  `0 … m - 1`, where `f` rotates the tags by `k` (`rotation`: `f` evaluated at each value). The
  fact is `s.a.toBits.toNat = (s0.a.toBits.toNat + k * D) % m`, the exit post's the same at all
  iterations. Variants' `advance` (`next`, `k = 2`, `m = 3`). A step that is not a rotation is
  outside the family (fail closed: no invariant, the reason recorded).
* **An accumulator** (`a := a + t`, checked add), counting up. A **fold** when `t` is the item of an
  array parameter at the counter, or a pure callee's value at it: the accumulator plus the values
  of the items not yet read stays at its entry value plus those from the counter's entry value on,
  `s.a.toNat + ((p.toList.drop X).map G).sum = s0.a.toNat + ((p.toList.drop X₀).map G).sum`, with
  the no-overflow fact over the items from `X₀` (an entry obligation), the bound within the items
  (`b ≤ p.size`, the index checks) and the items where the callee fails excluded (an entry
  obligation `∀ x ∈ p.toList, match x with | … => False | _ => True`). `G` is `BitVec.toNat` for a
  word item, or the **callee summary** (`summarize`): the callee's body run at each constructor of
  its parameter type with its fields as variables (`Ctx.summary`: pure terms reduced, calls at
  known values evaluated, a `throw` fails the path), as a `match` with an arm per constructor whose
  value is not 0 (`fun | .circle v => 3 * v.toNat * v.toNat | … | _ => 0`). Variants' `totalArea`
  (`area`). Otherwise `t` a value of the counter, the parameters and the locals the body does not
  write: the library sum `tsum`, as a counted cell's (S2c′).

The exit post states the fold at the exit's counter (`r.2.x`), so a caller that knows the items
end there drops the rest (`List.drop_eq_nil_of_le` in `fsym`'s arithmetic). A `match` that the
generated file and the statement that uses it spell alike are two matchers (Lean shares a matcher
within a module only); `fsym`'s arithmetic takes one matcher per value (`canonMatcher`), so the
sums over them are one atom. Proofs/Variants/Inv.lean and its 0.14.1 case
(Proofs/Variants/Inv/V0_14_1/H_6c696e7578.lean) are `scripts/invgen.py` targets (`GOLDEN`); the
hand-written invariants of Proofs/Variants/Proofs.lean and ProofsCases.lean are deleted, the
statements unchanged. Proofs/Basic/Inv.lean is one too: `Basic.sum`'s loop folds its word items
(`sum_total`, by `fsym`; `sum_spec`, a statement about the pure result, follows by
`FTotalTriple.result_spec`, so its hand-written invariant is deleted). tests/roadmap/loop-tactics/PureLoops.lean registers the generated
definitions of `Basic.sum.loop7` for the unchanged body (the walk closes) and for a mutated one
(`total += xs[i] + 1`: the walk of the step leaves goals). Outside (each recorded): a stepped local
of a non-enum or by a step that is not a rotation, a fold over items of a loop that counts down or
at another index than the counter, a callee of a recursive or indexed type, a step the symbolic run
does not read (`growCapacity`'s `Zig.divTrunc`), and a pure function whose loop body has a second
test that is not of an item (the prefix family below a bound). A callee of several parameters or with
several paths at one constructor is the branch family's (next).

### Implemented: branches and calls in an iteration (the branch family)

A loop of a pure function that counts up by 1 below a bound, and whose iteration branches and calls:
`for (s) |c| total += try parseDigit(c)` (`Air2Lean/InvGenBranch.lean`). The body is run on symbolic
values with its calls of pure functions run in place, whatever their parameters and results are. An
iteration is then a **decision tree**: its tests, and at each leaf an iteration that repeats, one that
leaves the loop, or a failure. All that the family states is read off that tree:

* the **passing prefix** `prefixLen P p` (`ZigLean/Sep/Inv/Prefix.lean`): the items at which the
  iteration repeats, `P` the tree with its repeating leaves true and its leaving ones false. A callee
  that returns an error at some items is one case of it: the loop leaves with that error at the end of
  the prefix. Without a leaving leaf the prefix is the whole range;
* each local that only goes up is its entry value plus the **sum** `tsumFrom x₀ x g`
  (`ZigLean/Sep/Inv/TSum.lean`), `g u` the tree with the amounts at its leaves. An amount may read
  another such local, at that local's own sum (the running time in `totalWeightedTardiness`);
* the **obligations** of the checked operations, entry obligations of the client: each sum, difference,
  product and narrowing that a path computes fits, at every counter value of the passing prefix where
  the path's tests hold. The obligations of one sum are one fact. A failing leaf is the obligation that
  its last test goes the other way;
* the exit post: at the bound, or at the end of the prefix with the value that the leaf returns there.

An item may be a word, an enum or a struct, whose fields the tree reads.

Clients: `sumDigits` (`Proofs/Errors`; the callee `parseDigit` fails with its error) and
`totalWeightedTardiness` (`Proofs/Basic`; the callee `weightedTardiness` takes the job and the time,
fails by a panic, and the time is an accumulator). Their hand-written invariants, step lemmas and
prefix sums' lemmas are deleted; the statements are unchanged. `tests/roadmap/loop-tactics/branch`
(`branch.zig`, Zig 0.17.1) has five other shapes (two errors by the item, a `catch`, two locals
of which one goes up, an exit on a running sum, struct items with a callee of two parameters) and seeded mutants. Outside, each with
its reason in the record: a local that goes up by a value of itself (`doubling`), one that some
paths set (`last`), an exit after the iteration has changed a local (`over`), a callee with a loop (`unary`), and a loop that
counts down.

### Implemented: item swaps

A loop that reverses a range of a slice in place: `i` goes up by 1, `j` down by 1, and each iteration
below `i < j` swaps the items `i` and `j` (`Air2Lean/InvGenSwap.lean`). The library's closed form is
`Zig.arrFlip a l r x` (`ZigLean/Sep/Inv/ArrFlip.lean`): `a` after `x - l` swaps from the ends `l` and
`r` inwards. The invariant owns the slice's items at it, with `X + Y = X₀ + Y₀`, `X₀ ≤ X`, `Y₀` within the
slice and the measure `Y + 1 - X`. The step's update is `arrFlip_upd` (`arrFlip_back_upd` when the body
stores the back item first), and `arrFlip_reverse_upd` reads the exit over a whole slice as the
reversed list. They are updates that a client names (`fsym [arrFlip_upd, arrFlip_reverse_upd]`), as the
item moves' are.

Clients: `reverse` of `Proofs/Slices`, public and in its 0.15.2 case: `Proofs/Slices/Reverse.lean`'s
invariant, step and loop proof and the per-translation loop lemmas are deleted, and `reverse_spec` is
unchanged. `tests/roadmap/loop-tactics/swap` (`swap.zig`) has a second client, a range of a slice of
structs, and seeded mutants. Outside, each with its reason in the record: an exit inside the
swaps (`until`), steps other than 1 (`sparse`), another local that changes (`counting`), and one counter whose mirror
index is computed (`mirror`, `s[len - 1 - i]` below `len / 2`: refused at its division).

### Implemented: folds by any term

A counted loop that counts up may move a local by any pure term, over a value of any type:
`s += x * y` over floats, `h = (h ^ x) *% p`. The reading keeps a term that it does not know as it is
(`Sym.fn`, `Sym.app`: the term over the values of its variables), and the local is a fold of the loop
(`Counted.folds`). Its new value may read the local itself, the counter, the loop's parameters, the
locals that the body does not write, and items of array parameters at the counter (`foldStep`). The
fact is the library relation `Folded f x₀ s0.a x s.a` (`ZigLean/Sep/Inv/Fold.lean`): `s.a` is `s0.a`
after the steps `f u`, `x₀ ≤ u < x`, in this order. Nothing is reassociated, so it holds for floats. The
relation is opaque to the walk, which proves it by two `@[fsym]` pure lemmas (`Folded.start` at the
entry, `Folded.step` for one iteration); at the exit the arithmetic reads it as the equation
`a = foldUp f x₀ b a₀` (`folded_iff`). A specification states its result by `foldUp`, by `Array.foldl`
(`foldUp_items`) or, for a float sum, by `Zig.Float.sumLeft` (`Float.sumLeft_eq_foldUp`). A checked sum of
such a term (`total += x & m`) is an accumulator by `tsum`, as before, with the term as its summand.

Clients: `dot` and `fitness` of `Proofs/Floats` (`Proofs/Floats/Inv.lean`, a target of `scripts/invgen.py`):
the hand-written loop steps are deleted, `dot_total` and `fitness_total` are bare `fsym` walks, and the
statements of `dot_eq_sumLeft` and `fitness_eq_sumLeft` are unchanged. `tests/roadmap/loop-tactics/fold`
(`fold.zig`, Zig 0.17.1, 7 mutants) has an FNV hash, Horner's rule over `f32`, a fold of the counter alone,
two folds in one loop, a minimum over a widened term and a masked sum. Outside, each with its reason in the
record: locals that read each other (`fibonacci`), a checked product (`product`: `Zig.mul` may fail, so its
value is no term), a fold that counts down (`backwards`), and a loop whose test is a term, not a comparison
with the counter (`collatz`).

The pruning check states each candidate as a definition. One that does not mention the loop's locals is
stated without them (`Fact.onLocals`). The kernel compares the arguments of a definition before it
unfolds it, so an ignored argument was compared too: for `h *% 16777619` against `h` it evaluated the
multiplication in unary, and the walk of `fnv` did not end.

### Implemented: retranslation needs a regeneration only

The acceptance sentence "retranslation for another Zig version or with permuted struct fields
needs regeneration only" is checked mechanically for every client of the generator
(`tests/roadmap/loop-tactics/check-variants.sh`, CI step "Retranslated loop-invariant clients").

A **variant** of a client is a fixture root that holds another translation of the same program
under the module names of the first one, and the `Inv.lean` files generated from it
(`scripts/invgen.py` `VARIANTS`; the translations are rows of `scripts/gen-integrity.py`
`FIXTURES`, the invariants targets of `scripts/invgen.py`, so `scripts/regen.sh` regenerates both
and preflight checks their records like the first translation's). The hand-written files, the
specifications and the proofs, exist once. For each variant `invgen_variants.py`

1. checks that the translation is the translator's output for the variant's committed AIR and
   that each `Inv.lean` is the generator's output for that translation: the two regenerations;
2. elaborates the client's hand-written files against the variant, unchanged
   (`scripts/lean_overlay.py`: the variant's modules replace the first translation's, each
   module that imports a replaced one is compiled again, and Lean's search path has the
   replacements in front of the Lake package's own library);
3. applies each seeded mutant of the client's `mutants.json` to the variant's generated
   invariants (or to its translation, where the mutant names it) and requires the proof to fail
   inside the mutant's theorems;
4. applies each negative control of the client's specification
   (`loop-tactics/lists/spec-controls.json`: the node by the offsets of the other layout, the item
   of another type, the grant by the size or the alignment of the smaller node) and requires a
   failure inside every theorem that the control names.

| Client | First translation | Variants |
|---|---|---|
| `tests/roadmap/loop-tactics/counted` (`Proof.lean`, 24 mutants) | Zig 0.17.1 | 0.16.0, 0.15.2, 0.14.1 |
| `tests/roadmap/loop-tactics/nested` (`Proof.lean`) | Zig 0.16.0 | 0.17.1, 0.15.2, 0.14.1 |
| `tests/roadmap/loop-tactics/search` (`Proof.lean`, 13 mutants) | Zig 0.17.1 | 0.16.0 |
| `tests/roadmap/loop-tactics/offer` (`OfferSpec.lean`, `Proof.lean`, 9 mutants) | Zig 0.17.1 | 0.16.0 |
| `tests/roadmap/loop-tactics/fill` (`FillSpec.lean`, `Proof.lean`, 10 mutants) | Zig 0.17.1 | 0.16.0 |
| `tests/roadmap/loop-tactics/keep` (`KeepSpec.lean`, `Proof.lean`, 6 mutants) | Zig 0.17.1 | 0.16.0, `permuted` |
| `tests/roadmap/loop-tactics/sweep` (`SweepSpec.lean`, `Proof.lean`, 16 mutants) | Zig 0.17.1 | 0.16.0 |
| `tests/roadmap/loop-tactics/items` (`ItemsSpec.lean`, `Proof.lean`, 13 mutants) | Zig 0.17.1 | 0.16.0 |
| `tests/roadmap/loop-tactics/retry` (`RetrySpec.lean`, `Proof.lean`, 9 mutants) | Zig 0.17.1 | 0.16.0 |
| `tests/roadmap/loop-tactics/upto` (`UptoSpec.lean`, `Proof.lean`, 12 mutants) | Zig 0.17.1 | 0.16.0 |
| `tests/roadmap/loop-tactics/wait` (`WaitSpec.lean`, `Proof.lean`, 8 mutants) | Zig 0.17.1 | 0.16.0 |
| `tests/roadmap/loop-tactics/consume` (`ConsumeSpec.lean`, `Proof.lean`, 10 mutants) | Zig 0.17.1 | 0.16.0 |
| the linked list of `Proofs/Lists` (`Linked.lean`, `AllocNode.lean`, `Alloc.lean`, `Bounded.lean`, `Client.lean`, `Container.lean`, `loop-tactics/Queue.lean`; mutants `loop-tactics/lists/mutants.json`) | Zig 0.17.1 | 0.16.0, 0.15.2, 0.14.1 (the AIR of `tests/roadmap/interfaces`), `permuted`, `layout`, `wide`; `Container.lean` not for 0.15.2 and 0.14.1, whose `append` has a file of its own |

The list's `permuted` variant is `examples/lists/lists.zig` with the fields of `Node` in the other
order (`tests/roadmap/loop-tactics/lists/permuted/lists.zig`; the check requires that the two
sources differ in nothing else). `keep`'s is made the same way (`keep/permuted/keep.zig`). `wide`
adds one field to `Node` (`lists/wide/lists.zig`; the check requires that the sources differ in that
field alone).

A fixture with a library of its own keeps one translation and its `Inv.lean`, and its `check.sh`
translates each other export and generates the invariant again
(`scripts/invgen.py retranslate INV_LEAN AIR OUT_DIR`), puts both files in place of the retained ones
and builds the unchanged proofs:

| Fixture | Retained | Generated again for |
|---|---|---|
| `tests/roadmap/alloc-fba` (allocator state) | Zig 0.17.1 | 0.16.0, 0.15.2, 0.14.1, `permuted` (std's `FixedBufferAllocator` with `buffer` at offset 0 and `end_index` at 16; `permuted/same.py` compares it with the stock file) |
| `tests/roadmap/queue-adt` (`Shift.pop`) | Zig 0.17.1 | 0.16.0, 0.15.2, 0.14.1, `permuted` (`Ring` and `Shift`, other offsets) |
| `tests/roadmap/io-open` (`IoFileInv.lean`) | Zig 0.17.1 | 0.16.0 |
| `tests/roadmap/c-libc` (`memcmp`, `strlen`) | Zig 0.17.1 | 0.16.0 |

**Wrong programs.** The seeded mutants above change a generated invariant. `invgen_program_mutants.py`
changes the program instead and generates the invariants again, as a regeneration after an edit
would. A mutant (`program-mutants.json` of `alloc-fba`, `queue-adt` and `loop-tactics/lists`) states
how it is rejected: the generator writes no invariant for the state or loop and gives the stated
reason, or it writes one and the unchanged proof fails over it inside the named theorem. The
unchanged program goes through the same way first and must give the committed file.

What was measured (2026-11-26):

* **Other Zig versions.** The translations of `counted.zig` and `nested.zig` by Zig 0.14.1,
  0.15.2, 0.16.0 and 0.17.1 are the same text after the profile record. The list's translations
  differ in the std code (`Allocator.create`/`destroy` and what they call), not in the names of
  the loops, their exits or the std instances the proofs name. In all of them the regenerated
  invariants are those of the first translation, the theorems over them check unchanged and the
  mutants are rejected. One finding outside the generated invariants: the walks of the translated
  `Allocator.create` in `Proofs/Lists/Alloc.lean` (no loop) needed a `maxRecDepth` that grew with
  the translation. Cause: `CTriple P x Q` is by definition a statement about `CTriple.Run`, which
  recurses on the run's tree, so Lean's normalization of such a type (it does that to every term
  it applies) evaluated the generated program at a symbolic memory. `CTriple.Run` is sealed after
  its interface lemmas (`ZigLean/Sep/Core/Conc.lean`), and no `Proofs/Lists` file sets
  `maxRecDepth` any more.
* **Permuted fields, same layout.** Zig lays the fields of a plain `struct` out by alignment, so
  the permuted `Node` keeps `next` at offset 0 and `val` at 8: the translation changes only in
  the order of the fields of the generated structure `Node` and of its `Enc` instance, and
  regeneration is enough.
* **Permuted layout** (`layout`: `Node` an `extern struct`, `val` at offset 0, `next` at 8).
  The generator follows the layout: `sum.loop6.node` is `up (pts (p.add 8) 8 q) ⋆ up (pts p 8 v)
  ⋆ X p`. A node layout that owns no field at offset 0 (`reverse`'s: `next` at 8 and an abstract
  rest) states `⟪0 ≤ p.off⟫`, which the projection to `next` needs. The specifications follow it
  too: they name the struct and its fields, not offsets.
  - `ptsFields p (nodeOf v q)` (`ZigLean/Sep/Mem/Struct.lean`), for the struct value `nodeOf v q`
    with the item `v` and the next pointer `q`, owns the fields
    of a value of any translated struct (`Enc.record`), each at its offset and its type's
    alignment. `Linked.node` is that and the owner's rest `X p`. Padding belongs to `X`.
  - `FAllocInv.grantedAs` and `FAllocInv.fieldsRest` (`ZigLean/Sep/Alloc/GrantFields.lean`) are an
    allocator's grant that holds a struct value, and that grant without the value's fields: the
    padding, the token, the extent, and the block's address and kind (`blockLabels`, knowledge).
    `EUpd.fields_of_grantedAs` and `EUpd.grantedAs_of_fields` lead from one to the other for every
    struct whose layout fits the grant (`Enc.IsRecord.Fits`, decided per struct), with padding or
    without. The token names the address and the kind, and the fields hide them: without either
    fact the way back is false (`tests/roadmap/sep-full/GrantLabelsCX.lean`). A struct without
    padding from `create` to `destroy`: `tests/roadmap/interfaces/Interfaces/PairSpec.lean`.
  - `fsym` moves a list between the specification's node and a generated invariant's node by a
    congruence view (`listSeg_mono`, `listSegRev_mono`), whose premise it proves by its own walk,
    and between the alignments of one typed value (`EUpd.pts_align_le`, `EUpd.pts_align_of`).

  Until 2026-12 the specifications stated the first layout by offsets and were rejected here. That
  they still imply the old statements for the first layout is proved in
  `tests/roadmap/strength-log/ProofsLists.lean` (`Offsets`).
* **Another size and alignment** (`wide`: `Node` with a field `mark: u128 = 0`, 32 bytes at alignment
  16 where the first translation has 16 at 8). The statements about the node's grant name its size and
  the log2 of its alignment by the type, `Enc.size Node` and `Enc.log2Align Node`
  (`ZigLean/Sep/Alloc/GrantFields.lean`), which `fsym` evaluates. For the first translation they are
  the earlier statements with 16 and 3 by definition (`ProofsLists.lean`). A field that the program
  does not name holds its default in the specification (`nodeOf`). That is right for a field whose
  Zig default is the default of its translated type (0, `false`, `null`); with another Zig default the
  proof of `push` fails, and a program that uses the field needs a specification that names it.
* **Names from the translation in hand-written statements.** `sum_loop_exact` (and
  `Bounded.lean`) name `sum.loop6`, `sum.again6` and `.br5`; `freeAll_done` names
  `freeAll.loop5.done`; a mutant names its definition (`down.loop5.inv`). The numbers are AIR
  instruction indices. They were equal in every variant here, but an edit that moves the loop in
  its function's AIR (a statement in front of it) renames them, and then these statements and
  mutants need a hand edit. Loop names that do not depend on the instruction index are a
  translator decision (not made here).

What the slices do not have yet (next slices, sizes S < M < L):

| Next | Content | Size |
|---|---|---|
| S2b | **Done** (2026-11-25): each loop's entry in the record names its function and that function's semantic fingerprint, and `scripts/invgen.py check` names the functions that changed (above) | S |
| S2c′ | **Done** (2026-11-25): array items, counter-dependent sums and inner counted loops ("Implemented: array items, counter-dependent sums, inner loops"). Still outside: a counter-dependent increment in a loop that counts down, an inner loop whose increments are not constants, loops nested three deep | M |
| S2d | the list-walk family on the library list family (layer 1, measure the ghost list's length): `revInv`, `sumInv` (`Proofs/Lists/Linked.lean`), `freeInv` (`Proofs/Lists/Alloc.lean`), `loop-tactics/Queue.lean` unchanged on top. Not covered yet (checked 2026-11-06 by running `air2lean-invgen Proofs.Lists.Gen Lists`): `reverse.loop6` and `sum.loop6` give "an unsupported term: i8.isSome", and `freeAll.loop5` gives "an unsupported term: i7.isSome". The loop test is on an optional node pointer (`?*Node`), not on a counter. The engine side is done (ledger #list-walk-step, `docs/proof-automation.md`): `fsym` splits the ghost list at the cursor's test, folds the node back constructor by constructor at a repetition (a node at a segment's end by the caller's update `lseg_snoc_upd`), and applies an `@[fsym_inv]` invariant with a ghost measure (`B.inv … s n`, the nodes left, which the locals do not determine; `loop_ghost_ex`). `Proofs/Lists/Linked.lean`'s `reverse` and `sum` are bare `fsym` walks; their step and loop lemmas are deleted. **Generator done (PR #725)**: `air2lean-invgen` reads `Option.isSome`/`some`/`Zig.optPayload` on an optional-pointer cursor and the loads and stores of a node's fields (`Zig.ptrProject` offsets), recognizes a list walk (a visit, or a reversal that points each node back to a prefix local; accumulators that add the item or a constant), and emits the invariant, with a ghost measure, over the library list family `listSeg` (`ZigLean/Sep/Inv/ListSeg.lean`, the S3 list family) at the node layout read off the body (`F.loopN.node`: `next`, the item field if read, the rest as a parameter); the facts are Houdini candidates, the step's walk with the exit post decides. `Proofs/Lists/OpenInv.lean` (target of `scripts/invgen.py`) replaces the hand invariants of `Linked.lean`, whose `node`/`lseg`/`list` are the family's instance; `reverse` is proved for every node with a `next` field. **`freeAll.loop5` done** (2026-11-24; "the consuming walk" above): the generator reads `CM` bodies and the contract of the call (`--spec`/`--contract`), and states the nodes passed over `listSegRev` at what the contract leaves of a node, so no fold over an unknown `Nat` is needed; `Proofs/Lists/AllocInv.lean` replaces `freeInv` and the hand step and loop lemmas of `Proofs/Lists/Alloc.lean`. **Exact step counts done** (2026-11-24, "the credit mode" above): `sum_exact` and `freeAll_exact` walk their loops from generated credit-mode invariants, the second registration of the body | L |
| S2e | loops over array contents. First increment (`claude/p09-invgen`): the **item-move family**, a counted loop that copies item `x` of one array to item `x - d` (constant `d`), over the library closed form `Zig.arrMove` (ZigLean/Sep/Inv/ArrMove.lean, with its step and exit updates `arrMove_upd`/`arrMove_exit_upd`), the array reached through a slice field of a read-only header struct (the first struct atom of S3 in the generator: the header owned as one `pts q a (h : T)` at the translated type, its fields read off the AIR sidecar's canonical types, `air2lean-invgen --headers`), and index-check paths that the invariant's bound facts close. Built: library and generator; the generated invariant's step and exit walk close. Blocked: the client's walk does not plan the invariant at the loop's entry (engine-ledger row `p09-closed-form-entry`), so `Shift_pop.loop22` of `tests/roadmap/queue-adt` keeps its hand loop until that row closes (then `popInv`, `popPost`, `pop_step`, `pop_loop_exact`, `moved_upd`, `moved_exit_upd` are deleted). **`reverse` of `Proofs/Slices` done** ("item swaps" above) | L |

S3 to S6 follow the staging table above.

The arena lane does not rewrite the arena invariant by hand in the meantime (coordinator,
2026-10-14). Its work after #337, moving the macro steps into general `fsym` rules, is a
prerequisite of S4, not a parallel invariant.

### Implemented: allocator states (S4, the bump ledger of the FBA)

An allocator's invariant belongs to no loop: it is the state its entries share. `air2lean-invgen`
finds the states of a module (`Air2Lean/InvGenState.lean`, `creatorsOf`): the structs that a
function `f(self: *S) Allocator` (std's `allocator`) makes an `Allocator` of. The compiler's
layout of `S` (`--headers`) picks a library family, and the file gets the instance.
The structure of `S` in the translation is found by the names of the struct's fields, where a name may carry the
translator's suffix (`id_air2lean1`; `Air2Lean/Names.lean`, `Spells`). If two structures match, or the one that
matches can be another struct of the program as well, `S` gets no state. The entries `S.alloc`, `S.free` and
`S.reset` are found by their names in the source. The families:

* **Bump region** (`ZigLean/Sep/Inv/Bump.lean`), for a struct of one unsigned word (the index) and
  one slice (the region). `S.hdr ctx N i` is the struct's memory when the word holds `i` and the
  slice is the region `N`; `S.inv ctx N γ e := bumpInv (S.hdr ctx N) (bumpFits w N) N γ e` is the
  invariant at epoch `e` of the reset ledger `γ`. The family has its variable record, facts and
  ghost updates once (a grant carved behind padding, the last or any grant given back, shrunk or
  grown, the reset, the start of a ledger), registered with `@[fsym_upd]`; nothing of them names a
  module. It is the one-region case of the ledger over a list of regions
  (`ZigLean/Sep/Inv/BumpList.lean`), where its facts and updates are proved.
* **Nodes of a child** (`ZigLean/Sep/Inv/NodeBump.lean`), for a struct of a child `Allocator` value and
  two list heads (the used nodes' and the free ones'), over a struct of the module that has a node's
  shape: two words, one of them its size and the other the index of the bytes handed out, then its only
  link. `Node.layout` is that shape (header, link offset, alignment, the unit of its sizes when a packed
  size word has flags below them), `S.mem CI ctx u f` the struct's memory with the list heads `u` and
  `f`, and `S.inv CI ctx γ e := nodeInv Node.layout CI (S.mem CI ctx) γ e` the invariant over every child
  `CI`. The regions of the ledger are the used nodes' buffers; `reset`'s ghost part (every node whole
  again, the kept ones the next epoch's) is the family's too.
* **A wrapper of one child** (`ZigLean/Sep/Inv/Tally.lean`), for a struct with one child `Allocator` value
  and words. One word may count the bytes that are out and another be the limit of that count; every
  other field is a parameter `w<offset>` (the limit first, then by offset) that no entry changes.
  `S.mem CI ctx w… u` is the struct's memory at the count `u`, `S.invAt CI ctx w… γ P := tallyInvAt
  (S.mem CI ctx w…) w<limit>.toNat CI γ P` the invariant at a count that `P` says, and `S.inv` the same
  at any count (`tallyInv`). Without a limit word the bound is what the count holds, `2 ^ 64 - 1`. A
  wrapper that only forwards has no count: `S.inv CI ctx w…` is the child's invariant that also holds
  the struct (`FAllocInv.holding`).
* **A slot pool** (`ZigLean/Sep/Inv/SlotPool.lean`), for a struct of one slice, one 64-bit word and one
  optional pointer to an item of the slice, in any order. `S.mem ctx N m c hd` is the struct's memory over the
  `m` slots of the region `N` when `c` slots were cut and the free list starts at `hd`,
  `S.invAt ctx N m P := slotInvAt (S.mem ctx N m) N Z la P` the invariant in the states that `P` says (the slots
  that were cut and the free ones), and `S.inv` the same in any state (`slotInv`). `Z` is the item's size.
  `2 ^ la` is the alignment that every slot has by the slice's type: the largest power of two that divides both the
  slice's alignment and `Z`, so `[]align(64) Line` with items of 64 bytes gives 64 and a plain slice the item's.

The candidate is decided by walks inside the generator, as Houdini pruning is (S2f): the four
entries of std's vtable against `FAllocSpec`'s statements, `f` against the creation post and
`S.reset`, where the module has it, against the next epoch. For the nodes of a child they are `f` and
`S.free`, over each reading of the words and of the list heads until one closes: `alloc` and `reset`
call the child, whose contract the module's proofs instantiate. If any walk leaves a goal, the state
gets no invariant and the record's `states` entry holds the reason (fail closed).

For a wrapper the walks decide what each word is. They run over every child that meets `CAllocSpec`, each
from an exact count, on the functions of the constant vtable that `f` stores (their names do not matter);
the module's allocators, which the child's calls dispatch to, are read off its indirect calls. `free`
decides the count: each 64-bit word, or none. `alloc` then decides the limit: each other word, or none.
`resize`, `remap` and `f` confirm the reading. Two cases outside the family, each with the failing walk of
every reading in the record: an entry changes a second word (a peak of the count), and a count without a
limit that is raised without a check (`used += len` panics once the grants' lengths pass `maxInt(usize)`,
which the child's contract does not exclude). The entries have to be concurrent functions, so the module is
translated with the allocator interface open. An entry whose function type no call of the module uses is not
walked; without a call of `alloc`, which tells the readings apart, the state gets no invariant.

Clients: `tests/roadmap/alloc-budget` (`Budget`, a count within a limit) and `tests/roadmap/alloc-wrappers`
(another layout with more words, a count without a limit, a forwarder, and a peak that gets no invariant).

For a slot pool the types decide the slots: the compiler's item types of the slice and of the optional pointer
(`--headers`, `scripts/invgen.py` `item_type`) have to be one type, whose only link to itself is at offset 0. The
walks decide what the word counts, the slots that were cut or those that were not. They run from every exact state
`c`, `fs` over the functions of the vtable that `f` stores, `alloc` and `free` first, and `f` from the state with
nothing cut. Outside the family, each with its reason in the record: a word that counts something else (the
grants that are out), a link elsewhere in the slot, a free list of another type than the items, any further
field, and a target with 32-bit pointers, because `FAllocSpec` has 64-bit lengths (the library family itself
takes every pointer size). As for a wrapper, `alloc` and `free` have to be called through their function types, `resize` and `remap` are
walked if they are, and the module is translated with the allocator interface open.

Clients: `tests/roadmap/alloc-slots` (16 bytes at 8, the slots that were cut, Zig 0.17.1, 0.16.0, 0.15.2 and 0.14.1)
and `tests/roadmap/alloc-pools` (24 bytes at 8 with the fields in the reverse order and the slots that are left, 64
bytes at the slice's alignment 64, and four pools that get no invariant).

Client: `tests/roadmap/alloc-fba`. `AllocFba/Inv.lean` is generated without hints, and
`AllocFba/Full.lean` (53 lines) holds the statements `fits`, `fallocSpec`, `freset_spec` and
`fallocSpec.creation`, each triple proved by a bare `fsym`. `AllocFba/Admission.lean` is the
`FAdmit` companion of the creation precondition `Zig.bumpInit`, from the start memory of a program.
Stronger theorems that the criterion does not ask for keep their own file (`AllocFba/Threads.lean`:
the entries as thread triples, and `alloc` exactly, whose five padding lemmas are the module's).

Client: `tests/roadmap/alloc-arena`. `AllocArena/Inv.lean` is generated without hints from the
x86_64-linux translation and serves the aarch64-macos and the patched one too, whose structs have the
same layout. `AllocArena/Code.lean` holds the contracts once; `free`, `resize`, `remap`, `reset`,
`deinit` and `countListCapacity` are walked over it. `ArenaSpec.creation` is the creation triple of
the translated `allocator`, for every child, and `AllocArena/Admission.lean` its `FAdmit` companion.
`FAllocSpec` as one record is false for the stock arena whatever its invariant
(`ArenaObstruction.not_fallocSpec_arena`: `free` after a failed `alloc`), so the statements are its
`free`, `resize` and `remap` fields. No loop invariant is written by hand.

### Implemented: states at joins (ledger #join-state-from-paths)

A body whose paths meet and split again is walked once from each meeting point if the state there is known. `fsym` joins
paths of one form itself ([proof-automation.md](proof-automation.md), "Joins of paths"). Where they have another form, one walk
of the body costs more than a proof may. `air2lean-invgen --joins STATEMENT` (`Air2Lean/InvGenJoin.lean`) then writes the states:
one definition `E.br.at` per label `br` of the function's exits `E`, marked `@[fsym_inv]`, over the statement's variables, the
label's values and the locals. It has no limit of its own; each proof that uses a state has the usual one.

* **Input.** The statement of the function (`Joins.ClipStmt : Prop`, in the specification module), the contracts of what
  it calls (`--contract`), and the invariants of its loops, generated before. Targets: `FIRST_JOINS` of `scripts/invgen.py`.
* **Which labels.** A label of the program whose rest names no value of the body but the label's own and the locals, and splits
  again, when at least two paths of the walk arrive. The rule names no function. At other labels `fsym` joins as before.
* **Paths.** The arms of these labels are taken out, and the body is walked by `fsym` from its precondition (a loop body: from its
  invariant) against a postcondition that is an unknown at the labels. What the walk leaves are the states of the paths.
  Then the rest at each label is walked the same way from the label's state, in the order of the program: each part once.
* **Shape.** The atoms of the state in which the part starts, at new values, if every path proves them (by `fsym`, which finds the
  values); else the atoms of the paths, one for one, with a variable where they differ.
* **Facts.** Each is kept only if every path proves it. Candidates: a local that is read later equals a constant, a parameter,
  a variable of the shape or `some` of one; the facts of the start; the hypotheses of a path about these terms; the same under
  the value of a `Bool` in which the paths differ; the order of two words, and a bound below `2 ^ 63` with a literal of the rest.
* **Check.** The states are registered and the whole function is walked once with them. A walk that leaves a goal is a
  refusal with that goal. The kernel checks the states only through the proofs that use them.
* **Refusal.** Paths without a common form get no state: the record names the label with the reason (`"none"`), and each of the
  paths goes on alone, in the generator as in `fsym`.

The acceptance text in (c) is met as it reads: a state at a join is generated, not written by hand, and no proof may exceed the limit.
Fixture: `tests/roadmap/loop-tactics/joins` (`take` is the refusal).

### Hand-written loop invariants that remain

Counted on 2027-01-01 over `Proofs/` and `tests/roadmap`, without the arena fixture, without generated
files and without the engine's own regressions (`tests/roadmap/sep-auto`, `one-logic`,
`loop-tactics/PureLoops.lean`), whose loops or invariants are test inputs. No existing family covers
one of them. "Asked" gives the generator's own reason for the loop.

| Loops | Count | Family | Why |
|---|---|---|---|
| `tests/roadmap/callbacks` `forEach` | 1 | none | asked: a call (`Zig.callM`, the callback through the function pointer). The families take the contract of a named function only, and the statement is over the block-level contract `CallbackContract.Holds`, for every memory (the context may be dead or alias the items), which gives no triple (engine-ledger row `p09-callback-loop`) |

So 1 loop keeps a hand-written invariant, a sequential one.

The count of 2026-12-26 was 48. It had three loops that are test inputs by the rule above: the machines of
`dispatch-templates/DispatchTemplate/Template.lean` (2) and `dispatch/Proofs.lean` (1), which test the dispatch-loop rules
themselves. Without them it was 45, and the tokenizer's loop makes it 44. Two entries of the concurrent row changed and
its sum did not: `cond-timeout` instantiates the invariants of `Proofs/Shared`, which had 6, and `event-reuse` has 1. The
waits of the hand-off (2), of `late` and of the gate are generated since, which makes it 40, and so are the 2 outer loops of
`des_queue_drain` in 8 translations, which makes it 24. The loops over a protocol that a local counts (5) make it 19. The dot products of `fast-math`
(4) make it 15, the receivers whose wait is a parameter (3) make it 12, and `countdown` (2) makes it 10. The
loops whose place the value read last gives (3) make it 7, and the counted statement (`solveUntil`) and the wait (`putc`)
make it 5. The counted statement that pays for each step (`pushAll`) makes it 4, and the counted statement in a protocol (3)
makes it 1.

### Engine ledger rows

New rows. Numbers are assigned when the fsym lane records them in its ledger.

* **P09-E1** residual-goal attribution: each goal `fsym` leaves names its origin (the
  postcondition conjunct, the side condition of which rule). Stop reasons are returned in
  machine-readable form by `Auto.runReport`, using the shared `Auto.run` entry (extends #14, #15).
* **P09-E2** strongest-postcondition inference at returns for `FTotalTriple`/`FTriple` and the
  thread backends, as `inferPost` does for `WP` segments.
* **P09-E3** abduction report: at "no plan for its precondition", return the missing atom with its
  unknowns.
* **P09-E4** `@[fsym_inv]` loop-invariant registry: apply the backend's loop rule with the
  registered invariant and measure; parameters by the planner, frame inferred.
* **P09-E5** `@[fsym_upd]` ghost-update registry, keyed by heads, tried at returns. It generalizes
  the caller updates of 9f. Implemented (`docs/proof-automation.md`, "Registered updates").

Existing open rows on the path: #55 and #60 (cost in large states: generation runs many
walks over the arena's state), #58, #59, #61 (arena planning), #62 (struct ownership in a thread),
#64–#67 (the FBA updates' workarounds, which E5 and the bump-ledger family replace).

## Maintainer decisions (2026-10-15)

1. **Placement: approved.** The offline generator plus the registries `@[fsym_inv]` and
   `@[fsym_upd]` and the oracle outputs E1–E3. Engine requests P09-E1 to E5 are approved.
2. **The specification boundary: approved.** `fits`, the creation precondition and the visible
   parameters are hand-stated. A creation triple with an `FAdmit` companion is mandatory for every
   instance, including an arena creation theorem that does not exist today.
3. **Register status: `open`** (no new `planned` status).
4. **Hint producers: local solvers only.** CHC solvers such as Z3/Spacer and Eldarica may produce
   hints. They run offline, never in CI, and their results are committed as hints. No external
   AI service is used: no repository source is sent out. The acceptance targets need no producer.
5. **Generator home: the `Air2Lean` package**, a Lean executable importing `ZigLean.Sep.Fsym.Auto`.
