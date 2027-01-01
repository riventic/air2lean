# Separation proof tools

For the full-state logic (`ZigLean/Sep`), the general symbolic executor `fsym` walks
generated code from an invariant alone: [proof-automation.md](proof-automation.md).

The legacy tactics `sep_normalize` and `sep_frame` (`Sep/Automation`) and the legacy
total-correctness rules (`Sep/Total`, `Sep/Loop`) are deleted; `fsym` normalizes and frames
full-state assertions. The legacy symbolic-execution tactics of P01 are retired
([below](#symbolic-execution-steps-p01)).

Whole-array ownership is `ZigLean/Sep/Mem/Arr.lean` (imported by `ZigLean.Sep.Fsym.AutoAll`).
`arr_split hp hk hs` splits `arr p xs` into `arr p (xs.take k)` and
`arr (p.add (Enc.size T * k)) (xs.drop k)`. It requires `k ≤ xs.length` and
`Enc.align T ∣ Enc.size T`; both endpoints, including empty arrays, are supported.
`arr_focus hp hk ha hs` additionally requires `k < xs.length` and
`a ∣ Enc.align T` and exposes the element as `pts` between those two ranges.
The suffix begins at element `k + 1`. These lemmas split the existing byte ownership
using `bytesAt_split`; they do not allocate, copy bytes, or assume an encoding
round-trip law. Empty ranges remain `arr` assertions, with their pointer and alignment
requirements, rather than becoming `emp` automatically.

`arr_append_of_heap hn hp hm` joins contiguous typed ranges; `arr_reassemble hn hk hp hm`
joins a prefix, an updated element at full ABI alignment, and the original suffix into
`arr p (xs.set k w)`. Both require positive element size and actual memory backing
(`m.heap = h ∪ hF`). That premise matters: disjoint assertions alone can describe different
addresses or block kinds for two ranges in the same block. In the full-state logic the joins
are updates that read the labels from the memory (`EUpd.arr_join`, `EUpd.arr_unfocus`).

`fsym` walks item loads and stores on whole-array ownership with the `@[fsym]` rules
`FTotalTriple.arr_load` and `FTotalTriple.arr_store` (an in-bounds item `p.elem (Enc.size T) i`
at the type's alignment; the array stays whole, the bound `i.toNat < xs.length` is a side
condition; item `0` through `p` itself, the form the walk gives `p.elem _ 0`, by
`arr_load_zero`/`arr_store_zero`), and pointer formation `&xs[i]` with `ptrProject_elemOf_of` (an index of any width) and the provider
`Live.arr`. For example:

```lean
import ZigLean.Sep.Fsym.AutoAll
open Zig Zig Zig.FAssn Zig.Auto
example (p : Ptr) (x y z w : BitVec 32) (R : FAssn) :
    FTotalTriple (up (arr p [x, y, z]) ⋆ R) (Zig.store 4 (p.elem 4 1) w)
      (fun _ => up (arr p [x, w, z]) ⋆ R) := by
  fsym
```

`tests/roadmap/proof-tools/ArrayClients.lean` proves the generated `Slices.at` and
`Slices.bumpAt` bodies of the public slice example this way (`fsym` alone), then composes the
clients on independent arrays. The update is modulo 256 and the returned byte is the updated
array's element 3; a capacity of four and an in-bounds selected index remain explicit premises.
These are contracts about existing generated model bodies; they add no source/exporter
qualification or general compiler correspondence claim.

`Proofs/Lists/ContainerGeneric.lean` defines `Lists.Container.SeqImpl Tgt`, a reusable sequence
contract in the full-state logic, for every translation (it names none): the allocator type `A`
with its value `alloc ctx vtp` and the environment's allocator entries `env`, a handle type `H`, a
representation predicate `Rep I φ h xs` (in grants of the allocator with invariant `I` for the fee
`φ`, `docs/sep-full-state.md` §The fee of a grant), the room `Room I xs` an add needs of the
allocator contract, and `add` with `add_spec` stating only that, for one fee `I.fee φ`, the
abstract sequence becomes `xs ++ [v]` or stays `xs` with `error.OutOfMemory` and the fee back, for
every allocator whose entries meet `CAllocSpec`, in both stack modes with room for the declared
stack need `addRoom xs` (`pushRoom` for the linked list, whose `create` pushes its result slot; 0
for the array list). Two generated containers from
`examples/lists/lists.zig` implement it, in the public translation (`Proofs/Lists/Container.lean`
over `Proofs/Lists/Open.lean`) and in each Open case's (`Proofs/Lists/ContainerCases.lean`, the
same instance text, `scripts/gen-integrity.py write-instances`).
`linkedSeq` wraps `push` and stores the sequence in reverse (`list I φ hd xs.reverse`, each
node's token recording its fee). `arraySeq` wraps `std.ArrayListUnmanaged(u32).append`
(`Lists.Append.append_spec`, which gives the fee back); its representation keeps one fee per item
next to `alist`, which covers `.empty`.
`tests/roadmap/container-contracts/Clients.lean` proves two clients once for every `S : SeqImpl Tgt`
from `S.add_spec` and the generic `CTriple` rules, without unfolding a representation. A client
brings one fee per item it may add (`fees I φ n`) and gets back the fees of the adds that did not
happen. `addAll` gives exactly `xs ++ vs`, or `xs` followed by a prefix of `vs` after `OutOfMemory`. Its total
property is a lemma about abstract lists. `addEvens`, a Lean client modelled on the `evens` loop
(not the generated `evens` body), always keeps `xs` as a prefix. The same client theorems are
instantiated unchanged to both containers of the public translation and of every case. A rejected attempt shows that an `OutOfMemory` outcome cannot claim every item was added. Run the fixture
with `lake build Proofs.Lists.Container Proofs.Lists.ContainerCases` and
`lake env lean tests/roadmap/container-contracts/Clients.lean`. Maps,
container deallocation through the interface, and a general ADT library remain outside this
bounded P04 contribution.

`ZigLean/Sep/Iface/Queue.lean` defines `Zig.QueueImpl H α push pop len`, the contract of a
bounded FIFO queue for every item type, handle type and implementation: a representation
predicate `Rep h C xs` (capacity `C`, abstract sequence `xs`, front first) and total
specifications (`FTotalTriple`) of `push` (the item at the back, or an error and the same queue
exactly when it is full: `QueueImpl.Pushed`), `pop` (the front item and the rest, or `none`:
`QueueImpl.Popped`) and `len`, each with its **declared step count** (`pushSteps`, `popSteps`,
`lenSteps`: functions of the capacity and the abstract queue), paid with as many credits and
returning as many receipts. The operations are parameters, so a generated client, whose body
names the generated operations, is stated for every contract over them; a step-free
implementation enters through `QueueImpl.ofStepFree`. Each operation also has a **declared stack
need** (`pushRoom`, `popRoom`, `lenRoom`) and is specified with that room or more in both stack
modes (`room κ k`, `docs/sep-full-state.md` §Stack room); an operation that pushes no block
declares 0 (`QueueImpl.ofStackFree`).
`tests/roadmap/queue-adt` (Zig 0.17.1, 0.16.0, 0.15.2 and 0.14.1) has three implementations over a
caller's buffer:
`QueueAdt/Ring.lean` proves the contract for the ring buffer's `Ring_push`, `Ring_pop` and
`Ring_count` (`ringQueue`, no step; the representation `ring q C xs` is the header, the cells and
`xs = window items head len`, the wrap-around in the pure `QueueAdt/Window.lean`),
`QueueAdt/Spill.lean` for operations that pass the item through a stack block to any ring
(`spillQueue S`: the block's charge on top of the needs of `S`), and
`QueueAdt/Shift.lean` for the linear array of `u16` items whose `pop` moves the rest down
(`shiftQueue`, `popSteps C xs = xs.length`; the loop by `loop_exact` over its generated
invariant, `QueueAdt/Inv.lean`, the cells in the closed form `arrMove`). Each operation is one `fsym` walk with the
implementation's update at its return. `QueueAdt/Clients.lean` proves the generated clients for
every contract over the operations they call, with `S.Rep` opaque and the contract's
specifications as the only rules: `rotate_spec`/`rotateShift_spec` (the front item moves to the
back in the declared steps of the `pop` and the `push`, with room for the larger of their declared
stack needs; the `catch unreachable` of its `push` is not reached; `spill_rotate_budget` and
`spill_rotate_plain` are one client theorem in the two stack modes) and, for P06, `pushAll_spec` (`QueueAdt/Bounds.lean`): `pushAll` pushes the first
`min ys.length (C - xs.length)` items for exactly `pushAllSteps S C xs ys` credits (one body run
and the declared count of the push per item; a full queue ends the loop at the push that fails),
and `pushAll_exact`: under the capacity premise `xs.length + ys.length ≤ C` every item, for
`ys.length + 1` credits plus the declared counts of the pushes (`pushAll_steps`: exactly that
many steps of a run; `pushAll_not_within`: one credit fewer does not pay it).
When the pushes on this input cost zero, `pushAll_exact_free`, `pushAll_total_free`,
`pushAll_steps_free` and `pushAll_not_within_free` recover the tight `ys.length + 1` count
from the same proof. The ring discharges that condition with `pushesSteps_free`. The loop's
invariant holds the credits of the steps left, and `fsym` splits each call's declared count off
them. The counts are loop-body runs of the model (SEM-05), not CPU time. `check.sh`
retranslates the retained AIR of every version, builds the same proof text over each version's
translation (0.16.0's equals 0.17.1's; 0.15.2 and 0.14.1 read a slice's length by loading the
whole slice where later versions load the length field, and the same walks take both), audits the
axioms, runs eleven seeded mutants (`mutants.sh`: a ring
push or pop that does not wrap, a shifting pop that moves nothing or is stated one credit short,
the capacity premise weakened, `pushAll`'s count without the final test's credit or the
failing push's count, or pushing past a full queue, and a stack need below an implementation's
block or below a client's callee) and compares the native run with `expected.txt`. The sequence
contract `SeqImpl` above is stated over the lists program's allocator type and is not yet an
instance of one shared library contract.

`FTotalTriple P c Q` (`ZigLean/Sep/Core/Logic.lean`) is `FTriple P c Q ∧ FReturns P c`:
`FReturns` requires an explicit `c.run m = pure (v, m')` witness for every `Mem.FSeq`
memory that holds `P` with some frame. Divergence and safety panics cannot satisfy this
equality. An unsatisfiable precondition remains vacuous, as with ordinary Hoare logic. Zig
error-union values such as `OutOfMemory` remain return values. `FTotalTriple.toPartial`
projects partial correctness; partial correctness alone never establishes termination. The total
loop rules are in [Loops, recursion and range conversions](#loops-recursion-and-range-conversions). Reports classify theorems over these interfaces by their kernel types, not by
labels (`docs/claim-strength.md`).

The scenarios of the retired `Normalize`, `Clients` and `Total` regressions (AC normalization,
unit/duplicate handling, rejected framing, total bind, rejection of divergence/panics, partial
and total correctness) are `fsym` regressions in the full-state logic:
`tests/roadmap/sep-auto/SepAuto/Frame.lean` and `tests/roadmap/sep-auto/SepAuto/Total.lean`
([proof-automation.md](proof-automation.md)). The array regressions in
`tests/roadmap/proof-tools/` use `Mem/Arr` and `fsym`: `Array.lean` checks
prefix/element/suffix ownership, endpoint and singleton boundaries, a store preserving
neighboring elements and an independent heap allocation, and rejection of out-of-bounds
access, overlap, dropped frames, and incorrect postconditions. `Reassemble.lean` checks
endpoint/singleton/empty boundaries, missing memory backing, inconsistent metadata, two stores
on one array, duplicated ownership, lost frames, stale values, and changed neighbors. Build
with `lake build ZigLean.Sep.Fsym.AutoAll Proofs.Slices.Gen`, then run each with
`lake env lean tests/roadmap/proof-tools/<name>.lean` (`Array`, `Reassemble` and
`ArrayClients`). CI retains the build and fixture logs. These checks establish the stated
model contracts and rejected proof attempts; they add no native/export qualification.

## Symbolic execution steps (P01)

History. P01 (PR126) added `ZigLean.Sep.Step`: proof-producing symbolic-execution tactics
(`sep_unfold`, `sep_step`, `sep_steps`, `sep_intro`, `sep_ret`, `sep_close`, `sep_split`) for
legacy `Triple`/`TotalTriple` goals. Each step elaborated to ordinary lemmas that the kernel
checked. The full-state executor `fsym` ([proof-automation.md](proof-automation.md)) replaced
them. The module was deleted once no proof used it (legacy retirement, lane L6,
[legacy-retirement.md](legacy-retirement.md)).

The following proofs were re-proved with these tactics at the time. Line counts are non-blank,
non-comment proof lines. Statements were unchanged.

| Proof | Before | After |
|---|---|---|
| `bump_spec` (`Proofs/Slices/Sep.lean`, pointer load/add/store/load) | 11 | 4 |
| `reverse_step` (then in `Proofs/Slices/Sep.lean`, since deleted: the invariant is generated, `Proofs/Slices/Inv.lean`; two indexed loads and stores in a `u32` slice) | 64 | 52 |
| `Lists.reverse_step` (`Proofs/Lists/Sep.lean`, in-place list reversal step; the file is deleted, its full-state replacement is `Proofs/Lists/Linked.lean`) | 28 | 19 |
| `Lists.freeAll_step` (`Proofs/Lists/Sep.lean`, read `next`, then free the node; replaced by `Proofs/Lists/Alloc.lean`) | 19 | 16 |
| node triples `node_next_total`, `node_set_next_total`, `node_free_total`, `list_cons_eq` (new, shared) | — | 10 |
| total | 122 | 101 |

Separation bookkeeping (memory threading, disjointness, frame heaps, run equations) disappears
entirely. What remains in `reverse_step` is the list-index arithmetic of the invariant. (The
generated array clients of the former `StepClients.lean` are `fsym` proofs in
`ArrayClients.lean`; `Proofs/Slices/Sep.lean` has since moved to the full-state logic: `fsym`
alone proves `bump_spec` and the body of the `reverse` loop.)

The scenarios of the retired `Steps.lean` regressions are `fsym` regressions in the
full-state logic, `tests/roadmap/sep-auto/SepAuto/Steps.lean`: framed `pts` steps in partial and total
form, an item store through `p.elem` with its neighbours framed, a side condition left visible
as a goal, caller rules with existential/pure postconditions, existentials and facts of the
precondition, and a generated-style `MM` body. It also rejects a missing points-to, a dropped
frame, a store claiming the old value, a wrong array neighbor, and a rule for a different
command. Steps on whole-array ownership `arr p xs` at a symbolic index are the `Mem/Arr`
rules (`tests/roadmap/proof-tools/`, above).

## Loops, recursion and range conversions

Generated loops are proved in the full-state logic with the loop rules of
`ZigLean/Sep/Core/Loop.lean`; each body's step is a triple walked by `fsym`
([proof-automation.md](proof-automation.md)). There is no loop template and no loop tactic:

* `FTotalTriple.loop_measure I μ post step`: total correctness with a measure `μ` on the locals.
  `step` is one run of the body from `I s` that either repeats with `I s'` and `μ s' < μ s` or
  exits with `post`.
* `FTotalTriple.loop_ghost inv post step`: total correctness with a ghost measure `n` carried by
  the invariant `inv s n` (`floopNext`), for loops whose progress no local counts, such as the
  rest of a list.
* `L.loop_measure`, `L.loop_ghost`: the two rules above for every logic `L : FLogic`, a variable of the proof too.
* `FTriple.loop inv post step`: partial correctness from the invariant alone (fixpoint
  induction). `FTriple.admissible_fun` is the partial recursion rule for a `partial_fixpoint`
  group in `MemM`.

A proved loop is a rule like any other: stated over `(@Zig.loop (MM σ) _ _ mb _ body again).run s`
with the `MonoBind` proof `mb` as a parameter, `fsym [loop_rule]` uses it inside the enclosing
body. That is how a nested loop is proved once and used by the outer step.

Range conversions are `fsym`'s step rules for checked arithmetic and unsigned `@intCast`
(`add_step`, `sub_step`, `intCast_step`, …) and its arithmetic solver `fsym_arith`.
`ZigLean/Range.lean` keeps the conditional lemmas and the sum bounds `sum_toNat_le` and
`sum_toNat_lt` (`l.length ≤ 2 ^ k` items of width `w` fit in `w + k` bits) as ordinary
theorems.

`Proofs/Lists/Linked.lean` proves the generated `Lists.sum` from `examples/lists/lists.zig`, a
walk over a singly linked list from its head, once for every node owner `X`: the invariant is a
list segment with the number of remaining nodes as the ghost measure (`loop_ghost`), and the
body's steps are `fsym` walks over the nodes' fields. `tests/roadmap/loop-tactics/Queue.lean` is
its instance at `X := fun _ => emp` with no proof of its own: given the explicit capacity premise
`xs.length ≤ 2 ^ 32`, `sum` returns the exact sum of the items without an overflow panic and
leaves the queue unchanged.

`tests/roadmap/loop-tactics/nested/Proof.lean` proves the translated `pairs` of
`tests/roadmap/loop-tactics/nested/nested.zig` (an inner `while (j < i)` inside an outer
`while (i < n)`) total: under the explicit premise that the result fits in `u64`, it returns
and adds `0 + 1 + … + (n - 1)` to `*acc`. Both loops use `loop_measure`; the outer step's walk
applies it to the inner loop with the inner loop's registered invariant, measure and exit post
(`@[fsym_inv]`, P09-E4), which `air2lean-invgen` (P09, `docs/invariant-synthesis.md`) generates
into `nested/Nested/Inv.lean`. The AIR is
retained with its provenance in `nested/`; `nested/check.sh` retranslates it, compares the result
with the committed `nested/Nested/Gen.lean` byte for byte, regenerates `Inv.lean` and compares it
the same way, checks that seeded mutants of the generated invariant fail, and checks the proof and
its legacy form by `toTotal_on_plain` (`tests/roadmap/strength-log/LoopTactics.lean`).

A recursive group becomes a `mutual` block of `partial_fixpoint` defs with unfold equations
`<fn>.eq_1`. `Proofs.Recursion.Proofs` proves the pure functions of
`examples/recursion/recursion.zig` with `FTotalTriple.rec_group` and one `fsym` walk per group:
all-input `gcd`, mutual `isEven`/`isOdd`, and `fact` under its existing `n.toNat ≤ 12` bound.
`tests/roadmap/loop-tactics/Recursion.lean` consumes their public adequacy projections and keeps
its result equations unchanged, each under a standard-axiom guard, with no per-program induction or
copied command walk. Pure recursion still retains STK-01 for its native interpretation.

The scenarios of the retired template checks are `fsym` regressions in
`tests/roadmap/sep-auto/`: `Total.lean` proves a countdown with `loop_measure`, rejects a step
whose measure does not decrease (a counter stepping away from its bound, a reset counter) and
shows that no measure makes the step of a body that always repeats (`spin_no_measure`);
`Arith.lean` checks the range conversions and that a sum or narrowing cast without a range
premise is not proved.

Build with `lake build ZigLean.Sep.Core.Loop ZigLean.Sep.Fsym.Auto ZigLean.Sep.Core.Strength
ZigLean.Simp Proofs.Lists.Linked Proofs.Recursion.Proofs air2lean air2lean-invgen`, then run
`lake env lean tests/roadmap/loop-tactics/<name>.lean` for `Queue` and `Recursion`, and
`tests/roadmap/loop-tactics/nested/check.sh`.

This is a bounded P03 contribution. The loop rules are sequential: concurrent loops (and
termination under a scheduler) are out of scope. Invariants and measures are not inferred. The
memory-backed recursive `Pointers.addDown` is proved total in the generated model (explicit
stack budget; see docs/proof-automation.md; native interpretation retains premise STK-01), and no ring-buffer example exists in `examples/`.

### Dispatch loops (L03)

The emitter turns a labelled-switch state machine (`continue :sw`) into
`Zig.loop (f.loopN ..) f.againN`, with the selector in the locals field `dispatchValueN`. One
rule of `ZigLean/Sep/Core/Loop.lean` proves every such loop, `FTotalTriple.loop_dispatch sel inv
data rank B post step`; a machine supplies:

* the invariant indexed by the selector's state, `inv k s` (one case per state);
* the consumed data `data s` and the state's rank `rank k`, with a bound `B` above every rank: the
  measure `B * data + rank` is the lexicographic order of (data, rank), so a transition that
  consumes nothing must lower the rank. `fsym_arith` evaluates a rank on a constructor without a
  tag (engine ledger #21);
* the step premise, by a case split on the selector (`cases`) followed by `fsym`, which walks each
  prong. An integer selector needs no split: `fsym` splits on the selector's tests and the
  invariant excludes the other values.

`tests/roadmap/dispatch-templates/TokenizerProof.lean` proves `countTokens` from
`source.zig`, a tokenizer state machine (`start`/`ident`/`number`/`done`). Its translation is committed for
Zig 0.17.1 and 0.16.0, and `check.sh` compares it with a fresh compiler export. The loop's rank, invariant, measure and
exit post are generated from the reference automaton ([loops of a labelled `switch`](invariant-synthesis.md)).
`countTokens_total` shows that over a buffer
`up (arr p xs)`, the function returns the reference automaton's token count modulo `2 ^ 32` and
leaves the buffer unchanged. Its loop's steps run in the plain mode (`plain`). Its legacy total
triple, through `FTotalTriple.toTotal_on_plain`, is in
`tests/roadmap/strength-log/DispatchTemplates.lean`. The generated classifiers are equations proved against `alpha`/`digit` on
all 256 bytes. `DispatchTemplate/Template.lean` instantiates the rule for small machines with an enum and an
integer selector, and shows that a wrong invariant (at `count`) and a rank that does not order the
states (at `idle`) are not established by the walk, next to positive controls. `check.sh` also requires air2lean to reject
the real exported AIR when one `switch_dispatch` target is changed to a block, an absent ID, or
the dispatch itself.

The invariants of the small machines are written by hand: they test the rule. A labelled switch has only structured
`continue :sw` dispatch, so these proofs imply nothing about unrestricted control flow.
Zig 0.16.0's `translate-c` demotes a C function that uses `goto` to an `extern` declaration
("TODO goto"), so C goto state machines do not reach this form.

## Model cost: step counts (P06)

The translator puts a step (`Zig.tick`) at every run of a loop body and at the entry of every
function of a recursive call group; `Mem.ticks` counts them. A step needs a credit or the plain
mode (`docs/sep-full-state.md` §Step ticks), so a cost bound is a resource of `FTotalTriple`: a
precondition that holds `credits B` pays at most `B` steps. `ZigLean/Sep/Core/Cost.lean` reads
counts off such triples:

- `FTotalTriple.ticks_le` (a run paid with `N` credits makes at most `N` steps), `ticks_ge` (a
  run that returns `N` receipts makes at least `N`) and `ticks_eq` (both: exactly `N`), from a
  start whose resources hold no credit, meter, receipt or `unmetered` fragment (`CreditFree`).
  `ticks_eq_post` also gives the final memory: its live bytes are the untouched frame and a part
  that holds the postcondition. `FTriple.ticks_le`, `ticks_ge` and `ticks_eq_post` are the
  partial forms, for a run that returns (a concurrent call through `CTriple.toSolo`).
- `FTotalTriple.not_fewer_credits`: no proof pays the same run with fewer credits, so a bound
  is tight.
- `FTotalTriple.loop_exact`: a loop whose measure drops by exactly one per body run and is zero
  at the exit runs its body `n + 1` times from the measure `n`; the client proves one body run
  with `fsym`. It is an instance of `FLogic.loop_exact` (every logic of a sequential program; `FTriple.loop_exact` is
  partial correctness), and `CTriple.loop_exact` is the partial form for a loop of a concurrent function,
  and `CTriple.deadline_loop_exact` the total one (a deadline of `b * (n + 1)` stops for a body of `b`).
- `FTotalTriple.of_credits_plain`: a proof that pays its steps with credits gives the plain-mode
  statement of the same program.

`Lists.Linked.sum_exact` (`Proofs/Lists/Linked.lean`) states the cost of the generated `sum` of
`examples/lists/lists.zig`: over `xs.length` items it pays `xs.length + 1` credits (one per node
and the final null test) and returns as many receipts. `Proofs/Lists/Bounded.lean` shows that the
bound is tight (`sum_not_within`, `sum_loop_not_within`: `xs.length` credits pay neither the
function nor its loop, whatever the postcondition) and that `sum` returns the sum after exactly
`xs.length + 1` steps, with the frame untouched and the same list in the final memory
(`sum_steps`). `Lists.Alloc.freeAll_exact` (`Proofs/Lists/Alloc.lean`) states the loop-step count
of `freeAll` for every allocator that meets the contract `CAllocSpec`: `xs.length + 1` credits
(one per node and the final null test) and as many receipts; the allocator's calls take none.
`freeAll_steps` reads it: every run of `freeAll` in one thread that returns has run exactly
`xs.length + 1` steps (the contract is partial, so whether it returns is the allocator's). Over an
allocator that meets the total contract (its entries with a deadline, [alloc-spec.md](alloc-spec.md)) it
returns: `freeAll_total`, and `freeAll_steps_total` without that premise.

These counts are model counts, premise SEM-05 (`docs/premises.md`). A step has no time weight:
straight-line code outside a loop body or a recursive entry takes none, and nothing here relates
a count to CPU time, cache behavior or instruction counts. Such a claim needs a separate
calibration argument. The counts are read off sequential runs; a thread's steps pay with the same
rules, and their counts are not read off yet. The allocation counts of the retired hand-written
heap (`push_cost`, `pushAll_cost`, `append_capacity`, and the freed-block count of `freeAll_cost`)
are not restated: with a translated allocator, "no leak" is a postcondition that owns no grant
(`docs/alloc-spec.md`); `freeAll_cost`'s loop-step count is `freeAll_exact`. Build with
`lake build ZigLean.Sep.Core.Cost Proofs.Lists.Bounded Proofs.Lists.Alloc`.

## Concrete runs of programs with loops

`Zig.loop` is a `partial_fixpoint`: the least fixpoint of its unfolding, which the kernel does
not compute, so `decide +kernel` cannot evaluate a run that reaches a loop. A kernel-checked run
of a concurrent program with loops under one schedule unfolds the loops first
(`Proofs/Sync/Mutex.lean`):

```lean
theorem mutexCounter_completes :
    ∃ σ, Witness.okVal (Sched.run ⟨.any, .available⟩ dispatch 1000 (fun _ => 0) (mutexCounter ⟨⟩)
      (mem0 σ)) = some 4 := by
  refine ⟨.fresh, ?_⟩
  iterate 5 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel
```

1. Each `simp` pass rewrites with the `zig_run` set: the generated code, the ZigLean models that
   hold a loop and `Zig.loop`, each by its defining equation (contents, emission rule and how to
   pick `n`: [proof-automation.md](proof-automation.md), kernel-run witnesses). The code a loop's
   rewrite exposes waits for the next pass, so check `n` on the deepest translation. A
   hand-written definition on the path (a test's `dispatchW`, a client over an interface) is
   unfolded by name first (`delta`, `unfold`).
2. The kernel computes the run (`Witness.okVal`/`Witness.errOf`, `ZigLean/Conc/RunResult.lean`).
   A wrong value, a run out of fuel, or a reached loop that is not unfolded or needs more
   iterations leaves the goal unproved.
3. The kernel keeps every step in memory, so a run shows one thing over the smallest program and
   the shortest schedule that show it. Three rewrites make the start memory cheap
   (`ZigLean/Mem/GlobalScan.lean`, used in `tests/roadmap/io-threaded/IoThreaded/TimedBase.lean`,
   `scanned`): `Mem.ofGlobals_scan` places the globals in one scan, `Mem.ofGlobals_lazy` places
   them by their sizes, so that only the bytes that the run reads are computed, and
   `Enc.fields_scan` lays out a struct constant whose fields are in the order of their offsets
   (std's `Io.VTable`) in one scan.

The same witness is stated again over the translations of other Zig versions and targets (the case
theorems of [theorem-inventory.md](theorem-inventory.md)). The run's path differs between them (a
macOS `std.Thread.Mutex` enters the loop of `os_unfair_lock_lock` on every lock, a Linux one only when
contended), and std functions may have other names or not exist. The proof names no generated
declaration, so it covers every translation whose run needs at most its `n` passes.

A mutual `partial_fixpoint` group (a recursive call group of generated code) is unfolded the
same way, by its defining equations (`unfold`), once per round of calls the run makes.
`tests/roadmap/proof-tools/SoloRun.lean` checks the scheduler's run of such a group
(`even_six`), its in-thread reading (`even_six_solo`), their axioms, a run unfolded too few times
(stuck, rejected) and a wrong value (refuted). The earlier tactic for these goals,
`unroll_sched` (`ZigLean.Conc.Unroll`, which cut each loop after `k` iterations), is deleted (L17).

A concrete in-thread reading of a concurrent function, the run that `CTriple` speaks about
(`(Sched.soloRun fuel x).run m`), needs no cut and no tactic of its own: the same `zig_run`
passes rewrite each generated definition, `partial_fixpoint` group and `Zig.loop` by its
defining equation, once per call or iteration the run makes, and `decide +kernel` computes the
result. A run that reaches a definition not unfolded far enough gets stuck there and is
rejected. Only the hand-written client is named (`unfold client vt`).
`AllocArena.ArenaObstruction.client_illegal` runs the stock `ArenaAllocator`'s `alloc`, `alloc`,
`free` this way from a memory that `Mem.FSeq` holds in (`Mem.FSeq` of a concrete memory is
decidable), as do the refuted clients of `AllocTranslated.ListsPage`.
