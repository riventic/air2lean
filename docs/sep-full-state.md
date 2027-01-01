# Separation logic over the full state

Status: this logic is the project's one proof framework ([proof-framework.md](proof-framework.md));
its modules are in `ZigLean/Sep/`, proof-only (the runtime root `ZigLean.lean` does not import
them). Sections that describe its build-up (the prototype, §Migration, the phases) are kept as the
design record. CI builds them (`Full-state separation logic`). The axioms are `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`, `admit` or
`native_decide`.

## The problem

`Assn := Heap → Prop`, and `Mem.heap` holds only the live bytes. `Triple` quantifies over every
`Mem.Seq` memory whose live bytes split into the precondition's part and a frame, so nothing
outside the live bytes can be constrained or kept. The P4b PageAllocator work
(`docs/alloc-page.md`, `tests/roadmap/alloc-translated/PageObstruction.lean` on
`codex/alloc-translated-p4-page`) proved that this rules out real programs:

| | what the program reads | why no `Assn` can constrain it |
|---|---|---|
| O3 | the atomic layout under `addr_hint` (`locIdx` throws `.unspecified` for a location of another size) | `Mem.atomics` is outside the heap |
| O1 | `@intFromPtr` of the hint after its mapping was unmapped (`ptrAddr` needs the dead block's metadata) | dead blocks are outside the heap |
| O2 | the size of the mapping behind a granted region | `granted` hid the block (fixed on `codex/alloc-translated-p4-fba`: `tok p n k A S K`) |

The FixedBufferAllocator proof on `codex/alloc-translated-p4-fba` ran into the same gaps. It
calls `@intFromPtr(buffer.ptr + end_index)` when every buffer byte is lent out, so its proof keeps
a "pin" byte to know the block. Its generated `@memcpy` overlap checks also need the address
ranges of distinct live blocks to be disjoint, which `Mem.Seq` does not provide (today this is a
placement premise).

These gaps are not specific to allocators. Any program that uses atomics on ordinary memory, or
keeps integer or pointer handles to freed memory, has the same problem.

## The design: full-state resources

A resource (`Res`, in `ZigLean/Sep/Core/Res.lean`) has two parts.

1. **Owned bytes with a constraint on their atomic layout.** `heap : FHeap` maps each location
   to an `FCell`, which is the legacy `Cell` plus `atom : Option (Nat × Nat)`, a **tag
   constraint** (§Atomic tags are constraints): `some (o, len)` says that the atomic location
   covering the byte (`tagOf (shapes m)`) is `(o, len)` or that there is none; `none` says nothing.
   * The frame rule keeps the frame's constraints true.
   * A precondition can require the layout that an atomic op leaves. The atomic points-to is
     `apts p v`: the 8 bytes at the 8-aligned `p` hold `v`, and their constraint is `(p.off, 8)`.
   * An atomic op on owned bytes, whatever their layout, creates or reuses a location over those
     bytes only, and may retire locations over them (`retireAt`); retiring only removes
     locations, so every frame constraint stays true. The rules take any owned word
     (`wpts`, any constraint) and leave an `apts`.
2. **Persistent block knowledge.** `know : Know` is a set of pairs `(b, A)`. The assertion
   `known b A` means "block `b` exists and has address `A`".
   * Block ids are never reused, and a block's address never changes. `free` flips `live`; on P2,
     `munmap` trims `kind` and `mremap` grows `bytes`. So the fact stays true in every later
     memory (`KMono`), including after `free`.
   * It is knowledge, not ownership. It is duplicable (`known_dup`), owns no bytes, and composes
     by union.
   * It is not droppable by entailment (`emp` has no knowledge). Instead the triple rule
     `FTriple.drop` forgets it, which keeps `emp` an exact unit.

A memory holds `r` with frame `rF` (`Holds`) when two things are true:

* `r.heap ∪ rF.heap` matches `m` (`FMatch`): its cells are exactly `m`'s live bytes, each byte
  meets its tag constraint (`TagSat`), and the two heaps are disjoint;
* both knowledge sets are true in `m`, i.e. contained in `Mem.kn m` (every block, live or dead,
  with its address).

The memory invariant is `Mem.FSeq := Mem.Seq ∧ ShapesWF (shapes m) ∧ Mem.LiveDisjoint m`: every
atomic location has a byte, no two overlap, and no two live blocks share an address, but for two read-only globals (stage 3,
below). `locIdx` only creates a location where none overlaps (after retiring the overlapping
ones), and every new block is placed clear of the live ones (`Mem.ofGlobals_liveDisjoint` for the
start), so every reachable memory satisfies this.

`FTriple P c Q` (in `ZigLean/Sep/Core/Triple.lean`) is `Triple` with `Holds` in place of the heap
split and `FSeq` in place of `Seq`.

```
FTriple P c Q := ∀ m r rF, Holds m r rF → P r → m.FSeq →
  match (c.run m).run with
  | none => True | some (.error e) => e = .stackOverflow
  | some (.ok (v, m')) => ∃ r', Holds m' r' rF ∧ Q v r' ∧ m'.FSeq
```

A stack overflow (`.stackOverflow`: an exhausted stack budget, or a stack block without room in
the address space) counts like a run with no result (premise STK-01); every other error is
excluded.

### Why tags on bytes, and not a separate `↦ₐ` resource

An atomic location is a property of particular bytes. A separate atomic resource disjoint from
the bytes would need an extra exclusion invariant: plain ownership and atomic ownership of
overlapping bytes must not coexist, and mixed sizes must be ruled out. Putting the tag on the
byte gets this for free:

* disjointness of byte ownership is disjointness of layout ownership;
* `apts` is just "owned bytes with a uniform constraint";
* plain loads and stores ignore tags, so every legacy rule still applies.

`apts` is the derived `↦ₐ`. It also frames like bytes.

### Atomic tags are constraints (semantic decision, alloc M2)

The first version read the tags exactly: `Holds` required `m.fheap = r.heap ∪ rF.heap`, tags
included. That is unsound for an atomic op on bytes owned as plain bytes (`up`, any layout), which
the arena needs (a node's header comes from its child allocator as a plain region and is then
accessed atomically). A location may cover owned bytes **and frame bytes**: a 16-byte (`u128`)
location, or any location over memory that was split between owners after it was used. An atomic
op on the owned bytes retires that location (`retireAt`: memory reused for another object, which
the model allows when every access to the old location happened before), so the frame's bytes
lose their tag, and no resource holds the new memory with the same frame. Kernel-checked:
`tests/roadmap/sep-full/ExactTags.lean`, `no_plain_atomic_triple` (against a copy of the old
`Holds`).

So a tag is a constraint. `some t`: the location over the byte is `t` or none; `none`: no
constraint (`TagSat`). Then:

* **Retire keeps the frame.** `retireAt` removes locations and never touches a block's bytes; a
  removed location leaves its bytes without a location, which meets every constraint
  (`TagSat.mono`). The new location covers only the op's own bytes. So `holds_after` holds for
  any constraint on the word, and the frame's cell values are unchanged (the op writes only the
  owned bytes; a load writes nothing).
* **Every read is the bytes.** In one thread the op reads the newest message of its location,
  which has the block's bytes in every case: an existing location of the op's shape gets a new
  message when the bytes differ or a plain write happened since (`locIdx`); a new location and a
  location that replaces retired ones start with the bytes. So a rule's value comes from the
  owned bytes whatever the layout (`locIdx_post`: `lastBytes = curBytes`), and the rules that
  read (`atomicLoad`, `atomicLoadAs`, `atomicLoadPtr`, `atomicLoadUnorderedEnc`, the `cmpxchg`
  rules, RMW) need no exact tag. `locIdx_noErr_single`: in one thread `locIdx` never throws;
  `locIdx_noErr_word`: nor does it at an owned word of any constraint in any thread (MM-21:
  `retireAt` checks only the bytes the op shares with an old location, which the owner's accesses
  cover).
* **What the constraint still says.** `apts`'s constraint `(p.off, 8)` keeps the shape of the
  layout over the word (`apts_layout`, O3: a memory with a 4-byte location at the hint holds
  no `apts` there), which a concurrent protocol needs (racing mixed sizes are `.unspecified`).
* **Plain bytes.** Constraints can be dropped (`Res.untag`, `FTriple.untag`), so an atomic rule
  applies to bytes owned as `up` (`wpts_of_up`); afterwards they are an `apts`
  (`plain_atomic_triple`).

No theorem statement changed. Each op has one analysis of its run (`atomicLoad_run`, …) that
gives both the general sequential rule (`FTriple.atomicLoadW`, `atomicStoreW`, `cmpxchgHitW`, …)
and the thread rule of an `apts` word (`FTTriple.atomicLoad`, …); the sequential rules with `apts`
preconditions are the thread rules read sequentially (`docs/sep-threads.md` S1, step 5).
`FAllocSpec`, `AllocSpec` and the allocator specifications are unchanged.

### Why knowledge, and not owning the dead block

A dead block has no bytes to own, and its address must stay readable by anyone who has seen it:
the allocator, the client that freed it, and other threads. That is exactly persistent,
duplicable knowledge. Owning a byte of block `b` gives `known b A` (`FTriple.know_intro`).
`@intFromPtr` of a pointer into `b`, live or dead, needs only `known b A` (`FTriple.ptrAddr`).
This also removes FBA's pin byte: the allocator invariant keeps `known buf A`.

**Deadness is knowledge too** (`KFact.dead b`, the assertion `dead b`, L4 2026-10-15): block `b`
exists and is dead. No primitive revives a block (`KMono`, and for allocations
`kn_dead_afterAlloc` from `afterAlloc_old`), so it stays true. Only the steps that end a block give
it: `FTotalTriple.free_dead` (`Mem/Block`) and `FTotalTriple.munmapWhole_dead` (`Os/Mmap`); the
default rules `free` and `munmapWhole'` forget it (`EUpd.dead_drop`). `Holds.dead` reads it back
as a fact of the memory, so a later access or `munmap` of `b` is `.illegal` (`access_illegal`,
`Os.munmap_dead`, `ZigLean/Os/MmapRun.lean`). An allocator contract (`FAllocSpec`, `CAllocSpec`)
does not promise it: a `FixedBufferAllocator` `free` leaves the grant's block live
(`tests/roadmap/lists-fba/ListsFba/NotDead.lean`).

**A block's kind is knowledge too** (`KFact.kind b K`, the assertion `knownKind b K`, up to
`BlockKind.norm`): no step changes the kind of a block, dead or live, but the base of a mapping,
which `norm` forgets. Owning a byte of the block gives it (`EUpd.knownKind_of_bytesAt`). With
`known b A` it is what is left of the cells' labels when the cells go into typed points-tos, which
hide them (`blockLabels`, `ZigLean/Sep/Alloc/GrantFields.lean`): an allocator's token names the
labels of its grant's cells, and `EUpd.cells_of_pts` gives a typed value's cells the labels known
of its block. The size label is not kept: `EUpd.relabel` changes it.

**A thread's `errno` cell is knowledge** (`KFact.errno b t`, the assertion `errnoAt p t`): block
`b` is the live cell of thread `t`, four aligned bytes that decode to a number
(`Block.ErrnoCell`). Its bytes cannot be owned, because a libc call changes them whatever its
caller owns (`BlockKind.mappedLo`, [os-threads.md](os-threads.md)). So the fact says that a value is
there and never which one. `errnoPtr` gives it (`FTriple.errnoPtr`). With the token `cur t` of the
running thread, a load gives an arbitrary value (`FTotalTriple.errno_load`) and a store of a
defined value keeps every assertion (`FTotalTriple.errno_store`), both also as thread rules
(`ZigLean/Sep/Os/Errno.lean`). No step ends or moves the cell. A store of `undefined` has no rule:
it would end the fact that the bytes are defined.

### Alternatives considered

* **State `AllocSpec` in the concurrent logic** (`ZigLean/Conc/Logic.lean`, where `Proto.inv` is a
  predicate on the whole `Mem`). A whole-memory invariant can constrain atomics and dead blocks,
  and it suits a process-shared allocator. The drawback is that it has no frame: every client
  proof would have to be a `Proto`. This is not a replacement for full-state resources but a
  layer on top of them (see the concurrency section). Recommended for the thread-safety
  statement only.
* **A stronger `Mem.Seq`**, saying every stored pointer's block exists. This rules out
  `hintedLost`, but it gives no address facts, so the hint and alignment arithmetic still cannot
  be proved. It also says nothing about the atomic layout (O3).
* **Making all atomics plain in sequential runs.** This is unsound for the model: `locIdx` really
  throws on mixed sizes.

## Comparing array results

Use [`FTotalTriple.runs_arr`](../ZigLean/Sep/Mem/ArrRead.lean) when a client needs to read
back the contents of a computed array. Supply the total contract, show where the array
occurs in its postcondition, and prove that the element size is positive and divisible by
its alignment. The result retains the postcondition and the frame. Every in-bounds typed
load starts from the same final memory. Its access metadata may change during the read.

`FTotalTriple.agree_arr` applies this argument to two implementations with a common expected
list. They can use different addresses and frames. [The slice proofs](../Proofs/Slices/Agreement.lean)
compare overlapping copies and in-place reversals across translations. Both calls must return
even for an empty slice. The conclusion compares the array contents only. It makes no claim
about unrelated state, timing, or correspondence with compiled binaries.

## Prototype theorems

| module | theorem | content |
|---|---|---|
| `Res` | `sep_comm`, `sep_assoc`, `sep_emp`, `sep_lift`, `known_dup`, `up_sep`/`sep_up`, `up_lift`, `up_emp` | the algebra: `up` embeds legacy `Assn` (any tags, no knowledge) and is a ∗-homomorphism |
| `Triple` | `FTriple.frame`, `conseq`, `bind`, `ret`, `ex`, `lift`, `drop`, `of_pure_run` | structural rules |
| `Triple` | `Tame.load`, `loadBytes`, `alloc`, `ptrAddr`, `pure'`, `bind` | these primitives keep the layout, every block's address and the other knowledge, from any memory (a store or a `free` does so only outside the `errno` cell) |
| `Triple` | `FTriple.know_intro`, `FTriple.ptrAddr`, `ptrAddr_none`, `ptrFromAddr_run`, `FTriple.ptrFromAddr` | knowledge from ownership; `@intFromPtr` of live or freed pointers; `@ptrFromInt` changes nothing and never fails (an ambiguous address gives a pointer without provenance: O4 fix, `docs/address-reuse.md`) |
| `Disjoint` | `Mem.LiveDisjoint`, `LDMono.set`/`push`/`grow`, `Mem.newAddr_addrFree` | live blocks have disjoint address ranges (`Block.clearOf`); every block update of the memory model keeps it |
| `Triple` | `Holds.apart`, `FTriple.apart` | owned bytes of two different blocks, one of them no read-only global, lie in disjoint address ranges (`LiveDisjoint` is part of `FSeq`) |
| `Ghost` | `Upd.alloc`/`issue`/`retire`/`reassign`/`bump`, `gfrag_mem`, `FTriple.upd`/`upd_post`/`mem`, `Upd.frame` | epoch ledgers of named grants (§Ghost state): frame-preserving updates; a token of the current epoch names a grant the authority records |
| `Atomic` | `locIdx_post`, `locIdx_noErr_single`, `holds_after`, `FTriple.untag` | `locIdx` in one thread, any layout: no error, the new location only over the bytes, overlapping ones retired, newest message = the bytes; the frame's constraints stay true |
| `Atomic` | `FTriple.atomicLoad` | `{apts p v} atomicLoadAt 0 ord 8 p {w. ⟪w = v⟫ ⋆ apts p v}`, any order |
| `Atomic` | `FTriple.atomicStore` | `{apts p v} atomicStoreAt 0 ord 8 p w {apts p w}`, any order |
| `AtomicPtr` | `FTriple.atomicLoadUnorderedEnc`, `FTriple.cmpxchgPtr` | pointer-valued `aptsE`: the `unordered` load reads the value; a strong `cmpxchg` with the held value succeeds |
| `AtomicRules` | `FTriple.atomicStoreUnorderedW`, `…AsW`, `…EncW` | an `unordered` store to an owned 64-bit word (integer, packed value, pointer) |
| `Seq` | `Sched.run_solo`, `Sched.run_eq_seqRun`, `ThreadFreeC.*` | a one-thread scheduler run of a `ThreadFree` concurrent function is its sequential reading |
| `Conc` | `CTriple.bind`, `liftMem`, `pick_bind`, `step`, `know_intro`, `forget`, the `CNorm` lemmas (in `fsym_norm`) | full-state triples for a concurrent function called in one thread (`Sched.soloRun`, oracle `0`) |
| `Atomic` | `apts_layout` | **O3**: a memory that holds a word as `apts` has no atomic location of another offset or size over it (`docs/alloc-page.md`'s `odd` memory holds no `apts` of the hint) |

The prototype toy allocator (`Full/Toy.lean`: the shape of `PageAllocator.map`'s hint protocol,
with the hint as a `u64` and the last mapping in a plain slot) is retired with the hand-written
allocator model (D2). The protocol is proved on the translated `PageAllocator` against
`FAllocSpec` (`tests/roadmap/alloc-translated/PageAlloc.lean`): its invariant owns the hint as a
pointer-valued `aptsE` (O3) and, for a non-null hint, only the knowledge `known b A` of its
block's address (O1), so `free` keeps it and the next `alloc` reads the dangling pointer's
address. The obstruction memories `odd` and `hintedLost`, with the same heap as a good memory,
differ from it in the resources a precondition can see (`PageObstruction.lean`). The toy's block
rules (`FTriple.alloc'`, `free'`, `allocC`) moved to `Mem/Block`, and `apts_layout` to `Atomic/Atomic`.

## Soundness

* **Frame rule.** The frame `rF` is in the definition, so `FTriple.frame` holds for every program.
  It now covers the frame's tags and knowledge. It is non-trivial for primitives because each
  primitive rule must re-establish `Holds m' r' rF` for an arbitrary `rF`:
  * the frame's bytes are unchanged;
  * their constraints stay true, because a new location covers only owned bytes and a retired
    one leaves its bytes without a location (`holds_after`, `locIdx_post`'s tag statement);
  * the frame's knowledge stays true (`KMono`: blocks are only pushed or replaced with the same
    address).
* **No lifting.** The bridge from legacy triples (`FTriple.ofTriple`, `FTotalTriple.ofTotal`) is
  deleted: every rule is proved on `Holds` directly, so no rule depends on the old logic's
  guarantee ("live frame bytes unchanged").
* **Knowledge.** A `Holds` memory contains every fact in `r.know`. `KMono` holds for every
  primitive:
  * alloc pushes a block (`KMono.push`);
  * free, store and `munmap` replace a block with one at the same address (`KMono.set`);
  * loads, atomics and `ptrFromAddr` do not change the blocks.

  `known b A` cannot be forged: `FTriple` quantifies over every `Holds` memory, and a false fact
  is in no `Mem.kn`.
* **Layout.** `ShapesWF` is part of `FSeq`, and every atomic rule re-establishes it
  (`locIdx_post`). `tagOf` is the first location covering a byte. Under `ShapesWF` it is the only
  one (`tagOf_of_mem`), so a constraint over owned bytes bounds what `locIdx` finds.
* **Adequacy.** A client proof starts from a memory that holds its precondition (the start
  memory, `Core/Init`: `Mem.init_fseq` and the program-start adequacy theorems). A
  full triple quantifies over fewer memories than `Triple (up P)`: exactly those whose full state
  fits. This is intended, since it is what makes the allocator's `alloc` specifiable.

### Address placement (`codex/fix-address-placement`)

* Placement chooses an address once, at allocation (`Mem.place`, `placeOk`), and never changes
  it. So `known b A` and `KMono` are unchanged by the fix.
* A dead block's address may later be reused by a live block. `known b A` says nothing about
  uniqueness, so `ptrFromAddr` (which may return either block) and `ptrEqAddr` comparisons of a
  dangling pointer stay unconstrained. This is sound and matches the native behaviour.
* `placeOk`/`addrFree` keep live blocks pairwise disjoint (`Mem.LiveDisjoint`, in the sense of
  `Block.clearOf`, so a block of size 0 constrains nothing). `FSeq := Seq ∧ ShapesWF ∧
  LiveDisjoint` (stage 3, done). `Holds.apart` turns ownership of bytes in each of two blocks
  into the order of their owned ranges (below), and the rule
  `FTriple.apart : FTriple (⟪disjoint⟫ ⋆ P) c Q → FTriple P c Q` (side condition shaped as
  `know_intro`'s) adds that fact to a precondition. This replaces per-client placement premises
  (the generated `@memcpy` overlap checks, the arena's foreign-slice comparison O-F).
* `Tame` includes `LDMono` (the step keeps `LiveDisjoint`). For the primitives:
  * `alloc` and `mmap` push a block at `Mem.newAddr`, which is clear of every live block
    (`Mem.newAddr_addrFree`: `placeOk` checks it, and the fallback `Mem.top` is past every block);
  * stores, atomics, `free`, `munmap` and an `mremap` shrink keep each block's address and do not
    grow it (`LDMono.set`);
  * an `mremap` growth in place grows only into a range that `Mem.mappingRoom` checked
    (`LDMono.grow`; the mapping is live from `lo ≤ size`, which `mremap`'s length check gives);
  * a moving `mremap` ends the old block and pushes the new one at `Mem.newAddr`
    (`LDMono.set_dead_push`).

## Error outcomes (maintainer decision 2026-12-20)

`FTriple` admits only `.stackOverflow` as an error, `FTotalTriple` none, and every `FLogic` implies
`FTriple` (`FLogic.toPartial`). A claim that a program *does* throw (illegal behaviour, a safety
panic) is the judgment `FErrTriple E P c Q` (`ZigLean/Sep/Core/ErrTriple.lean`): **total
correctness with an error postcondition**. From every `Mem.FSeq` memory that holds `P` with a
frame, `c` terminates; a return of `v` holds `Q v` with the frame kept; an error `e` meets
`E e`. `E` is a predicate on the error alone: `MemM` (`StateT Mem (ExceptT Error Option)`) drops
the memory at a throw, so there is nothing about the memory to state.

* **Error claim.** `FErrTriple (· = e) P c (fun _ => ⟪False⟫)`: `c` throws `e`, never returns,
  never hangs, and throws nothing else (`.stackOverflow` included). The run from one memory that
  holds `P` is `throw e` (`FErrTriple.run_err`); from the memory at program start
  (`FErrTriple.run_init`, and `Witness.FAdmit.At.init_cbytesAt` for a `const` global's
  knowledge there); a pure `Result` with an error claim is the equation `x = throw e`
  (`FErrTriple.result_throw`, as `FTotalTriple.result_spec` for values).
* **No triple gets weaker.** `FTriple`, `FTotalTriple` and `FLogic` are unchanged.
  `FErrTriple (fun _ => False) P c Q` is exactly `FTotalTriple P c Q` (`FErrTriple.ofTotal`,
  `FErrTriple.toTotal`), and the error predicate is part of every statement, so a client cannot
  read "may throw `E`" as "throws nothing". `FErrTriple` is not an `FLogic`: its triples do not
  imply `FTriple`, and the refutations that quantify over every `FLogic`
  (`tests/roadmap/sep-full/AllocNeg.lean`) keep their meaning.
* **Rules.** The structural rules (`conseq`, `errs`, `frame`, `bind`, `ex`, `lift`, `eupd`,
  `eupd_post`, `congr`), every total rule (`ofTotal`), an error `E` allows (`throw`), and the
  commands that throw: a store into a `const` global (`store_cpts`, `store_cbytesAt`, from
  `Mem.accessW`: `.illegal` in bounds or not), bits that are no packed value
  (`packedOfBits_invalid`), a failing index check (`checkIndex_oob`). `fsym` walks the judgment
  (proof-automation.md §Error outcomes).
* **Users.** Layout's `writeTable_illegal_spec`, `ctlSum_illegal_spec`, `applyOp_oob_spec`
  (`Proofs/Layout/{Mem,Proofs}.lean`, per case in `{Mem,Proofs}Cases.lean`); regressions
  `tests/roadmap/sep-auto/SepAuto/Errors.lean`.

Alternatives rejected on PR #1276: an error parameter on the existing judgments and `FLogic` (a
second migration of every proof that unfolds `FTriple`, and an `FLogic` whose triples may throw
would weaken every contract quantified over `FLogic`); outcomes reified in the program
(`attempt c : MemM (Except Error α)` with an `FTotalTriple`), which is not compositional: at a
throw the memory is lost, so `attempt (store p 1 >>= fun _ => throw e)` ends in the start memory
while its decomposition ends in the stored one.

## Block extents (alloc M2 O-G)

Status: design approved by the coordinator (2026-10-11), phases below. Phase 2 (the model and the
Full layer) is in the code, and the FixedBufferAllocator, the page allocator (Linux and macOS)
and the arena's `free`/`resize`/`remap` (stock Linux and macOS, patched) are re-proved against the
stronger `FAllocSpec`; the arena's `alloc` and `reset` follow, see the table. It replaces "frame cells carry their block's size".

**As implemented (phase 2).**

* Extents live in the ghost state (`Ghost.extent : BlockId → ECell`, `Res.lean`): per block,
  authority claims `auth (S, K)` (exclusive, exact) and nonnegative fractional shares at lower
  bounds `sh k` (`Frac`). `Ghost.Ok` requires at most one authority claim and at most the whole
  fraction; `Holds.ghost : GOk m r.gh rF.gh` adds `ExtTrue m`: an authority claim names a live
  block of that size and kind, a share at `k` a live block of at least `k` bytes, both with a live
  byte (`mappedLo < size`). `bext b S K` is the authority holding the whole fraction (`bauth b S K
  1`); `bshare b q k` is a share. Shrinking or ending a block needs `bext` (so the frame holds no
  share); growth keeps every share true.
* `FMatch` compares `Cell.norm` (size `0`, `.mapped lo` as `.mapped 0`). In-bounds facts come from
  ownership: `Holds.block` (an owned byte `x` gives a live block of more than `x` bytes, with
  `mappedLo ≤ x`). Rules that need exact cells read them off `Res.fix m` (`FTriple.of_fix`,
  `Holds.fix`, `Holds.congrF`).
* `Holds.apart` / `FTriple.apart`: owned bytes `x`, `y` of `b` and `x'`, `y'` of `b'` give
  `A + x < A' + y' ∨ A' + x' < A + y` (no cell sizes; the first and last owned bytes give the
  owned ranges). A block occupies only its live bytes (`Block.clearOf` from `mappedLo` on), so a
  block may lie below an OS mapping's first live offset (a thread's stack, MM-19); the earlier
  form `A + x < A' ∨ A' + x' < A` (byte before the other block's start) is false there
  (`tests/roadmap/stack-region/ThreadStack.lean`, `old_apart_false`).
* **The bridge** was one theorem, `FTriple.ofTriple` (`FTotalTriple.ofTotal`), lifting a legacy
  triple of a size-free or pinned precondition. It is deleted with its helpers (`upPost`, `Keeps`,
  `ofTriple_up`, `forgetExt`): its last users, the OS mapping rules of a whole mapping, are proved
  on `Holds` (`Holds.push`, `Holds.free`). `SizeFree` and `upE` stay for the strength log only.
* **Extent updates** (`ZigLean/Sep/Core/Extent.lean`): `EUpd P P'` is a frame-preserving update
  in a memory (it may change extent claims, unlike `Upd`); `FTriple.eupd`/`eupd_post` (and the
  `FTotalTriple`, `CTriple` versions), `EUpd.frame`. Rules: `EUpd.lend` (`bauth b S K (q₁+q₂)` to
  `bauth b S K q₁ ⋆ bshare b q₂ k`, `k ≤ S`), `EUpd.unlend` (back, from any bound),
  `bshare_split` (split/join at one bound), `EUpd.join` (two shares to one at the higher bound:
  the share there certifies it, so an allocator takes a grant's lower-bound share back into its
  own), `EUpd.weaken`; facts `Holds.bshare`, `Holds.bauth`. All are instances of `EUpd.ext1`
  (`ECell.Step`).
* **`FAllocSpec` carries the extent share** (stronger contract): `granted p k bs` is
  `∃ A S K q, up (regionIn …) ⋆ (I.tok p n k A S K q ⋆ pshare p q (p.off + n))`, so a client
  holding a grant knows that the block has at least `p.off + n` bytes, and `free`/`resize`/`remap`
  get the share back. The token sees the fraction `q`: an allocator that must collect its whole
  extent (`munmap`) knows that `free` returns exactly what it lent. `AllocInv.toFull` and the
  `up_granted` family are gone (a legacy `granted` has no share).
* **Native rules for generated code** (`ZigLean/Sep/Mem/Ops.lean`): `ptrAddr`, `checkAlign`,
  `ptrEqAddr` and `ptrProject` as total full-state rules that read the memory through providers
  (`AddrOf`: knowledge or an owned cell; `Reaches`: an owned byte or an extent share), and the
  lifted `load`/`store` of `pts`. The FixedBufferAllocator is proved with them
  (`FBA.fallocSpec`): its invariant holds a share of the buffer block's extent at the buffer's
  end instead of a pin byte; a grant gets half of it, lent against a receipt of its reset ledger
  (`ledger_issue`), and `free`/`resize` give it back (`ledger_return`, `ledger_shrink`,
  `ledger_regrow`).
* **Pinned allocators** (`ZigLean/Sep/Full/Pinned.lean`, removed with byte-range claims): a
  route that turned legacy total triples of an allocator whose token pins its grant's block into
  `FAllocSpec` fields. A legacy grant has no claim, so the route cannot build a grant
  (§Byte-range claims); the page allocator is proved natively by `fsym` (`PageSpec.lean`).
  The rest of the module (`CTriple.step_bext`, legacy steps on a pinned block, unused) is gone
  too; its helper `EUpd.drop` (now `Core/Extent.lean`) stays.
* **Epoch-tagged shares** (step 3b, §Epoch-tagged shares below). `ECell` also holds tagged
  shares `tsh γ e k` and receipts `rc γ e k`. Validity and truth read the ledgers
  (3b: `Ghost.ep g γ e`, since 3c `Ghost.ls g γ e p`: ledger `γ` is at epoch `e`): in 3b, `ECell.TagOk` bounded the counted fraction
  `ECell.wsum` (the untagged fraction plus, per tag, `tagWt`: the larger of tagged shares and
  receipts while the epoch is current, the receipts once it is past, nothing otherwise) by `1`,
  and forbids tags of a future epoch; `ECell.Req` is a live claim (an untagged share, a tagged
  share of a current epoch, a receipt of a current or past epoch), and only live claims must be
  true (`ECell.TrueIn`, `ExtTrue m g` over the whole ghost state). `Ghost.Fin` bounds the ledger
  names that tags use, so `Upd.alloc` takes a name no tag uses. `Upd` keeps the extent claims
  and every true claim true (`Ghost.valid_led_change`); `Upd.bump` turns the old epoch's tagged
  shares dormant and keeps its receipts live. `full_excl`: the full extent leaves the frame only
  dormant claims on the block (`ECell.Dormant`), which is what the bridge and every shrink need.
  Updates of one block's claims are `ECell.StepE` (under every ledger status that contains the
  resource's ledgers, `EUpd.ext1L`); the untagged rules are `ECell.Step`. New rules:
  `EUpd.lendT`, `EUpd.returnT`, `EUpd.revoke` (with the parent tag of §Nested tags below).
  `FAllocInv.tag` (default `none`) tags `granted`'s share (`pshare … I.tag`); the
  FixedBufferAllocator and the page allocator keep `none` and are unchanged.
* **Nested tags** (step 3c, §Nested tags below): a ledger records a parent tag (`gauthP γ e M p`;
  `gauth γ e M` is the ledger without parent). Validity and truth read the ledger statuses
  (`Ghost.ls g γ e p`): a tag is active (`Act`) while its ledger is at its epoch under an active
  parent, future (`Fut`) when its ledger is at an earlier epoch or its parent is future. The
  3b counting (`ECell.wsum`, `tagWt`) became the balanced tree of worlds (`ECell.BalAt`, `Bal`,
  `mass`, `cwt`); `Ghost.valid_led_change` is the one lemma behind `Upd.alloc p` and `Upd.bump`.
  `bshare_split`, `EUpd.join`, `EUpd.weaken` hold for every tag (`ECell.StepT`, `EUpd.ext1T`);
  `Holds.bshare` takes the tag's activity in the resource (automatic for an untagged share;
  `Holds.bshareT` is gone). Regression: `tests/roadmap/sep-full/NestedTags.lean`.
* **Allocators with tagged grants** (step 4, the arena's `free`/`resize`/`remap`, coordinator
  decisions 2026-10-11):
  * A ledger's grant records the lent fraction (`GRegion := Ptr × Nat × Frac`): the arena's token
    is `gfrag γ e i (p, n, q)`, so `free` and `resize` return the share against exactly the
    receipt the arena keeps for grant `i` (one per grant id, `LedgerRcpts`; returned shares go to a
    pool until the node goes back to the child).
  * `FAllocInv.act`: an allocator's `own` witnesses that the tag of its grants' shares is active
    (`Act`). It is a field with the default proof `Act.root`, so every untagged invariant (the
    FixedBufferAllocator, the page allocator) has it unchanged; the arena proves it
    from its ledger (`act_gauthP`, parent `CI.tag`) and its child's `act`. An allocator that holds
    a child's grants reads their bounds with it (`FAllocInv.act_within`, `Holds.pshareW`), with
    no hypothesis on the child.
  * General pieces in the library: `Within X P`, closed by `fsym_entail` (find a part of a
    separating conjunction; `Holds.bshareW`, `Owns.within` in the arena), `EUpd.ex`/`exAll`/
    `lift`/`withFact`, `EUpd.pweaken` (a grant share's bound), `pshare_iff`, `EUpd.relabel` (a
    region's cells with another size label and a kind of the same normal form: labels carry no
    information), `Mem.LiveDisjoint.addr_ne` (two live blocks share no byte address, if one of them is no read-only global), `Junk` (one
    definition for every allocator), `sepN` (an indexed separating conjunction).
* **Native OS mapping rules** (step 5, `ZigLean/Sep/Os/Mmap.lean`): one general step
  `Holds.reblock` (a block's extent changes under its `bext`; the resource gives up exactly the
  bytes that stop being live and gets those that become live; frame bytes keep their normalized
  cells), `Holds.trim`, and the rules `FTotalTriple.munmapTail'`, `munmapPrefix'` (the live start
  moves: a kind of the same normal form), `mremapShrink'` (each from `bext` and the released bytes
  only) and `mremapGrow'` (growth in place without `MAYMOVE`, `LDMono.grow` from
  `Mem.mappingRoom`; the new bytes go to the caller). Growth needs only the authority with any
  fraction (`Holds.grow`: every share stays true when a block only grows), so an allocator whose
  grants hold shares of a block (the page allocator's token keeps `bauth (1 - q)`) grows it in
  place without collecting them. A whole mapping (`mmap`, a whole `munmap`, a
  growth that may move) needs every byte and uses the block steps `Holds.push` and `Holds.free`
  (`Mem/Block`); no mapping rule lifts a legacy triple.
* Blocks (`Mem/Block`): `FTriple.alloc'` returns the new block's `bext`; `FTriple.free'` takes it.
* Removed: `FAllocSpec.ofTotal`, `FLogic.legacy`, `LegacyTokens`, `FAllocSpec.toLegacy` and
  the wrapper contracts built on them (the earlier `ZigLean/Sep/Alloc/Wrappers.lean`; the module of
  that name now states the wrappers' contracts on their generated code over `FAllocSpec`). They
  read every legacy assertion as `up P`, which is unsound here
  (`tests/roadmap/sep-full/BlockExtentsCX.lean`, `no_cell_size`).

### The problem (O-G)

A cell records its block's address, size and kind (`Cell`, `Mem.heap`), and `Holds` matches
the frame's cells exactly. So every change of a block's size or of a mapping's live start
(`mremap` growth or shrink in place, `munmap` of a page prefix or tail, a heap or fixed-buffer
remap in place) changes the cells of every owner of a byte of that block. An owner of a part of
a block can then not resize the block without the other parts, although the change touches no
byte they own.

The translated `ArenaAllocator` shows that this is not only a proof gap. Its `alloc` grows its
first node in place through the child (`child_allocator.rawResize(node, …)`) while clients hold
grants inside that node:

* `FAllocSpec.resize` needs `I.own ⋆ I.granted p k bs`, the region's bytes included, and the
  arena does not own its clients' bytes. So no proof from the child's `FAllocSpec` exists.
* With `page_allocator` as the child, the step is a real violation of the arena's
  `FAllocSpec.alloc`. Take a client that holds an 8-byte grant in the first node and calls
  `alloc(5000)`. `PageAllocator.resize` grows the mapping in place (`mremap` without
  `MAYMOVE`, `Mem.mremapGrown`). The client's cells, part of the frame, record the old size, so
  no `Holds m' r' rF` exists. This holds for every arena invariant. Natively nothing is wrong: an
  object's bytes do not depend on the size of the mapping around them.

Weakening "≤" (a frame cell's size at most the block's) works for growth but not for a shrink
that releases only the tail: the prefix's cells would record more than the new size. That is
why the size leaves the cells.

### The design: size-free cells and extent resources (RustBelt/Iris split)

1. **Cells carry no block size and no mapping start.** `FMatch` compares cells after
   normalizing them (`Cell.norm`: size `0`, `.mapped lo` as `.mapped 0`). A cell still records
   the byte, the block's address (which never changes) and the kind's constructor, which never
   changes (`constGlobal` rules out writes). Owning a cell still gives what an access needs: the
   cell is in `Mem.heap`, so the block is live, the offset is below the size and at or above
   `lo` (`Mem.access`, `Mem.inBounds` up to one past the owned bytes).
2. **`bext b S K`: the exclusive extent of a live block.** This is a new component
   `ext : BlockId → Option (Nat × BlockKind)` of `Res`, disjoint between `r` and `rF`, and exact
   in `Holds`: `m.blocks[b]` is live with size `S` and kind `K` (`lo` included). Only its owner
   changes a block's size, start or liveness. Like a byte, it splits and joins by
   disjointness.
3. **`bsize b S`: persistent size knowledge** for blocks whose size never changes (`stack`,
   `global`, `constGlobal`). It joins `know`: it is duplicable and stays true in every later
   memory. The audit found that `.heap` blocks (`remapByteBuffer`, `Mem.afterByteRemap`) and
   `.owned` blocks (`ownedRemapBytes`) also resized, so for them, as for `.mapped`, only `bext`
   pins the size (both resizes are deleted with their hand-written models; `bsize` stays as it
   is).
4. **What needs what.**
   * Load, store and atomic ops: the bytes. Unchanged.
   * `ptrProject` within or one past the owned bytes: the bytes. A pointer up to a bound that
     the caller does not own bytes to, such as the arena's `buf + end_index` when clients hold
     the end of the node, needs `bext` or `bsize`.
   * `free`, `munmap` of the whole block, and `mremap` that moves: `bext` (or `bsize` for
     non-resizable kinds) plus every byte of the block.
   * Shrink in place and `munmap` of a tail or prefix: `bext` plus the released bytes only.
   * Growth in place: `bext` and no existing bytes. The new bytes go to the caller.
   * `Holds.apart`: owned bytes of two live blocks lie at disjoint addresses. Disjointness of
     whole blocks needs both extents; the arena's O-F needs only the owned bytes and one past.
5. **Frame preservation** (the soundness obligation, per primitive): a step changes a block's
   size, start or liveness only with its `bext` (or `bsize` plus all its bytes) in the
   precondition. Frame cells keep their normalized cells: a released byte is the caller's, and a
   grown byte is new. Frame extents are untouched. Frame knowledge stays true (`bsize` only for
   kinds that never resize). Every rule that reads a size reads it from `bext`, from `bsize` or
   from an owned cell, never from a frame cell.

### `FAllocSpec` refined (a stronger contract)

**As implemented (step 7a; coordinator decision 2026-10-11).** One `resize` field, both
directions (`ZigLean/Sep/Alloc/AllocSpec.lean`): the precondition is `I.own ⋆ (I.held p len k A S
K q q' ⋆ I.relBytes p A S K n len tl)`, where `I.held` is the token and a part `q'` of the grant's
extent share at the grant's end, and `I.relBytes` the bytes `tl` that a shrink releases (`[n, len)`,
with their claim, §Byte-range claims; nothing for a growth). The client keeps the bytes it keeps. On success (`rresizePost`) the token
is at `n` (same address; size and kind labels within the kind's normal form), the share at the
new end, and a growth hands over the new bytes `[len, n)` (`newBytes`); on failure the
precondition comes back.

* **A growth takes any part of the share** (`q' ≤ q`): every other part stays true when the block
  only grows (`Holds.grow`), so an arena that lent most of its node's share to its clients grows
  the node with the part it kept (O-G).
* **A shrink takes the whole share** (`q' = q`), for the same reason as `munmap` needs `bext`: an
  allocator may shrink the block itself (the page allocator's tail `munmap`), and a share held
  elsewhere would then claim the old end. Kernel-checked regression
  (`tests/roadmap/sep-full/ShrinkCX.lean`): a mapping of two pages, the tail page's bytes and half
  the authority in the resource, the first page and a share of the other half at bound `8192` in
  the frame (`EUpd.lend`); the tail `munmap` succeeds and leaves `4096` bytes, so no resource holds
  next to that frame (`frame_breaks`), and no `FTriple` from half the authority exists, whatever the
  postcondition (`no_partial_shrink`). With the whole extent the rule holds
  (`FTotalTriple.munmapTail'`).
* `FAllocSpec.resize_granted`: the old whole-region contract is a corollary (the client splits off
  the released bytes, relabels the kept ones to the new token's labels, `EUpd.relabel`, and joins
  the new bytes); `FLogic.eupdPost` (an `EUpd` of the postcondition) is a field of the logic for it.
* `remap` keeps the whole region (it may move).
* **Receipts of a grant whose holder gives back only a part** (the arena as a child, step 7a):
  general rules in `Extent.lean`. `EUpd.rweaken` lowers a receipt's bound (it claims less and
  gives back a share at the lower bound; any ledger status), `EUpd.rjoin` joins two receipts of
  one tag at the lower bound (`rweaken`, `brcpt_split`), and `EUpd.returnTw` gives a tagged share
  back against a receipt at any bound (the share is weakened to it first). So an allocator keeps
  one receipt per grant at some bound: a growth by a part `q'` splits the receipt, re-lends `q'`
  at the new end and joins the two again. A grant's bound lives in its tagged share, not in the
  receipt; the allocator's own share of the block (an arena's `qh`, at the node's end) restores
  the bound when the pieces join (`EUpd.join` takes the higher bound).
* **The token remembers the cells' labels.** A growth hands out new bytes with the labels `A`, `K`
  that the client names, and the client gives no byte to read them from, so a token must pin them:
  the FixedBufferAllocator's and the page allocator's tokens do (pure facts; the mapping's
  authority), and an arena's ledger records them (`GRegion` carries `A`, `K`; the arena's
  invariant ties every grant to a node of its block with those labels).
* **Instances.** The arena's `resize` (stock x86_64-linux and aarch64-macos, patched) meets the
  refined field (`tests/roadmap/alloc-arena`, `AllocArena/Core.lean`); `remap` uses the
  whole-region form (`FAllocInv.resize_granted_of`, a per-triple corollary). The
  FixedBufferAllocator and the page allocator are re-proved natively on `codex/sep-auto` (`fsym`).

The design below is the original plan.


`resize` and `remap` keep their postconditions. `resize`'s precondition becomes `I.own ⋆
I.tok p bs.size k A S K` plus `up (regionIn (p.add n) …)` of the released bytes `[n, len)` when
`n ≤ len`, and nothing of the region when it grows. Zig's `resize` is in place and keeps the
contents, so the bytes a caller keeps are its own throughout. `remap` may move, so its
precondition keeps the whole region (the in-place branch is not split off; the code decides
inside). The old `resize` field follows as a corollary (frame the kept bytes). Tokens that pin
an extent carry `bext` (page allocator: the mapping's `bext`, replacing the tail-ownership pin
of O2) or `bsize` (fixed buffer in a global: the buffer's `bsize`, replacing the pin byte).

### The bridge from the legacy layer

There is none any more. With block extents, `FTriple.ofTriple` and `FTotalTriple.ofTotal`
lifted a legacy triple of a size-free precondition (`SizeFree P`: invariant under changing the
sizes and `lo`s of the cells) or of a pinned one (`up P ⋆ bext …`, for example the
`mapping` of the deleted legacy `Sep/Mmap.lean`). Their last users were the OS mapping rules of a whole mapping; those are proved on
`Holds` now (`Os/Mmap.lean`), and the bridge is deleted. The legacy layer is migrated client by
client and deleted (`docs/proof-framework.md`).

### Epoch-tagged shares (step 3b, coordinator decision 2026-10-11)

An arena's `reset` bumps its ledger's epoch (§Ghost state) and takes its nodes back; with
`.free_all` it frees them to its child, which needs the node's whole share back. But the clients
of the old epoch still hold shares lent off the node's share, and a stale share cannot come back.
So a share can carry an epoch tag, `bshare b q k (tag : Option (LedgerId × Epoch))` (step 3b; step 3c,
§Nested tags, makes the tags a tree):

* **Untagged shares** behave exactly as before. `FAllocInv.tag` (default `none`) is the tag of
  the shares in `granted`; the FixedBufferAllocator and the page allocator keep `none`, so their
  statements and their clients are unchanged. An arena's invariant family `I e` uses
  `some (γ, e)`.
* **A tagged share `(γ, e)` counts and is true only while ledger `γ` is at epoch `e`** (its
  authority `gauth γ e _` exists) and its parent tag is active (§Nested tags): validity and truth
  read the ledgers. Its fraction is booked
  twice: the client's tagged share and the lender's **receipt** (`EUpd.lendT`: an untagged share
  becomes a tagged share and a receipt of the same fraction). Per tag, validity counts
  `max(tagged, receipts)` while the epoch is current, the receipts once it is stale, and nothing
  while the ledger has no authority. A tagged share given back during its epoch cancels its
  receipt (`EUpd.returnT`). After `Upd.bump`, the receipts of the old epoch turn back into
  shares tagged with the ledger's parent, untagged for a root ledger (`EUpd.revoke`): the ledger authority revokes every share of a past epoch at
  once, whatever the clients kept (the cancellable-invariant pattern). Every rule is general (the
  ghost library), none is arena-specific.
* `bext` (the whole fraction) still leaves the frame no counted claim, so shrinking and freeing
  keep every frame true; claims of a tag whose ledger has no authority, or of a future epoch, are
  dormant.
* `Ghost.Fin` also bounds the tags' ledger names, so `Upd.alloc` picks a name no tag uses.

### Nested tags (step 3c, coordinator decisions 2026-10-11)

An arena whose child is an arena gets node shares that are already tagged by the outer arena's
ledger; the shares it lends must die with either epoch. One mechanism covers both levels, a tree
of tags:

* **The parent link lives in the ledger authority** (`GCell.auth` is keyed by `(e, M, p)`;
  `gauthP γ e M p`; `gauth γ e M := gauthP γ e M none` keeps every existing user). `Upd.alloc p`
  creates a ledger with parent `p` at a name no frame uses, no tag uses and no ledger names as its
  parent (`Ghost.Fin` bounds parent names too); `Upd.bump` keeps the parent.
* **Active is recursive** over the parent chain (`Act`, an inductive predicate: a cycle is never
  active). **Future** (`Fut`) is recursive too: a tag whose ledger is at an earlier epoch, or whose
  ledger's parent is future. No future tag has a claim (`ECell.FutZ`), so a bump that makes a tag
  current activates an empty subtree.
* **Lending always records its source**: the source of a lend under ledger `γ` is `γ`'s parent
  tag (`none`: an untagged share). `EUpd.lendT`: `gauthP γ e M p ⋆ bshare b q k p` to `gauthP γ e
  M p ⋆ (bshare b q k' (some (γ, e)) ⋆ brcpt b q k γ e)`; `EUpd.returnT` cancels back to the
  `p`-tagged share; `EUpd.revoke` (`e < e'`) turns a stale receipt into a `p`-tagged share. The
  3b rules are the case `p = none`. The source is not a separate field of the receipt: a lend from
  a tag that is not on the chain of `(γ, e)` would let the lent share outlive its source, so the
  source must be the parent, which the ledger already fixes.
* **Accounting** (`ECell.BalAt`): the shares tagged `w` form the world `w` (`tg c w`; the root is
  `none`), a receipt of `(γ, e)` lies in the world of `γ`'s parent. A child's weight in its parent's
  world (`cwt`) is the larger of its receipts and its own world's budget `β γ e` while it is
  current, its receipts once it is past. `Bal`: some budgets make the root's fraction at most `1`
  and every active world's fraction at most its budget, below every bound. So a child's weight
  counts inside its source's budget and the root sums the whole tree. The form is downward closed
  (dropping claims or ledgers keeps the same budgets valid), and `bext` still leaves the frame only
  dormant claims (`ECell.dormant_of_auth1`, by induction on `Act`: every active world of the frame
  weighs nothing).
* **One lemma for every status change** (`Ghost.valid_led_change`): a change of the ledgers keeps
  validity and truth when the tags it makes active or future lie in a claim-free set `Z` closed
  under children, and every other child keeps a status as live as before. `Upd.bump` uses the
  future tags as `Z` (a bump turns the old epoch and its whole subtree dormant at once);
  `Upd.alloc` adds the new name.
* **A tagged share's bound needs its tag's activity** (`Holds.bshare`, argument `Act r.gh.ls t`):
  the ledgers of the whole chain must be in the resource. An arena owns its child allocator
  (`CI.own`), so an arena over an arena holds the outer ledger's authority; the arena proof
  (step 4) needs `CI.own` to witness `Act CI.tag` (trivial for `none`): `FAllocInv.act`.
* FBA and the page allocator (tag `none`) keep their statements; their checks pass unchanged.
* Regression `tests/roadmap/sep-full/NestedTags.lean`: `nested_reset` goes from `bext` through
  an outer grant, an inner ledger under it and an inner grant, to `bext` again after the outer
  reset, with the inner ledger, share and receipt still held; `inner_dead`: the inner tag is
  inactive in every memory that holds the result.

### Phases (one commit and one agent phase each, estimated)

| | phase | content | estimate |
|---|---|---|---|
| 1 | design | this section | done |
| 2 | model | `Res.ext`, `bsize` in `know`, normalized `FMatch`, `Holds`; re-prove `Res`, `Triple`, `Atomic`, `AtomicPtr`, `AtomicRules`, `Disjoint`, `Ghost`, `Seq`, `Tame`, `Toy`, `Conc`, `Dispatch`; the two bridges | 1–2 phases |
| 3 | OS rules | native full-state `munmap` prefix/tail, `mremap` grow in place (`bext` only) and shrink (`bext` + tail); `mmap`, whole `munmap` and move through the pinned bridge | done |
| 4 | spec | refined `FAllocSpec.resize`, old form as a corollary, `toLegacy` and wrappers adjusted | ½ phase |
| 5 | re-proofs | FBA (`resize` from the token; `bsize` of the buffer; no pin byte), `PageSpec` linux+macOS (token = `bext` + tail), arena `free`/`resize`/`remap` (O-F from the slice's bytes and the node's extent share) | done |
| 6 | arena `alloc` | patched arena for every `CAllocSpec` child (dispatch through `CVTable.dispatch` + `vtR`; `fits` per O-C); page child instance; O-G regression (`8`-byte grant, then `alloc(5000)`) | 2–3 phases |
| 7 | the rest | `reset` (stock and patched); the `Unroll` fix-group cut and `not_fallocSpec_arena` done | 1 phase |

The general atomic rules the arena's `alloc` needs are done independently
(`AtomicRules.lean`: `atomicXchgPtrW`, `cmpxchgWeakPtrW`, `atomicLoadUnorderedW`/`AsW`) and carry
over to phase 2 unchanged in statement.

### Const globals (persistent knowledge, 2026-10-12)

A `const` global (a vtable, a string literal, any `const` data) is read-only static storage. Before
this change the only way to read one was to own its bytes (`up (ptsR …)`), exclusively, so a
second user of the same global could not be framed in: two allocators with the same vtable (an
arena's child, the `std.mem.Allocator` clients M01–M04) could not both hold it (kernel-checked:
`ConstKnow.vtOwn_twice`).

* **Model fact.** A write to a `.constGlobal` block throws `.illegal` (`Mem.accessW`: stores,
  atomic stores, RMW, `cmpxchg`); every other step that changes a block is reached only after a
  kind check (`munmap`/`mremap`: `.mapped`; an atomic write's message: its `accessW`; each primitive's `KMono` proof checks it) except
  `Zig.free`, which ended any live block at offset 0. **Model correction**: `Zig.free` of a `const`
  global throws `.illegal` (native code cannot free static storage; no generated `free` reaches
  one: it frees stack slots, and `rawFree`/`ownedFree` check the kind first). The free
  lemmas got the side condition (`free_run_core`, `free_run`,
  `free_whole`, `FTriple.free'`: `K ≠ .constGlobal`, by `decide` for a concrete kind;
  `free_noErr`: `blk.kind ≠ .constGlobal`). So a live `const` global keeps its bytes, address and
  life in every later memory.
* **Knowledge.** `Know` is a set of facts `KFact`: `.addr b A` (as before, `known b A`),
  `.cbyte b o c`, true in `m` when block `b` is a live `const` global whose byte `o` is `c`
  (`Mem.kn`), `.dead b` (`dead b`, §Why knowledge, and not owning the dead block), `.kind b K`
  (`knownKind b K`, ibid.) and `.errno b t` (`errnoAt p t`, ibid.). `KMono` keeps all five:
  `KMono.set` takes `blk.kind ≠ .constGlobal`, which each primitive gets from the model's guards
  above, that the new block is not live if the old one was dead, that an `errno` cell stays one
  (`Block.ErrnoCell`), and that the kinds have one normal form (`rfl` but where a mapping's base
  changes).
* **Assertions** (`ZigLean/Sep/Core/Const.lean`): `cbytesAt p A bs` (the live `const` global at
  `p`, block address `A`, holds `bs`) and the typed `cpts p a v` (`ptsR` as knowledge). Both are
  `Persistent` (no bytes, no ghost state): `Persistent.dup` (`P ⊢ P ⋆ P`), `Persistent.drop`
  (forgotten by an update), `Persistent.absorb`, `cbytesAt_part`.
* **Introduction**, once: from owned `const` bytes (`cbytesAt_intro`: the owner keeps the bytes
  and hands out the knowledge), or from the memory itself (`Holds.addKnow`; the initial memory's
  `const` globals: `Mem.ofGlobals_kn`).
* **Reading**: the provider `ConstAt` and `FTotalTriple.load_const`; for `fsym`,
  `FTotalTriple.cload` (`@[fsym]`) and `AddrOf.cbytesAt`, `Reaches.cbytesAt`, `Reaches.cpts`
  (`@[fsym_provider]`). A read of a `const` global records nothing (MM-20), so the load leaves
  the memory unchanged and the rules are thread rules (`FTTotalTriple.load_const`, `cload`,
  `cfield_loadAt`, `cfield_load`; the sequential rules are their `toFTotalTriple`).
* **Vtables** (`ZigLean/Sep/Iface/Dispatch.lean`): `vtR vtp fns` is now the persistent sep-list of
  `cpts` entries (`vtR_dup`, `vtR_drop`, `vtR_load`, `vtR_project`, `vtR_intro` from the global's
  owned bytes). The owned form, for a vtable in any block (built at run time), is the old
  predicate renamed `vtOwn` (an `Assn`, used under `up`) with the old rules (`vtOwn_load`,
  `vtOwn_project`), same statements. Regression:
  `tests/roadmap/sep-full/ConstKnow.lean` (two handles whose invariants each hold the vtable, a
  store to and a free of a `const` global are `.illegal`).

### Zero-size accesses (C08, 2026-12-17)

A load or store of a zero-size value (`void`, an empty struct, the result of a `void` future)
owns no byte, but the model checks it like every access: `Mem.access q 0 al` (`Mem.accessW` for a
store) throws `.illegal` unless the block is live, `0 ≤ off ≤ size`, `A + off` is `al`-aligned,
`mappedLo ≤ off`, and, for a store, the block is not a `const` global. Natively such an access
touches no memory and cannot fault, so the model is stricter than native code here: a fail-closed
over-approximation (a program whose zero-size access the model rejects is rejected, never
mis-modelled). The rules `FTotalTriple.load_zeroSize` and `store_zeroSize` (`ZigLean/Sep/Mem/Ops.lean`,
`@[fsym]`) take liveness, size and kind from the block's extent authority `bauth b S K q` (any
fraction `q`) and the address from `known b A`, and each other conjunct of the check from a
hypothesis. A share (`bshare`) is not enough: it fixes neither the kind nor the first live offset.
Engine ledger row `zero-size-access`; regression `tests/roadmap/sep-auto/SepAuto/ZeroSize.lean`
(`fsym` walks a `Unit` store and load, and the model throws `.illegal` past the block's end and
in a dead block).

### Byte-range claims (decision O1, 2026-10-12)

**The problem.** An extent share says that a block is live and long enough, not who may use which
bytes. An allocator that holds several grants of one child allocator in one block (an arena's
nodes from a fixed-buffer child) cannot learn that they are disjoint: their bytes are with the
clients, and the child's specification relates no new grant to the outstanding ones
([alloc-arena.md](alloc-arena.md) O1).

**The design.** `Ghost` has a third component, `cl : BlockId → Nat → ECell`: one claim cell per
byte of every block, the same kind of cell as a block's extent claims, used at bound `0`
(`ZigLean/Sep/Core/Claims.lean`).

* `bclaim b lo hi t`: the whole fraction `1` of the cell of every byte of `[lo, hi)` in world `t`
  (`ECell.shareT t 1 0`); `bcrcpt b lo hi γ e`: the receipts (`ECell.rcpt γ e 1 0`) of a claim lent
  as one tagged `(γ, e)`; `pclaim p lo hi t` names the block through a pointer.
* Validity (`Ghost.CValid`, the third conjunct of `Ghost.Valid`) is the extent cells' validity per
  byte (`ECell.Valid`, `ECell.TagOk` under the ledgers' statuses) and a bound on the ledger names
  that carry byte claims (a new ledger has none, `Upd.alloc`). So two claims on one byte of one
  active world are invalid (`Holds.bclaim_disjoint`, `ECell.ftot_act_le`), and tagged claims are
  lent, returned and revoked exactly as tagged shares are, with the same tag tree.
* A range claim is the union of its bytes' claims: split and join are **equalities**
  (`bclaim_split`, `bcrcpt_split`), not updates.
* Truth (`ClFresh`, the third conjunct of `GOk`): no resource claims a byte of a block the memory
  has not created. Primitives keep it because blocks are never removed (`KMono.size_le`).

**Claims are born with their block.** The creator of a block claims any range of it
(`FTriple.mintClaim`: a program whose run creates block `nb v` yields `bclaim (nb v) lo hi` next
to a post without claims on that block). There is no other source. Minting from `bext` later is
unsound with the existing extent rules: validity must be closed under dropping parts
(`Ghost.Ok.mono`), so a claim cannot require the presence of anything, and every condition of the
form "a live claim excludes the full extent" is broken by `EUpd.unlend`, which re-completes `bext`
from a share without looking at claims. Claims on bytes beyond a block's size or of a freed
block are harmless: block ids are never reused and in-place growth mints nothing. Existing rules
are unchanged (`bext`, `bauth`, the extent updates, `fsym`'s rules); proofs that build ghost states
by hand add the claim component (`Ghost.CValid.congr`, `ClFresh.congr`).

**Lending.** Tagged claims are lent, returned and revoked like tagged shares, byte by byte: the
cell steps of `EUpd.lendT`, `EUpd.returnT` and `EUpd.revoke` are lemmas of their own
(`ECell.stepE_lendT`, `stepE_returnT`, `stepE_revoke`), and `GOk.cl1`/`EUpd.cl1L` lift a per-byte
cell step of one block's claim cells to an update, so `EUpd.lendC`, `EUpd.returnC` and
`EUpd.revokeC` reuse them.

**Creation rules.** `FTriple.mintClaimOpt` mints the claim of a block a run creates, for the runs
whose result names one (`nb v = some b`), with bounds that may depend on the result.
`FTriple.allocC`/`allocStackC` add `bclaim b 0 size` to `alloc`; `FTotalTriple.mmapC` adds the
claim on `[0, 2^65)` of a new mapping (past its end, so that an in-place `mremap` growth, which
mints nothing, finds the new bytes claimed, and past `lo + 2^64` for every live start `lo` that a
`munmap` of the mapping's first pages moves it to, `FTotalTriple.munmapPrefixR`), and
`FTotalTriple.mremapMoveC` passes the mapping's claim `[lo, lo + 2^64)` on: in place it stays, a
moved mapping gets a fresh one. The two mapping
rules are `fsym`'s rules for `mmap` and `mremap` growth.

**Use.** An allocator's grant carries the claim on its bytes tagged with the allocator's tag:
`FAllocInv.granted` holds `pclaim p p.off (p.off + n) I.tag` next to the grant's share, so
`FAllocSpec` gives a client exclusive claims on its grants. The FixedBufferAllocator's invariant
holds the claim on its free tail `[e, cap)` (a grant's claim is carved from it; the last grant's
free or shrink joins it back), the page allocator's token the claim on the mapping from the
grant's end on. `fsym` plans claims (`AutoClaims.lean`). An arena holds its nodes' claims (the
child's tag), so its nodes are pairwise disjoint while the child's tag is active
(`tests/roadmap/sep-full/ClaimsCX.lean`, `arena_nodes_disjoint`), lends its grants' claims tagged
with its epoch, and `reset` revokes them like their shares.

**Claims follow bytes in `resize`** (coordinator decision 2026-10-12). In the refined `resize`
(§`FAllocSpec` refined) `FAllocInv.held` is the token and the share only. The bytes a shrink
releases come with their claim (`I.relBytes`: `[n, len)`), and the new bytes of a growth come with
theirs (`I.newBytes`: `[len, n)`). The client keeps the claim on the bytes it keeps. If `held`
carried the whole claim instead, an arena could not grow a node in place while the node has
grants: the node's buffer claim is lent to the grants, so the arena holds only its receipt, and a
receipt and the parent world's claim on one byte cannot both hold (O-G, `docs/alloc-arena.md`).
**Not a weakening:** `FAllocInv.resize_whole_of` derives, from the refined triple, the form in
which `held` carries the whole claim before and after (`heldW`, `rresizePostW`). That form asks the
client for more and gives it the same claims back. `FAllocInv.resize_granted_of` (whole region)
splits and joins the claim along with the bytes.

### Read shares (maintainer decision 2026-11-06, #637)

**The problem.** Heap ownership is exclusive: a byte is in exactly one resource's `FHeap`
(`Holds.disj`), and knowledge (`Know`) is persistent, so it cannot stand for a read right that a
later writer revokes. A generic `RwLockImpl` (any number of shared holders, any protected
resource) must let several holders read the same bytes at once. The legacy `RwContract` avoided
this with one reader and one writer.

**The decision (option A).** Heap cells get fractions: a load needs a positive fraction of the
byte's cell, a store or a free needs the byte exclusively, and shared acquire hands out the
protected resource at a fraction. Rejected: an invariant-read rule (a load of bytes owned by a
protocol's rest while its state excludes writers: no `Res` change, but a reader could not pass
its access into sequential `FTriple` code such as a helper that reads a protected slice), and
disjoint per-reader pieces (no shared reads of one cell, so not the whole family).

**The share algebra** (`Res.lean` §Read shares, regressions `tests/roadmap/sep-full/ShareCX.lean`).
A share cell `SCell := FCell → Frac` holds the fraction of each possible cell value; composition
is pointwise addition, so it is total, commutative and associative with unit `SCell.zero`.
`SCell.Valid` asks for at most one value with a positive fraction, held at most whole: shares
that disagree on the cell, or that sum above `1`, do not compose. `SCell.cell` is the cell a valid
share reads; a positive part reads the sum's cell (`cell_add`); next to the whole fraction a valid
frame holds nothing (`Valid.whole`), which is the conversion between a whole share and exclusive
ownership; split and join are equalities (`of_add`).

**Integration.** The shares are a component of the ghost state (`Ghost.share`). `Holds` matches
the memory against the exclusive heaps and the cells the composed shares read (`SMatch`): the
cells and the shares are apart (`SMatch.apart`), and each shared byte's shares total exactly the
whole fraction (`SCell.Total`), so no share is lost or minted (maintainer decision (i),
2026-11-06). A resource *owns* its exclusive cells and the bytes of its shares (`Res.owned`), and
every ownership fact of the concurrency layer is over that set: thread ownership
(`Mem.Owns t r.owned`, `FOwned.owns`), the frame a step keeps (`FStepIn rF.owned`), a lock's
free resource (`LockWord.Owns … rL.owned`). A share therefore races with no exclusive access,
and the protocol's rest holds its cells as no one's share (`FOwned.rest_noShare`).

**Shared resources** (`ZigLean/Sep/Thread/Share.lean`). The share is stated once, for any heap:
`sheap H q` holds the fraction `q` of each cell of `H`, and `shared P q` is `q` of a heap the
exclusive assertion `P` holds alone. The whole share is the heap (`Holds.toShares`,
`Holds.ofShares`: the same cells, split differently), so any `P` without knowledge or ghost state
converts to its whole share and back (`EUpd.share_whole`, `EUpd.unshare_whole`). A share splits
(`shared_split`), and two positive shares join when `P`'s heaps cover one domain
(`FAssn.FixedDom`; shares of different cells of one byte do not compose, so the heaps agree).
Shared bytes `sbytesAt p A S K bs q := shared (up (bytesAt …)) q` keep a tag per cell, and the
typed share `spts p a q v` is a positive `q` of `up (pts p a v)`, so `p ↦ v` converts to
`spts p a 1 v` and back. A load reads any bytes through one precondition (`Mem.BytesRead`,
`FTotalTriple.load_of_read`), so `load_sbytesAt` and `@[fsym]` `sload` keep the share. Store and
free stay exclusive (`OwnsPtr` needs cells), so no rule changes a byte that a share reads. In a
thread a whole share is exclusive (`Res.excl`), so converting it to a cell and back needs no
ordering premise; partial shares are only read (option R below).

The race clocks for a partial share (several readers of one byte, ordered before a later
exclusive acquire by the RwLock's state word RMWs) are option R below. A recorded access to the
rest (`FOwned.recordRest`) needs that no part holds the bytes exclusively (`Res.excl`), and a
write also that no part holds a share of them; `FOwned.heap_empty` needs the parts' and the
rest's owned sets empty. Next, `RwLockImpl` hands shared holders the protected resource at a
fraction: the generic share above, `sheap H q` of the protected heap `H` (no RwLock-specific
algebra). The free lock's fraction halves at each shared acquire (`sheap_add`,
`Frac.half_add_half`), so the fractions need no bound on the readers; the native counters do
(ledger `rwlock-reader-admission-room`), and `RwLockImpl` carries that room as `hroom` premises,
as `CondImpl`/`SemImpl` carry the condition's 65535-waiter limit (maintainer decision 2026-11-06).

**The contract** (`ZigLean/Sep/Sync/RwLockImpl.lean`, B2). `RwLockImpl` states the four
uncancelable entry points of `std.Io.RwLock` for every protocol with the component
`FRw γ X Y M L C S` (`FRw.Fits`): the outer mutex `M` with the rwlock as its primitive
(`M.Fits W.prim`) and the semaphore next to its mutex `L` (`S.Fits`), `M` and `L` one pair over
the ghost value (`FLock.Pair`). Building both views for one protocol is the two-lock product
(ledger `two-lock-product`), which the contract takes as its interface. `M`'s view runs only at
the rwlock's calm places (`out`, `wi`, `rd`, out of the semaphore's code), where an implementation
calls `M` (maintainer decision 2026-11-09, #744): at the writer's `wr`, which `okM` cannot tell
apart, a release step of `M` would break `FRw.Inv.wm`, and no protocol would meet the view
(`tests/roadmap/sync-contracts/RwLockFitsCX.lean`). A reader gets
`shareRes H q` (`sheap H q`) in its part at `rd q H`; the writer gets `r` exclusively, holding
`M`. `FRw.Inv` keeps the state word's newest message at `RwState.encode` of the threads' places,
the free resource in `M`'s rest (`R` with no reader, the share `1 - Σ q` of the readers' one heap
with readers, `rnil` while it is away), and its ownership through the word's RMW chain, with a
read of a shared byte below a current reader's clock admitted. The last reader posts the whole
resource to a writer asleep at the semaphore through the semaphore's pool (`pool_posted`), so
`SemImpl` orders its reads before the writer. The writer holds `M` while it may sleep in the
semaphore's code, and a holder at `holds` is never in the futex queue, so an implementation naps
`M` around its semaphore wait: `FRw.Fits` carries `UM`'s stability over that nap and unnap
(`mnap`, `munnap`). Maintainer decision 2026-11-07 (#724): this is the nesting protocol's
obligation, consistent with the decision on #667; it is not derived from `FLock.Fits.stable`,
since a nap is no step of the outer mutex's code and meets no release premise, and every client
discharges it. The facts every
implementation walks its code with (`Fits.inRest`, `Fits.napW`/`unnapW`, `Fits.wstep`,
`Owns.step`) are in the module; no instance or client is there.

**A lock's steps are the code's place transitions** (maintainer decision 2026-11-09, seventh
RwLock obstruction, part (b), option A, #745; ledger `two-lock-product`). `FLock.Fits.stable` admits a
step of the lock's code only along the code's own transitions (`LPh.next`: `out` to `spin`,
`wait` or `holds`; `spin` to `wait` or `holds`; `wait` to `spin`; `holds` to `wake` or `out`;
`wake` to `out`; each place to itself) and, from `out`, only at an entry place of the primitive
next to the lock (`FPrim.enter`: where the primitive's code calls `lock`). Before, it quantified
over every place change. Counterexample (`Zig.FRw.cx_nap_wait`, kernel-checked): the writer
naps `M` (`holdsAway`) asleep in the semaphore's wait at `C.Ep`, in `M`'s nest; the slow reader
just out of its `M.unlock` (at `M.out`, `rd`, the semaphore's mutex `away`) took any step into
`M`'s futex queue, so with both asleep `M.holdLive` at the writer and `FRw.Fits.wlive` were
unprovable for every rwlock protocol, the strict ones included. With the decision, the rwlock's
primitive enters `M` only at `out` and `wi` (`FRw.prim`), so a reader at `rd` never reaches `M`'s
`spin` or `wait`. The entry is a field of `FPrim` (as `calm`) rather than a parameter of `Fits`
or a premise of the rules alone: every rule and contract is generic in `K` already, so it reaches
each of them with no new parameter; `FPrim.empty`, `FPrim.ofWords` and the semaphore enter
everywhere. The rules that may step from `out` (`Fits.step`, `stay`, `stepAt`, `stepAcq`,
`osState`, `takeInterrupt`; `wp_casOn`, `wp_cas`, `wp_orLock`, `wp_casWeakLock`, `wp_unfairTry`,
`wp_loadLock`, `MutexImpl.lock_wp`) take the entry place; every client gets fewer obligations.
Rejected: liveness only for strict protocols (weakens `noDeadlock`/`not_ABBA`), a liveness
premise (false: the counterexample is reachable), a new lock place after `unlock` (`stable` still
admitted the step from it into the wait).

**Read ownership** (`ZigLean/Conc/Clock.lean` §Read ownership, regressions
`tests/roadmap/sep-full/ShareRaceCX.lean`). Two reads never race (`racePair`), so a share holder
needs only that every recorded *write* to its bytes happened before its clock (`Mem.OwnsR`); a
read by any thread keeps it for every thread (`Mem.OwnsR.recordRead`), and a read by its holder
does not race (`Mem.OwnsR.noRace`). Ownership (`Mem.Owns`) over a share cannot hold for two
concurrent readers (`ShareRaceCX.reader_not_owns`), and for the same reason a whole share
becomes an exclusive cell in a thread only with every earlier read before the thread's clock
(`Mem.OwnsRC.owns`), which the protocol provides. `FOwned.heap_empty` stays as it is: a byte
whose whole share is in the rest is live with no exclusive cell anywhere.

**Thread ownership: option R** (maintainer decision 2026-11-06, #637 slice F4; regressions
`ShareRaceCX.readers_ownsRes`, `gather_not_ownsRes`). A resource's owned bytes split in two:
`Res.excl`, its cells and its whole shares, and `Res.shared`, its partial shares. A thread owns a
resource (`Mem.OwnsRes t r := m.Owns t r.excl ∧ m.OwnsR t r.shared`) when every recorded access to
its exclusive bytes and every recorded *write* to its shared bytes happened before its clock. So two
concurrent readers each own their half share (`readers_ownsRes`), which `Mem.Owns` over
`Res.owned` rejected. `Mem.OwnsRes.of_owns` gives it from ownership of all bytes (any share-free
resource: `Res.owned_eq_erase`); `.ownsR` gives read ownership of every byte, and `.cells` gives
ownership of the cells. The layer moves to it in one step:
- `FTTriple` takes and returns `m.OwnsRes m.current r`; its frame relation is
  `FStepIn rF.owned m m' (rF.shared.inter r.shared)`: the step reads only frame shares the
  stepping resource `r` shares too (below, maintainer decision 2026-11-09). `ThreadLocal`,
  `CTriple.Run` (which carries the segment's start part) and every rule that composes steps state
  the same relation; a later step of the same thread reads only shares of its part then, which next
  to the same frame are shares of the start part (`Holds.owned_sub'`, `FStepIn.transPart`).
- `FStepIn hF m m' hR` gets a read heap `hR`: a new access of the thread touches no byte of the
  frame `hF` except a *read* of the bytes `hR` (`FootprintEntry.ReadsIn`). Next to a byte the
  resource holds, the frame holds at most a partial share (`Holds.frame_shared`), so a load of the
  resource's bytes reads only frame shares the resource shares too.
- The lock's and the sync primitives' rules hand this frame on to the protocol's rest `U`, never
  only its cells (`.heap.erase`, which drops another lock's share bytes): `Inv.wp_liftMem`'s
  continuation, `Fits.wp_hold`/`wp_holdParts`'s `hU`, `wp_liftPartW`'s continuation, the own-part
  step of `FPrim.ofWords` (`Fits.wOwn`) and `FSem.Move.hold`, each with the read set
  `rest.shared.inter (rsum (part g) (held g)).shared` of the stepping thread. A two-lock product's
  `U` keeps the other lock over such a step (`FLock.Pair.U_partStep`, over any read set); a client
  that needs only the cells takes them with `FStepIn.cells`.
- **Frame reads only at the stepping resource's shares** (maintainer decision 2026-11-09, option
  (A), "the most long-term clean version"; #743, ledger `two-lock-product`). Before,
  the frame admitted a read of *any* partial share of the rest (`hR := rF.shared`, since #735
  forwarded from `WP.liftMem_fownedR` through `Inv.wp_liftMem`, `FSem.Move.hold`,
  `FPrim.ofWords`' own-part case and the `wp_liftPart` family), although a real load needs a
  positive fraction of every byte it reads (`Mem.BytesRead`). Counterexample (the RwLock product's
  sixth obstruction): a reader `u` at `rd (1/2) H` with `shareRes H (1/2)` in the common rest; the
  writer `t` at `ww`, holding `M` at `holdsAway` and `L` in the semaphore's wait; a staying
  `Move.hold` whose step reads a byte of `H` is admitted, records an entry at `t`'s bumped clock
  (`Mem.recordAt`) after the word's newest release and not below `u`'s clock, and `t` is no
  reader, so `FRw.Owns` fails after it and no client rest `U₀` meets `fitsM`'s `hsub`. Now the
  frame admits a read only of bytes the stepping resource itself shares
  (`hR := frame.shared ∩ own.shared`, `Heap.inter`), from `FTTriple` and `WP.liftMem_fownedR`
  through `Inv.wp_liftMem`, `Move.hold`, `ofWords` and the `wp_liftPart` family; a base invariant
  "only readers hold shares of `H`" then keeps `FRw.Owns`. Every rule and client discharges it
  from facts it already has: a load of the resource's bytes reads frame bytes only where the
  resource holds a partial share (`Holds.frame_shared` both ways). Rejected: (B) `FRw.Owns`
  orders only writes of shared bytes (as `LockWord.OwnsRes`): the writer's take makes the share
  exclusive, so every earlier read must be ordered (`ShareRaceCX`); (C) narrowing only
  `Move.hold`/`ofWords`: client part steps have the same problem, and those rules get their frame
  from `Inv.wp_liftMem` anyway.
- `FOwned.owns` is `∀ u < size, m.OwnsRes u (own u)`, and the free lock's resource is
  `LockWord.OwnsRes` (`LockWord.Owns … r.excl` and the write-only `LockWord.Owns … r.shared true`).
- **Thread share load** (`ThreadLocal.loadOwned`, the locality provider `ThreadLocal.sload`): a
  load of a byte the resource holds or reads (`spts`, a cell or a share) is local to the thread, so
  `fsym` applies the sequential `sload` in a thread (`FTTotalTriple.ofSeq`) with no thread copy of
  it. Its read ownership orders every write before the load (`Mem.OwnsR.noRace`), the other holders
  may read the byte meanwhile, and the share stays.

**Gathering needs the reads ordered** (engine ledger `share-gather`). When two partial shares held
by different owners become one whole share, the byte turns exclusive. It then needs every *read* of
it ordered before the gatherer, which read ownership does not record (`gather_not_ownsRes`). Each
rule that can gather has the premise `Mem.OwnsGather m t a b`: thread `t` owns (`Mem.Owns`) the
bytes `Res.gathered a b` that are exclusive in the sum of its part `a` and the resource `b` but in
neither of them, in the memory after the step. It is vacuous where nothing is gathered.
- `FOwned.join`, `FCapture.join_regain` and `FLock.Inv.join` take it for the joiner's and the joined
  part (an autoParam for a joiner's part without shares).
- A lock acquire (`FLock.Inv.acq`, `Inv.take`) takes `FLock.OwnsGather` for the thread's part and
  the free lock's resource. A protocol gives it once, as the obligation `Fits.gather`
  (`FLock.Gathers`), from its invariant before the acquire and the acquire's order (`LockWord.Acq`).
- `FOwned.take` and `FOwned.move` take the gatherer's `Mem.OwnsRes` (with `Mem.OwnsRes.addOwns`
  when its clock owns the taken bytes, `Mem.OwnsRes.gather` for a gathering one).

A client discharges it in one of these ways:
- **No partial shares** (`Mem.OwnsGather.none`): at each byte one of the two resources has no
  partial share. A lock's resource gives it by `Gathers.of_R`, from `FAssn.Unshared`: no partial
  shares, closed under `⋆` and `∃`, and every assertion without ghost shares has it
  (`Unshared.of_share`). The protocols' final states carry `∀ l, g.1.part.shared l = none`
  (MutexCounter, Iogroup, SemCounter, WaitGroup) for their joins.
- **Joined readers** (`Mem.OwnsGather.of_by`): the invariant records the holders of the shared bytes
  (`Mem.OwnsBy S h`: every access to `h` happened before some thread of `S`). A holder's step and a
  spawn keep it, and a join takes the joined thread out of `S`. With one holder left that thread
  owns the bytes. `tests/roadmap/sep-full/ShareGather.lean`: two concurrent readers with half
  shares, both joined, then `main` writes, for every schedule.
- **A lock's release order** (`FLock.OwnsGather.of_before`): each read of a gathered byte happened
  before the acquirer, before every live thread or before the lock's newest release.

Without that order the premise is false: `twoReaders` (`ShareRaceCX.gather_not_owned`). The change
of view of a two-lock product (`FLock.Pair.swap`) is no synchronization, so it has no order to
gather by and keeps the premise that no thread's part and held resource share a byte partially
(`FLock.NoGatherHeld`).

### The fee of a grant (coordinator decision 2026-10-12)

**The problem.** A `reset` that revokes outstanding grants is unsound whatever ghost state it
bumps: a grant gives the client exclusive bytes, and revocation withdraws only ghost state
(`tests/roadmap/alloc-arena/ArenaObstruction.lean`, `not_reset_own`, kernel-checked). So `reset`
must know that no grant is outstanding. Its precondition cannot list the grants (the client does
not know them all), so the evidence must be a resource that every grant takes away and every
`free` gives back.

**The design.** `FAllocInv.fee : Frac → FAssn` (default `fun _ => emp`) is what `alloc` charges
for a grant. `FAllocSpec.alloc` takes `I.own ⋆ I.fee φ` for any `φ` the client picks; the token
records `φ` (`FAllocInv.tok`'s last argument), and with it `granted p k φ bs`, `held … φ`,
`allocPost len k φ`, `resizePost`, `rresizePost` and `remapPost`. A failed `alloc` gives `I.fee φ`
back (`allocPost … none = own ⋆ fee φ`), `free` gives it back (`fun _ => own ⋆ fee φ`), and
`resize` and `remap` keep the grant's `φ`. The wrapper contracts (`Alloc/Wrappers`) carry it too:
`owned k φ p bs` is the unspent fee for zero bytes (the wrapper does not call the allocator), and
`allocResult`, `sliceResult`, `bytesResult` give the fee back with `error.OutOfMemory`.

An arena charges a fraction of its epoch token (§Epoch tokens; `epFee γ e φ = epTok γ e φ ⋆
⟪0 < φ⟫`), keeps each outstanding grant's fee next to its receipt (`ledgerRcpt`), and its `reset`
takes the whole epoch token next to `own`: holding fraction `1` while the state holds the fees of
the grants of `M` forces `M = ∅` (`gauth_epTok_whole`, `ledgerOwn_epTok_empty`).

**The reset ledger is generic** (`ZigLean/Sep/Alloc/ResetLedger.lean`). Any allocator with a bulk
reset has this shape, so the ledger and the fee are library code, not the arena's:
`epFee`, the receipts `LedgerRcpts`, the ghost parts of the entries (`ledger_return`: a grant
goes back with its share and refunds its fee; `ledger_shrink`, `ledger_regrow`), the empty-map
lemma (`ledgerRcpts_epTok_empty`), the epoch bump of a reset (`ledger_bump`) and the revocation
of a past epoch's receipts (`ledgerRcpts_revoke`). `ResetLedger I γ e` packs what an allocator
invariant `I` must be for these to apply: its `own` is `LedgerOwn` (the ledger next to the
allocator's own resources), its token is `ledgerTok`, its fee is `epFee`, and a grant goes back
without running code (`ret`). For every instance, `ResetLedger.own_epTok_empty`,
`granted_epTok_false` and `own_bump` follow. The arena is the first instance
(`nodeInv.ledger`, `ZigLean/Sep/Inv/NodeBump.lean`).

**The allocator records the fee.** `free` must refund exactly the fee that was paid. A token that
ignores `φ` would let a client claim any `φ` back (for an arena: mint epoch-token fractions). So
an allocator that charges a fee records it per grant: the arena's ledger has it as the sixth
component of `GRegion`. Keeping the fee only inside the client's token, with no record in the
allocator's state, is unsound for `reset`: a client that drops a token leaves `M ≠ ∅` with no
fee outstanding.

**Why this is no weakening for a fee-free allocator.** With `fee = emp`, `own ⋆ fee φ = own`,
`allocPost len k φ none = own ⋆ emp = own`, and `free`'s postcondition is `own`; a token that
ignores `φ` makes `granted p k φ bs` the same assertion for every `φ`. So each field, at every
`φ`, is the field without a fee: the page allocator (`PageSpec`, `PageSpecMacos`,
`PageAlloc.fallocSpec`) proves the same statements as before, with an unused `φ`, and a client
picks any `φ`. The `FixedBufferAllocator` has a `reset` and so charges the arena's fee
(`FBA.ledger`, below).

**What it asks of a client.** To call `alloc` it holds a fee: nothing for a fee-free allocator; a
fraction of the epoch token for an arena (`init` gives the whole token next to `own`). To call an
arena's `reset` it gives back every outstanding grant (`free`, or `ResetLedger.ret`, a ghost
update that hands the bytes back without the code freeing them and refunds the fee) and so
reassembles the whole token. A client that keeps a grant cannot hold the whole token
(`ResetLedger.granted_epTok_false`), so the client of `not_reset_own` (`alloc`, `reset` with the grant
still out) has no precondition for the arena's `reset`. A leaked grant blocks `reset` for good;
that is inherent (`not_reset_own`), not a cost of this design. Like `own`,
a fee that never holds makes `alloc` vacuous, so the non-vacuity checks quantify over invariants
whose state and fees hold somewhere (`tests/roadmap/sep-full/AllocNeg.lean`,
`ArenaObstruction.not_fallocSpec_arena`).

**Status.** The library, the wrapper contracts, the `FixedBufferAllocator`, the page allocator and
the arena carry the fee. The page allocator's fee is `emp`; the `FixedBufferAllocator`'s is the
epoch-token fraction of its reset ledger (the bump family, `ZigLean/Sep/Inv/Bump.lean`; `FBA.freset_spec`: `reset` takes the whole
token of epoch `e` and gives back that of `e + 1`; `FBA.fallocSpec.creation` starts a ledger); the
arena's is the epoch-token fraction (`free_spec`, `resize_spec` and `remap_spec` of
`tests/roadmap/alloc-arena` are proved with it, `free` refunding it), with `ResetLedger.ret`,
`own_epTok_empty` and `granted_epTok_false`, `reset`'s ghost part (`node_releaseC`) and
`reset(.free_all)` (`reset_free_all_spec`) and the retaining modes (`reset_retain_capacity_spec`,
`reset_retain_with_limit_spec`; [alloc-arena.md](alloc-arena.md), over `wpts` header words of the
mixed-size atomic model). The clients of an arbitrary
allocator carry the fee as well: `Lists.Alloc.push_spec` takes one and keeps it in the node's
token (or gives it back with `error.OutOfMemory`), `freeAll_spec` gives one back per node,
`Lists.Append.append_spec` takes one and gives it back (an empty list keeps its unspent fee for
its first buffer), and the sequence interface `Lists.Container.SeqImpl` charges one per add; the
`FixedBufferAllocator` witness (`tests/roadmap/lists-fba`) meets them at its `emp` fee.

**Fees are fractional** (`FAllocInv.fee_add`, coordinator decision 2026-10-13): every allocator
proves `0 < a → 0 < b → fee (a + b) = fee a ⋆ fee b`. The default fee `emp` proves it
automatically, and `epFee` proves it by `epTok_add`. An allocator of allocators (an arena)
pays its child's fee for each node out of a reservoir it keeps (`FAllocInv.fee_half`) and joins the
refunds back (`fee_join`). This is an obligation on implementations, so no client's statement gets
weaker. Without it, an arena could not join a node's refund back into its reservoir
(`Child.cown_refund`: `deinit` and `reset` give nodes back one by one).

### Credits and room: non-mintable resources (2026-10-12)

**The problem.** Two counted resources were requested: `credits n` (time/turn credits for the
concurrent termination proofs, [sep-threads.md](sep-threads.md)) and `room n` (address room, so
that a total `alloc` can rule out `.stackOverflow`). Both must be **non-mintable**: no judgment may
end with more of them than it started with; only the adequacy theorem hands an initial supply to
`main`. A count that `Holds` does not see can be minted by every judgment (`EUpd emp (credits 1)`
holds whenever `Ghost.Ok` ignores the count).

**Two variants compared.**

1. *A non-mint conjunct per judgment*: every witness of `EUpd`, `Upd`, `FTriple`, `FTotalTriple`,
   `CTriple`, `FTTriple`/`FTTotalTriple` adds `r'.gh.cr ≤ r.gh.cr`. Each direct proof of a rule
   (`intro m r rF …`, about 110 of them) must prove it, and every future judgment must repeat it.
2. *An authoritative supply in validity* (Iris's `●n ⋅ ◯k` with `k ≤ n`): the credit cell has
   fragments and an exclusive authority `●N`, and `Ghost.Valid` requires at most one authority
   and fragments `≤ N` when it is present. The judgments already quantify over **every** frame
   `rF` that composes; a frame that holds `●N` with exactly `N` fragments outstanding leaves no
   room for one more fragment, so no judgment can produce one. No definition of a judgment and no
   proof that keeps the ghost state of its precondition changes.

Variant 2 is used: it is sound for every judgment that preserves `Holds m' r' rF` for an arbitrary
`rF` (all of the above; `Upd` quantifies over every `Ghost.Ok` frame), including future ones, and
its blast radius is the `Ghost` structure (one more field: each anonymous `Ghost` and each
field-by-field `ext1` proof gets one more component, each hand-made `Ghost.Valid` one more conjunct).

**Credits.** The credits are the key `cred` of the ghost cell `Ghost.ac : ACell AKey (Nat × Nat)`
(§Authoritative counters) in the frame-authority mode: counted fragments `◯n` (`credits n`,
`Ghost.cred n`) and authorities `●N` (`Ghost.credAuth N`; additive, so that validity is closed
under dropping parts, `Ghost.Ok.mono`). Validity: at most one authority, and the fragments are at
most its value. `credits (a + b) = credits a ⋆ credits b` and `credits 0 = emp` are equalities;
`credits n` is dropped with `EUpd.drop`. There is no rule that creates a fragment. `●N` is not
given to programs: the adequacy theorem keeps it in the frame and gives `main` `credits N`
(`Holds.addCredits`, which since the step ticks puts `●(ticks + N)` into the frame). Kernel-checked
regression (`tests/roadmap/sep-full/CreditsCX.lean`): `¬ EUpd emp (credits 1)`, and the same for
`Upd`. (Until step 3b the credits were a cell of their own, `Ghost.cr : CCell`; `CCell` is gone.)

**Room: obstruction in the current memory model** (found 2026-10-12; for the memory-model lane).
The requested design ("Σ room ≤ the free address space below `Placement.addrLimit`; a total
`alloc` of `k` bytes consumes `k` plus a padding bound, `free` returns it") is not sound in the
current model (`ZigLean/Mem/Basic.lean`), for three reasons:

1. *`free` cannot return room.* The fallback address of a new block is `alignUp Mem.top align`,
   and `Mem.top` is past every block, dead or live. Freed address space is reused only when the
   placement proposes it, never by the fallback.
2. *Other primitives consume the same space without room.* `rawAlloc`/`mmap` (`Mem.mapAddr` is
   `Mem.newAddr`) and an in-place `mremap` growth raise `Mem.top`. Their rules (precondition
   `emp`; `FAllocSpec`; the page, FBA and arena proofs) cannot re-establish `Holds` against a frame
   that holds room. Charging room to them (variant B) would weaken rules that hold today: rejected.
3. *The placement can exhaust the fallback.* An accepted proposal near `addrLimit` (natively the
   stack mapping sits just below `2^47`) raises `Mem.top` to about `addrLimit`, so a later fallback
   fails with any amount of free space below. A sound "free space" must count the placement's
   future proposals: `addrLimit - max(Mem.top m, every proposal for a block id ≥ m.blocks.size)`.

Coordinator decision (2026-10-12): the target is (A), a native-faithful separate stack region for
`alloc` (stack locals, thread-local instances, runtime cells) with its own bump/LIFO pointer, so
that room is the stack region's slack, authoritative in `Holds` exactly as credits are, consumed by
`alloc` and returned by `free` of the top block, with no change to the allocator rules (new
memory-model lane). Until (A) lands: (C), a premise of the adequacy theorem (`Core/Init`) about the
start memory, not a judgment parameter and not a new judgment. (A) has landed (§Stack depth: the
stack token `sp` of the counter cell, its authority tied to the memory in `GOk`); (C) remains only
for programs without a stack budget.

## Stack depth (stack-region lane; design approved 2026-10-12)

Total `allocStack`/`enterFrame` rules need a resource that guarantees the next stack block. The
model side (per-thread stack regions with a LIFO budget and a reserve) is
`docs/architecture-audit/memory-model.md` §MM-18; this section is the resource on top of it and
replaces the "room" half of §Credits and room above. Status: the model is implemented (MM-18
step 1: `Mem.stacks`, `alloc .stack` charges the budget, `Mem.withStack`). The resource below
is step 3, as an instance of the same authoritative counter cell as the credits
(§Authoritative counters). Its memory side is implemented and kernel-checked
(`ZigLean/Sep/Core/StackDepth.lean`, step 3a), it is wired into `Ghost`/`GOk` (step 3b,
`ZigLean/Sep/Core/MemAuth.lean`), and the token rules (`sp`, `ent`) with the current thread
`cur t` are step 5 (`ZigLean/Sep/Core/Stack.lean`, §Status of step 3).

**Two modes of a stack push.** Without a budget the partial `allocStack`/`enterFrame`/`leaveFrame`
rules take the plain mode `plain` (§Plain mode); no depth token exists there, so a total push
is not provable (fail-closed point 1 of MM-18). Under a budget the total rules take
`cur t ⋆ sp t S D` and the fact `D + c ≤ S` (§Rules below). `fsym` tries the token rules first
and falls back to the plain mode.

**Why `cur t` is not knowledge of a thread's part.** `FOwned.current` moves every thread's part
unchanged to a memory with another current thread (`{ m with current := t' }`, a scheduler stop).
If thread 0's part held `cur 0` (`m.current = 0`), then after the stop at thread 1 the same part
would claim `m.current = 0` in a memory with `current = 1`, so `Holds` fails and
`FOwned.current` is false (kernel-checked: `tests/roadmap/stack-region/Rules.lean`,
`cur_stop_cx`). So the parts hold no `cur` token, and a thread gets it only for its own steps
(§The current thread below).

**Why not splittable `room n` credits.** A credit that `alloc` consumes and `free` returns is
sound only if the freed block is the top of its thread's stack: a stack slot is free again only
when everything above it is gone. With splittable credits the logic cannot know that.
Counterexample (budget `c + c'`): `alloc b` (pay `c`), `alloc b'` (pay `c'`), `free b` (get `c`
back, but `b'` still lies above `b`, so the slack is still 0), then `alloc b''` with the credit
overflows. So the resource is the thread's depth itself, held exclusively, as a stack pointer
is in separation logic for assembly.

**Resources** (a new `Ghost` component, next to `cl` and the credits `cr`):

* `sp t S D`: thread `t` has the budget `S`, and its LIFO depth plus its cells is at most `D`
  (`Mem.used t ≤ D`). Exclusive: one fragment per thread with a budget. The cells (TLS
  instances, `errno`) are reserved when the budget is set, so the first fragment is
  `sp t S cells` and no later cell creation needs it.
* `ent t ℓ c o`: a live stack entry of `t`, pushed at logical depth `ℓ` with charge `c`; `o` is
  its block (`some b`) or a frame charge (`none`). Exclusive.
* `room t n := ∃ D S, sp t S D ⋆ ⌜D + n ≤ S⌝` is notation, not a resource: it does not split.
  A function that needs `k` bytes of stack is specified for every depth:
  `∀ D, D + k ≤ S → FTotalTriple (sp t S D ⋆ P) f (fun v => sp t S D ⋆ Q v)`.

**Holds** (a conjunct of `GOk`, the arena lane's `Res`/`Ghost`):

* every thread `t` with a budget has exactly one `sp t S D` in `r ⊔ rF`, with `S = S_t` and
  `Mem.used t ≤ D`;
* the `ent` fragments of `t` are exactly its live entries; in push order their logical intervals
  `[ℓ, ℓ + c)` follow each other, the last ends at or below `D`, and each entry's real end
  (`Mem.used` at its push plus `c`) is at or below its logical end `ℓ + c`.

**Rules** (`@[fsym]`, total, `Core/Stack`, with the current thread `t`, below):

* `FTotalTriple.allocStack_sp`, `allocStack size align`, `c = stackCharge size align`
  (`size + max align 1`), with the fact `D + c ≤ S`:
  `cur t ⋆ sp t S D ⊢ ⟨p⟩ … ⋆ ((up (bytesAt p A size …) ⋆ bext b …) ⋆ (cur t ⋆ (sp t S (D + c) ⋆ ent t (some b) D c)))`
  (total: the model's check `used + c ≤ S` follows from `used ≤ D`, and the LIFO fallback is
  valid, `StackAuth.allocOk`).
* `FTotalTriple.free_sp`, `free p` of that block, with the fact `D = ℓ + c`:
  `(bytes ⋆ bext) ⋆ (ent t (some b) ℓ c ⋆ sp t S D) ⊢ sp t S ℓ`. The fragment `sp t S (ℓ + c)`
  makes `b` the top: an entry pushed after `b` would have a logical interval above `ℓ + c` with
  positive charge, ending above `D = ℓ + c`. So the free pops `b`, and the depth drops to at
  most `ℓ`. `free` needs no `cur t`: it does not read the current thread's stack.
* `FTotalTriple.enterFrame_sp`/`leaveFrame_sp`: the same with `o = none` and `c = frameBase`.
* Every other primitive keeps every stack state, the step count and the current thread
  (`MemAuth.Keep`, a field of `Tame`, proved once per primitive).

The memory side changes the counter cell together with the stack states (`Holds.reAC`); the
new block of `allocStack_sp` is pushed in the memory without stack budgets (`Holds.push`) and
the cell is changed into `alloc`'s memory after it. In a thread `fsym` derives the thread rules
(`FTTotalTriple.ofSeq`) with the providers `ThreadLocal.allocStack`, `ThreadLocal.free_of`,
`ThreadLocal.enterFrame` and `ThreadLocal.leaveFrame`. Regressions:
`tests/roadmap/sep-auto/SepAuto/Stack.lean` (walks in sequence and in a thread, from program start, and
rejected: a charge that does not fit, no `cur t`, a free below the top, a frame left open) and
`tests/roadmap/stack-region/Rules.lean` (`push_over_cx`: no total push from `sp 0 16 16` when one
frame used the budget up).

**Not mintable without touching the judgments.** `GOk` requires exactly one `sp` per budgeted
thread somewhere in `r ⊔ rF`, so `EUpd emp (sp t S D)` fails in every memory (a second fragment
is invalid), and no judgment can produce an `sp` from nothing. Unlike the credits, this needs
no new conjunct in `EUpd`/`FTriple`/`FTotalTriple`/`CTriple`/`Upd`. The only introductions are
the start memory (`Core/Init`: `sp 0 S 0` under `Mem.withStack S`; the main thread has no cells
yet, MM-18 "Cells are deferred") and the spawn rule (the child's `sp c S_c k_c`; the model gives
a child no budget yet, engine ledger `stack-child-budget`). Regressions: no second `sp 0` next
to an authorized cell (`no_mint_start`), `¬ (sp t S D ⋆ sp t S D')` (`no_second_sp`, both
`tests/roadmap/stack-region/Tokens.lean`), and a total push from
`sp t S D` with `D + c > S` is unprovable (`Rules.lean`, `push_over_cx`: in the memory after one
frame the next one throws `.stackOverflow`).

**The current thread.** The rules apply only when `t` runs. A sequential triple quantifies over
memories with any `m.current`, so the rule needs it from the precondition: the token `cur t`,
the exclusive fragment `(t, 0)` of the one key `cur` of the counter cell (`curCell`, a ghost key
as `noStack` is, so that `KMono` does not change). The memory authorizes it when `t` runs
(`MemAuth.cur`), every `MemM` primitive keeps the current thread (`MemAuth.Keep.current`), and
since the key is exclusive at most one such token exists:

* `Core/Init` gives `cur 0` to `main` (`stackStart S = cur 0 ⋆ (sp 0 S 0 ⋆ unmetered)`,
  `FTotalTriple.run_init_stack`).
* In a protocol (`FOwned`) no part and not the rest holds `cur` (`FOwned.noCur`), so a stop
  keeps the parts (`FOwned.current`, `Holds.stop`). A thread rule hands the token to the step:
  `WP.liftMem_fownedS` runs the step with `cur t` in the frame (`Holds.addCurF`), so the post
  of the step holds none (`Holds.dropCurF`), and `WP.liftMem_fownedCurS` puts it next to the
  part for a step that needs it (`FTTriple (Pa ⋆ cur t) x (fun a => Qa a ⋆ cur t)`) and takes
  it back. A call (`WP.call_fowned`) runs its `CTriple` with `cur t` in the frame of every
  segment.
* A lock step (`RestStep`) may resume another thread: it keeps the authority up to the current
  thread (`RestStep.auth`), and the stop is `MemAuth.stop` on cells without `cur`.

Kernel-checked (`tests/roadmap/stack-region/Rules.lean`): `cur_stop_cx` (the start resource is
not held after a stop at thread 1) and `cur_no_mint` (`¬ EUpd emp (cur 0)`: a frame may hold it).

**Interim (C), retired under a budget.** Before step 5 a total statement that allocates on the
stack took room as a premise of the adequacy theorem: the run premise "this run throws no
`.stackOverflow`" (STK-01, `FTriple.run_init_ok`), not a resource that `free` returns (over the
old model such a resource is unsound, `memory-model.md` §MM-18, scenario 1). Under a budget that
premise is no longer needed: `FTotalTriple.run_init_stack` gives a total run from
`sp 0 S 0` alone (premise STK-02 for the reserve). Without a budget it stays: such a thread has
no room resource (MM-18 fail-closed point 1), so `FTriple.run_init_ok` keeps the run premise for
plain-mode programs.

### Stack room (a contract's declared need)

An interface contract (`docs/interfaces.md`) covers implementations that push different stack
blocks, and its clients run with a stack budget or without one. The token `sp t S D` exists only
under a budget and `noStack` only without one, so a contract that named either would have its
clients proved for one mode. `ZigLean/Sep/Core/Room.lean` gives the one assertion that both modes
provide:

* A **position** `κ : StackPos` is `.noBudget`, or `.budget t S D` (the running thread, its budget
  and its depth). `κ.push c` is the position after a push charged `c`.
* `room κ k` is the running thread's stack at `κ` with room for `k` bytes: `noStack`, or
  `cur t ⋆ sp t S D` with `D + k ≤ S`. **`room κ 0` is `emp`**: a need of 0 asks for nothing.
* `taken κ o c k` is a live entry charged `c` out of `room κ k`. A push turns `room κ k` into
  `room (κ.push c) (k - c) ⋆ taken κ o c k`, and the `free` of the top block or the end of the
  frame turns that back.
* `L.Pushes κ` says that the logic `L` (`FLogic`) pushes at `κ`: partial correctness everywhere,
  total correctness under a budget (without one a push can find the address space full, STK-01).

The room is exclusive and does not split (§Stack depth, why not splittable credits), but a larger
room serves a smaller need (`room_split`, `FLogic.room_mono`, `CTriple.room_mono`).

**How a contract declares a need.** A field gives the need as a number (a function of the
abstract state), and the operation's specification is stated for every logic, position and room
that covers it. For `QueueImpl` (`Iface/Queue`):

```lean
push_spec : ∀ (L : FLogic) (κ : StackPos) [L.Pushes κ] (k : Nat) …, pushRoom C xs v ≤ k →
  L.T ((Rep h C xs ⋆ room κ k) ⋆ credits …) (push h v) (fun r => (Pushed … ⋆ room κ k) ⋆ spent …)
```

* An implementation proves it by one `fsym` walk with `L` and `κ` variables; each push has the side
  goal that its charge is at most the room left. A need below the charge is not provable
  (`short_room_cx`, `tests/roadmap/stack-region/Rules.lean`).
* A client states its own need from the declared ones: the maximum for calls one after the other
  (a call gives its room back), a sum with the charge of a block that is live at the call.
* An operation that pushes nothing declares 0 and is proved without a stack resource
  (`QueueImpl.ofStackFree`), and at the need 0 the contract gives exactly that statement back
  (`push_spec_free`, …), so a contract that gains a need loses nothing for such an operation.
* A closed program picks the mode: `FLogic.of_room`/`CTriple.of_room` exchange the room for
  `cur t ⋆ sp t S D` or `noStack`, `FTriple.of_room_plain`, `CTriple.of_room_plain` and
  `CTriple.of_room_unmetered` for `plain`. In a protocol a part holds no `cur t`:
  `FTTriple.of_room_part` gives the step form of `WP.liftMem_fownedCurS`, and `stackPre.of_part`
  the admission `stackPre` of the sync contracts.

A contract of a concurrent function (`SeqImpl`, `Proofs/Lists/ContainerGeneric.lean`) has one
`CTriple` over `κ`; it is partial, and like every partial statement it admits a run that ends in
`.stackOverflow` (STK-01), so only the total statements exclude one.

Not covered (engine ledger `contract-stack-room`): the allocator contracts (`FAllocSpec`,
`CAllocSpec`) declare no need for the allocator's own blocks; of the sync contracts, which declare
theirs as an admission of the caller's part (`lock_pre`, `wait_pre`, … by `stackPre`),
`RwLockImpl` takes only a plain part; and a `CTriple` with room under a budget cannot be called
inside a protocol, where `WP.call_fowned` keeps `cur t` in the frame.

### Authoritative counters (`ACell`)

`ZigLean/Sep/Core/ACell.lean` defines one ghost cell for every counted, non-mintable resource. Per
key `k` it holds counted fragments `frag k` (`◯n`, they split and join by addition), exclusive
fragments `ex k v` (at most one per key is valid) and frame authorities `auth k N` (`●N`, at most
one per key, the counted fragments at most `N`). Composition adds the three counts pointwise.
Validity is closed under dropping a part. A key is used in one of two modes:

* **Frame authority** (the credits, the turns): `●N` is a fragment. No judgment creates a counted
  fragment, because a frame may hold `●N` with all `N` fragments out (`ACell.frag_le`). Only an
  adequacy theorem adds `◯N ⋅ ●N` (`ACell.Valid.addAuth`, `ACell.Valid.addAuthLe`).
* **Memory authority** (the stack tokens, the step ticks): the memory demands exactly one
  exclusive fragment with a value it accepts, or none (`ACell.MemEx`), or bounds the counted
  fragments of a key by a memory quantity. One more fragment is invalid or not accepted
  (`ACell.MemEx.no_mint`), so no judgment creates one.

A key in neither mode is free: any proof may take a fragment (`EUpd.fragOwn_take`; the duties).

The keys of the full-state logic are `AKey`: `cred` (the credits), `sp t`, `blk t b` and
`frm t ℓ` (the stack tokens below), `cur` (the running thread, §Stack depth), `spent` and
`unmetered` (§Step ticks), `noStack` (§Plain mode), `turn` and `duty ℓ` (§Turns and duties). Two
tables sort them: `AKey.hasAuth` (a frame may hold `●N`: `cred`, `turn`) and `AKey.memRead`
(`MemAuth` reads the key: all but `turn` and `duty ℓ`). The cell is `Ghost.ac : ACell AKey (Nat × Nat)` (`KCell`), and `GOk` has one
conjunct for the memory authority of all keys, `MemAuth m (g.add gF).ac`
(`ZigLean/Sep/Core/MemAuth.lean`):

| field | says |
|---|---|
| `stack : StackAuth m c` | the stack tokens (§Status of step 3) |
| `tick : TickAuth m c` | the meter and the receipts (§Step ticks) |
| `noStack` | a `noStack` fragment implies `m.NoStack` (no thread has a stack budget) |
| `onlyAuth` | only a key with `hasAuth` has authorities |
| `cur` | the `cur` token is the running thread's (`m.current`) |
| `env` | each environment fragment `⟨k, v⟩` of `Ghost.env` is held at most once and names the memory's value, `m.env k = v` (§Environment fragments) |

A step re-establishes `MemAuth` through `MemAuth.Keep m m'` (stack states kept, `ticks`
unchanged, `NoStack` kept, `current` unchanged, the environment `Mem.env` unchanged). It is the
fourth component of `Tame`, so each primitive proves it once; `MemAuth.Keep.of_blocks` (a change
of `blocks` only) and `Keep.of_aux` (`Mem.Aux`: stacks, placement, ticks and environment
unchanged) cover most of them, with the
current thread by default (`rfl`). A scheduler stop is not a `Keep`: it keeps `MemAuth` of a cell
without `cur` (`MemAuth.stop`). A stack push or pop changes the stack states and the cell together
(`MemAuth.restack`, `Holds.reAC`).

**Drops need affine ghost state.** Exclusive fragments are no longer droppable: the memory
demands them. The drop rules (`FTriple.drop`, `EUpd.drop`, `CTriple.forget`, `FTTriple.drop`,
`GOk.mono`) require `Ghost.Affine` (no exclusive fragment) of the dropped
part. Kernel-checked (`tests/roadmap/stack-region/Tokens.lean`, `drop_sp_cx`): the start memory
with a budget authorizes `sp 0 64 0` and does not authorize the cell without it.

### Turns and duties

Two keys for the termination of code that waits ([research/C13.md](research/C13.md), "Wait tokens:
the design"; `ZigLean/Sep/Core/Turns.lean`). The memory reads neither.

* **`turns n`** (key `turn`, frame authority): `n` turns of the scheduler that the owner may spend or
  give away. `turns (a + b) = turns a ⋆ turns b`, `turns 0 = emp`, and turns are dropped
  (`EUpd.turns_drop`).
  * *No memory step changes the authority.* `MemAuth.auth_iff`: the memory accepts a cell with `●N`
    added exactly when it accepts the cell without it, whatever the memory. The credits differ: a
    step ends their `●0` (`meter`).
  * *Nobody makes a turn.* A resource without a turn authority and with at most `n` turns
    (`Res.AtMost`) still has at most `n` after every update and every triple (`EUpd.atMost`,
    `FTriple.atMost`, `FTotalTriple.atMost`, `FTTriple.atMost`, `FTTotalTriple.atMost`,
    `CTriple.atMost`), in the plain mode too, where credits are free.
* **`duty ℓ`** (no authority): the owner must act, at level `ℓ`. Anybody may take one
  (`EUpd.duty_take`); it binds only its owner. The resource lets a duty go (`EUpd.duty_drop`). That a
  duty is given up only in a turn that pays compares the parts at two stops, so it is a condition of
  the protocol. `fsym` therefore never drops a duty by itself.

The protocol does not use them yet. Counterexamples for each condition:
`tests/roadmap/fair-progress/FairProgress/Turns.lean`.

### Status of step 3

**Step 3a (memory side, `ZigLean/Sep/Core/StackDepth.lean`).** `sp t S D` is `spCell t S D`. The
entry token `ent t o ℓ c` is `entCell t o ℓ c`: key `blk t b` for a stack block, `frm t ℓ` for a
frame. `StackAuth m c` is the memory-authority conjunct. For a thread with a budget it demands:
exactly one `sp` fragment; the reserve layout (`StackLayoutOk`: only the thread's own fallback blocks
lie in its reserve, each in the slot of its entry); and the entry tokens (`EntOk`: every live
entry carries its token, in push order, below `D`). A thread without a budget may hold no stack
token. The reserves of two threads are apart. Lemmas, each the memory side of one rule:

| lemma | step |
|---|---|
| `StackAuth.withStack` | introduction: the start memory with a budget authorizes `sp 0 S 0` |
| `StackAuth.no_mint`, `spCell_excl` | no `sp` from nothing; no second `sp t` |
| `StackAuth.allocOk` | `sp t S D`, `D + c ≤ S`, `t` running: `alloc .stack` has room (the LIFO fallback is valid) |
| `StackAuth.alloc` | `alloc .stack`: `sp t S D` becomes `sp t S (D + c) ⋆ ent t b D c` |
| `StackAuth.free_top` | `free` of `b`: `sp t S (ℓ + c) ⋆ ent t b ℓ c` becomes `sp t S ℓ` |
| `StackAuth.enterFrame`, `StackAuth.leaveFrame` | the same for frames (`frameBase`) |
| `StackAuth.keep`, `StackAuth.keep_shape`, `StackAuth.allocOther`, `StackAuth.free` | a step that keeps every stack state keeps `StackAuth` (other `alloc`s, `free`, stores and loads; `mmap`/`munmap`/`mremap` prove the premises of `keep` at step 3b; the thread primitives change stack states and are step 5) |

Kernel regressions: `tests/roadmap/stack-region/Tokens.lean`.

**Step 3b (wiring, `ZigLean/Sep/Core/MemAuth.lean`).** `Ghost.ac` and the `GOk` conjunct
`MemAuth` (§Authoritative counters); every rule that re-establishes `GOk` proves
`MemAuth.Keep` of its step. The `sp` token rules and `cur t` are step 5 (below). Statements
that change, each forced by a kernel-checked counterexample (approved 2026-10-14):

* **Every stack push takes `plain` (or, from step 5, `sp`).** Once `StackAuth` is part of `Holds`,
  the partial rule `FTriple.allocStack` with precondition `emp` is false in a memory where the
  thread has a budget. Counterexample (`Tokens.lean`, `push_without_sp_cx`): the frame holds
  `sp 0 64 0` in the start memory with a budget of 64; `alloc .stack 8 8` succeeds; afterwards
  the depth is 16, so the frame's `sp 0 64 0` is no longer authorized. So `FTriple.allocStack`,
  `FTriple.allocStackC` (and so the thread step `fsym` derives from it), `FTotalTriple.enterFrame_plain` and
  `FTotalTriple.leaveFrame_plain` take `plain`, and the rules for any kind (`Tame.alloc`,
  `FTriple.alloc`/`alloc'`/`allocC`, `allocZero`) take `kind ≠ .stack`.
* **Drops need `Ghost.Affine`** (`drop_sp_cx`, §Authoritative counters).
* **The empty ghost state needs `Mem.NoStack`.** `GOk.unit`, `MemAuth.unit` and `FOwned.start`
  (and the start lemmas built on them) hold only in memories without a stack budget
  (`unit_budget_cx`: the empty cell is not authorized under a budget). The premise is an
  autoParam that `Mem.noStack_of_stacks rfl` discharges for every start memory without
  `Mem.withStack`.
* **`withPlacement` needs `m.NoStack ∨ m.place.addrLimit ≤ σ.addrLimit`**
  (`Holds`/`FTriple`/`FTotalTriple.withPlacement`): a smaller address space can cut a
  thread's reserve (`placement_cx`: the reserve of the main thread at 4096 lies above a limit
  of 16, so `StackLayoutOk.limit` fails for every cell).

**Step 5 (rules, `ZigLean/Sep/Core/Stack.lean`).** The total `@[fsym]` rules of §Stack depth
(`FTotalTriple.allocStack_sp`, `free_sp`, `enterFrame_sp`, `leaveFrame_sp`), the frame providers
(`ThreadLocal.enterFrame`/`leaveFrame`), the running thread's token `cur t` with its thread rules
(§The current thread) and the adequacy at program start with a budget (`Core/Init`:
`stackStart`, `initRes_holds_stack`, `FTriple.run_init_stack`, `FTotalTriple.run_init_stack`).
Statements that change, each forced by the model or a kernel-checked counterexample:

* **`MemAuth.Keep` keeps the current thread** (a field `current`; the `Keep` lemmas take it as an
  autoParam, `rfl` for every primitive). A scheduler stop is not a `Keep`: `FOwned.current`,
  `FOwned.fork`, `FOwned.join` and `FOwned.keep` go through `Holds.stop` on parts without `cur`.
  `Holds.trim`, `kmono_of_blocks` and `kmono_write` take the current thread (autoParam).
* **`FOwned` has the field `noCur`**, `FOwned.step` takes `r'.NoCur` and `FOwned.one` takes
  `r.NoCur` and `rO.NoCur` (`cur_stop_cx`: a part with `cur 0` is not held after a stop at
  thread 1). The thread rules (`WP.liftMem_fownedS`, `WP.liftMem_fownedR`, `WP.call_fowned`)
  derive it: the step runs with `cur t` in its frame, so its post holds none.
* **`RestStep.auth` keeps the authority up to the current thread** (`MemAuth.Keep m
  { m' with current := m.current }`): a lock step may resume another thread.

**Stack blocks in a caller's part (`ZigLean/Sep/Thread/StackPart.lean`).** A std function that
keeps a local on its stack inside a call with a caller part (the `Deadline` of
`Condition.wait`, the futex wait's `timespec`) uses one library for every size `n` and alignment
`a`: the atom `SPart n a P q bs` (the block, its extent and its block-indexed residual), its
rules (`SPart.alloc`/`free` from a Plain part, `SPart.alloc_sp`/`free_sp` from an owned `sp`
token, `SPart.storeBytes`) and the admission `stackPre c` (a Plain part, or `sp t S D` with
`D + c ≤ S` and an unmetered residual). `stackPre.elim` admits the part inside a block at
`stackPre (c - stackCharge n a)`, so a nested block uses the same rules.

### Plain mode

`plain := noStack ⋆ unmetered` (`Core/Ghost`, an `fsym` atom) is the mode of a program without a
stack budget and without a meter: `noStack` (a counted fragment of the key `noStack`) says that
no thread has a stack budget (`MemAuth.noStack`), and `unmetered` that no credit authority is
in any frame (`TickAuth.plain`). Neither can be created under a budget or a meter
(`TicksCX.no_plain_under_meter`); `plain` is duplicable (`EUpd.plain_dup`), so every stack local
and every step of a plain program can use it.

It is introduced only by the adequacy theorems: `initRes_holds_plain`, `FTriple.run_init_plain`
and `FTotalTriple.run_init_plain` (`Core/Init`), and for threads `FOwned.start_plain` (`main`
owns it; `plainOwn`) or `FOwned.start_plainRest` (the protocol's rest holds it and a thread
copies it into its part, `FOwned.dupPlain`; `FOwned.start0_plain` for a program without
globals). Clients that push stack blocks state `⋆ plain` in their pre- and postconditions; the
loop and recursion clients of the step ticks (L8b) take the same atom, so no client changes
twice. A program with a stack budget is not plain: `main` starts with `stackStart S =
cur 0 ⋆ (sp 0 S 0 ⋆ unmetered)` (§Stack depth), the same `unmetered` for its steps.

A resource that holds both fragments, whatever else it holds, holds the plain mode (`Res.Plain`),
and splits off a copy (`EUpd.plain_split`, `Holds.splitPlain`). This serves exact parts such as a
protocol's thread part `(· = L.part g)`: the sync contracts (`CondImpl.wait_wp`,
`EventImpl.wait_wp`) take `(L.part g).Plain`, since an implementation may push a stack block in
the waiter's part (`Thread.Condition` and `Thread.ResetEvent` 0.15.2: the deadline,
`Proofs/Threadsync/Deadline.lean` `dalloc`). A client keeps the plain mode in the part it waits
with (`Proofs/Shared/Handoff`: `main` starts with it, `inv_of_box`).

### Step ticks

`Mem.ticks` counts steps, and `Zig.tick` (`ZigLean/Mem/Basic.lean`) increments it and never fails
(`plans/tick-cost.md`, decisions D1–D7). The translator is to put a tick at the start of every
loop body and at the entry of every function of a recursive call group (L8b; not emitted yet).
The memory meters the credits (`TickAuth`):

* `meter`: with an authority `●L` in a frame, the credits held plus the steps run are at most
  `L`;
* `spent`: the receipts `spent n` are at most the steps run;
* `plain`: an `unmetered` fragment excludes every credit authority.

So a step needs a credit or the plain mode (`ZigLean/Sep/Core/Tick.lean`):
`tick_credit : credits 1 ⊢ spent 1`, `tick_unmetered : unmetered ⊢ unmetered ⋆ spent 1` and
`tick_plain : plain ⊢ plain ⋆ spent 1`, total, as `FTotalTriple` `@[fsym]` rules. In a thread,
`fsym` derives them with the locality provider `ThreadLocal.tick` (`@[fsym_provider]`). Unused receipts and credits are dropped (`EUpd.spent_drop`, `EUpd.credits_drop`,
`@[fsym_drop]`). Kernel-checked (`tests/roadmap/sep-full/TicksCX.lean`): `meter_cx` (`●0` is
authorized before a step and not after it), `tick_without_credit`
(`¬ FTriple emp Zig.tick (fun _ => emp)`, decision D3), `no_mint_spent`,
`no_plain_under_meter` and the positive control `tick_credit_live`.

**A step on a thread's own part in a protocol with a lock** (`FLock.Fits`,
`ZigLean/Sep/Sync/LockSteps.lean`): a tick, a stack block of a sync object's code (`allocStack`,
its stores and loads, `free`; the translated `Thread.Futex.LinuxImpl.wait` pushes its `timespec`
inside `Thread.Mutex.lock`) and every other step a thread triple pays on the thread's part. The
protocol's rest `U` is kept by the contract's `pstep` obligation at `FLock.PartStep` (maintainer
decision 2026-12-21, audit S6 finding 4, step D3, option (A); it replaces the tick-only
`PartTick`): the step keeps its whole frame (`FLock.StepFrame`: the other threads' parts with
their held resources, the lock's word and free resource, the protocol's rest), its part becomes
the triple's post, and `U` holds after it at a rest alike to the old one up to `Cell.norm`
(`Res.Sim`: a rest that reads a word's cells re-reads them, `PartStep.word`). The stepping thread
is not `gone` for the lock, or it exists and was not joined: a thread that left the lock for good
still owns its part until it is joined and may run a loop of another sync object's code (the
translated macOS `Thread.Futex.DarwinImpl.wake` repeats on `EINTR` under `ResetEvent.set`, which
WaitGroup's last finisher calls at `gone`; decision 2026-11-24). Its step touches no byte of the
lock's resource, which the frame holds also while another thread holds the lock (WaitGroup's
`frame_tally`). The rules: `Fits.wp_liftPartUnjoined` (every place, with the thread's existence
and `joinedB m t = false`), `Fits.wp_liftPartLive` and `Fits.wp_liftPartLiveCur` (a place that
is not `gone`, where the lock's invariant gives both facts, `Inv.ht`); the tick rules
`Fits.wp_tick_exactUnjoined`, `wp_tick_unmetered_exactUnjoined`, `wp_tick_exact`, `wp_tick`,
`wp_tick_unmetered` and `wp_tick_plain` are instances. The audit case `S6-D3-stack-step`
(`tests/roadmap/architecture-audit/soundness-1014/futex-wait/`) checks that a rest pinning the
block count no longer meets `Fits` and that every protocol keeps its invariant over the push.

**Cost bounds** (`ZigLean/Sep/Core/Cost.lean`) are statements over these resources, not a
judgment of their own:

* *Plain mode from a cost proof.* No meter runs where `unmetered` is held, so credits can be
  added there (`Holds.mintCredits`, `EUpd.credits_mint`). A proof with `n` credits gives the
  plain-mode proof of the same program (`FTotalTriple.of_credits_unmetered`, `of_credits_plain`;
  admissible inputs: `Witness.FAdmit.of_mem_plain`, `up_plain`, `of_mem_credits`).
* *Exact counts.* From a start without credits, meter or `unmetered` (`MeterFree`), a run proved
  with `N` credits makes at most `N` steps (`FTotalTriple.ticks_le`); from a start without
  receipts, a run that returns `N` receipts makes at least `N` (`ticks_ge`; `Holds.addSpent` is
  the adequacy step that puts the receipts of the past steps in the frame). A statement with both
  counts its steps exactly (`ticks_eq`, from a `CreditFree` start), and
  `FTotalTriple.not_fewer_credits` makes it tight: no proof pays the same run with fewer credits.
* *Counted loops.* `loop_exact_of`: when one body run pays one credit, returns its
  receipt and lowers the measure by exactly one (`floopExact`), the loop from the measure `n`
  takes `n + 1` credits and returns `n + 1` receipts. Stated once over the rules that a logic provides, with
  `FLogic.loop_exact` (every logic of a sequential program: `FTriple`, `FTotalTriple`, a variable `L`) and
  `CTriple.loop_exact` as instances.

Kernel-checked in `TicksCX.lean`: `two_steps_exact`, `two_steps_tight` and `two_steps_plain`.

### Environment fragments

(Until 2026-12-17 this section was "Device state"; the device state is the first member of the
family.)

A memory carries state that only the environment's own primitives change. Each such
**environment component** (`EnvKey`, `ZigLean/Mem/Lemmas.lean`; its value `Mem.env k`) is a
ghost component of the full-state logic, as the stack depth and the step ticks are. One thread holds it
exclusively, or any number of threads share it:

| Component | Field | Its own primitives | Instance | Decision |
|---|---|---|---|---|
| `.dev` | `Mem.dev` (oracles and trace of L13's volatile accesses, `docs/volatile-effects.md`) | `vload`, `vstore`, `vasm`, `vasmEffect` | `devOwn D` | 2026-11-25 |
| `.host` | `Mem.host` (the installed `Env.Host`: operations, their state, the event log; ENV-01/03) | `Env.Linux.read`, `write`, `close` | `hostOwn H` | 2026-12-17 |
| `.clock` | `Mem.os.clockReads` (the index of the next read into the clock oracle, OSK-01) | `Os.readClock` (`clock_gettime`) | `clockOwn n`; shared: `clockAtLeast n` | 2026-12-17; shared: 2026-12-25 |
| `.tls t` | `Mem.tlsOf t` (thread `t`'s instances of the `threadlocal` globals, key and block) | `Mem.setTls` (`tlsEnter`, `Mem.mainTls`) | shared only: `tlsRec t ids` | PR #1580 (row `tls-instance-resource`) |

The 2026-12-17 decision (option (B) of PR #1135) made the device cell one family instead of adding
an atom per component. Every property below is proved once, for every component:

* `Ghost.env : EnvCell` counts the fragments `⟨k, p⟩ : EnvFrag` (`ZigLean/Sep/Core/MemAuth.lean`);
  composition adds the counts. A fragment `p : EnvPart` is of one of two kinds: `own v`, exclusive, or
  `seen v`, shared.
* `MemAuth.env` says of every component `k` (`EnvKey.Auth`): the fragments of a resource and its frame are
  either one `own v` alone, and the memory's value is `v`, or `seen` ones, each at the memory's value or
  before it. "Before" is the component's order `EnvKey.Le`: `≤` for the count of clock reads, equality for
  the device and the host, which have no order, and "no instance yet, or equal" for a thread's instances.
  So an exclusive fragment composes with no other of its component (`Holds.envOwn_excl_frag`), shared ones
  compose, and so do fragments of different components.
* `MemAuth.Keep.env`: every step but a component's own primitive leaves the whole environment,
  `m'.env = m.env`: one equation, not one per component (`Mem.Aux` carries it; the `Keep`
  constructors take it, by `rfl` for a step that touches no component, `Mem.env_eq_iff` for
  `simp`). An interrupt may remove a pending signal while leaving the clock cursor unchanged.
  `Os.takeInterrupt_os` proves that equality before a futex wait. After waking, removal of
  the signal preserves the cursor by construction. Both paths use `Mem.Aux.osState`.
  Allowing an arbitrary OS replacement would also allow advancing `clockReads` from zero
  to one, invalidating a protocol invariant that requires zero reads.
* `envOwn k v` (`ZigLean/Sep/Core/Ghost.lean`) holds the exclusive fragment: the memory's value of
  `k` is `v` (`Holds.env`). The component's own primitive changes both together
  (`Holds.putEnv`, over `MemAuth.putEnv`; the memory side is `Mem.putEnv`). A component nobody
  owns may change under any resource (`MemAuth.putEnv_free`). A frame-preserving ghost update
  keeps the environment cell (`Upd`); only an adequacy theorem adds `envOwn k (m.env k)`
  (`Holds.addEnv`), as with the running thread's token. A fragment is affine
  (`MemAuth.dropEnv`, `GOk.mono`).
* `envSeen k v` holds a shared fragment: the memory's value of `k` is `v` or later (`Holds.env_le`). It is
  duplicable, at the same value or an earlier one (`EUpd.envSeen_split`). The component's own primitive may
  move the value on under it (`Holds.putEnvSeen`), beside any frame that `Holds` admits: the other holders'
  fragments stay true, and nobody owns the component. The owner shares a component by an update
  (`EUpd.envOwn_share`), for good: a shared fragment does not count the others, so nothing gives the
  exclusive one back. The protocols need no new rule: a fragment is split at a spawn and dropped at a join
  as read shares are (`EUpd`).
* **A thread's instances are knowledge** (`tlsRec t ids`). A thread registers them once, at its start, so what
  a fragment says stays true for good; an empty list says nothing. The component has no exclusive fragment
  (`EnvKey.Exclusive`). So any resource can be given the fragment of what the memory records (`Holds.see`),
  in any thread's part (`FOwned.knowTls`), and the registration is a step under every resource
  (`Holds.setTls`), from a record without instances.
* A client that does no I/O, reads no clock and no `threadlocal` never mentions a fragment: the frame rule carries
  it, as it carries `devOwn`.

Without `devOwn` a memory with silent oracles holds the same resources, so a device read has no
triple (`tests/roadmap/sep-full/DeviceCX.lean`: `vload_no_triple`, `vasm_no_triple`); with it the
read's answer and the step are fixed (`vload_run_of_devOwn`, `vload_step_holds`). The `@[fsym]`
rules of the device operations build on this (engine-ledger row `device-read-rules`), and so do
those of the host requests and the clock read (row `env-host-resource`). The run equations of
`ZigLean/Mem/Device.lean` stay as run-level lemmas beside them.

`ZigLean/Sep/Os/EnvHost.lean` gives the scalar Linux rules for any installed host.
An open descriptor and `hostOwn H` suffice for `close` and zero-count `read` or `write`.
A positive count requires ownership of the buffer. A write offers defined bytes to the
host. A read uses ENV-01's `readBound` to store only the returned prefix, preserving
the remaining bytes on a short read and the entire buffer on an error or EOF. A positive
`read` or `write` has one rule per case of the host's answer (accepted, or each modelled error),
each with the closed side condition `errOf? answer = k`, so the walk splits there; the last
error's rule takes the others' negations. A write of `c` bytes from any pointer `p` into a
buffer of defined bytes at `q` offers `offered buf q p c` (the bytes from `p - q` on), and an
accepted write reports `0 < n ≤ c` (ENV-01's `writeProgress`). The E03 theorems on translated
std I/O (`writeAllClose_spec`, `readClose_spec`; `docs/env-boundaries.md`) are total triples
over these rules.

`ZigLean/Sep/Os/EnvHostThread.lean` makes the same rules available in a thread of a concurrent
program. `ThreadLocal.env_read`, `env_write` and `env_close` are `@[fsym_provider]` lemmas: a request
is local to the thread that holds `hostOwn H` and the request's buffer, so `fsym` applies the
sequential rules through `ofSeq`. `External.claim` (EXT-04, the access that a concurrent program
records before a registry model runs) has a rule for a thread that owns the whole block, for every
footprint parameter and not only for the host models. `FOwned.start0_env` starts `main` with an
environment fragment, `FOwned.env` reads the component from a thread's part at the end, and
`wp_free_last_frame` (`ZigLean/Sep/Thread/Future.lean`) lets the fragment outlive the last freed
block. The first client is `tests/roadmap/futures/futures_env.zig` ([futures.md](futures.md)).

`ZigLean/Sep/Os/EnvFiles.lean` shares the host between its open files. `hostFiles errs γ` holds the
host, whatever it is, with ENV-01's contract, and the authority of a ghost ledger `γ`;
`openFile γ fd l` and `closedFile γ fd l` are the ledger's tokens: the descriptor `fd` is open (or was
closed), and `l` is what the host's event log records for it. `hostOwn_files` makes them from a
`hostOwn H` and its open descriptors. `close` has one rule (`FTotalTriple.close_hostFiles`, local to
the thread that holds both, `ThreadLocal.close_hostFiles`): it takes the file's token and leaves every
other one. These are the `R`, `Open` and `Closed` of the contracts of `Io`'s file slots
(`ZigLean/Sep/Iface/FileIface.lean`). `FTotalTriple.of_hostFiles` and `ThreadLocal.of_hostFiles` make
the rule of a request on an open file from its rule on the host itself.

`ZigLean/Sep/Os/EnvIovec.lean` has the rules of `readv` and `writev`, on the host (`readv_hostOwn`,
`writev_hostOwn`) and on an open file (`readv_hostFiles`, `writev_hostFiles`, both `fsym` rules), each
local to the thread that holds its precondition. `vecsAt iov vs` is the table of iovecs. Those of a
`writev` are slices of the caller's `offersAt D` in any order and number, so two iovecs may name the
same bytes; the buffers of a `readv` are owned (`rangesAt`), and `fillParts` is what the received
bytes make of them. No premise frames a request's results by handle, so the limit
below holds for `hostFiles` too; a token can stay with its thread while `hostFiles` is in a lock.

`ZigLean/Sep/Os/EnvClock.lean` is the clock component's own step: with `clockOwn n` the next read of the
clock `k` gives `env.clock k n`, and `clockOwn (n + 1)` remains (`FTotalTriple.readClock`, local to
the thread that holds the component, `ThreadLocal.readClock`). `clock_gettime` of Linux and macOS has
no rule of its own: `fsym` walks the row (`Os.Linux.clock_gettime_eq`, `Os.Darwin.clock_gettime_eq`)
for every clock id, and the `timespec` may be any memory that the caller can store to. An id outside
OSK-01 has no triple. `Os.clocksFrom` is the state of an implementation of the clock contract with
order (`ZigLean/Sep/Iface/ClockIface.lean`).

**Threads that read a clock at once** share it: `EUpd.clock_share` turns `clockOwn n` into `clockAtLeast n`,
and each thread holds one. A read over `clockAtLeast n` gives `env.clock k i` for some `i ≥ n`, and
`clockAtLeast (i + 1)` remains (`FTotalTriple.readClock_shared`): on a clock that OSK-01 calls monotone the
value is not below any earlier one that the thread knows of, its own or one that it learned of at a join or
from a lock. The rule does not say `i = n`: another thread may have read in between
(`tests/roadmap/sep-full/ClockCX.lean`, `readClock_not_newest`), and it orders no two threads' readings.
`Os.clocksShared` is the state of an implementation of the clock contract with order that any number of
threads hold (`clocksShared_dup`), and `clocksShared_join` puts together what two threads know. One theorem
gives the contract over either kind of fragment (`Os.clockOrd_of_reads`). A call of a function with such a
contract in a thread of a fork/join program is `ForkJoin.wp_call`. The first client is `laps`
(`tests/roadmap/io-clock`): two threads read the clock of any such `Io` with no lock.

A duplicable bound on the count that `MemAuth` does not read would not be enough: a frame that holds
`clockOwn n` could stand beside it, and a read makes that frame false. So the precondition of a rule for a
clock read excludes `clockOwn` in the frame (`ClockCX.lean`: `readClock_breaks_frame`,
`readClock_no_triple`), and only a fragment that `MemAuth` reads can do that (`holds_any_count`,
`shared_excludes_own`).

**A read of a `threadlocal`** (`ZigLean/Sep/Thread/ThreadTls.lean`). `tlsPtr key` gives the running thread's
instance. `cur t ⋆ tlsRec t ids` names it: `FTotalTriple.tlsPtr`, `@[fsym]`, local by `ThreadLocal.tlsPtr`. So a
function that reads a `threadlocal` has a contract (a `CTriple`, across its stops too). `cur t` is part of
it: `tlsPtr` reads the record of the thread that runs, and another thread's fragment says nothing of that
one. Without the running thread's fragment there is no contract, since the same resources fit a memory
whose record lists no instance (`tests/roadmap/sep-auto/SepAuto/TlsPtr.lean`: `tlsPtr_no_contract`,
`other_thread_no_contract`). Who hands out the fragments:

* `main` of a sequential run: `FTriple.run_init_tls`, `FTotalTriple.run_init_tls`, from the start memory with
  its instances (`Mem.mainTls`).
* a thread at its start: `WP.liftMem_tlsEnter_known`; at any later step, and for `main` of a concurrent
  program, `FOwned.knowTls`.
* the token `cur t` in a call from a protocol: the protocol gives it for as long as `t` runs and has it back at
  each stop, as no part holds it then (`WP.call_steps`, `WP.call_fownedCur`, `FLock.Fits.wp_callPartCur`,
  `ScWords.Of.call_wpCur`, `Future.wp_callCur`). A contract that does not name `cur t` is called as before
  (`WP.call_fowned` & co. put the token in its frame).

**Concurrency limit of the host (recorded, not built).** `hostOwn` is held by one thread at a time. Two
threads that write to two different handles without a lock cannot both hold it; such a program is proved
today only with the fragment inside a lock's resource or a protocol invariant. The shared kind does not help:
the host has no order, so a shared fragment of it would allow no request. The way out, per-handle
fragments, needs a stronger ENV-01 (engine-ledger row `env-host-resource`).

## Ghost state: epoch ledgers (revocable allocator tokens)

### The problem

`FAllocSpec` quantifies over every token `I.tok` that `I.own` can coexist with. Two allocator
behaviours need the token to say something about the allocator's *current* state, which `own`
holds and the token does not see:

* **A token must name a region that the allocator granted.** The arena's `free` and `resize`
  start with `loadFirstNode().?`, which panics on an arena without a node: a fresh one, or one
  after `reset(.free_all)` (`docs/alloc-arena.md`, O-A). So `own ⋆ granted p k bs` must be
  unsatisfiable when the arena has no node, and more generally when this allocator did not grant
  the region at `p` in its current state: a `free` of a foreign slice is a permission violation.
* **A reset revokes every outstanding token.** After `reset`, the bytes of every grant are the
  allocator's again. A client that kept a token must not be able to use it with the new state.

Owned bytes and persistent knowledge cannot express either. Bytes are exclusive, so a token can
own some, but it cannot constrain bytes it does not own. Knowledge is monotone, so it cannot be
revoked. This is what ghost state is for: logical resources that live only in the proof.

### The design

`Res` gets a third component, `gh : Ghost`, with `Ghost := Nat → GCell` (names to cells). A cell
is an **epoch ledger of named grants** (`ZigLean/Sep/Core/Res.lean`, rules in `Ghost.lean`):

```
abbrev GRegion := Ptr × Nat × Frac × Nat × BlockKind
                    -- a region: start pointer, length, lent extent fraction, cell labels A, K
abbrev GMap := Nat → Option GRegion      -- grant id ↦ the region granted under it
structure GCell where
  auth : Nat × GMap × STag → Nat   -- how many authorities ●(e, M) with parent tag p
  frag : Nat × Nat × GRegion → Nat -- how many tokens ◯(e, i ↦ g): grant i of epoch e names g
  ep : Nat → Frac                  -- the parts of each epoch's token (§Epoch tokens)
```

* **Composition** is pointwise addition of both counts, so it is total, associative and
  commutative, with the empty ledger as unit. Two authorities for one name are ruled out by
  validity, not by composition.
* **Validity** (`GCell.Valid`): at most one authority; where an authority `●(e, M)` exists, every
  token `◯(e, i ↦ g)` of epoch `e` is recorded, `M i = some g`, and there is at most one per id;
  there is none of a later epoch. Tokens of an earlier epoch are valid: they are *stale*.
* **Finiteness** (`Ghost.Fin`): only finitely many names are in use. This gives a fresh name for
  a new ledger.
* **Assertions.** `gauth γ e M` owns `●(e, M)` at `γ`; `gfrag γ e i g` owns `◯(e, i ↦ g)` at `γ`.
  Neither owns bytes or knowledge. `up`, `emp`, `known` and the byte assertions own no ghost
  state.

`Holds m r rF` additionally requires `Ghost.Ok r.gh rF.gh`: the sum of the two ghost states is
valid and finite. No primitive changes the ghost state: every primitive rule keeps
`r.gh`, so the existing proofs only pass the field along.

**Ghost updates** change only ghost state. `Upd P P'` says that every resource of `P` can be
replaced, without touching its bytes and knowledge, by one of `P'` that is compatible with every
frame the old one was compatible with (Iris's frame-preserving update). `FTriple.upd` applies
one to a precondition, `FTriple.upd_post` to a postcondition, and `Upd.frame` frames one. The
ledger's updates:

| update | from | to | why it is frame-preserving |
|---|---|---|---|
| `Upd.alloc` | `emp` | `∃ γ, gauth γ 0 GMap.empty ⋆ epTok γ 0 1` | `Ghost.Fin` gives a name no frame uses |
| `Upd.issue g` | `gauth γ e M` with `M i = none` | `gauth γ e (M.set i g) ⋆ gfrag γ e i g` | the frame holds no token for `i`: `M` does not record it |
| `Upd.retire` | `gauth γ e M ⋆ gfrag γ e i g` | `gauth γ e (M.set i none)` | the frame holds no other token for `i` |
| `Upd.reassign g'` | `gauth γ e M ⋆ gfrag γ e i g` | `gauth γ e (M.set i g') ⋆ gfrag γ e i g'` | `retire`, then `issue` |
| `Upd.bump` | `gauth γ e M` | `gauth γ (e+1) GMap.empty ⋆ epTok γ (e+1) 1` | the frame holds no token and no part of an epoch token of a later epoch; its tokens of epoch `e` become stale |

A token of the current epoch names a recorded grant (`gfrag_mem`, as a triple rule `FTriple.mem`:
`gauth γ e M ⋆ gfrag γ e i g` gives `M i = some g`, by validity). Fresh ids: an invariant keeps
`M` finite (`GMap.Fin`, kept by `set`), and `GMap.Fin.fresh` gives an unused id.

### Epoch tokens

Each epoch of a ledger has **one whole token** `epTok γ e 1`, a fractional resource
(`epTok_add`: `epTok γ e (q + q') = epTok γ e q ⋆ epTok γ e q'`; `epTok_zero`: the empty part is
`emp`). It is minted with its epoch and nowhere else: `Upd.alloc` gives epoch `0`'s, `Upd.bump`
gives epoch `e + 1`'s. Validity (`GCell.EpOk`, under an authority of epoch `e`) bounds the parts of
every epoch's token by one in sum and forbids parts of a later epoch, so the frame of a bump
holds nothing of the new token and the minted whole is the only one. Hence `gauth_epTok_le`:
next to the authority, a part `q` held anywhere is at most `1`, and holding the whole token means
that nobody else holds a part of it. Tokens of old epochs stay valid and are useless, like stale
grant tokens. `EUpd.dropEp` forgets a part (it owns no bytes and no knowledge).

What it is for: an allocator that **takes a part of the token with each grant and gives it back
with the grant** learns from the whole token that it has no outstanding grant. The arena's
`reset` needs exactly that (`docs/alloc-arena.md`, reset: every node goes back to the child,
whose `free` takes the node's whole region, so no client may still own bytes in one). The part
travels as the allocator's fee (`FAllocInv.fee`, §The fee of a grant). Next to the authority, the
whole token and any other part of it leave that part empty (`gauth_epTok_whole`). A counted or
non-fractional token would not do: a whole token held by the allocator for each grant is
vacuous (the client cannot produce `epTok e 1` at reset while the allocator holds a part), and a
part the client can detach from its grant lets a client drop a grant and still show the whole
token.

### Use by an allocator with reset

An allocator whose `own` holds a ledger `γ` uses the invariant family
`I e := { own := own' e, tok p n … := ∃ i, gfrag γ e i (p, n) ⋆ … }` indexed by the epoch:

* `own' e` holds `gauth γ e M` and relates `M` to its state, e.g. "no node ⇒ no grant". A fresh
  allocator starts at `gauth γ 0 GMap.empty` (`Upd.alloc`). With `gfrag_mem`, a token of epoch
  `e` names a grant of `M`, so the allocator has a node: O-A is no longer a premise.
* The token names the region: `granted p k bs` holds a token for `(p, bs.size)`. A client can only
  have one for a region that this allocator granted in this epoch, so a `free`, `resize` or
  `remap` of a foreign slice (or of a slice of another length) has no precondition to stand on: it
  is a permission violation, not a case the allocator's code has to survive.
* `alloc` issues (`Upd.issue` under a fresh id), `free` retires (`Upd.retire`), and a successful
  `resize` re-points the grant at the new length (`Upd.reassign`).
* `reset` is specified as `{own' e ⋆ (the bytes of every grant)} reset {own' (e+1)}`, by
  `Upd.bump`. Every token of epoch `e` that the client still holds is stale afterwards. A stale
  token is useless: `FAllocSpec … (I e)` needs `own' e`, which no longer exists (the authority is
  exclusive and now at epoch `e + 1`), and `FAllocSpec … (I (e+1))` needs a token of epoch `e+1`.
  A use after a retaining reset is therefore a permission violation twice over: the client no
  longer owns the bytes, and its token belongs to a dead epoch.

Nothing in the ledger is specific to arenas: any allocator with a reset (a pool, a stack
allocator's `freeAll`) can take the same family, and a named token is also what a `deinit` that
requires every grant back needs. The `FixedBufferAllocator` is the second instance
(`ResetLedger`): the library's bump family (`Zig.bumpInv.ledger`, `ZigLean/Sep/Inv/Bump.lean`), whose
reset for the translated code is `FBA.freset_spec` (`tests/roadmap/alloc-fba/AllocFba/Full.lean`).

### Why named grants with epochs

* **Revocation needs epochs.** In a frame-preserving logic, an update cannot invalidate a
  resource held by the frame. With a plain authoritative map (`●M`, tokens `◯(i ↦ g)`) a reset
  must collect every token. With epochs, the bump leaves the frame's tokens valid but stale, so a
  reset needs only the bytes back (which it needs anyway), not the tokens.
* **Named, not counted.** A counted token (`●(e, n)`, `◯e`) says only that some grant of the
  epoch is outstanding. It can then come with any slice the client owns, so a `free` of a foreign
  slice would have a precondition, and the allocator's code would have to handle it (the arena
  turned such a slice into junk). Naming the region makes the token the proof that this exact
  region was granted, as `std.mem.Allocator`'s contract requires.
* **Ids, not a set of regions.** The map is keyed by a grant id rather than being a set of
  regions, so issuing needs only an unused id (`GMap.Fin.fresh`), not a proof that the new region
  differs from every outstanding one, which would need disjointness facts about memory that
  clients hold.
* **Alternatives.** A per-allocator `Prop`-valued "issued" knowledge is monotone and cannot be
  revoked. Putting the ledger into `Mem` (a model of the allocator) is ruled out by the
  principle that only the OS primitives are trusted. Iris's general cameras would subsume the
  ledger; one fixed camera keeps the algebra small (no step-indexing, no higher-order ghost
  state), at the cost of adding a camera when another proof needs a different one.

## Concurrency (RC11 approximation, `ZigLean/Conc`)

**D4 decision (2026-10-18): seen floors and framed views.** The native full-state
relation preserves the stepping thread's observed message id exactly at wholly
framed atomic locations, including injective reindexing (`AMap.own`). This follows
from no access to the frame; coherence alone permits observations to advance.
Actual word operations supply their floor, freshness and result-position facts
through the existing rules, without a new environmental premise or judgment.
See [sep-threads.md, “Seen floors and frame locality”](sep-threads.md) for the
model argument, standards references and necessity/advancing-read controls.

* **Ownership by threads** (`Mem.Owns`; the legacy `Owned` of the deleted `Conc/Csl.lean`) was
  about legacy heaps. It carried over by putting `FHeap`s in the parts (`FOwned`,
  `Thread/ThreadOwned.lean`). A thread's part then owns its constraints too,
  so an atomic op of thread `t` on its own word keeps another part's constraints (`holds_after`
  generalises: the new location covers only `t`'s bytes). With several threads a retire can
  throw `.unspecified` (a racing access to the old location); a concurrent rule needs the
  constraint `(o, n)` over its word, as `apts` has.
* **Knowledge is thread-independent.** `KMono` holds for every step of every thread (spawn, join,
  futex and atomic ops do not touch block addresses). So `known` facts are stable under the rely
  and can live in any thread's ghost value or in `Proto.inv`. This is the Iris notion of a
  persistent proposition.
* **Block addresses stay across every thread step** (maintainer decision 2026-11-05, audit
  finding S6, ledger row `fstepin-addrs`): the step-level form of `KMono`'s address facts above.
  The thread step relation `FStepIn` has the field `addrs : m.SameAddrs m'`: every block of `m`,
  also one of the frame, exists in `m'` at the same address. The model never moves a block: a
  write, `free`, an unmap or an in-place resize changes only bytes, `live` or `kind`, and every
  `addr :=` is a new block (`Mem.afterAlloc`, a mapping, a moving `mremap`). So everything read
  from addresses, `addrIn` and the futex keys, is stable under every `FStepIn` of the rely
  (`Mem.SameAddrs.addrIn_eq`). Counterexample to the old relation (only
  `m.blocks.size ≤ m'.blocks.size`): a frame step that moves block `b'` (a nested lock's word,
  outside the frame) satisfies every other field, and a lock invariant that names `b'`'s futex key
  (`LockWord.nest`) is false after it. Rejected alternative: a word-address field in each
  protocol object (`LockWord`, `FCond`, `FSem`, `FEvent` would each repeat it).
* **Shared atomic words** (`Conc/Base/Word.lean`: `Word.Ok` requires "no other location overlaps").
  This is the constraint `(o, n)` for a word that no thread owns. The full-state version keeps the word in the
  protocol invariant as `apts` contents with tag `some (o, n)`.
* **A process-shared PageAllocator** then has `Proto.inv ⊇ ∃ v, hint ↦ₐ v ∗ addrOf v …`, and each
  thread's `alloc` is a `WP` proof that opens the invariant around the `unordered` load and the
  `cmpxchg`. The sequential `AllocSpec` below is the special case of one thread.
* **Race footprints.** Owning tags does not change `recordAccess`. Atomic accesses never race with
  each other (`racePair`), and plain accesses to a word in `inv` are excluded by ownership.

## Comparison

* **Iris / HeapLang**
  * Atomics are ordinary `l ↦ v` (sequentially consistent), shared through invariants.
  * Freed locations are never reallocated, so the persistent `meta l N x` (gen_heap) survives
    deallocation. This is the same argument as for our `known b A`.
  * Persistent propositions (□) are duplicable and stable, like `Know`.
* **iRC11 / ORC11 (Iris for RC11)**
  * Separate atomic points-tos (`l ↦at h`, with histories) next to non-atomic `l ↦ v`, with
    conversion rules. Mixed-size access is excluded by typing.
  * Here the model really has a mixed-size failure, so the layout must be owned. The byte tag is
    the minimal ghost state for it.
* **VST / CompCert**
  * Atomics use `atomic_loc` / `atomic_int_at` resources.
  * Comparing or casting a dangling pointer is undefined (`valid_pointer` side conditions), so VST
    never needs dead-block metadata.
  * Zig defines `@intFromPtr` of a dangling pointer, so we need it.
* **CN / VIP**
  * The VIP provenance model (PNVI-ae-udi) keeps an allocation table whose entries outlive the
    allocation. Integer–pointer casts and comparisons consult it.
  * Our `known` is the logical view of that table: per block, address only, monotone.
* **RefinedC (Caesium)**
  * `loc_in_bounds l n` is persistent knowledge about an allocation's bounds, separate from
    ownership. This is the same split as `known` (address knowledge) versus owned bytes.

## Migration impact on existing Sep proofs

1. **Nothing breaks now.** The prototype is new modules; no existing statement changes.
2. **Legacy rules lifted unchanged** (until the bridge was deleted, §The bridge from the legacy
   layer) through `FTriple.ofTriple` and `Tame`. Every generated
   plain-memory primitive is `Tame`, and `Tame` is closed under `bind`. Loops need a `Tame` for the
   fixpoint, by `loop` induction like `loop_spec_mm`. That is mechanical, but not done here.
3. **Staging** (status on `codex/alloc-p4b-page`):
   1. Done (`Logic.lean`): `FTotalTriple` (`FTriple` and `FReturns`) with its structural rules,
      `FTotalTriple.ofTotal` (lifting a legacy `TotalTriple` of a `Tame` program; deleted since,
      §The bridge from the legacy layer), and `FLogic`,
      the `Logic` record over full-state assertions (`FLogic.partial`, `FLogic.total`). The modules
      stay proof-only like the rest of `ZigLean/Sep`, so they are not added to `ZigLean.lean`.
   2. Done (`AllocSpec.lean`, `Tame.lean`): `FAllocSpec` over `FAllocInv` (next section).
      `FAllocSpec.ofTotal` turned a legacy total `AllocSpec` into a full one
      (`AllocInv.toFull`). The `Tame` lemmas cover normalized generated code (`fsym_norm`), and the
      OS mappings (`Os.mmap`, `munmap`, `mremap`) are `Tame`. (`FAllocSpec.ofTotal` is gone with
      block extents; the FixedBufferAllocator's `FBA.fallocSpec` is now a native full-state proof,
      `tests/roadmap/alloc-fba/AllocFba/Full.lean`, with the rules of `ZigLean/Sep/Mem/Ops.lean`.) The page
      allocator's `free`, `resize` and `remap` are proved against it
      (`tests/roadmap/alloc-translated/PageSpec.lean`), and its `alloc` for alignments up to a
      page (`PageAlloc.lean`, `docs/alloc-page.md`; larger alignments: O5). The wrapper contracts (`ZigLean/Sep/Alloc/Wrappers.lean`) and the FBA
      client (`tests/roadmap/alloc-fba/AllocFba/`) are now over `FAllocSpec`; the legacy
      `AllocSpec` left with the legacy layer ([legacy-retirement.md](legacy-retirement.md)).
   3. Done (`Disjoint.lean`, `Triple.lean`, `Tame.lean`): `LiveDisjoint` in `FSeq`, `LDMono` in
      `Tame`, `Holds.apart` and `FTriple.apart`.
   4. Superseded: the legacy `Triple` was deleted, not aliased
      ([legacy-retirement.md](legacy-retirement.md)). The plan was: once everything uses `FTriple`, fold the tag into `Cell` and make `Triple := FTriple`. Every
      `bytesAt`-based lemma keeps its statement, because tags are "any" under `up`.
4. **Cost.** The atomic rules took about 500 lines (`Atomic.lean`) on top of the existing
   `Conc/Lemmas` run lemmas (`atomicLoadAt_ok`, `locIdx_found`, …). A `cmpxchg` rule follows the
   store's pattern (`casPrep` at choice 0 reads the newest message; on success, `insertM` at the
   end), and was not mechanised.

## Concrete changes `AllocSpec` needs

This builds on the FBA branch's O2 shape (`codex/alloc-translated-p4-fba` 02a845e5):
`AllocInv.tok : Ptr → Nat → Nat → Nat → Nat → BlockKind → Assn`, and
`granted I p k bs := ∃ A S K, regionIn p A S K (2^k) bs ∗ I.tok p bs.size k A S K`.

1. **Assertions become full-state.**
   * `AllocInv.own : FAssn` and `tok : … → FAssn`.
   * `granted I p k bs := ∃ A S K, up (regionIn p A S K (2^k) bs) ⋆ I.tok p bs.size k A S K`.
   * Regions keep their legacy definitions under `up`, so the region library and the wrapper
     proofs carry over (planned through `ofTriple`, which is deleted; they are migrated to native
     full-state proofs instead).
2. **The logic.** Make `Logic.T` range over `FTriple`/`FTotalTriple`. `Logic.congr` quantifies
   over `FSeq` memories.
3. **PageAllocator (O1, O3).**
   * `I.own := ∃ h a, apts addr_hint h ⋆ hintKnown h a`. Here `hintKnown` is `addrOf` for the
     hint pointer, plus `⟪h's address ≡ 0 mod page⟫`, which discharges the `@ptrFromInt`
     alignment check.
   * At program start `addr_hint` is `null` with tag `none`.
   * `alloc`'s `cmpxchg` keeps `I.own` with the new mapping's `known` (taken by `know_intro`
     from the fresh mapping before it is granted).
   * `free` keeps `I.own` unchanged (it owns only knowledge of the mapping).
   * With pointer-valued atomics, `apts` gets a `Ptr` variant.
4. **PageAllocator (O2).**
   * `tok p n k A S K := ⟪K = .mapped p.off ∧ S = p.off + alignUp n P ∧ P ∣ A⟫ ⋆ up (regionIn (p.add n) A S K 1 tail)`.
   * The tail ownership pins the mapping size. When the tail is empty, the pure facts `S` and
     `K` pin it, which closes the `munmap`-prefix counterexample.
5. **FixedBufferAllocator.** Drop the pin byte. Put `known buf A` in `I.own`, and prove
   `@intFromPtr(buffer.ptr + end_index)` by `FTriple.ptrAddr`.
6. **Overlap checks.** Use `Holds.apart` / `FTriple.apart` (with `LiveDisjoint` from placement)
   instead of the placement premise.
7. **Size bounds.** These come from the upstream bugs in `docs/alloc-page.md`. Add the
   preconditions `len + 2^k ≤ 2^64 - P` for `alloc` and `n + P - 1 < 2^64` for `resize`/`remap`.

Items 1, 2, 4 and 7 are done (`FAllocSpec`, `PageSpec.tok`, `PageSpec.legacy.fits`). Item 5 is
not needed for the lifted FBA proof, which keeps its pin byte. Item 3 is done for alignments up to
a page (`PageAlloc.own`). Item 6's rule exists (stage 3); the FBA proof still uses its premise.

## Limits

* Atomic rules are sequential (choice 0). `Atomic.lean` has load and store of 64-bit integer
  words; `AtomicPtr.lean` has the pointer-valued points-to `aptsE`, the `unordered` load
  (`FTriple.atomicLoadUnorderedEnc`) and the strong pointer `cmpxchg` that succeeds
  (`FTriple.cmpxchgPtr`). `AtomicRules.lean` adds RMW (`atomicRmwW`, `atomicRmwAsW`), pointer
  `.Xchg` and weak pointer `cmpxchg` (`atomicXchgPtrW`, `cmpxchgWeakPtrW`) and `unordered`
  loads and stores (`atomicLoadUnorderedW`/`AsW`, `atomicStoreUnorderedW`/`AsW`/`EncW`), all on any
  owned word. `Seq.lean` reads a one-thread scheduler run
  with the oracle `0` as a `MemM` program (`Sched.run_eq_seqRun`, for a `ThreadFree` function).
* `FTriple.ptrFromAddr` frames everything but says nothing about the result's provenance: an
  ambiguous address gives `⟨none, n⟩` (O4 fix), so a proof that dereferences the result needs
  its own argument that one block covers the address.
* `Tame` for loops and calls (`loop`, `callM`) is not proved. The lifting theorem is per program.
