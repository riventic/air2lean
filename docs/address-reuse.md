# Address reuse and provenance contracts (M05)

A real allocator reuses the address of a freed block. In the model, every block's address is the
placement's (`Mem.place`, [address-placement.md](address-placement.md)), which may be a freed
block's address. This page states why lifetime proofs do not depend on fresh addresses, and the
separate contract for programs whose behavior depends on addresses.

The short answer: lifetime safety does not depend on fresh addresses. A pointer is a block id and
an offset. Block ids are never reused. Every liveness check (`Mem.access`, `free`, `rawFree`,
`poisonFree`) looks up the block id, never an
address. Addresses matter only for the operations that observe them: `@intFromPtr`,
`@ptrFromInt`, pointer order and address equality, the alignment check and the `@memcpy`
overlap check.

## Reuse is a placement

The placement oracle `Placement.propose : BlockId → Option Nat` proposes an address for each new
block of every kind. The model takes it when Zig allows it (`Mem.placeOk`: nonzero, aligned,
below 2^64, disjoint from every live block). Dead blocks do not count, so the address of a freed
block is valid; so is an address adjacent to a live block. Otherwise the block goes past every
block (`Mem.top`). Because the oracle is an arbitrary function of the new block id, quantifying
over it covers every sequence of address choices that keeps live blocks apart, including "reuse
the most recently freed block" and "never reuse". `Placement.fresh` proposes nothing: the old
fixed layout, for running programs.

## What does not depend on fresh addresses

`ZigLean/Mem/Reuse.lean` states the lifetime rules for every reuse policy (the triples: the
full-state `FTriple.withPlacement`, `FTotalTriple.withPlacement` in `ZigLean/Sep/Mem/Ops.lean`; the
legacy `Sep/AddrReuse.lean` is deleted):

| Theorem | Statement |
| --- | --- |
| `afterAlloc_old` | An allocation, at any address, leaves every existing block (dead or live) unchanged. It never revives a freed block, even one whose address it takes. |
| `alloc_new_id` | The new block's id differs from every existing id. |
| `access_stale` | Use after free: after a free and any sequence of allocations at any addresses, an access through the stale pointer throws `.illegal`. |
| `free_stale` | Double free: a free of a dead block throws `.illegal`, also when a live block now has its address. |
| `FTriple.withPlacement`, `FTotalTriple.withPlacement` (their legacy forms left with the legacy layer, [legacy-retirement.md](legacy-retirement.md)) | Every separation-logic triple holds from a memory with any placement and provenance mode that keeps the threads' stack reserves (no stack budget, or an address space at least as large: `m.NoStack ∨ m.place.addrLimit ≤ σ.addrLimit`). |
| `reuse_witness`, `reuse_stale_load` | Reuse does happen: block 1 gets block 0's address, and a load through block 0's pointer still throws `.illegal`. |

`alloc_run` and the other `*_run` rules of `ZigLean/Sep/Base/` (the legacy `Triple`,
`TotalTriple` and `rawAlloc_run` left with the legacy layer) hold for every `Mem` with the single-thread invariant (`Mem.Seq`), which says nothing about
addresses. `alloc_run_core` holds for every address the block gets, and its heap is per block
id. So every client proof built from these rules over an arbitrary `Mem` also holds under every
placement, without change: for example `Proofs/Lists`. `Proofs/Lists/Client.lean` (the client of `tutorials/memory-safety`) proves its headline client
in the full-state logic for every allocator that meets the contract and every `FSeq` memory,
so for every placement (no use after free, no double free, no leak).
`tests/roadmap/alloc-translated/ListsPage.lean` shows, over the translated `PageAllocator`, that
its double-free and use-after-free clients still throw `.illegal` when a second mapping reuses the
freed page's address (`reuse_happens`, `doubleFreeReuse_unsafe`, `useAfterFreeReuse_unsafe`): the
stale pointer names the dead block, not the live one at its address.

## Audit: where the model uses addresses

| Place | Uses | Under every placement |
| --- | --- | --- |
| `alloc`, `Mem.addGlobal` (`Mem.newAddr`) | the placement's address, else `alignUp Mem.top align` | any valid address, also a dead block's |
| `Mem.access` | alignment `(blk.addr + off) % align` | `placeOk` gives only the declared alignment |
| `ptrAddr` (`@intFromPtr`), `ptrLt`, `ptrLe`, `ptrEqAddr`, `ptrIsNull` | the block's address | a dead and a live pointer can have the same address: address-sensitive |
| `ptrFromAddr` (`@ptrFromInt`) | the block whose range covers the address | ambiguous when two blocks cover it (below) |
| `Mem.mappingRoom` (in-place growth of a page mapping) | the grown range is clear of every other live block | growth succeeds or fails with the placement |
| footprint, `Io.Group` table | block id and offset (`Ptr`) | unaffected: keyed by provenance |
| futex waiters | the futex key: numeric address and domain (`FutexKey`, `Mem.keyAt`) | a word placed at a freed word's address has its key, so a wake there reaches the freed word's waiters, as on Linux; protocols keep their words live, so their keys stay apart (`Mem.keyAt_ne`) |

| Lemma | Address use | Status |
| --- | --- | --- |
| `alloc_run`, `rawAlloc_run`, `Lists.alloc_run` | "the new block's range is clear of every live block" (`Mem.newAddr_clear`) | true under every placement; no order |
| `Lists.Append.append_spec` (`Proofs/Lists/Append.lean`, every allocator) | the `@memcpy` overlap check of `ensureTotalCapacityPrecise`, on two grants of the allocator | the grants are disjoint; no order |
| `alloc_ok` (`ZigLean/Conc/Lemmas.lean`) | the new block id and `Mem.afterAlloc` | every placement |

The concurrent proofs (`Proofs/Atomics`, `Proofs/Sync`, `Proofs/Threadsync`, `Proofs/Iogroup`,
`Proofs/Threads`) start from `mem0 σ` and hold for every placement `σ`.

## Stale integer addresses

An integer from `@intFromPtr` carries no provenance. Under reuse, the address of a freed block
can also be the address of a live block. When one block covers an address, `ptrFromAddr` gives its block (dead or alive). When
more than one block covers it (a reused address, or one block's end and an adjacent block's
start), `AllocPolicy.provenance` decides:

* `.strict` (the default): the provenance-free pointer `⟨none, n⟩`. The stale integer does not
  silently gain the new block's provenance: the model does not know whether the integer came
  from the old block or the new one, so it picks neither. The pointer keeps its address
  (`@intFromPtr` gives `n` back, `==` compares it by address), but every access through it, and
  every offset other than zero, is `.illegal`. The conversion itself never fails, so a proof
  need not exclude the case: the covering blocks may belong to the frame or be dead, and no
  precondition can rule them out (`docs/alloc-page.md`, O4).
* `.liveBlock`: the **address-sensitive contract**. The program declares that an address
  recovers the provenance of the live block that covers it. Live blocks never share an address
  (`Mem.addrFree`); at the boundary of two adjacent live blocks it takes the one that contains
  the address. A program that declares it asserts that each integer
  it converts belongs to that block, also a stale one. This is the PNVI-style choice of C. If
  none of the covering blocks is live, the pointer has no provenance, as under `.strict`.

Kernel checks (`ZigLean/Mem/Reuse.lean`) run the program "allocate `p`, keep `n = @intFromPtr(p)`,
free `p`, allocate `q` (reusing the address), store 7 in `q`, load through `@ptrFromInt(n)`":

| Memory | Result | Theorem |
| --- | --- | --- |
| reuse, `.strict` | `.illegal` (no provenance); the naive argument "`n` is `q`'s address, so the load reads 7" is not a theorem | `stale_int_strict` |
| reuse, `.strict`, `@intFromPtr(@ptrFromInt(n)) == n` | true | `stale_int_roundTrip` |
| reuse, `.strict`, `@ptrFromInt(n) == q` | true (address comparison) | `stale_int_eq` |
| reuse, `.liveBlock` | 7 | `stale_int_liveBlock` |
| `Placement.fresh` | `.illegal` (`n` recovers dead `p`) | `stale_int_fresh` |

`tests/roadmap/address-reuse/Check.lean` adds runtime regressions. A proposal is refused over a
live block, when misaligned, when 0 and past 2^64; an adjacent, lower or far address is taken.
Stack blocks are placed the same way. (A translated allocator's slices lie in the blocks it gets
from its child or the OS, so an arena's reuse after a reset is the child's: the
`FixedBufferAllocator`'s end index or `mmap`'s placement; `tests/roadmap/alloc-arena`.)
Use after free and double free of `malloc` and `mmap` memory stay `.illegal` under reuse. The one-past
address of a dead block that a live block starts at is ambiguous (no provenance under
`.strict`). An address with one covering block keeps that block's provenance; a dead block
alone still recovers its own dangling provenance.

## Separate contracts for address-sensitive programs

A program whose result depends on addresses needs its own contract. The lifetime theorems above
do not give it one:

* `@ptrFromInt` of an address that two blocks cover: a pointer without provenance (accesses
  `.illegal`) unless the program declares `ProvenanceMode.liveBlock`. A proof under `.liveBlock` holds only for programs that make that
  declaration.
* Address equality and order (`ptrEqAddr`, `ptrLt`, `ptrLe`, hashing `@intFromPtr`): a stale
  pointer can compare equal to a live one. A proof that uses the result of such a comparison
  must quantify over the placement.
* The `@memcpy` overlap check uses only the clearance of live blocks (`Mem.newAddr_clear`), which
  every placement keeps.

## Limits

* The race check is keyed by block id. A dead block's footprint entries never race with a new
  block at its address. This follows the model's view that `free` and the next allocation are
  ordered by the allocator. For the SC order that edge counts (ORD-07): a thread whose new block
  reuses an address that a thread off the SC order had freed leaves it (`Mem.dirtyFree`).
* No claim is made about the native allocator's actual addresses.

## Checks

```sh
bash tests/roadmap/address-reuse/check.sh   # kernel theorems (no sorryAx), runtime regressions
lake env lean tutorials/memory-safety/Main.lean
bash tests/roadmap/alloc-translated/check.sh  # ListsPage.lean: the refuted clients under reuse
```

Premise: [ALC-08](premises.md#alc-08).
