# The generic allocator specification (`AllocSpec`)

Status: proof-only modules, not imported by `ZigLean.lean`. Phase P3 of the translated
allocator plan: allocators are translated from their real Zig code and proved from a trusted
base of `posix.mmap`/`munmap`/`mremap` only. `AllocSpec` is the contract between the two
halves: every allocator is proved to satisfy it, and every client of `std.mem.Allocator` is
proved once from it.

| Module | Contents |
|---|---|
| `ZigLean/Sep/Base/Alloc.lean` | `RawVTable`, `VTableFns`, `keepsPrefix` (vocabulary of both specifications) |
| `ZigLean/Sep/Base/Region.lean` | region permissions and their algebra |
| `ZigLean/Sep/Base/Ops.lean` | ownership facts for `@intFromPtr`, pointer `<=` and pointer formation, read-only and explicit-block `pts`, coverage |
| `ZigLean/Sep/Base/Norm.lean` | normalizing generated code (`MM σ` bodies) to `MemM` programs (lemmas of `fsym_norm`) |
| `ZigLean/Sep/Alloc/AllocSpec.lean` | `FAllocSpec`, `FAllocInv`: the specification in the full-state logic |

CI builds the vocabulary (`Allocator vocabulary`). The legacy `AllocSpec` (`Logic`, `AllocInv`,
`granted`), the hand-written wrapper semantics `Wrap.*`, their contracts and the legacy vtable
dispatch were deleted with the legacy layer (L6 stage D-b, `docs/legacy-retirement.md`); the
sections below that name them describe the design `FAllocSpec` carries over. The translated
`FixedBufferAllocator` instance of `FAllocSpec`, the generated wrappers' contracts and a proved
client are in `tests/roadmap/alloc-fba` (`Translated FixedBufferAllocator against FAllocSpec`).

## Statement

**Regions.** `regionIn p A S K a bs` owns exactly the bytes `bs` at `p` inside one writable block
(address `A`, size `S`, kind `K ≠ .constGlobal`), and the address of `p` is a multiple of `a`.
`region p a bs` hides the block. Unlike the whole-block assertions of the legacy model, a
region can be any byte range of a block: a fixed buffer hands out sub-ranges of its buffer,
a page allocator a prefix of a mapping.

**Logics.** `Logic` packages a Hoare logic over `MemM` with its structural rules
(`ofTotal`, `conseq`, `frame`, `bind`, `ex`, `lift`, `congr`). `ofTotal` lifts a total triple
of a program that keeps the atomic layout and every block's address (`Tame`; every
primitive of generated plain-memory code is). `Logic.partial` is `Triple` (a diverging call
satisfies every triple), `Logic.total` is `TotalTriple`; both are `Logic.Sound` (their triples
are partial triples). Every result below is stated for an arbitrary `L`. (The full-state
embedding `FLogic.legacy` was removed with block extents: an `up` cell no longer pins its
block's size, so it is not a `Logic`; `docs/sep-full-state.md` §Block extents.)

**The vtable.** `RawVTable` is the semantics of the four `std.mem.Allocator.VTable` entries
(Zig 0.16.0), each taking the context pointer `ctx` (`Allocator.ptr`), the alignment as the
`log2` value `k` of `mem.Alignment` (byte alignment `2 ^ k`) and `ret_addr`:

```lean
structure RawVTable where
  alloc  : Ptr → BitVec 64 → Nat → BitVec 64 → MemM (Option Ptr)            -- ?[*]u8
  resize : Ptr → Slice → Nat → BitVec 64 → BitVec 64 → MemM Bool            -- bool
  remap  : Ptr → Slice → Nat → BitVec 64 → BitVec 64 → MemM (Option Ptr)    -- ?[*]u8
  free   : Ptr → Slice → Nat → BitVec 64 → MemM Unit
```

**The invariant.** `AllocInv` has `own : Assn`, the allocator's state and the memory it has
not handed out; `tok : Ptr → Nat → Nat → Nat → Nat → BlockKind → Assn`, its evidence `tok p n k
A S K` that it issued the `n`-byte region at `p` with alignment `k` from the block with address
`A`, size `S` and kind `K`; and `fits : Nat → Nat → Prop` (default: every request), the requests
within its arithmetic range. `granted I p k bs := ∃ A S K, regionIn p A S K (2 ^ k) bs ∗
I.tok p bs.size k A S K`. The token is needed because a free (resize, remap) of memory that the
allocator did not issue is illegal in Zig even when the caller owns those bytes. It is an
assertion, so it can be a pure fact (the region lies in this buffer) or own memory (the rest of a
page mapping); it sees the region's block so that it can pin which block a free releases (a page
allocator unmaps the whole mapping: obstruction O2 of the PageAllocator work).

**The contract.** `AllocSpec L vt ctx I`:

| entry | precondition | postcondition |
|---|---|---|
| `alloc ctx len k ra`, `0 < len`, `k < 64`, `I.fits len k` | `I.own` | `null`: `I.own`; `p`: `I.own ∗ ∃ bs, ⌜bs.size = len⌝ ∗ granted I p k bs` |
| `resize ctx s k n ra`, `0 < n`, `I.fits n k` | `I.own ∗ granted I s.ptr k bs`, `s.len = bs.size > 0` | `true`: `I.own ∗ ∃ bs', ⌜bs'.size = n ∧ keepsPrefix bs bs'⌝ ∗ granted I s.ptr k bs'`; `false`: unchanged |
| `remap ctx s k n ra`, `0 < n`, `I.fits n k` | same | `null`: unchanged; `q`: `I.own ∗ ∃ bs', ⌜bs'.size = n ∧ keepsPrefix bs bs'⌝ ∗ granted I q k bs'` |
| `free ctx s k ra` | same | `I.own` |

`keepsPrefix old new` is `new.extract 0 old.size = old.extract 0 new.size`: the common prefix
is kept, new bytes are unspecified. The contents of a fresh allocation are unspecified (the
wrappers make them undefined). `ret_addr` is unconstrained. A free consumes exactly the region
and its token; the allocator may keep the bytes (an arena), reuse them, or give them back to
the OS, which `I.own` hides.

**What `free` tells about the freed pointer** (full-state contract, L4 2026-10-15, coordinator
decision (B)). `FAllocInv.freed : Ptr → FAssn` (default `emp`) is knowledge only
(`freed_pers`: no bytes, no ghost state), and `FAllocSpec.free`/`CAllocSpec.free` end in
`(I.own ⋆ I.fee φ) ⋆ I.freed s.ptr`. Each allocator proves its own `freed`: an allocator whose
`free` ends the grant's block (the page allocator: `munmap` of the whole mapping) may state that
the block is dead (`dead`, `docs/sep-full-state.md` §Why knowledge); the `FixedBufferAllocator`
and the arena keep `emp` (their `free` leaves the block live,
`tests/roadmap/lists-fba/ListsFba/NotDead.lean`). A client of the contract alone learns nothing
from it: it forgets it (`FAllocInv.freed_drop`, the forms `FAllocSpec.free'` and
`CAllocSpec.free'` with the old postcondition `I.own ⋆ I.fee φ`). Only a client that knows the
allocator reads it (the refuted clients of `tutorials/memory-safety`). An allocator with the
default `freed` proves the field from its old statement by `FAllocInv.free_of_emp` (or
`sep_emp`), so no allocator statement changes.

**The total contract** (engine-ledger row `conc-call-total`, [PR1485](https://github.com/riventic/air2lean/pull/1485)).
`CAllocSpec` states the entries as `CTriple`s, which are partial: an entry that never returns meets them.
The total contract is `CAllocSpec (vt.deadline d) ctx I`, the same structure about the entries with the
deadline `d` (`ConcM.deadline`): each returns within `d` of its own stops, whatever the other threads do
at them while the caller owns its part. The part includes the allocator's state `I.own`, from the call to
the return, so the contract does not cover a second call of the same allocator that runs between two stops
of the first one. That a stopped thread is resumed is the scheduler's business, not the contract's.

| rule | use |
|---|---|
| `CAllocSpec.ofRaw_deadline` | entries that are memory functions with total thread triples: `d = 0` |
| `CAllocSpec.dispatch_deadline` | calls through a vtable of the program |
| `CAllocSpec.solo_total` | a sequential caller: `FAllocSpec FLogic.total (vt.solo n)` for `d ≤ n` |
| `CAllocSpec.of_deadline` | the partial contract follows |
| `CTriple.no_deadline` | refutes it for a call that never returns |

`fsym` takes a callee's deadline off the caller's, both read as sums, so `5 * d` pays for five calls. A
client with stack slots owns their room (`cur t ⋆ sp t S D`): without a stack budget a push can fail
(STK-01). An entry that counts steps needs `unmetered`, not the whole plain mode.
`tests/roadmap/alloc-budget` has a wrapper, a client and a closed program with it.

Closure properties: `AllocSpec.toPartial` (an allocator in a sound logic is a partial one) and
`AllocSpec.congr` (an allocator whose entries have the same runs from every sequential memory
satisfies the same spec; this is how a translated allocator inherits a proof about its
unfolded step semantics).

## The wrappers

`Wrap.*` are the step semantics of the `std.mem.Allocator` wrapper functions over a
`RawVTable`, byte-level (an item type is its size and the log2 of its alignment). They follow
the code that the compiler emits for `lib/std/mem/Allocator.zig`, which is the ground truth.
(The legacy bridge that proved each generated wrapper equal to its `Wrap.*` is retired with the
legacy FBA client, L6: the generated wrappers' contracts over `FAllocSpec` are proved directly by
`fsym`, `tests/roadmap/alloc-fba/AllocFba/Wrappers.lean`.)

* Zero-length requests return the constant `zeroPtr (2 ^ k) = ⟨none, 2^64 - 2^k⟩` without a call
  (the translator's integer pointer constant `⟨none, addr⟩` is exactly this).
* `@returnAddress()` is read where the source reads it: first in `alloc`, `alignedAlloc`,
  `create`, `allocSentinel` and `realloc`, after the `@memset` in `free`, not at all for a
  zero-sized `create`/`destroy` or an empty `free`.
* `allocBytesWithAlignment` poisons fresh memory with `@memset(_, undefined)` and then checks
  the `@alignCast` of the result (`alignCast`) when the alignment is above 1.
* `free` poisons before `rawFree`, `destroy` does not; `free` of a sentinel-terminated slice
  absorbs the sentinel with an overflow-checked `len + 1` (`freeSentinel`).
* `dupe` and the copying path of `realloc` check the `@memcpy`: the lengths agree and the two
  address ranges do not overlap (two `ptrLe`, `copyChecked`).
* `allocSentinel` computes `n + 1` with an overflow check, stores the sentinel and reads it back
  when it slices `ptr[0..n :sentinel]`.

| theorem | contract |
|---|---|
| `allocBytes_spec`, `allocItems_spec`, `allocAdvanced_spec` | `I.own` ⇒ `.ok p`: `I.own ∗ owned I k p (replicate n undef)`; `.error OutOfMemory`: `I.own` |
| `allocSlice_spec` (`alloc`, `alignedAlloc`) | the same, as a slice of `n` items |
| `create_spec` / `destroy_spec` | one item; `destroy` consumes `owned` |
| `freeBytes_spec`, `free_spec`, `freeSentinel_spec` | `I.own ∗ owned I k s.ptr bs` ⇒ `I.own` |
| `copyChecked_spec` | the checked `@memcpy` between two regions with disjoint address ranges |
| `dupe_spec` | `I.own ∗ regionIn src` ⇒ a fresh copy of the (nonempty) source bytes, source unchanged |
| `allocSentinel_spec` | `n + 1` items, undefined but the last, which is the sentinel |
| `reallocAdvanced_spec`, `realloc_spec` | a slice of `size * n` bytes that keeps the common prefix, or `OutOfMemory` with the old slice unchanged |

Premises beyond `AllocSpec`, each a check in the generated code: `Wrap.Fits I n k` for every
request that reaches the allocator; for `realloc`'s copying path `GrantSep I k` (two grants have
disjoint address ranges: provable for an allocator whose token fixes the block, as the
`FixedBufferAllocator`'s does); for `dupe` `SrcSep` (the source's address range is disjoint from
every grant). The memory model does not give address disjointness of two live blocks (`Mem.Seq`
says nothing about addresses), so across blocks it is a placement fact that the client states.

`owned I k p bs` is `emp` for zero bytes and `granted I p k bs` otherwise. Each proof uses only
`AllocSpec L vt ctx I` and the `Logic` rules, so it holds for every allocator in both logics.

## Translated allocators: dispatch and the FixedBufferAllocator

A translated wrapper loads the function pointer from the `VTable` constant and calls it if it is
one of the program's allocator functions (`.illegal` otherwise). `dispatch impl fns vtp` is that
`RawVTable`; `dispatch_allocSpec : AllocSpec L impl ctx I → AllocSpec L (dispatch impl fns vtp)
ctx (I.withVTable vtp fns)` adds the read-only vtable (`vtR`) to the invariant.

`tests/roadmap/alloc-fba` proves `FBA.fallocSpec : FAllocSpec FLogic.total impl ctx (FBA.finv ctx N γ e)`
for the translated `std.heap.FixedBufferAllocator`, for every struct and buffer, over a generated
invariant (`AllocFba/Inv.lean`: the library's bump family, `ZigLean/Sep/Inv/Bump.lean`):
alignment padding (`alignPointerOffset` on the 64-bit address read from the block), out of
memory, the last allocation shrinking, growing and being given back, a non-last allocation
shrinking in place and leaking on free. Findings that shaped the specification:

* `alloc` computes `end_index + adjust_off + n` and `resize` computes `new_len - len + end_index`
  with overflow checks: a large request panics. Hence `FAllocInv.fits`
  (`FBA.fits`: `N.cap + 2^k + n ≤ 2^64`, the family's `Zig.bumpFits`).
* `alloc` with an alignment above 1 evaluates `@intFromPtr(buffer.ptr + end_index)` also when
  every buffer byte is lent out. The legacy invariant kept one byte of the buffer's block
  outside the buffer for it (`pin`); the full-state invariant holds a share of the block's
  extent instead, so no byte is pinned.
* `reset` makes every buffer byte free again: the reset ledger (`Zig.bumpInv.ledger`, `FBA.freset_spec`)
  takes the whole epoch token, so a caller that still holds a grant of the epoch has no
  precondition.

`AllocFba/Client.lean` proves a client (alloc, write, realloc, an allocation that does not fit,
free of the last allocation, reset, a fresh allocation) from these contracts only, walked by
`fsym` (`Client.client_spec`); `mutant.sh` shows that an `alloc` that does not advance
`end_index` fails the `FBA.fallocSpec` proof.

## Sanity instances and negative checks

* `Bump.allocSpec cap ctx buf : AllocSpec Logic.total (Bump.vtable cap) ctx (Bump.inv cap ctx buf)`:
  a bump allocator in the monadic style of generated code (state in memory, `ptrAddr` and
  `alignUp` for alignment, overflow-free capacity checks), with `noResize`/`noRemap` behaviour
  and a leaking `free`. The spec is satisfiable by an allocator that really allocates, and
  every wrapper contract follows for it (the `alloc` example).
* `Static.not_allocSpec`: an allocator that returns the same buffer on every `alloc` (a
  double issue) satisfies `AllocSpec` for no invariant that holds in some memory and admits a
  one-byte request (`I.fits 1 0`), even in the partial logic: the second grant would overlap the
  first.
* `trapFree_alloc_none`: if `free` traps, `AllocSpec` forces `alloc` never to succeed (for a
  request within `fits`): the `free` obligation is not vacuous.

## The region library for allocator proofs

`Region.lean` provides what the allocator proofs need beyond the spec:

* split and join: `bytesAt_append`, `regionIn_split`, `regionIn_join`, `regionIn_weaken`;
* the block of a region in a memory: `bytesAt_block`, `bytesAt_meta_eq` (two ranges of one
  block have the same block data) and `region_reveal`; `region_join_of_heap` rejoins a hidden
  granted region with the explicit range after it (a fixed buffer taking its last allocation
  back, a page allocator rejoining a mapping before `munmap`);
* `regionIn_carve`: padding, an aligned region and the rest of a free range (the bump step of
  `FixedBufferAllocator.alloc`);
* `regionIn_of_block`: a whole aligned block (a fresh `mmap` mapping) is a region;
* total triples for the byte operations of the wrappers: `memsetUndef`, `memcpy` between two
  regions, `storeItem`, `memmoveZero`; and `ptrAddr_regionIn` (Toy).

## What the other phases provide

* P1 (translator): the generated `mem.Allocator` wrappers and
  vtable entries as `MemM` functions; their contracts over `FAllocSpec` are proved by `fsym`
  (`tests/roadmap/alloc-fba/AllocFba/Wrappers.lean`).
  `@returnAddress()` is an oracle value: every contract here holds for every `ra`.
* P2 (posix model): `mmap` returns a fresh `.mapped` block as `bytesAt ⟨some b, 0⟩ A S K bs`
  with `A` page-aligned; `regionIn_of_block`, `regionIn_split` and `region_join_of_heap`
  convert between mappings and granted regions (`tok` of a page allocator owns the mapping's
  tail beyond `len`).
* P4 (PageAllocator), FixedBufferAllocator (done, `tests/roadmap/alloc-fba`): prove
  `AllocSpec Logic.total vt ctx I` for the translated vtable with an `I` describing the
  allocator's state; every wrapper contract then follows. For the page allocator this is
  impossible as stated (atomic locations and dead blocks are outside the heap, and `granted`
  hides the mapping's size): [alloc-page.md](alloc-page.md).
* Full-state restatement: `FAllocSpec` (`ZigLean/Sep/Alloc/AllocSpec.lean`,
  [sep-full-state.md](sep-full-state.md)) has the same entries and conditions over full-state
  assertions, and a grant also carries a share of its block's extent (`pshare`, the stronger
  contract of block extents), and `alloc` takes a fee `I.fee φ` that the grant's token records
  and `free` gives back (`emp` by default; [sep-full-state.md](sep-full-state.md) §The fee of a
  grant). The FixedBufferAllocator is proved against it natively
  (`FBA.fallocSpec`, `tests/roadmap/alloc-fba/AllocFba/Full.lean`: the invariant holds a share of
  the buffer block's extent, so no pin byte; it is a reset ledger, `Zig.bumpInv.ledger`, with the fee a
  part of the epoch token and `FBA.freset_spec` taking the whole token). The page allocator's `free`, `resize` and `remap`
  are proved against it, and its `alloc` for every alignment, total correctness
  (`PageAlloc.fallocSpec` on x86_64-linux, `PageAllocMacos.fallocSpec` on aarch64-macos,
  [alloc-page.md](alloc-page.md)).
  The full-state wrapper contracts (`FAllocSpec.toLegacy`, `LegacyTokens`,
  `ZigLean/Sep/Alloc/Wrappers.lean`) were removed with block extents (they went through
  `FLogic.legacy`, which is unsound there, `tests/roadmap/sep-full/BlockExtentsCX.lean`); the
  wrapper contracts are restated over `FAllocSpec` directly
  (`tests/roadmap/alloc-fba/AllocFba/Wrappers.lean`), and the FBA client is proved through them
  (`Client.client_spec`).

## Relation to the legacy models it replaces

* `Zig.Allocator` (a unit struct, deleted) over `rawAlloc`/`rawFree` (`ZigLean/Mem/Alloc.lean`)
  modelled one built-in heap; `AllocSpec` is parametric in the allocator, so a custom allocator
  needs no new model.
* `AllocPolicy` (failure indices, oracles, budgets) becomes unnecessary for
  translated allocators: failure is the `null` result that the spec always allows, and the
  OS-level failure oracle lives in the `mmap` model only.
* The M04 vtable contracts (the retired `ZigLean/Sep/RawAlloc.lean` over the hand-written
  `vtableAlloc`/`Resize`/`Remap`/`Free`, premise ALC-06; both deleted) needed
  whole `.heap` blocks and specific remap policies; `AllocSpec` states the same four entries
  over byte ranges for any allocator, proved rather than assumed.
* `.owned a` blocks and allocator identities (ALC-07) modelled arenas and fixed buffers by hand;
  both are deleted (the translated `FixedBufferAllocator` and `ArenaAllocator` replace them).
  With `AllocSpec` a foreign free is a missing token (a permission violation), and arena reset
  invalidation is a consequence of the translated arena's invariant.

## Retired claims

The hand-written allocator model's proof layer (`ZigLean/Sep/{Alloc, Owned, RawAlloc, Remap,
Sentinel, SentinelRealloc, OsMalloc, ArenaClient, AddrReuse, Cost}.lean`, the legacy `AllocSpec`
with `Wrap`, `Wrappers`, `Dispatch`, `Toy`) is retired (CLAUDE.md, "Trusted base"; Plan A, D2).
Every claim it makes is either **replaced** by a statement over translated allocators and
`FAllocSpec` in the full-state logic, or **retired** with the reason below. Retired claims are
about the hand-written model itself. Its executable checks are gone too, or run over translated
allocators ([allocator-model.md](allocator-model.md#the-removed-hand-written-models)).

**The wrapper contracts are stated on the generated wrapper code** (decision of the D2 lane). The
translated `std.mem.Allocator` wrappers dispatch through the vtable, so a contract on the
generated function is generic in the allocator: it holds for every invariant `I` whose vtable
entries satisfy their `FAllocSpec` triples (the entries are the rules of the vtable calls that
`fsym` walks to). `Wrap.*`, the hand-written step semantics of the wrappers, is not used: it is a
hand-written model of a std module (CLAUDE.md, "Trusted base"), and its bridge to the generated
code was a manual equality per program. A program-independent normal form would only be added
with an automatic bridge (one rule set per Zig version, applied by `fsym`); none is needed. Below,
`Alloc/Wrappers` is the library part (postconditions over `FAllocInv`, step rules for
`@returnAddress`, `@memset(_, undefined)` and the constants of the wrappers, the `@min`
and `keepsPrefix` facts of `realloc`) and the contracts
themselves are proved over the generated wrappers of `tests/roadmap/alloc-fba`.

| Legacy claim | Where | Status | Replacement or reason |
| --- | --- | --- | --- |
| `allocBytes_spec`, `allocItems_spec`, `allocAdvanced_spec`, `allocSlice_spec` (`alloc`, `alignedAlloc`) | `AllocSpec/Wrappers` | replaced | contracts of the generated `alloc`/`alignedAlloc` wrappers for every allocator invariant with the `FAllocSpec` entry triples (`Alloc/Wrappers`, `tests/roadmap/alloc-fba`) |
| `create_spec`, `destroy_spec`, `freeBytes_spec`, `free_spec`, `freeSentinel_spec` | `AllocSpec/Wrappers` | replaced | contracts of the generated wrappers over `FAllocSpec` |
| `copyChecked_spec`, `dupe_spec` (`GrantSep`, `SrcSep`) | `AllocSpec/Wrappers` | replaced | contracts of the generated wrappers over `FAllocSpec`; the address disjointness of the two ranges of the `@memcpy` follows from ownership (`MemFacts.regions_apart`, `Alloc/Region`: in one block by separation, in two blocks because live blocks lie apart, `Mem.FSeq`), so neither `GrantSep` nor `SrcSep` is a premise |
| `reallocAdvanced_spec`, `realloc_spec` | `AllocSpec/Wrappers` | replaced | contracts of the generated wrappers over `FAllocSpec` (remap in place or moved, else alloc, copy, free) |
| `allocSentinel_spec` | `AllocSpec/Wrappers` | replaced | contracts of the generated wrappers over `FAllocSpec` |
| `sep_from`, `tame_prim` (tactics), `sep_ex_right`, `sep_lift_right`, `Logic.of_pure`, `granted_ex*`, `ret_eq`, `sep_part` | `AllocSpec/Wrappers` | retired | proof glue of the legacy logic; `fsym` walks the wrappers |
| `AllocSpec`, `AllocInv`, `granted`, `Logic` (`partial`, `total`, `Sound`), `AllocSpec.toPartial`, `AllocSpec.congr` | `AllocSpec` | replaced | `FAllocSpec`, `FAllocInv`, `FAllocInv.granted`, `FLogic`, `FAllocSpec.toPartial`, `FAllocSpec.congr` (`Alloc/AllocSpec`, `Core/Logic`); `RawVTable`, `keepsPrefix` moved to `Sep/Base/Alloc` |
| `dispatch_allocSpec`, `vtR`, `AllocInv.withVTable`, `load_dispatch*` | `AllocSpec/Dispatch` | replaced | `CAllocSpec.dispatch` and the persistent vtable knowledge `vtR` (`Iface/Dispatch`, `Core/Const`); `VTableFns` moved to `Sep/Base/Alloc`; the legacy `dispatch` goes with `AllocSpec/Dispatch` (`Iface/Dispatch` has `CVTable.dispatch`) |
| `Bump.allocSpec` (a bump allocator satisfies the spec) | `AllocSpec/Toy` | retired (deleted) | a hand-written allocator; satisfiability is witnessed by translated allocators (`FBA.fallocSpec`, `PageAlloc.fallocSpec`, the arena) |
| `Static.not_allocSpec` (no double issue), `trapFree_alloc_none` (free is not vacuous) | `AllocSpec/Toy` | replaced (deleted) | the same negative checks over `FAllocSpec`, in every logic (`tests/roadmap/sep-full/AllocNeg.lean`: `Static.not_fallocSpec`, `trapFree_alloc_none`) |
| `alloc_no_triple_after_free`, `no_error_of_triple`, `run_of_errOf`, `alloc_args` (heap-only page-allocator obstruction and its proof helpers) | `alloc-translated/PageObstruction` | retired | the legacy statement and its argument are recorded in [alloc-page.md](alloc-page.md); its counterexample stays kernel-checked (`hinted_heap`, `alloc_hintedLost`, `alloc_hinted`), and the real-run executable guards are retained. The translated page allocator instead meets `PageAlloc.fallocSpec`, whose full-state invariant owns the hint's atomic word and the dead block's address knowledge |
| `FBA.allocSpec` (legacy, with the pin byte), `Bridge` (`Wrap.*` = generated wrappers), `Client.client_spec` | `tests/roadmap/alloc-fba` | replaced (done, deleted in L6) | `FBA.fallocSpec` (`Full.lean`, no pin byte); `Client.client_spec`, an `FTotalTriple` walked by `fsym` through the generated wrappers' contracts over `FBA.fallocSpec`, the initialized invariant and the reset contract; the stack room is an owned resource (`sp`), not a premise |
| `Triple.create`, `Triple.destroy` | `Sep/Alloc` | replaced (done, deleted in L5c) | `create_spec`, `destroy_spec` of the generated wrappers for every translated allocator (`tests/roadmap/alloc-fba/AllocFba/Wrappers.lean`); the `std` heap's rules are not restated (no rule for a hand-written allocator). The heap primitives under libc's `malloc`/`free` (OSM-02) get full-state rules, `FTotalTriple.rawAlloc`/`rawAllocZero`/`poisonFree` (`Mem/Block`), used by `Os/Malloc` only |
| `Triple.freeSentinel`, `create_run`, `rawAlloc_run`, `rawFree_run`, `poisonFree_run`, `heapBlock_access`, `newBlock` | `Sep/Alloc` | replaced (done, deleted in L8) | as the row above, and `freeSentinel_spec`. `Sep/Alloc` is deleted with its last legacy users, `Sep/Cost` and `Proofs/Lists/Cost` (L8) |
| `rawAlloc_eq`, `Mem.allocDenied` | `Sep/Alloc` | moved | to `ZigLean/Mem/AllocLemmas.lean`: the failure decision of a libc `malloc` attempt (OSM-02, `Os/Malloc`) |
| `AllocPolicy.asOracle`, `allocDenied_asOracle`, `rawAlloc_asOracle` (the finite policy as a failure oracle: M03) | `Sep/Alloc` | moved (done) | to `ZigLean/Mem/AllocLemmas.lean`: vocabulary of the memory model's policy (`Mem.allocPolicy`), which decides the OS primitives' failures too. For the translated allocators the same embedding is `mapDenied_asOracle` (`ZigLean/Os/MmapRun.lean`: every `mmap`/`mremap` of a `usize` length gets the same decision, OSM-01), and the executable regression runs the translated page allocator under list, oracle and cap policies with several failures in one run (`tests/roadmap/alloc-translated/AllocTranslated/Eval.lean`). A client's failure is the `null` that `FAllocSpec.alloc` always allows, so every client contract quantifies over it |
| `releaseAttempt_run`, `releaseAttempts_run` (one outcome per request, everything freed, every policy) | `Sep/Alloc` | replaced (done, deleted in L5c) | for every allocator that meets `FAllocSpec`, with every `OutOfMemory` and success outcome: the wrapper contracts (`alloc_spec`, `free_spec`, `create_spec`, `destroy_spec`, `tests/roadmap/alloc-fba/AllocFba/Wrappers.lean`) and the generic list client (`Lists.Alloc.push_spec`: a new node or `OutOfMemory` and the fee back; `freeAll_spec`: every node given back). The `std`-heap client `releaseAttempts` is deleted with its executable checks |
| `Lists.appendEach_run`, `appendEach_anyPolicy` (the `append` loop: one `ok` or `OutOfMemory` per value, the successful values appended, every policy; M03) | `Proofs/Lists/Policy` | replaced (done) | `Lists.Append.appendEach_spec` (`Proofs/Lists/Policy.lean`): the loop over the open translation's `append` for every allocator that meets `CAllocSpec` (over `append_spec`), so for every failure decision; a `CTriple`, as the contract is. `append_run` retires with `Proofs/Lists/Cost.lean` (L8) |
| `newSentinel`, `Triple.allocSentinel`, `allocSentinel_overflow`, `sentinelBytes_*` (M04) | `Sep/Sentinel` | replaced (done) | `allocSentinel_spec` (generated wrapper, `tests/roadmap/alloc-fba`) and `Interfaces.SentinelSpec.make_spec` (`allocSentinel(u8, n, 0)` for every allocator that meets `CAllocSpec`, `tests/roadmap/interfaces`): `n + 1` bytes, the last the sentinel, or `OutOfMemory` and the fee back; the `n + 1` overflow panics in the wrapper |
| `realloc_run`, `remapByteBuffer_owned`, `Triple.reallocSentinel`, `sentinelReallocBytes_*`, `Triple.appendSentinel`, `Triple.freeSentinelBuf` (M04: the sentinel invariant on success and failure) | `Sep/SentinelRealloc` | replaced (done) | `Interfaces.SentinelSpec` (`tests/roadmap/interfaces`): `append_grant`, `resize_grant` and `release_spec` of `tests/roadmap/sentinel-realloc/source.zig` (a `realloc` of the absorbed `len + 1`-byte buffer, then the sentinel store) for every allocator that meets `CAllocSpec`, walked by `fsym` through the generated `realloc`/`reallocAdvanced`/`free` wrappers (`realloc_spec`, `free_spec`), on the Zig 0.17.1, 0.16.0, 0.15.2 and 0.14.1 translations: success is a buffer of the new length with the retained bytes and the sentinel at its end, failure `OutOfMemory` with the old grant unchanged. The bytes a growth adds hold any value (`keepsPrefix`) where the hand model said `undefined` (`sentinelReallocBytes_grown`): the contract does not fix them. The hand-written `Allocator.reallocSentinel` and `appendSentinel` are deleted: the `std`-mode regression (`tests/roadmap/sentinel-realloc`) compares the translation of `source.zig` itself with the native run |
| `vtableAlloc_illegal`, `vtableResize_illegal`, `vtableRemap_illegal`, `vtableFree_illegal`, `rawAlignOk_*` (M04: power-of-two alignment, nonzero length are checked) | `Sep/RawAlloc` | retired | checks of the hand-written vtable (ALC-06), which is deleted. In translated code the alignment is a `mem.Alignment` (a `u6` log2, so a non-power-of-two alignment is not representable) and `FAllocSpec`'s entries require `0 < len` and `k < 64`: a call outside them has no triple |
| `Triple.vtableAlloc`, `vtableFree_run`, `vtableResize_run`, `vtableRemap_run`, `rawInPlace_owned` (M04: raw vtable contracts) | `Sep/RawAlloc` | replaced | the four fields of `FAllocSpec`, proved for each translated allocator (`FBA.fallocSpec`, `PageSpec`, `PageSpecMacos`, `PageAlloc`, the arena) instead of assumed |
| `remapBytes_*`, `remapByteBuffer_inPlace_owned`, `remapByteBuffer_move_owned`, `afterByteRemap_*` (M02: in-place, moved, failed remap) | `Sep/Remap` | replaced (done) | `FAllocSpec.remap`/`resize` proved from code: the page allocator's `mremap` grows in place, moves or fails (`PageSpec`, `FTotalTriple.mremapGrow'`/`mremapShrink'` of `Os/Mmap`), the fixed buffer's last allocation grows and shrinks (`FBA.fallocSpec`); `keepsPrefix` states the preserved bytes. A client that grows a slice through `remap`, `resize` and `realloc` is proved for every allocator that meets `CAllocSpec` (`Interfaces.GrowSpec`, `tests/roadmap/interfaces`), and the page allocator's and the fixed buffer's growth is compared with native runs (`page_grow*`, `fba_grow`, `tests/roadmap/alloc-translated`). The model's own in-place and moved remap (`remapByteBuffer`, `ByteRemapMode`, `Mem.afterByteRemap`) is deleted with its fixture `tests/roadmap/resize-remap` |
| `AllocRef.free_foreign`, `destroy_foreign`, `remap_foreign` (M01: cross-allocator frees are `.illegal`) | `Sep/Owned` | replaced (done) | a `free`, `resize` or `remap` through the translated arena needs the arena's token, which names a grant of its current ledger, so the slice lies past the header of one of the arena's used nodes (`node_granted`, `tests/roadmap/alloc-arena`); a slice of another allocator (another arena's ledger, a child, a stack or global buffer) or of an older epoch has no such token, so no triple admits its free. Natively the arena panics on a foreign free (`ArenaObstruction.foreign_free_panics`, kernel run) |
| `Mem.heap_resetOwned`, `resetOwned_*`, `Owned.reset_spec`, `Arena.deinit_spec` (M01: a reset ends exactly its blocks) | `Sep/Owned` | replaced (done) | the translated arena's `reset(.free_all)` keeps every other resource of the caller (`reset_free_all_frame`, any frame `F`) and ends at the next epoch with no grant (`reset_free_all_spec`; a client with a grant has no precondition, `granted_epTok_false`); `deinit` gives every node back to the child (`deinit_ct`), `tests/roadmap/alloc-arena/ArenaSpec*.lean`, [alloc-arena](alloc-arena.md). `reset`'s retaining modes end at the next epoch with no grant as well (`reset_retain_capacity_spec`, `reset_retain_with_limit_spec`, §What is proved there); the `std`-mode executable check `allocator-identity` keeps running the hand-written model's reset |
| `Mem.resetOwned_own`, `Heap.dropOwned`, `Heap.dropOwned_of_none`, `Heap.dropOwned_idem`, `Mem.afterReset`, `Mem.Seq.resetOwned` | `Sep/Owned` | retired | heap algebra of the hand-written arena's reset (ALC-07); the full-state reset is stated by its frame instead |
| `ownedRawAlloc_arena_run`, `ownedRawAlloc_fixedBuffer_run`, `Arena.init_run`, `Owned.reset_run`, `ownedState_*`, `access_block`, `wholeBlock_foreign`, `ownedFree_foreign`, `poisonFree_foreign`, `rawFree_foreign` | `Sep/Owned` | retired | run lemmas of the hand-written arena and fixed buffer (ALC-07). `access_cases` was already in `ZigLean/Mem/Lemmas.lean` |
| `session_spec`, `session_restores`, `handleRequest_spec`, `serve_spec`, `answer_spec`, `dupeBytes_spec`, `dupeAll_spec`, `sumAll_spec`, `Grows`, `Holds`, `HoldsAll`, `Outcomes` and their lemmas (M01: a production-style client) | `Sep/ArenaClient` | replaced (done) | `Session.serve_spec` (`tests/roadmap/alloc-arena/session.zig`): the translated session, proved once for every allocator that meets `Zig.ResetScope` (`CAllocSpec` in every epoch, a `ResetLedger`, reset and deinit), for every list of requests with fields of every size, empty ones included; the instances are the patched arena over every child and `FixedBufferAllocator`. `Session.arena_session_start` closes the arena's instance from the program's start memory ([alloc-arena](alloc-arena.md), §What is proved). The stock arena meets `FAllocSpec`'s `alloc` for no child (`ArenaObstruction.not_fallocSpec_arena`), so it is no instance. Weaker in one point: `session_restores` said that the final heap is the initial one; the full-state theorem ends in the child's own state with no grant, whose cells the invariant does not compare with the start (`Junk`), and that a session leaves no block is checked on runs (`Session/Eval.lean`) |
| `Triple.malloc`, `Triple.mfree`, `Triple.mfreeNull` (OSM-02) | `Sep/OsMalloc` | replaced (done) | `FTotalTriple.malloc`/`mallocZero`/`mfree`/`mfreeNull` (`Os/Malloc`), now total, from the full-state `rawAlloc`/`poisonFree` rules (`Mem/Block`): `malloc` and `free` are OS primitives of the trusted base, not an allocator model. `malloc(0)` without slack is a block without bytes, which the full-state logic cannot own (its `free` has no triple) |
| `Os.Darwin.free_dead`, `free_inner`, `malloc_eq`, `heapBlockAt_of`, the kernel examples | `Sep/OsMalloc` | replaced (done) | moved to `Os/Malloc` (facts of the OS model; `heapBlockAt_of` restated over `Holds` as `heapBlockAt_run`), plus `malloc(0)` examples |
| `afterAlloc_old`, `alloc_new_id`, `access_dead_block`, `access_stale`, `free_stale`, `reuse_witness`, `fresh_witness`, `reuse_stale_load`, `stale_int_*` (M05) | `Sep/AddrReuse` | replaced (done) | moved unchanged to `ZigLean/Mem/Reuse.lean` (with `Mem.withPlacement`): facts of the block primitives `alloc`/`free` and the placement, not of an allocator model |
| `rawFree_stale` | `Sep/AddrReuse` | retired | `rawFree` of the hand-written heap; `free_stale` and the arena's/page allocator's `free` triples cover it |
| `Triple.withPlacement`, `TotalTriple.withPlacement` (M05: every triple holds under every placement) | `Sep/AddrReuse` | replaced (done) | `FTriple.withPlacement`, `FTotalTriple.withPlacement` (`Mem/Ops`, next to `Holds.congrMem`; not `Core/Strength`, which is deleted with the legacy logic): a full-state triple quantifies over every `FSeq` memory, whatever its placement. `Sep/AddrReuse` is deleted (L4; its last user `tutorials/memory-safety/Controls.lean` needed only `Mem.Seq.withPlacement`, now in `Mem/Ops`); `tests/roadmap/address-reuse/Kernel.lean` states (c) on `FTotalTriple`/`FTriple` (legacy form in `tests/roadmap/strength-log/AddressReuse.lean`) |
| `Lists.push_spec`, `push_total` (a new node, or `error.OutOfMemory` and no bytes) | `Proofs/Lists/Sep` | replaced (done) | `Lists.Alloc.push_spec` (`Proofs/Lists/Alloc.lean`): `push` of the open translation for every allocator that meets `CAllocSpec`, with the allocator's fee; non-vacuity witness over the translated `FixedBufferAllocator` (`tests/roadmap/lists-fba`). The legacy statement is about the `std` heap model's `create`, so no strength example derives it |
| `Lists.freeAll_spec`, `freeAll_total` (afterwards no bytes are owned) | `Proofs/Lists/Sep` | replaced (done) | `Lists.Alloc.freeAll_spec`: every node given back, afterwards only the allocator's state and one fee per node; witness in `tests/roadmap/lists-fba`. As for `push`, no strength example |
| `Lists.reverse_spec`, `reverse_total` | `Proofs/Lists/Sep` | replaced (done) | `Lists.Linked.reverse_spec`/`reverse_total` (`Proofs/Lists/Linked.lean`, for every owner of the nodes); strength example over the nodes' fields in `tests/roadmap/strength-log/ProofsLists.lean` |
| `Lists.node`, `list`, `nodeBytes*`, `node_*_run` (the `std` heap model's nodes) | `Proofs/Lists/Sep` | retired (L8) | moved to `Proofs/Lists/Cost.lean`, their last user (the P06 counts; the tutorial's refuted clients moved to `tests/roadmap/alloc-translated/ListsPage.lean`), and deleted with it. `node_*_total`, `reverse_step`, `freeAll_step`, `revInv`, `freeInv`, `focus_mid`, `list_cons_eq` are deleted |
| `Mem.liveHeap`, `create_cost`, `destroy_cost`, `Block.retained` (retained `.heap` blocks) | `Sep/Cost` | retired | counts of the hand-written heap (`Mem.allocs`, `.heap` blocks). With translated allocators "no leak" is a postcondition that owns no grant (every grant is an `FAllocInv.granted` atom) |
| `store_cost`, `load_cost`, `storeBytes_cost`, `LoopRuns`, `loopRuns_exact`, `loopRuns_bound` (P06 counted loops) | `Sep/Cost` | replaced (done, deleted in L8) | step counts: the translator puts a `Zig.tick` at every loop-body run and recursive entry, and a step needs a credit or the plain mode (`Core/Tick`). `Core/Cost` reads exact counts off `FTotalTriple`s (`ticks_le`, `ticks_ge`, `ticks_eq`), makes a bound tight (`not_fewer_credits`) and counts loops (`loop_exact`); `Lists.Linked.sum_exact` and `Proofs/Lists/Bounded.lean` (`sum_not_within`, `sum_steps`) are the restated `sum` counts. The allocation counts (`push_cost`, `pushAll_cost`, `freeAll_cost`, `append_capacity`) are counts of the hand-written heap and retired with it (row above) |
