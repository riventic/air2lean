# The translated `ArenaAllocator` (allocator milestone 2)

Status: translation, executable checks, kernel-checked obstructions and a mutant are done.
`free`, `resize` and `remap` of the stock arena (x86_64-linux, aarch64-macos) and of the patched
one are proved against `FAllocSpec` over an invariant whose tokens are ghost tokens of the arena's
current epoch that name their regions (O-A), with live-block disjointness for O-F; `deinit` and
`reset(.free_all)` are proved against the reset contract (`reset_free_all_spec`, §What is proved),
and so are `reset`'s retaining modes over `wpts` header words, which have thread rules since
MM-21 (`reset_retain_capacity_spec`, `reset_retain_with_limit_spec`). The invariant is
an instance (`AllocArena/Core.lean`) of the library's bump allocator over the nodes of a child
allocator (`ZigLean/Sep/Inv/NodeBump.lean`), whose ghost updates close each return; each module's
entries are walked by `fsym`. **The stock arena does not satisfy `FAllocSpec`'s
`alloc` field for any child** (O-E, O-B below): its node sizes grow without bound, so every child
eventually refuses a request or the arena's own size arithmetic overflows. A patch that fixes
this ([upstream draft](upstream/arena-oob-gep.md), `upstream/arena-fix.patch`) is translated from
real AIR and runs as natively; the patched arena meets the whole contract over every child that does
(`ArenaSpecFixed.cAllocSpec`, §What is proved).
Fixture: [`tests/roadmap/alloc-arena`](../tests/roadmap/alloc-arena/README.md). The plan and the
earlier milestone: [alloc-spec.md](alloc-spec.md), [allocator-model.md](allocator-model.md),
[alloc-page.md](alloc-page.md).

`std.heap.ArenaAllocator` is translated from its own AIR (Zig 0.16.0), its child allocator
included: an ordinary indirect call through `child_allocator.vtable`. As with the page allocator,
only `posix.mmap`/`munmap`/`mremap` are trusted (OSM-01), and there is no model of the arena.

## Versions

| Zig | `lib/std/heap` | status |
|---|---|---|
| 0.16.0 | `ArenaAllocator.zig`: lock-free (`used_list`/`free_list` atomics, `end_index` bumped by `@atomicRmw .Add`, `Node.Size` packed with a `resizing` bit) | translated (x86_64-linux, aarch64-macos); patched (`upstream/arena-fix.patch`): x86_64-linux |
| 0.17.1 | the same implementation (only the tests differ) | translated over a `FixedBufferAllocator` child (x86_64-linux, aarch64-macos) and run against the native run (M02's growth by `remap` and `realloc`, `tests/roadmap/alloc-translated`, `arena_grow`); this fixture's clients translated from their 0.17.1 AIR (`exports.json`, x86_64-linux and aarch64-macos; the arena's functions translate to the same code as 0.16.0's, the `mem.Allocator` wrappers differ), and the same library (the obstructions, the `#guard`s, `ArenaSpec`, `ArenaSpecMacos`) built and audited over them in a check tree: one proof text over both versions |
| 0.15.2, 0.14.1 | `arena_allocator.zig` uses a single-threaded list of `BufNode`s and `state.end_index` | Translated allocator clients in the language fuzz suite exercise the older arena with a fixed-buffer child. The lock-free arena proofs above cover 0.16.0 and 0.17.1 only. |

For the earlier arena, export the linked-list methods as well as `heap.arena_allocator.`.
Their names start with `linked_list.` in 0.14.1 and `SinglyLinkedList.` in 0.15.2.
Recovering the parent through the embedded list node checks every reachable type once.
The [cycle audit](architecture-audit/error-storage-cycles.md) explains why an error-bearing
sibling still prevents recovery from a numeric field.

## Translation

Two admissions:

* **Pointer casts over a cyclic error-free type graph.** `Node.allocatedSliceUnsafe`,
  `beginResize`, `loadBuf`, `reset`, `alloc`, `free` and `resize` cast between `*Node` and its
  bytes, and `Node` points to itself (`next: ?*Node`). The capability scan of a cast's pointee
  (`castErrorCapability`, `Air2Lean/Check.lean`; also for global
  aliases) is reachability of error storage, so a type met again adds nothing. A cyclic cast
  that reaches an error union stays rejected (`test_cli.py`).
* **`*anyopaque` fields.** The arena state contains `child_allocator.ptr: *anyopaque`, so the
  recovery of `*ArenaAllocator` from `ctx` meets an opaque type. The walk does not follow a
  `*anyopaque` edge: an opaque pointee is no typed storage, and every recovery of a typed
  pointer from it is itself a checked cast (`fromOpaque`,
  [audit](architecture-audit/2026-12-17-error-storage-cast-rules.md)).

`endResize`'s assert on `@atomicLoad(Size, &node.size, .unordered)` needs no admission of its own:
`unordered` loads and stores are in the subset in every allocator mode
(`ZigLean/Conc/AtomicWord.lean`).

The pointer atomics (`stealFreeList`'s `.Xchg`, `pushFreeList`'s weak `cmpxchg`, `tryPushNode`'s
strong one, the acquire load of `used_list`) were already in the subset (C09). `alloc` calls its
child, and the child dispatch includes `ArenaAllocator.alloc` itself (same function type), so
the generated `alloc` and its loops are one `partial_fixpoint` group.

On the one-thread schedule the translated clients equal the native run
(`Eval.lean`, `expected.txt`): allocation, a request larger than the child buffer, resize in
place and growth past the node, `reset(.retain_capacity)` and `reset(.free_all)` with
`queryCapacity`, and an arena over `page_allocator`.

## Specification and obstructions

The goal is `FAllocSpec FLogic.partial vt ctx I` for the arena's four entries, for every child
that satisfies `FAllocSpec`, read in one thread (`Sched.soloRun`, `CTriple`, as for the page
allocator), with `reset` specified separately. Concurrency follows the D2 premises: the theorem is
about one thread; thread-safety of the arena (which needs a thread-safe child) and the spawn
policy are explicit premises of any concurrent client theorem, not consequences of this one.
`FAllocSpec` is not weakened. The following obstructions stand between the code and that
statement. O-A and O-F are resolved for every entry; O-E and O-B rule out `alloc` for the stock
arena and any child, so the full statement is the goal for the patched arena, and the stock
arena's `free`, `resize`, `remap` (and `reset`) are proved where they hold.

**O-A: a foreign or stale `free` on an empty arena panics** (kernel-checked:
`ArenaObstruction.foreign_free_panics`; natively `panic: attempt to use null value`).
`free` and `resize` start with `loadFirstNode().?`. An arena without a node (fresh, or after
`reset(.free_all)`) panics for every slice. So `own ⋆ granted p k bs` must be unsatisfiable there:
the token must record that this arena issued a region in its current generation.
**Resolved by ghost state** ([sep-full-state.md](sep-full-state.md) §Ghost state): `own` holds the
authority `gauth γ e M` of an epoch ledger of named grants (`M`: grant id ↦ region, empty without
a first node), and the token of the slice at `p` of `n` bytes is `∃ i, gfrag γ e i (p, n, q, A, K, φ)`
(with the lent fraction `q`, the cells' address and kind labels `A`, `K` and the fee `φ`,
[sep-full-state.md](sep-full-state.md) §The fee of a grant). A
token of the current epoch names a grant of `M` (`gfrag_mem`, the facts lemma `facts_gfrag`), so
the arena has a node (`MemFacts.bumps_gfrag`). Because the token names its region, a `free`, `resize` or `remap` of a
slice that this arena did not grant in its current epoch has no token: it is a permission
violation, not a case the proof covers. `reset` will bump the epoch (`Upd.bump`): tokens the
client kept become stale, and a stale token belongs to the invariant of an older epoch, whose
`own` no longer exists.

**O-E: after a failed `alloc`, `free` and `resize` form an out-of-bounds pointer**
(kernel-checked: `ArenaObstruction.oob_free_illegal`; from real runs: `arena_oom_free` in
`Eval.lean`; [upstream draft](upstream/arena-oob-gep.md)). A request that does not fit leaves the
first node's `end_index` past its buffer. If the child then fails, `alloc` returns `null` with that
node still first. `free`/`resize` compute `buf_ptr + cur_end_index`, which is
`getelementptr inbounds` natively, and branch on its comparison: undefined behaviour in LLVM,
illegal behaviour in Zig. With the in-bounds projection rule of the memory model (MM-3,
`Zig.ptrProject`) the translated code is `.illegal` there. `arena_oom_free` reaches that state by
the arena's own code over a 256-byte `FixedBufferAllocator`: an allocation that fits, one of 4096
bytes that the child refuses, then the `free` of the first; the translated run is `.illegal`
(natively the undefined behaviour has no visible effect). `arena_oob_free` builds the same state
by hand (`oob_free_illegal`); `not_fallocSpec_arena` below reaches it by the arena's own `alloc`.

**O-E is reachable for every child.** A bound on the child does not help: the arena's requests
are not bounded by its own `fits`. A new node has size `alignForward(1.5 · (prev_size + 24 +
alignment + n + 16), 2)` and the in-place growth asks for `24 + aligned_index + n`, where
`prev_size` is the first node's buffer length; nodes are not shrunk before `reset`. Repeated
`alloc(1)` therefore asks for ever larger nodes: the in-place growth asks for the current size
plus the request, and a new node is at least 1.5 times the previous buffer. A child that accepts every
request up to a bound `B` eventually gets one above `B` and may refuse it (O-E); a child that
accepts every request eventually makes the arena's overflow-checked size arithmetic panic (O-B).
So for every child, an invariant that holds after `init` and is kept by `alloc` (for a `fits` that
admits some request) reaches a state in which `FAllocSpec`'s `alloc` (a panic) or `free` (an
illegal projection of an outstanding grant) fails. `FAllocSpec` cannot be weakened to avoid this
(no premise per triple, no budget). **Kernel-checked** (`ArenaObstruction.not_fallocSpec_arena`)
for the child of `arena_oom_free`: for every invariant `I` with `CAllocSpec vt arena I` whose `fits`
admits 8 and 4096 bytes, `I.own` does not hold, with any frame, in the memory right after
`init`: its `alloc` and `free` triples compose into a triple of the client `alloc(8)`, `alloc(4096)`, `free`
(`client_ct`), whose run from that memory the kernel computes to `.illegal` (`client_illegal`,
after the `zig_run` simp passes unfold the arena's `partial_fixpoint` group and loops; the memory is `Mem.FSeq` by
`decide`). The fix is in the arena: the patch gives the reservation back when the request does
not fit and makes the overflowing sizes fail instead of panicking.

**O-F: deciding a foreign slice needs live-block disjointness.** `free` and `resize` compare
`buf_ptr + end_index` with `memory.ptr + memory.len` by address (`Zig.ptrEqAddr`, MM-1). For
a slice in another block, equal addresses would make `free` give back bytes of the node that the
caller does not own. **Resolved by stage 3** of [sep-full-state.md](sep-full-state.md): live
blocks have disjoint address ranges in every `Mem.FSeq` memory (`Mem.LiveDisjoint`), and
`Holds.apart` turns ownership of a byte in each of two blocks into disjoint ranges. A slice of
another block never matches; a slice of the node's block that ends at `buf_ptr + end_index` lies
past the header, which `own` holds (the regions are apart, `MemFacts.regions_apart`). The
comparison needs no bytes of the slice: the slice's block reaches its end by the grant's extent
share, so the refined `resize` (the client gives no bytes for a growth) decides it too. No premise
per triple. The library rule is `ptrEqAddr_live` (a thread rule, as the arena's entries are
`CTriple`s); it compares only bytes known to be live: the first node's last byte before
`buf + end_index` lies past its own `next` word, and the slice's last byte lies past the `next`
word of the node it was granted from (`BumpLayout.Has`: a grant lies in its node's buffer), both
owned by the arena (`Live.bumps_grant`, the family's `Live` provider). A memory model in which
the low part of a block is not live (a thread's stack mapping below its stack pointer, MM-19)
needs exactly that.

**O-B: unbounded node growth overflows.** A new node has size
`alignForward(big + big / 2, 2)` with `big = prev_size + @sizeOf(Node) + alignment + n + 16`,
and the in-place growth asks for `@sizeOf(Node) + aligned_index + n`, all overflow-checked: a
panic, not a `null`. Node sizes grow geometrically (O-E), so the stock arena reaches these panics
over a child that grants every request. The patch computes these sizes with checks that fail the
request instead. A bound on the child's grants is no premise of the arena theorem: it would not
make O-E unreachable (above), and `docs/premises.md` lists none.

**O-C: the child's `fits`.** The arena asks its child for sizes that depend on its state
(`prev_size`, the bumped `end_index`), not only on the request, at alignment `@alignOf(Node) = 8`.
A child specification covers only requests within `CI.fits`; with the patch, a request outside
the child's `fits` must be one that the arena's own `alloc` contract allows to fail.
`reset`'s retaining modes (§What is proved) ask for a node of up to the sum of a list's
buffer sizes, at most `2 ^ 63` bytes (`chain_sizes_le`), so their contract takes the hypothesis
`CI.FitsUpTo (2 ^ 63) 3` (`FAllocInv.FitsUpTo I n k`: `I.fits m k` for every `m ≤ n`, in
`ZigLean/Sep/Alloc/AllocSpec.lean`). It is a hypothesis on the child parameter, not an environment
premise: the page allocator has it (`PageTok.pinv_fitsUpTo`: `n + 2 ^ k + P ≤ 2 ^ 64`), a
`FixedBufferAllocator` has it when its capacity is at most `2 ^ 63 - 8` (`FBA.finv_fitsUpTo`:
`cap + 2 ^ k + n ≤ 2 ^ 64`).

**O-G: in-place growth of a node with outstanding grants.** The patched `alloc` grows its first
node in place through the child (`child_allocator.rawResize(node, …)`) while clients hold grants
inside it. `FAllocSpec.resize` needs the region's bytes, which the arena does not own, and frame
cells record their block's size. With `page_allocator` as the child, `mremap` growth in place
changes the size that the clients' cells record. So the arena's `FAllocSpec.alloc` fails for
every invariant, although natively nothing is wrong. Resolution (approved; the model, the Full
layer, the FixedBufferAllocator, the page allocator and the arena's `free`/`resize`/`remap` are
done): size-free cells and extent resources, and a stronger `FAllocSpec` whose grants carry a
share of their block's extent ([sep-full-state.md](sep-full-state.md) §Block extents, with
phases). The patched `alloc` proof waits for the remaining phases.

**O-H: the address space ended at `2^64` in the model (found in step 7; fixed in the model).**
`alloc`'s fast path computes `alignedIndex(buf.ptr, end_index, alignment)`: `addr +% end_index`
(wrapping), then `Alignment.forward`, whose `x + (alignment - 1)` is overflow-checked
(`Zig.add false`: `.overflow`, a panic). The old memory model let a block end exactly at `2^64`
(`Mem.placeOk`: `A + size ≤ 2^64`; the fallback `alignUp m.top align` was not bounded at all), and
nothing in `Mem.FSeq` or the arena's invariant bounded a node's address. Scenario: a
`FixedBufferAllocator` child whose buffer global is placed so that a node's buffer ends at `2^64`
(placement `σ` of `mem0 σ`); allocations of alignment `1` leave `end_index = buf.len - 3`; then
`alloc(1, alignment 8)` passes the patched reservation check (`1 + 7 ≤ buf.len`) and
`alignedIndex` adds `7` to `2^64 - 3`: overflow, a panic. So `FAllocSpec.alloc` failed for every
arena invariant in such memories, stock or patched. Natively the state does not exist (user
addresses end below `2^47`/`2^48`).

Fix (coordinator decision 2026-10-12: in the model, one mechanism for every block kind, not an
`FAllocSpec` premise): the placement carries the end of the user address space,
`Placement.addrLimit` (at most `2^63` for every placement, `2^47` by default; SEM-07). `Mem.placeOk`
takes a proposal only if the block ends at or below it, and `Mem.roomFor` checks the fallback
after `Mem.top` against it. An allocation without room fails as for an exhausted address space:
`rawAlloc` returns null, `mmap`/`mremap` fail with `ENOMEM` (OSM-01, `Os.Target.addrLimit`), and
`alloc` throws `.stackOverflow` (STK-01; partial triples read it as non-termination). Every primitive keeps the live blocks below `2^63`
(`Mem.LiveBounded`, proved per primitive with `Mem.LiveDisjoint` in `LDMono`, part of `Tame`), so
the full-state invariant `Mem.FSeq` (its third part is now `Mem.LiveLayout`, both properties)
gives every node `addr + end_index + 2^k - 1 < 2^64` for `k < 64`. It is a consequence of the
model, not a premise of a triple. Kernel-checked regression (`ArenaObstruction.lean`):
`aligned_index_overflows` (the old state panics), `memTop_unbounded` (that state is outside
`Mem.FSeq`), `node_buf_low` and `aligned_index_ok` (a placement proposing `2^64 - 64` for
`node_buf` no longer gets it, and `alignedIndex` on the memory it does get succeeds).

**O1: two nodes of one child block need not be disjoint (found in step 8 (reset); library fix in
progress).** `reset` gives the nodes back to the child one by one, and the child's `free` needs
each node's whole region. But nothing in `own` said that two used nodes in one child block are
disjoint: with a `FixedBufferAllocator` child, nodes `[x, x+64)` and `[x+32, x+96)` of one buffer
were consistent with the invariant, because the old nodes' bytes are held by clients and
`FAllocSpec` related nothing between a new child grant and the outstanding ones. Coordinator
decision O1 (2026-10-12): **byte-range claims** next to the extent shares
([sep-full-state.md](sep-full-state.md) §Byte-range claims). A grant will carry the exclusive
claim on its bytes, tagged with the allocator's tag; two claims of one active world on one byte
make the ghost state invalid. Done: the library (`ZigLean/Sep/Core/Claims.lean`: `bclaim`,
`bcrcpt`, `pclaim`, split/join, `Holds.bclaim_disjoint`, `FTriple.mintClaim`) and the kernel-checked
regressions `tests/roadmap/sep-full/ClaimsCX.lean` (`overlap_invalid`; `arena_nodes_disjoint`: the
O1 scenario is impossible); `FAllocInv.granted` carries the claim (a client still gets exclusive
bytes, now also the claim: `FAllocSpec` is not weakened); in `resize` the claims follow the bytes
(`I.relBytes`, `I.newBytes`; [sep-full-state.md](sep-full-state.md) §Byte-range claims), so that
the arena can grow a node with grants in place (O-G); the FBA and page allocators are re-proved by
`fsym` with claims in their invariants.

The arena's claims (`ZigLean/Sep/Inv/BumpList.lean`). The child gives each node with its claim
tagged `CI.tag`. The ledger lends a used node's claim on its buffer as a claim of epoch `e` when the
node is pushed (`bumps_push`) and keeps the receipt; the head holds the lent claim on its unused
tail. An allocation carves a grant's claim from it and drops the padding's claim; `free` or a shrink
of the last grant joins the claim back, a growth carves the new bytes' claim from the tail, and any
other `free` or shrink drops the released claim. A free-list node holds its whole claim. A reset
revokes the receipts (`EUpd.prevokeC`, `bumps_release`) and has the claim on each whole node.

**O-D: one thread.** The atomic rules (`ZigLean/Sep/Atomic/Atomic.lean`, `AtomicPtr.lean`,
`AtomicRules.lean`) read an atomic op with the oracle's choice `0`, as one thread does. A
multi-threaded specification of the lock-free code (the `resizing` bit as a lock, the stolen
free list) is not attempted.

## What is proved and checked

* `Code.free_spec`, `resize_spec`, `remap_spec` (`tests/roadmap/alloc-arena/AllocArena/Code.lean`,
  stated once for every translation from the walks' contracts; each translation's walks in
  `ArenaSpec.lean`, `ArenaSpecMacos.lean` for aarch64-macos and `ArenaSpecFixed.lean` for the
  patched arena, whose walks are `ArenaSpec.lean`'s derived onto their translation by
  `scripts/gen-integrity.py write-instances` where the code is the same):
  the arena's translated `free`, `resize` and `remap` meet `FAllocSpec`'s
  fields, e.g. `FLogic.partial.T (I.own ⋆ I.granted s.ptr k bs) (Sched.soloRun fuel free) (fun _ =>
  I.own)` with `I = inv CI γ e ctx`, for every child `CI`, epoch `e` and depth `fuel`,
  from the generated code only. **The child** (`Zig.ChildAlloc`) is the child allocator's invariant
  together with its identity: the context pointer `cctx` and the vtable `vtp` with its entries
  `fns`, which `alloc` and `reset` call. The invariant (`nodeInv`, `ZigLean/Sep/Inv/NodeBump.lean`): the arena struct
  (`Core.mem`), whose first 16 bytes are the child allocator `(cctx, vtp)` (`ChildAlloc.bytes`, the
  `std.mem.Allocator` encoding), the child's vtable as persistent knowledge (`vtR vtp fns`),
  `used_list`/`free_list` as pointer-valued atomic words, the headers of the used nodes (`size` and
  `end_index` as integer atomic words, `next`) with the child's token for each, the free list as a
  `next`-linked chain of whole nodes, the child's `own` with the fee reservoir (`ChildAlloc.cown`),
  and **the grants' ledger over the used nodes** (`bumps`, `ZigLean/Sep/Inv/BumpList.lean`): the epoch
  ledger's authority under the child's tag, the head's unused tail, the shares of the nodes' blocks
  that are not lent, one receipt per grant together with the grant's fee, and the junk (bytes that
  frees of earlier allocations, shrinks and padding leaked back). It is an instance of the generic
  reset ledger (`nodeInv.ledger` through `bumpsLedger`; `ZigLean/Sep/Alloc/ResetLedger.lean`,
  [sep-full-state.md](sep-full-state.md) §The fee of a grant). The `FixedBufferAllocator` is the same
  family over a list of one region (`ZigLean/Sep/Inv/Bump.lean`). The fee is
  `epFee γ e φ = epTok γ e φ ⋆ ⟪0 < φ⟫`, a nonzero part of the epoch token. The token of a grant names
  it with its fraction, its cells' labels and its fee: `∃ i, gfrag γ e i (p, n, q, A, K, φ)`; every
  grant lies in the buffer of a used node with that node's labels (`BumpLayout.Has`), and the
  grant's share is tagged with the epoch (`FAllocInv.tag = some (γ, e)`), so a reset can revoke it.
  * **Block extents** ([sep-full-state.md](sep-full-state.md) §Block extents). A cell no longer
    records its block's size, so the node's size comes from its extent share: the child's grant
    carries `pshare N qn (N.off + sz) CI.tag` (the stronger `FAllocSpec`), and the arena keeps a
    part of it. The share is true while its tag is active, which the child's state witnesses
    (`FAllocInv.act`, an obligation of every allocator invariant: automatic for an untagged child,
    and for an arena from its own ledger and its child's `act`, so an arena over an arena works
    the same way). O-F (the slice ends at `buf + end_index` only if it lies in the first node)
    uses the slice's and the node's extent shares and `Mem.LiveDisjoint.addr_ne` (two live blocks
    share no byte address): `ptrEqAddr_live`. A last grant carries the first node's labels
    (`BumpLayout.Has` and the owned headers of two nodes in one block), so bytes that
    rejoin the node's tail are relabeled as the node's (`EUpd.relabel`: a cell's size is a label,
    its kind counts up to `BlockKind.norm`), and the new bytes of a growth carry the grant's.
  * `free`: on a match the slice's bytes rejoin the tail and `end_index` moves back
    (`CTriple.pick_cas`, `FTTriple.cmpxchgHit`); otherwise they become junk. Either way the grant's share goes back
    against its receipt into the pool (`EUpd.returnTw`: weakened to the receipt's bound first),
    the grant is retired (`Upd.retire`) and its fee goes back to the client: `ledger_return`.
  * `ResetLedger.ret`: the same as a `free` of a grant that is not the last one, as a ghost update
    (no code runs): the grant's bytes become junk and the client gets the fee back. With every
    grant back, the client holds the whole epoch token `epTok γ e 1` again, and next to it the
    arena's state has no grant (`own_epTok_empty`, from `gauth_epTok_whole`: each grant's fee is a
    nonzero part of that token; all in `ZigLean/Sep/Alloc/ResetLedger.lean`). A client with an outstanding grant cannot hold it
    (`granted_epTok_false`).
  * `resize` meets the refined field (`FAllocSpec.resize`: the token, a part `q'` of the grant's
    share, and only the bytes `[n, len)` a shrink releases): a slice that is not the first node's
    last one only shrinks (released bytes to junk); the last one moves `end_index` back (released
    bytes rejoin the tail) or into the tail when it has room (`Node.loadBuf` reads the `size` word:
    `CTriple.pick_load`, `FTTriple.atomicLoadAs`; clearing the `resizing` bit of an even size is the
    size, which the arithmetic solver reads through the generated `Packed` instance), handing the
    client the new bytes. A successful resize re-points the grant at
    the new length (`Upd.reassign`); a shrink weakens the bound of the client's part of the share
    (`ledger_shrink`); a growth takes back the part `q'` the client gives against a split of the
    grant's receipt, joins it into the node's kept share, lends it again at the new end and joins
    the receipts at the lower bound (`ledger_regrow_rcpt`: `brcpt_split`, `EUpd.returnTw`,
    `EUpd.lendT`, `EUpd.rjoin`; `ledger_regrow`). The arena needs no `q' = q` for a shrink (it never
    shrinks a block itself). `remap` is the whole-region `resize` (`resize_granted_ct`,
    `FAllocInv.resize_granted_of`) and returns `memory.ptr`.
  * **Coverage of the nodes' buffers** (for `reset`, which must give each node's whole region to
    the child's `free`): `BumpFacts.cov`, every byte of every used node's buffer is junk, in a grant,
    or in the first node's unused tail. Each update of the family keeps it. With no outstanding grant
    a reset turns each buffer's junk back into a region (`EUpd.junkRegion`).
  * **Fraction accounting per block** (for `reset`, which must give each node's whole share `q` back
    to the child): `BumpFacts.acct`, on every block the shares the ledger keeps and the grants'
    shares sum to the shares that came with the nodes (several nodes may share a block, e.g. a
    `FixedBufferAllocator`'s buffer).
  * **The ends of `alloc`** (updates of the family, used by the walk of the patched arena's `alloc`):
    `bumps_alloc` (a grant from the first node's tail; the `FixedBufferAllocator`'s `alloc` uses it),
    `bumps_push` (a node from the child or the free list becomes the first node; the old one's tail
    leaks; `node_push_alloc` is this step with the grant that `alloc` returns from the new node),
    and `bumps_grow_node` (O-G: the child grows the first node's block while clients hold grants in
    it). For the last one the state opens into the share it keeps of the node's block, which the
    child's `resize` takes with the node's token, and the rest (`bumps_lent`; the share is at most
    the node's, `BumpFacts.share`). `CAllocSpec.resize_head` is that call as one rule, for every
    child and every node layout: on success the first node, told by its parts, has the new size, its new
    bytes are in the tail and the ledger has their claim; on failure nothing changed.
  * Axioms: `propext`, `Classical.choice`, `Quot.sound`.
* **O-E is a stated limit of the stock arena**: the invariant keeps `end_index` within the first
  node's buffer (`BumpFacts.head`), which a failed `alloc` breaks; the stock arena has no
  `alloc` proof (O-E above).
* `ArenaObstruction.foreign_free_panics` (O-A) and `ArenaObstruction.oob_free_illegal` (O-E),
  from the generated code and `mem0 .fresh`, by kernel evaluation; `arena_oom_free` (`Eval.lean`)
  shows O-E from real runs.
* **One proof, every module.** Each generated module has its own `Tgt` and its own copies of the
  std types, so no generated term of one module is a term of another. The specification is
  therefore generic over the module (`AllocArena/Core.lean`: the invariant as an instance of the
  library's family; `AllocArena/Code.lean`: the contracts), and each module's file proves each entry
  by bare `fsym`, which walks that module's generated code: the facts about a grant and the updates
  that close each return are the family's, registered (`@[fsym_upd]`: `bumps_free_last`,
  `bumps_free_other`, `bumps_shrink_last`, `bumps_shrink_other`, `bumps_grow_last`). The
  patched `free` and `resize` add a bounds check, which `fsym` decides from the invariant
  (`end_index` within the buffer). The walk of `resize` splits on `n` against `len` itself where a
  return needs it (the released bytes' `if`, the returned `n <= len`).
* The patched arena (`upstream/arena-fix.patch`) is translated from its AIR
  (`air/0.16.0/arena-fixed-linux`, `AllocArena/ArenaFixedLinux.lean`) and equals its native run
  (`expected-fixed.txt`), `check.sh` builds that native run. `arena_fit` is the regression of an
  earlier draft of the patch, which looped forever when a request fit a node whose buffer was
  shorter than the request's reservation.
* `mutants.py`: an `alloc` whose fast path reserves nothing (the `end_index` bump adds `0`) hands
  out the same bytes twice; `Eval.lean` rejects it at `arena_three` (331 instead of 321: the third
  allocation gets the second one's bytes; two allocations do not show it, the first comes from a
  new node).
* Library rules the entries need (each its own commit): **indirect calls through a read-only
  vtable** (`ZigLean/Sep/Iface/Dispatch.lean`, generic over the interface): `callIndirect` is the
  generated chain that tests the loaded function pointer against the program's candidates
  (folded by `rfl` lemmas), `CTriple.callIndirect`/`tableCall` read it by the selected arm,
  `vtR` is persistent knowledge of a `const` vtable's entries (below); for `std.mem.Allocator`,
  `CAllocSpec.dispatch`: the
  dispatch through a vtable meets the specification of the implementation it selects. The
  named-grant ledger
  (`ZigLean/Sep/Core/Ghost.lean`: `Upd.issue`/`retire`/`reassign`/`bump`, `gfrag_mem`);
  the thread rules `FTTriple.atomicLoadPtr`, `FTTriple.cmpxchgHit`, `FTTriple.atomicLoadAs` and
  the picks `CTriple.pick_load`/`pick_loadE`/`pick_cas` (`ZigLean/Sep/Atomic/AtomicRules.lean`); the
  `CTriple` step rules `pureStep`, `pickStep`, `facts`, `preM`, `readStep`, `upd`; and **fixpoint induction for `CTriple`** (`ZigLean/Sep/Core/Conc.lean`): the
  in-thread reading of a chain's least upper bound is an element's (`Sched.soloTree_sup`), so
  `CTriple P · Q` is admissible (`CTriple.admissible`, `_fun`, `_run`) and `partial_fixpoint`'s
  generated `fixpoint_induct` reads a recursive group such as `alloc`'s; `CTriple.loop` is the
  invariant rule for `Zig.loop` (partial correctness, no measure).

**The child's vtable is knowledge, not ownership** (`codex/const-global-know`,
[sep-full-state.md](sep-full-state.md) §Const globals). `own` holds the child's vtable as
`vtR vtp fns.toList`: persistent knowledge of the `const` global's entries
(`ZigLean/Sep/Core/Const.lean`), duplicable (`vtR_dup`) and read without being consumed
(`vtR_load`, `vtR_project`). So a client that holds the arena and another allocator with the same
child vtable (or the child itself through its own handle) frames both in; the exclusive form
`up (vtOwn …)` cannot be held twice (`ConstKnow.vtOwn_twice`). The model fact behind it: a `const`
global is never written (`Mem.accessW`) or freed (`Zig.free` of one is `.illegal`, a model
correction). No arena, FBA or page statement mentioned `vtR`. `vtR` changed type (it was an
`Assn` under `up`, it is now an `FAssn`): the old exclusive predicate and its rules are `vtOwn`,
`vtOwn_load`, `vtOwn_project` with unchanged statements, so a client written against
`up (vtR …)` switches to `up (vtOwn …)` or to the persistent `vtR` (`vtR_intro`); the arena's
`own` holds the persistent `vtR CI.vtp CI.fns.toList` of its child (`ChildAlloc`).

**`alloc` of the patched arena is proved** (`Code.alloc_spec` from the walk `ArenaSpecFixed.alloc_ct`):

```
{(own ⋆ fee φ) ⋆ plain} alloc ctx len k ra {r. allocPost len k φ r ⋆ plain}
  for 0 < len, k < 64 and CI.FitsUpTo (need len k) 3,
  need len k := (2 ^ 63 + 2 ^ k + len + 42) * 3 / 2
```

for every child allocator `CI` that meets `CAllocSpec` through the module's vtable dispatch, one thread.

* **Every request.** The arena's `fits` is `True`: where the size arithmetic would overflow, the patched `alloc`
  returns `null`. Until 2026-12-24 the patch's guard compared with `>` and let `n + alignment = 2 ^ 64` pass, which
  the fast path's checked `n + alignment` overflows; it is `>=` now. `ArenaSpecFixed/Bound.lean` runs the
  translation on `2 ^ 64 - 2 ^ k` bytes (and one byte less) at alignment `2 ^ k` for every `k`, and `native_edge.zig`
  the native code: each gives `null`.
* **The child's bound**: the arena asks the child for up to `need len k` bytes (the old first node is at most
  `2 ^ 63` bytes), and no child here takes every `usize` (the page allocator: `n + 8 + P ≤ 2 ^ 64`). It is a
  hypothesis of `alloc_spec`, as `reset`'s is, and the `fits` of the instance below.
* The walk (`ArenaSpecFixed/AllocInv.lean`, `AllocHead.lean`, `AllocFree.lean`, `Alloc.lean`, `AllocCt.lean`): contracts of the pure helpers
  `nodeSizeFor` and `alignedIndex`, so that the walk has a word with a size fact in place of the nested sum;
  the first node's tail; the child's `resize` of the first node (`CAllocSpec.resize_head`); the free list, searched
  by a loop with a generated invariant (`SearchInv.lean`, from `SearchSpec.lean`; [the keeping
  walk](invariant-synthesis.md#implemented-the-keeping-walk-list-walks-whose-locals-keep-nodes)) and unlinked as lists told by
  their two ends (`NodeLayout.Ends`, `ZigLean/Sep/Inv/NodeList.lean`); a new node (`CAllocSpec.alloc_cown`). In one
  thread no compare-exchange fails, so the body of `alloc`'s own loop never runs twice. That loop's invariant and
  exits are generated from `alloc`'s statement (`AllocStmt`; [the retry
  loop](invariant-synthesis.md#implemented-the-retry-loop-loops-that-try-until-a-compare-exchange-succeeds)). The states
  between the parts of its body are written by hand: the paths around the child's `resize` hold the node's bytes in
  one region or in two, so `fsym` does not join them (engine-ledger row `join-state-from-paths`).

**The patched arena is an instance of the whole contract** (`ArenaSpecFixed/Spec.lean`): `cAllocSpec : CAllocSpec vt
ctx (Code.specInv CI γ e ctx)` for every child `CI` that meets `CAllocSpec`; `cAllocSpec_dispatch` through the arena's
own vtable, and `fallocSpec` read in one thread (`FAllocSpec`). `specInv` is the arena's invariant with two changes:

* **Its state also holds `plain`** (`FAllocInv.holding`, `ZigLean/Sep/Iface/AllocHolding.lean`). `alloc` counts steps
  (its entry, its loop, the search of the free list), and a step is provable only from a credit or where no meter
  runs. The contract names no resource of the caller besides the state and the fee, so one of them must hold credits
  or exclude a meter: `ArenaSpecFixed.Bound.no_spec_under_meter` shows that **no** invariant that meets the contract
  for this arena holds next to a full meter. Credits do not serve: each call gives the state back while it uses
  credits up, `free` refunds the fee, and the search costs a step per free node, a number that the contract does not
  tell.
* **It takes a request when its child takes `need len k` bytes** (`FAllocInv.fitting`), so that the contract holds
  without a hypothesis on the child's bound.

`creation` keeps its statement; the instance's creation (`cAllocSpec.creation`) is `creation` next to `plain`, which a
program has at its start and can duplicate (`EUpd.plain_dup`). `specInv.ledger` is the reset ledger and
`Code.reset_free_all_inst` the `reset(.free_all)` of a client that holds the instance. `alloc` pushes no stack block, so
`unmetered`, the half of `plain` about steps, would do; the walk's states name `plain`, so a program with a stack budget
has no instance yet.

The proof of `reset`:

* `reset` (stock and patched): `{own e ⋆ epTok γ e 1} reset {own (e + 1) ⋆ epTok γ (e + 1) 1}`.
  **Ghost part done** (`node_releaseC`, from `bumps_release`): from `own e ⋆ epTok γ e 1` to the
  ledger at epoch `e + 1` with no grant and that epoch's whole token, the child with the reservoir,
  junk, and both lists as lists of whole nodes (`NodeLayout.Chain`: header, whole buffer, the child's
  token, the whole share and the whole claim). The used nodes are pairwise disjoint because the
  revoked claims are whole, which the junk conversion of each buffer needs.
  **`deinit` and `reset(.free_all)` done**, walked by `fsym` in each specification file
  (`deinit_ct`, `reset_free_all_spec`): `deinit`'s two loops (the outer one's
  invariant generated from the inner one's contract: [the
  sweep](invariant-synthesis.md#implemented-the-sweep-counted-loops-over-items-handled-by-contracts)) give each node to the child's `free` through the vtable
  (`CAllocSpec (CVTable.dispatch tables CI.fns)`, the module's allocators as `tables`), the node's
  header words viewed as bytes of the granted region, and the refund joins the reservoir
  (`ChildAlloc.cown_refund`); `free_all` loads the arena struct across its region and two atomic
  words, runs `deinit`, stores the empty list heads and ends in the arena with no node at epoch
  `e + 1` (`bumps_restart`).
  **The retaining modes done** (`reset_retain_capacity_spec`, `reset_retain_with_limit_spec`,
  each specification file; the child hypothesis `CI.FitsUpTo (2 ^ 63) 3`, O-C). Both state the
  capacity they keep. The arena's state names the capacity of each list (`ownC CI γ e ctx cu cf`:
  `cu` the sum `NodeLayout.cap` of the used nodes' buffer sizes, `cf` the free list's; `own` is
  `∃ cu cf, ownC …`). From `ownC … e … cu cf ⋆ epTok e`,
  `retain_capacity` ends in `ownC … (e+1) … cu' cf' ⋆ epTok (e+1)` with `cu' ≤ cu`, `cf' ≤ cf`,
  and `cu' = cu`, `cf' = cf` when it returns `true`. `retain_with_limit` with limit `l` keeps
  `v0 = min l cu` for the used list and `v1 = min (l - v0) cf` for the free list, rounded down
  to even (`std.mem.alignBackward(24 + v, 2)` is `24 + v - v % 2`): `cu' = v0 - v0 % 2`,
  `cf' = v1 - v1 % 2` when it returns `true`, and at most `cu`, `cf` always
  (`Code.RetainPost`). Every node size is even (`nodeOwnC_unit`), so `retain_capacity` keeps the
  exact capacity. When the child has no room for a list's new node, the result is `false` and
  the old node is kept at its size, at most the list's capacity (`KeptAt`). Their
  `countListCapacity` (`count_spec`: the sum `cap` of a list's buffer sizes; its loop's
  invariant is [generated](invariant-synthesis.md#implemented-the-keeping-walk-list-walks-whose-locals-keep-nodes) from that sum, `Core.capacity`) is overflow-checked, and a list owns every byte of its
  nodes, so the sizes sum to at most `2 ^ 63` (`chain_sizes_le`, from the library's
  `Holds.owned_length_le`: owned bytes have different addresses below `2 ^ 63`, from
  `Mem.LiveDisjoint` and `Mem.LiveBounded`; no premise), and with a header to at most `2 ^ 63`
  per list (`chain_cap_le`, `count_spec`). `loop66` handles each list (`CTriple.loop`, `loop66_ct`; its
  invariant is [generated](invariant-synthesis.md#items-by-a-specification-several-ways-and-a-result-flag) from
  what becomes of a list, `Core.retained`: a list before its turn is its nodes of capacity `cu` or `cf`, after it `KeptAt` with the list's
  share `v` and that capacity, the kept size tied to the result `ok`): `loop78` gives every node
  but the last back to the child (`loop78_ct`, over a generated invariant, "the consuming walk" in
  docs/invariant-synthesis.md: the nodes left are a suffix of the list, so they hold at most its
  capacity, and an empty walk had an empty list, of capacity `0`; the last node, `Last`, holds at
  most the capacity and a header), and the last is kept: given back if the list's share of
  the limit is just a header, kept as it is if it has that size, shrunk or grown in place by the
  child's `resize` (`CAllocSpec.resize_upTo`, the walk splitting on its released bytes' `if`), or replaced by a new node from
  the child's `alloc` (`CAllocSpec.alloc_cown`; the old one given back, the new header's words
  stored over the granted bytes as `wpts`: `region_storePacked_wpts`, `region_store_wpts`), or
  kept as it is when the child has no room (the result `false`). The new `size` word of a node
  resized in place is a packed store into a `wpts` word in the caller's thread
  (`ThreadLocal.store_sized`). Every path ends in `Kept`: a whole node with `end_index` `0` and no
  next node, which `fsym` folds from the node's parts (the stored size read back,
  `packedRoundTrip`; the regions relabelled and joined). The kept nodes are the arena at epoch
  `e + 1` (`node_keep`: the kept used node is the first used node with its whole buffer as the
  tail, the kept free node the free list; the arena's capacities are the kept buffers' sizes);
  a limit of `0` takes `free_all`'s path (`bumps_restart`).
  **The child's fee** (coordinator decision 2026-10-13): the arena pays its child's fee for each
  node, so `own` keeps a reservoir of it, `ChildAlloc.cown = CI.own ⋆ ∃ φc > 0, CI.fee φc`. The arena's
  creator supplies the reservoir; it is the arena's share of its child's fee. A node's fee is
  paid out of the reservoir (all of it, or half of it with `FAllocInv.fee_half`), and the child's
  `free` of a node refunds into it (`FAllocInv.fee_join`, from the obligation `FAllocInv.fee_add`
  that every allocator's fee is fractional). For a child without a fee the reservoir is `emp`.
  **Headers over `wpts` words** (coordinator ruling 2026-10-14), for every path that makes a
  node. A node the child has just granted has no `apts` header: the child grants a plain
  region, an older atomic location of another size may lie over the header bytes, and the
  header's plain stores keep it (kernel-checked, `HeaderTagCX.lean`: `no_header_apts_triple`;
  only `wpts`, an owned word under any location, holds: `header_wpts`). The model obstruction is
  fixed (MM-21, per-byte retirement): a mixed-size atomic op retires a stale location when every
  access to the bytes it shares with it happened before it, which the owner of the word has, so
  every atomic op on a `wpts` word has a thread rule (kernel-checked, `HeaderMixCX.lean`:
  `size_load_reads`, `size_load_rule`, a `FixedBufferAllocator` buffer with a stale 16-byte
  location over the end of one grant and the start of the arena's node; before MM-21 that load
  threw `.unspecified`). The retaining modes, which reallocate a node when the child cannot
  resize it (`alloc` then plain header stores), are proved over `wpts` header words (above); the
  patched arena's `alloc`, which makes nodes too, is proved over them as well (`alloc_spec`).
  The whole epoch token shows that no grant is outstanding (`own_epTok_empty`), so every byte of
  every node is junk or the first node's tail (`BumpFacts.cov`) and turns back into a region
  (`EUpd.junkRegion`); `Upd.bump` mints the next epoch's token (the old one is dropped,
  `EUpd.dropEp`), the receipts and claims revert to the nodes (`bumps_release`). It
  walks both lists (`Zig.loop`, `CTriple.loop`) and calls the child's `free`/`resize`/`alloc`. The
  bytes cannot be left out: revocation withdraws only ghost state, and **no**
  `{I.own} reset(.free_all) {I'.own ⋆ I'.fee φ}` holds next to `FAllocSpec`s `I`, `I'` with `I.own`
  true after `init` (kernel-checked, `ArenaObstruction.not_reset_own`: an `alloc(8)`, `reset`,
  `alloc(8)` client would hold two separate grants that the run puts at one byte of the child's
  buffer). The client gives its grants back without tracking the grant map: by `free` or by the
  ghost `ResetLedger.ret`, each of which refunds the grant's fee; a client that keeps a grant cannot
  call `reset` (`granted_epTok_false`), and a leaked grant blocks `reset` for good.

## Allocator identity and arenas (M01)

*(Merged from `docs/allocator-identity.md`, word for word.)*

Every allocator is translated from its Zig code ([allocator-model.md](allocator-model.md)) and
proved down to the OS primitives (OSM-01):
`std.heap.FixedBufferAllocator` (`tests/roadmap/alloc-fba`: `FBA.fallocSpec`,
`Client.client_spec`), `std.heap.PageAllocator` (`tests/roadmap/alloc-translated`) and
`std.heap.ArenaAllocator` (`tests/roadmap/alloc-arena`, [alloc-arena.md](alloc-arena.md)). An
allocator's identity is its state and its token in the full-state logic, not a block kind: its
slices lie in the blocks it gets from its child or the OS (`.mapped`, a global or stack buffer), and a
slice it did not grant has no token.

The hand-written model that gave each allocator an id and its blocks the kind `.owned a`
(`ZigLean/Mem/Owned.lean`, `OwnedPolicy`, `OwnedAlloc`, `AllocRef`, `Mem.allocators`, premise
ALC-07) is deleted ([allocator-model.md](allocator-model.md#the-removed-hand-written-models)),
with its executable regressions (`tests/roadmap/allocator-identity`). No theorem rested on it:
its proof layer (`ZigLean/Sep/Owned.lean`, `ZigLean/Sep/ArenaClient.lean`) was retired before
([alloc-spec.md](alloc-spec.md), "Retired claims").

### Theorems

M01's theorems are stated over the translated `std.heap.ArenaAllocator` in the full-state logic
(`tests/roadmap/alloc-arena`, [alloc-arena.md](alloc-arena.md)):

* cross-allocator frees: a `free`, `resize` or `remap` through the arena needs the arena's token
  of its current epoch, and with it the slice lies past the header of one of the arena's used
  nodes (`node_granted`); a slice of another allocator or of an older epoch has no token,
  so no triple admits it. Natively a foreign free panics (`ArenaObstruction.foreign_free_panics`).
* reset: `reset(.free_all)` keeps every other resource (`reset_free_all_frame`, any frame) and
  ends at the next epoch with no grant (`reset_free_all_spec`); `deinit` gives every node back to
  the child (`deinit_ct`). The retaining modes end at the next epoch with no grant too and state
  the capacity they keep (`reset_retain_capacity_spec`, `reset_retain_with_limit_spec`, over
  `ownC`, the arena's state with the capacity `cu` of its used list and `cf` of its free list):
  `retain_capacity` keeps exactly `cu` and `cf` when it returns `true`, and `retain_with_limit`
  keeps each list's share of the limit rounded down to even (`v0 = min l cu`,
  `v1 = min (l - v0) cf`; `v - v % 2` each); either keeps at most `cu` and `cf` always. Every
  node goes back to the child except at most one per list, which is kept as it is, shrunk or
  grown in place, or replaced (`loop66_ct`).
* the production-style client: a request-scoped session (`session.zig`, `Session/*.lean`). Every
  request copies its fields into the scope through `create` and `dupe`, answers from the copies and
  leaves them there; the scope is reset after every request, answered or out of memory, and
  deinitialized at the end. `Session.serve_spec` proves it once, for every list of requests and every
  allocator with a reset and a deinit (`Zig.ResetScope`: `CAllocSpec` in every epoch, a
  `ResetLedger`, the reset's and the deinit's triple): each request gets the checksum of its fields or
  `null`, the epoch counts one reset per request, and the end state is `closed`. The instances are
  the patched arena over every child (`Session.arenaScope`; closed: the child's own state, no grant)
  and the `FixedBufferAllocator` itself (`Session.fixedScope`). `Session.arena_session_start` closes
  the arena's instance over the translated fixed buffer from the program's start memory; a block of a
  second allocator, made before the session, keeps its value across both resets and the deinit. Every run that ends
  has the two replies and that value as its result, and the ledgers of the arena and of the second allocator end without
  a grant (`arenaDone`, `logDone`; `Zig.noGrants_gfrag_false`), the second allocator's buffer whole again. Limits: the
  closed statement binds the ledgers' names by `∃`; that the arena's empty ledger is the one the session used is
  `Session.arenaDeinit_ct`. For the arena's child the end state says its own state and some part of its fee, not that the
  whole fee is back (`ChildAlloc.cown` hides the fraction that each node took).

### Limits

* Custom allocators have no hand-written model; E01 external contracts remain the route for an
  allocator from outside the program.

Checks: `bash tests/roadmap/alloc-arena/check.sh` runs the translated arena's executable
regressions (`AllocArena/Eval.lean`, against the native run) and prints the axioms of the M01
theorems over it.

## Legacy models

The hand-written arena model (`.owned a` blocks in `ZigLean/Mem/Owned.lean`, ALC-07) and its
`std`-mode executable checks (`tests/roadmap/allocator-identity`) are deleted
([allocator-model.md](allocator-model.md#the-removed-hand-written-models)); its proof layer
(`ZigLean/Sep/Owned.lean`, `ZigLean/Sep/ArenaClient.lean`) was retired before, and M01's statements are made
over the translated arena ([alloc-spec.md](alloc-spec.md), "Retired claims"): a slice the arena
takes back lies in one of its nodes (`node_granted`), and `reset(.free_all)` keeps every
other resource (`Code.reset_free_all_frame`). The session client of M01 is proved over the patched
arena, whose `alloc` is proved. In the arena's specification a use after a retaining reset is a
permission
violation twice over: `reset` takes back every byte of every node (`Covers`, as for the
`FixedBufferAllocator`'s `reset_spec`), and its epoch bump makes every kept token stale. A `free`
on an arena without a node is a permission violation: there is no token of the current epoch for
it.
