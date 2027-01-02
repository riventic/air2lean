# Proof automation: the symbolic executor `fsym`

`fsym` proves a triple about generated code in the full-state logic (`FTotalTriple P c Q`,
`FTriple P c Q` or `L.T P c Q` for any `FLogic`, [sep-full-state.md](sep-full-state.md)), an
error outcome (`FErrTriple E P c Q`, §Error outcomes), or
about a concurrent function read in the caller's thread (`CTriple P x Q`), by walking the
program. A proof about a module supplies its invariant and the statement, and
nothing else: the generated code is walked by general rules from the library (CLAUDE.md,
"General tactics over module-specific ones").

```lean
import ZigLean.Sep.Fsym.AutoAll

theorem ffree_spec (ctx : Ptr) (N : BumpBuf) (γ e : Nat) (s : Slice) (k : Nat) (ra : BitVec 64) (φ : Frac)
    (bs : Array Byte) (hlen : s.len.toNat = bs.size) (hpos : 0 < bs.size) :
    FTotalTriple ((finv ctx N γ e).own ⋆ (finv ctx N γ e).granted s.ptr k φ bs) (impl.free ctx s k ra)
      (fun _ => (finv ctx N γ e).own ⋆ (finv ctx N γ e).fee φ) := by
  fsym
```

The updates of the state at the returns (`EUpd P Q`: here the ledger's part of each branch of
`free`) are the state family's, registered with `@[fsym_upd]` (Registered updates, below). A module
whose state is not of such a family passes its own as `fsym [u, …]`.

`ZigLean.Sep.Fsym.AutoAll` is the one import of a proof: `fsym` with every rule of the library
(arrays, typed values, error unions and optionals through pointers, regions, blocks, the
allocator wrappers, the mapping primitives), the loop rules, the start memory and the claim
witnesses. `tests/roadmap/one-logic/check.sh` fails when a library module that declares an `fsym`
rule is not reached from it.

The users are the translated `FixedBufferAllocator` (`tests/roadmap/alloc-fba/AllocFba/Full.lean`:
all four `FAllocSpec` fields, including the refined `resize` field, by a bare `fsym` over a
generated invariant; the entries as thread triples `FTTotalTriple` in `Threads.lean`) and the translated
`PageAllocator` (`tests/roadmap/alloc-translated/PageSpec.lean` for x86_64-linux and
`PageSpecMacos.lean` for aarch64-macos: `free`, refined `resize`, `remap`; the invariant is
`PageTok.lean`; `PageAlloc.lean` proves the concurrent `alloc` with the `CTriple` backend). The page
proofs walk the generated code down to the OS mapping primitives (`mmap`, `munmap`, `mremap`,
premise OSM-01) with the library rules of `ZigLean/Sep/Os/Mmap.lean`. Small library-only
examples are in `tests/roadmap/sep-auto/` (CI: the `lean` part, step "Full-state separation
logic"; `Conc.lean` for the concurrent backend: atomics, an indirect call through a table, a loop
with its invariant).

| Proof | heartbeats (default budget 200k) |
| --- | --- |
| FBA `alloc` | 65k |
| FBA `resize` (refined) | 159k |
| FBA `remap` | 149k |
| FBA `free` | 31k |
| FBA creation | 2k |
| page (linux) `free` / `resize` / `remap` | 9k / 72k / 89k |
| page (macOS) `free` / `resize` / `remap` | 9k / 73k / 59k |
| page `alloc` (concurrent, `CTriple`) | 89k |

FBA `Full.lean` is 53 lines, the statements and a bare `fsym` for each (since 2026-12-24: the
invariant is generated and the updates of the returns are the library's, `@[fsym_upd]`; the
handwritten version was 1025 lines, and the one with the ledger's updates by hand about 790); the page specs are 80 lines each (the legacy proofs were 582 and 501). Elaboration
on a loaded machine (load average about 17): FBA 66 s, each page spec 17 s, one theorem at a time
(`-j1`). The largest single cost is `omega` (`trace.fsym.prof`, 2026-10-12): the three linux page
specs make 986 `omega` calls (80k of their 170k heartbeats), 235 of them fail (17k: probes of
rules, providers and cases that do not apply, about 70 heartbeats each); FBA's four entries make
788 calls (75k of 228k), 364 failed (13k). The rest of the cost is spread over many successful
calls with 20 to 30 facts.

## Modules

* `ZigLean/Sep/Fsym/AutoAttr.lean`: the registries. `@[fsym]` marks a step rule (a triple about
  one command) or a pure lemma (§How it works, "Pure lemmas"); `@[fsym_atom]` marks an assertion
  that `fsym` keeps opaque (also for imported constants, such as the library's `Junk`); the simp sets `fsym_norm` (programs) and `fsym_arith`
  (arithmetic side goals); `@[fsym_plan]` registers a **range law**
  `X … lo m … ⋆ X … m hi … = X … lo hi …` (checked when the attribute is added; the planner's
  table is data, never code `fsym` evaluates: no `evalConst`), a **sum law**
  `X … (a + b) … = X … a … ⋆ X … b …` or a **zero** `X … 0 … = emp` (§Sum laws), `@[fsym_drop]` a drop lemma
  `EUpd (X ⋆ R) R` for atoms left over (knowledge, claims), `@[fsym_view]` a view lemma
  `EUpd X Y` of one atom (§Views), `@[fsym_inv]` a loop's invariant, measure and exit post, per
  mode of the walk (plain, credits; §Loops), `@[fsym_upd]` a **ghost update** `EUpd P Q` of a
  library family, tried at returns ("Registered updates", §How it works).
* `ZigLean/Sep/Fsym/AutoClaims.lean`: byte-range claims (`docs/sep-full-state.md` §Byte-range
  claims): `bclaim_split` is their range law, and claims left over are dropped (`claim_drop`).
  Import it (not just `Auto`) to prove allocator specifications: grants carry claims.
* `ZigLean/Sep/Fsym/AutoRules.lean`: the rule library. Structural steps over any `FLogic`, step
  rules (loads, stores, pointer operations, checked `+ - % /`), the fields of typed values
  (`EncField`, §Fields),
  providers (`AddrOf`, `Reaches`, `Live`, `Active`; §Providers), pointer `==` across live blocks
  (`ptrEqAddr_live`), the planner's local updates (region
  split/join/weaken, share halves/join/weaken/raise), entailment combinators, and the arithmetic
  lemmas (masks, overflow bits, shifts, no-wrap rewrites, atoms for `omega`).
* `ZigLean/Sep/Fsym/AutoConc.lean`: the concurrent backend's rules (`C.step` & co., the oracle
  pick, indirect calls), the `fsym_norm` lemmas of concurrent bodies, the atomic rules as
  `@[fsym]` rules, and sequential rules that concurrent code reaches (`@ptrFromInt`, `@divExact`).
* `ZigLean/Sep/Mem/IntSteps.lean`: the step rules of the other checked integer operations, each
  for both signednesses and every width: `@mod`, `@divFloor`, `@divCeil`, signed `/`,
  `@divExact` and `@rem`, negation, the checked shifts of a width that is not a power of two
  (`shlChk`, `shrChk`) and `@shlExact`/`@shrExact`. Each premise is the model's own condition (a
  nonzero divisor, not `minInt / -1`, a count below the width, an exact result); an unsigned
  result is stated by its value, a signed one as an equation, whose value the solver reads
  (`toNat_sdiv`; `srem_eq_zero` for an exact division, a C pointer difference). The
  signed-overflow and shift-count conditions are in `fsym_arith` as values, so the generated
  guards prove them (client: `tests/roadmap/zig017/divceil/DivCeil/Proof.lean`, every generated `@divCeil`).
* `ZigLean/Sep/Fsym/FastFloat.lean`: the step rules of the flagged float operations
  (`ZigLean/Float/FastOps.lean`, [research/F03.md](research/F03.md)). An operation gives its expression
  and needs that it `Fits`; a use (`Float.fastObserve`) gives some `Permitted` float, so a proof holds
  for every rewrite the flags allow. A vector operation has the premises and the facts of its lanes
  (`vecFastAdd`, …). Regression: `tests/roadmap/sep-auto/SepAuto/FastFloat.lean`; client through generated
  code: `tests/roadmap/fast-math/FastMath`.
* `ZigLean/Sep/Fsym/Lanes.lean`: elementwise vector operations (`Vec.mapM`) from the rule of the scalar
  operation (`FTotalTriple.vecMapM`), and the steps before a local rest
  (`ThreadLocal.vecMapM_bind`, `bind_bind`, …), by which a composite operation is local in a thread. A new vector operation is a one-line `@[fsym]` instance.
* `ZigLean/Sep/Fsym/AutoThread.lean`: the thread backend (`TLogic`, `Th.step` & co.), the
  locality providers that make a sequential rule a thread rule (`ofSeq`), and the native thread
  rules as `@[fsym]` rules (§Threads).
* `ZigLean/Sep/Core/ErrTriple.lean`: the error-outcome judgment `FErrTriple`, its structural
  rules, the rules of the commands that throw and the structural steps of its backend (`Er.*`;
  §Error outcomes).
* `ZigLean/Sep/Fsym/AutoWP.lean`: the library's rules of a thread's run in a protocol
  (`Proto.WP`: `MemM` segments of a thread that owns its part, `spawn`, `join`; §A thread's run
  in a protocol).
* `ZigLean/Sep/Atomic/AtomicPlain.lean`: plain loads and stores of owned words that keep their
  tag constraint, one family for every constraint (§Atomic words).
* `ZigLean/Sep/Mem/Parts.lean`: loads and stores of a struct whose fields several parts own
  (`ReadsAt`, `AlignedAt`, `load_reads`, `storeBytes_parts`; §Parts).
* `ZigLean/Sep/Alloc/Region.lean`: the region library (`up (regionIn …)`): `@memset(_, undefined)`,
  item stores and the read-back of a stored item, `@memcpy` between separate regions, the
  pointer order `ptrLe`/`ptrLt`, and the memory fact `MemFacts.regions_apart` (two separately
  owned regions lie at disjoint address ranges; `@[fsym_facts]`: `fsym` adds it for a pair of
  regions when it needs more facts, `MemFacts.pre` puts it in the context by hand).
* `ZigLean/Sep/Mem/Items.lean`: the items of a region that a loop fills in any order, field by field
  (a local `undefined` array): `HasItem T bs i` and `itemAt T bs i`, the load of an item that is
  there and the store of one field (`regionLoadItemOf`, `regionStoreFieldOf`). The loop's invariant
  speaks of `HasItem`/`itemAt` only; `free_room_region` (`Core/Room.lean`) frees the array.
  An array filled in order has `FirstItems f bs n` instead: the first `n` items are `f 0 … f (n - 1)`,
  where `f` may be a recurrence. The store of item `n` extends it, a load of an earlier item is `f i`
  (`regionLoadFirst`), and `EUpd.region_firstItems` turns the full region into a `[n]T` value.
  Zig 0.14.1 and 0.15.2 read `w[i]` from a copy of the whole array (`Zig.loadCopy`, bytes that may be undefined): the
  copy keeps every item that is there (`ItemsKept`, `regionLoadCopy`), and an item read of it is the region's item
  (`copiedItem`, `copiedItemFirst`; `ZigLean/Sep/Mem/ItemCopy.lean`).
  Regression: `tests/roadmap/sep-auto/SepAuto/Filled.lean`.
* `ZigLean/Sep/Mem/ArrRegion.lean` (imported by name, not by `AutoAll`): a buffer that is filled up to a length. The
  invariant says `Filled bs xs`, the region's first items are the list `xs`. `memcpyFill` (`@memcpy` of a part of an
  array) and `memsetFill` append to `xs`, `Filled.over` is a store over an item, and `EUpd.region_items` turns the full
  region into `arr`. `FTotalTriple.arr_slice` lifts a contract about a slice to the whole array. Pass the two
  `FTotalTriple` rules to `fsym` as arguments; what the caller says about the bytes is a pure lemma of its own
  (`padded` in the regression, the same file; `Buffered.done` in `tests/roadmap/std-sha2/StdSha2/Rules.lean`).
* `ZigLean/Sep/Fsym/Auto.lean`: the tactic.

### Range laws

For an atom of `Q` whose head `X` has a range law, the planner carves it out of a state atom of
`X` with the same other arguments that covers it (the law twice, backwards:
`X lo hi ⟶ X lo a ⋆ X a c ⋆ X c hi`); when none covers it, adjacent state atoms (the second from
the first's end) are joined first (the law forwards). The law's hypotheses are side goals of the
arithmetic solver. A head with a law is an atom (never unfolded). Regression:
`tests/roadmap/sep-auto/SepAuto/Plan.lean` (claims and a user's own range assertion).

### Sum laws

`@[fsym_plan]` also registers a **sum law** `X … (a + b) … = X … a … ⋆ X … b …` (either way
round; the count is a natural number): the library's are `credits_add` and `spent_add`
(`Tick.lean`) and `turns_add` (`Turns.lean`). For a determined atom `X n` of `Q` that the state does not hold as stated, the
planner joins the state's atoms of `X` with the same other arguments that no atom of `Q` takes
(`X c`, the law backwards) and splits `X n` off (the law forwards, `X c ⟶ X n ⋆ X r`). The rest
`r` is `c` without the addends of `n` when they are among those of `c`, numerals counted as one
sum (`credits (k + 3)` pays `credits (k + 1)` and leaves `credits 2`); otherwise it is `c - n`
when the arithmetic solver proves `n ≤ c` from the facts, and none when it proves `c = n`. So a
step or a call takes its credits from the credits held (`tick_credit`, a contract with a declared
count), and the receipts of several steps and calls are one sum in the postcondition. The pass runs
after the range laws. An unknown in a count (`credits (R - (?n + 1))`) is first the number that a fact of `Q` gives it
(`⟪?n = e⟫`, the runs left of a counted loop); an atom whose count stays unknown is matched by unification.
Where the state holds no atom of `X` at all, `X n` with `n = 0` by the facts is nothing, by the head's **zero**
`X … 0 … = emp` (`credits_zero`, `spent_zero`, `turns_zero`): the receipts that a loop's invariant counts, at the
loop's entry.
A head has one sum law and one zero. Regression: `tests/roadmap/sep-auto/SepAuto/Sums.lean` (steps, calls by
contract, counts by the facts, an unknown that a fact gives, a count of zero, a user's counted assertion with another argument; rejected: more
credits than held, a count that may not be zero).

### Providers

A rule takes what it needs of the memory from a **provider**, a property of every memory that
holds the precondition `P`: `AddrOf b A P` (block `b` at address `A`), `Reaches b k P` (at least
`k` bytes), `Live b k P` (live, at least `k` bytes), `Active t P` (the tag `t` of a share is
active). A provider kind `K` is a constant with a lemma `K.of_within : K … X → Within X P → K … P`.
`fsym` proves a provider goal by

* an **atom lemma** (`@[fsym_provider]`, conclusion `K … X` of an atom `X`: a region, a typed
  value, `known`, an untagged share, an allocator's own state) on one of the parts of `P`, or
* a **lemma about the whole precondition** (`@[fsym_provider]`, conclusion `K … P` of a variable
  `P`), whose hypotheses are goals again: `Within X P` (a part of `P` that unifies with `X`),
  other providers (up to `providerDepth`), blocks, arithmetic. `Reaches.of_live`;
  `Reaches.shareW`: a share whose tag is active (`Within (bshare b q k t) P`, `Active t P`);
  `Active.root`; `Active.gauthP`: a ledger's authority at its epoch under an active parent.
  `Live b l k` (live bytes from `l` to below `k`) comes only from owned bytes: a share bounds
  no first live offset (MM-19). A rule that needs a live block up to a bound takes `Live b l k₀`
  and `Reaches b k` apart (`Live.reach`, not a provider: with `Reaches.of_live` it would cycle),
  so the first live offset comes from owned bytes and the bound from any part (a node's share).

A provider lemma about a command (`ThreadLocal P (c …)`, §Threads) is a candidate only for the
goals about `c` (`normCmds`, `cmdHeads`, `providerLemmas`): the goal's command is compared by its
head constant. A command that is not an application of a constant as written (a definition that
the search unfolded: a `let`, an applied `fun`) is first put in weak head normal form, so its
head is read, unified and unfolded as any other; a command without a head constant (a variable
applied) gets only the lemmas about any command. No lemma is unified with another command, which
would unfold both at default transparency. Regression:
`tests/roadmap/sep-auto/SepAuto/Threads.lean` §Providers by the command's head.

The candidates are tried in order, with backtracking over the rule's later side goals; the goals a
candidate leaves must all be proved. If each candidate leaves one of the rule's own arithmetic goals
open, the first candidate whose goals the facts do not refute counts (a share that ends before the
bytes asked for gives way to a longer one). A rule with a refuted side goal is tried again with the
facts of the state's atoms before the walk unfolds its command. So a node pointer reaches its node's
end through a share tagged with the arena's epoch while the tail region may be empty, and pointer
`==` of two pointers into blocks that may differ (`ptrEqAddr_live`, a thread rule read sequentially
too: both at live bytes in bounds, or both past a live byte; one past a full node is past its header
and within its share) gives `decide (b = b' ∧ p.off = q.off)`; an invariant may provide the liveness
of a block it owns no bytes of in the precondition (the arena's `grant_live`: a grant lies past an
owned word of its block). The Boolean test becomes facts (`b = b'` substitutes the block).
`fsym_entail` closes a goal `Within X P` the same way, through definitions of `P`. Regression:
`tests/roadmap/sep-auto/SepAuto/Providers.lean`.

### Fields

A struct of generated code is one typed value `up (pts p a s)`, read and written whole (the
`pts` rules) and by field: `EncField T U o get set` (`AutoRules.lean`) says that the bytes
`[o, o + size U)` of every encoding of `s : T` decode to `get s`, and that bytes decoding to `v`
written there make an encoding of `set s v`. The `@[fsym]` rules `FTotalTriple.encField_load`/
`_store` (`Typed.lean`, also at byte 0 and through an item pointer `p.elem size i`) load `get s`
and store into `set s w`; their side goal
`EncField T U o ?get ?set` is solved by `encFieldOf?` (`Auto.lean`): it reads the fields off the
struct's decoding (`do pure { f := ← Enc.decodeAt bs o, … }`, as the translator writes it and as
`Slice` decodes), finds the field that holds byte `o`, proves its `EncField` from the decoding
(`result_bind_eq_pure`, `decode_write_*`) and descends into a field of a field by
`EncField.comp` (a slice's `len` in a list header: `get := fun s => s.items.len`).

A tuple in memory has a dictionary and no instance (`Enc.tupleCons`, `Enc.tupleLast`,
[aggregate-casts.md §Tuples in memory](aggregate-casts.md#tuples-in-memory)), so a field is
derived at the encodings that the goal names. `tupleFields?` reads the offsets and the fields'
dictionaries off it, and the field is the library's `EncField.tupleHead` or `EncField.tupleLast`
under one `EncField.tupleTail` for each field before it (`AutoRules.lean`, from
`Enc.tupleCons_decode_extract` and `Enc.tupleCons_decode_write` of `ZigLean/Mem/TupleLaws.lean`):
`get` is the right-nested projection (`fun s => s.2.1`), `set` the tuple with that component
replaced. The lemmas are stated for every arity, offsets, element types and dictionaries (so both
byte orders); `fsym` needs the offsets and sizes to be numbers. A field whose bytes overlap
another's gives no field. A tuple in a struct, a struct in a tuple and a tuple in a tuple go
through `EncField.comp`. Regression: `tests/roadmap/sep-auto/SepAuto/Tuples.lean` and, on
translated code at each Zig version, `tests/roadmap/tuple-memory/TupleMemory/<version>/Walk.lean`.

A type that is neither a struct nor a tuple has the **views** that the library registers: a theorem `EncField T U o get
set` marked `@[fsym]` (`ZigLean/Sep/Mem/EncViews.lean`). `encFieldOf?` takes the first one, in
declaration order, whose types and encodings unify with the goal's and whose hypotheses hold (an `EncField` by the same
search, any other by `decide`), and writes its `get` and `set` out (`normView`). Registered:
`EncField.vectorItem` (an item of an array, or a view inside it) and `EncField.bits` (any two types
stored as an integer without padding between its bytes, the class `BitRep` of
`ZigLean/ByteViews.lean`: integers of whole bytes, floats, arrays of them; both byte orders). So a
`u8` of a `u32` cell loads `x.extractLsb' 8 8`, and its store leaves `putBits x 8 y`. A byte
is read alike at every whole-byte position of an integer (`byteBits_whole`), because `byteBits`
reads a `Byte.part m` only for `m < 8`, which every write keeps (`Byte.PartLt`). A decoding of
another shape, an access that straddles fields, or a type whose bytes are not data or not all valid
(a pointer, `bool`, an enum) gives no field: the rules do not apply. Regression:
`tests/roadmap/sep-auto/SepAuto/ByteViews.lean`.
Equations of such values (`{ h with capacity := c }` against a module's `hdr ptr len cap`) are
proved field by field up to arithmetic (`proveEq` unfolds a user definition of a value; a fact
`p.elem 4 i = p.elem 4 j` by `congrEq`). Regression: `tests/roadmap/sep-auto/SepAuto/Fields.lean`.

An owned array `arr p vs` is accessed at `p.elem size i` by the item rules (`Mem/Arr.lean`) and
through any other pointer of its block by its offset (`arr_loadAt`, `arr_storeAt`): a pointer that
moved (`p.add k`), an index before it, a C pointer's signed index (`Ptr.elemSigned`). The item is
`(q.off - p.off) / size`; a pointer between two items or outside the array has no rule. The
applications `vs[i]` and `vs[j]` of equal indices are equal although their bounds are other proofs
(`congrArgs`, the congruence of `congrEq` and `proveEq`: proofs and instances follow the arguments
they are about). A load of `n` items as one `[n]T` (`buf[k..][0..n].*`, the read of
`std.mem.readInt`) is `itemsAt vs k n` and leaves the array whole (`arr_loadVecAt`,
`Mem/ArrVec.lean`), and an item of that value is the array's item (`itemsAt_getElem`). Regression: `tests/roadmap/sep-auto/SepAuto/ItemPtr.lean`.

An owned array **value** `pts p a v` (`v : Vector T n`) is read and written by item as well: at a literal
index by the views above, and at an index the code computes by `vector_loadElem` and `vector_storeElem`
(`Mem/Typed.lean`). `fsym_norm` reads `(v.set i x)[j]` at literal indices as `x` or `v[j]`
(`vectorGetSet`). `FTotalTriple.store_value`, named by the caller, makes a value stored over a whole block
that typed value; by default its bytes stay a region. A load of `n` items as one `[n]T`
(`buf[k..][0..n].*`, the read of `std.mem.readInt`) is `itemsAt vs k n` and leaves the array whole
(`arr_loadVecAt`, `Mem/ArrVec.lean`). Regression: `tests/roadmap/sep-auto/SepAuto/Filled.lean`.

### Atomic words

A word that atomic ops use (`apts p v`, `aptsE p v`: owned bytes `abytesAt` with the atomic tag
`(p.off, 8)`; `wpts p v`, `wptsE p v`: with any tag constraint, as in memory an allocator handed
out as plain bytes) is also read and written by plain loads and stores: the arena's `reset`
stores its list heads and a node's header words, `allocatedSliceUnsafe` loads a node's packed size
word. A plain access checks no tag, and a write keeps every cell's tag (`Holds.write`), so the
rules of `ZigLean/Sep/Atomic/AtomicPlain.lean` keep the word's tag constraint, and the atomic ops
still apply afterwards. They are stated once, for `tptsE p tg v` with the constraint `tg`
explicit: `tptsE_load`/`_store`/`_storeBytes` (a value of any 8-byte type, or bytes that decode to
one) and `tptsE_loadPacked`/`_storePacked` (a packed struct over a `BitVec 64` word, whose
generated `Enc` is its bits' encoding), the byte rules `load_abytesAt`/`storeBytes_abytesAt` (the
analogues of `Ops.lean`'s `…_bytesAt` rules) with the word's facts. `aptsE`/`apts` are the family
at the word's own location (definitionally, `aptsE_tpts`), `wptsE`/`wpts` at some constraint
(`wptsE_tpts`, `FTotalTriple.wptsE_of`); since `fsym` matches atoms by their head, each has the
family's rules under its name as `@[fsym]` instances (`aptsE_load`, `apts_loadPacked`,
`wpts_store`, …). Regression: `tests/roadmap/sep-auto/SepAuto/AtomicPlain.lean`. In a thread the same rules
apply through `FTTotalTriple.ofSeq`: the word's 8 bytes are owned (`@[fsym_provider]`
`OwnsPtr.apts`/`.aptsE`/`.wpts`/`.wptsE`, instances of `OwnsPtr.tptsE`), so the access is local.
An atomic op on a `wpts` leaves an `apts` (MM-21), which `apts_wpts_view` shows as a `wpts` where a
rule, a return or an update wants one. A struct over several parts needs its
whole range owned: `fsym` splits the range where a part of the precondition starts and joins
the parts' own ranges (`ownsJoin` in `solveSides`, `OwnsPtr.join_at`), as it composes the
struct's `ReadsAt` from its fields. Regression: the `…_thread` theorems of
`tests/roadmap/sep-auto/SepAuto/Parts.lean`.

### Parts

`checkParent` checks the parent object's extent and alignment without reading its contents.
`FTTotalTriple.checkParent_live` and its sequential form use the live lower and upper bounds
from owned cells in the same block. The two bounds may come from different cells. The parent
must still be aligned. `SepAuto.Providers.parent_fields` covers the interior pointer of a
discarding writer, and `parent_bytes` uses a region and an owned byte tail. The negative
examples reject oversized, under-aligned and unrelated allocations.

A struct whose bytes several parts of the precondition own (the arena's header: its child
allocator's bytes as a region, its list heads as atomic words; a list header as one atom per
field) is loaded and stored whole by the parts' own rules (`ZigLean/Sep/Mem/Parts.lean`), so each
part keeps its view and an atomic word its tag:

* **Loads** read. The provider kind `ReadsAt q n D P` says that the `n` bytes at `q` are in a
  live block and satisfy `D` in every memory that holds `P`; `AlignedAt q al P` that `q`'s
  address is aligned. The parts provide them for their bytes (`@[fsym_provider]`
  `ReadsAt.pts`/`.ptsField` (a field of a typed value, by its `EncField`)/`.aptsE`/`.apts`/
  `.regionIn` (bytes that decode to a value), `.regionInEnc` (a region that holds a value's
  encoding), `AlignedAt.pts`/`.aptsE`/`.regionIn`/`.addr`). For
  a struct that decodes its fields one after the other, `fsym` composes its bytes from its
  fields' (`readsStruct` in `Auto.lean`: each field a provider goal again, `ReadsAt.base` and a
  `Reaches` bound for the extent, `ReadsAt.field`, and the struct's decoding of the fields'
  values). `FTotalTriple.load_reads` loads the value; `fsym` tries it after every other rule, for
  every load (a node's `next` pointer from a region that holds its encoding).
* **Stores** write. `FTotalTriple.storeBytes_parts` executes a write by pieces (`Parts`,
  `storeParts`): one write and the writes of its pieces leave the same blocks and atomic layout
  (`storeBytes_two_run`; only the record of accesses differs, which no assertion reads). When no
  rule stores a struct, `fsym` cuts its encoding (`Enc.fields N [(o, Enc.encode x), …]`, as the
  translator writes a struct's `Enc`) at its fields (`fields_extract`, sizes by `LawfulEnc` or a
  struct's layout, `LayoutOk` checked on numbers), stores each field as a typed value by the rule
  of the part that owns it (a struct-valued field again by its pieces) and the padding as bytes
  (`storeSplitRule?`).

Regression: `tests/roadmap/sep-auto/SepAuto/Parts.lean` (the arena header loaded whole and its list heads
stored by `reset`, a list header held as one atom per field).

### Views

An atom may stand for another assertion over the same bytes: a **view lemma** `EUpd X Y`
(`@[fsym_view]`, one atom `X`) shows `X` as `Y`. Registered: an atomic word as the region of its 8
bytes (`apts_view`, `aptsE_view`, `wpts_view`, `AtomicPlain.lean`; one way, the region does not
keep the bytes' tag), an atomic word as a word with any tag constraint (`apts_wpts_view`), a
region as its owned bytes with its alignment and kind (`regionIn_view`), owned
bytes with those facts as a region again (`regionIn_fold`, `AutoRules.lean`), and an owned error
union `.ok x` or optional `some x` as its payload's cell and the rest (`errPayload_split`,
`optPayload_split`, `TryPayload.lean`; `PartOf` states both once), for a wanted typed atom of another
type inside it. A view of several atoms, `EUpd (X₁ ⋆ X₂) Y`, is a **join**: a wanted typed atom `Y` is
made of the state's atoms `X₁` and `X₂` (`errPayload_join`, `optPayload_join`; `joinLemma?`), as a
struct is joined from its fields. A view with an atom that unifies with the wanted one goes before one
that only has its head (`offered_arr` before `offered_arr_split`; regression
`tests/roadmap/sep-auto/SepAuto/Offer.lean`). The views also go before a rule of which a side goal is
refuted (the zero-size store's rule, for a value with bytes). The planner notes
each atom it did not find in the state (a rule's precondition, a return's postcondition); when
the step is stuck (no rule applies with more facts either; a return that neither the planner nor
the caller's updates close), `fsym` views every state atom of that atom's block whose view
provides its head (`viewStep`: `Y`'s atoms of the head unify with the wanted atom where they can,
which fixes a fold's alignment; the lemma's hypotheses must all be proved), and tries the step
again on the new state, whose facts and existentials open as usual. A view is kept only if the
walk gets past the step. So the arena's `deinit` gives a free-list node back to its child
allocator: the node's header words become regions, two regions of one block get the same labels
(`facts_regions_labels`), the planner relabels and joins adjacent regions (`joinOnce`) and carves
the granted region, whose size the grant's token names (`tok p bs.size …`). When the planner
pre-assigns unknowns by unifying atoms with the state's, a measure of an unknown (`?bs.size`,
`?l.length`: a token's argument, a field of a ledger fragment's tuple, under arithmetic) gives
only its value, never the unknown (`abstractMeasures`: `Array.size` is not injective, so the
token's `?bs.size` against the state's `old.size` must not take `?bs := old`, the bytes the
grant had before a write). The region planner carves the bytes at the size the token names
(`measuredSize?`), and the final match checks the token up to arithmetic.
Regression: `tests/roadmap/sep-auto/SepAuto/Views.lean` (a node given back, a load of a value's encoding,
a refund joined with a reservoir: two atoms of one head with unknown fractions take two state
atoms, a region viewed as bytes for a rule and folded back at the return).

### Structs

A struct that the translator generates (its `Enc` writes `Enc.fields N [(o, Enc.encode x), …]` and
decodes `do pure { f := ← Enc.decodeAt bs o, … }`) has a **layout** (`StructLayout T`,
`ZigLean/Sep/Mem/Struct.lean`): its pieces in address order, each field (`SField`: its type's
encoding, offset, its type's alignment, value) or a gap of padding, with the shape tiling its
bytes, `get` (the bytes of an encoding hold each field) and `of_pieces` (bytes that hold each field
decode to the struct: the decoding reads no padding). Everything else is stated once for all
layouts: `StructLayout.lawfulEnc` (the struct's `LawfulEnc` when its encoding holds its fields'
encodings, all lawful), `StructLayout.split` (its `pts` is its fields' `pts` and its gaps' bytes
`padBytes`, at an alignment that gives each field's) and `StructLayout.join` (the converse, the
pieces' labels read from the memory). The folds `pts_fold_encode`/`pts_fold_write`
(`@[fsym_view]`) turn owned bytes that are a lawful value's encoding into its `pts`.
`fsym` derives the layout from the decoding (`structLayoutOf?`, from `structFields?` as the field
rules do; `get` and `of_pieces` by the decoding's steps) and the struct's `LawfulEnc` from it
wherever it synthesizes an instance (`lawfulEncOf?`: the encoding's parts at the fields' offsets,
`fields_extract_sz`, each field's type lawful, by an instance or again by its layout). At a stuck
step (§Views) a struct atom of the wanted atom's block is split for a wanted atom of another type
(`splitFor`), and a wanted struct atom is joined from its pieces' atoms in the state (`joinView?`,
its value the struct of the fields' values); a view's alignment that the wanted atom does not fix
is the type's (`defaultAligns`). A type stored as an integer has the integer's `LawfulEnc`
(`bitsLawfulEnc?`, by `LawfulEnc.ofTag`: an exhaustive enum by its tags, a non-exhaustive one by
its bits, a packed struct by the value direction of its `LawfulPacked`), and no layout: it is one
piece. A packed struct with a float or union field, a union, a storage-wrapped field, a field of
size zero and an encoding that does not write each field where its decoding reads it get no
layout or no `LawfulEnc`: the folds and views do not apply (fail closed). Regression:
`tests/roadmap/sep-auto/SepAuto/Structs.lean` (a stored struct folded, its fields split and joined, a
struct with padding, a field of a field, the fail-closed cases); the lists witness's allocator
struct (`tests/roadmap/lists-fba/ListsFba/Witness.lean`) becomes its two words by `fsym_entail`.

## How it works

* **Sequential contracts** may use `L.T` with a fixed or universally quantified
  `FLogic`. The walker specializes the rule to the goal's logic before framing or
  binding. A partial contract cannot establish a total goal. See `SepAuto.Walk`.
* **Preconditions** are a flat list of atoms. Definitions that build assertions from `⋆`, `⟪φ⟫`
  and `FAssn.ex` (an invariant, a token, `pshare`, a projection of an `FAllocInv`) are unfolded;
  existentials and facts move into the context (conjunctions split, equations of a variable
  substituted, user definitions of facts unfolded; a term `t` that is not a variable, such as a
  field of the locals, equated to a constructor application `C …` or to a closed value of a type
  that is not arithmetic (`w.M = GMap.empty`) is replaced by it in the goal and the facts, so a
  `match` on `t` reduces: `substCtor`; a test `o.isSome`/`o.isNone` of an optional adds its
  constructor equation, `o = none` or `o = some a`: `opt_*`). An assertion-level `if c then X else Y`
  (`relBytes`, `newBytes`) takes the branch the facts decide; an undecided one stays an atom and
  is split at the next return (the whole goal, before the caller's updates are tried, if there
  are some, so that each case plans them with its own atoms; ledger #64), with its definitions
  unfolded also under its existentials (`SepAuto/StateIf.lean`).
* **Programs** are normalized with `fsym_norm` (the `MM`/`StateT` layer of generated code,
  binds, trivial results, field accessors of structure values), **at the head only**
  (`lazyMethods`): at `x >>= f` only `x` is simplified and the node rewritten (`bind_assoc`,
  `pure_bind`, `ite_bind`), the continuation `f` is not visited; at an `if` only the condition. A
  continuation is normalized once it is the head, so a step costs the same on a 900-line
  generated body as on a small one (normalizing the whole body pushes every continuation into
  both branches of each `if` before it). A call of a generated function is inlined; a vtable
  projection is reduced. Every rewrite carries its proof, a `rfl` lemma too (`StateT.run_bind`):
  as a definitional step it would leave the kernel to unfold `StateT.run`/`bind` against the
  rest of the program at a join of simp's proof (arena `resize` ran out of 10 GB there). So is
  each of the engine's own reductions of a projection of a structure value (`unfold1Eq?`,
  `reduceProjsEq`: a vtable projection, a hypothesis, the atoms of a precondition or a
  postcondition, a goal's field): one proof step per projection, as two definitional steps
  (`(a, c).2` to `c`, `c.f` to `s.f`) reach the kernel as the one comparison
  `((a, c).2).f =?= s.f`, which can exhaust its recursion on a literal field (ledger
  `kernel-proj-ctor`).
* **Facts of atoms** (`@[fsym_facts]`, `AtomFacts X φ`): an atom that owns memory at a pointer
  implies the pointer's block, a nonnegative offset and, for a region, its alignment
  (`facts_region`, `facts_bytes`, `facts_pts`, `facts_apts`, `facts_aptsE`). When the walk needs
  more facts (a rule whose side goals fail, an undecided `if`, a reachable panic, a return the
  planner cannot close), the facts of the precondition's atoms that the context lacks are added
  (`pre_fact`) and the step is retried; so a pointer whose block the context does not know
  (a field of a node, an argument) gets one from what the precondition owns at it. A facts
  lemma may need the memory, or be about an ordered pair of atoms (`MemFacts X φ` with `X` an atom
  or `X₁ ⋆ X₂`, `pre_mfact`): a token names a grant of its authority's map (`facts_gfrag`:
  `gauthP γ e M t ⋆ gfrag γ e i g` gives `M i = some g`); two owned regions lie apart (by
  addresses, `MemFacts.regions_apart`; by offsets in one block, `facts_regions_block`). A facts
  lemma's premises are proved from the context (blocks `p.block = some b`, from the context's
  block equations only: another fact, `Enc.decode CI.bytes = …`, would be evaluated against
  `p.block`, ledger #55) or by the arithmetic
  solver (`0 < bs.size`); a lemma gives one fact per unordered pair (disjunctive facts cost `omega`
  case splits). A **fact on demand** (a facts lemma whose fact is `OnDemand φ`: an owned region
  ends at an offset of at most `2 ^ 63`, `MemFacts.region_end`) is not added with the others:
  the arithmetic solver notes each goal it fails on that bounds a term by a closed number
  (`p.off.toNat + n ≤ 2 ^ 63`, `noteAsk`), and when the step is still stuck with all the other
  facts, `φ` is added if its normal form shares an atom with such a goal (`p.off` of a pointer
  into the region's block). So a walk that never asks for the bound pays nothing for it, and no
  proof opts in (`attribute [local fsym_facts]`). Block
  variables of pointers derived by `Ptr.add`/`elem` are identified, and a block variable equal to
  a value (`some k = some b`, a fact `x.block = some k`, or a global's pointer `⟨some 0, 0⟩` by
  reducible evaluation) is that value (`unifyBlocks`; the substitutions are recorded for the
  caller's terms). A Boolean
  test (`(!decide (b = b' ∧ x = y)) = false`, of a pointer `==`) becomes the proposition.
* **Commands** are executed by the first rule (the caller's `fsym [r]` first, then the `@[fsym]`
  rules) whose command unifies. The caller's terms are elaborated in the goal's context (its
  `have`s); their unknowns become leading binders (fresh at each use), and a local that the walk
  replaced (a substitution reintroduces the hypotheses after the variable it eliminates) is the
  current local of the same name and type, else a binder of the term (`refreshUser`). A
  caller's closed Boolean fact (`b = true`/`b = false` with no binders, `hP.wordAt hi :
  m.wordAt p = true`) is also a hypothesis of the walk from its start (`isBoolFact`), where a
  rule's guard (an autoParam's `assumption`, the OS rules' `hword`) finds it. Commands of one head are unified argument by argument: a
  mismatch never unfolds `load`/`store`. Ground arguments of different heads are compared by
  evaluation when their type is a value type (`isValueType`: a word, a number, an enumeration,
  a structure of values; a rule at the generated literal `mem_Alignment.«1»` for a call at the
  `{ bits := 0#6 }` that Zig 0.14.1 computes at run time; regression
  `tests/roadmap/sep-auto/SepAuto/Unify.lean`). A rule about a part of the precondition is framed (the
  part is matched structurally, the rest is the frame). An atom at another pointer
  is passed over by the pointers' terms (`ptrsApart`, `atomsApart`): two literal distances from one
  pointer, or a pointer whose block no fact ties to the other's; only the rest is the arithmetic
  solver's. So a rule that does not fit a load or a store costs little (regression
  `tests/roadmap/sep-auto/SepAuto/PtrApart.lean`). Its hypotheses are side goals: blocks
  (from the context), providers (§Providers, with backtracking) and arithmetic; a side goal that
  is not arithmetic is closed by a hypothesis equal to it **up to arithmetic** in its arguments
  (`I.fits x.toNat 0` by `I.fits (n + 1) 0` with `x.toNat = n + 1`: `congrEq`, function by
  function down to numbers and words) or up to projections of structure values and unfolding
  (`{ names := ns, .. }.names.contains e = true` by `Option.all domain.names.contains (some e)`):
  `assumptionEq`. Two applications of different functions are compared at their reducible head
  normal forms, there and in the planner's equations (`proveEqGoal`): an event named by an
  abbreviation `wr c := .write a 32 c.toNat` is the event written out. A caller's definition of a
  value, `onPayload f (.ok x)` against `.ok a`, is unfolded where the heads differ, in both.
* **Pure lemmas** (`@[fsym]` on a theorem that concludes a proposition `K …`, not a triple): a
  pure goal `K …`, a postcondition's fact or a rule's side goal, that no hypothesis states is
  closed by the newest registered lemma whose conclusion unifies with it (reducibly) and whose
  premises hold (`pureLemma`). A premise with an unknown that the conclusion does not fix
  (`ItemsOk ?bs xs`) takes the hypotheses equal to it up to arithmetic, with backtracking; the
  others go to the solver: hypotheses, arithmetic, pure lemmas again, at most `maxPureLemmas` (3)
  one inside another. A goal with unknowns takes no lemma, except at the end of a plan: a fact that
  alone names an unknown (the state at a loop's entry, `StreamWrote E ?l l xs (.ok 0)`) is proved by the
  lemma that fixes it (`StreamWrote.start`). The attribute rejects a lemma that
  concludes an equation, an order or a connective: a rewrite is `@[fsym_arith]`. Regression
  `tests/roadmap/sep-auto/SepAuto/PureLemmas.lean`; users: the items of a list's buffer
  (`ItemsOk`, `Proofs/Lists/AppendCode.lean`).
* **Word results are opaque** (symbolic execution in SSA form): a checked `a + b` gives a fresh
  `r` with the fact `r.toNat = a.toNat + b.toNat` (subtraction is stated additively), so later
  terms mention `r`, not the growing expression that computed it.
* **Branches**: an `if` whose condition (or its negation) the facts prove takes one side; else
  both are walked with the condition as a fact. A `match` on a variable is split by cases. A
  **ghost argument** of a recursive type (a list, not `Nat`) of a state atom that does not unfold
  (its definition is by cases on it: `lseg X cur none zs` at a list walk's test `cur.isSome`) is
  split when each of its cases decides the condition (`ghostSplit?`, a probe: the case's atom
  unfolds and its facts go into the context; ledger #list-walk-step). The ghost argument may be
  part of the atom's list (`Chain (ns.map f) cur`). Where the walk would
  stop with a folded list (a load of the node at the cursor, a return at the end of the list, after
  the facts and views of the atoms), and the atom's other
  arguments leave one case of the ghost list (`Chain ns none` has `ns = []`, `Chain ns (some p)`
  has `ns = nd :: ns'`: at every other constructor the atom unfolds to `False`), that case is
  taken (`forcedSplit?`): the list unfolds to the node and the rest, which stays folded as the
  invariant names it (ledger #chain-case-unfold; regression `SepAuto/ListWalk.lean`, `last`). A
  `throw` must be unreachable (the facts are contradictory). So may any branch where the walk
  would stop (a return that neither the planner nor the caller's updates close, a command without
  a rule, a loop invariant without a plan at the entry): it is closed when its context is
  contradictory (a call's outcome `⟪xs.length < C⟫` under a hypothesis `¬ xs.length < C`:
  `refute`, the hypotheses read reducibly, else the arithmetic solver's probe on `False`); only a
  stop pays for the check (ledger #branch-end-hyp-contradiction; regressions `SepAuto/Walk.lean`,
  `branch_*_refuted`).
* **A rule's precondition that is not literally in the state** is planned: the planner closes
  `EUpd P (P₀ ⋆ ?R)` (`?R` is the frame: what is left), so a rule may ask for the full extent of a
  block (`bext`) and one region of its bytes while the state holds the authority, shares and
  several regions. A pure fact `⟪φ⟫` of `P₀` is a side goal of the plan: closed by a hypothesis of
  the context, by the arithmetic solver from the context's facts, or by the state's own fact, an
  implication included (`⟪s.it = none → x0 = none⟫`; regression
  `tests/roadmap/sep-auto/SepAuto/Walk.lean`, `rule_fact_*`). A fact left open for its unknowns
  (`⟪s'.ok = true → …⟫`) is tried again when another fact (`⟪r = s'⟫`) has fixed them. Among the
  rules whose command unifies, the first whose side goals are all proved is taken; a side
  condition that the facts decide neither way is split on (the cases of `mremap`: shrink or
  grow). So is the condition of an assertion-level `if` in a rule's
  precondition (the refined `resize`'s released bytes `relBytes … n len …`): one frame cannot
  serve both cases of the planner's own split, so the planner notes the condition (`noteSplit`)
  and, when no rule applies, the walk splits the goal on it, before the command is inlined; each
  case plans the decided precondition (ledger #61; regression `SepAuto/Updates.lean`,
  `Split.rule_if`). A `match` of the state that waits for a local is noted the same way
  (`noteLocal`, "Assertions by cases" below).
* **A condition that matches on a variable** (an error union's tag) splits the variable; a
  `match` on a constructor in the precondition reduces. A `match`/`Option.elim` on a term (a
  field of the locals) generalizes the term with its equation and splits it; so does a command
  `StateT.run (match …)` and a pure callee's own `StateT.lift (match …)`. One such command is a
  `match` run from the locals at the head of the program: a loop's continuation after a
  registered exit post that names several exits (`StateT.run (match x.fst with …) x.snd`;
  regression `SepAuto/LoopInv.lean`, `find_total`; std `fs.File.writeAll` in
  `tests/roadmap/env-boundaries/FileClose/EnvStd15.lean`). A `match` on a user
  function of a read item (a union's `tag xs[i]`) splits the item instead, whose cases decide it.
* **Facts of items at their reads** (`itemFacts`): a hypothesis about every item of an array or
  a list (`∀ x ∈ xs.toList, p x`, `∀ x ∈ xs`, a list's `∀ x ∈ l, p x`, or
  `∀ i (h : i < xs.size), p xs[i]`) is instantiated at each read `xs[i]'h` of the current command
  (a split's discriminant, or the command when the walk needs more facts), with the read's own
  bound `h`: `p xs[i]`. A step that neither these facts nor those of the state's atoms close is walked
  again with the instances at the reads that the context's facts are about: it may be about an item that
  it does not name (`total + y` for `y` the widened item, a sum under a test of the item). A context fact that is itself an
  instance gives only the read it is the instance at, so items that are indices (`xs[xs[i]]`) start no chain. A hypothesis about another collection, a part of one (`xs.toList.drop 1`) or under
  another bound (`i < k`) is not instantiated. A split read item's equation `xs[i] = C …` is
  substituted in the facts (`substCtor`) and is a rewrite of the arithmetic (`itemEqCtx`), which
  reaches the item that only a fact's normal form exposes: the items not yet read,
  `(xs.toList.drop i).map f`, are `f xs[i] + …` under `i < xs.size`
  (`List.drop_eq_getElem_cons`, only with such an equation or an equation of a read item's value,
  `x.toNat = xs[i].toNat` of a word item read and cast: in the general simp set it would
  unroll a fact about the items from a symbolic index as far as the facts bound the index; past
  the end, `List.drop_eq_nil_of_le`). Regression
  `SepAuto/ItemFacts.lean` (each form, a loop over the items, and the rejected attempts); clients
  `Variants.totalArea_spec`, `Basic.sum_total`. A `match` spelled alike in two modules is two
  matchers (Lean shares a matcher within a module only); the arithmetic maps each matcher to the
  first definitionally equal one of its type in the run (`canonMatcher`), so a sum over it in a
  generated invariant and in the statement is one `omega` atom.
* **Returns** `pure v`: the goal becomes the update `EUpd P (Q v)`, which the planner closes:
  `Q`'s existentials become metavariables, assigned by unification; regions are matched exactly,
  or carved out of a state region (split at the start with `Q`'s alignment and at the end by a
  size fact), joining adjacent regions where needed (a region that a part of `Q` has claimed is
  not joined again). When the final match lacks an atom for an existential goal, the planner
  restores the original assignments and retries once. On that retry it defers ambiguous
  matches until unique matches have had a chance to constrain their witnesses. It retries only
  when a witness was taken while a later state atom of a compatible head was untaken: otherwise
  the retry would take the same atoms and fail the same way. This bounded
  search can still miss a solution that needs backtracking. The kernel checks the entailment.
  **Planning order**: the unknown bytes of a
  region of `Q` with a size fact are assigned by the region planner from the state's current
  bytes, so an atom of `Q` that mentions them (the token `I.tok p bs.size …` of a grant whose bytes
  were written after the allocation) is matched only after the regions, with its arguments equal
  up to arithmetic (`(replicate x.toNat b).size = bs.size`); atoms of `Q` that differ from the
  state's only in such arguments (`replicate x.toNat b` against `replicate (n + 1) b` with
  `x.toNat = n + 1`) are matched argument by argument, the differing ones proved equal
  (`proveEq`; regression `tests/roadmap/sep-auto/SepAuto/Unify.lean`). A constructor of an
  existential's pattern (the list `[?w₀, ?w₁]` of an invariant's `arr p [w₀, w₁]`) is matched
  against the state's value evaluated to its head constructor within a budget (two stores'
  `([a, b].set 0 x).set (1#64).toNat y`: `?w₀ := x`, `?w₁ := y`; not a number, which is the
  solver's), and the match is proved (`matchArgs`, `proveEq`; regression
  `tests/roadmap/sep-auto/SepAuto/AtomArgs.lean`). The items `#v[a, b][i]` and `[a, b][i]` (a
  literal vector's or array's, which the program's normal form reads as the list's) have one head at two
  types; a value whose arguments do not match and whose head an equation of `fsym_arith` rewrites is
  compared in that set's normal form (`headNorm?`; same regression, which also has the atoms next to
  one matched up to an equation: dropped or framed though a bound of the match is still unknown). At a
  literal index such an item is the item itself (`#v[a, b][0]` is `a`, by `rfl`, whatever proves the bound:
  `literalItem?`, a step of `reduceProjs`), in the atoms of `P` and of `Q` before they are ranked. An atom of `Q` stuck on an unknown of a
  recursive type that the state's atoms do not assign (`lseg X (some p) none ?ys`: the list a
  repetition folds a node into, or the empty prefix at a loop's entry) is tried at each
  constructor (`?ys := []`, `?ys := ?z :: ?ys'`), each with the whole plan, the first that closes
  the update kept, at most `maxCtorFolds` nested (the **constructor fold**). Where none closes it, and one
  constructor has a plan while the others miss an atom or make the atom `False`, a return (and
  `fsym_entail`) leaves that plan's unproved facts, about the list that the fold chose, in place of the
  update (`FoldFacts`; the last attempt, after updates, views and splits; regression
  `SepAuto/ListWalk.lean`). When a constructor
  argument is a record with no matching local type, `etaStructArgs` lets separate atoms fix its
  fields. In `SepAuto.Views.stored_slice_array`, the stored slice determines the descriptor's
  slice, and a separate byte range supplies its contents. Missing payload ownership fails.
  Ghost lists are equal
  in the normal form of lists (`List.append_nil`, `List.reverse_cons`, `List.sum_append`, … are
  `fsym_arith`), or item by item up to arithmetic on the two normal forms (a device trace
  `tr ++ [w x] ++ [e]` against `tr ++ [w c, e]` with `x.toNat = c.toNat`; regression
  `tests/roadmap/sep-auto/SepAuto/Device.lean`), and an unknown list that an equation fixes takes
  the normal form of its value (regression `tests/roadmap/sep-auto/SepAuto/ListWalk.lean`). Shares of one block and tag are joined, split and weakened (an
  allocator's own share and its grants' tagged shares of the same block stay apart; regression
  `Walk.tags_apart`), and a share with a
  determined fraction is raised to a higher bound with another share of its block
  (`share_raise`), or with the authority of its block (`auth_raise`, up to the block's size);
  **authorities** (`bauth`, `bext`): a share of a block of which the state has none is lent out of
  the authority (`auth_lend`; the authority's fraction is `x + q` syntactically, by an equation of
  the context, or `q` takes half of it), and an authority with a determined fraction takes the
  block's shares back (`auth_unlend`) until the fractions are equal (equations of the context, also
  under an arithmetic premise); a region's size label and kind are relabelled (`EUpd.relabel`);
  **knowledge** `known b A` comes from the state's or from an owned region of the block
  (`known_of_region`); **range laws** (`@[fsym_plan]`, claims) are planned after the shares, then **sum laws** (credits, receipts); atoms left over that a drop lemma (`@[fsym_drop]`) forgets are dropped (knowledge,
  claims); an assertion-level `if` of `Q` that
  the facts do not decide is split on, and one whose condition names an existential of `Q`
  (`if bs.size = 0 then … else …` of an `∃ bs`) is tried branch by branch with its condition as a
  fact of `Q`, proved once the planner has assigned the existential (`imp_ite_pos`/`_neg`); a
  region of `Q` whose unknown bytes' size another atom of `Q` names (the token `tok p bs.size …`)
  is carved to the size of the state's atom of that head; a region of `Q` of unknown bytes whose size
  is `0` and that no region of the state holds is made beside one of its labels (`makeEmpty`: it owns
  nothing; ledger #66); `up` atoms left over go into `Junk`; `Q`'s facts go to the
  arithmetic solver. Unproved side goals are left to the caller. `fsym_entail` is the planner on
  an `EUpd P Q` goal.

* **Assertions by cases.** A loop returns a pair, its exit and its locals, so its exit post says
  `match r.1 with | .at n => … | .done => …`. Where the plan of a return fails and a `match` of the
  state or of the postcondition is stuck on a local or on a component of one (`r.1`, `r.2.1`, a
  field of a structure, a tuple of such: `matchLocal?` reads it off the stuck `match`), the planner
  splits the local into its cases, with the hypotheses that name it, and plans each case
  (`splitLocal`), by the fact that lists the local's values where there is one (`casesFact?`: a loop's exits, each
  with its tests and the value it returns). The split is kept only if every case has a plan; facts left over are goals of
  their case. In a plan with unknowns (a rule's or an update's frame) one value cannot serve all
  cases, so the local is noted (`noteLocal`) and the walk splits the whole goal on it: at a command
  that no rule applies to, with the views of what the rules wanted tried first (the `match` may be of an
  atom that no rule wants, and the split walks the rest once per case), or at a return if that closes
  it. The first plan of a return only notes the local too: a fact or a view that completes the plan
  costs no case. A `match` on another term, on an unknown or on a literal (`| 0#8 => …`, a test) is
  not split here. A fact that tests a local by a `match` (the tag of a returned error union,
  `true = !match r with | .error _ => true | .ok _ => false`) names the one constructor that passes
  (`onlyCase`, ledger #joined-return-test). The branch taken of a state's
  `if` is unfolded under its existentials, as the postcondition is (`unfoldLeavesEx`). Regression
  `tests/roadmap/sep-auto/SepAuto/MatchSplit.lean`; ledger #match-on-pair-component,
  #state-if-under-ex.

  Return planning may forget affine ghost resources when the postcondition does not request
  them: epoch tokens, grant-map authority/fragments, extent shares/claim receipts and ledger
  receipts, as well as persistent constant/address knowledge and pure facts. The registered
  `fsym_drop` laws use `EUpd.drop`: forgetting a ghost token does not release physical bytes,
  reclaim an outstanding grant, or supply a replacement token. A proof that must retain the
  ability to reset an allocator or form a pointer through an extent share must require those
  resources in its postcondition. Their intentional omission no longer makes an otherwise
  valid return fail. Exclusive stack-depth and entry resources (`sp`, `ent`) are not affine and
  are never disposed of by these laws; a stack block must still be released with its exact
  refund. The running-thread token may be forgotten by the separate `EUpd.cur_drop` rule,
  which uses `MemAuth.dropCur` and does not refund stack space.
* **The caller's updates** `fsym [u]` with `u : ∀ …, EUpd P₀ Q₀` (a module's step of its
  invariant that the planner cannot take: a ghost update, junk that grows, a pool push; the arena's
  `bumps_free_last`): at a return that the planner does not close, `EUpd P (P₀ ⋆ ?R)` is planned,
  `u`'s hypotheses are side goals, and `EUpd (Q₀ ⋆ R) (Q v)` closes the return (`tryUpd`; an
  update that closes it is preferred, else the first that applies with its arithmetic goals
  left in caller order).

  With several updates, `directUpdate` prioritizes those whose postcondition has the same head
  and arity as `Q v` and whose constructors agree where known. For an arena resize returning
  `false`, the planner can try the failure update before planning any rule requiring `r = true`.
  The remaining candidates stay available because a frame or view may change the head.
  `trace.fsym.prof` reports attempts per return, the number of candidates and how many attempts
  failed to apply. An update leaving side goals counts only as an attempt.

  Each half's plan (`P₀` out of the state, `Q v` out of `Q₀` and the frame) views the state's atoms
  as the atom it did not find, as a step's plan does (§Views; `closeViewed`: the `apts` an atomic op
  left as the `wpts` an invariant names), not as what other plans of the return missed (ledger
  #update-plan-views). A variable of `u` of a structure type that no local has (the bundle `v : FV` of the
  arena's variables) is expanded into its fields (`etaStructArgs`), so `v.N` unifies with the
  state's pointer, and its projections are reduced in `P₀`, in the side goals and in `Q₀`
  (`reduceCtorProjs`: an update whose postcondition names `v.A'` meets the return's). An unknown
  that `P₀` leaves and `Q₀` names (the result `r` of the arena's `rresizePost … r`, constrained by
  a hypothesis `r = true`) is taken from the return's postcondition (`Q₀` unified with `Q v`, same
  head) before the side goals, which would otherwise take any fact of their shape; so one update
  serves a return of `true` and one of a Boolean expression (`n ≤ len`) alike. The side goals
  are solved in order; one with an unknown that only a later one fixes (the shifting queue's
  `len.toNat < cap.toNat` before `j = len.toNat`, `len` named by no atom) is tried again once the
  later ones have fixed it (`solveSides`, ledger #arith-word-ne-cons-length). A return that
  neither the planner nor an update closes, of a value of a non-recursive inductive type that is
  not a constructor (the arena's `le false n len`) and that the postcondition depends on
  (`rresizePost … r` matches on it), is split by cases on the value (generalized with its
  equation, as a program's `match` on a term), each case a return of a constructor (`splitValue`;
  ledger #return-bool-split; regressions `Split.state_if`, `Split.return_bool`). A block fact of
  `P₀` is read only for a known pointer. Side goals that are user
  definitions are proved by the hypothesis of their unfolded form, or by the case of a `match` that
  a hypothesis `d = C …` selects (`matchCase?`); a fact of a user structure (`NodeFacts N A sz`)
  adds its fields next to it; two owned nonempty regions of one block have the same address and
  kind labels (`facts_regions_labels`). A postcondition atom whose head (a user definition) an
  update produces stays folded for the update to close; only a return's last attempt, after the
  updates, unfolds it like any other atom. Where the planner does not reach `Q v` from `Q₀` as it
  is written, it is planned again with `Q₀`'s definitions unfolded, also below its existentials
  (`unfoldLeavesEx`: `allocPost`, `epFee`, a user's; ledger #65). Regression
  `tests/roadmap/sep-auto/SepAuto/Updates.lean`.
* **Registered updates** (`@[fsym_upd]`, P09-E5): the ghost updates of a library family (the bump
  ledger, `ZigLean/Sep/Inv/Bump.lean`), stated once over its opaque atoms, which no proof names. At
  a return that neither the planner nor the caller's updates close, `fsym` tries each registered
  update whose atoms are there, those of `P` in the state and those of `Q` in the postcondition,
  and uses one only where it closes the return. A caller's update gets its variables from the
  caller; a registered one has only its statement, so its unknowns are read off the return first
  (`readReturn`): from the state's atoms, from the memory the program wrote (the word that holds
  the new index) and from the postcondition (the grant's address; the size of unknown bytes from
  their size fact). What is read is a proposal: the update's hypotheses are side goals and both
  plans check it. The postcondition's atoms are read together: one that several atoms of the other
  side fit is tried again once another has fixed unknowns (a grant's region, next to the region of
  a node's link, is told by the pointer in the grant's token, and gives the alignment), and an atom by
  cases on an unknown is opened once the unknown is fixed (the used nodes `NodeLayout.Used … ?u`
  by the list head in the struct). A word is also read as a registered view shows it (the `apts` that an
  atomic op leaves, as the `wpts` of the invariant), and an atom that names a record whole is matched before one
  that names a field of it (a node that a resize rebuilt). An update may state its atoms under a definition by cases
  (`NodeLayout.Used` in `node_push_alloc`): it is tried where the state or the postcondition names the
  definition, or an assertion or atom that it unfolds to (`headsBelow`). The attribute rejects a theorem that is no
  `EUpd` and one that names no `@[fsym_atom]`, which would be tried at every return. Regressions
  `tests/roadmap/sep-auto/SepAuto/RegisteredUpd.lean` and `SepAuto/GrantReturn.lean` (the grants of
  an allocator over nodes, from its head node and from a new one).
* **A return that an update closes only in some cases.** An update is planned against the whole
  postcondition, with its hypotheses to prove. One update may serve a single case of an undecided `if` of
  the postcondition (the slot pool's `resize`: `slot_grow` where `len < n`), or only the case in which its
  hypotheses hold (its `remap`: `slot_grow` where `len ≤ n`, `slot_shrink` where not). So where updates were
  there to try and nothing else closes the return (updates, the split of the returned value, more facts, views),
  `fsym` splits it and tries the updates again in each case (`caseSplit` in `walkCore`; ledger
  #update-before-post-if): on an undecided `if` of the opened postcondition, else on the undecided hypotheses,
  taken together, of a registered update that closes the case in which they hold. A `match` on a local is split as
  above (Assertions by cases), with the updates tried in each case too. Each case is a return of its own, so nested
  conditions are split one after the other. The split is kept only if every case closes; otherwise the goals left
  are those of the unsplit return (the planner's own cases, or a caller's update with its hypotheses, which stay the
  caller's goals). A condition that only the plan of an update's precondition meets (a range carved at an undecided
  bound) is not split. Regression `tests/roadmap/sep-auto/SepAuto/PostSplit.lean`.

## Joins of paths

At `x >>= f` with several paths through `x` (an `if`, a `match`, a side condition that the facts do not
decide, an `if` of the state), the rest `f` is walked **once** where the paths agree
(`Auto.joinWalk`; ledger #join-state-from-paths). It works in every backend that walks a memory
program: the statement it makes is a goal of the same judgment.

* **The paths end at a mark.** The walk of `x` runs with `f` as `atJoin n f` (the identity); `f` is a
  continuation that the branches share, also below `StateT.run` (`joinConts`). Each one is marked, from the
  outermost that splits to the innermost: paths that leave a block in a block at different places end the inner
  one apart and still join at the outer end. A path
  whose program is `atJoin n f v` normalizes `f v` and waits. A path whose rest only returns, or panics,
  or ends a path of the join around it, goes on at once.
  A join point that the program names itself (`have k := f`, which `do` makes where both branches go on
  to `f`) becomes the mark `atJoin 0 f` in each branch instead of a copy of `f`; the split opens it.
* **What agrees** (`joinGroups`, `joinGoal?`). Paths are joined when their remaining programs and posts
  are equal up to values and each atom has a partner of the same head **at the same address**. Values
  that differ become variables `ys`: constructors part by part (`{ s with i := r }`), other data as a
  whole. A local
  that two paths share, because they split after a common part, becomes a variable too. The value of a
  variable that the paths split is that variable again. Paths that end at
  different exits of a labelled block have different programs, so they are never joined.
* **A path in another form** (`refold?`). A path that opened an atom, or that a call left with a region in
  pieces, has atoms without a partner. The planner then proves the update from its state to the state where the
  paths begin, at other values: the data of the atoms that changed are unknowns, the addresses are not. The
  path keeps its own form if there is no plan, or if no more paths join. The first path without a plan ends the
  attempt for that join, so a join that gains nothing costs at most two failed plans.
* **Values that depend on each other** (`joinDerived`). If a value is the same term of the others in every path
  (the size of an array that differs), the joined state has that term and no variable for it.
* **What the joined walk knows.** A fact of one path that the others have too, or prove by arithmetic
  (at most `maxJoinProbes` tries), is a hypothesis; so is a fact of the context about a value that
  became a variable, if every path proves it of its own value. All that each path knows is one case of
  `Paths (D₁ ∨ D₂ ∨ …)`: `∃` its locals, its facts, and the values of the `ys`. So the join loses
  nothing. `Paths` is opaque to the arithmetic, whose cost is its case splits.
* **Where the joined state is not enough**, the cases are used on demand: a side goal, a condition or an
  unreachable branch is proved case by case (`byPaths`, the walk stays one), and a step that no rule
  takes is tried in each case (`perPath`); those paths join again after that command.
  What `byPaths` proved becomes a hypothesis (`assertFacts`), so the cases are in one proof and not in each term
  that needs the fact. A disequality does not (`newFacts`): `omega` would split on it in every later search, and a
  `switch` decides one for each case that is not taken.
  A step that is stuck in every case is stuck: no case is walked twice, and the views of the joined
  state are tried without the cases, as each case tried its own.
* **What a join forgets.** Paths that leave a block at different places and meet at an outer rest have often
  computed a value in different ways (an offset that is `0`, or aligned with an overflow check). If a path has an
  arithmetic fact about such a value and the joined state has not (`JoinGoal.forgets`), an outer rest is walked per
  path: every later bound on the value would need the cases again. At the innermost rest the paths join all the
  same. A `Paths` of an older join that every path opened is cleared, because the new one says it again.
  Regressions, each at its limit: `tests/roadmap/alloc-budget/AllocBudget/Fba.lean` (`fba_alloc`),
  `tests/roadmap/alloc-translated/PageAlloc.lean` (`alloc_total`).
* **When paths are not joined.** The test is made before any work on `f`: `f` splits no further
  (`splitsWalk`: no conditional, `match`, loop, call of the program or of a program that is a variable before
  the end of the join around it), the postcondition is an unknown of the walk (its branches have their own, §Inferred posts), or the
  paths do not agree (an atom without a partner, another address). Each path is then walked on from the
  goal at which it stopped, which is the walk without joins; only the marks and the comparison were spent.
* A term of the state may hold a proof from a fact of the context (an index in range). The statement of the
  joined goal takes these facts as arguments (`JoinGoal.general`), and each path gives its own, about its
  own values (`PathView.ownFacts`).
* The paths prove the joined goal's hypotheses with their own values, which the kernel checks. A goal
  that the walk leaves names no mark.
* A branch whose fact refutes all cases but one opens that case: its facts are hypotheses again
  (`prunePaths`). `trace.fsym.join` prints each join, the paths that do not join with the reason, and each
  step taken by cases.
* **A registered state at a label.** `@[fsym_inv] def E.br.at ghosts xs s : FAssn` is the state where the paths that
  leave a block by the exit `E.br xs` meet, over the locals `s` (`AutoAttr.checkLabelState`). Where a path ends at a mark
  with the result `(E.br xs, s)`, `fsym` puts the command `atLabel` before the rest (`showState`). It does nothing, and its
  rule has the state as pre- and postcondition, so the path shows the state as it shows a contract's precondition: the
  planner finds the ghosts and what stays framed. These paths join in that state, without `Paths` and without probes, and
  the rest is walked once from it; a single path, too, goes on from the state. What the state does not say is lost: a
  state that is too weak fails the proof, it never makes it unsound. `air2lean-invgen --joins` writes these states
  ([invariant-synthesis.md](invariant-synthesis.md), "Implemented: states at joins").

Regressions: `tests/roadmap/sep-auto/SepAuto/{Joins,Labels}.lean`.

## The concurrent backend (`CTriple`)

A goal `CTriple P x Q` (a concurrent function read in one thread, `ZigLean/Sep/Core/Conc.lean`)
is walked like a sequential one, by the `C.*` counterparts of the structural steps:

* the body monad `CM` is normalized (`CNorm`, the atomic ops of `CM` as an oracle pick and a
  `MemM` op), and `ConcM.liftMem` is pushed through the `MemM` layer (`liftMem_bind`), so a
  generated `MemM` callee is walked command by command;
* a `ConcM.liftMem c` command is executed by a sequential rule about `c`: total (`@[fsym]`) or
  partial (`FTriple`: the atomic rules, `CTriple` being partial correctness); an oracle pick
  is read by a pick rule at an owned word (`CTriple.pick_load` & co.), else every choice
  (`C.pick`); before those, by a **bind rule** about the pick, its op and the rest `g` of the
  program (`CTriple.weakCasPtr_bind`, a weak `cmpxchg`'s success or spurious failure): its
  premises are triples about `g` (one per outcome), which the walk goes on with as the
  continuation (`tryBindRule`); a bind rule states its frame, a variable of its precondition
  threaded into those premises, which takes the atoms its other atoms do not;
* a concurrent command (a call through a table, a loop) is executed by a `CTriple` rule given
  to `fsym [h]`: its command may be a definition that unfolds to the program's (`t.call f a` or
  `(CVTable.dispatch t fns).alloc …` to the generated chain): `CTriple.tableCall`'s reading;
  a loop is `CTriple.loop` with its invariant, whose body `∀ s, CTriple (inv s) (body.run s) …`
  is again `fsym`;
* a generated indirect call `if f == c₁ then x₁ else … else d` (`d` is `throw .illegal`, or the
  environment's call `callC (extCall …)` of an open interface, `docs/interfaces.md`) is folded
  into `callIndirect f [(c₁, x₁), …] d` at its `if`, before its tests are rewritten
  (`callIndirect_fold_one`/`_ext`/`_cons`) and its arms' common continuation is pulled out
  (`pullIndirect`), so it is one command; with no rule for it, the arm that the facts select is
  walked (`C.callIndirect_pos`/`_neg`), else both cases, and with no arm left the last arm
  (`C.callIndirect_nil`);
* a `CTriple` rule's command is unfolded to the program's head and its projections of structure
  values are reduced (`(env e).alloc f (c, n, k, ra)` to the generated `Ext.call0 f c n …`), so
  the program's literal arguments unify as written; a rule about an argument tuple `a` that its
  command reads by projections (an interface contract `FnSpec P Q g`, `g a` with
  `g = fun a => extCall (Ext.call0 f a.1 a.2.1 a.2.2)`) unifies, when the command does not as
  stated, with `a` as a tuple of unknowns (`etaTupleArgs`: `?a.1 =?= w` assigns nothing, a pair
  is its projections); a raw natural literal that unification
  assigns (`BitVec.ofNat 6 ?k =?= 3`) is a numeral again in the rule's pre- and postcondition
  (`normNatLits`).

Partial rules (`FTriple`) also apply in `FLogic.partial` (`P.step`).
A caller's rule stated as `L.T P c Q` applies in the same sequential logic. A quantified
`∀ L : FLogic, L.T P c Q` specializes to the goal's logic, including a variable logic.
The step uses that logic's frame and bind laws. A partial-only contract cannot establish
a total goal.

## Threads (`FTTotalTriple`, `FTTriple`)

A thread's step (`ZigLean/Sep/Thread/Thread.lean`) is walked like a sequential program, in the
logic record `TLogic` (`TLogic.total`: `FTTotalTriple`, `TLogic.partial`: `FTTriple`;
`ZigLean/Sep/Fsym/AutoThread.lean`) by the `Th.*` counterparts of the structural steps. A thread
logic has no `ofTotal`: a sequential rule reads its part of the state without a race check.

* **Sequential rules in a thread.** A sequential `@[fsym]` rule `FTotalTriple P₀ c Q₀` (in the
  partial logic also `FTriple`) executes `c` when `c` is local to the thread that owns `P₀`: the
  rule becomes `FTTotalTriple.ofSeq r hl` (`ThreadStep.lean`), with the side goal
  `hl : ThreadLocal P₀ c` proved last by the providers. So each sequential rule is a thread rule;
  nothing is copied by hand.
* **Locality providers** (`@[fsym_provider]`, kinds `ThreadLocal` and `OwnsPtr`, each with
  `of_within`): an owned access (`ThreadLocal.load`, `store`, `store_lawful`, `store_sized`,
  `loadBytes`, `storeBytes`, `memset_of`, `memmove`, `memcpy`; a store of an encoding without
  `LawfulEnc`, a packed struct's through its bits, by the size the arithmetic solver reads,
  `store_sized`) is local when `P₀` owns its bytes (`OwnsPtr` of `bytesAt`, `regionIn`, `region`, `pts`, `arr`: a pointer of the same block
  inside the view, arithmetic side goals; an array item `arr_elem`; an error union's payload
  `errPayload`; a field pointer `ptrProject` of a block whose extent `P₀` holds: `Reaches.bauth`);
  `alloc`, `pure`, `throw` and pure steps (`liftR`, `StateT.lift`) always are, and
  so is `mmap` (`ThreadLocal.mmap`); `munmap` and the `mremap` shrink are local when `P₀` owns the
  bytes they remove and holds the block's extent (`ThreadLocal.munmap_of`, `mremapShrink_of`;
  the provider kind `BlockIs` of `Os/Mmap`: size and kind from `bext`). A
  provider goal's assertion is its last argument of type `FAssn` (`ThreadLocal P c`), and a
  provider lemma about another command is not tried.
* **A rule's case that its locality needs.** The `mremap` move (`mremapMoveC`) needs
  `S - lo < newLen`, and so does its locality (`ThreadLocal.mremapMove_of`). A provider's
  hypothesis with unknowns that a later provider goal of the same lemma fixes (the offset `lo`
  before the `BlockIs` goal that finds it) is solved after that goal, not guessed by arithmetic.
  A provider's hypothesis that is not proved but equals a goal of the rule left undecided before
  it is that goal. So the thread walk splits on the case as the sequential walk does
  (§How it works, rules), and the page allocator's `remap` is a thread triple by plain `fsym`
  (ledger #75; regression `Threads.resizeTo_thread`).
* **Native thread rules**: a rule with an `FTTotalTriple`/`FTTriple` conclusion applies directly
  in a thread goal (the pointer operations and bounds checks of `Mem/Ops` and `Alloc/Region`,
  which read only the blocks, and the `const` read `FTTotalTriple.cload` of `Core/Const`, which
  records nothing (MM-20), are `@[fsym]` this way). Sequential goals do not use them (they have
  their sequential rules).
* **Fail closed.** A command that no provider shows local gets no rule from its sequential one: a
  plain access the thread does not own. The atomic ops keep their own thread rules
  (`docs/sep-threads.md` step 5).
* **The post of one step** (`stepPost`). A goal whose post is an unknown and whose program is one
  command gets its rule's own post with the frame (`fun v => Q₀ v ⋆ R`, without an `emp` part),
  set at the return before the state is opened. So a term-level bridge into a protocol
  (`WP.liftMem_fowned`, `WP.callMC_fownedS`, `FLock.Fits.wp_hold`, …) takes a thread step from the
  sequential rule as `(by fsym : FTTriple P _ _)` (a rule `fsym` does not pick itself, such as
  `FTriple.allocStackDrop`, as `fsym [r]`), with the post the hand proof destructures: no
  hand-written thread copy of a sequential rule. When the post is needed before the term's
  tactic blocks run (an argument that names it), `have h := (by fsym : FTTriple P c _)` first.
* **Arguments fixed by the facts** (`fixByFacts`): a rule's hypothesis `t = ?u` with a known left
  side (`p.block = some ?b`) first takes the context's fact about `t`, then uses the existing
  `solveBlock` to compute a literal or added pointer's block if it is still unknown. This fixes
  the block before the precondition is planned, so another block's equal-sized extent is not
  taken. The positive and missing-target controls are in `SepAuto.Stack`.

Regressions: `tests/roadmap/sep-auto/SepAuto/Threads.lean` (the former hand-written thread rules of
`Mem/Ops`, `Alloc/Region`, `Mem/Typed`, `Mem/Arr` and `Os/Mmap`, each one `fsym` call; programs in both
thread logics; `const` reads; the rejected store to unowned bytes; a packed struct stored into
an owned word, `packedWord`; §Bridges: one step's post, a `free` among two blocks of one size).

## Error outcomes (`FErrTriple`)

A total triple with an error postcondition, `FErrTriple E P c Q` (sep-full-state.md §Error
outcomes, `ZigLean/Sep/Core/ErrTriple.lean`), is walked like a total sequential goal, in the
backend `Bk.err` whose logic argument is the error predicate `E`, by the `Er.*` counterparts of
the structural steps (`Er.step`, `Er.stepAll`, `Er.ret`, `Er.ex_sep`, `Er.lift_sep`, `Er.pre_eq`,
`Er.pre_eupd`, `Er.pre_mfact`, `Er.of_false`, `Er.join_l`/`join_r`, `Er.bind_pure`):

* **Total rules** of a command are steps (`Er.step`: `FErrTriple.ofTotal`); a rule over any
  `FLogic` is taken in `FLogic.total`. Partial and thread rules are not.
* **Error rules** (`@[fsym]` with an `FErrTriple` conclusion, its postcondition `⟪False⟫`): a
  command that throws, taken with the goal's error predicate (`Er.stepE`) and only in an error
  goal: a store into a `const` global (`FErrTriple.store_cpts`, `store_cbytesAt`), bits that are
  no packed value (`packedOfBits_invalid`), a failing index check (`checkIndex_oob`). The step's
  continuation has the fact `False` and closes at once.
* **A `throw e`** closes its branch by `Er.throw` when `E e` is proved (by `rfl`, `decide` or the
  arithmetic solver); otherwise it must be unreachable, as in every other backend, so a wrong
  error is not proved. A return is planned against `Q` as usual: in an error claim
  (`Q := fun _ => ⟪False⟫`) it must be unreachable, so a function that returns is not proved.
* **Not yet**: a loop (`loopRuleOf` has no error rule) and a recursive group (`recRoot?`) stop the
  walk there (fail closed).

Regressions: `tests/roadmap/sep-auto/SepAuto/Errors.lean` (a bounds check, a store into a `const`
global, a failing index check, a step of a total rule before the error; a function that returns,
a wrong error, a store into owned bytes and an index in range rejected, and two claims refuted in
the kernel). Users: Layout's `writeTable_illegal_spec`, `ctlSum_illegal_spec`, `applyOp_oob_spec`.

## A thread's run in a protocol (`Proto.WP`)

`fsym` also walks `P.WP t x Q G m n` (`ZigLean/Conc/Logic.lean`, the one concurrent logic of
`docs/sep-threads.md`): thread `t` runs `x` from the memory `m` with the ghost values `G` and
keeps the protocol `P`. The goal has no assertion: the walk's state is the context (the
invariant `P.inv (upd G t g) m`, the thread's part `FOwned own rO m` and an assertion about it,
facts of the memory). It is the same walk (program normal form, results, `if`/`match` decided
by the facts or split, each command by a rule), with these differences (Auto.lean, §The `WP`
backend):

* **Rules** are `@[fsym]` theorems (or the caller's terms `fsym [r]`) whose conclusion is a `WP`
  of one command, keyed by its head through `StateT.run`. They are tried only in a `WP` walk.
  The library's (`ZigLean/Sep/Fsym/AutoWP.lean`): the `MemM` segments of a thread that owns its
  part (`WP.liftMem_fowned`, partial, and `WP.liftMem_fownedT`, total), a pure step
  (`WP.liftMem_liftR`; a checked `+`/`-`/`*` without overflow, `WP.liftMem_add`/`_sub`/`_mul`,
  with its value as a fact, as `add_step`/`sub_step` of a thread's walk; a bounds check of an
  index in range, `WP.liftMem_checkIndex`) and `spawn`/`join`; and (`Thread/WPSteps.lean`) an item
  of a vector value (`WP.liftMem_vindex`, the vector's value taken from a fact of the context,
  `nextOf st = #v[…]`) and the free of a block that may be freed (`WP.liftMem_free`; its premise
  `Mem.Freeable` by a caller's lemma: `Mem.Freeable.of_fowned` for a block that the thread owns
  whole, `Mem.Freeable.of_clocksLe` at `main`'s end after its joins, `Mem.Freeable.intro` with a fact of `Mem.freeRaces`); and (`Thread/WPSolo.lean`) `main`
  before its spawns, alone with its stack blocks (`Solo.Start L k fs m` over a client's block
  layout `L`): its allocations, field pointers and stores (`WP.liftMem_startAlloc`,
  `WP.liftMem_startProj`, `WP.liftMem_startStore`); a client gives `Solo.Start.init L` and its
  `start_inv`. An atomic load or store of any width, order and value type is the oracle's pick, a
  stop, then the raw step of that pick: `WP.atomicLoadC`, `WP.atomicLoadAsC`, `WP.atomicStoreC`
  and `WP.atomicStoreAsC` (`ZigLean/Conc/WeakCas.lean`, instances of `WP.pickC_callMC`), after the
  caller's rules; `WP.cmpxchgWeakC` beside them opens a weak CAS in a protocol's rule. A protocol's own
  rules are passed with its arguments:
  the steps of a lock's code (`Sync/LockRules.lean`: `wp_casOn hP S hS`, …), a contract
  (`MutexImpl.lock_wp`), a loop with its invariant (`WP.loop _ _ inv meas post step`), a step whose
  run a protocol lemma gives (`WP.liftMem_pure h`), a call of a concurrent function by its
  `CTriple` contract (`WP.call_fowned hf hcost hres hinv hloc hpost`, `Thread/ThreadCall.lean`).
  The plain steps every protocol with a lock has are the library's (`Sync/LockSteps.lean`), stated
  once for every protocol: a read of read-shared bytes of the protocol's rest, passed with the
  protocol's obligations (`fsym [hF.wp_readRest hpb hn rest shared covers record]`, the `io`
  prefix), and the lock holder's step on the lock's resource, passed with the holder's next ghost
  value (`fsym [hF.wp_hold (g' := gH x'), …]`, #52; one term per place the walk reaches: a load
  keeps the place, a store moves it). The walk applies the holder's step itself (below: rules for
  every step, side goals after a segment, the protocol's lemmas); the protocol supplies its
  lemmas about `U` and its shape, no per-field rule.
  `FLock.Inv.loadRest` proves the exact plain-load/read-record fact from invariant rest and the
  caller's `NoRace`, and `Fits.wp_readRest` derives its shared-reader form from that single proof.
  The read by the only thread that has not left the lock (the whole `Tally` of
  `Proofs/Threadsync/WaitGroup/Read.lean`) is `Fits.wp_loadWith` with `FLock.Inv.loadMem` (over
  `FLock.Inv.loadAll`): its bytes may span the protocol's rest, the lock's word and the free lock's
  resource; it takes them from the live block and needs only that the complete rest holds each.
* **A rule for every `MemM` step** (its command `ConcM.liftMem x` with `x` unknown: the holder's
  step, a segment of a thread that owns its part) is tried after the other rules and applies
  only completely: all its side goals proved, its segments walked without goals left. So of the
  holder's next places given, the one whose resource the step's post gives is taken. A rule whose
  command is determined and of another head than the step is not unfolded to compare.
* **Rule order.** The caller's rules for a command are tried in order, each first only
  completely: its side goals proved, its segments walked with no goal left. Only if none applies
  so is the first one that failed only there applied with those goals left to the caller; then
  the registered rules, as before. Two caller rules for one command can so be told apart by
  closed premises (a spawn of one target or another; regressions `SepAuto.WP`
  `rule_complete_first`, `rule_partial_last`), and a caller's rule keeps its priority over the
  library's.
* **Order of views.** A step whose rules miss atoms views the state's atoms as those atoms: first as
  the ones that name a value (a typed cell), then as raw bytes (`regionIn`, `bytesAt`), whichever rule
  asked first. So a new rule over regions does not change how a typed cell is walked (regression
  `SepAuto.ByteViews` `width_payload_bytes`).
* **One form for memory steps.** A memory step of generated code (`(callMC x).run s`,
  `(liftM x).run s`, `callRC`, `liftR`) is `ConcM.liftMem x >>= fun a => pure (a, s)` in the
  normal form, consecutive steps one `ConcM.liftMem`. A rule for a memory step (the library's, a
  protocol's: a read of a shared object, a holder's step on the lock's resource) is stated on
  `ConcM.liftMem x` with a post over the value; the step-form lemmas of hand proofs
  (`WP.liftM_fowned`, `WP.callMC_ptrProject`) do not apply. Stops (atomics, `sync`, `spawn`,
  `join`, the stop before an operation on shared state `WP.yield`/`WP.yieldC`, the spin hint
  `WP.spinLoopHintC`) and a detach (`WP.detachC`) keep their step form. A `dispatch` arm
  `discard x` is `(fun _ => ()) <$> x` (`discard_concM`).
* **A rule's hypotheses** are of three kinds. A *continuation* names the rule's post, which is
  the goal's (the rest of the program after `WP.bind`); its binders are introduced (a pair by its
  components; a fact normalized and split: `∧`, `∃`, `∨` by cases, an equation substituted), an
  `∃` gets an unknown witness, an `∧` is proved part by part, and the walk goes on. A rule with a
  fixed post (a contract, `WP.loop`) goes through `WP.mono` with its post as the continuation's
  hypothesis. A *segment* (`FTTriple Pa x Qa`) is walked by the thread backend, its precondition
  from the context and its post **inferred**: at the segment's return the walk sets `Qa` to the
  strongest post `fun r => ∃ xs, ⟪φs⟫ ⋆ (⟪r = v⟫ ⋆ state)` over the locals the walk introduced
  (`inferPost`). A segment whose walk splits (an `if`, the cases of a variable, a side
  condition) gets one unknown post per branch, and `Qa` is their join `fun r => ∃ b : Bool, if b
  then Q₁ r else Q₂ r` (`joinPosts`, `join_l`/`join_r`): branches may end in different states,
  and the continuation splits on `b`. The continuation's hypothesis `Qa a r'` is split into its
  facts and the assertion that the next segment starts from. A goal `A ∨ B` (a post over
  branches) is proved by one side, else by the solver. *Side goals* are solved with their unknowns (a
  ghost value at a stop, a segment's precondition): a goal with unknowns takes a hypothesis that
  unifies with it, with backtracking over the choices until all side goals are proved, or waits
  until the others fix its unknowns (only while another goal has one of them: an unknown that
  no other goal has, the read set `hO` of a client's `U_hold` step, is solved at once, as no wait
  can fix it); a determined goal goes to assumption, arithmetic and the
  providers after rewriting by the caller's simp terms, `upd_self`/`upd_upd`, the Boolean tests
  as propositions and the memory's equations of the context (`m'.threads = m.threads`); a user
  definition is unfolded. An automatic argument (`(h : T := by tac)`) runs its tactic. A segment's
  precondition comes from a side goal `∀ r, X r → ?Pa r` (`hpa`: the lock's resource). The side
  goals from the first one about a segment's post on (`hR : ∀ a r, Qa a r → L.R (upd G' t (g' r))
  r`, then `hg'`, `hU`, in the rule's order) are solved after the segment, from its inferred post:
  the rule states its cheap checks of the post first.
* **Assertions at a resource** (`X r`, a lock's resource after the holder's step) are unfolded as
  a precondition is (atoms, projections of structure values: `L.R G` of `FLock.prod`), and proved
  by a hypothesis `Y r` with the same atoms, each equal up to reducible unfolding or with
  provably equal arguments (`proveEq`: a stored `a + 1` against `BitVec.ofNat 32 (k + 1)`),
  reordered by AC. A hypothesis `Y r` (a segment's post `Q₀ a ⋆ F`) has its facts moved first and
  split (`sep_lift`, `sep_ex`).
* **Ghost values of products** are normalized in hypotheses and goals: `(fun u => (upd G t g
  u).2)` is `upd (fun u => (G u).2) t g.2` (`upd_snd`, `upd_snd_apply`, eta-reduced), `upd G t g
  u` of distinct threads `G u` (`upd_ne`), and a data field of a value that a user definition
  builds is reduced (`(gH x r).2` is `x`; a predicate field, `P.inv G m`, stays folded). A
  protocol's invariant `proto.inv G m` at a stop is split as at entry (the projection of its
  structure value); a fact of a user structure (`U G rX m`) stays, its fields next to it, each
  normalized, kept folded, and split as a copy.
* **The protocol's lemmas** passed as terms (`fsym [U_hold, shape_next, sum_le4, …]`): a lemma
  whose conclusion is a proposition other than an equation proves a side goal of that shape
  backwards (`wpChain`: its premises are side goals again, with backtracking over the
  hypotheses, to depth 3; `U` at the holder's next place from `U` at its place and the shape
  there). A lemma whose conclusion is an arithmetic fact gives that fact forwards (`wpForward`):
  when a hypothesis enters that is its first premise and its other premises are hypotheses (the
  counter's bound and next value from the protocol's `Shape`, which the checked `+ 1` and the
  store's resource need).
* **The program normal form** is `fsym_norm` with the steps of a concurrent body (`CNorm`), but
  without the unfoldings of concurrent commands (`atomicRmwAsC` as an oracle pick and a `MemM` op
  is the solo reading of the `CTriple` backend; in a run it is a stop that a protocol's rule
  takes). A generated function with no rule is inlined.
* The caller's terms are related to each step's context: a local that a substitution eliminated
  (`m'.current = t` substitutes `t`) is replaced by its value (`refreshUser`). The branches of a
  disjunction are split before either is walked, and each may substitute the same local by a
  value of its own: each branch is walked with the substitutions of its own branch
  (`eachBranch`; regression `SepAuto.WP` `sibling_values`). At entry the hypotheses are split in
  the context's order; one that splitting an earlier one renamed (a substitution reverts and
  reintroduces the facts that mention its local) is split as its new local (`liveFVar?`), and a
  field that a substitution put in place of a local, whose value a fact then fixes
  (`m.current = 1`, after `hc : m.current = u` replaced `u`), is that value in the goal and the
  hypotheses, as the local's would be (`fieldValues`; `entry_renamed_hyp`); other facts of a
  field (`m.threads = #[…]`) stay equations. If `A ?x ∧ B ?x` leaves goals, the walk tries
  the other order, even when `A ?x` succeeded by choosing a witness that blocks `B ?x`.
  It keeps the retry only if fewer goals remain and none contains an unknown
  (`and_second_first`, `and_witness`, `or_witness`). A program run is walked only once.
* **An unreachable case** (an `∃` the walk would pick a witness for, a goal `False`, a panic) is
  closed by `refute`: Lean's `contradiction` with the hypotheses read up to reducible unfolding
  (`False` and empty types, `p` and `¬p`, `a ≠ a`, two constructors, a closed fact `decide`
  refutes). A fact behind a user definition (`U32At m 0 0 0`, decoded bytes of a symbolic memory)
  is not evaluated; a clash it hides is the arithmetic's or a rule's (`refute_reducible`).

```lean
theorem lock_wp (hP : L.Fits K P U ok) (hcost : P.cost = none) {p : Ptr} (hp : p = L.ptr)
    (hS : L.c = mutexS.c) (t : ThreadId) (g : γ) (hg : L.ph g = .out) (hok : ok g) (io : Io)
    (G : ThreadId → γ) (m : Mem) (d : Nat) (hi : P.inv (upd G t g) m) :
    P.WP t (Io_Mutex_lockUncancelable p io) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
      ∃ rL, P.inv (upd G' t (L.set g .holds rL)) m') G m d := by
  have hS : mutexS.c = L.c := hS.symm
  fsym [wp_casOn hP mutexS hS, wp_waitOn hP mutexS hS,
    WP.loop _ _ (lockInv P L t g d) (fun _ => 0) (lockPost P L t g d)
      (loop23_body hP hcost hS t g hok d io),
    L.ph_set, L.set_set, hP.ok_set, mutexS]
```

A thread's own stack block (`main` before its spawn: the allocation, field pointers, stores at
byte offsets of the block's bytes, `FTotalTriple.storeBytesAt`) is walked segment by segment;
the size of a closed array (a struct's encoding whose `Enc` is not `LawfulEnc`) is a literal for
the arithmetic (`reduceClosedSize`, evaluated by the kernel), and a closed side goal that `decide`
does not evaluate is `decide +kernel`. Over imported constants only, the kernel makes that check
in the imports' environment (`importEnvFor?`, `kernelDecides?`), which does not wait for the
file's earlier theorems, and the goal takes `decide`'s proof `of_decide_eq_true inst rfl` itself;
the kernel checks it again with the theorem, so a wrong answer there can only fail the theorem.
These two kernel calls (`Kernel.isDefEq`, `Kernel.whnf`) run without the heartbeat limit and
without the cancel token: a closed fact whose evaluation is very long is given up only when the
kernel returns, where `decide +kernel` stopped at `maxHeartbeats`.

The protocol's start at the spawn is walked too, so a `main` is one `fsym` call from its start
facts (`FOwned.start0_facts`: the parts, the plain mode, one thread, no atomic location, no
waiter, no block):

* **facts of a step's run**: a segment's rule gives its continuation the step's run
  `(x.run m).run = some (.ok (a, m'))`; the run lemmas (`@[fsym_run]`: `store_runFacts`,
  `alloc_runFacts`, `ptrProject_runFacts`, `load_runFacts`, … in `Fsym/AutoWP`; a caller's lemma
  with a run premise, such as
  a protocol's spawn lemma `inv_spawn`) give what the segment's step relation does not carry: the
  new block's pointer, the atomic locations and the futex queue a step keeps, the child of a
  fork (`wpRunFacts`). A run lemma's run premise is any of its premises that the run matches
  (`matchNormal`: up to instances, `(1 : BitVec 32)` for `1#32`, and closed values, a protocol's
  `dPtr` for `⟨some 0, 0⟩`; the command is not unfolded). The other premises of a caller's lemma,
  and at an error outcome of every lemma, are side goals (`forwardSides?`: the invariant at
  `{ m with current := u }` by the caller's frame lemma); a conclusion with a decode
  `(intOfBytes …).run = …` is split as any other. The run of a pure step is rewritten by the
  caller's equation for it (`square_run`). Equations of a memory's field and Boolean facts rewrite
  side goals (`fieldEqs`: the case of a ghost value's flag), and `m.afterAlloc …` has the fields of
  `m` and one more block (`afterAlloc_threads`, …);
* **side goals by the caller's lemmas** (`wpChain`): a lemma that concludes a proposition, an
  equation from a premise that is no equation (`isChainEq`: `Inv G m → curBytes m b o 4 =
  Enc.encode s`; the others only rewrite) or, for an `∃` goal as a whole, an `∃` (each message of
  an atomic location decodes); its conclusion matches as a run premise does (`matchNormal`), its
  premises are side goals again (a stop's `proto.inv G₁ m₁` is the premise `Inv G₁ m₁`, `hypIs`);
* **a protocol's start backwards**: a caller's lemma (`inv_start`) proves the spawn's invariant;
  its premise about the thread's part, an assertion with unknowns (`bytesAt cPtr ?A S K ?bs`),
  takes the atoms of a hypothesis that unify with it up to unfolding (`assnByHyp`), its closed
  premises are `decide +kernel`. The child's ghost value is fixed by the protocol's `init`, a
  field of a structure value that no lemma proves: its value, an equation `?g = …` that assigns
  the unknown;
* **existential facts forwards**: a caller's lemma whose conclusion is an `∃` (`inv_of_box`:
  `∃ rM, rM.Plain ∧ P.inv … m`, the part the thread keeps) is applied before a stop to the newest
  hypothesis that is its first premise, the others side goals (`wpForwardEx`); its witness is a
  local that the caller's later terms take as an unknown (`loop_body _ _`);
* a hypothesis of the same predicate whose arguments are equal up to unfolding (a ghost value
  `gOut 0` and the value a protocol's `init` fixed) closes a side goal (`wpAssumptionArgs`); a
  `ThreadId` order is the arithmetic's (`numAliases`); the first part of a conjunction left with
  an unknown that the second part fixed is tried again;
* **a spawn's split of the thread's part**: a side goal `EUpd P (?A ⋆ B)` (`FJ.wp_spawn_upd`: the
  child takes `B`, the thread keeps the unknown `?A`) is the planner's: it takes `B` out of `P`,
  and what is left is `?A`. A caller's lemma that reads one atom of the part, wherever it is, has
  the same premise (`StructLo.BlkOk.of_fowned`: the full extent of a client's struct).

Regressions: `tests/roadmap/sep-auto/SepAuto/WPRaw.lean` (raw steps: each item above, and the cases
that stay open) and `tests/roadmap/sep-auto/SepAuto/WP.lean` (two segments of any protocol, the second's
precondition the first's inferred post; a call by its contract, `call_contract`; a thread's own
stack block and its fields, `block_fields`; the facts of the steps' runs, `run_facts`; a
`ThreadId` bound, `thread_bound`; `wpAssumptionArgs`, `same_pred`; a Boolean fact,
`bool_case`; a conjunction's part again, `and_retry`; a protocol's start at `main`'s spawn from
`FOwned.start0_facts`, backwards with a caller's run lemma for the fork and the `init`
equation, `main_start`, and forwards, `main_start_ex`; a spawn that splits the thread's part,
`split_spawn`, and the rejected `split_spawn_gone` and `split_spawn_missing`), the
`main` walks of `Proofs/Sync/{Mutex,Handoff}.lean`, `Proofs/Sync/SnapshotCache/Client.lean` and
`Proofs/Threadsync/{Mutex,Handoff}.lean`, and `WPMutex.lean` (the generated `Io.Mutex` of
`examples/iogroup`: `lock`, `unlock` and the lock loop's body for every protocol with the lock,
the statements of `Proofs/Iogroup/Lock.lean`; 3 `fsym` calls for the 25 hand steps of the
hand walk) and `WPHold.lean` (the lock holder's loads and stores by `FLock.Fits.wp_hold` with the
holder's next places, `U` by the protocol's lemma backwards, a bound forwards; its clients are
the walks of `Proofs/Sync/SnapshotCache/Client.lean`, `Proofs/Sync/{Mutex,Handoff}.lean`, `Proofs/Threadsync/{Mutex,Handoff}.lean`
and `Proofs/Iogroup/Counter.lean`). Limits: a segment's post is inferred at its first return (a segment with branches
whose states differ needs the caller's rule for it); a protocol's ghost update at a stop is
the protocol's rule (its `Fits` lemmas), not inferred.

## The arithmetic solver

The pointer equality fallback and protocol field simplifier use local equations in
context order. They skip a rewrite when its right side contains its left side, directly
or through earlier local equations. For example, `n = (window xs i n).length` remains
available to arithmetic without repeatedly expanding `n` during simplification.

After a sequential walk, `fsym [step, …]` also tries supplied lemmas against remaining
equations and arithmetic goals with no unknowns. The conclusion must unify with the whole
goal. The same bounded chaining used for protocol side conditions checks all premises,
including ones that need arithmetic normalization. A failed application leaves the original
goal. This final pass adds no rewrite rules to the walk. See `SepAuto.Arith` and the
factorial and Euclidean algorithm contracts in `Proofs/Recursion/Proofs.lean`.

Side goals are about words, pointer offsets and sizes. The solver (`arithCore`, also the tactic
`fsym_arith`; its normal forms and lemmas are `ZigLean/Sep/Fsym/AutoArith.lean`):

1. turns the hypotheses into **facts in normal form**, each once per run and each normalized with
   the facts before it: values of words and pointers as natural numbers, user definitions of
   values unfolded, overflow bits and shifts as values, low and high masks as remainders by
   `2 ^ x`; and **no wrap-around** where it cannot happen (`Zig.toNat_add_of_lt` and friends: the
   side condition by the discharger). Every reading of a word goes through its unsigned value
   `x.toNat`, for any width: a signed value `x.toInt` is `x.toNat - 2 ^ w * (2 * x.toNat / 2 ^ w)`
   (`toInt_eq_div`; a division by a literal for a literal width, which `omega` reads without a
   case split), and so are `Zig.val`, signed comparisons and signed overflow bits; `setWidth`
   (widening, `@truncate`) and `BitVec.ofInt` are remainders by `2 ^ m`, removed where the value
   fits. `@intCast` of either signedness steps by `intCast_step` (`r.toNat` is that
   of `BitVec.ofInt m v`: `r.toNat = a.toNat` where an unsigned value fits). A packed struct's
   bits are read through its generated (reducible) `Packed` instance: the `or` of its fields'
   shifted bits, a zero field dropped (`Node.Size.toInt` of an even size is the size; no
   per-type step lemma). Before that, the bits of the value of valid bits are those bits
   (`packedRoundTrip`: `Packed.toBits (Packed.ofBits b) = b`, a `fromInt` stored and read back as
   a size): the law `LawfulPacked` (`ZigLean/PackedLayout.lean`) is stated once for every packed
   struct by its layout (`PackedLayout`: fields that tile the backing integer, of lawful types),
   and `fsym` derives a type's instance from its generated `Packed` instance
   (`lawfulPackedOf?`: an instance in the context first, so a generic client over
   `[LawfulPacked T n]` uses its own; else a packed struct's fields from its `ofBits`, an
   exhaustive enum by its tags, a non-exhaustive one by definition; cached per run); the bits' validity holds by definition
   for a type without an exhaustive enum, else by a hypothesis or the discharger. The other
   direction of the law is a rewrite too: a value with every bit determined is the value of its
   bits (`packedValRoundTrip`: `Packed.ofBits (Packed.toBits v) = v`) and those bits are valid
   (`packedValidToBits`); `Packed.mask v = allOnes` by definition for a type without a float field,
   else by a hypothesis or the discharger. The per-type round trips of the
   proofs are these rewrites (`Proofs/Layout/Proofs.lean`, `Proofs/Threads/Proofs.lean`). Each
   direction is derived on its own (`LawfulPackedBits` for `packedRoundTrip`, `LawfulPackedVal`
   for the other two; ledger #packed-lawful-split, closed): a packed union, and a struct with a
   packed-union field, has the bits direction only (the value direction fails closed); an array
   or vector, and a struct with such a field next to fields of any other kind, has each
   direction its lanes and fields have. Regression:
   `tests/roadmap/sep-auto/SepAuto/Packed.lean`;
2. normalizes the target the same way;
3. adds facts about symbolic powers of two (`0 < 2 ^ x`, `2 ^ x < 2 ^ c` from `x < c`, a fact or a
   conjunct of one), masks of opaque words (`a &&& b` with `b = 2 ^ x - 1` or
   `b = 2 ^ w - 2 ^ x`, checked by `omega`), remainders by `2 ^ x` (bounds, multiples, `z % M = z` or `0` where `omega` shows so), and
   remainders `z % y` by any other divisor that is not a literal (`z % y ≤ z`, and `z % y < y`
   where `omega` shows `0 < y`);
4. adds `z % 2 ^ x = z % L % 2 ^ x` for a literal power of two `L = 2 ^ c` of the problem with
   `x ≤ c` (`mod_pow_of_le`: `omega` reads `z % L`, not `z % 2 ^ x`), and runs `omega` on the facts. `omega` case-splits on every truncated subtraction, `Int.toNat`,
   `min` and `max`; a term whose case the split-free (linear) facts decide becomes an opaque
   atom with a linear defining fact (`subAtom`, also a subtraction truncated to `0`, `toNatAtom`,
   `minAtom`, `maxAtom`), so no split is explored for it. A disequality is a case split too
   (`x < y ∨ y < x`): where the linear facts decide its side it becomes the strict order (the
   negative branch of the retaining reset's `size == 24`, with `24 ≤ size`, is `24 < size`), which
   prunes the case facts that a goal failing later in the branch would search (ledger
   #undecided-eq-branch-cost; regression in `SepAuto/Arith.lean`). A case probe is not retried with a
   subset of the facts it failed with (`detProbe`; an undecided `min 4096 (2 ^ k)` of the page
   allocator's `alloc` was probed again for every side goal: 100k heartbeats, now 89k);
5. unless the call is a probe (`quick`), `t % M = c` follows from a fact `u % M = c` with `t = u`;
6. unless the call is a probe, `omega` runs again with the relevant facts each normalized against
   all the facts (`renormFacts`: a hypothesis is normalized once, against the facts before it, so
   a conditional rewrite whose side condition a later fact proves applies only now: the loop test
   `i < n` after an invariant's `tsum n g - tsum i g`) and with the **congruence of atoms**
   (`atomCongr`): an atom that applies a function the solver does not read (a library sum
   `tsum x.toNat g`, a caller's `f x.toNat`) to a term containing the side `l` of an equation
   `l = r` of the facts, `l` itself an atom (`x.toNat = i.toNat + 1`, a counter's step), equals
   the atom with `r` for `l`, in normal form (`tsum (i.toNat + 1) g` is
   `tsum i.toNat g + g i.toNat`). Each fact rewrites an atom at most once, an equation to a
   non-atom first, an alias (`y.toNat = x.toNat`) only else, so the rewrites end; at `Nat` and
   `Int`; not in a probe. In a product, a checked difference (`d.toNat + b.toNat = a.toNat`) is an
   equation for its result too: `d.toNat * w` is `(a.toNat - b.toNat) * w`, which `omega` cannot
   relate itself (elsewhere the fact is linear, and `omega` reads it as it is); the sum
   `a.toNat * w` is still `(d.toNat + b.toNat) * w`. Atoms that facts equate
   (`x.toNat = y.toNat`, `y.toNat = xs[i].toNat`) are one atom in a product: the one that has an equation, else the one
   that reads an item, stands for all of them. For this step two reads of one collection are connected whatever
   their indices, and literals in an index are added up (`xs[i + 1 + 1]` is `xs[i + 2]`).
   Where a type depends on the replaced side (the index of an item read, whose bound is a proof about it), `simp`'s
   congruence rewrites it, and a side in a bound proof alone is no part of the atom (`occurs`). The type check of the
   rewritten term is the last resort: it compared the types of the two bound proofs by unfolding all of both, 4 of 5
   heartbeats of a sift down over a list (ledger #sift-down-list-cost);
   A word variable inside an operation that `omega` does not read
   (`x ^^^ w`) is rewritten by what a fact says of it: `w.toNat = r` gives `w = BitVec.ofNat n r`, in a second pass
   beside the one above (the byte that a checksum widens). The library sum `tsum` (`ZigLean/Sep/Inv/TSum.lean`) has the
   non-recursive normal forms for a counter-dependent invariant (`tsumSubLt` where the term is not
   `0`, `tsum_sub_of_le`; a bound `n + 1` by `tsumSucc`, a numeral bound kept). Regression: `tests/roadmap/sep-auto/SepAuto/AtomCongr.lean`
   (the side goals of `counted.tri`'s step; ledger #arith-atom-congruence).

`omega` is given only the facts **relevant** to the target: those connected to it by shared
atoms (its variables: words' values, offsets, fields), transitively (`relevantFacts`); a target
without atoms (`False`: a refutation) gets all facts. Irrelevant facts (another object's
alignment `% 8`) cost `omega` case splits on a problem that fails. The **case facts**
(disjunctions: the pairwise disjointness of owned regions) come last (`omegaFacts`): only when
the plain facts neither prove nor refute the target, and never for the planner's size probes of
a carve (`n = sz`, `n ≤ sz`, `sz ≤ n`: the disjointness of other regions does not bound a
region's size, and a failed search through them is exponential: 1.8M heartbeats for a node of
`n ≥ 24` bytes against its 24 joined header bytes in a state of three blocks, ledger
#carve-size-probes). A **probe** (a quick `arith`, a rewrite's side condition in the discharger,
the offsets' equation when two pointers are compared) searches the case facts within
`probeCaseBudget` heartbeats of its own and fails past them: a probe may ask what no fact
decides (two offsets in blocks of unknown addresses), and its failure only withholds a step
(ledger #probe-case-budget). The budget (`withBudget`) never exceeds what remains of the
context's `maxHeartbeats`; wherever in the probe it runs out (in `omega`, or in a step around it
such as the rewrite of a split term), the probe fails, while the context's own limit still ends
the run. Obligations (a rule's side goals, `fsym_arith`) are not bounded.

`omega` eliminates every variable of a consistent problem before it gives up, and before it looks at the sides of
a disequality, so a question that no fact decides costs a search through all relevant facts. Such questions are
avoided where the answer is known or not needed (ledger #refuted-target-case-search). A question is asked first from the
facts about **its own atoms** (`ownFacts`; an identity needs none). One about an exponent `x` leaves out the facts that
name only `2 ^ x`. Of a remainder that a fact says is `0`, `extraFacts` asks only whether the number is positive, which
gives `2 ^ x ≤ z`. The congruence of remainders (`modCongr`) tries the terms over the same atoms first, for a goal before
`extraFacts`. `carve` starts with the region whose start is nearest to the part's (`carveOrder`). Regression:
`SepAuto/Arith.lean`, `Avoided`.

A **`Bool` result** is read as a proposition: `==` of a lawful `BEq` type and `!` of a decision
become `decide`s, and an equation of two decisions the equivalence of their propositions
(`Bool.beq_eq_decide_eq`, `not_decide_eq`, `decide_eq_decide`; `ZigLean/Range.lean`), which `omega`
decides; an equivalence with a constant side is the other side (`iff_true` and its three
siblings). A recursive step's `(a % 2 == 1) = (b % 2 == 0)` from `a + 1 = b` closes in the walk
(the parity group of `Proofs/Recursion/Proofs.lean`). Regression: `SepAuto/Arith.lean`,
`BoolResults`.

An **implication** (a loop invariant's `⟪s.it = none → x0 = none⟫` at the next iteration) is
proved with its premise as a fact (a premise the facts refute, `some N = none`, closes it); an
implication among the facts gives its conclusion once its premise normalizes to `True`
(`true_implies`) or, where the premise is no arithmetic (`b = true` of a Boolean term, `o = none`),
is a fact itself (`premiseFacts`: `omega` reads the implications between arithmetic); a fact in
normal form that is the target closes it before `omega` (a target that is no arithmetic,
`x0 = none`; ledger #arith-implications).

A **condition that is no arithmetic** (the `b = true` of an `if` or of a rewrite's side condition, `b` a Boolean
term) holds in the discharger where it is a fact, up to the proofs in it: an item's two reads
`xs[i]'h` differ in the bound's. Regression: `SepAuto/Arith.lean`, `BoolConditions`.

Results of the discharger and of the probes are cached per run; a cached proof is reused only
where its free variables are in scope. **Nothing obtained under a limit is cached as a
failure** (`limitedRun`): a probe's failure at the heartbeat limit (its budget spent, or
`maxHeartbeats`), and a derivation's (a field, a layout, a `LawfulEnc` or `LawfulPacked`
instance) that ran out of its nesting budget somewhere inside, say nothing about the input: an
obligation without a budget, or a query of a type nested inside one past the budget, retries it.
The caches belong to one run (theorems are elaborated in
parallel; a run is identified by the option `fsym.run`). What the arithmetic reads off a proposition (`arithTerms`: its
powers, masks and remainders) and the rewrites of the context's equations (`localRewrites`) depend on the propositions
alone and are kept through backtracking: each failed side condition of a rewrite asks for the former of every fact, and
each fact of a stop is normalized with the latter. A question that `omega` did not prove is not searched again in the
run (`omegaRaw`, `RunCaches.omegaFail`): the key is all that the answer depends on, the transparency, the statement and the
propositions of the facts in their order, so it is kept through backtracking too. Questions with unknowns (in a fact's proof
too) and failures under a limit are not recorded. Regression: `SepAuto/Arith.lean`, `failed_question_once`. A
question that was proved is kept under the same key (`RunCaches.omegaProved`), its proof as a function of the facts that it
uses, and applied to the proofs at hand: the paths of a walk prove each fact anew. Regression: `proved_question_once`.

**`omega`'s certificates are shared** (`omegaRaw`). Core `omega` builds a tree: every step
serializes its coefficient lists again, a constraint used twice is proved twice, and every call
serializes its atoms and facts again. Unshared, the certificates of one ArenaSpec walk
(`loop66_c0`) reached 64M term nodes for 0.23M distinct ones, and the elaborator held them until
the theorem was checked (ArenaSpec*: 6.4–9 GB at one thread; shared, 3.7–4.3 GB). Each
certificate is therefore hash-consed
against the run's table (`RunCaches.omegaTerms`): a subterm becomes the equal one already in the
table (`Expr.equal`, binder names and annotations included). A problem without unknowns (its
target and its facts' types have no metavariables) is solved one metavariable depth deeper, so
`omega` can assign only its own goals, and those goals (whose assignments hold the unshared copy)
are dropped with the depth once the proof is instantiated. A proof that still mentions one, or
needs a postponed constraint of the depth, is treated as no proof. A problem with unknowns is
solved at the context's depth as before, where `omega` may assign them. The table is a persistent
set: the caches of a run are shared between threads (`fsymRuns`), so the runtime never updates
them in place, and an insertion into a hash set copied all of it (quadratic in the run). The
interning (`internTerms`) is meta-level code: it only rebuilds `Expr` values and never appears in
a proof term. The kernel checks every theorem as before. The regression test `omega_proofs_shared`
(`tests/roadmap/sep-auto/SepAuto/Arith.lean`) type-checks shared proofs, finds no duplicate node
in them and no goal of `omega` kept, and proves a problem with an unknown.

## Loops

A loop `(Zig.loop (B xs) again).run s₀` that no rule is about is proved by its **registered
invariant** (`@[fsym_inv]`, P09-E4, `docs/invariant-synthesis.md`): definitions next to the loop
body `B`, named by their part.

```lean
@[fsym_inv] def fill.loop.inv (p : Ptr) (n : BitVec 32) (v0 : BitVec 64) (s : Locals) : FAssn := …
@[fsym_inv] def fill.loop.meas (n : BitVec 32) (s : Locals) : Nat := n.toNat - s.i.toNat
@[fsym_inv] def fill.loop.post (p : Ptr) (n : BitVec 32) (v0 : BitVec 64) (r : Exit × Locals) : FAssn := …
```

* `B.inv` is the invariant at the start of an iteration, `B.meas` the measure (total correctness:
  it decreases at each repetition), `B.post` the assertion at the exit. Without `B.post` the
  exit post is an unknown that the step's walk infers (P09-E2, §Inferred posts below): the
  strongest post of the step's exits, which keeps the exit's label and test for a translated
  caller's `match` on the label. The attribute checks, when it is added, that `B` is a defined
  program over locals (`StateT σ m ε`: `MM σ ε`, `CM Tgt σ ε`, a pure function's `Zig.M σ ε`),
  that the definition has no universe parameters, explicit parameters with names of their own,
  the locals as its last one (`s : σ`, `r : ε × σ` for the post) and an `FAssn` value (a `Nat`
  for the measure). A name is one definition, so there is one of each part per body and mode.
* **A goal with a deadline** (`CTriple P (c.deadline d) Q`, `ZigLean/Sep/Core/Deadline.lean`) uses the
  same registered parts: a loop whose body keeps the deadline `b` keeps `b * (B.meas s₀ + 1)`
  (`CTriple.deadline_loop_measure`; with a ghost measure as the invariant's last parameter,
  `CTriple.deadline_loop`). No number is given: the walk of the body adds up `b`, the largest of its
  paths, and the goal's `d` has to pay for the loop, read as a sum of products (`d * (n + 1)`), or by a
  fact (`n ≤ 3`). `b` is one number for every run of the body; if a run's stops depend on the locals,
  the walk stops (`deadline_missed`).
* **A second invariant, for the credit mode** (maintainer decision 2026-11-24). The registry is
  keyed by the loop body and the **mode** of the walk. The parts above are the plain mode's. A
  body may also register `B.credits.inv` and `B.credits.post`, for a walk that pays its steps
  with credits:

  ```lean
  @[fsym_inv] def count.loop.credits.inv (p : Ptr) (n : BitVec 32) (v0 : BitVec 64) (s : Locals) (k : Nat) : FAssn :=
    ⟪… ∧ k = n.toNat - s.i.toNat⟫ ⋆ …
  @[fsym_inv] def count.loop.credits.post (p : Ptr) (n : BitVec 32) (v0 : BitVec 64) (r : Exit × Locals) : FAssn := …
  ```

  * **What selects the mode** is the state at the loop: it is the credit mode when the state
    holds a `credits n` atom and neither `plain` nor `unmetered`, and the plain mode otherwise
    (`loopModeOf`). This is what decides a step too: with the plain mode a `Zig.tick` needs no
    credit, and without it only a credit pays it.
  * The credit-mode invariant ends in its **exact count** `n : Nat` after the locals: the body
    runs left before the last one. It does not name the one credit of each run and its receipt. The rule is the
    backend's counted loop rule (`FLogic.loop_exact`, for total and partial correctness and a proof over a variable
    `L : FLogic`; `CTriple.loop_exact`; in a goal with a
    deadline `CTriple.deadline_loop_exact`; `ZigLean/Sep/Core/Cost.lean`, which the proof imports),
    whose precondition is
    `B.credits.inv … s₀ n ⋆ credits (n + 1)` and whose postcondition is
    `B.credits.post … r ⋆ spent (n + 1)`. Its step, `∀ s n, T (B.credits.inv … s n ⋆ credits 1)
    ((B xs).run s) (fun r => floopExact again (B.credits.inv …) (B.credits.post …) n r ⋆ spent 1)`,
    is walked like any step: one credit in, one receipt out, and the count lowered by exactly
    one at a repetition or zero at the exit. A wrong count fails there, and one credit too few
    has no plan at the entry.
  * A run that costs more than its one credit (a call with a declared count) has the rest in the invariant: the
    credits still to spend beyond one for each run, and the receipts beyond them. Client: `pushAll`
    (`tests/roadmap/queue-adt/QueueAdt/PushInv.lean`).
  * The registration rejects a `B.credits.meas` (the count is the measure) and a credit-mode
    invariant that does not end in a count. The exit post is registered, not inferred.
  * **One mode registered.** A plain walk at a body that registers only the plain parts is
    unchanged. A credit walk at such a body is an **error** that names the missing
    `B.credits.inv` (fail closed: `fsym` never takes the plain-mode invariant for a walk that
    counts its steps, and never takes another reading of it). A credit walk in a logic without a
    counted loop rule (the thread logics) is an error as well. A plain walk at a body
    that registers only the credit parts finds no registered invariant, as before.
  * `air2lean-invgen` emits the credit parts from the plain ones for every family it has
    (`docs/invariant-synthesis.md`, "The credit mode").

  Regression: `tests/roadmap/sep-auto/SepAuto/LoopCredits.lean` (one body in both modes, in total and
  partial correctness and in every logic, the concurrent rule, a wrong count, one credit too few, a credit walk with only a plain
  invariant, the rejected registrations). Clients: `Proofs/Lists/Linked.lean` (`sum_exact`,
  `sum_loop_exact`), `Proofs/Lists/Alloc.lean` (`freeAll_exact`).
* **A ghost measure**: an invariant whose locals are followed by `n : Nat` (`B.inv … s n`, with
  no `B.meas`) is measured by `n`, which the invariant relates to its ghost state (a list walk's
  nodes left, `zs.length = n`, which the locals do not determine). The rule is `loop_ghost_ex`
  (`FLogic`, `FTTotalTriple`: the step `∀ s n, T (B.inv … s n) ((B xs).run s)
  (floopNext again (B.inv …) B.post n)`), and in a partial logic the loop rule with
  `∃ n, B.inv … s n` (regression `tests/roadmap/sep-auto/SepAuto/ListWalk.lean`, client
  `Proofs/Lists/Linked.lean`).
* `fsym` applies the backend's loop rule with them (`FLogic.loop_measure`, `FTriple.loop`
  in the partial logic, `FTTotalTriple.loop_measure` and `FTTriple.loop` in a thread,
  `CTriple.loop` in the concurrent backend) as a rule (`tryRule`, `loopInvRule?`): its
  precondition `B.inv … s₀` is planned in the state and the rest is the frame, which stays
  outside the loop; its premise, the step `∀ s, T (B.inv … s) ((B xs).run s) (fun r => if again
  r.1 then ⟪B.meas … r.2 < B.meas … s⟫ ⋆ B.inv … r.2 else B.post … r)`, is walked as a branch
  of its own (in the context of the loop), then the walk goes on after the loop from `B.post`
  (or from the inferred exit post, once the step's walk has determined it). The
  body is inlined in the step as a generated call is (`unfoldCmd`: a generated program run from
  a state, `StateT.run (B xs) s`).
* **A body that is a member of a recursive group** (the loop of a function that calls itself, the
  arena's `alloc`: `partial_fixpoint`, which `unfoldCmd` leaves) is opened once in its loop's
  step, by its unfold equation (`groupBody?`), when no rule about the body applies. A call of the
  group in the opened body needs a contract, the caller's or the recursion's
  (§Recursive groups). Regression: `SepAuto/LoopInv.lean` (`nest_total`: a function that
  calls itself in its loop, by `FTotalTriple.rec_group`; `spin_ct`, concurrently, by the caller's
  contract; a call without a contract and a wrong exit rejected).
* **A pure function's loop.** A pure generated function (`Zig.Result`) runs its loops over
  `Zig.M σ ε`, which has no memory; a walk that inlines it (`StateT.lift (f …)`) meets the
  command `StateT.lift ((Zig.loop (B xs) again).run s₀)`. Its body registers its parts the same
  way, and `fsym` applies the lifted loop rule (`FLogic.liftLoop_measure`,
  `liftLoop_ghost_ex`, `FTriple.liftLoop`, `ZigLean/Sep/Core/Loop.lean`; in a thread
  `FTTotalTriple.liftLoop_measure`, `liftLoop_ghost_ex` and `FTTriple.liftLoop`, the sequential
  rule with the locality of a pure step, `AutoThread.lean`), whose step is
  `∀ s, T (B.inv … s) (StateT.lift ((B xs).run s)) …`. The invariant is an assertion: the memory
  does not change, and the frame stays outside the loop. A pure function takes no step that a
  walk counts (`Zig.tick` is a memory command), so its loop has no credit mode: the plain-mode
  registrations are used in every walk, with the state's credits in the frame. The concurrent
  backend has no lifted rule (the loop stays a residual). Regression:
  `tests/roadmap/sep-auto/SepAuto/LoopInv.lean` (`twice_*`, a mutated body and a measure that
  does not decrease rejected in the step).
* The parameters before the locals are matched by name with `B.inv`'s. `B.inv`'s first ones are
  the body's arguments `xs`; the one named `s0` is the locals at loop entry `s₀` (the
  generator's name; the registration rejects another parameter of a locals structure's type);
  every other one (the value at a pointer at entry, `v0`) is an unknown that the plan of the
  precondition assigns. A fact of the precondition that only the whole plan determines (an
  existential's witness fixed by a later atom) is proved by arithmetic once it is determined.
* An invariant that does not hold at the entry (no plan, or a plan that leaves an unknown), after
  the views of the atoms its plan wanted, stops the walk at
  the loop (report reason `invariant_not_established`, condition `loop_entry`). A registration
  that does not fit the loop (no `B.meas` in a total logic, a parameter of `B.meas` or `B.post`
  that `B.inv` does not have or has with another type) is an error. The step's side goals that the walk does
  not prove are left to the caller, as a rule's are; a wrong invariant that holds at the entry
  fails there, at the step's next iteration (regressions:
  `tests/roadmap/sep-auto/SepAuto/LoopInv.lean`: total, partial, in a thread, concurrent without
  an exit post, an invariant the step does not keep, one that the entry does not establish, and
  rejected registrations).
* The registry is for a loop that no rule applies to: the caller's and the library's rules about
  the loop are tried first, again with the facts of the state's atoms (`moreFacts`) and the views
  their preconditions wanted; a rule that applies with side goals it leaves is taken instead (a
  rule whose side goal the facts refute is not).
* **A proof over a variable logic** `L : FLogic` has the loop rules with a measure (`FLogic.loop_measure`,
  `loop_ghost_ex`, `loop_exact` and the lifted ones): a measure makes the number of runs finite, so the rules need
  only `bind`, `ex`, `lift` and `pure`, which every `FLogic` has. Total correctness is their instance. The rule without a
  measure is of partial correctness only (`FTriple.loop`). Regression: `SepAuto/LoopCredits.lean` (`count_every`).
* Not covered: a sequential loop inside a concurrent function's `ConcM.liftMem` command (it
  stops with no rule), and a proof over a variable `TLogic` (no loop rule: the loop stays a
  residual).

### Inferred posts (P09-E2)

A postcondition that is an unknown is inferred by the walk, in every backend that walks a
memory program (`FTotalTriple`, `FTriple`, the thread triples, `CTriple`, a `MemM` segment of a
`WP` walk):

* **An unknown over its own locals** (`?Q`, `?Q x h`): at a return of `v` in the state `P` it
  becomes `fun r => ∃ xs, ⟪φs⟫ ⋆ (⟪r = v⟫ ⋆ P)` with the walk's locals (`inferPost`); the
  branches of a split are joined first, one unknown per branch (`joinPosts`).
* **An unknown applied to computed arguments** (`?E as`): only an unknown that the walk itself
  infers, a registered loop's exit post that the engine created (no `B.post`) or the goal's
  unknown postcondition (also through the unknown it is assigned through, after a case split
  substituted a variable it takes: `?Q true v`). Any other unknown is unified as before. The
  entailment of a return first takes the post's decided conditions (`decidePost`: by
  evaluation, a loop step's `if again r.1 then … else ?E r` at an exit `(label, s)`; by a
  hypothesis; by the facts). A condition it does not decide (an exit label that is not a
  constructor) is split on, so the repetition is proved as before and the exit's post carries
  the condition as a fact. A return into the unknown is noted with its strongest post, which
  states its arguments by equations (`noteExit`); the unknown is never unified with the state.
  When the unknown's walk ends, it becomes the join of its returns' posts,
  `fun ys => ∃ b : Bool, if b then sp₁ ys else …` (one return: its post), and each return's
  update goes into its part of the join (`finishExits`, `upd_join_l`, `upd_join_r`; each checked
  before the unknown is assigned). The walk ends at the end of the run, and for a loop's exit
  post before the loop's continuation is walked.
* **A loop's exit post** is inferred only if the step's walk closed every path, so each exit it
  reaches is noted. A step that stopped (a residual), or a join that does not fit a return,
  leaves the exit post unknown: the continuation is not walked and stays a residual (report
  reason `exit_post_not_inferred`, condition `rule_continuation`), as do the noted returns
  (condition `postcondition`). A step whose every path closed without an exit (the loop never
  exits) gives `⟪False⟫`. A return whose unknown was determined otherwise in between is left as a
  residual (`postcondition_not_proved`).

The inferred post is the strongest one only up to what the walk keeps: the facts and atoms of the
state at the return, with the walk's locals existential. A local of a sort above `Type`, or a fact
whose proof the state names, cannot be abstracted. The return then stays a residual and the
unknown is not assigned from it.

## Recursive groups

`FTotalTriple.rec_group_wf` (`Core/Loop`) proves all members of a recursive group together.
The supplied invocation type is a tagged union of the members' arguments and their logical
contract parameters; each invocation has its own precondition, postcondition and result type.
The measure maps invocations into any well-founded order. Its natural-number specialization,
`FTotalTriple.rec_group`, uses the same strict-decrease order as `loop_measure` and `loop_ghost`;
the latter is itself an instance of this rule. `FTTotalTriple.rec_group_wf` and `rec_group`
(`Thread/ThreadLoop`) retain the stronger thread-total contract, including locality and frame
safety, for every smaller invocation.

The step proves one unfolding of each actual generated member, using its `partial_fixpoint`
unfold equation. Its only recursive-call hypotheses are the callee's total contract at strictly
smaller measures. The induction is in the library once for the whole group. Logical parameters
may change at a recursive call without changing the program arguments: a memory-backed
contract quantifies the current stack depth `D`, and calls its callee's contract at the increased
depth after `enterFrame`.

After applying the group rule and introducing the current invocation and smaller-call
contract, one `fsym` walks the step. It recognizes the compiler's complete recursive group
through proof-carrying aliases and constructor-known dispatch. The full current contract must
determine the invocation, including logical data supplied only by its pre/postcondition; the
measure cannot supply missing data. Exactly one positional own-member equation is exposed.
Every later occurrence of any member, including an identical call or a sibling lacking a
contract, must use the ordinary contract selector and frame planner; the step of a registered loop
opens its own body (§Loops), which is no call. Complete explicit, local
or registered contracts have priority over a smaller-call contract. A failed decrease remains
its actual side goal; it does not permit another body unfolding.

An unknown initial conditional is still a refusal boundary. Constructor-decided condition
views do not authorize a branch search or entry after an ordinary caller prefix. Without a
recognized local smaller-call family, the existing bounded unfolding behavior is unchanged,
except two changes shared by every run: an `if` is rewritten in its condition only
(`ite_cond_congr`; its branches are normalized once the walk reaches them), and the arithmetic
simp set unfolds `frameBase` and `InvImage id WellFoundedRelation.rel`.
These engine rules do not complete the remaining concrete recursive clients or protocol/P03
integration; the `recursive-group-total` engine-ledger row remains open.

The rule preserves generated `enterFrame` and `leaveFrame` operations. Their existing rules
consume and restore the stack-depth token `sp t S D`, with the room requirement proved from
the caller's precondition. A decreasing argument does not establish stack room. Pure
`Result` recursion has no modeled frame operations; its native interpretation retains premise
STK-01 even when its lifted program has a total triple.

`addDown_total` in `Proofs/Pointers/Sep.lean` is a generated memory-backed instance. Its flat
invocation record holds the input, accumulator and logical stack depth; one `fsym` step uses
the callee's contract with the decreased input and increased depth. Per-item sum identities
supply the remaining overflow and result equalities. The contract preserves the exact owned
accumulator, current thread, original stack depth and explicit `unmetered` mode. Its room
condition includes all `n + 1` frames, and a budgeted start-memory witness supplies a real
32-byte reserve. Unmetered mode makes no cost claim. This is a proof of the current generated
`MemM` code, not an AIR/native certificate: `Certificate.fragment` still refuses recursive
memory functions, and P03/native stack and producer integration remain open.

## Kernel-run witnesses (`zig_run`)

A theorem that one concrete run completes (`…_completes`, a counterexample run) is computed by
the kernel (`decide +kernel`). The kernel does not unfold `Zig.loop` or a `partial_fixpoint`
group, so the proof first rewrites them by their defining equations. It does that with one simp
set, `zig_run` (`ZigLean/SimpAttr.lean`), and names no generated declaration:

```lean
  iterate 6 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel
```

* **Contents.** Every executable declaration of generated code: each function, each extracted
  loop body (`f.loop<id>`), each member of a recursive group (by its unsplit equation
  `f.eq_def`: its own equation lemmas split a `match` on a parameter into one lemma per case,
  which a computed argument never matches), each `--model` wrapper (`air2lean_model_<i>`) and
  `dispatch`. Also `Zig.loop` (tagged in `ZigLean/Simp.lean`) and the library models that hold a
  loop, each tagged where it is defined (`Zig.Os.Darwin.os_unfair_lock_lock`, `ZigLean/Os/UnfairLock.lean`), so that
  `ZigLean.Simp` imports no model. A new library model with a `Zig.loop` or a `partial_fixpoint`
  is tagged the same way, as is a `--model` implementation that holds one.
* **Emission rule.** The translator ends each declaration group with
  `attribute [zig_run] <the group's executable declarations>`, each model wrapper with
  `attribute [zig_run] air2lean_model_<i>` and `dispatch` with `attribute [zig_run] dispatch`
  (`runAttribute`, `Air2Lean/Emit.lean`). This is default generation, so every translation
  (every Zig version and target) tags its own declarations and one proof covers all of them.
* **Use.** A plain definition unfolds as far as the term goes within one pass. A loop or a
  recursive call unfolds one level per pass (`singlePass`), so `iterate n` needs `n` at least the
  run's deepest count of nested loop iterations and recursive calls. A pass that changes nothing
  fails, but the remaining `Zig.loop` of an unfinished loop always rewrites. `unfoldPartialApp`
  unfolds `dispatch`, which `Sched.run` takes unapplied. A hand-written client definition on the
  path (a test's `vt`, `client`) is unfolded by name first.
* **Long loops.** A loop of many iterations (a loop over 129 vector lanes) would need as many
  passes, each over a growing term. Add `Zig.loop_eq_unroll N` (`ZigLean/Loop.lean`) to the simp
  call: it rewrites each loop once to `Zig.loopUnroll N`, its first `N` iterations by
  structural recursion, which the kernel runs itself, so `iterate` needs only the nesting depth
  of the definitions and loops. A loop that runs past `N` iterations ends at `Zig.loop` again and
  the kernel check fails. Since a pass may then change nothing, each pass is a `try`:

  ```lean
    iterate 6 (try simp (config := { singlePass := true, unfoldPartialApp := true })
      only [Zig.loop_eq_unroll 300, zig_run])
    decide +kernel
  ```

  (`tests/roadmap/lang-long-tail/ChecksBoolCasts.lean`). A witness file holds only theorems: a
  model runner (`lean --run`) with a theorem in it stops at that theorem's failure, before the
  mismatch report a mutant run looks for.
* **Kernel-run witnesses only.** The rewrites unfold loops and recursive groups without end. Use
  the set only under `singlePass`. Never add its members to `zig_unfold` or another set, and never
  pass it to `fsym` or to a simp call without `singlePass`.

## Extending it

* A new command: a step rule `@[fsym] theorem … : FTotalTriple P c Q` in a library module, with
  its side conditions as hypotheses (blocks `p.block = some b`, providers `AddrOf`/`Reaches`,
  arithmetic). Prefer a postcondition that states a word result by a fact about `r.toNat`.
  A rule on a view of owned bytes (a region, a typed value: labels and facts over `bytesAt`) is
  the rule of owned bytes (`Mem/Ops`: `load_bytesAt`, `storeBytes_bytesAt`, …) through
  `FTotalTriple.up_view`/`up_view'`, not a proof of its own.
* A loop: its invariant, measure and exit post as `@[fsym_inv] def B.inv`/`B.meas`/`B.post` next
  to the body `B` (§Loops), not a lemma about the loop passed as `fsym [h]`; for a statement with
  an exact step count, its credit-mode invariant `B.credits.inv` and exit post `B.credits.post`
  too, not a hand-applied `loop_exact`.
* A new opaque assertion: `attribute [fsym_atom] myPred`; its pure facts (the block of the
  pointer it owns memory at, its alignment): `@[fsym_facts] theorem … : AtomFacts (myPred p …) φ`;
  facts that need the memory or two atoms: `@[fsym_facts] theorem … : MemFacts (X ⋆ Y) φ`.
* A provider for a new atom: `@[fsym_provider] theorem … : Reaches b k (myPred …)` (or `AddrOf`,
  `Live`, `Active`); one from the whole precondition: `@[fsym_provider] theorem … (hw : Within X P)
  … : Live b k P`. A new provider kind `K` needs `K.of_within`.
* A new range resource to plan (split, join): its range law tagged `@[fsym_plan]`, and
  `@[fsym_drop]` for its atoms that may be forgotten. A new counted resource: its sum law tagged
  `@[fsym_plan]`. Another kind of planning (lending, a
  different algebra) is an engine change in `Auto.lean` (the fsym lane), not a user extension.
* Normalization: `attribute [fsym_norm] …` for programs, `attribute [fsym_arith] …` for
  arithmetic. A simp lemma must match the child-normalized form of terms (`0#1`, not the literal
  `(0 : BitVec 1)`).
* A fact `K …` of a predicate of the module or the library (`ItemsOk` of a written buffer): a pure
  lemma, `@[fsym] theorem … : K …` (§How it works, "Pure lemmas"), never a closer after the walk.
* Closed library facts (`keepsPrefix`, fractions): `macro_rules | `(tactic| fsym_fact) => …`.
* Generated code computes constants at run time (`alignment - 1`): `+ - *` of two word literals
  are folded by proof-producing simprocs (`add_lit`, `sub_lit`, `mul_lit`), and so are the casts,
  bit counts and values of a word literal to a literal width that generated pure helpers compute
  (`mem_Alignment.fromByteUnits 8`: `Zig.ctz`, `Zig.intCast`, `Zig.val`; also `Zig.clz`,
  `Zig.popcount`, `Zig.trunc`): the value computed by the simproc, the equation decided on the
  literal (`litStep`; an `intCast` out of range becomes its `throw`; ledger #21a). `~~~` of a literal is
  not folded in programs (the kernel would check the folded program by a deep unfolding); the
  arithmetic solver reads literal high masks (`2 ^ w - 2 ^ j`) directly.

## Debugging and budget

**The step budget** (`stepBudget`, 400) bounds the engine's own loops, not the program: it counts the steps
that a path of the walk takes without making the program shorter (an inlining, a split on a variable, a
retry with more facts or views). A command that a rule runs and an `if` that is replaced by a branch start
it anew, so a long function needs no more of it than a short one, and there is no option to raise it. Paths
that join go on with the smallest budget left among them. A walk whose budget is used up stops with its goal
open, the message "out of fuel" and the reason `fuel_exhausted`. The size of a whole walk is bounded by
`maxHeartbeats`. The steps of a path run in a loop, so the native stack does not grow with the program's
length; a split and the `WP` backend's steps nest. Regressions:
`tests/roadmap/sep-auto/SepAuto/StepBudget.lean`.

### Machine-readable residual reports (P09-E1)

`set_option fsym.report true in fsym` emits one info message beginning with `fsym-report `,
followed by a JSON object. Reporting is opt-in and uses the ordinary executor; the regression
fixtures check exact proof-term and residual-goal parity when both runs have sufficient resources.
A reporting call suppresses the ordinary
human-readable stop messages.

Run `python3 -B scripts/fsym-summary.py LOG` on a captured Lean log to see the first
five residuals across all reports. Each entry shows the program, selected rule when
available, goal, and up to three failed plans with their missing atoms. Add `--context`
to inspect the target before the step, including the available precondition. Use `--limit 0`
for counts alone. With `set_option trace.fsym.prof true`, the summary also counts update
attempts and outright rejections in the emitted trace. Partial plans can leave goals.
Trace counts cover only messages retained by Lean. Use the build exit code for success.

Reporting currently formats origins during the walk. That work consumes heartbeats, including
inside speculative rule probes, so enabling it can change where a finite-budget probe stops.
There is no guarantee of identical outcomes under a finite resource limit. Moving rendering to
the final report is a follow-up. Two other opt-in attribution limits remain: a split that derives
a descendant of a temporary goal label can lose its origin, and an untagged fallback residual is
labelled `postcondition_not_proved` even when its precise cause is unknown. These diagnostic
follow-ups are recorded in [PR #416's takeover review](https://github.com/riventic/air2lean/pull/416#issuecomment-6270717508);
none supplies a proof or closes an obligation.

The schema is versioned by `schemaVersion` (currently `1`):

* `status`: `complete` when no goals remain, otherwise `stopped`.
* `residuals`: one entry per returned goal, in the same order. Each entry has a zero-based
  `index`, the `goal` (`head`, a fully qualified constant name or null, and `text`, Lean's
  pretty-printed target), and an `origin`.
* `origin.judgment`: the judgment at the program point, as a fully qualified constant name.
  `origin.source` is that point's target before the residual was generated, including its
  precondition, postcondition and logic arguments. `origin.program` and `origin.rule` use the
  same `{head, text}` form. `program` is null when fuel ran out before command inspection;
  `rule` is null when the stop has no selected rule (including a no-rule, panic or fuel stop).
* `origin.condition`: `program`, `reachability`, `postcondition`, `rule_premise`,
  `update_premise`, or `rule_continuation`. For a postcondition, the goal is its unproved
  conjunct or the remaining `EUpd`; for a rule premise, `goal.head` identifies its family
  (`Eq`, an ordering, a provider, an encoding obligation, a typeclass, and so on).
* `origin.reason`: `no_rule`, `fuel_exhausted`, `panic_not_refuted`,
  `postcondition_not_proved`, `side_condition_not_proved`, `indirect_targets_not_literal`,
  `match_without_discriminant`, `invariant_not_established` (a loop's registered invariant
  at its entry, condition `loop_entry`, §Loops), or `exit_post_not_inferred` (a registered
  loop's unknown exit post that its step's walk did not determine: the continuation, condition
  `rule_continuation`, and the step's returns into it, condition `postcondition`; §Inferred
  posts).
* `origin.plans` (P09-E3; present only when it is not empty, at a `no_rule` or
  `invariant_not_established` stop): the rules of the stopped step whose precondition had no plan
  in the state, in the order they were first tried (a retry that misses the same atoms adds no
  row). Each has its `rule` (`{head, text}`) and `missing`: the atoms of its precondition that no
  atom of the state provided (that plan's own, not those of a rule probed inside it), each with its `atom`
  (`{head, text}`, its unknowns shown as `?u0`, `?u1`, …) and its `unknowns` (`name` and `type`).
  This is the abduced anti-frame of the bi-abduction loop (`docs/invariant-synthesis.md`). A
  plan that failed only on a fact or a side condition misses no atom and is not listed.
* `posts` (P09-E2; top level, present only when it is not empty): the postconditions that the
  walk inferred (§Inferred posts), each with its `kind` (`return`: an unknown postcondition of
  the goal; `loop_exit`: the exit post of a registered loop without `B.post`), its `program`
  (the loop, for `loop_exit`; else null) and the `post` itself. An unknown that the walk did not
  determine, or one determined in a branch that backtracking abandoned, is not listed.

`plans` and `posts` are optional keys of schema version 1: a reader of the earlier keys ignores
them.

The JSON structure and discriminator strings are the API. The expression text follows Lean's
pretty printer and its local names; it is display text, not an expression serialization. The
index identifies a residual within one report, not across proof runs. Reports describe the
residuals of a normally returning walk; an elaboration error or a heartbeat/recursion limit
still raises the existing diagnostic.

Meta-level clients use `Zig.Auto.run g user extra` for the ordinary entry, including its
introductions, context preparation and per-run caches. `Zig.Auto.runReport g user extra`
uses that entry and returns `(goals, report)` without logging the report. The goals retain their
original labels and contexts. Both entries also accept the original `userCtx` and the classified
`chain`, `forward`, `runFwd` and `forwardEx` caller facts that `fsym [...]` supplies to its
per-run caches. Run-fact and existential-forward arguments retain the same classification
with reporting enabled.
Provenance tags participate in Lean's saved metavariable state,
so backtracking discards an abandoned candidate's attribution. `AutoReport.lean` owns the data,
collection and JSON rendering; it does no proof search.

Regression: `tests/roadmap/sep-auto/SepAuto/Report.lean` compares ordinary and reporting runs on
deliberately incomplete proofs (including their proof terms), checks the sequential and thread
logics and internal protocol-backend residuals (including post-dependent rule premises), and
checks rollback of speculative attribution. These incomplete backend exercises do not declare
program correctness theorems. `tests/roadmap/sep-auto/SepAuto/Infer.lean` checks `posts` and
`plans` (P09-E2, P09-E3), both in the typed result and in the JSON line.

`set_option trace.fsym true in fsym` traces the walk, rule and provider failures, carving and
joining, failed arithmetic and entailment errors; `trace.fsym.arith` prints each `omega` problem;
`trace.fsym.prof` prints heartbeats per arithmetic call, rule and entailment, and
`trace.fsym.total` the total of the run. A heartbeat or recursion limit hit while a rule or a
caller's update is tried is reported with the rule and the command (`reportLimit`) and ends the
run. Every proof must stay under the default heartbeat budget. Lessons:

* A failed definitional unification of two programs unfolds them: compare heads and arguments.
* `omega`'s cost is its case splits: state facts without truncated subtraction, and let
  `omegaFacts` turn determined split terms into atoms.
* Normalize each hypothesis once; never re-simplify the whole context per call.
* Never normalize the whole program per step (`lazyMethods`).
* Never elaborate a step's proof against the goal: `refine C.ex_sep _ …` checks the expected type
  `CTriple P prog Q`, whose `whnf` evaluates the program (6M heartbeats per step after a case
  split); `normPre` builds `lift_sep`/`ex_sep` from the goal's parts (`mkAppM`).
* A generated helper with heavy arithmetic (`alignForward` of masks modulo `2 ^ 64`) is inlined
  and its failing `omega` probes dominate (one problem can take 90k heartbeats; `omega` has no
  heartbeat checkpoints): prove a rule for the helper once and pass it as `fsym [rule]`.

## Limits and next steps

* The engine ledger ([engine-ledger.md](engine-ledger.md), data in `assurance/engine-ledger.json`) lists
  what `fsym` still lacks, row by row, with the workaround sites that stand in for each gap and their
  deletion plans. Code cites a row as `ledger #<id>`; new rows get slug ids, never the next number
  (the id rules are in engine-ledger.md). `scripts/engine-ledger.py check` (preflight) resolves every
  citation. When `fsym` cannot do something, add or cite the row in the same PR as the workaround.
* Backends: the full-state triples (`FTotalTriple`, `FTriple`, `FLogic`) and the concurrent
  `CTriple`; `@[fsym]` takes `FTotalTriple` conclusions (every backend) and `FTriple` conclusions
  (the partial ones). The legacy `TotalTriple` layer is deleted (L13).
* Whole-mapping steps (`mmap`, `munmap` of a whole mapping, `mremap` that may move) are native
  like the partial-mapping steps: they are the block steps `Holds.push` and `Holds.free`.
* Time: the `fsym` proofs are slower than the handwritten ones; the largest cost is `omega`
  (results are cached per run: a proof where its variables are in scope, a failure in the same
  context).
