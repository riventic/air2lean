# Address placement (MM-1, MM-2, MM-4, MM-8)

A Zig program can observe addresses: `@intFromPtr`, pointer order (`<`, `<=`), pointer
equality, `@ptrFromInt`, and the alignment checks of `@alignCast`, `@ptrFromInt` and every
load and store. Natively, the addresses are the linker's, the stack frame's and the allocator's.
The model does not know them, so it must not fix them. Premise: [SEM-07](premises.md#sem-07).

## The placement oracle

`Zig.Placement` (`ZigLean/Mem/Basic.lean`) is an environment parameter of `Mem`
(`Mem.place`): `propose : BlockId → Option Nat`, the address of each block. Every block
kind uses it: globals at program start (`Mem.ofGlobals σ`), stack blocks at function entry,
heap and allocator blocks at `alloc`. The model takes a proposal only if it is what Zig
guarantees for an object (`Mem.placeOk`):

* not 0;
* a multiple of the block's declared alignment;
* the block ends at or below the end of the user address space, `Placement.addrLimit` (at most
  2^63 for every placement, 2^47 by default; O-H);
* disjoint from every live block (`Mem.addrFree`). Blocks may be adjacent, in any order, and
  may reuse a dead block's address. A zero-size block constrains nothing.

A read-only global at program start may also lie on other read-only globals, where the bytes of both may
agree (`Mem.sharedPlace?`): §Constants.

Otherwise the block goes to `alignUp Mem.top align`, past every block with a 1-byte gap, if it
ends inside the address space there (`Mem.roomFor`). An allocation without room fails as for an
exhausted address space: `rawAlloc` returns null, `mmap`/`mremap` fail with `ENOMEM`, and
`alloc` (stack locals, thread-local instances, runtime cells) throws `.stackOverflow`, the stack
exhaustion outcome of premise STK-01. So no block of any kind ends above `addrLimit`, and the
full-state invariant `Mem.FSeq` keeps every live block below 2^63 (`Mem.LiveBounded`). A global
at program start without a placed address and without room after `Mem.top` goes to the first
fit from 4096 (`Mem.globalPlace`): the memory at program start keeps every global below 2^63
under every placement if the globals fit (`Mem.ofGlobals_liveBounded`, `Mem.GlobalsFit`; the
translator rejects larger programs with `GLOBALS_TOO_LARGE`). The
placement that proposes nothing, `Placement.fresh`, gives the old fixed layout (first block at
4096): it is what the differential harness, `#eval` and runtime fixtures run with.

Because a run is deterministic given the placement and the oracle is an arbitrary function of
the block id, quantifying over it covers every address assignment that a native build can
produce, as long as the block's declared alignment is right:

* stack block: the alignment of the `alloc`'s pointer type (`align(N)` or the ABI alignment);
* global: the ABI alignment of its type, capped by the largest alignment of a pointer constant
  into it at an offset that alignment divides (each is a true lower bound). The export does not
  record a global's own `align(N)`, but `&g` of an under-aligned global has the under-aligned
  pointer type;
* heap and allocator block: the requested alignment.

## What a statement can and cannot say

The generated `mem0` takes the placement: `def mem0 (σ : Zig.Placement) : Zig.Mem`. A theorem
about a program run from `mem0 σ` holds for every `σ`; nothing about `σ` is assumed. The only
address facts available are the ones above:

| Lemma | Fact |
| --- | --- |
| `Mem.newAddr_mod`, `Mem.ofGlobals_addr_mod` | a new block or a global is aligned |
| `Mem.newAddr_clear`, `alloc_run` | a new block is clear of every live block (`≤`, no gap) |
| `Mem.ofGlobals_block`, `Mem.ofGlobals_getElem?` | block `k` at program start is global `k` |
| `BlkAt.alloc`, `BlkAt.afterAlloc` | a stack block is live, of its size, aligned, and stays so across later allocations |

`Mem.Seq` (the invariant the `*_run` lemmas take) is only the single-thread condition: there is no
address invariant (`Mem.AddrBelow` and `Mem.nextAddr` are gone), so no rule exports an order
between blocks (MM-8). In-place growth (of a page mapping, `Mem.mappingRoom`) needs only that the grown range is clear
of the other live blocks.

Two live blocks have no address in common only if one of them is not a read-only global
(`Mem.LiveDisjoint.addr_ne`, `Mem.keyAt_ne`, `Holds.apart`; in `fsym` the provider `OneMutable`).

A result that depends on addresses is therefore not provable as a constant:
`tests/roadmap/architecture-audit/memory-model/Theorems.lean` checks in the kernel that
`addrOfLocal = 4096`, `crossDistance = 9` and "`overAlign` never panics" each fail under some
placement (`addrOfLocal_not_4096`, `crossDistance_not_9`, `overAlign_may_panic`). A kernel
computation of a concrete run (`decide +kernel`) needs a concrete placement; such results are
stated as possibilities (`∃ σ, …`, witnessed by `Placement.fresh`).

## Pointer equality

`==` and `!=` on pointers of every kind compare addresses (`Zig.ptrEqAddr`; `Zig.optPtrEqAddr`
for `?*T`), as LLVM's `icmp` does, and so does a `switch` on a pointer
([architecture-audit/pointer-switch.md](architecture-audit/pointer-switch.md)). Two pointers with different provenance at the same address
are equal (`Proofs/Pointers/Proofs.lean`, `same_address`). Block identity is used only for
liveness and provenance: an access, `free` and `@ptrFromInt`'s provenance recovery
([address-reuse.md](address-reuse.md)).

## Constants

Zig does not say whether two constants are one object, and its builds differ: the self-hosted backends write one
object per Zig type and value, LLVM and the linker merge constants of equal bytes, also one with the tail of another,
and functions of equal code. So a theorem must claim neither that the addresses of two constants are equal nor that they
differ ([the note](architecture-audit/2027-01-01-constant-addresses.md) has the native results):

* **One block** claims equality. Only one value of one Zig type has one, in the generated `mem0` and in the
  interpreter by the same key (`Func.constKey?`, `Air2Lean/Program.lean`). Where the AIR does not say whether two types
  of two functions are one (`u64` and `usize`, `Func.zigTyKey`) there are two blocks. A constant without bytes shares
  none: its address is a number made from its pointer type's alignment.
* **Two blocks** claim nothing: at program start the placement may put a read-only global on others if the bits that are
  known in both are equal (`Block.admitsConst`). An undefined byte, and a byte of a pointer or of an error's code, may be
  any. No step changes, ends or moves a read-only global, so the bytes agree during the whole run, and a later
  block is clear of it (`Mem.addrFree`).

`@ptrFromInt` of an address that two constants cover takes the rule of two covering blocks
([address-reuse.md](address-reuse.md)). Two read-only words at one address have one futex key, as natively.
`tests/roadmap/constant-addresses` runs each case under three placements.

## Limits

* Out-of-allocation pointer arithmetic (MM-3) is still accepted; LLVM treats it as poison.
* The stack is unbounded (MM-5).
* The fallback address (`alignUp Mem.top align`) does not reuse addresses: a program whose
  allocations add up to the address space finds no room even if most blocks are dead (a placement
  that reuses addresses has room). Only the globals at program start take the first fit.
* `Mem.top` scans every block, so allocation under `Placement.fresh` is linear in the number of
  blocks so far (runtime cost only).
* A zero-size object may overlap another block in a native layout; the model's `addrFree`
  does not separate them, so `@ptrFromInt` of such an address can be ambiguous (`.unspecified`
  under `.strict` provenance).
