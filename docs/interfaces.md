# Interfaces: calls through a vtable the program does not define

A Zig interface is a value that carries function pointers: `std.mem.Allocator` (`ptr` and a
`*const VTable` of four entries), `std.Io`, `std.Random` (`ptr` and `fillFn`), the
`*std.Io.Writer`/`Reader` vtables, a user-defined vtable struct, or a bare callback
`*const fn (*anyopaque, …) …` (E02). A function that takes such a value as a parameter
(`push(a: Allocator, …)`, every std container) calls whatever implementation its caller passes.
This document is the one mechanism by which every such call is modelled and proved.

## The problem

The translator emits a call through a function pointer as a test of the pointer against every
address-taken function of the callee's type (the callable-address table, L11), in a fixed
order, and `throw .illegal` for any other pointer (`Air2Lean/Emit.lean`). That is exact for a
closed program, but a function whose interface value comes from its caller has no
implementation in its closure: every call is `.illegal`, so no theorem "for every allocator" can
be stated, let alone proved.

## Semantics: prove all variants

1. **A client is proved once, for every implementation.** Its theorem quantifies over the
   environment and the vtable: `∀ fns vtp ctx I, vtR vtp fns ⋆ … ⇒ spec`, assuming only the
   interface contract of the implementation that the call reaches (`CAllocSpec … ctx I` for
   `std.mem.Allocator`).
2. **An implementation in the closure runs its own translated code.** The emitted dispatch tests
   the closure's functions first, exactly as today. A call through a closure vtable selects its
   arm (`Table.Sel`), and the contract at that arm is a proof about the translated code
   (`FBA.fallocSpec`, `PageAlloc.fallocSpec`, the arena), never an assumption.
3. **An implementation outside the closure enters only through the contract.** The last arm of
   the dispatch, taken only for a pointer that is no function of the closure, calls the
   environment. A theorem about it has the contract as a hypothesis; a claim lists premise
   EXT-05.
4. **No contract, no call.** A function type that no registry entry declares open keeps the
   `throw .illegal` arm, byte for byte as before.

## Translator

* **One registry.** The model registry (`--model-registry`, [external-models.md](external-models.md))
  gets an optional `interfaces` array. An entry declares a set of function types open:
  `{"interface": "std.mem.Allocator", "struct": "mem.Allocator.VTable", "contract":
  "Zig.Full.CAllocSpec", "premise": "EXT-05"}` opens the type of every function-pointer field of
  the struct; `"function": "<fn type name>"` opens one function type (a bare callback). The
  contract is a Lean identifier for the report; the premise must be EXT-05. An entry that opens
  no indirect call of the program, a struct without function-pointer fields and a type opened
  twice are rejected.
* **The environment.** The generated module declares `class Ext` with one field per open
  function type, `call<i> : Zig.Ptr → <params> → Zig.ConcM Tgt <result>` (the function pointer
  first), and `Ext.closed`, whose every field throws `.illegal`. Every concurrent function and
  `dispatch` take `[Ext]`. Running the program with `Ext.closed` is today's closed semantics.
* **The open arm.** The dispatch of an open type ends in `Zig.extCall (Ext.call<i> f args)`
  instead of `throw .illegal`. `Zig.extCall` is the identity on `Zig.ConcM`: a marker for the
  proof rules and the premise token of EXT-05. An open call can run any code of the
  environment (sync operations included), so every function that reaches one is concurrent
  (`concFunctions`).
* **Fail closed.** `--proof-api` rejects a program with open interfaces (its generated lemmas do
  not carry `[Ext]` yet; `--air-certificate` already excludes every model registry). The
  `std` allocator model has no vtable calls, so an `std.mem.Allocator` entry there is unused and
  rejected. All four Zig versions take the same path: the entry names the struct, not the
  version's signatures.

## Proof side (`ZigLean/Sep/Full/Dispatch.lean`)

The proof side belongs to the full-state framework (on main since the arena landing,
[#279](https://github.com/riventic/air2lean/pull/279)).

* `callIndirect f arms d`: the generated chain with its last arm `d` (`throw .illegal` for a
  closed type, the environment's call `callC (extCall …)` for an open one). `fsym` folds either
  form (`callIndirect_fold_one`/`_ext`/`_cons`); one set of rules (`callIndirect_pos`/`_neg`/
  `_nil`) walks both.
* `Table.callOr t e f a` is the call through a table with the environment `e : EnvFn` (by
  function pointer); `Table.call` is the closed one (`EnvFn.closed`). `callOr_of_sel` (a closure
  pointer runs its arm, whatever the environment: `callOr_env_indep`) and `callOr_of_fresh` (a
  pointer no arm serves runs the environment) are the two readings, and
  `Table.contract_of_sel`/`contract_of_fresh` carry any contract `C` of the function that runs
  through them: the shared mechanism, which each interface instantiates.
* `std.mem.Allocator`: `AllocTables` carry an environment `env : AllocEnv` (one `EnvFn` per
  entry, closed by default), and `CVTable.dispatch t fns` is `callOr` per entry.
  `CVTable.dispatch_of_selects` (a vtable of the program is the implementation it selects) gives
  `CAllocSpec.dispatch`; `CVTable.dispatch_of_fresh` (a vtable none of whose entries is a
  function of the program is the environment's allocator `CVTable.env t.env fns`) gives
  `CAllocSpec.dispatch_env`. `CVTable.dispatch_closure_env`: the dispatch through a closure
  vtable does not depend on the environment, and `tests/roadmap/interfaces/Interfaces/ClosureCX.lean`
  has the counterexample to the unsound alternative: a design that used the environment's contract for
  a closure vtable would prove a double-issuing closure allocator correct.
* A client takes `CAllocSpec (CVTable.dispatch t fns) ctx I`: about the code that runs, so
  sound whichever arm it is; it is discharged by (2) or (3). A program without allocator
  functions takes `CAllocSpec (CVTable.env e fns) ctx I` (the same, by `dispatch_of_fresh`).
  The environment's entries are the generated `Ext.call<i>` for the entry types the program
  calls, and a parameter for the others (`Ext` has no field for a type the program never calls
  through an open pointer); a fixed `.illegal` there would make the assumption unsatisfiable,
  and the theorem vacuous. `Proofs/Lists/Alloc.lean` (`push`, `freeAll`),
  `tests/roadmap/interfaces/Interfaces/MixSpec.lean`,
  `tests/roadmap/interfaces/Interfaces/SentinelSpec.lean` (M04: a `[:0]u8` through
  `allocSentinel`, `realloc` and `free`), `Interfaces/WideSpec.lean` (the same for a `[:0]T`
  of a wider item type) and `Interfaces/KindsSpec.lean` (a non-zero sentinel, an optional pointer
  item, a float item, an over-aligned slice, and a sentinel copy), `Interfaces/KindsIntSpec.lean`
  (signed integers of 8 to 128 bits, `u128`, an `enum(u8)` and `bool` as items, `bool` in the
  encoding that the translation names, `--name-bool-enc`),
  `Interfaces/KindsPadExtSpec.lean` and `Interfaces/KindsPadLooseSpec.lean` (integers with
  padding bits, `u7`, `u24`, `i48`: one statement per padding encoding, the sentinel being the
  version's bytes of it; Zig 0.17.1 stores the padding extended, older versions leave it
  undefined, and both are checked against native runs) and
  `Interfaces/GrowSpec.lean`
  (`realloc`, `remap` and the in-place `resize` of the sentinel slice itself, Zig 0.17.1; all
  four entries are the environment's there) and `Interfaces/RawSpec.lean` (a client of
  `rawAlloc`, `rawResize`, `rawRemap`, `rawFree` and the in-place `resize`, whose premises are
  the contract's preconditions; `Interfaces/RawNeg.lean` checks that a call outside them has no
  proof). The sentinel statements and
  the theorems of `append`, `resize` and the copy are
  generic (`ZigLean/Sep/Full/SentinelBuf.lean`: every item size, alignment and sentinel bytes);
  the copies of the generated code are instances that supply the
  walk of their code and the size of their encoding.
* **One contract form for every interface function: `FnSpec P Q g := ∀ a, CTriple (P a) (g a)
  (Q a)`.** An interface states only its pre- and postcondition as plain assertions over the
  call's arguments (logical variables quantified outside: `∀ x, FnSpec (P x) (Q x) g`); there
  is no per-interface judgment. `CAllocSpec` is the allocator's four entries as four `CTriple`s
  with `FAllocSpec`'s pre- and postconditions; the one-thread reading `FAllocSpec` at every depth
  is derived (`CAllocSpec.solo`).
* **A proved allocator behind the open interface** (`ZigLean/Sep/Full/AllocBridge.lean`): a
  translated allocator's entries as thread triples (`FTTriple`, `FAllocSpec`'s pre- and
  postconditions; `fsym` proves them as it proves the sequential ones, each primitive local to
  the thread by its providers) give `CAllocSpec (CVTable.ofRaw vt)` (`CAllocSpec.ofRaw`), so an
  environment whose functions at `fns` run that code (`CVTable.env e fns = CVTable.ofRaw vt`)
  meets the contract a client assumes (`CAllocSpec.env_ofRaw`): EXT-05 discharged for that
  environment, for every allocator.
  `tests/roadmap/lists-fba` uses it to meet the premises of `append_spec`, `push_spec` and `freeAll_spec` with the
  translated `FixedBufferAllocator` at program start (their non-vacuity witnesses).
* Other interfaces use the same `Table`/`EnvFn`/`callOr` rules with their own `FnSpec`:
  `std.Random`'s `fillFn` is the second instance: `∀ A S K bs, FnSpec (randomFillPre ctx R A S K
  bs) (randomFillPost R A S K) fill` (with the generator's state `R`, it fills the slice with
  integer bytes and touches nothing else; `FnSpec.randomFill` is its `fsym` step), and
  `tests/roadmap/interfaces/Interfaces/RndSpec.lean` proves a die roll in 1..6 for every
  generator from it. E02's call sites take the same translator path (a `"function"` entry); its
  MemM `Contract.Holds.dispatch` is the closed reading (`dispatch []` is `.illegal`), and
  `Interfaces/CallbacksSpec.lean` is E02's `callbacks.zig` with its callback type opened:
  `evaluate` for every callback from the `FnSpec` (`visitPre`/`visitPost`) of the function the
  call runs.
* **An abstract data type behind an interface** (P04): a finite map that the caller passes as a
  context pointer and two function pointers. Its contract is stated once in the library
  (`ZigLean/Sep/Full/MapIface.lean`), for every key type, value type and implementation:
  `mapGetPre`/`mapGetPost` and `mapPutPre`/`mapPutPost` over the implementation's
  representation predicate `R : Ptr → (K → Option V) → FAssn`, a parameter, so a client proved
  from it sees `R` only as an opaque assertion; `FnSpec.mapGet`/`FnSpec.mapPut` are its call
  steps. `tests/roadmap/map-adt` has two implementations with different representations (a flag
  per key, a word of present bits), each meeting the contract by its translated code, and two
  clients (`swap`, `bump`) proved once and instantiated to both and to a map of the environment
  (EXT-05), over the translations of all four Zig versions.
* **A foreign function's arm** runs its registry model (`External.claim` of the footprint, then
  the model), whose evidence is a `MemM` contract (`External.Contract.Holds`).
  `FTriple.of_contract` reads that evidence as a sequential full-state triple, and
  `FTriple.claim`/`External.claim_run` is the access record. An interface contract (`FnSpec`, a
  `CTriple` in the calling thread) needs the arm as a thread triple, which needs the model to be
  local to the thread; EXT-02's evidence does not say so yet, so no interface proof uses a
  registry model's arm (open: extend EXT-02 so that a registered contract's `frame` bounds the
  model under concurrency, and derive `ThreadLocal` from it).

## std.Io

`std.Io` (Zig 0.16.0 and 0.17.1) is `{userdata: ?*anyopaque, vtable: *const VTable}` with about
110 slots, and it is an interface like `std.mem.Allocator` and `std.Random`. With
`--io-model translated` the translator treats it as one:

* **The struct, not a handle.** `Io`, `Io.Group` and `Io.Future(T)` are the std structs. The
  hand rows `Io.*` of `Air2Lean/StdModels.lean` (STD-05, STD-08, STD-09) are inactive, and
  std's wrappers (`Io.random`, …) are translated. A registry entry
  `{"interface": "std.Io", "struct": "Io.VTable", …}` opens the slot types that the program calls
  through (the environment's arm `Ext.call<i>`, premise EXT-05), and without one the call is
  closed (`.illegal` for every pointer that is no function of the program).
* **Contracts are per slot.** The contract of a slot is a library `FnSpec`. `ioSlotContracts`
  (`Air2Lean/StdModels.lean`) lists the slots that have one, with the contract's name:
  `random`, with the fill contract of `std.Random`'s `fillFn` (`randomFillPre`/`randomFillPost`,
  stated for every context type: `Option Ptr` here, for the `?*anyopaque` userdata). A call
  through any other slot fails closed at its call site with `no contract for std.Io.<slot>`,
  whether or not the slot's type is open, in the translation and in the diagnostics
  (`checkIoSlotCall`, `Air2Lean/Check.lean`). A slot's function that reaches a call site
  another way (passed to another function, copied to a local) is rejected by its type: an
  indirect call whose callee is read from no slot and whose function type is that of a slot
  without a contract (`ioUncontractedSlotTys`, `programIssues`). The rejection is conservative:
  a callback of the program with that type is rejected as well. A slot gets a contract by adding the library
  `FnSpec` and its row there. The futex slots will use `IoFutexImpl` (next section). Its
  operations take the `Io` value as an argument and no rule mentions it, so an instance over a
  vtable needs no change of its statements.
* **The vtable literal is cut at the boundary.** An implementation's vtable (`Io.Threaded.io(t)`,
  `Io.failing`, a vtable copied from it) holds a function in every slot. The functions in the
  slots without a contract are not exported (`io_vtable_cut`, `scripts/fixture-exports.py`, which
  reads the same table) and need no AIR (`ioCutFunctions`, `Air2Lean/Memory.lean`). The
  dispatch gives their addresses the `.illegal` arm, never the environment's: a call through a
  contracted slot that reaches one is `.illegal`. This is a conservative over-approximation:
  the real code would run that function.
* **Proofs.** A client takes the slot's contract of the function that the slot holds
  (`Table.callOr` with the program's functions of the slot's type and the environment), and
  `vtR (io.vtable.add off) [f]`: the one slot of the vtable that it reads. An implementation of
  the program meets the contract by its translated code (`Table.contract_of_sel`).
  `tests/roadmap/io-open` proves a die roll for every `Io` (`roll_spec`), a toy implementation
  that meets the fill contract (`toyRandom_fill`) and the roll over it (`rollToy_spec`). This
  holds over the 0.16.0 and 0.17.1 translations. Its negatives: a call through `now` is
  rejected (`test_cli.py`). A client that knows another slot, or claims more than the contract
  gives, has no proof (`IoSlotNeg.lean`).
* **Transitional, per program.** `--io-model std` (the default) keeps the hand rows and is
  byte-identical to the translation before. The switch is per program, not per slot. The hand
  rows share state that a real `Io` keeps in its own (the hand `groupCancel` sets `Mem.cancels`,
  which the hand `futexWaitCancelable` reads; `Io.Threaded` keeps the cancellation in its
  `Thread` status), so a program that mixes hand slots with translated ones would model no
  real `Io`. Engine-ledger row `io-open-interface` holds the deletion plan of each hand row and
  of the flag, and the clients that still use them.

## The futex slots of `std.Io` (`ZigLean/Sep/Full/IoFutex.lean`)

`std.Io`'s `futexWaitUncancelable`, `futexWait` (no timeout) and `futexWake` (Zig 0.16.0 and
0.17.1) call the implementation that the `Io` value carries. Their contract is `IoFutexImpl Tgt`,
in the form of the other concurrent contracts (`MutexImpl`, `EventImpl`, `CondImpl`): the three
functions with `Proto.WP` rules that mirror the OS rules of the same families.

* The lock's word (`FLock.Fits`, `Io.Mutex`): `waitLock_wp` (from `spin` back to `spin`, as
  `FLock.wp_osWait`) and `wakeLock_wp` (from `wake` to `out`, as `FLock.wp_osWake`).
* A word next to a lock (`Word.InRest`: `Io.Event`'s state, `Io.Condition`'s epoch):
  `waitWord_wp` (as `FLock.wp_wordOsWaitTo`: a mismatch, a wake or a spurious return) and
  `wakeWord_wp` (as `FLock.wp_wordOsWake`: at least `min c k` of the `k` waiters at the key).
* Any protocol whose invariant survives the scheduler's futex bookkeeping (`Mem.SchedOnly`) and
  the implementation's own steps (`Admin`): `waitSched_wp` and `waitCancelableSched_wp`.

Cancelation is stated over the implementation's abstract `Pending t m`, not over the scheduler's
`Mem.cancels`: the cancelable wait returns `ok` or `error.Canceled`, the latter only after a state
of the protocol's invariant at which `Pending` held, so `Io.Threaded` can prove it from its own
cancel state (`Thread.status`). Every wait may also return without a wake. A wait's caller part is
`waitPre` (the implementation's stack), which every Plain part admits.

Clients are proved once for every `F : IoFutexImpl Tgt`: `IoMutexCode`, `IoEventCode` and
`IoCondCode` take `F` as a parameter, as do the rules `FLock.wp_waitOn`/`wp_wakeOn`,
`FEvent.wp_wait`/`wp_wake` and `FCond.wp_waitEp`/`wp_wakeEp`, and `Proofs/Cancel` states the
cancelation client over any `F` (with the client's admission premise `AdminKeeps F`). Two negative
tests show that the contract does not give more: `Cancel.completed_not_provable` (a client that
ignores `error.Canceled`) and `Cancel.Spurious.spurious_not_provable` (a client that assumes no
spurious return) are refuted for some implementation.

Each program's instance is `IoFutexImpl.hand` (`ZigLean/Sep/Full/IoFutexHand.lean`): the hand model
of the `Io.futex*` rows (premise STD-05) proving the contract. It is transitional: the translated
`Io.Threaded` does not reach Lean yet (translator gap: the opaque macOS `pthread_t`; and the futex
slots have no `ioSlotContracts` row), and once its futex slots prove `IoFutexImpl` the hand
instance, the rows and STD-05 are deleted (engine ledger row `s6-futex-hand-rows`, steps E2 and
E3).

## The list proofs over older Zig versions

The list proofs are one text (`Proofs/Lists`) over the retained 0.17.1 translation
`Proofs/Lists/Open.lean`, with case theorems over each version's own Open translation.
`Linked` and `Bounded` have case theorems over each version's own
Open translation (`Proofs/Lists/Open/V…/H_6c696e7578/Gen.lean`, 0.14.1 to 0.17.1):
the nodes and lists are translation-free (`Proofs/Lists/Nodes.lean`), and the theorems between
the `case instances` markers of `Linked.lean` and `Bounded.lean` are copied into one namespace per
case (`Lists.OpenContracts.V…/H_6c696e7578.Linked`, in `Proofs/Lists/LinkedCases.lean` and
`BoundedCases.lean`) by `scripts/gen-integrity.py write-instances` and required for every case by
`scripts/gen-integrity.py instances`. There `fsym` walks the case's own code from the invariants
generated from it (`Proofs/Lists/OpenInv/V…/H_6c696e7578.lean`). `AllocNode`, `Alloc` and
`Client` have case theorems in the same way over the translations of the cases that claim the
allocator proofs, 0.15.2 to 0.17.1 (`AllocNodeCases.lean`, `AllocCases.lean`, `ClientCases.lean`,
namespaces `Lists.OpenContracts.V…/H_6c696e7578.Alloc` and `.Client`): their translation-free
parts, with the lemmas that turn the walks of `destroy`, `push` and `freeAll` into their contracts,
are stated once for every program (`Proofs/Lists/Grants.lean`), the client once over any `push`,
`freeAll` and `reverse` (`Proofs/Lists/ClientGeneric.lean`), and each case's `freeAll` loop is
walked from the invariant generated with that case's own `destroy_fields`
(`Proofs/Lists/AllocInv/V…/H_6c696e7578.lean`, scripts/invgen.py `OPEN_CASES`). `Append` and
`Policy` are proved once over the code structure `ArrayListCode` (`Proofs/Lists/AppendCode.lean`)
with one instance per case (`AppendCases.lean`, `PolicyCases.lean`), and `Container` has the
instances of the sequence interface `SeqImpl` (`Proofs/Lists/ContainerGeneric.lean`, for every
translation) per case (`ContainerCases.lean`); the two clients of
`tests/roadmap/container-contracts/Clients.lean` are proved once over every `SeqImpl` and
instantiated to the public instances and to every case's. `tests/roadmap/interfaces/check.sh`
builds them all:

| Zig | `Linked`, `Bounded` (no allocator) | `Alloc` (`push`, `freeAll`) | `Append`, `Policy` (`append_spec`, M03's `appendEach_spec`) | `Container` and `container-contracts/Clients.lean` (P04's `SeqImpl`, its two instances and two clients) |
|---|---|---|---|---|
| 0.17.1, 0.16.0, 0.15.2 | case theorems | case theorems | case theorems | case theorems |
| 0.14.1 | case theorems | not claimed | not claimed | not claimed (needs `Append`) |

Zig 0.14.1 is not claimed for the allocator proofs, for two reasons found by building them
(Lean 4.34.0, the public text over the 0.14.1 translation):

* **`Append` and `Policy` name functions that 0.14.1 does not have.** 0.14.1's std calls the list
  type `ArrayListAlignedUnmanaged`; 0.15 renamed it to `array_list.Aligned`. The translation's
  functions are `array_list_ArrayListAlignedUnmanaged_u32_null_append` and so on, and the proof
  text names `array_list_Aligned_u32_null_append`. One text cannot name both, so these proofs
  over 0.14.1 would be a second text. `check.sh` pins the two names.
* **`Alloc` passes Lean's default recursion depth in three theorems** (`create_spec`,
  `push_grant`, `push_spec`: "maximum recursion depth has been reached" at their `fsym` walks).
  0.14.1's `mem.Allocator.allocBytesWithAlignment` computes the alignment argument of the vtable
  call at run time (`Zig.callRC (mem_Alignment_fromByteUnits (8 : BitVec 64))`: a power-of-two
  check, an assertion, `@ctz` and an enum conversion), where 0.15.2 and later pass the constant
  `mem_Alignment.«8»`. The walk has to evaluate that call. With `-DmaxRecDepth=8192` the unchanged
  file elaborates over the 0.14.1 translation, so this is a budget, not a missing rule: the
  theorems of the free path, whose code has the same call in every version, already carry
  `set_option maxRecDepth 20000`. Giving the three theorems that option would make `Alloc` build
  over 0.14.1; it is not done here because `Append` and `Policy` stay out of reach for the first
  reason.

The translated allocators themselves (`--allocator-model translated` down to `posix.mmap`) need
Zig 0.16.0 or 0.17.1 ([allocator-model.md](allocator-model.md)); the proofs above take the
allocator as an open interface, which every version translates.

## Premise

EXT-05 (trusted): an implementation of an open interface that the environment supplies meets
the interface contract that the theorem assumes for it; the environment's functions are fixed
for the run (one `Ext`). Token: `Zig.extCall`.
