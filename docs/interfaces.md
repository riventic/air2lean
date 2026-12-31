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
  "Zig.CAllocSpec", "premise": "EXT-05"}` opens the type of every function-pointer field of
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
  (`concFunctions`). The environment can also call back every function whose address the program
  takes, so each of them that has a step on shared state is concurrent too.
* **Fail closed.** `--proof-api` rejects a program with open interfaces (its generated lemmas do
  not carry `[Ext]` yet). `--air-certificate` proves a call of an
  open type for every `Ext` ([air-semantics.md](air-semantics.md#model-registries)) and leaves out, with the
  reason, a caller of one whose parameters or result it has no rule for.
  All four Zig versions take the same path: the entry names the struct, not the
  version's signatures.

## Proof side (`ZigLean/Sep/Iface/Dispatch.lean`)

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
  `tests/roadmap/interfaces/Interfaces/MixSpec.lean`, `Interfaces/PairSpec.lean` (a struct without
  padding from `create` to `destroy`),
  `tests/roadmap/interfaces/Interfaces/SentinelSpec.lean` (M04: a `[:0]u8` through
  `allocSentinel`, `realloc` and `free`), `Interfaces/WideSpec.lean` (the same for a `[:0]T`
  of a wider item type) and `Interfaces/KindsSpec.lean` (a non-zero sentinel, an optional pointer
  item, a float item, an over-aligned slice, and a sentinel copy), `Interfaces/KindsIntSpec.lean`
  (signed integers of 8 to 128 bits, `u128`, an `enum(u8)` and `bool` as items, `bool` in the
  encoding that the translation names, `--name-bool-enc`),
  `Interfaces/KindsPadExtSpec.lean` and `Interfaces/KindsPadLooseSpec.lean` (integers with
  padding bits, `u7`, `u24`, `i48`: one statement per padding encoding, the sentinel being the
  version's bytes of it; Zig 0.17.1 stores the padding extended, older versions leave it
  undefined, and both are checked against native runs),
  `Interfaces/ScalarsSpec.lean` (`f80`, a packed struct and a non-exhaustive enum),
  `Interfaces/GrowSpec.lean`
  (`realloc`, `remap` and the in-place `resize` of the sentinel slice itself, Zig 0.17.1; all
  four entries are the environment's there; `Interfaces/GrowNeg.lean` refutes the same statements
  over Zig 0.15.2 and 0.14.1, whose std passes a shorter memory than the grant) and `Interfaces/RawSpec.lean` (a client of
  `rawAlloc`, `rawResize`, `rawRemap`, `rawFree` and the in-place `resize`, whose premises are
  the contract's preconditions; `Interfaces/RawNeg.lean` refutes each statement
  without one of them). A refutation takes one allocator that meets the contract and answers every
  other call with `.illegal` (`CAllocSpec.strict`, `CAllocSpec.sink`,
  `ZigLean/Sep/Iface/AllocStrict.lean`), and runs the client on it from the program's start. The sentinel statements and
  the theorems of `append`, `resize` and the copy are
  generic (`ZigLean/Sep/Alloc/SentinelBuf.lean`: every item size, alignment and sentinel bytes);
  the copies of the generated code are instances that supply the
  walk of their code and the size of their encoding.
* **One contract form for every interface function: `FnSpec P Q g := ∀ a, CTriple (P a) (g a)
  (Q a)`.** An interface states only its pre- and postcondition as plain assertions over the
  call's arguments (logical variables quantified outside: `∀ x, FnSpec (P x) (Q x) g`); there
  is no per-interface judgment. `CAllocSpec` is the allocator's four entries as four `CTriple`s
  with `FAllocSpec`'s pre- and postconditions; the one-thread reading `FAllocSpec` at every depth
  is derived (`CAllocSpec.solo`).
* **A declared stack need** (`ZigLean/Sep/Core/Room.lean`,
  [sep-full-state.md](sep-full-state.md) §Stack room). Implementations push different stack
  blocks, so a contract has a field for each operation's need and states the operation with
  `room κ k` for every `k` that covers it, at every stack position `κ` (a budget or none). The
  implementation proves that its blocks fit, the client provides the room, and one proof of
  either serves both stack modes. `QueueImpl` and `SeqImpl` are stated so; an operation that
  pushes no block declares 0 and names no stack resource.
* **An allocator whose entries need a fact about the program** (`ZigLean/Sep/Iface/AllocHolding.lean`): the contract
  names no resource of the caller but the state and the fee, so the state holds the fact (`FAllocInv.holding`). An
  allocator with a loop holds the plain mode, since a step needs a credit or a program without a meter
  (`tests/roadmap/alloc-arena`, `no_spec_under_meter`).
* **A proved allocator behind the open interface** (`ZigLean/Sep/Alloc/AllocBridge.lean`). An
  allocator whose entries are concurrent functions (the page allocator) is a `CVTable` with a
  `CAllocSpec`. `CVTable.retarget` moves the entries to the client's spawn-target type and keeps
  every stop, and `CAllocSpec.env_retarget` discharges EXT-05 for an environment that runs them. An
  allocator whose entries are memory functions without a step on shared state (the fixed buffer) runs
  each of them in one step: its entries as thread triples (`FTTriple`, `FAllocSpec`'s pre- and
  postconditions; `fsym` proves them as it proves the sequential ones, each primitive local to
  the thread by its providers) give `CAllocSpec (CVTable.ofRaw vt)` (`CAllocSpec.ofRaw`), so an
  environment whose functions at `fns` run that code (`CVTable.env e fns = CVTable.ofRaw vt`)
  meets the contract a client assumes (`CAllocSpec.env_ofRaw`): EXT-05 discharged for that
  environment, for every allocator.
  `tests/roadmap/lists-fba` uses it to meet the premises of `append_spec`, `push_spec` and `freeAll_spec` with the
  translated `FixedBufferAllocator` at program start (their non-vacuity witnesses).
* **An allocator that the program defines** (`tests/roadmap/alloc-budget`, M01). It is proved like one
  of std's, from its translated entries. A wrapper over a child allocator takes the child as a
  variable: `CI : ChildAlloc` (its context, vtable, functions and invariant) with
  `CAllocSpec (CVTable.dispatch tables CI.fns) CI.cctx CI.toFAllocInv`, so one proof covers every
  child, also one of the environment. The steps:
  1. list the entries in `AllocTables` and show that the vtable selects them (`Selects`);
  2. generate the wrapper's memory and invariant (`scripts/invgen.py`,
     [invariant-synthesis.md](invariant-synthesis.md)). If it counts the bytes that are out, the
     invariant is an instance of `ZigLean/Sep/Inv/Tally.lean` (`tallyInv`), which has the count of each
     grant and their updates;
  3. prove each entry at an exact count (`tallyInvAt … (· = c)`), walked by `fsym` from the child's
     contract: this states the policy (what a success adds, that a refusal changes nothing, the
     limit);
  4. `CTriple.tally_any` turns the exact entries into `CAllocSpec`, and `CAllocSpec.dispatch` into the
     contract of calls through the vtable;
  5. a client is proved from `CAllocSpec` alone. A program closes it by proving its child and the
     creation of both states from its start memory. `ZigLean/Sep/Iface/StartGlobals.lean` gives what
     the globals hold there: a `const` vtable is known (`gblock_vtR`), and a buffer is a region with a
     share of its block (`gblock_region`).

  With termination the steps are the same over the entries with a deadline ([alloc-spec.md](alloc-spec.md),
  "The total contract"): the child's deadline `d` is a variable, an entry that calls its child once keeps
  it, and a client's deadline is the number of its calls times `d`.

  `Budget` there refuses a request above a byte limit, and one proof text holds for every supported
  Zig version. Its proof also shows that the whole fee, back
  after the client, means a count of zero (`tallyInv_whole`).
  An allocator with no child (`tests/roadmap/alloc-slots`: slots of one size, cut from a buffer that the
  program owns, with a free list threaded through the free ones) has entries without a step on shared
  state, so they are thread triples and `CAllocSpec.ofRaw` gives the contract. Its invariant is an
  instance of `ZigLean/Sep/Inv/SlotPool.lean` (`slotInv`), for every slot size, alignment, number of slots
  and pointer size, that `air2lean-invgen` writes (`AllocSlots/Inv.lean`); the exact entries start from the cut slots and the free list (`slotInvAt`), and
  `FTTotalTriple.slot_any` forgets them.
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
  (`ZigLean/Sep/Iface/MapIface.lean`), for every key type, value type and implementation:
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
* **Contracts are per slot.** The contract of a slot is a library contract. `ioSlotContracts`
  (`Air2Lean/StdModels.lean`) lists the slots that have one, with the contract's name:
  `random`, with the fill contract of `std.Random`'s `fillFn` (`randomFillPre`/`randomFillPost`,
  stated for every context type: `Option Ptr` here, for the `?*anyopaque` userdata), `now`, with
  the clock contract `clockReadPre`/`clockReadPost` (for every clock, some timestamp; only the
  implementation's own state changes, and nothing is said of the value; its form with order is
  below), `operate`, with the
  streaming write and read contracts `fileWritePre`/`fileWritePost` and
  `fileReadPre`/`fileReadPost`, `fileClose`, with `fileClosePre`/`fileClosePost`
  (`ZigLean/Sep/Iface/FileIface.lean`: partial progress, the enumerated errors, a handle that is
  open or closed; an operation of another kind has no contract, so a client that passes one has no
  proof; std's `Io.Threaded` meets `fileClose`'s on Linux, `fileClose_slot`,
  [env-boundaries.md](env-boundaries.md#translated-std-io)), and `futexWait`, `futexWaitUncancelable` and `futexWake`, with `IoFutexImpl` (next
  section). A call
  through any other slot fails closed at its call site with `no contract for std.Io.<slot>`,
  whether or not the slot's type is open, in the translation and in the diagnostics
  (`checkIoSlotCall`, `Air2Lean/Check.lean`). A slot's function that reaches a call site
  another way (passed to another function, copied to a local) is rejected by its type: an
  indirect call whose callee is read from no slot and whose function type is that of a slot
  without a contract (`ioUncontractedSlotTys`, `programIssues`). The rejection is conservative:
  a callback of the program with that type is rejected as well. A slot gets a contract by adding the library
  contract and its row there.
* **A clock with order.** `clockOrdPre`/`clockOrdPost` (`ZigLean/Sep/Iface/ClockIface.lean`) is the
  contract of `now` for a caller that compares or subtracts timestamps. The implementation's state
  `R lo` says that no later read of a monotone clock `k` is below `lo k`. A read of `k` gives at least
  `lo k` and raises it to at least that value. A clock that is not `mono` has no order, so no caller
  can use one. The contract is about a set `D` of clocks, because an implementation need not have a
  model of each. It implies the contract without order at the same clocks (`clockReadOn`, `clockReadIn`;
  `clockReadOn_of_ord`), which is `clockReadPre`'s when `D` is every clock. A function that reads an OS
  clock once meets it (`Os.clockOrd_of_read`), and so std's `Io.Threaded.now` does (`now_slot`,
  `tests/roadmap/io-clock`), also over a state that any number of threads hold at once
  (`Os.clockOrd_of_reads`, `Os.clocksShared`, `nowShared_slot`). A client whose threads read the clock with no
  lock is proved for every `Io` whose state can be copied and put together again (`laps_wp`).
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
  that meets the fill contract (`toyRandom_fill`) and the roll over it (`rollToy_spec`), and the
  same for a clock read (`clock_spec`, `toyNow_clock`, `clockToy_spec`) and for a file write
  followed by `close` (`offer_spec`, `haltedOperate_write`, `haltedClose`, `offerHalted_spec`), and for a file read
  (`operate_read_spec`, `haltedOperate_read`). This
  holds over the 0.16.0 and 0.17.1 translations. Its negatives: a call through `clockResolution`
  is rejected (`test_cli.py`). A client that knows another slot, or claims more than the contract
  gives, has no proof (`IoSlotNeg.lean`, `IoFileNeg.lean`). A clock that reads only one of the
  clocks meets no contract (`awakeOnly_no_clock`), nor does a `fileClose` that closes one file only
  (`closeOne_no_close`).
* **Transitional, per program.** `--io-model std` (the default) keeps the hand rows and is
  byte-identical to the translation before. The switch is per program, not per slot. The hand
  rows share state that a real `Io` keeps in its own (the hand `groupCancel` sets `Mem.cancels`,
  which the hand `futexWaitCancelable` reads; `Io.Threaded` keeps the cancellation in its
  `Thread` status), so a program that mixes hand slots with translated ones would model no
  real `Io`. Engine-ledger row `io-open-interface` holds the deletion plan of each hand row and
  of the flag, and the clients that still use them.

## The futex slots of `std.Io` (`ZigLean/Sep/Sync/IoFutex.lean`)

`std.Io`'s `futexWaitUncancelable`, `futexWait` (no timeout) and `futexWake` (Zig 0.16.0 and
0.17.1) call the implementation that the `Io` value carries. Their contract is `IoFutexImpl Tgt`,
in the form of the other concurrent contracts (`MutexImpl`, `EventImpl`, `CondImpl`): the three
functions with `Proto.WP` rules that mirror the OS rules of the same families.

* The lock's word (`FLock.Fits`, `Io.Mutex`): `waitLock_wp` (from `spin` back to `spin`, as
  `FLock.wp_osWait`) and `wakeLock_wp` (from `wake` to `out`, as `FLock.wp_osWake`).
* A word next to a lock (`Word.InRest`: `Io.Event`'s state, `Io.Condition`'s epoch):
  `waitWord_wp` (as `FLock.wp_wordOsWaitTo`: a mismatch, a wake or a spurious return) and
  `wakeWord_wp` (as `FLock.wp_wordOsWake`: at least `min c k` of the `k` waiters at the key, for a
  request `c ≥ 1` clamped to `maxInt(i32)`).
* Any protocol whose invariant survives the scheduler's futex bookkeeping (`Mem.SchedOnly`), the
  thread's own steps on its part and the kernel's compare of the word (`FutexCompare`):
  `waitSched_wp` and `waitCancelableSched_wp`.
* Optional, `IoFutexImpl.CancelWord`: the cancelable wait at a word next to a lock, as `waitWord_wp`
  with the exit `error.Canceled`. `Io.Condition`'s cancelable wait needs it. The hand model and
  `Io.Threaded` have it (`hand_cancelWord`, `ThreadedFutexCode.cancelWord`).
* Optional, `IoFutexImpl.TimedWord`: the same wait with any timeout (below, "The condition wait with a
  timeout"). The hand model and `Io.Threaded` have it (`osWaitTimed_waitAt`,
  `ThreadedFutexCode.timedWord`).

An implementation may take steps of its own on the calling thread's part and sleep with a block of its
own there, so a client's facts of a wait hold at every part of the thread. A wait's caller part is
`waitPre` (the implementation's stack), which every Plain part admits. A wake's is `wakePre` (the ticks
of a loop that repeats it), which every part with a positive unmetered fragment admits.

Cancelation is stated over the implementation's abstract `Pending t m`, not over the scheduler's
`Mem.cancels`: the cancelable wait returns `ok` or `error.Canceled`, the latter only after a state
of the protocol's invariant at which `Pending` held. The wait finds the thread's requests in state of
its own, so its caller shows that this state is as the wait needs it (`Ready`): a client over every
implementation has it as a hypothesis on `F`. Every wait may also return without a wake.

**`Io.Threaded` is an implementation** (`ThreadedFutexCode.impl`, `ZigLean/Sep/Std/ThreadedFutex.lean`):
its translated slots prove all six rules on Linux and macOS, for 0.16.0 and 0.17.1, down to the OS futex
(OSF-01, OSF-02). It is `Ready` for a thread that it did not start, whose `Thread.current` is `null`:
the main thread from the program's start (`SyscallCode.ready_main`) and a thread of `std.Thread` from
std's start code (`SyscallCode.ready_of_tlsEnter`). `tests/roadmap/io-threaded` has the instances and five
closed clients over `Io.Threaded`'s vtable, with no `Io` left open: `threadedCounter`, with std's
`Io.Mutex`, `threadedTwice` and `threadedHandoff`, whose `main` waits with the cancelable
`Io.Event.wait` and `Io.Condition.wait`, and `threadedTwiceTimed` and `threadedHandoffTimed`, whose
`main` waits with `Io.Event.waitTimeout` and, for 0.17.1, with `Io.Condition.waitTimeout`.

The wait with a timeout (`ThreadedFutexCode.timedWord`) is proved for every timeout with
`IoTimeout.OkFutex`: none, a duration, or a deadline on a clock of OSK-01 whose distance to every reading
is an `i96`. For the others the translated slot stops with an error (`overflow_run`, `cpu_run`). It reads
the clock for a deadline, so its caller holds the clock's state (`IoClockSlot.State`), and `main` has that
state in the start memory (`Mem.Has.sep_clock`). Of OSK-01 it uses only that a reading fits a `timespec`
(`Os.Env.ClockLt`), not that a clock does not go back.

Clients are proved once for every `F : IoFutexImpl Tgt`: the code structures `IoMutexCode`,
`IoEventCode` and `IoCondCode`, the rules `FLock.wp_waitOn`/`wp_wakeOn`, `FEvent.wp_wait`/`wp_wake`
and `FCond.wp_waitEp`/`wp_wakeEp`, and `Proofs/Models/Cancel`, which states the
cancelation client over any `F` that is ready for its task (`ReadyTask F`). Two negative
tests show that the contract does not give more: `Cancel.completed_not_provable` (a client that
ignores `error.Canceled`) and `Cancel.Spurious.spurious_not_provable` (a client that assumes no
spurious return) are refuted for some implementation.

**A client that `Io.Threaded` can serve carries two things in its protocol**: a resource `R` of any kind
in the part of the waiting thread, and the `threadlocal` instances that each thread's record lists.
`Proofs/Shared/EventRounds` (`TwiceCode`) and `Proofs/Shared/Handoff` (`CancelHandoffCode`) have both:
`main`'s part is `timed R`, and `Shape` gives the instances (`Shape.tls_main`), which a spawned thread
makes and frees (`ConcM.withTls`, with one rule for every lock, `FLock.Fits.wp_withTls`; in a protocol
that counts turns `wp_withTls_turns`). They name no implementation. For `Io.Threaded`, `R` is the cell of `Thread.current` (`idleCell`), and
`SyscallCode.ready_of_main` gives `Ready` at every state.

Today only the hand model meets the readiness hypothesis of `Proofs/Models/Cancel` (`ReadyTask`): its
protocols have threads without `threadlocal` instances
([ledger row `s6-futex-hand-rows`](engine-ledger.md#row-s6-futex-hand-rows), OPEN IN E3 (2)).

**Over a vtable** (`--io-model translated`, `ZigLean/Sep/Sync/IoSlots.lean`). std's wrappers read
the slot and call the function it holds. `F.Slots S fw fk` says that the functions `fw` and `fk` in
the slots `futexWaitUncancelable` and `futexWake` meet the contract `F`, and `F.CancelSlot S fc`
that the function in `futexWait` does when it is called with no timeout. `IoFutexImpl.TimedSlot`
says it for every timeout (below). The read of the slot needs the vtable: the
protocol's memory has the persistent knowledge of the slots (`Mem.Knows`, from a thread's part by
`FLock.Fits.knows`). In such a memory the wrappers run as the contract's functions
(`Slots.agreesAt`, `CancelSlot.wp_wait`), so every rule of the contract applies.
`IoMutexCode`, `IoEventCode` and `IoCondCode` take their wait and wake as data (`IoFutexOps`), so one
walk covers both readings of `Io`. `IoSemCode` and `IoRwLockCode` call no futex themselves and take
only the `Io` type. `tests/roadmap/io-open` proves it over std's own code (0.16.0 and 0.17.1):
`Io.Mutex` locks and unlocks for every such `Io` (`lock_spec`, `unlock_spec`), and the cancelable
wait has its rule (`park_spec`). A wake that wakes nobody (`lost_no_slots`) and a wait that returns
another error than `Canceled` (`wrong_error_no_slot`) meet no contract.

**The environment of a lock-family contract.** The code of an implementation may read memory that
no part of its caller owns, such as a vtable. `MutexImpl`, `CondImpl`, `EventImpl`, `SemImpl`,
`RwLockImpl` and `WaitGroupImpl` have a field for it: `env io` is persistent knowledge that may
depend on the `Io` value of the call. Each rule takes one premise more, that the client's protocol
gives it (`Proto.Gives`: in every state of the invariant the memory knows `env io`). An
implementation that reads no such memory has the environment `emp`, which every protocol gives.
`IoMutexCode.implOf` makes std's translated `Io.Mutex` a `MutexImpl` over every `Io`, with the
environment `F.Env slots`: the two futex slots of the `Io` value hold functions that meet `F`
(`ioMutex` of `tests/roadmap/io-open`). A memory without the vtable does not have it
(`empty_no_env`, `null_no_env`), and no `MutexImpl` with this code asks for nothing (`needs_env`).
`IoEventCode.implOf` and `IoCondCode.implOf` do the same for `Io.Event` and `Io.Condition`, and
`IoSemCode.impl` and `IoRwLockCode.impl` for `Io.Semaphore` and `Io.RwLock`, whose environment is that
of the primitives they call (`ioEvent`, `ioCond`, `ioSem`, `ioRwLock` of `tests/roadmap/io-open`).

**The cancelable condition wait** (`CondCancelImpl`, `ZigLean/Sep/Sync/Cond.lean`) is an extension
of `CondImpl`, so a condition without it keeps its contract. `waitCancelable` returns with the mutex
held and the waiter out of the condition: with `ok` as after `wait`, or with `error.Canceled` when a
request of the waiter was pending while it was registered. `IoCondCancelCode.implOf` proves it for
std's `Io.Condition.wait` of 0.17.1 (`waitTimeout(…, .none)` with `deregister`) over every `Io` whose
three futex slots meet the contract, `futexWait` with `CancelWord`
(`F.Env slots ⋆ F.CancelEnv cslot`). 0.16.0's cancelable wait loses wake-ups when a request is
pending, so it has the contract only over an implementation where none ever is
(`IoCondLateCancelCode.implOf`, `¬ F.Pending t m`), as `Io.Threaded` for a thread that it did not start.
The client is `CancelHandoffCode` (`Proofs/Shared/Handoff/CancelCode.lean`), with the instances `handoff`
of `tests/roadmap/cond-cancel` and `threadedHandoff` of `tests/roadmap/io-threaded`: the value is 7 and no
schedule gives an error, whether or not the receiver's wait is canceled. It holds for every wait that can
end with an error and gives `main` its part back: `waitCancel_ok` shows this for every `CondCancelImpl`,
and `waitTimeout_ok` for every `CondTimedImpl`.

**The condition wait with a timeout** (`CondTimedImpl`, `ZigLean/Sep/Sync/Cond.lean`) is an extension
of `CondCancelImpl`. `waitTimeout` returns with the mutex held and the waiter out of the condition, with
`ok`, `error.Canceled` or `error.Timeout`. `error.Timeout` says what the clock's contract says
(`Expired`), and not that nobody signaled: a signal that no other waiter needs goes with the waiter that
times out. The parts:

* `IoFutexImpl.TimedWord`: the slot `futexWait` with any timeout, at a word next to a lock. The slot's
  type has no timeout outcome, so an expiry is an early return, which may come at any time. The client
  owes the liveness argument only for a timeout that never expires. The structure has two parameters: `Ok`,
  the timeouts that the wait is for, and `C`, a state that it uses and gives back, although not the same
  (a clock read counts). By default every timeout is `Ok` and `C` is empty. The hand model's futex with
  the OS model's timed wait has it (`osWaitTimed_waitAt`), and so has `Io.Threaded`.
* `IoClockSlot` (`ZigLean/Sep/Std/IoTimeout.lean`): the slot `now` answers the clocks that
  `V : IoClocks` covers (`V.on`) with a value in the clock's range, and keeps the clock's state `R`,
  which its caller holds. So only the thread that has that state can wait with a timeout, unless the
  state is empty or shared knowledge. std's `Io.Threaded.now` is such a slot at the clocks of OSK-01
  (`threaded_state`, `tests/roadmap/io-clock`), and at no CPU clock (`cpu_no_slot`).
* `IoTimeout.Ok V` and `IoTimeout.Expired V`: `V` covers the timeout's clock and std's `i96` arithmetic
  with the timeout does not overflow on its range, and the clock returned values of the range at or past
  the deadline. Both stand in a client's statement. Without a range a timeout of 1 ns overflows
  (`clock_overflow`). Over `Io.Threaded` every duration up to 2^94 ns is `Ok` (`duration_ok`).

`IoCondTimedCode.implOf` proves it for std's `Io.Condition.waitTimeout` of 0.17.1 over every such `Io`.
The client is `CancelHandoffCode` too, with the instances `handoff` of `tests/roadmap/cond-timeout`, for
every such `Io`, and `threadedHandoffTimed` of `tests/roadmap/io-threaded`, on std's own `Io.Threaded`.
0.16.0's `Io.Condition` has no wait with a timeout. `ThreadCondTimedCode.implOf` proves it for std's
`Thread.Condition.timedWait` of 0.15.2 and 0.14.1, for a range of the timer's clock with `Os.ElapsedFits`,
which premise OSK-03 gives. There `Expired` is `True`, because the OS may end a timed wait at any time. `Thread.Condition` has
no cancelable wait; `CondImpl.uncanceled` gives it one in which no request is ever pending. The client
is `handoff` of `tests/roadmap/cond-timed`, an instance of `CancelHandoffCode` as well.

**A second use of an event or a wait group.** `EventImpl` has `reset` and `isSet`, and
`WaitGroupImpl` has `reset` and `isDone`. A reset starts a new round of the event
(`ZigLean/Sep/Sync/Event.lean`, **Rounds**). Its caller shows that no other thread may still access
the word and that the last write happened before it (`FEvent.MayReset`); a setter of the old round
may still be at its wake. The role `FEvent.rx` says who may reset. By default nobody may, so a
client that never resets keeps its proof. The client is `TwiceCode` (`Proofs/Shared/EventRounds`), with
the instances `twice` of `tests/roadmap/event-reuse` and `threadedTwice` of `tests/roadmap/io-threaded`,
each also with a timeout.

**The event wait with a timeout** (`EventTimedImpl`, `ZigLean/Sep/Sync/EventTimed.lean`) is an extension
of `EventImpl`. `waitTimeout` returns with the waiter out of the event: with `ok` as after `wait`, or
with `error.Canceled` or `error.Timeout`. Neither error says that the event is not set: a set can
come between the wait's last look and its return (`late_set_run`). The caller may wait again.

* `Ok to`: std's arithmetic with the timeout does not overflow on the clock's range.
* `Ends to`: the timeout can end the wait. Each instance states what its code does; std gives the futex a
  deadline for every timeout but `.none`. For `.none` the client owes the liveness argument. An
  instance where every wait ends is false (`alone_run` is a deadlock) and not provable
  (`TimedNeg.lean`, `every_wait_ends`).
* `Expired to`: what `error.Timeout` says. For 0.17.1 the clock returned a value at or past the
  deadline. For 0.16.0 it is `True`: that wait gives `error.Timeout` after **every** wake-up that
  finds the event not set, also with `.none` (`TimedRuns016.lean`, `spurious_run`). A client that takes
  it as "the deadline passed" is wrong there.

`IoEventTimedCode.implOf` proves it for std's `Io.Event.waitTimeout` of 0.17.1 (a loop to a deadline) and
0.16.0 (one futex wait), over every `Io` with the futex slots and the clock of the condition's wait
above. The client is `twiceTimed` of `tests/roadmap/event-reuse`, and `threadedTwiceTimed` of
`tests/roadmap/io-threaded` is that program on std's own `Io.Threaded`.

A client gives the environment from its start memory: its protocol keeps the program's globals in
its rest and knows the environment there. The library has the pieces
(`ZigLean/Sep/Sync/StructRest.lean`):

- `Backdrop E`: the memory of the globals with the knowledge `E`. A protocol whose rest is a
  struct (`StructLo.IoRest`, `StructLo.Rest`) has it for `StructLo.env`, and `IoRest.knows` and
  `Rest.knows` give the environment.
- `FClient.env`: the same for the clients of the lock products (two nested locks, `TwoLock`, and
  the reader/writer lock, `FRw.Base`). `TwoLock.Of.gives` and `FRw.Base.inv_env` give it.
- `StructSite`: where the client's struct is (the block after the globals) and its environment.
  The protocol and the walks are stated once at any site.
- `FOwned.start_globals`: the start of `main` from globals that hold the environment.

So the results of every client of the lock family hold from every start memory whose globals give
the environments of the implementations it calls. For implementations that ask for nothing this is
the empty memory. A vtable in a `const` global whose futex functions meet the contract gives the
environment of the translated `Io.Mutex` (`IoFutexSlots.known_of_global`, `IoFutexImpl.Slots.env`).
`mutexCounter` is instantiated with it (`IoMutexCounterCode`, for every `MutexImpl` and every type
of the `Io` value): `IoOpen/IoMutexCounter.lean` shows the value 4 and no error under every
schedule. The other clients still take the hand `Io` as the type of the `Io` value
(engine-ledger row `io-open-interface`).

In the default model each program's instance is `IoFutexImpl.hand` (`ZigLean/Sep/Sync/IoFutexHand.lean`): the hand model
of the `Io.futex*` rows (premise STD-05) proving the contract. It is transitional: the futex
slots of `Io.Threaded` translate for Linux and macOS, and once they prove `IoFutexImpl` the hand
instance, the rows and STD-05 are deleted (engine ledger row `s6-futex-hand-rows`, steps E2 and
E3).

## The list proofs over older Zig versions

The list proofs are one text (`Proofs/Lists`) over the retained 0.17.1 translation
`Proofs/Lists/Open.lean`, with case theorems over each version's own Open translation.
`Linked` and `Bounded` have case theorems over each version's own
Open translation (`Proofs/Lists/Open/V…/H_6c696e7578/Gen.lean`, 0.14.1 to 0.17.1):
the lists are the library's (`listSeg`) over a node that names the struct `Node` of its own
translation (`ptsFields`), and the definitions and theorems between
the `case instances` markers of `Linked.lean` and `Bounded.lean` are copied into one namespace per
case (`Lists.OpenContracts.V…/H_6c696e7578.Linked`, in `Proofs/Lists/LinkedCases.lean` and
`BoundedCases.lean`) by `scripts/gen-integrity.py write-instances` and required for every case by
`scripts/gen-integrity.py instances`. There `fsym` walks the case's own code from the invariants
generated from it (`Proofs/Lists/OpenInv/V…/H_6c696e7578.lean`). `AllocNode`, `Alloc` and
`Client` have case theorems in the same way over the translations of the cases
(`AllocNodeCases.lean`, `AllocCases.lean`, `ClientCases.lean`,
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

* `Linked`, `Bounded` (no allocator);
* `Alloc` (`push`, `freeAll`) and `Client`;
* `Append`, `Policy` (`append_spec`, M03's `appendEach_spec`);
* `Container` and `container-contracts/Clients.lean` (P04's `SeqImpl`, its two instances and two
  clients).

The case theorems cover Zig 0.17.1, 0.16.0, 0.15.2 and 0.14.1. Where a version's std names the same
code differently, the generator renames the public text through a fixed table (`STD_NAMES` in
`scripts/gen-integrity.py`: 0.14.1's `ArrayListAlignedUnmanaged` is `array_list.Aligned` since 0.15)
and Lean checks the renamed proof over that version's code.

The translated allocators themselves go down to `posix.mmap`
([allocator-model.md](allocator-model.md)); the proofs above take the
allocator as an open interface, which every version translates.

## Premise

EXT-05 (kind: environment): an implementation of an open interface that the environment supplies meets
the interface contract that the theorem assumes for it; the environment's functions are fixed
for the run (one `Ext`). Token: `Zig.extCall`.
