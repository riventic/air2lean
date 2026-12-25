# Scheduling points of the steps on shared state

Class: soundness (outcomes missing from the model). Fixed for concurrent functions in
`ZigLean/Conc/Basic.lean` (`ConcM.shared`), `ZigLean/Conc/Call.lean` (`callSharedC`) and
`Air2Lean/Emit.lean`, and for the functions they call in `Air2Lean/Memory.lean` (`concFunctions`).

This is the second finding of the
[audit of the cancelation operations](2026-12-24-cancel-scheduling-points.md). A thread of the model
takes turns only at stops (`ConcM.sync`). A `MemM` step runs in the turn of the operation before it.
For a plain load or store that is right: if another thread's step does not commute with it, the two
race, and the race check throws `.illegal` in either order. An allocation, a mapping, a device event
and a signal also depend on state that other threads change, but no race check covers them.

## The finding

A worker sets a flag `x` and then allocates. `main` frees `q` only after it has seen `x`. Natively the
free can come before the allocation, and the new block can get the address of `q`. In the model the
store and the allocation were one turn, so `q` was live at the allocation in every schedule and for
every placement.

`tests/roadmap/address-reuse/Schedules.lean` runs each client under every schedule and compares the
exact set of results. "Before" is the same client without the stop.

| Client | Question | Operation | Before | Now |
|---|---|---|---|---|
| `reuse` | 1: the new block has the address of `q` | `rawAlloc`, `malloc`, `mmap` | 0 | 0, 1 |
| `attempts` | one attempt fails: 1 `main`'s, 2 the worker's | `rawAlloc`, `malloc`, `mmap` | 0, 2 | 0, 1, 2 |
| `budget` | room for one block: 1 no room, 2 the worker's free came first | `rawFree`, `free`, `munmap` | 0, 2 | 0, 1, 2 |
| `growAfterUnmap` | 1: an `mremap` in place has the room that `main` unmapped | `mremap` | 0 | 0, 1 |
| `sizeOfFreed` | `malloc_size` of a block that `main` frees | `malloc_size` | 8 | 8, `.illegal` |
| `events` | 1: `main`'s device event came first | `vload`, `vstore`, `vasm` | 0 | 0, 1 |
| `signalJoined` | 1: the signalled thread was already joined by `main` | `pthread_kill` | 0 | 0, 1 |

In the rows with a result 0 for "`main` did not see `x`", 0 is in both sets for that reason too.
`sizeOfFreed` is a use after free that the model accepted.

**Native witness.** `tests/roadmap/address-reuse/native.zig`, the client `reuse`, 50000 rounds,
`-OReleaseFast -lc`, stock Zig 0.17.1, aarch64-macos, 2026-12-24, three runs. Only rounds in which
`main` saw the flag count.

| Operation | Same address (excluded by the old model) | Other address |
|---|---|---|
| `mmap` | 17954, 18731, 14960 | 28286, 28369, 31122 |
| `malloc` | 100, 110, 100 | 47541, 47964, 48286 |

The counts depend on timing.

## The fix

One mechanism. `ConcM.shared x` is a stop and then the `MemM` step `x`. The translator emits
`callSharedC` for each such step in a concurrent function, and `callM` in a sequential one, where no
other thread runs. The rows of the OS model stay effects in `MemM`: they say what the call does, and
`ConcM.shared` says when. The stop is `SyncOp.yield`, so it only adds schedules: the scheduler may
always pick the same thread again.

The hand-written allocator model (`ZigLean/Mem/Alloc.lean`) gets no new code: only the calls of it are
lifted. It goes away with the plan in [allocator-model.md](../allocator-model.md).

## Every operation

The scope is every `MemM` step and every `ConcM` primitive whose result or effect depends on state
that other threads change. "Stop" says where the scheduling point is. **First**, **own** and **raced**
have the meaning of the first audit.

| Operation | Shared state | Stop | Verdict |
|---|---|---|---|
| `Zig.Allocator` calls (`create`, `alloc`, `dupe`, `realloc`, …): `rawAlloc` | live blocks (address), attempts, budget | **was missing** | fixed, `callSharedC` |
| `Zig.Allocator` calls (`destroy`, `free`): `rawFree`, `poisonFree` | the budget; the address is free for reuse | **was missing** | fixed: a free commutes with an allocation up to the choice of placement and failure oracle, but not under a fixed budget |
| `Os.mmap` | live blocks, stack reserves, attempts, budget | **was missing** | fixed |
| `Os.munmap` | the same as a free | **was missing** | fixed |
| `Os.mremap` | room after the mapping, attempts, budget | **was missing** | fixed |
| `Os.Darwin.malloc`, `free` | as `rawAlloc`, `rawFree` | **was missing** | fixed for the callers in the tests; the translator does not emit these rows, and must emit them through `sharedMName` |
| `Os.Darwin.malloc_size` | whether the block is live; no access is recorded | **was missing** | as above |
| `vload`, `vstore`, `vasm`, `vasmEffect`, volatile item loads | the device's trace, which its answers depend on | **was missing** | fixed |
| `Os.Linux.tgkill`, `Os.Darwin.pthread_kill` | whether the target is alive, its pending interrupt | **was missing** | fixed for the callers in the tests; the translator does not emit these rows |
| `Os.Darwin.pthread_threadid_np` of another thread | whether it is alive | **was missing** | as above |
| `pthread_detach`, `detachC` | the caller's handle: own; `threadAlive` is the same before and after | none | good |
| `Darwin.__error` | the thread's own cell | none | good |
| `clock_gettime` and the other clock reads | the number of reads | `.yield`, first | good |
| Futex rows, `osUnfair*`, `takeInterrupt` | the queue; the thread's own interrupt | `pickC` or `.yield`, first | good |
| `clone`, `SyncOp.spawn`: thread record, stack reserve (`Mem.withStack`) | thread table, live blocks | is a stop | good |
| `clone`: `stackBelow`, `giveStack` | the stack block: raced (a write is recorded); then first after the spawn | the spawn's | good |
| `cloneExit`, the store and wake of `CHILD_CLEARTID` | the word, the queue | `pickC`, first | good |
| `Future.slotAlloc` in `asyncWithPolicyC` | as `rawAlloc` | `asyncChoice`, first | good |
| Free of the future's slot after a failed spawn; `Future.take` | as `rawFree` | the spawn's, the join's, first | good |
| `tlsEnter`, `tlsExit`, `allocStack`, frame entry and exit | live blocks | none | good: see below |
| `ptrAddr`, `ptrEqAddr`, `keyAt` | the address of a block | none | good: it never changes, also after a free |
| `ptrFromAddr` | which block has the address | none | good: an earlier step finds the old block or none, and an access through that is `.illegal` |
| `ptrProject`, `inBounds` | whether the block is live | none | good: no native effect; the block can only die, so the early check is one of the native orders and the access has its own check |
| `arbitraryWord`, `returnAddress`, `undefPtr`, `envWord` | the counter of the oracle | none | good: any value is possible, and a statement holds for every oracle |
| Tick counters (`tick`) | a sum | none | good: additions commute |
| Registry models (EXT-04), `effects: tracked` and `effects: preserves` | their claimed footprint: raced; `Mem.host`: no claim covers it | **was missing** | fixed, `callSharedC`: see "A call of a registry model" |
| `extCall` | the environment's state | its own stops | good: its contract holds for every environment |
| Plain loads, stores, `memcpy`, `memset` | bytes: raced | none | good |

**Stack blocks.** A new frame, the thread-local block and their exit do take or give an address, and
an allocation of another thread can depend on it. With a stack budget they lie in the thread's reserve,
which it owns from its spawn (a stop), so no other step sees them. Without a budget the block goes where
the placement says. Another thread's allocation has its own stop now, so it can run between any two
turns. The block itself can only get an address that is free at its thread's turn, which starts at a
stop. What stays out is the run in which another thread frees between that stop and the frame's entry
and the frame takes the freed address. An `alloca` is never at the address of a freed heap block or
mapping natively, because the reserve is not unmapped while its thread runs (premise STK-02).

## A function without a sync op

A function was concurrent only if it had a sync op of its own or called a function with one. A
function that only frees, such as `heap.PageAllocator.free`, was a `MemM` function. A concurrent
caller ran it in the turn of its operation before, and a spawned one ran as a whole in one turn. So
the schedules of the table were still missing for these calls.

`tests/roadmap/address-reuse/release.zig` is four such programs in Zig, translated and run under
every schedule (`AddressReuse/Outcomes.lean`). There is room for one page (two for `both`), and
`main` maps a page once it has seen the worker's flag: 1 means no room, so it came before the
worker's `munmap`.

| Client | The worker's free | Before | Now |
|---|---|---|---|
| `release_direct` | a call of a function that only unmaps | 0, 2 | 0, 1, 2 |
| `release_indirect` | the same function through a function pointer | 0, 2 | 0, 1, 2 |
| `release_allocator` | `std.heap.page_allocator` through its vtable | 0, 2 | 0, 1, 2 |
| `release_both` | the spawn target itself unmaps twice and has no sync op | 0, 2, 3 | 0, 1, 2, 3 |

**The rule** (`concFunctions`). The concurrent functions are the least set with every function that
has a sync op, every function with a step on shared state that concurrent code can reach, and every
caller of a concurrent function. Concurrent code reaches the tasks, and what a task or a concurrent
function can call. `Func.sharedStepAt` says which steps count: all those that the emitter gives a
stop. An `asm` that reads the environment (`rdtsc`) counts too, declared as a device event or not,
because the declaration is an option of the emission.

**Function pointers.** An indirect call reaches every function of the pointer's type whose address
the program takes (`fnRefs`, the table the emitted dispatch tests). An indirect call in the program
can run nothing else. A call into the environment of an open interface reaches every function whose
address the program takes, of any type: the environment can hold any of them. A function whose
address is only returned or stored for a caller outside the program keeps its class. A proof that
runs it in another thread must not use its `MemM` form (`CVTable.ofRaw`, below).

**Sequential programs.** Without a sync op and a task nothing changes. A program that maps pages has a
sync op, the allocator's atomic hint, even with one thread. In it a function that only frees changes
class exactly if a function that maps, or another concurrent one, can call it.

**Total statements.** `resize`, `remap` and `free` of the page allocator are total (`FTotalTriple`)
as `MemM` functions, and these theorems hold unchanged for a sequential program
(`tests/roadmap/alloc-translated/seq.zig`, `PageSpec.lean`). Where concurrent code reaches them they
are `ConcM` functions with the same pre- and postconditions as `CTriple`s (`PageConc.lean`), which
are partial: they do not say that the call returns. That is the state of `alloc` too, and the
framework has no total judgment for a concurrent call (engine ledger `conc-call-total`).

**The page allocator as an environment.** Its vtable is now the four concurrent entries
(`PageConc.cvt`), moved to the client's spawn-target type with every stop (`CVTable.retarget`).
`CVTable.ofRaw` runs an entry in one step. It stays for entries without a step on shared state, such
as the fixed-buffer allocator's.

## A call of a registry model

`os.linux.read`, `write` and `close` change the host (`Mem.host`, by `Mem.hostStep`). A concurrent
program with their declared footprint is accepted, but the call was a plain step (`Zig.callMC`), and
`Zig.External.claim` records accesses to memory only. So the schedules in which another thread uses
the host right before the call were missing.

`tests/roadmap/address-reuse/host.zig` is translated and run under every schedule on a host whose
reads return 1, 2, 3, … (`AddressReuse/HostOutcomes.lean`). In the first two clients the worker sets a
flag and then reads, and `main` reads once it has seen the flag. In `host_query` the threads have the
other roles, and `main` asks instead of reading.

| Client | The step | Before | Now |
|---|---|---|---|
| `host_direct` | a call of `os.linux.read` | 0, 2 | 0, 1, 2 |
| `host_indirect` | the same through a function pointer | 0, 2 | 0, 1, 2 |
| `host_twice` | the spawn target itself reads twice and has no sync op | 1 | 1, 2, 3 |
| `host_query` | a model with `effects: preserves` that returns how often the host was read | 0 | 0, 1 |

**`effects: preserves` is no exception.** The contract of such a model says that the memory after the
call is the memory before it. It does not say that the result is independent of `Mem.host`.
`host_query` is a model with a checked contract of that kind whose result another thread changes.

**The rule.** A call of any registry model is a step on shared state, for the emitter
(`FCtx.sharedMName`) and for `concFunctions`: directly, through a function pointer (the model's arm of
the dispatch), and as an asynchronous callback. A model cannot be a spawn target: the translator
rejects a target without a body. The premise EXT-04 is unchanged: the call is still one scheduler
step, and it now has a stop before it.

**Total statements.** `Io.Threaded.closeFd` and `fileClose`, `Io.File.close` and the futures task
`readOne` are concurrent functions where concurrent code reaches them, with `CTriple`s of the same pre-
and postconditions. The total theorems about `closeFd` and `fileClose` are about the program with one
thread (`std_thrfile.zig` exported from `closeFile`, without `closeCounted`).

**A possible refinement.** A binding could declare that the model reads no shared state, with a proof
that its result and effect do not depend on `Mem.host`, and its call would then need no stop. It would
only remove schedules that give the same results.

## Not covered here

- **`Zig.Allocator.realloc`** allocates, copies and frees in one step after its stop. It goes with the
  hand-written model.
