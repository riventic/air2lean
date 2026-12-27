# OS thread primitives: the trusted base of translated `std.Thread` and `std.Io`

`std.Thread`, the `std.Io` sync primitives and `Io.Threaded` are to be translated from their Zig
code ([thread-io-translation.md](thread-io-translation.md), phase T2). Only the OS calls
below them get a trusted model, one premise per group
([premises.md](premises.md#os-thread-primitives)). The models are in `ZigLean/Os/`, imported by
`ZigLean.lean` through `ZigLean/Os.lean`. The proof-only rules are in `ZigLean/Sep/Os/Malloc.lean`
and `ZigLean/Sep/Os/OsRules.lean`, which `ZigLean.lean` does not import.

The cut is at the named OS wrapper: on Linux the `std.os.linux` function above `syscallN`, on
macOS the `extern "c"` symbol (bound by symbol, `codex/extern-calls`). Zig 0.16.0,
x86_64-linux and aarch64-macos. Under the planned `--thread-model translated`, the translator
calls the Lean definition of the same name (table below). Each call that can let another thread
run is a `ConcM` function. It stops at sync ops of the existing scheduler (`ZigLean/Conc/Sched.lean`:
`yield`, `pick`, `spawn`, `join`, `wait`), over the same memory and RC11-approximate atomics
(`ZigLean/Mem/Thread.lean`). No scheduler op was added. The kernel's wait queue is
`Mem.waiters`/`Mem.woken`, as for the std-mode futex rows. The only new state is
`Mem.os : OsState`: the pending interrupts, the clock-read count and the `errno` cells.

## Signatures

Arguments map as for the OSM-01 rows ([os-mmap.md](os-mmap.md)): a
`packed struct(u32)` or an `enum(u32)` is its bits (`BitVec 32`), `?*T` is `Option Ptr`, a
`pthread_t` is the model's `ThreadId` (`Enc ThreadId`, 8 bytes), `c_int` is `BitVec 32`, and
`std.c.E` (macOS, `enum(u16)`) is `BitVec 16`. A Linux wrapper returns the raw `usize`, `-errno`
on failure (`Os.negErrno`), which the translated `linux.errno` decodes. A function pointer and
its argument (`clone`'s `func`/`arg`, `pthread_create`'s `start_routine`/`arg`) are constants at
each call site, so the translator passes the spawn target `t : Tgt` that it builds from them, as
for `std.Thread.spawn` today. `env : Os.Env` is the explicit environment (below).

| Zig 0.16.0 | Lean (`Zig.Os.…`) | Premise |
|---|---|---|
| `os.linux.futex_4arg(uaddr, futex_op, val, timeout) usize` | `Linux.futex_4arg (uaddr : Ptr) (futex_op val : BitVec 32) (timeout : Option Ptr) (abi : Linux.Abi := {}) : ConcM Tgt (BitVec 64)` | OSF-01 |
| `os.linux.futex_3arg(uaddr, futex_op, val) usize` | `Linux.futex_3arg (uaddr : Ptr) (futex_op val : BitVec 32) (abi : Linux.Abi := {}) : ConcM Tgt (BitVec 64)` | OSF-02 |
| `__ulock_wait2(op: UL, addr, val: u64, timeout_ns: u64, val2: u64) c_int` | `Darwin.__ulock_wait2 (op : BitVec 32) (addr : Option Ptr) (val timeout_ns val2 : BitVec 64) : ConcM Tgt (BitVec 32)` | OSF-01 |
| `__ulock_wait(op, addr, val: u64, timeout_us: u32) c_int` | `Darwin.__ulock_wait (op : BitVec 32) (addr : Option Ptr) (val : BitVec 64) (timeout_us : BitVec 32) : ConcM Tgt (BitVec 32)` | OSF-01 |
| `__ulock_wake(op, addr, val: u64) c_int` | `Darwin.__ulock_wake (op : BitVec 32) (addr : Option Ptr) (val : BitVec 64) : ConcM Tgt (BitVec 32)` | OSF-02 |
| `os.linux.clone(func, stack, flags, arg, ptid, tp, ctid) usize` | `Linux.clone (env : Env) (t : Tgt) (stack : BitVec 64) (flags : BitVec 32) (ptid : Option Ptr) (tp : BitVec 64) (ctid : Option Ptr) : ConcM Tgt (BitVec 64)` | OST-01 |
| dispatcher of a `clone` target | `Linux.cloneThread (entry : ConcM Tgt α) (ctid : Ptr) : ConcM Tgt Unit` (entry, then `cloneExit ctid`) | OST-02 |
| `os.linux.gettid() pid_t`, `getpid() pid_t` | `Linux.gettid (env : Env) : MemM (BitVec 32)`, `Linux.getpid (env : Env) : MemM (BitVec 32)` | OST-03 |
| `os.linux.tgkill(tgid, tid, sig: SIG) usize` | `Linux.tgkill (env : Env) (tgid tid sig : BitVec 32) : MemM (BitVec 64)` | OSG-01 |
| `os.linux.sched_getaffinity(pid, size, set) usize`; libc's `sched_getaffinity(…) c_int` (Linux, its low 32 bits) | `Linux.sched_getaffinity (env : Env) (pid : BitVec 32) (size : BitVec 64) (set : Ptr) : MemM (BitVec 64)` | OST-03 |
| `os.linux.sched_yield() usize` | `Linux.sched_yield : ConcM Tgt (BitVec 64)` | OSY-01 |
| `os.linux.clock_gettime(clk_id, tp) usize` | `Linux.clock_gettime (env : Env) (clk_id : BitVec 32) (tp : Ptr) : ConcM Tgt (BitVec 64)` | OSK-01 |
| `os.linux.clock_nanosleep(clockid, flags: TIMER, request, remain) usize` | `Linux.clock_nanosleep (clockid flags : BitVec 32) (request : Ptr) (remain : Option Ptr) : ConcM Tgt (BitVec 64)` | OSK-02 |
| `pthread_create(newthread, attr, start_routine, arg) E` | `Darwin.pthread_create (newthread : Ptr) (attr : Option Ptr) (t : Tgt) : ConcM Tgt (BitVec 16)` | OST-01 |
| `pthread_attr_init/destroy(attr) E`, `pthread_attr_setstacksize/setguardsize(attr, usize) E` | `Darwin.pthread_attr_init (attr : Ptr) : MemM (BitVec 16)`, … | OST-01 |
| `pthread_join(thread, arg_return) E` | `Darwin.pthread_join (thread : ThreadId) (arg_return : Option Ptr) : ConcM Tgt (BitVec 16)` | OST-02 |
| `pthread_detach(thread) E` | `Darwin.pthread_detach (thread : ThreadId) : MemM (BitVec 16)` | OST-02 |
| `pthread_self() pthread_t` | `Darwin.pthread_self : MemM ThreadId` | OST-03 |
| `pthread_threadid_np(thread: ?pthread_t, thread_id: *u64) c_int` | `Darwin.pthread_threadid_np (env : Env) (thread : Option ThreadId) (thread_id : Ptr) : MemM (BitVec 32)` | OST-03 |
| `pthread_kill(thread, sig: SIG) c_int` | `Darwin.pthread_kill (thread : ThreadId) (sig : BitVec 32) : MemM (BitVec 32)` | OSG-01 |
| `sysctlbyname(name, oldp, oldlenp, newp, newlen) c_int` | `Darwin.sysctlbyname (env : Env) (name : Ptr) (oldp oldlenp newp : Option Ptr) (newlen : BitVec 64) : MemM (BitVec 32)` | OST-03 |
| `sched_yield() c_int` | `Darwin.sched_yield : ConcM Tgt (BitVec 32)` | OSY-01 |
| `clock_gettime(clk_id, tp) c_int` | `Darwin.clock_gettime (env : Env) (clk_id : BitVec 32) (tp : Ptr) : ConcM Tgt (BitVec 32)` | OSK-01 |
| `nanosleep(rqtp, rmtp) c_int` | `Darwin.nanosleep (rqtp : Ptr) (rmtp : Option Ptr) : ConcM Tgt (BitVec 32)` | OSK-02 |
| `__error() *c_int` | `Darwin.__error : MemM Ptr` | OSK-02 |
| `__errno_location() *c_int` (Linux libc) | `Linux.__errno_location : MemM Ptr` | OSK-02 |
| `malloc(usize) ?*anyopaque` | `Darwin.malloc (env : Env) (size : BitVec 64) : MemM (Option Ptr)` | OSM-02 |
| `free(?*anyopaque) void` | `Darwin.free (ptr : Option Ptr) : MemM Unit` | OSM-02 |
| `malloc_size(?*const anyopaque) usize` | `Darwin.malloc_size (ptr : Option Ptr) : MemM (BitVec 64)` | OSM-02 |

Arguments that std never passes (other futex commands or flags, other `clone` flags, other
clocks, other signals, other `sysctl` names, a non-null `pthread_join` result pointer) are outside
the model: `.unspecified`. The translator must still check, as for OSM-01, that each call site's
types match (`checkOsCall`). The Linux futex rows take the target's ABI (`Linux.Abi`: the byte
order in which the kernel reads the futex word and a `timespec`, the errno numbering, whether a
high address faults; `ZigLean/Os/Futex.lean`), so they hold on every qualified Linux target,
s390x and mips64 too; the translator passes the ABI of a big-endian target
(`Dialect.linuxAbiArg?`). The other models are of little-endian targets (a clock writes its
`timespec` as little-endian stores), so `checkOsCall` rejects them on a big-endian target.

## Environment

`Os.Env` (`ZigLean/Os/Env.lean`) is what the OS decides (user decision D2: the CPU count, the
spawn policy and the allocator's thread safety are explicit, never constants):

| Field | Meaning | Used by |
|---|---|---|
| `cpuMask` | affinity mask (bits below 1024); `Env.cpus` counts it | `sched_getaffinity`, `sysctlbyname("hw.logicalcpu")`; `Io.Threaded.async_limit = cpus - 1` |
| `tid`, `pid` | kernel ids of model threads, process id | `gettid`, `pthread_threadid_np`, `getpid`, `clone`'s `ptid`, `tgkill` |
| `clock k i` | nanoseconds of the `i`-th clock read of the run, per clock | `clock_gettime` |
| `mallocSlack i n` | usable bytes beyond `n` at allocation attempt `i` | `malloc`, `malloc_size` |

The spawn policy is the run's (`Zig.Env.spawn`, `ZigLean/Conc/Basic.lean`; `available` or
`fallible` with `Mem.spawnLimit`): `clone` and `pthread_create` are the scheduler's `spawn`, so a
run has one spawn oracle. `Env.Matches env run` states that the run's `Io.Threaded` has
`env.cpus` CPUs.

`Env.Valid` collects the premises: `cpus ≥ 1`; ids distinct and positive; the `awake`/`boot`
clocks monotone (`Env.ClockMono`); values fit a `timespec` (`Env.ClockLt`). `Env.Valid n` speaks of
the first `n` threads of one run: 32 bits do not hold a distinct id for every natural number.
`Env.valid_example` is an environment that meets it. `Env.ClockFits` is a premise of its own (OSK-03): the
`awake` and `boot` clocks read at most `2^64 - 10^9` nanoseconds. Libc's `malloc` is thread-safe (OSM-02,
ALC-10); a `std.mem.Allocator` is translated code, whose own state races like any other memory.

**In generated code.** A model that takes `env` reaches the generated code through the class
`Os.HasEnv` (one field, `env`). The translator marks the OS rows whose model takes it
(`OsFn.env`, `Air2Lean/StdModels.lean`: today the `clock_gettime` rows), computes the functions
that reach one (`envFunctions`, `Air2Lean/Memory.lean`: its callers, their callers and the
spawners of such a task, up to a fixpoint) and gives each of them, and `dispatch` when one of its
tasks reaches one, the binder `[Zig.Os.HasEnv]`; a call passes `Zig.Os.HasEnv.env`. A theorem
about such a definition takes the instance too, so it holds for every environment (and states
`env.Valid` where it needs it). The other OS rows bound so far (`sched_yield`, `__error`, the
futex waits) take no environment.

## Futex

**Wait** (`Os.futexWait`). One `pick`, then in the same turn the kernel's compare: an atomic read
of the newest message of the `u32` (`atomicLoadAt 0 .relaxed`). It records an atomic-read
footprint, so a racing plain write is `.illegal`, and an `observe` (audit finding #14). A bad
pointer is `.illegal`. A different value returns `mismatch` (`EAGAIN`). Otherwise the oracle
picks:

1. sleep. An untimed wait stops at the scheduler's `wait p e sh` (`sh` the key's domain), which
   compares again and sleeps
   until a wake. A changed word goes on, which is a return with `0`, as Linux allows. A timed
   wait joins `Mem.waiters` and stops at a `yield`, so it stays runnable: at any later turn it
   returns `woken` if a wake reached it, else `timedOut`. A timed wait never deadlocks.
2. `EINTR` at once: a signal or any spurious return (audit finding #2).
3. with a timeout, `ETIMEDOUT` at once.

macOS `__ulock_wait*` returns `--ull_nwaiters` after a wake, a spurious return or a mismatch:
the other threads waiting at the key, a non-negative `c_int`. For a word that is not resident it
returns `-EFAULT`. The model tracks neither, so the oracle picks one of them at one more stop
(`Darwin.ulockResult`). Std only tests `status >= 0`, and treats `EFAULT` as a spurious return.
The sources, and why `ENOMEM` and `EDOM` are not modelled, are in the `ZigLean/Os/Futex.lean`
module doc.

**Wake** (`Os.futexWake`). One `pick` among the subsets of `min n k` of the `k` threads queued at
the address (`wakeSets`), with no FIFO order (audit finding #6). The woken threads go on at their
next turn. A wake accesses no memory and gives no edge: std re-reads the word with an acquire.
macOS `__ulock_wake` has the extra option `-EINTR` with nobody woken, and std retries. Its code
after a wake of nobody is `-ENOENT` or `0`, picked by the oracle at a stop before the wake
(`Darwin.wakeCode`): xnu returns `0` while the key's `ull` lives (a wake after its waiters were
woken but before they ran), which the model does not track.

Address validation comes before any interrupt, scheduling choice, word read or queue effect
(module doc of `ZigLean/Os/Futex.lean`, audit S6). The Linux wrappers follow `get_futex_key`
(`Linux.futexKey`): WAIT first copies and validates a supplied timespec; an unaligned address
returns `-EINVAL`; an address with bits 63 and 55 set returns `-EFAULT`; the key forms at a live
writable word (`Mem.wordAt`) and, for a private key, at any address below the end of a block
the run placed (`Mem.userBelow`, so a freed word's private WAKE returns 0). Every other address
is a conservative `.illegal` refusal (for example a shared WAKE at a freed word, or an address
above every block). The macOS rows (`Darwin.ulockAddr`) return `-EINVAL` for a null WAIT or
WAKE address and an unaligned WAIT address; an unaligned WAKE finds no waiter. A pointer into a
block the memory does not have resolves to no numeric address: `.illegal`. The queue is keyed by
the futex key, the numeric address and the domain (`FutexKey`, `Mem.waiters`), so a private
wake never reaches a shared waiter and two pointers at one address reach the same waiters
(audit S6, fixed for the OS rows).

The raw rules `WP.futex_4arg`/`WP.futex_3arg` expose the EINVAL post, the key's error and
result cases (`WP.futexKey`), and the generic operation. The specializations
`WP.futex_4arg_of_aligned`, `WP.futex_3arg_of_aligned`, `WP.ulock_wait2` and `WP.ulock_wake`
take the guard `m.wordAt p = true`. A lock or shared-word invariant supplies it
(`FLock.Fits.wordAt`, `Fits.wordWordAt`); a client passes it to `fsym [hP.wordAt hi, …]`, which
makes a closed Boolean fact a hypothesis of the walk (`isBoolFact`, ledger
#fsym-forward-bool-fact).

| Declaration | Previous obligation | Corrected obligation |
| --- | --- | --- |
| `WP.futex_4arg` (untimed WAIT) | Every supported call reduces to the generic successful wait | Actual address resolution, returned EINVAL when unaligned, the key's `-EFAULT`/refusal cases, generic wait once the key forms |
| `WP.futex_3arg` (WAKE) | Every supported call reduces to the generic successful wake | The same split, with no futex-word read |
| `WP.ulock_wait2`, `WP.ulock_wake` | No address premise | A live writable word (`m.wordAt p`) |
| `WP.osFutexWait`, `WP.osFutexWake` | Generic operation over the current queue | Unchanged |
| WPOsFutex Linux and macOS lock/Event statements | Existing public postconditions | Exact headers retained; the word fact derived from the existing invariants |

## Threads

**Create.** Linux `clone` with std's exact flags and macOS `pthread_create` are the scheduler's
`spawn t` (the fork edge), or under `Zig.Env.spawn = fallible` its declared failure, returned as
`-ENOMEM` for `OutOfMemory` and `-EAGAIN` for the others (macOS `EAGAIN`; `Linux.spawnErrno`).
The new thread's thread-local instances are C02's (`tlsEnter` in the dispatcher), and
`clone`'s `stack`/`tp` and `tls.prepareArea` belong to the row. Linux `PARENT_SETTID` writes
`Env.tid child` to `ptid` after the fork. A child that reads `ptid` unsynchronized races, which is
stricter than the kernel. `pthread_create` writes the handle the same way. Std's child reads
neither.

**Linux stack (MM-19).** `clone`'s `stack` is the top of the child's stack: it must lie in a
live OS mapping with `addr + lo < stack ≤ addr + size` (std's thread mapping: guard page, stack,
TLS area, `Instance`), else the spawn is `.unspecified`. The parent's write of the stack part
`[addr + lo, stack)` is recorded before the fork (the hand-over edge). After the fork the mapping's
first live offset moves up to the stack top, and the range becomes the child's native stack
(`StackState.native`): the child's stack blocks may be placed there (`Mem.homeOk`), no other
block may (the stack reserves), and an access through the mapping below the stack top is
`.illegal` (the parent's, conservatively). At the child's exit `cloneExit` first frees the
child's stack blocks there and gives the range back to the mapping, with undefined bytes written
by the child; the joiner's `munmap` after the join then succeeds. So `@intFromPtr(&local)` of a
child's local lies inside its thread mapping, as natively
(`tests/roadmap/stack-region/ThreadStack.lean`; `docs/architecture-audit/memory-model.md` §MM-19).
macOS `pthread_create` maps the stack itself; a child's locals are placed like any block.

**Linux exit and join.** The dispatcher of a `clone` target is `Linux.cloneThread entry ctid`.
After `entry` returns, `cloneExit` does `CHILD_CLEARTID` in one turn: a release store of `0` to
`ctid` that carries the thread's final clock, a wake of at most one waiter at `ctid` (the
oracle's choice; Linux's `mm_release` wakes with count 1), and the end of
the join obligation (`ThreadRec.joined`). The exit is no join edge (`ThreadRec.released`): the
end of a block that the child accessed races unless the parent's join loop ordered it
(`Mem.freeRaces`). The thread then ends, in the same turn. Std's
translated `LinuxThreadImpl.join` (a `seq_cst` load loop with `futex_4arg` on `child_tid`) gets
its happens-before edge from that store. A `main` that ends before the child exits is
`.illegal` (`Sched.State.leaks`). A detached thread's `freeAndExit` (inline `munmap` + `exit`) is not
modelled: it needs OSM-01's `munmap` (`codex/alloc-translated-p2`).

**macOS join and detach.** `pthread_join` is the scheduler's `join`, with the edge from the
thread's end. `pthread_detach` is C07's `Thread.detach` (the obligation ends, `released`).
A join or detach of a consumed handle, or by a thread that the spawn did not happen before, is
`.illegal` (std: `unreachable` for the first).

**Yield.** `sched_yield` is the scheduler's `yield` and returns `0`.

## Interrupts

`tgkill(pid, tid, SIG.IO)` and `pthread_kill(h, SIG.IO)` are std's cancelation of a blocked
syscall (`signalCanceledSyscall`). On a live thread (`Mem.threadAlive`) the signal wakes the
thread if it sleeps in a futex wait, and that wait returns `EINTR`. Otherwise it records a pending
interrupt in `OsState.interrupts`, and the thread's next futex wait or sleep delivers it at its
start. Delivery forces no `EINTR`: a signal that arrives before the syscall runs the no-op
handler and is gone, and std re-signals with backoff. For partial correctness the oracle `EINTR`
of every wait and sleep covers every timing. The pending bit is a hook for liveness arguments
under a fairness premise. An unknown, exited (Linux) or joined (macOS) thread gives `ESRCH`.
A detached macOS thread stays signalable: the model does not see its end, so a signal to one that
has ended returns `0`, where POSIX leaves it undefined.

## Clocks

`clock_gettime` is a scheduling point (`yield`), then the `i`-th read of the run
(`OsState.clockReads`) gives `Env.clock k i`, written as a `timespec`. The scheduling point keeps
reads of different threads in the order of the run, so monotonicity holds across threads. A program that
computes the time between two readings in a `u64` (`std.time.Timer`) also needs OSK-03, a bound on the
readings of `awake` and `boot`.
Linux `REALTIME`/`MONOTONIC`/`BOOTTIME` and macOS `REALTIME`/`UPTIME_RAW`/`MONOTONIC_RAW`/
`MONOTONIC` map to `real`/`awake`/`boot` (`Io.Threaded.clockToPosix`). Linux `clock_nanosleep`
and macOS `nanosleep` are one oracle choice: `0`, or `EINTR`, which writes the request as the time
left. No duration is promised. On macOS, `EINTR`/`EINVAL` are `-1` and the thread's `errno` cell
(`__error()`), a 4-byte block of kind `.errno` that the thread makes at first use.

**`errno`** (`ZigLean/Os/Errno.lean`). `__error()` (macOS) and `__errno_location()` (Linux libc)
give the calling thread's cell. That thread reads and writes it as any memory, and its libc calls may
change it. An access by another thread is `.illegal` (`BlockKind.accessLo`): the model records no
access for a libc call's write, so no race check would see the conflict. So a new cell has an
arbitrary value (`Mem.arbitrary`), and each modelled libc call that may store there (`posix.mmap`,
`mremap`, macOS `nanosleep`, `malloc`, `free`, `pthread_create`, `pthread_kill`) ends with
`Os.errnoReturn`, which puts another arbitrary value into the cell. Arbitrary, not `undefined`:
the native cell has a definite value, and a native run that branches on it goes on. The cell's bytes
are outside the heap of the separation logic (`BlockKind.mappedLo` is 4 for the kind): no resource
and no frame can claim that its value stays, so the rules of these calls need no premise about it.

A program's own access goes through the pointer: `errnoPtr` gives the persistent fact `errnoAt p t`
that `p` is thread `t`'s cell, a load of it gives an arbitrary value and a store of a defined value keeps every
assertion ([sep-full-state.md](sep-full-state.md#why-knowledge-and-not-owning-the-dead-block)).
Both need the token `cur t` of the running thread, so another thread's cell has no rule. The rule of
`errnoPtr` is partial: the model's cell is a block, and a first use without stack room is
`.stackOverflow` (STK-01). A program that stores `undefined` into its own cell and asks for the
pointer again gets an arbitrary value there. The race check skips the cell (`Mem.isErrno`): an
access by another thread is `.illegal` already.

`pthread_create` and `pthread_kill` return their error, but the system calls under them
(`__bsdthread_create`, `__pthread_kill`) also store it. A `pthread_create` that ran out of threads returned
`EAGAIN` (35) with `ENOMEM` (12) in `errno` (observed on macOS 27.2.1, aarch64). Every other modelled libc
call leaves the cell as it was; [OSK-02](premises.md#osk-02) gives the reason for each, and
`tests/roadmap/os-threads/Check.lean` runs each call from `errno = 0`. The hand-written std models that
start a thread change the cell too ([spawn-failure.md](spawn-failure.md#the-callers-errno)). Those of
`mem.Allocator` and of cancelation and `await` are not covered yet (ledger row
[errno-std-hand-rows](engine-ledger.md#row-errno-std-hand-rows)).

## Malloc

macOS `malloc`/`free`/`malloc_size` (user decision D1) reuse the heap steps of
`ZigLean/Mem/Alloc.lean`. A `malloc` block is a `.heap` block made by `rawAlloc`, so it shares
the attempt count and failure decision (`Mem.allocDenied`) with the page mappings.
It has `n + Env.mallocSlack i n` undefined bytes at a 16-byte-aligned address, or the call returns
`null`. `free(p)` needs offset 0 of a live heap block. It is a write of all its bytes for the race
check (`poisonFree`), then the block ends. A double free, a use after free, an inner pointer or a
stack, global, mapping (OSM-01 `.mapped`) or arena block is `.illegal`.

## Rules (proof-only)

| Theorem | Statement |
|---|---|
| `FTotalTriple.malloc` (`n > 0`) | `emp` before; after, `fmallocPost n`: `null` and nothing, or a block of `S ≥ n` undefined bytes, 16-byte aligned, with its full extent. Total, for every failure policy and slack. |
| `FTotalTriple.mallocZero` | `malloc(0)`: as above when the slack gives the block bytes (macOS gives 16), else a pointer to offset 0 of a new block without bytes. The full-state logic cannot own a block without bytes, so its `free` has no triple (conservative). |
| `FTotalTriple.mfree`, `FTotalTriple.mfreeNull` | the whole owned block and its extent before, `emp` after; `free(null)` keeps `emp`. |
| `Os.Darwin.free_dead`, `free_inner` | `free` of a dead block (a double free) or an inner pointer is `.illegal`. |
| `Os.wakeCount_pos`, `Os.wakeSets_mem` | a wake always has an option; each option is a sublist of the queue at the address of length `min n k`. |
| `Os.wakeAt_frame`, `Os.interrupt_frame` | a wake and an interrupt change no block, clock, footprint, atomic location or thread record: no happens-before edge. |
| `Os.waitCount_ne`, `Os.waitCount_eq` | the compare has one option for a different word, two (three with a timeout) for the expected one. |

Kernel-checked examples (`decide +kernel`): `MallocExamples` covers a store into a fresh block,
a double free, a use after free, an inner-pointer free, a stack-block free and `malloc(0)`
(freeable with and without slack; no byte without slack). `OsRulesExamples`
covers a spurious `EINTR` with nobody waking, the deadlock of an untimed wait nobody wakes, a
timed wait that times out, a wake without an edge (the woken waiter's plain read races), and the
Linux join loop over `CHILD_CLEARTID` that reads the thread's write.

Runtime regressions over every schedule: `tests/roadmap/os-threads/Check.lean`
(`lake env lean tests/roadmap/os-threads/Check.lean`).

## Not yet modelled

The following are missing:

* Linux `freeAndExit` and `set_tid_address` (detached thread exit, after OSM-01's `munmap`
  merges).
* `sigaction`, `sigprocmask` and `sigaltstack`: no memory effect for std's use, but they need rows
  before translated code can call them.
* `posix_memalign` (`c_allocator` for alignments above 16).

The models use the merged C02 (TLS: `tlsEnter` in the dispatcher) and C07 (`pthread_detach` is
`Thread.detach`) definitions. The interrupt bit (OSG-01) is the OS mechanism under std's
cancelation; the hand model of C05 (`Thread.requestCancel`, `docs/std-models.md`
§Spurious wakeups and cancelation) sits at the `std.Io` interface above it.
