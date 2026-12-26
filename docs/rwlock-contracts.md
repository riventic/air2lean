# Reader/writer lock clients and reusable sync contracts

`Proofs/Sync/RwLockFixture.lean` proves the two RwLock clients over the full-state contract
`RwLockImpl` ([Reusable synchronization contracts](#reusable-synchronization-contracts)):
`rwLockRead_spec` (successful results 2, 12 or 22) and `rwLockRead_safe` (no scheduler error for
every fuel and oracle), and `snapshotPair_spec` (0, 11 or 22) and `snapshotPair_safe` for
`rwLockSnapshotPair`. These are partial correctness and strict safety statements, not fairness or
termination. `rwLockSnapshotPair` spawns the writer, holds one shared acquisition across two loads
of the counter, releases, joins the writer, frees the `Shared` and returns the two values as
decimal digits.

They are the statements of the first proofs ([PR104](https://github.com/riventic/air2lean/pull/104),
over the legacy thread protocol with one fixed reader and one fixed writer), which are deleted
([legacy-retirement.md](legacy-retirement.md)). C14's scope is in its register entry.

## What the snapshot client's proof rests on

Every hypothesis and every premise of the present proof, who discharges it, and where.
`scripts/premises.py check` (preflight) compares the marked tables with the source: a hypothesis or
premise ID that a table lacks, one that the declaration no longer has, and a name in a last cell
that is no longer in the tree each fail ([premises.md](premises.md#lists-in-documents)).

### The four boundaries of the first proof

The first proof published four premises. In the present proof none of them is a hypothesis of the
client theorem.

<!-- places -->
| Kind | What the present proof has | Where |
|---|---|---|
| Resource | A fact of the proof. The lock protects the counter `n` (`R`). The writer takes all of it and gives it back; a reader gets a share, and both loads read that one share, so they give the same value. The client chooses `R` and shows that it shares no byte with the lock. The contract moves it. | `RwRead.R`, `RwRead.R_off`, `RwRead.wp_loadShare`, `RwLockImpl.lockShared_wp`, `RwLockImpl.unlockShared_wp` |
| Clock | No longer needed from the client. The lock's invariant says that every access to the free resource is ordered before the newest message of the state word, by its release clock, or was a read by a present reader. The implementation proves this at each of its atomic steps. The client's proof names no clock. | `FRw.Owns`, `FRw.Inv.rest`, `Sync.ioRwLock` |
| Lifetime | No longer a premise. The protocol's invariant pins the `Shared`: its block is live, has 64 bytes and is a stack block until `main` frees it. | `FRw.Base.inv_blk`, `RwRead.inv_start` |
| Join before free | A fact of the proof, and it is needed. `main` frees only at its place `done`, which it reaches by the join, and there every other thread is a child that `main` joined. The free then races with no access, so no clock fact is used. A shared unlock or a returned snapshot does not give this. The finite run of the same client without the join ends in `.illegal`. | `RwRead.Thr.allJoined`, `RwRead.freeable_done`, `RwRead.joined_free`, `tests/roadmap/rwlock-contracts/Runtime.lean` |
<!-- /places -->

### Hypotheses of the client theorems

`snapshotPair_spec` and `snapshotPair_safe`, for the committed translation (Zig 0.16.0 Linux) and
for the Zig 0.17.1 Linux one. A user of the theorems owes only `henv`.

<!-- hypotheses: Sync.RwLockSnapshotPair.snapshotPair_spec Sync.RwLockSnapshotPair.snapshotPair_safe Sync.CaseContracts.V0_17_1.H_6c696e7578.RwLockSnapshotPair.snapshotPair_spec Sync.CaseContracts.V0_17_1.H_6c696e7578.RwLockSnapshotPair.snapshotPair_safe -->
| Hypothesis | What it is | Who discharges it | Where |
|---|---|---|---|
| `env : Env`, `io : Io`, `σ : Placement`, `fuel : Nat`, `o : Nat → Nat`, `v : Except ErrName (BitVec 32)`, `m : Mem`, `e : Error` | Any environment, `Io` value, block placement, fuel, schedule and outcome. | Nobody: the theorems hold for all of them. | `Sync.RwLockSnapshotPair.snapshotPair_spec` |
| `henv : env.spawn = .available` | `Thread.spawn` succeeds (THR-02). | The user of the theorem, who states the environment. | `Proto.of_available` |
| `h : (Sched.run env dispatch fuel o (rwLockSnapshotPair io) (mem0 σ)).run = some (.ok (v, m))` | The run from the start memory returned `v` (partial correctness, SEM-03). | The run that the user asks about. | `Proto.run_sound` |
| `e ≠ .stackOverflow` | The safety theorem excludes every other error (STK-01). | The user, for the error in question. | `Proto.run_safe` |
<!-- /hypotheses -->

The theorems are `RwReadCode.pair_spec` and `RwReadCode.pair_safe` at the translation's code
structure `Sync.RwRead.code`. The general form has two more hypotheses, about the start memory:
its globals fit (`hfit`) and it holds what the lock's code reads (`hE`, the lock's `env`). The
fixture discharges both: the program has no globals (`by decide`), and `Sync.ioRwLock` asks for
nothing (`FAssn.emp`).

### Hypotheses of the contract's rules

The four rules of `RwLockImpl`, which the client calls through `RwRead.wp_lock`,
`RwRead.wp_unlockN`, `RwRead.wp_lockShared` and `RwRead.wp_unlockShared`. The client discharges
all of them, for every implementation of the contract with the contended value 2. The contract's
implementation is discharged by `Sync.ioRwLock`, proved from the translated `Io.RwLock`.

<!-- hypotheses: Zig.RwLockImpl.lock_wp Zig.RwLockImpl.unlock_wp Zig.RwLockImpl.lockShared_wp Zig.RwLockImpl.unlockShared_wp -->
| Hypothesis | What it is | How the client discharges it | Where |
|---|---|---|---|
| `γ X Y : Type`, `M L : FLock γ`, `C : FCond γ`, `S : FSem γ Y L C`, `W : FRw γ X Y M L C S`, `P : Proto Tgt γ`, `UM US : (ThreadId → γ) → Res → Mem → Prop`, `okM okS : γ → Prop` | The client's protocol and the lock's parts in it: the outer mutex, the semaphore with its mutex and condition, and the state word. | It chooses them: the lock at byte 16 of the `Shared`, over the library's product ghost state. | `RwRead.proto`, `RwRead.W`, `RwRead.E` |
| `W.Fits P UM US okM okS` | The protocol has the lock. | By the library, from two facts of the program (next table). | `RwRead.fits` |
| `P.cost = none` | The protocol counts no turns: no progress claim. | By definition. | `RwRead.proto` |
| `M.c = c`, `L.c = c` | The two mutexes use the implementation's contended value. | Both are 2; the translation's code structure proves it by `rfl`. | `RwReadCode.hLk`, `Sync.RwRead.code` |
| `p : Ptr`, `p = W.p` | The call is at this lock. | The address is byte 16 of the `Shared`. | `RwRead.pW` |
| `t : ThreadId`, `g : γ`, `io : ι`, `G : ThreadId → γ`, `m : Mem`, `d : Nat`, `r₀ r : Res`, `r₀ : Res`, `q : Frac`, `H : FHeap` | The calling thread, its ghost value and resources, and any state. | Nothing to discharge. | `RwRead.gO`, `RwRead.gW`, `RwRead.gR` |
| `W.Out g` | Before `lock` and `lockShared` the caller is out of the lock's code and holds nothing of it: no recursive acquisition. | By the shape of the caller's ghost value. | `RwRead.gO` |
| `W.ph g = .wr`, `M.ph g = .holds` | Before `unlock` the caller is the writer. | As above. | `RwRead.gW` |
| `W.ph g = .rd q H`, `M.ph g = .out`, `M.held g = rnil` | Before `unlockShared` the caller is a reader with the share `q` of `H`. | As above. | `RwRead.gR` |
| `L.ph g = .out`, `L.held g = rnil`, `C.ph g = .out`, `S.ph g = .out` | A holder is out of the semaphore's code. | As above. | `RwRead.gW`, `RwRead.gR` |
| `okM g`, `okS g` | The caller may run the code of the two mutexes. | `okM` is always true; `okS` holds out of the semaphore's code. | `RwProd.okS` |
| `(M.part g).Plain`, `r₀.Plain`, `0 < r₀.gh.ac.frag .unmetered` | The caller's own part keeps the fragments that say no stack budget and no allocation meter runs. | Each thread keeps a copy of `plain`, from the start and from the spawn. | `RwRead.inv_start`, `RwRead.inv_spawn` |
| `∀ G m, P.inv G m → W.ph (G t) = .out → W.nwi G m + 1 < RwState.countBound`, `∀ G m, P.inv G m → W.ph (G t) = .out → W.nrd G m + 1 < RwState.countBound` | Room for one more pending writer or reader: the counts have 31 bits, and std does not check them. Permanent, [ledger row](engine-ledger.md#row-rwlock-reader-admission-room). | The program has at most two threads. | `RwRead.Thr.size_le`, `FRw.nwi_le`, `FRw.nrd_le` |
| `M.part g = rsum r₀ r`, `FHeap.Disjoint r₀.heap r.heap`, `∀ G, W.R (W.xs (upd G t g)) r` | Resource: `unlock` gets the whole protected resource back, true at the writer's new place. | After its store the writer has `n` at one increment more. | `RwRead.wp_unlockN`, `RwRead.R_upd1` |
| `M.part g = rsum r₀ (shareRes H q)` | Resource: `unlockShared` gets the same share back. | The loads leave the share as it is. | `RwRead.wp_loadShare` |
| `P.Gives (env io)` | The memory holds what the implementation's code reads. | The invariant keeps the lock's environment. | `RwRead.gives` |
| `P.inv (upd G t g) m`, `m.current = t` | The protocol's invariant holds at the call, and the caller runs. | At the start for `main`; then each step keeps it. | `RwRead.inv_start`, `RwRead.inv_spawn` |
<!-- /hypotheses -->

`W.Fits` is the structure `FRw.Fits`. `RwProd.fits` proves it for every program that keeps its own
facts beside the lock (`FRw.Base`), from two facts of this program: the counter has no byte of the
condition's words, and the bytes of `io` are not bytes that the lock's code changes.

<!-- hypotheses: Zig.FRw.Fits -->
| Obligation | What it is | Where |
|---|---|---|
| `m`, `s` | The protocol has the outer mutex and the semaphore, each at the places where its code runs. | `FRw.Base.fits`, `RwRead.R_off`, `RwRead.io_off` |
| `okM_set`, `okS_set`, `okS_m`, `okS_part`, `okM_l` | A thread's place in one part does not change whether it may run another part's code. | `RwProd.fits` |
| `mnap`, `munnap`, `laway`, `lunaway`, `maway`, `munaway` | The program's facts stay true while a thread waits in, or runs, the other lock's code. | `RwProd.fits` |
| `utake`, `upost` | The program's facts stay true when the last reader posts the resource and the writer takes it. | `RwProd.fits` |
| `wtw` | Only the pending writer waits at the semaphore. | `RwProd.fits` |
| `wlive` | A writer asleep at the semaphore is not in a deadlock. | `RwProd.fits` |
<!-- /hypotheses -->

### Premises

The premise IDs that `scripts/premises.py` derives for the four theorems above. The proof
discharges none of them: a premise says what the model is or what is trusted, and its entry in
[premises.md](premises.md) has the statement and its evidence. The derivation is conservative. It
includes what the imported library modules reach, so the last rows list premises about operations
that this program does not run.

<!-- premises: Sync.RwLockSnapshotPair.snapshotPair_spec Sync.RwLockSnapshotPair.snapshotPair_safe Sync.CaseContracts.V0_17_1.H_6c696e7578.RwLockSnapshotPair.snapshotPair_spec Sync.CaseContracts.V0_17_1.H_6c696e7578.RwLockSnapshotPair.snapshotPair_safe -->
| Premises | What they say here | Who answers for them |
|---|---|---|
| SEM-01, SEM-03, SEM-04, SEM-05, THR-01, THR-08 | What the statements mean: Zig's safety errors, partial correctness, every schedule of the model's scheduler. | Nobody: they are meanings. |
| PRF-02, PRF-04 | The exported program: its target, Zig version and options, and the 64-bit pointer width. | The profile line of the generated module. The user compares it with the build. |
| THR-02, STD-02 | `Thread.spawn` succeeds, and spawn and join are the scheduler's operations. | The user, by `henv`; the hand model is trusted. |
| IOM-01, THR-05, STD-05 | The caller's `Io` behaves as the model, and a futex wait and wake are the model's. | The user, for the `Io` passed; the hand model is trusted. |
| ORD-01, ORD-02, ORD-04, ORD-06, ORD-07 | The memory model of the lock's atomics, its weak compare and exchange, its `seq_cst` operations, and the compiled code's agreement with it. | The model; ORD-02 and ORD-06 are trusted, for the qualified targets. |
| SEM-02, SEM-07, ALC-08 | Memory is blocks of bytes, at any addresses the environment picks. | The model; the theorems hold for every placement `σ`. |
| STK-01 | The native stack holds the call chain. | The user, for the native run. |
| TRU-01, TRU-02, TRU-03, TRU-04, TRU-07 | Lean's kernel and axioms, the exporter and translator, the compiler backend, the reviewed opaque list, and how LLVM up to Zig 0.16 reads a `bool`. | Trusted. |
| ALC-01, ALC-02, ALC-03, ALC-04, ALC-05, ALC-10, STD-01, OSM-01, OSM-02, STK-02 | Allocators and stack budgets: the program calls no allocator and sets no stack budget. | Nobody: the program does not reach them. |
| THR-03, THR-04, THR-07, THR-10, THR-12, STD-03, STD-06, STD-08, OSL-01 | Failing spawns, task groups, progress hints, detached threads, events and the macOS lock: none is used. | Nobody: the program does not reach them. |
| OSF-01, OSF-02, OSG-01, OSK-01, OSK-02, OST-01, OST-02, OST-03, OSY-01, ENV-01, ENV-02, ENV-03 | Direct system calls, clocks and files: the program makes none. The model's futex and threads stand for the system calls under them (STD-02, STD-05). | Nobody: the program does not reach them. |
| ORD-05, ORD-08, MTH-01, MTH-02, EXT-01, EXT-04, EXT-05, EXT-06, DEV-01 | Pointer atomics, `unordered` accesses, floats, external calls and devices: none is used. | Nobody: the program does not reach them. |
<!-- /premises -->

No premise was added for this proof.

## Reusable synchronization contracts

A contract is a `Prop` structure over a sync object's *operations*, proved once against the
translated Zig 0.16.0 std code. All four are full-state contracts, for every implementation:

| Contract | Proved once by | Lock invariant / ownership transfer | Scope |
|---|---|---|---|
| `MutexImpl` (`ZigLean/Sep/Sync/Mutex.lean`) | `Sync.ioMutex` (`Proofs/Sync/IoMutex.lean`) | `lock` moves the lock's resource to the holder; `unlock` moves it back | every protocol with the lock (`FLock.Fits`), any resource, any thread count |
| `SemImpl` (`ZigLean/Sep/Sync/Sem.lean`) | `Sync.ioSem` (`Proofs/Sync/IoSemaphore.lean`) | `post` moves a heap from the caller into the free permits' resource; `wait` moves one out | every protocol with the semaphore (`FSem.Fits`) |
| `CondImpl` (`ZigLean/Sep/Sync/Cond.lean`) | `Sync.ioCond` (`Proofs/Sync/Cond.lean`), `Threadsync.threadCond` (`Proofs/Threadsync/Cond.lean`) | `wait` gives the mutex's resource back and returns holding it again; the caller rechecks its predicate; `signal` posts a signal or finds every waiter served; `broadcast` finds every waiter registered before its call served | any number of waiters |
| `RwLockImpl` (`ZigLean/Sep/Sync/RwLockImpl.lean`) | `Sync.ioRwLock` (`Proofs/Sync/IoRwLock.lean`) | the rules of `lockUncancelable`, `unlock`, `lockSharedUncancelable` and `unlockShared`, over the outer mutex (`MutexImpl`) and the semaphore (`SemImpl`) | every protocol with the lock (`FRw.Fits`) |

The legacy-protocol `MutexContract`, `SemContract` and `CondContract` (PR125) had no client left
after SnapshotCache and Mailbox moved to the full-state contracts; they were removed (L12,
`docs/legacy-retirement.md`). The legacy `RwContract` (`Proofs/Sync/Contracts.lean`: the restricted
protocol with reader 0, writer 1 and the counter resource `NPts`) is deleted with the legacy
RwLock proofs (stage D-d); `RwLockImpl` replaces it.

A client that takes a contract as a hypothesis receives the operations as abstract
functions, so its proof cannot unfold the std code. It still establishes the object's
invariant interface (`FLock.Fits`, `FSem.Fits`), which includes the implementation's ghost
phases and futex/word histories, so a client is not independent of that encoding. Two new model clients (written
in Lean, not Zig exports; they call the translated std operations) are proved this way:

- `Proofs/Sync/SnapshotCache.lean`: a writer updates `a += 1; b -= 1` twice under the
  mutex, breaking `a + b = 10` between its stores; `main` reads `a` and `b` under one hold.
  `cache_spec` (result 10) and `cache_safe` quantify over every fuel and every oracle of
  `Sched.run`. The proof is in the full-state logic and holds for every mutex implementation
  with the contended value 2: it uses only the full-state mutex contract (`MutexImpl`,
  `ZigLean/Sep/Sync/Mutex.lean`) and `FLock.Fits`, and the final theorems instantiate it with
  `Sync.ioMutex`. A thread in the middle of an update runs no lock code (`ok`) and holds the
  mutex, so the holder `main` cannot observe it.
- `Proofs/Sync/Mailbox.lean`: a producer owns the message cells from the spawn, writes
  `a = 3`, `b = 4` and `post`s a semaphore with no permit; `main` `wait`s (std's
  condition-variable loop with predicate recheck), reads the message while the producer may
  still run, joins and frees. `mailbox_spec` (result 34) and `mailbox_safe` quantify over
  every fuel and every oracle. The proof is in the full-state logic and uses only the
  semaphore's contract `SemImpl` (`FSem.Fits`, every implementation; the results take
  `Sync.ioSem`); its deadlock-freedom obligation (`hlive` of `SemImpl.wait_wp`,
  `Mailbox.wait_live`) covers the consumer asleep at the condition before the post.

`tests/roadmap/sync-contracts/Runtime.lean` executes both clients under five fixed oracles
as compiled finite witnesses (complete runs with 10 / 34, joined threads, freed block).

std's `Thread.RwLock` of 0.14.1 and 0.15.2 meets `RwLockImpl` with the same code
(`IoRwLockCode.impl`; `tests/roadmap/thread-rwlock`), and the two clients are proved over it by
the same walks. It also meets `RwLockTryImpl`, the contract with `tryLockShared`
(`ThreadRwLockTryCode.impl`). `tryLock` is in no contract: the one of 0.14.1, 0.15.2 and 0.16.0 lets a writer in next
to a reader ([draft](upstream/rwlock-trylock-shares-with-reader.md)).

Not covered, stated: fairness, termination and starvation freedom (every contract is partial
correctness plus strict safety); what the reader/writer contract `RwLockImpl` covers of
arbitrary readers and resources; an event with several waiters at a time (`EventImpl`, proved
by `Sync.ioEvent` and `Threadsync.resetEvent`, is the event contract for one waiter at a time);
WaitGroup (Zig 0.16.0's `examples/sync` has no translated `WaitGroup`; the 0.14.1 and 0.15.2
ones meet `WaitGroupImpl`, [thread-specs.md](thread-specs.md)); a broadcast client of `Io.Condition`
(the contract has `CondImpl.broadcast_wp`, and 0.15.2's `threadsync.handoffAll` is proved
through it: `tests/roadmap/cond-broadcast`), a client with several condition waiters, timeouts
and cancellation. The two clients are Lean model clients: no Zig
source, AIR golden or native/model differential exists for them.
