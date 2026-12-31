# Environment-operation boundary (E03)

`ZigLean/Env.lean` (`Zig.Env`) is a selected interface for environment operations: clocks,
handle-based reads and writes with partial success, enumerated errors, and cleanup.
`Zig.Mem` carries one installed environment (`Mem.host : Zig.Env.Host`: operations over request
histories, the current state and an event log). Its default has no open handle, so programs
that never reach an I/O primitive are unaffected. Those data types are in
`ZigLean/Env/Host.lean`, which the runtime imports and which carries no environment premise;
the contract (`ZigLean/Env.lean`, ENV-01) and the bound primitives stay opt-in imports, so a
theorem depends on ENV-01 only when it uses them. The translator emits no built-in call to it.
Translated std I/O reaches it through five [bound Linux primitives](#bound-primitives), and a wasm
module through two [host imports](#host-imports-of-a-wasm-module).
Everything above them is translated from AIR.

Environment-dependent behavior is parameterized. `Zig.Env.Ops σ` gives every result as a
function of an arbitrary state `σ`. The state may contain an oracle stream, so the model
fixes no host behavior. A client learns only what `Zig.Env.Contract ops errors` states. Each
theorem quantifies over every `σ`, every `Ops` and every allowed error list that satisfies
the contract. The installed host uses request histories as its state; `Ops.replay` installs
any `ops : Ops σ` with an initial state, and `Contract.replay` transfers the contract, so the
translated-code theorems cover every contracted `Ops σ` (`writeAllClose_spec_replay`).

```sh
lake build ZigLean ZigLean.Env.Linux air2lean
lake env lean tests/roadmap/env-boundaries/WriteAll.lean
python3 -B tests/roadmap/env-boundaries/test_env_boundaries.py
tests/roadmap/env-boundaries/check.sh      # translate std I/O, elaborate, check the proofs
scripts/fixture-exports.py verify env-boundaries   # fresh AIR with the patched compilers
```

## Operations

The checker `tests/roadmap/env-boundaries/test_env_boundaries.py` requires one row per
`Ops` field, and requires that row to name a premise defined in [premises.md](premises.md).

| Operation | Contract fields | Premise |
|---|---|---|
| `clock` | `clockMonotone` | ENV-02 |
| `isOpen` | `readFrame`, `writeFrame`, `closeReleases`, `closeFrame` | ENV-01 |
| `read` | `readBound`, `readError`, `readFrame` | ENV-01 |
| `write` | `writeProgress`, `writeError`, `writeFrame` | ENV-01 |
| `close` | `closeReleases`, `closeFrame` | ENV-01 |
| `call` | `clockMonotone` | ENV-04 |

Every contract clause covers an open handle only:

- **Partial write.** A write of a nonempty buffer returns either `.ok n` with
  `0 < n ≤ len` (the first `n` bytes were accepted) or `.error e`.
- **Reads.** `.ok bytes` has at most the requested length. `.ok []` for a positive request
  is end of input.
- **Errors.** `IoError` enumerates `wouldBlock`, `brokenPipe`, `noSpaceLeft`, `accessDenied`,
  `inputOutput` and `connectionReset`. A contract selects the allowed subset, and every
  returned error is in it. In `Zig.Env` these are model names; ENV-03 maps them to Linux
  errno values for the bound primitives ([Bound primitives](#bound-primitives)), and the
  translated std code maps those to its Zig error names.
- **Handles.** Reads and writes leave the set of open handles unchanged. `close` releases
  its handle and leaves other handles unchanged.
- **Clocks.** `clock s k` reads OSK-01's clock `k` (`real`, `awake`, `boot`; nanoseconds)
  and is an operation like the others: it returns the next state, so two adjacent reads may
  differ. For a monotone clock (`awake`, `boot`) no request, a clock read included, makes a
  later read return less (`clockMonotone`); `real` has no ordering.
  `scripted_wall_runs_backwards` shows a contract instance whose `real` clock decreases.
  OSK-01's model of `clock_gettime` (`Zig.Os.readClock`) is an instance
  (`ZigLean/Env/OsClock.lean`, `Ops.withOsClock`: the state is the run's read count, and
  OSK-01's `clock_mono` gives the field; `tests/roadmap/env-boundaries/OsClock.lean`: a
  non-vacuous instance). That is a statement about the operations only: no invariant ties the installed
  host (`Mem.host`) to the run's read count (`Mem.os.clockReads`), so a client proved against
  `Contract` for the installed host says nothing about translated `clock_gettime`. This clock is separate
  from the scheduler-facing `Zig.Time.AwakeEnvironment` (TMR-02). No bridge between them is
  proved.

`call` is a call of a host import: the host says whether it returns, or ends the activation. The
contract of handles and clocks says nothing about it but that it does not turn a monotone clock back;
which import returns is said per import (`Boxhub.LogResumes`,
[Host imports](#host-imports-of-a-wasm-module)).

Behavior on a closed handle is unconstrained. The client wrappers `writeAll` and
`closeOnce` instead return `Fault.closedHandle` before calling the environment. A write
count outside the contract range is `Fault.contractBreach`: Zig's `writeAll` would loop
forever on 0 or slice out of bounds above the length.

## Client

`tests/roadmap/env-boundaries/WriteAll.lean` proves `writeAllClose_spec` from the contract
alone. `writeAllClose` retries partial writes, then closes the handle. From an open handle
it never faults, and:

- it either writes the whole buffer (the `wrote` events concatenate to it), or returns the
  first error, which is in the allowed list. In the error case, the bytes before the error
  form a proper prefix, and the `failed` event is the only non-write event before cleanup.
- on both paths, the log ends with exactly one `closed h`, `h` is no longer open, and
  other handles are unchanged.
- no monotone clock reads less afterwards.

`scripted_contract` shows the contract is satisfiable. It uses an explicit result script
whose `real` clock runs backwards. `demo_partial`, `demo_error` and `demo_closed` evaluate
the client on that oracle. They cover retried partial writes, a stop at the first error
with cleanup, and a fault on a closed handle.

## Bound primitives

The trusted base of translated std I/O is the raw Linux syscall wrappers that Zig's std calls on
`x86_64-linux` and `aarch64-linux` without libc (`std.posix.system` is `std.os.linux`).
The translator rejects the `syscall` or `svc #0` instruction (asm `memory` clobber, M21).
A project binds these wrappers
through the external model registry ([external-models.md](external-models.md), E01) to the models
in `ZigLean/Env/Linux.lean`. `tests/roadmap/env-boundaries/fill_registry.py` fills a
`--model-registry-template` with these entries and nothing else; every binding is
`trust: proved`, and its evidence is checked when the generated file elaborates.

| Primitive | Model | Contract / evidence | Footprint | Safety errors | Premise |
|---|---|---|---|---|---|
| `os.linux.write` | `Zig.Env.Linux.write` | `writeContract` / `writeEvidence` | reads `[1]` | `illegal`, `unspecified` | ENV-03 |
| `os.linux.read` | `Zig.Env.Linux.read` | `readContract` / `readEvidence` | writes `[1]` | `illegal` | ENV-03 |
| `os.linux.close` | `Zig.Env.Linux.close` | `closeContract` / `closeEvidence` | empty (no memory access) | `illegal` | ENV-03 |
| `os.linux.writev` | `Zig.Env.Linux.writev` | `writevContract` / `writevBinding` | `recorded` | `illegal`, `unspecified` | ENV-03 |
| `os.linux.readv` | `Zig.Env.Linux.readv` | `readvContract` / `readvBinding` | `recorded` | `illegal`, `unspecified` | ENV-03 |

Each model returns the Linux raw convention: a `usize` byte count, or `-errno` for a modelled
error (`wouldBlock` EAGAIN 11, `brokenPipe` EPIPE 32, `noSpaceLeft` ENOSPC 28, `accessDenied`
EACCES 13, `inputOutput` EIO 5, `connectionReset` ECONNRESET 104). A zero count returns 0
without a request. `write` reads its `count` source bytes through the checked memory model
(an undefined byte is `.unspecified`) and offers them to `Ops.write`. `read` asks `Ops.read`
for at most `count` bytes and stores them through the checked memory model. `close` calls
`Ops.close` and returns 0: the model has no failing `close`, so a kernel that answers `-errno` for an open
descriptor (`EIO` of a delayed write, `EINTR`) is outside ENV-03. Each request appends its `wrote`, `received`, `failed` or `closed` event to the host
log. A descriptor that is negative or not open is `.illegal`. This is stricter than the
kernel, which returns `EBADF` or acts on a reused descriptor.

`writev` and `readv` first load their `count` iovecs (`{ base, len }`, 16 bytes each) through
the checked memory model; more than 1024 (`IOV_MAX`, the kernel's `EINVAL`) or a length that is
negative as an `isize` is `.illegal`. The kernel copies the whole table, so the base of an empty
iovec is read too (`loadDiscardBytes`), but it need not be a valid pointer. The loader charges each length against a remaining
budget of `2^63 - 1` bytes before accessing any payload. A larger sum is conservatively
rejected even when the kernel could complete a shorter transfer. Individual lengths alone
cannot protect the raw signed result because several vectors can refer to the same memory.
`writev` reads the bytes of the iovecs in order and offers
their concatenation to `Ops.write` as one request. `readv` asks `Ops.read` once for at most the
sum of the lengths and stores the received bytes across the iovecs in order. Before the request it
records a write of every iovec's whole range, because the kernel may write bytes that a short or
failed call does not report: an unordered access of another thread to any of them is a race, and a
range that leaves its block or lies in a `const` global is `.illegal`. As above, no bytes
at all return 0 without a request. For nonempty requests the models reject more bytes
than requested and reject a zero-length successful write before converting the count
to a machine word. ENV-01 already excludes those host responses.
Their evidence is assembled from step contracts of the parts
(`External.Contract.ofStep`: the loads only read, the stores change only bytes). The iovecs in memory
name the bytes that they access, not an argument, so their footprint is `recorded` (EXT-04): the
evidence (`writevBinding`, `readvBinding`) also proves that the models record every access
themselves, and a concurrent program may call them. The positional `preadv`/`pwritev` are not bound.

These are the only std names bound here, and they are OS primitives. No std function above
them has a model. The registry matches them by their AIR name. A project registry may bind
std code (module identity `std`, B1) only from the OS-primitive allowlist
(`osPrimitiveBindings`, [external-models](external-models.md)), and that allowlist contains
these five. The syscall numbers lie below these functions, so the bindings and the models are
the same on `x86_64-linux` and `aarch64-linux`. On libc targets (macOS), `posix.system` is `std.c`, whose `write`/`read`/`close`
are `extern "c"` functions. The registry binds those as `extern:` symbols
([external-models](external-models.md#extern-functions)), but this fixture has no such
binding, so no libc target is covered here.

## Host imports of a wasm module

A wasm module calls functions that its host binds when it instantiates the module (`extern "env" fn`).
`ZigLean/Env/Import.lean` models the family of imports that take scalars and one byte range and return
nothing (`importCall`): the call reads the bytes through the checked memory model, appends one `called`
event to the host's log and asks `Ops.call` whether the host returns. If not, the host has ended the
activation, and the run stops with `Error.trap`. The evidence is proved once, for the family.

| Import | Model | Contract / evidence | Footprint | Errors | Premise |
|---|---|---|---|---|---|
| `boxhub_log` | `Zig.Env.Boxhub.log` | `logContract` / `logEvidence` | reads `[1]` | `illegal`, `unspecified` | ENV-04 |
| `boxhub_panic` | `Zig.Env.Boxhub.panic` | `panicContract` / `panicEvidence` | reads `[0]` | `illegal`, `unspecified`, `trap` | ENV-04 |

Both are families over `Zig.PtrWidth` ([external-models.md](external-models.md#pointer-width)), bound
by explicit registry rows (`tests/roadmap/host-imports/bindings.json`). An empty range is a call
without a memory access. A range that is no readable memory is `.illegal` and an undefined byte is
`.unspecified`: stricter than a host, which would read what is there. A program that calls any other
import, for example one that returns a number or writes the program's memory, is rejected with
`CALLEE_EXTERN_UNBOUND` until that import has a premise of its own.

`tests/roadmap/host-imports` proves three clients on wasm32-freestanding, by one text for Zig 0.17.1,
0.16.0, 0.15.2 and 0.14.1 and for every host that meets the premise:

- `logRecord_spec`: a sink that puts a scope before the message in a stack buffer sends exactly
  `scope ++ msg`, or `msg` alone when both do not fit, in one call.
- `fail_spec`: a panic handler (`boxhub_panic`, then `@trap()`) stops the module for every host: by its
  own trap if the host returns, by the host otherwise. Which one it is depends on the host's answer to
  exactly this message, so the theorem also says that the message reaches the host.
- `logShort_spec`, `logShort_long`: a message within a limit is logged, and a longer one is a panic
  with a string literal as its message.

The wording of ENV-04 is the weakest that these clients need and the strongest that holds for every
host in use:

| Other wording | Why not |
|---|---|
| `boxhub_panic` does not return | False: the browser workers of our production client record the message and return; the module stops by its own `@trap()`. `failOpen_returns` (`Neg.lean`): a handler without the `@trap()` runs on. |
| `boxhub_panic` returns | False: other hosts of the same client throw. `failOpen_ends`: then the call has no result. |
| nothing about the return of `boxhub_log` | Too weak: `logShort_needs_return`, a client that logs has no total proof. |
| nothing about writes to memory | Too weak: a client could not keep a byte that it owns. Mutant `import-changes-memory`. |
| the `len` bytes at `ptr`, without "unsigned" | JavaScript gets an `i32` as a signed number: a pointer of 2 GiB or more is negative there, and `subarray(ptr, ptr + len)` then counts from the end of the memory. A host meets the premise if it converts (`ptr >>> 0`) or its module's memory is at most 2 GiB. |
| also calls during the instantiation | A host cannot read the module's memory before the instantiation has returned it. |

## Translated std I/O

`tests/roadmap/env-boundaries/` holds the std sources and their committed AIR closures,
declared in `exports.json` and pinned by `exports.lock.json`
([coverage.md](coverage.md#fixture-exports)). Each export keeps the call closure of its roots,
cut (`stop`) at the bound primitives, so the `syscallN` wrappers below them are not
kept, and at the panic handlers, which the translator normalizes.
`scripts/fixture-exports.py verify env-boundaries` re-exports the AIR with the patched
compilers and compares it with the committed AIR (`export` rewrites it). `translate.sh` translates the closures with the filled registry and
compares the output with the committed translations (`expected/`; `<NS>/Gen.lean` for the file clients, which
have generated invariants) and `registry/`. `check.sh` then elaborates the output
and checks the proofs in `FileClose/`, `ReadClose/`, `Writer/` and `ThrFile/`. The `Iovec.lean` execution checks cover
short transfers, zero requests, oversized counts and lengths, and an oversized host response.

- **Zig 0.14.1 and 0.15.2** (`std_io15.zig`): `writeAllClose` (`defer file.close(); try
  file.writeAll(bytes)`) and `readAllClose` (`defer file.close(); return file.readAll(buf)`). The
  translated std code is `fs.File.writeAll`, `write`, `close`, `readAll` and `read`, plus
  `posix.write`, `read`, `close`, `errno` and `unexpectedErrno` (`EnvStd14`, `EnvStd15`). The two
  versions' `posix.read` and `posix.write` differ in the error switch only at codes that ENV-01's
  six errors do not contain (`SRCH`, `NOENT`, `PERM`, `MSGSIZE`).
- **Zig 0.16.0 and 0.17.1** (`std_io16.zig`): `readClose` (`defer std.Io.Threaded.closeFd(fd);
  return posix.read(fd, buf)`). The translated std code is `posix.read`, `os.linux.errno`,
  `Io.Threaded.closeFd` and `recoverableOsBugDetected` (`EnvStd16`, `EnvStd17`). Both versions'
  `posix.read` and `closeFd` sources are the same; 0.17.1's `errno` is an anonymous instance
  with an extra cast of the code.
- **`writev`/`readv`, Zig 0.15.2, 0.16.0 and 0.17.1** (`std_iov.zig`, `air-iov/`): `writevRaw` and `readvRaw`
  pass a slice of iovecs to `os.linux.writev`/`readv` (`EnvIov15`, `EnvIov16`, `EnvIov17`).
- **The slot `fileClose` of `Io.Threaded`, Zig 0.16.0 and 0.17.1** (`std_thrfile.zig`, `air-thr/`
  and, for aarch64-linux, `air-thr-a64/`; `--io-model translated`): the function that
  `Io.Threaded.io` puts in its vtable, called by std's `File.close` through an `Io` that holds it,
  in a program with one thread (`closeFile`): `EnvThr16`, `EnvThr17`, `EnvThrA64v16`,
  `EnvThrA64v17`. The same slot in a concurrent program (`closeCounted`, `air-thrconc/`,
  `air-thrconc-a64/`), which needs the declared, empty footprint of `os.linux.close` (EXT-04):
  `EnvThrConc16`, `EnvThrConc17`, `EnvThrConcA64v16`, `EnvThrConcA64v17`. There every
  `os.linux.close` has a stop before it, because the threads share the host.
- **The slot `now` of `Io.Threaded`, Zig 0.16.0 and 0.17.1, x86_64-linux, aarch64-linux and
  aarch64-macos** (`tests/roadmap/io-clock`, a fixture of its own; `--io-model translated`): the vtable
  that `Io.Threaded.io` returns, its function `now` down to `os.linux.clock_gettime` or macOS's
  `clock_gettime` (OSK-01's rows, no registry entry), and std's `Io.Clock.now`, `Io.Clock.Timestamp.now`
  and both `untilNow`. The proofs hold for every target.
- **aarch64-linux**: the first three sources exported for `aarch64-linux` (`air-a64/`,
  `air-iov-a64/`; `EnvStdA64v14`…`EnvIovA64v17`) translate with the same five bindings under the
  target's own profile. `check.sh` elaborates every translation with its bindings' evidence. The
  proofs about the file clients, `readClose` and the slots `fileClose` and `now` below hold for
  every target listed; no theorem is about `writevRaw` or `readvRaw`.

`FileClose/EnvStd15.lean` (0.15.2) and `ReadClose/EnvStd17.lean` (0.17.1), both for x86_64-linux,
prove these theorems on the generated code, from ENV-01 and the ENV-03 models only. The other
version of each source (0.14.1, 0.16.0) and aarch64-linux have the same proof text with the names of
their translation (`EnvStd14`, `EnvStdA64v14`, `EnvStdA64v15`; `EnvStd16`, `EnvStdA64v16`,
`EnvStdA64v17`; `scripts/fixtures.py instance`). No std function has a hand-written model. Each
is a total triple of the full-state logic over the host fragment `hostOwn H` and the buffer's
bytes (`docs/sep-full-state.md` §Environment fragments), walked by `fsym` with the host rules of
`ZigLean/Sep/Os/EnvHost.lean`; the invariants and the measures of the loops of `writeAll` and `readAll` are generated
from the contracts of one write and of one read, for each of the four translations (`<NS>/StdWriteSpec.lean`,
`<NS>/Inv.lean`), and those of the loops of `posix.write` and `posix.read` from the two functions' statements, for all eight
(`<NS>/PosixSpec.lean`, `<NS>/PosixInv.lean`). The invariant of `fileClose`'s loop is generated from the contract of
`closeFd` (`<NS>/CloseSpec.lean`, `<NS>/Inv.lean`), for all eight translations.

- `writeAllClose_spec` (`FileClose/`, four translations): on an open descriptor whose buffer bytes are owned,
  the generated code never faults and terminates, and the buffer is unchanged. It either
  writes the whole buffer (the `wrote` events concatenate to it), or returns the first error
  under std's Zig error name after a proper prefix. On both paths the handle is closed exactly
  once and last, is then no longer open, and other handles are unchanged. Partial writes are
  retried by the translated `fs.File.writeAll` loop. Each `write` offers at most `0x7ffff000`
  bytes (`posix.write`'s cap). `writeAllClose_exact` states the host after the writes exactly;
  `writeAllClose_spec_replay` restates the spec for any `Ops σ` through `Ops.replay`.
- `readAllClose_spec` (`FileClose/`, four translations): on an open descriptor whose buffer is
  owned and writable, the generated code never faults and terminates. The bytes received are at the
  start of the buffer, in order, and the rest of the buffer is unchanged. The result is their
  number, which is the buffer's length or, after an answer of zero bytes (end of file), less; or it
  is the first error's name in `posix.read`'s switch, before the buffer is full. The handle is
  closed exactly once and last, and other handles are unchanged. `readAllClose_exact` states the
  host after the reads and the buffer through one relation (`Got`, `EnvStdIo.lean`).
- `writeAllClose_start` and `readAllClose_start`: the hypotheses of the two specs hold together. Each
  runs its client, by the spec, from a concrete state: a five-byte buffer, descriptor 3 open and a
  scripted host that moves two bytes per request for `n` requests, for every `n` (then a write gets
  `BrokenPipe` and a read gets the end of the file).
- `readClose_spec` (`ReadClose/`, four translations): on an open descriptor
  and a nonempty writable buffer, the result is the received byte count, with those bytes now
  in the buffer, or the error's name in `posix.read`'s switch. The handle is closed exactly
  once and last. `readClose_exact` states the result and the host through `Host.afterRead`.
- `fileClose_thread` (`ThrFile/EnvThr17.lean`, and its instances `EnvThr16`, `EnvThrA64v16`,
  `EnvThrA64v17`): the slot `fileClose` of `Io.Threaded` as translated for a program with one thread
  (`closeFile`) closes every file and returns: a total triple. It says nothing about the concurrent
  program.
- `fileClose_slot` (`ThrFile/EnvThrConc17.lean`, and its instances `EnvThrConc16`, `EnvThrConcA64v16`,
  `EnvThrConcA64v17`): the slot `fileClose` of `Io.Threaded` as translated for the concurrent
  program meets the contract of the slot (`fileClosePre`/`fileClosePost`, `ZigLean/Sep/Iface/FileIface.lean`), for every list of open
  files, in every thread and for every host that meets ENV-01: it closes every file, and each
  keeps the log it had (`ClosedWith`). A file is a token over the host (`hostFiles`, `openFile`, `closedFile`,
  `ZigLean/Sep/Os/EnvFiles.lean`). It is a `CTriple`, which is partial: the call stops before each
  `os.linux.close`, and other threads run then. `closeFile_spec` (in both files): std's `File.close`
  through the vtable entry (partial: its stack push, STK-01).
- `now_slot` (`tests/roadmap/io-clock`): the translated slot `now` of `Io.Threaded` meets the clock
  contract with order (`clockOrdPre`/`clockOrdPost`, `ZigLean/Sep/Iface/ClockIface.lean`) at the
  clocks of OSK-01: a read of `awake` or `boot` is not below an earlier one, and `real` has no order.
  `elapsedThreaded_spec`: a duration that std's `untilNow` measures on `awake` or `boot`, over the
  vtable of `Io.Threaded.io`, is not negative (both partial: a stack push, STK-01). A slot that
  answers with the wall clock meets no such contract (`wall_no_clock`). `nowShared_slot`: the slot meets the
  contract in every thread of a program whose threads read it with no lock (`clockAtLeast`), and
  `lapsThreaded_every` is such a program, over every schedule. `threaded_state`: the slot is
  also the clock slot that std's waits with a timeout ask for (`IoClockSlot`,
  [interfaces.md](interfaces.md)). Limits: the CPU clocks
  `cpu_process` and `cpu_thread` are outside OSK-01, so no contract with them holds
  (`cpu_no_clock`); no premise says what `clock_getres` returns, so a call through
  `clockResolution` stays rejected.
- `FuturesEnv17.Proofs.awaitRead_result` and `awaitRead_safe` (`tests/roadmap/futures`, also for
  0.16.0): a `read` in the task of an `Io.async` future, for every host and schedule
  ([futures.md](futures.md)).
- Two `#guard` runs execute the generated `writeAllClose` against a scripted host. In the
  first, five bytes are accepted two at a time. In the second, a `brokenPipe` after the first
  write stops the loop, and the handle is still closed once.

## `std.Io` (Zig 0.16.0 and 0.17.1): what is covered and what is rejected

With `--io-model translated`, `std.Io` is an open interface and its contracts are per slot
([interfaces.md](interfaces.md#stdio)). For every `Io` that meets the slot contracts, std's
`Io.operate` at a streaming write and read, `Io.File.writeStreaming`, `readStreaming`,
`writeStreamingAll` and `close` are proved (`tests/roadmap/io-open`). `Io.Writer.flush` is
proved for every writer of the drain/flush contract (`Writer/EnvWriter17.lean`, `flush_spec`);
`Io.Writer.writeAll` translates without a theorem. Of std's own implementation, `Io.Threaded`:

- **Proved to meet its slot's contract:** `fileClose` and `now`
  ([Translated std I/O](#translated-std-io)), and the futex slots, with `Syscall.start` and `finish`
  on the `threadlocal` thread record, for a thread that `Io.Threaded` did not start
  (`ZigLean/Sep/Std/ThreadedSyscall.lean`, `tests/roadmap/io-threaded`).
- **Not proved: `operate`.** So the write and read theorems of 0.16.0 and 0.17.1 hold for an `Io`
  that is assumed to meet the file contracts (EXT-05), and no write of these versions is proved
  down to the operating system. Its system calls are `os.linux.writev` and `readv`. The program with
  its cancelation protocol is concurrent; there the two are bound with the footprint `recorded`
  (EXT-04), and a request on an open file has a rule for a thread (`ZigLean/Sep/Os/EnvIovec.lean`).
  `Syscall.start` reads the `threadlocal` `Thread.current`, which a slot contract covers with the
  fragment `cur t ⋆ tlsRec t ids` ([sep-full-state.md](sep-full-state.md), `FTotalTriple.tlsPtr`).
  What is missing is the slot's proof, with a rule for the cancelation status word that a thread of
  `Io.Threaded` shares with the thread that cancels it.
- **Rejected: every other slot** (`batchAwaitAsync`, `clockResolution`, …). A call
  through a slot without a contract fails closed with `no contract for std.Io.<slot>`.

Without `--io-model translated`, `std.Io` is the hand-written handle of IOM-01, which has no fields,
and the file paths above are rejected.

## Premises

- [ENV-01](premises.md#env-01): the selected handle/read/write/close contract.
- [ENV-02](premises.md#env-02): a clock read is an environment operation; monotone clocks
  never go back.
- [ENV-03](premises.md#env-03) covers Linux raw `read`, `write`, `close`, `readv` and `writev`.
- [ENV-04](premises.md#env-04) covers the wasm host imports `boxhub_log` and `boxhub_panic`.

`scripts/premises.py` derives ENV-01 from the `ZigLean.Env` module mapping, ENV-01 and ENV-03
from `ZigLean.Env.Linux`, ENV-04 from `ZigLean.Env.Boxhub`, and ENV-02 from the
`Ops.clock`/`clockMonotone` tokens. A translation that a check script makes and does not commit
brings the premises of the registry rows that it binds
([premises.md](premises.md#how-premises-are-derived), "Translations made at gate time"): so the theorems of
`tests/roadmap/host-imports` list ENV-04. The generated
modules add TRU-02 and their profile premise. The other operating-system calls of translated code
have rows of their own ([os-threads.md](os-threads.md), [allocator-model.md](allocator-model.md)):
page mapping OSM-01 and macOS `malloc` OSM-02, futex wait and wake OSF-01 and OSF-02, threads OST-01
to OST-03, clocks OSK-01, sleep OSK-02, the interrupting signal OSG-01, `os_unfair_lock` OSL-01 and
`sched_yield` OSY-01. The opt-in timed scheduler is TMR-02 ([deadline-runtime.md](deadline-runtime.md)).

## Not claimed

These targets are outside the boundary. No theorem covers them without its own explicit,
stated contract:

- **CPython.** A deliberate limit (maintainer decision 2026-12-25). No CPython C-API function, GIL,
  reference-counting, buffer-protocol or exception behavior is modelled, and none is planned under
  E03. A program that calls a C-API function is rejected with `CALLEE_EXTERN_UNBOUND`, a variadic one
  (`PyErr_Format`) also with a registry row (`tests/roadmap/host-imports`, `python_call.zig`). A read
  of an object that the interpreter exports (`PyExc_ValueError`) translates, with the object's value
  as a parameter of the program (`ExternInit`, [EXT-06](premises.md#ext-06)). Why this is no part of
  E03's acceptance: the acceptance asks that no claim covers CPython without an explicit boundary,
  and the rejection ensures it. A useful contract would not be narrow: our production client calls
  about 90 C-API functions, whose meaning is the interpreter's object graph, its locks and its error
  state, so the contract would be a model of an interpreter. The Zig code below such a binding layer
  is translated and proved without it. A project can still bind one function through the registry
  with a contract and a premise of its own ([external-models.md](external-models.md)); no theorem
  shipped here rests on one.
- **Browser host imports.** Only the two of
  [Host imports of a wasm module](#host-imports-of-a-wasm-module) have a model, and nothing is said
  about what the host does with their bytes. No other import, JavaScript glue, browser clock, or
  WASI/browser I/O behavior is modelled. A program that calls another host import is rejected with
  `CALLEE_EXTERN_UNBOUND` (`tests/roadmap/registry-width`, `host_import.zig`;
  `tests/roadmap/host-imports`, `rule_import.zig`). EXT-03 speaks of the symbol that the target's
  linker resolves, not of an import that the host supplies when it instantiates the module, so such an
  import needs a premise of its own. T05 ([research/T05.md](research/T05.md)) relates kernels without
  I/O only.
- **The operating system.** Beyond ENV-03's five Linux primitives and the `OS*` rows of
  [Premises](#premises), no correspondence is claimed. That excludes `pwritev`/`preadv`, `openat`,
  libc (macOS `std.c`), Windows, errno values
  outside the six modelled ones, signals/`EINTR`, blocking or non-blocking modes, descriptor
  reuse after close, durability, and what OS clocks do beyond OSK-01 (suspend behavior, resolution,
  the CPU clocks, the wall clock's epoch). These premises are assumed, not verified against a kernel.
- **Translated Zig I/O.** Only the paths listed in [Translated std I/O](#translated-std-io)
  and [`std.Io`](#stdio-zig-0160-and-0171-what-is-covered-and-what-is-rejected) are translated and
  proved. No theorem covers file I/O on macOS, `writevRaw` or `readvRaw` (they translate, with their
  bindings' evidence), or a write of 0.16.0 or 0.17.1 down to the operating system
  (`Io.Threaded.operate`). Unknown calls fail translation.
- **Concurrency.** `Zig.Env` is sequential: a request is one step of the thread that holds the
  host (`hostOwn`, or `hostFiles` when it is shared between files). Two threads that make requests
  at the same time without a lock, cancellation and reentrancy are not covered. Threads that read a
  clock at the same time are (`clockAtLeast`).
