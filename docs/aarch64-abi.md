# aarch64 ABI qualification (T04)

Two aarch64 profiles are qualified separately: **aarch64-linux-gnu** (`-mcpu=baseline` =
`generic`) and **aarch64-macos-none** (`-mcpu=baseline` = `apple_m1`). Both use stock Zig
(0.17.1, 0.16.0, 0.15.2 and 0.14.1, each with its own expected file), the LLVM backend and
ReleaseSafe. Each profile has three pieces of evidence:

1. A native probe run. `scripts/aarch64-abi.py` runs only on the profile's own host. It does
   not use an emulator or cross execution.
2. A versioned expected file. The probe output must equal it line for line.
3. A Lean check tied to that file. Kernel-checked layout tables are compared with the file, and
   the recorded results are compared with the model.

The translator accepts both profiles (`Target.qualified` in `Air2Lean/Air/Dialect.lean`;
[profiles.md](profiles.md#aarch64-abi-profiles-t04)). aarch64-linux only for the Zig versions
with an expected file (`Target.aarch64Probed`: 0.17.1, 0.16.0, 0.15.2 and 0.14.1, on both
profiles) and, on aarch64-linux, the `gnu` ABI: any other is a profile error.
See [target-matrix.md](target-matrix.md) and §Translation below.

```sh
# On the profile's host (aarch64 Linux or Apple silicon macOS), with a stock Zig whose version
# has an expected file (0.17.1, 0.16.0, 0.15.2, 0.14.1):
python3 scripts/aarch64-abi.py check --zig /path/to/zig --target aarch64-linux-gnu
python3 scripts/aarch64-abi.py check --zig /path/to/zig --target aarch64-macos-none
# Any host:
python3 scripts/aarch64-abi.py compare --target aarch64-linux-gnu OBSERVED.txt
python3 scripts/build-guard.py -- lake build ZigLean.VecMem ZigLean.Float.Allowed ZigLean.Mem.Thread ZigLean.Os ZigLean.Os.Mmap ZigLean.Conc.Sched \
  Air2Lean.Air.Dialect
# Check all probed versions, both targets and their whole images in one elaboration.
python3 scripts/build-guard.py -- lake env lean --run tests/roadmap/aarch64-abi/Model.lean \
  --matrix tests/roadmap/aarch64-abi/expected
python3 scripts/build-guard.py -- lake env lean --run tests/roadmap/aarch64-abi/Futex.lean aarch64-linux-gnu \
  tests/roadmap/aarch64-abi/expected/0.16.0/aarch64-linux-gnu-ReleaseSafe.txt
python3 scripts/build-guard.py -- lake env lean --run tests/roadmap/aarch64-abi/Lowering.lean aarch64-linux-gnu \
  tests/roadmap/aarch64-abi/expected/*/aarch64-linux-gnu-ReleaseSafe.txt
python3 -m unittest discover -s tests/roadmap/aarch64-abi -p 'test_*.py'
python3 tests/roadmap/aarch64-abi/test_float_atomics.py .lake/build/bin/air2lean
python3 tests/roadmap/aarch64-abi/test_mul_add.py .lake/build/bin/air2lean
```

## Probes

`observe` and `check` build these programs (and run all but the last):

- `tests/roadmap/aarch64-abi/probe.zig` prints:
  - metadata and the features that affect floats and atomics (`lse`, `lse2`,
    `outline_atomics`, `rcpc`, `fullfp16`, …);
  - layout and memory image of `u7`, `i7`, `u24`, `i24`, `u40`, `i40`, `u65`, `u96`, `u128`
    and `i128`, plus wrapping/division/shift results;
  - layout and the image of `1.0` for `f16`…`f128` and `c_longdouble`;
  - f80 and f128 results: `1/3`, `sqrt(2)`, NaN sign and payload (`0/0`, `nan+1`, `-nan`),
    subnormal rounding (`tiny*0.5`, `tiny*1.5`, `min_normal*0.5`, `min_normal-tiny`),
    overflow, `@mulAdd`, conversions to and from f64, u128 and u64;
  - the f80 invalid encodings: unnormal, pseudo-infinity, pseudo-NaN and pseudo-denormal;
  - `@mulAdd` on `f16`, `f32` and `f64` operands whose result depends on the format the
    multiply-add is computed in (`fma` rows, §`@mulAdd` and other CPUs);
  - atomic cells `u8`…`u128`, including `u24` and `u40`, each with padding `00` and `ff`:
    size, alignment, raw cell bytes, then cmpxchg, fetch-add, xchg and load results;
  - `std.atomic.cache_line`;
  - synchronization boundaries (`rmw`, `order`, `atomic_ext`, `litmus` rows): every
    `@atomicRmw` operation (`Xchg`, `Add`, `Sub`, `And`, `Nand`, `Or`, `Xor`, `Max`, `Min`) on
    `u8`/`i8`, `u24`/`i24`, `u40`/`i40`, `u64`/`i64` and `u128`/`i128` cells, with operands that
    separate signed from unsigned `Max`/`Min`; the result of every ordering the compiler accepts
    for load, store, RMW and `cmpxchg`; `bool`, enum, pointer, `f32` and `f64` cells; and three
    threaded litmus tests with a deterministic outcome on a conforming target (message passing
    with release/acquire: no stale read in 100000 rounds; store buffering with `seq_cst`: never
    both zero; four threads adding to `u8`, `u24`, `u128` and a `cmpxchgWeak` loop on `u64`: the
    exact sum). A relaxed litmus test is not recorded, because its outcome is not deterministic;
  - the `futex` rows of `tests/roadmap/aarch64-abi/futex.zig` (§Futex).
- L09's `tests/roadmap/vector-layouts/probe.zig`: bit-packed vector sizes, alignments and
  memory images.
- `tests/roadmap/aarch64-abi/limits/*.zig`: programs the compiler must reject, one `limit` row
  each with the first compile error. `atomic_u256` (a `u256` `@atomicRmw`: "expected 128-bit
  integer type or smaller") records the widest atomic integer. The others record the
  boundaries of the memory orderings (a `release` load, an `acquire` store, an `unordered` RMW,
  a `cmpxchg` whose failure ordering is stronger than its success ordering or is `release`) and
  of the cell types (an array or a vector; `Add` on a `bool`; `And` on a float).
- `tests/roadmap/aarch64-abi/atomic_f80.zig`, built once per atomic op on an `f80` cell (load
  and store at each ordering, RMW `.Xchg`/`.Add`/`.Sub`/`.Max`/`.Min`, `cmpxchg` strong and
  weak; `F80_OPS`): one `f80atomic` row each with Sema's error (`zig`), the LLVM backend's
  error (`llvm`), or, if it runs, whether the cell and the returned value are those of the op
  without atomics (`runs cell=model|other result=model|other`). See §Atomic `f80`.
- `tests/roadmap/aarch64-abi/lowering.zig`, compiled to assembly only (not run) at the baseline
  and each other CPU: one `lower` row per atomic operation, width, ordering and CPU with its
  instructions, and one per outline-atomics helper called. See §Lowering of atomics.

## Expected results and compare

`tests/roadmap/aarch64-abi/expected/<zig>/<triple>-<mode>.txt` holds the native output for
that Zig version. The file's `meta` lines name the target, CPU, mode and Zig version, so
another profile's output does not match. `compare` checks the observation byte for byte:

| Status | Exit | Meaning |
| --- | --- | --- |
| `match` | 0 | equal to the expected file |
| `mismatch` | 1 | any differing, missing or extra line (a diff is printed) |
| `excluded` | 3 | wrong host, or no expected file for this Zig version |

An exclusion is never a match. It exits non-zero, CI fails on it, and no record counts it
as evidence. A copied observation file is not an execution attestation. Only `check` on the
native host, as run by the `aarch64-linux` and `macos` CI jobs, observes the target.

## Profile-tied proofs

`tests/roadmap/aarch64-abi/Model.lean` holds the two profiles' layout tables as Lean data
(`T04.linuxGnu`, `T04.macosNone`). It also holds two theorems, checked by the kernel:
`linuxGnu_layouts` and `macosNone_layouts`. Each states `Recorded.consistent`: every
recorded row equals the model's layout. That covers integer and float `Enc.size`/`Enc.align`,
including the profile's `c_longdouble` format; vector `packedVecLayout`/`boolVecLayout`; and
atomic cells, which must be naturally aligned (size = alignment) and at most the recorded
128-bit limit.

At run time, the file's layout lines must equal the table of the profile named on the
command line, so the theorem is about that file. Each float result line must be allowed by
the default (`ieee`) float model (`Float.Allowed`: bit for bit, or any NaN when the model
gives NaN). Each atomic line must be the sequential result of the model's `cmpxchgAt`/
`atomicRmwAt`. CI also passes the file's vector lines to L09's
`tests/roadmap/vector-layouts/Model.lean`, which compares the byte images with
`Vec.packedEnc`.

### Declared divergences

These results differ from the model on **both** profiles (and on every recorded Zig version). `Model.lean` lists them. It
prints each one as a divergence and never counts it as a match. It fails if a listed case
starts to match (the list is stale) or if an unlisted case diverges.

| Case | aarch64 (both) | Model / x86_64 reference |
| --- | --- | --- |
| `isnan(f80 unnormal)` | `false`: compiler_rt soft f80 treats it as a number | `true` (x87 and `Float.classify`) |
| `f80 pseudo-denormal + 0` | encoding kept (`0000_8000…`) | normalized (`0001_8000…`) |

The model allows `unnormal + 0` itself, because it classifies the returned unnormal as a NaN.
The divergence shows up in `isnan`.

Zig 0.14.1 and 0.15.2 have two more divergences, on both profiles. Their soft-float `@sqrt`
of `f80` and `f128` is correct to `f64` precision only (`sqrt(2)` = `3fff b504f333f9de68 00…` for
`f80`, where 0.16.0 gives `…de6484`), so the correctly rounded model disagrees. `Model.lean`
lists them for those versions only; otherwise the 0.15.2 and 0.14.1 files equal the 0.16.0
files line for line (apart from `meta zig`).

### Padded-width atomics: rejected, not declared

A `cmpxchg` or an `@atomicRmw` `.Max`/`.Min` on an integer representation with padding bits
(bit width other than `8 * @sizeOf`: `u7`, `i12`, `u24`, `i40`, an `enum(u24)`, a packed struct
backed by `u40`) is outside the subset on every target and version: the translator rejects it
(`CheckCtx.checkPaddedAtomic`, diagnostic `PADDED_ATOMIC`,
[upstream draft](upstream/padded-rmw-minmax.md)). Zig lowers these to an LLVM atomic on the whole
ABI cell, so the padding bits take part: a `cmpxchg` fails on equal values when the padding is
not what the compiler expects, and a signed `.Max`/`.Min` orders a negative cell as a large
unsigned value. Loads, stores, `.Xchg` and the arithmetic and bitwise RMWs stay in the subset:
their results are masked, and they only write the padding, which the model leaves undefined.

`Model.lean` therefore does not declare these rows. A diverging result line is accepted, and
printed as `rejected by the translator (PADDED_ATOMIC, not a match)`, only when it is a
`cmpxchg` or `.Max`/`.Min` of a padded type (`rejectedByTranslator`); for an `atomic` row, only
its `cmpxchg` may differ, and every later result must follow from the cell the failed
`cmpxchg` left (`paddedAtomicCase`). Any other divergence of an atomic row fails the check. Up to
0.16.0 the `atomic u24`/`u40` `padff` rows (cmpxchg with padding byte `ff`) and the
`rmw i24`/`i40` `Max` rows (negative cell, positive operand) diverge on both profiles, and are
classified this way.

A wider native probe (Zig 0.14.1 to 0.17.1 on aarch64-macos) shows that the rule must cover every
padded width, not only whole padding bytes: on 0.14.1 to 0.16.0 a signed `.Max` diverges for
`i7`, `i12`, `i40`, `i48` and `i56` as well, an unsigned `.Min` for `u24`, `u48` and `u56`, a
`cmpxchg` with `ff` padding for `u24` to `u56`, and on every version including 0.17.1 a
`cmpxchg` after an `.Add` that carried into the padding fails for `u7`, `u12`, `u24`, `u40`,
`u48` and `u56`. All of these are padded `cmpxchg`/`.Max`/`.Min` operations, which the translator
rejects; widths without padding (`u8` to `u64`, `i8` to `i64`) agree with the model everywhere.

### Atomic `f80`

The model has no float atomic messages, and the translator rejects every atomic op on a float
cell on every target and version (`CheckCtx.atomicChild`: "a float atomic is outside the
subset"; an `f80` `.Max`/`.Min` is `PADDED_ATOMIC`). On 0.17.1 the 8-aligned `f80` cell passes the
layout check (`Target.floatAlign8`), so the float atomic rule is the one that rejects it. The `f80atomic` rows show that nothing weaker would be sound.
On both profiles:

| Op | 0.14.1, 0.15.2, 0.16.0 | 0.17.1 |
| --- | --- | --- |
| `@atomicLoad` (each ordering), `@atomicRmw` `.Add`/`.Sub`/`.Max`/`.Min` | LLVM: `Broken module found` | the same |
| `@atomicRmw` `.Xchg` | LLVM: `Invalid cast` | the same |
| `@atomicStore` (each ordering) | LLVM: `Broken module found` | **runs, the cell is not the operand** |
| `@cmpxchgStrong`/`@cmpxchgWeak` | Sema: `expected bool, integer, enum, packed struct, or pointer type; found 'f80'` | the same |

0.17.1 lowers `@atomicStore(f80, p, v, …)` to `store atomic ptr <v's address>, ptr p`: the cell's
low eight bytes become an address (different on each run) and its high bytes keep the old value
([upstream draft](upstream/f80-atomic-store.md)). `Model.lean` prints each `f80atomic` row as
rejected by the translator, never as a match, and fails on a missing or malformed row;
`test_float_atomics.py` runs the translator on AIR fixtures with each recorded version's
aarch64-linux-gnu and aarch64-macos-none profile and checks that every float width (`f16` to
`f128`) and every atomic op that reaches AIR is rejected with its diagnostic and leaves the
output untouched, while the same ops on a `u32` cell are accepted.

### Futex

The model's kernel wait queue is two trusted OS rows per target (`ZigLean/Os/Futex.lean`,
premises [OSF-01 and OSF-02](premises.md#osf-01)): `futex_4arg`/`futex_3arg` on Linux and
`__ulock_wait2`/`__ulock_wait`/`__ulock_wake` on macOS. Their sources are the kernels' code;
`futex.zig` observes the same calls natively on each aarch64 profile, and
`tests/roadmap/aarch64-abi/Futex.lean` checks every `futex <case> <value>` row against the rows.

For each case `Futex.lean` runs the model's row on the same arguments under the scheduler
(`Zig.Sched.runTrace`), over every schedule and every choice of the oracle, and collects the
results. A choice among more than four options (the `2^31 + 1` results of a macOS wait) is cut
to its first four, which only removes outcomes. The native value must be one of these outcomes.
The check fails on a missing, repeated, unknown or malformed row and on a file of the other
profile. `Model.lean` requires the profile's number of `futex` rows (88 on aarch64-linux-gnu,
39 on aarch64-macos-none) and of `unfair` rows (none on aarch64-linux-gnu, 14 on
aarch64-macos-none; §`os_unfair_lock`). When `Futex.lean` is elaborated, it checks that no case's run stops
at its cap of 4000 schedules, and that the model excludes a list of values (`forbidden`: a wake
above its limit, a wake of a sleeper in the other domain, a success where the kernel must
fail).

A value is a return code as a signed decimal (`-errno` on failure). On the std wrappers: the
probe calls the wrapper that the translator binds (`futex_4arg`/`futex_3arg`;
`futex_wait`/`futex_wake` on 0.14.1) wherever its pointer type can carry the address, and the
raw system call for a null address and, on 0.14.1, for an unaligned one. The rows are the same
for all four Zig versions.

**aarch64-linux-gnu**, each case with `FUTEX_PRIVATE_FLAG` and without (the word is on a stack:
anonymous memory, as a shared key needs it in the model):

| Case | Native | Model |
| --- | --- | --- |
| WAIT, word ≠ expected, with and without a timeout | `-EAGAIN` | the same |
| WAIT, word = expected, timeout 1 ms or 0 | `-ETIMEDOUT` | `-ETIMEDOUT` or `-EINTR` |
| WAIT, timeout with `nsec = 10^9`, `nsec < 0` or `sec < 0`; also with a mismatch, an unaligned address or a kernel address | `-EINVAL` | the same (the timeout is validated first) |
| WAIT or WAKE, address not a multiple of 4, also a kernel address | `-EINVAL` | the same (alignment before the address) |
| WAIT or WAKE, address with bits 63 and 55 set, and `2^64 - 4` | `-EFAULT` | the same |
| WAKE with nobody asleep, `val` 1, 0 and `2^31 - 1` | 0 | the same |
| private WAKE at address 0 | 0 | the same (a private key needs no page) |
| one sleeper, WAKE with `val` 1, 2, 0, `2^31 - 1`, `0xffffffff`; the sleeper private, shared, or with a 60 s timeout | the wake returns 1, the wait 0 | among the outcomes |
| three sleepers, `val` 1, 0, `0xffffffff` | three non-zero returns, each 1 | the same (`Linux.wakeLimit`: `val ≤ 0` wakes one) |
| three sleepers, `val` 2 and `2^31 - 1` | the returns sum to 3, none above `val` | the same |
| a shared sleeper and a private WAKE of all, and the reverse | 0, then the sleeper's own domain wakes it | the same (the key has the domain) |
| one sleeper (private or shared, with or without a 60 s timeout) sent `SIG.IO` until it returns | `-EINTR` | among the outcomes (OSG-01: `tgkill` wakes a sleeper with `EINTR`) |

**aarch64-macos-none**, `__ulock_wait2` and `__ulock_wait` with `COMPARE_AND_WAIT | NO_ERRNO`,
`__ulock_wake` with and without `WAKE_ALL`:

| Case | Native | Model |
| --- | --- | --- |
| wait, word ≠ expected, with and without a timeout | 0 (`--ull_nwaiters`) | `-EFAULT` or any non-negative code |
| wait, word = expected, timeout 1 ms | `-ETIMEDOUT` | `-ETIMEDOUT` or `-EINTR` |
| wait, null or unaligned address | `-EINVAL` | the same |
| wake, null address | `-EINVAL` | the same |
| wake with nobody asleep; at an unaligned or unmapped address | `-ENOENT` | `-ENOENT`, 0 or `-EINTR` |
| one sleeper (either wait call, with or without a timeout), wake of one or all | the wake returns 0, the wait 0 | among the outcomes |
| three sleepers, wake of one, each after the last woken waiter returned | three successes; every wait returns a non-negative code | among the outcomes |
| three sleepers, `WAKE_ALL` | only successes; every wait returns a non-negative code | among the outcomes |
| one sleeper (either wait call, with or without a 60 s timeout) sent `SIG.IO` until it returns | `-EINTR` | among the outcomes (OSG-01: `pthread_kill`) |

**`EINTR`.** The probe installs a no-op `SIG.IO` handler without `SA_RESTART` (flags 0, an empty
mask), as std's `Io.Threaded.init` does, and the main thread sends `SIG.IO` to the waiter
(`tgkill`, `pthread_kill`) every 200 µs until its one wait returns; the word stays the expected
value and nothing wakes it. A signal before the waiter sleeps runs the handler and is gone, and
the next one finds it asleep, so the first return is forced. `Futex.lean` runs the same: the
waiter, two signals and a join, over every schedule (`eintrRun`; a run whose two signals both
come before the wait deadlocks). Its outcomes are `-EINTR`, 0 (a spurious return, which OSF-01
allows: a conservative extra outcome) and, on macOS, the wait's other result codes; it excludes
`-ETIMEDOUT` from an untimed wait (`forbidden`). Another signal, or a handler with `SA_RESTART`, is outside the model (OSG-01).

Both profiles also record `futex mutex 4x20000=80000`: four threads take a lock built on the
two calls alone (Drepper's three-state mutex) 20 000 times each around a plain counter. No
increment is lost and the run ends. `Futex.lean` checks the product, as `Model.lean` does for
the `litmus counters` row: it is a native observation of the calls under contention. Beside
it, `Futex.lean` runs the same lock on the model's Linux rows, two threads and one round each,
over every schedule (`Lock.run`, checked at elaboration): the counter is 2 in every run that
ends, and no run is a data race on the counter or a deadlock. On the macOS rows the schedules
are too many for that check. There the model's `__ulock_wake` may return `-EINTR` with nobody
woken (a conservative extra outcome: xnu's wake path never does), so a lock that does not
repeat such a wake can deadlock in the model; the probe's lock repeats it, as std does.

Thirteen calls are **refused by the model**: it says `.illegal` where the kernel returns
`-EFAULT`, the conservative refusal of an address that is not a live word of the model and
whose native result needs mapping or address-space knowledge (OSF-01/OSF-02, "Model gaps").
`Futex.lean` prints each as `refused by the model (.illegal, not a match)`, requires that the
model still refuses it, and never counts it as a match:

| Case | Native |
| --- | --- |
| Linux WAIT at address 0, private and shared | `-EFAULT` |
| Linux shared WAKE at address 0 | `-EFAULT` |
| Linux WAIT and WAKE, private and shared, at the word's address with a top-byte tag (bit 56; the process has not enabled the tagged-address ABI) | `-EFAULT` |
| Linux WAIT and WAKE, private and shared, at the word's address with bit 63 set | `-EFAULT` |
| macOS `__ulock_wait2` and `__ulock_wait` at an unmapped address (8) | `-EFAULT` |

**File-backed shared keys** (aarch64-linux-gnu). One page of an unlinked file in `/tmp` is mapped
`MAP_SHARED` twice, at `a` and `b`: two addresses, one inode and page offset. The five `file`
rows are also **refused by the model**, at their first call: `Os.mmap` has no row for a file
mapping (OSM-01 admits only `MAP_PRIVATE | MAP_ANONYMOUS`), so it says `.unspecified`, and no
block of the model lies on a file-backed page or aliases another (`Linux.fileRun`). `Futex.lean`
prints each as `refused by the model (.unspecified, not a match)`:

| Case | Native |
| --- | --- |
| `file_alias_read`: a store of 7 at `a`, read at `b` | 7 |
| `file_shared_alias`: a shared waiter at `a`, a shared WAKE at `b` repeated until it returns | the wake returns 1, the wait 0 (one key) |
| `file_private_alias`: a private waiter at `a`, a private WAKE of all at `b`, then one at `a` | 0, then 1; the wait 0 (a private key is the address) |
| `file_fork_shared`: a child (`clone` with `SIGCHLD`, a fork) waits shared at `a`; the parent repeats a shared WAKE at `b` until the child exits | the wake returns 1, the child's wait 0 |
| `file_fork_private`: the child waits private at `a` (100 ms timeout); the parent repeats a private WAKE at `a` | no wake returns non-zero; the child's wait `-ETIMEDOUT` (a private key is the address space too) |

A shared key on such a page is the inode and offset, which the model's `FutexKey` (the domain and
the `usize` address) does not carry; modelling it needs file mappings in OSM-01 first.

### `os_unfair_lock`

std's `Thread.Mutex.DarwinImpl` (0.14.1 and 0.15.2, also inside `DebugImpl`) calls
`c.os_unfair_lock_trylock`, `_lock` and `_unlock` on `oul: c.os_unfair_lock`; 0.16.0 and 0.17.1
only declare these functions (their `Io` mutexes use the futex rows). The translator binds the
three calls, in every version, to the OS rows of premise OSL-01 (`Os.Darwin.os_unfair_lock_lock`,
`_unlock`, `_trylock`, `ZigLean/Os/UnfairLock.lean`). The `unfair` rows are the same for the four versions; `Futex.lean`
requires each one, well formed, and runs the model's calls for each (`Unfair`, every schedule):
the model's answer for the native value must be the run's only outcome. `port` is the owner's
Mach port name (`pthread_mach_thread_np`):

| Case | Native | Model (OSL-01) |
| --- | --- | --- |
| `trylock_free`, `trylock_held` (by the owner), `trylock_other` (another thread) | `true`, `false`, `false` | the same (matches) |
| `word_held`, `word_free` | `port`, `0` | `.unspecified` (opaque), `0` (match) |
| `word_contended`: the word while a second thread blocks in the lock (`thread_info`: waiting) | `port&~1` (the no-waiters bit clear) | `.unspecified` (opaque) |
| `ulock_wait_contended`, `ulock_wake_contended`: `__ulock_wait2`/`__ulock_wake` with `COMPARE_AND_WAIT` at that word | `-EDOM` (-33) | not modelled |
| `word_released`: after the unlock, and the second thread's lock and unlock | `0` | `0` (match) |
| in a child process: `control` (lock, unlock, another thread's lock and unlock), `unlock_unowned` (another thread unlocks), `unlock_free`, `lock_recursive` | `exit0`, then `signal9` each (the C library ends the process) | `exit0` (match), then `.illegal` each (refused) |
| `mutex`: four threads, 20 000 rounds each around a plain counter | `4x20000=80000` | not modelled (native count) |

`tests/roadmap/unfair-lock` translates programs that call the three functions through `std.c` (every
version) and `std.Thread.Mutex` with `tryLock` (0.14.1, 0.15.2), and the kernel computes their runs;
`check.sh --native VERSION` compares the native programs.

OSL-01 promises a free word's value (`0`) and no encoding of a word in use. The model writes the
opaque bytes of the model handle `.unfairLock` into a word in use, so a program read of it
(`m.lock(); return m.impl.oul._os_unfair_lock_opaque;`) is `.unspecified`: no proof can claim a
value there, and the native port name is not contradicted. The earlier contract (THR-06) stored
`1`, which the native rows refuted
([audit note](architecture-audit/2026-12-08-os-unfair-lock-word.md), closed). A misuse (a
recursive lock, an unlock by another thread or of a free lock) is `.illegal` where the C library
kills the process. The `-EDOM` rows are the known gap of a `COMPARE_AND_WAIT` ulock at a
`Thread.Mutex` word ([audit S6 finding 4](architecture-audit/soundness-2026-10-14.md)):
the model's `__ulock_wake` there wakes a thread asleep in the lock.

Every row is the same on every run, so the rows are part of the expected file. A threaded case
records only what does not depend on when its sleepers fall asleep: the waker repeats its call
until every waiter has returned, and with three sleepers the returns are recorded only where
each one is forced (a limit of one), else their sum. A case that does not end within 10 s
prints `stuck`, which is a mismatch.

Not probed: a signal other than `SIG.IO` with std's handler, or a handler with `SA_RESTART`
(outside OSG-01); how a wake above one splits over sleepers that are all asleep (the probe cannot
know when a thread sleeps); `std.Thread.Futex`, `std.Thread.Mutex` and `Io.Threaded`, which are
translated std code over these rows.

### Zig 0.17.1

The 0.17.1 files (recorded with the stock 0.17.1: natively on Apple silicon, and in a
`linux/arm64` container) differ from 0.16.0's in four ways, on both profiles unless noted:

| Row | 0.17.1 | Model |
| --- | --- | --- |
| `float f80` (and `float f128` on aarch64-macos-none, where it is not `c_longdouble`) | size 16, alignment 8 | the same (`floatAlign8`) |
| `vector f80x2` | size 32, alignment 8, second lane at byte 16 | array layout (`Vec.stridedEnc`) |
| `atomic u24`/`u40` `padff` | cmpxchg succeeds | succeeds (no padded-width row diverges) |
| `rmw i24`/`i40` `Max` | the signed maximum | the signed maximum |

The scalar float alignments are a fact of the target row and the Zig version
(`Target.floatAlign8` in `Air2Lean/Air/Dialect.lean`: `f80` on both aarch64 rows, `f128` on
aarch64-macos, at 0.17.1), the same mechanism as the other alignment caps
([profiles.md](profiles.md#alignment-caps)): `normalize` records the cap of each float type,
`modelLayout` computes the model's layout under it, and the generated code binds
`Zig.floatEncOf .little .f80 (some 8)`. `Model.lean`'s tables are per version, and the theorems
`linuxGnu_layouts` and `macosNone_layouts` state for every recorded version that the encoding under
the translator's cap (`floatCap`, `Dialect.floatAlignCap`) has the recorded size and alignment.
`tests/roadmap/aarch64-abi/test_float_align.py` checks the emitted encodings on exports of both
profiles at every recorded version.

The two kernel-checked tables also cover the vector alignment. `Model.lean --image`
uses the recorded whole images of `f80x2` before and after a store to lane 1.
The older vector probe masks bytes after byte 19, including six bytes of the second
lane at the array stride, so that comparison omits `f80x2`. The L09 whole-image
probe covers one through five lanes in Debug and ReleaseSafe. Padded
`cmpxchg` and `.Max`/`.Min` stay rejected on every
version. Only the two soft-float `f80` rows remain result divergences in 0.17.1.

## `@mulAdd` and other CPUs

An `f16` `@mulAdd` is the one result of the probe that depends on a CPU feature and on the Zig
version. The `fma` rows record four `f16` operand triples on which the three possible
computations differ, and one `f32` and one `f64` triple on which a fused result differs from an
unfused one:

| `f16` operands (bits) | `f16` instruction, or `f64` then `f16` | `f32` then `f16` |
| --- | --- | --- |
| `c290 c47c 0ffe` | `4b5b` | `4b5c` |
| `bf80 74e8 154e` | `f899` | `f89a` |
| `ee40 b848 0643` | `6ab1` | `6ab0` |
| `3e00 3c01 8001` | `3e01` | `3e02` |

On these rows the `f64` computation gives the `f16` instruction's result. The model does not
state that the two agree on every operand; it has one term for each (`Float.fmaFused` on `f16`,
and `Float.conv .f16` of the `f64` one).

`observe` also builds and runs `probe.zig` at other CPUs (`CPUS` in `scripts/aarch64-abi.py`)
and records, per CPU, the rows that differ from the baseline (`cpu <cpu> <row>`) and the number
that do not (`cpu <cpu> same <k> of <n>`):

| Profile | CPUs |
| --- | --- |
| aarch64-linux-gnu | `generic+fullfp16`, `generic+lse+rcpc`, `generic+outline_atomics` |
| aarch64-macos-none | `generic`, `generic+lse`, `apple_m1-fullfp16`, `apple_m1+outline_atomics` |

Recorded natively, on both profiles and all four versions:

| CPU has `fullfp16` | Zig version | `f16` `@mulAdd` |
| --- | --- | --- |
| yes | all | the `f16` instruction (`fmadd h`) |
| no | 0.14.1, 0.15.2, 0.16.0 | through `f32` (`fcvt s; fmadd s; fcvt h`) |
| no | 0.17.1, optimized (the probe's ReleaseSafe) | through `f64` (`fcvt d; fmadd d; fcvt h`): the `f16` result |
| no | 0.17.1, Debug | through `f32` in one function, through `f64` in another |

So in ReleaseSafe at 0.17.1 no `f16` row depends on the CPU, and before it the four rows differ
exactly where `fullfp16` does. The translator's rule is `Dialect.f16MulAdd`
(`Air2Lean/Air/Dialect.lean`): a function of the profile's `fullfp16` feature, its Zig version, its
backend, its build mode and its target row.

**Debug at 0.17.1.** LLVM does not optimize a Debug build. On aarch64 it then selects instructions
with GlobalISel, which widens the `f16` `@mulAdd` to `f32`. A function that GlobalISel cannot select
goes to SelectionDAG as a whole, which widens to `f64` as in the optimized modes. Of the functions
probed, those with a `<<|`, a `*|`, a `@Vector(_, bool)`, a `@shuffle`, a float `@reduce`, a `u256`
division, a `@popCount` of a `u200`, a `u128` `@mulWithOverflow` or a `@Vector(_, i24)`
multiplication took the `f64` route, and every other one the `f32` route. One native binary shows both
(`tests/roadmap/mul-add-lowering/f16_debug.zig`, rows in `expected/f16.txt`: `plain` is alone in its
function, `besideShlSat` follows a `<<|`):

| Operands | `plain` | `besideShlSat` | ReleaseSafe, both |
| --- | --- | --- | --- |
| `c290 c47c 0ffe` | `4b5c` | `4b5b` | `4b5b` |
| `bf80 74e8 154e` | `f89a` | `f899` | `f899` |
| `ee40 b848 0643` | `6ab0` | `6ab1` | `6ab1` |
| `3e00 3c01 8001` | `3e02` | `3e01` | `3e01` |

The AIR profile names no function's selector, and the set of constructs above belongs to one LLVM
version, so neither route is the rule of a Debug build. The model gives the value where both routes
agree and `.unspecified` elsewhere (`F16MulAdd.viaF32OrF64`, `Zig.Float.fmaRoutes`), which is
conservative. A build mode that the profile does not name gets the same rule.
`tests/roadmap/mul-add-lowering/F16Debug.lean` checks the rule against the rows and rejects either
fixed route on each of the four triples. The `f32` route rounds twice and is not `fusedMultiplyAdd`
([draft upstream report](upstream/llvm-aarch64-globalisel-f16-fma.md)).

Until this probe the model rounded an `f16` `@mulAdd` through `f32` at 0.17.1 too
(aarch64-linux-gnu and x86_64-linux: native `4b5b`, model `4b5c` on the first row), and fused
it on an aarch64-macos profile without `fullfp16`.

`Model.lean` checks the rows (`fmaCase`, `cpuRows`): each `fma` result is the model's for the
file's version and `fullfp16` row; the CPUs are exactly the profile's list; a row that differs
at a CPU is a `meta cpu` or `feature` row, an `f16` `fma` row whose value is the model's for
that CPU's `fullfp16`, or an operation the translator rejects (below); and the counts add up.
Every other row, so every layout, float, atomic, ordering and litmus row, is the same at each
CPU. `tests/roadmap/aarch64-abi/test_mul_add.py` runs the translator on a profile of each
target, version, `fullfp16` setting, backend and float mode and compares the emitted term.

One CPU row is not a match. Zig 0.14.1 and 0.15.2 on aarch64-linux with `outline_atomics`
order a padded `u40`/`i40` `@atomicRmw` `.Max`/`.Min` with the other signedness (for example
`rmw u40 Max 7890abcdef 8987654321` leaves `7890abcdef`). These are the padded operations the
translator rejects on every version and CPU (`PADDED_ATOMIC`; §Declared divergences), and
`Model.lean` prints them as rejected.

An aarch64 profile must have the `fp_armv8` feature (`Target.requiredFeatures`): without it
every float operation is a soft-float call, which the aarch64 rules do not describe, and the
translator rejects the profile.

## Lowering of atomics

The litmus rows show outcome sets; they do not show which instructions each ordering compiles to.
The `lower` rows do, for every atomic operation, width and ordering at every CPU of the profile.
ORD-06 rests on the standard C11-to-ARMv8 mapping, which is proved sound for RC11; these rows check
that the compiled code is at least that mapping.

`tests/roadmap/aarch64-abi/lowering.zig` exports one function per operation the compiler accepts:
`@atomicLoad` and `@atomicStore` at each ordering (`unordered` included), each `@atomicRmw`
operation at each ordering, `@cmpxchgStrong` and `@cmpxchgWeak` at each accepted pair of
orderings; on `u8`, `u16`, `u24`, `u32`, `u40`, `u64` and `u128` cells, and on `i8` to `i128` for
`.Max`/`.Min`: 581 functions. Operands and results go in registers, so the only memory accesses
besides the frame are the cell's. `observe` builds it with `-femit-asm` at the baseline and at
each CPU of `CPUS`, and writes one row per function and CPU:

```
lower <cpu> <kind> <type> <op> <orderings> <tokens>
lower baseline rmw u32 Add acq_rel L0: ldaxr:w stlxr:w cbnz>L0 ret
lower generic+outline_atomics rmw u32 Add acq_rel bl>aarch64_ldadd4_acq_rel ret
lower generic+outline_atomics helper aarch64_ldadd4_acq_rel cbz>L0 inst:38e00020 ret L0: …
```

A token is an access of the cell with the class of its data register, an encoded instruction
(`.inst`, as compiler_rt's helpers write their LSE instructions), a barrier, a branch to a numbered
label, a label, a call or a jump out, `ret` or `clrex`. Frame accesses and accesses of a global are
left out, as is every instruction that neither accesses memory nor changes control. For every
outline-atomics helper a CPU's functions call, a `helper` row records its body from compiler_rt's
assembly at the same target and CPU (built as a ReleaseSafe object; the helpers are inline
assembly, the same text in every mode).

`tests/roadmap/aarch64-abi/Lowering.lean` (Lean core only) checks every path of every row from its
entry to a `ret`. A branch back to a place already on the path is a retry and ends the path; it
must be conditional, every write between its target and it must be conditional (a store-exclusive,
a `cas`), and on the path that goes on those writes took effect. On each path:

| Rule | Accepted |
| --- | --- |
| one atomic access does the operation, after reads only | a single read or write of the cell's size (16-byte `ldp`/`stp` only with `lse2`); an exclusive pair (exclusive load, then store-exclusive); one LSE, `cas`, `casp` or `swp` instruction; a call of a checked helper |
| it took effect | a read-modify-write, a store and a strong `cmpxchg` never end with a store-exclusive whose retry branch does not follow it; a weak `cmpxchg` may, but not with a 16-byte pair; a lone exclusive load of 16 bytes is never atomic |
| acquire (`acquire`, `acq_rel`, `seq_cst`; a `cmpxchg` if either ordering has it) | the read is `ldar`, `ldapr`, `ldaxr`/`ldaxp` or an `a` variant, or a `dmb ish`/`dmb ishld` follows it |
| release (`release`, `acq_rel`, `seq_cst`) | the write is `stlr`, `stlxr`/`stlxp` or an `l` variant, or a `dmb ish` comes before it |
| RCsc (`seq_cst`; a `cmpxchg` if its success ordering is) | the read (not a store's) is `ldar`, `ldaxr`/`ldaxp` or an `a` variant (not `ldapr`/`ldapur`), or a `dmb ish` comes before it; the write (not a load's write-back) is a release, or a `dmb ish` follows it; a called helper's body passes this too |
| size | every access has the cell's size (`u24` 4 bytes, `u40` 8, `u128` 16) |
| helpers | a helper's body passes as its name says (`__aarch64_<op><bytes>_<relax|acq|rel|acq_rel>`); `cas` as a strong `cmpxchg` |

Why RCsc: RC11 forbids store buffering between `seq_cst` operations (`sb` in
`tests/roadmap/sc-order`), so a `seq_cst` write and a later `seq_cst` read of another cell must stay
in order. The model excludes that outcome too (ORD-07); the rule
checks the mapping that ORD-06 rests on. The Arm architecture orders a write before a later read
only when the write is a Store-Release and the read a Load-Acquire (`ldar`; a Load-AcquirePC `ldapr`
may be satisfied first), or when a `dmb ish` lies between them. Every operation is compiled alone and
can follow any other, so the rule asks each for its own half, and every pair of rows that passes it is
ordered:
release then RCsc acquire, or a `dmb ish` after the write or before the read. A `dmb ishld` does not
order a write before a read and does not count. A `cmpxchg`'s read is held to the rule on its
failure path too, more than RC11 needs for a weaker failure ordering; every recorded row meets it.

The check also fails on a missing, repeated or unknown row, a row of a CPU the file does not
observe, an unknown mnemonic, barrier or encoding (`ldiapp`, `ldlar`, `dmb ishst`, …), a call that
is not a checked helper, and a helper row nobody calls.

Recorded on both profiles for 0.17.1, 0.16.0, 0.15.2 and 0.14.1 at every CPU of `CPUS`. Every
row is at least the mapping except two declared divergences, printed as such and never counted as
a match; the check fails when one passes or fails with another problem.

The first (`divergentRows`): with `lse2` (aarch64-macos-none's `baseline` `apple_m1`,
`apple_m1-fullfp16` and `apple_m1+outline_atomics`; no aarch64-linux-gnu CPU of `CPUS` has it) a
`seq_cst` 16-byte load is `ldp` then `dmb ish`. The barrier orders the read before later accesses,
but nothing orders it after an earlier `seq_cst` store, which is a bare `stlr` for 1 to 8 bytes:
`@atomicStore(u64, &x, 1, .seq_cst)` then `@atomicLoad(u128, &y, .seq_cst)` can show store buffering,
which `seq_cst` excludes
([architecture-audit/2026-12-14-sc-load-128-lse2.md](architecture-audit/2026-12-14-sc-load-128-lse2.md),
[upstream draft](upstream/sc-load-128-lse2.md)). The translator rejects that operation
(`SEQ_CST_LOWERING`, `Dialect.scLoad16ViaLdp`): an `@atomicLoad` with `.seq_cst` on a 16-byte cell
for an aarch64 CPU with `lse2`, or for an aarch64 profile without CPU features, whether or not a
`seq_cst` store precedes it (conservative). `.acquire` and `.monotonic` 16-byte loads are accepted
(`ldp` then `dmb ishld`, or `ldp`). The divergence stays declared: the lowering is unchanged, only
no translation contains it.

The second (`divergentHelpers`): with `outline_atomics` and without `lse` (aarch64-linux-gnu
`generic+outline_atomics`), a 16-byte `cmpxchg` calls `__aarch64_cas16_*`, whose fallback returns
an unpaired `ldaxp` when the comparison fails
([architecture-audit/2026-12-08-outline-cas16-torn-read.md](architecture-audit/2026-12-08-outline-cas16-torn-read.md),
[upstream draft](upstream/outline-cas16-failure-read.md)). The translator rejects that operation
(`OUTLINE_ATOMIC`, `Dialect.cas16ViaHelper`): a `@cmpxchgStrong` or `@cmpxchgWeak` on a 16-byte
cell for an aarch64 CPU with `outline_atomics` and without `lse` (`lse2` does not lift it: it makes
`ldp`/`stp` single-copy atomic, not an exclusive pair without its store-exclusive), or for an
aarch64 profile without CPU features. The divergence stays declared: the lowering is unchanged,
only no translation contains it. `tests/roadmap/aarch64-abi/test_outline_atomics.py` exports
`outline_cas16.zig` (every `cmpxchg`, load, store and RMW on the 16-byte cells and 8-byte
controls) with each recorded version at eight CPUs and checks that exactly those `cmpxchg`s and the
`seq_cst` loads of the first are rejected; its designated mutants are in `outline_mutants.py`.

`tests/roadmap/aarch64-abi/test_lowering.py` checks the tokens the driver reads from LLVM
assembly, that the recorded files pass with exactly the declared divergences, that each weakened
row fails with its rule (an acquire or release dropped, an RCpc or only trailing-fenced `seq_cst`
read, a `seq_cst` write fenced only before, a `seq_cst` call of a helper that is not RCsc, `ldp`
without `lse2`, a store-exclusive without its retry, a stale divergence, …) and that the
designated mutants `lowering-*-unchecked` of the check are killed.

## Per-profile observations (every recorded Zig version, ReleaseSafe)

The two expected files differ only in these lines:

| Observation | aarch64-linux-gnu | aarch64-macos-none |
| --- | --- | --- |
| CPU | `generic` | `apple_m1` |
| `lse`, `lse2`, `rcpc`, `fullfp16` | 0 (LL/SC loops; `outline_atomics` 0) | 1 |
| `f16` `@mulAdd` (`fma` rows) | through `f32` up to 0.16.0; the `f16` result from 0.17.1 | the `f16` result |
| `cpu` rows | 3 CPUs | 4 CPUs |
| `c_longdouble` | f128: size 16, align 16, 128 bits | f64: size 8, align 8, 64 bits |

Both profiles share the rest:

- Integers use the x86_64 rules (`intSize`/`intAlign`). `u24` is 4/4, `u40` is 8/8, and
  `u65`, `u96`, `u128` and `i128` are 16/16.
- `f80` is 16/16 with 80 value bits, and `f128` is 16/16.
- Vector images are identical to L09's recorded aarch64-macos file.
- The NaN of an invalid operation is positive (`7fff8…`/`7fffc…`). The model allows it; the
  x86_64 reference gives a negative NaN for f16…f80.
- Subnormal rounding and conversions are as the model predicts.
- Atomics are accepted up to 128 bits and the cache line is 128 bytes.

## Translation

Each profile's facts are a row of `Target.qualified`: 64-bit little-endian pointers, the
integer and float layouts of `Zig.intSize`/`Zig.intAlign` (the layout tables above),
`c_longdouble` (`f128` on aarch64-linux-gnu, `f64` on aarch64-macos-none), the float rules
(`FloatRules.aarch64`, premise MTH-04, [floats.md](floats.md#targets)) and 128-bit atomics. The
two rows differ in `c_longdouble`. An `f16` `@mulAdd` follows the profile's `fullfp16` feature
and Zig version (§`@mulAdd` and other CPUs), not the row. Both differ from x86_64 in `f80` (soft
float) and in `f32`/`f64` `@mulAdd` (fused). The declared divergences above stay outside every
translation: a noncanonical `f80` operand is `.unspecified`, the pre-0.16.0 `@sqrt` is the
`f64`-precision helper, and a padded `cmpxchg` or `.Max`/`.Min` is rejected.

The examples are translated, built and differentially tested natively on both hosts
(`scripts/check.sh`); aarch64-linux AIR differs from the x86_64-linux goldens only where
`tests/golden/<version>/<ex>/air-linux-aarch64/` and `Gen-linux-aarch64.lean` say so.

## Scope

Not covered:

- other modes (ReleaseFast: [build-modes.md](build-modes.md));
- `compiler-rt` float mode, libm and the float operations not listed above;
- vector float arithmetic;
- weak orderings (`monotonic` message passing, relaxed store buffering): outcomes are
  allowed, not forced, so nothing deterministic can be recorded; the model's weak-memory
  semantics is in `ZigLean/Conc/WeakCas.lean` (`docs/weak-cas.md`);
- the lowering of atomics at CPUs other than `CPUS`, and of atomics on `bool`, enum, pointer and
  float cells (§Lowering of atomics covers the integer cells);
- the futex cases listed as not probed in §Futex;
- the `-mcpu` features other than those of the profile's `CPUS` (§`@mulAdd` and other CPUs).
  A profile with another feature set is translated by the same rules, without a native
  observation of that set. The [single-feature sweeps](architecture-audit/unprobed-cpu-feature-sets.md)
  record changes to atomic lowering and do not qualify complete CPU profiles;
- other Zig versions. A new version needs its own `expected/<version>/` files; without them
  `compare` reports `excluded`, and the translator rejects its aarch64 AIR;
- programs linked with libc on aarch64-linux: `f128` `long double` libcalls then resolve to
  glibc, not compiler_rt. The translator rejects those `f128` ops unless `--assume-no-libc`
  ([floats.md](floats.md#targets)); a `link_libc` profile fact is a follow-up.
