# Soundness finding: the value of a held `os_unfair_lock` word (THR-06)

Class: SOUNDNESS (the model gives a definite value where native macOS gives another). Status:
closed by premise OSL-01's implementation (section "Resolution"; THR-06 is deleted). Severity:
latent (see "Reachability"). Found by the native rows of [PR959](https://github.com/riventic/air2lean/pull/959)
(`tests/roadmap/aarch64-abi/futex.zig`, [aarch64-abi.md](../aarch64-abi.md#os_unfair_lock)).
Both the counterexample and a second consequence (a recursive lock that returns) were run in
the model and natively (section "Probe runs").

## Finding

On macOS, std's `Thread.Mutex.DarwinImpl` (Zig 0.14.1 and 0.15.2) calls
`os_unfair_lock_lock`/`_unlock`/`_trylock` on `oul: c.os_unfair_lock`. The translator binds the
three calls to THR-06's contract (`osUnfairLockC`, `osUnfairUnlockC`, `osUnfairTryLockC`,
`ZigLean/Conc/Call.lean`). The contract models the lock word as `0` (free) or `1` (held):
the lock is an acquire `cmpxchg` 0 → 1, and the proofs fix the held value
(`Proofs/Threadsync/Variant.lean`, macOS: `mutexC = 1`).

Natively the word of a held lock is the owner's Mach port name
(`pthread_mach_thread_np(pthread_self())`), and that name with the no-waiters bit clear while
another thread blocks in the lock. The committed rows, the same for Zig 0.14.1, 0.15.2, 0.16.0
and 0.17.1 on aarch64-macos (`tests/roadmap/aarch64-abi/expected/<version>/aarch64-macos-none-ReleaseSafe.txt`):

| Row | Native | Contract |
| --- | --- | --- |
| `unfair word_free` | `0` | `0` |
| `unfair word_held` | `port` | `1` |
| `unfair word_contended` | `port&~1` | `1` |
| `unfair word_released` | `0` | `0` |

Counterexample (Zig 0.15.2, macOS translation):

```zig
var m: std.Thread.Mutex = .{};

export fn heldWord() u32 {
    m.lock();
    defer m.unlock();
    return m.impl.oul._os_unfair_lock_opaque;
}
```

The model returns `1`: `osUnfairLockC` stores `1`, and the load reads the word. Natively the
function returns the calling thread's port name (the rows above; `0x103` in the run that
recorded them, `0x102` while contended). A proof of `heldWord() = 1` would be accepted and is
false. Both values were run (section "Probe runs"): the translated `heldWord` returns `1` under
every schedule the run enumerated; natively it returns `0x103`, the calling thread's port name.

A second consequence of the same contract is in section "Probe runs": a write of the held word
turns a recursive lock, which the C library ends with `SIGKILL`, into a normal return in the
model.

## Reachability

- Only a macOS translation of Zig 0.14.1 or 0.15.2 selects `DarwinImpl`. Zig 0.16.0 and 0.17.1
  declare the three functions and do not call them from `Thread.Mutex` or the `Io` mutexes.
- The program must read (or, for the recursive-lock consequence, write) the lock word itself.
  std's `DarwinImpl` does not: it only passes the word's address to the three C functions.
- The committed proofs over the macOS translation (`Proofs/Threadsync/ThreadMutex.lean`, its
  `DarwinImpl` blocks) state the lock protocol and results that do not expose the word, so their
  statements do not depend on the held value being `1` as a program-visible fact. Their
  invariants do use `mutexC = 1` internally.
- The Linux translations select `FutexImpl`, whose word values (`0`, `1`, `3`) are std's own
  code, translated, not a contract.

## Options

1. **The held word is not readable by the program (fail closed).** The memory already records
   which mutex words are held (`Mem.mutexHeld`, used by `Thread.mutexOwnerCheck`). A program
   access to a held `os_unfair_lock` word other than through the three contract functions is
   `.illegal`. The model then never shows `1` to a program; where native code reads the port
   name, the model says `.illegal`: a conservative over-approximation, to be documented in
   THR-06. A load of a whole struct that contains a held mutex reads the word too and is
   `.illegal` with it (natively it copies the port name; copying a held mutex is a program
   error). The contract's internal `0`/`1` stays, so the committed `DarwinImpl` proofs are
   re-walked only where a rule for the load changes.
2. **The held value is the owner's name.** The contract stores a value `name t ≠ 0` that
   depends on the owning thread (and clears a bit under contention), with `name` a parameter of
   the target that proofs cannot evaluate. This is closer to the C library, needs a new assumed
   fact (port names are nonzero and distinct per live thread), and re-states every `DarwinImpl`
   invariant over `name` in place of `mutexC`.
3. **Reject the read in the translator** (a field access of `_os_unfair_lock_opaque` outside
   std). Rejected: it is a per-name special case, and a pointer cast reaches the word without
   naming the field.

Recommendation: option 1. It needs no new assumed fact and removes the definite wrong value.
THR-06's statement gains one sentence ("the value of a held word is not modelled; a program
access to it is `.illegal`"), which is a premise change and so the maintainer's decision.

Option 1 also covers the second consequence (`kidReleased` below): its store to the held word
becomes `.illegal`. Option 2 alone does not: with an owner name in the word, the program's store
of `0` still lets the holder's second `cmpxchg` succeed, unless the contract's lock also ends the
run when the word already names the caller (the C library's check).

## Probe runs

Run 2026-12-08 on main f188aeaec, aarch64-macos (Apple M1 host). No model, premise, statement or
proof was changed. The program is one file, `thr06_probe.zig`; every function below is an
`export` of it, and `Shared` is

```zig
const Shared = struct {
    m: std.Thread.Mutex = .{},
    locked: std.atomic.Value(u32) = .init(0),
};

/// Locks `s.m` once, says so, and locks it again.
fn recursive(s: *Shared) void {
    s.m.lock();
    s.locked.store(1, .release);
    s.m.lock();
}
```

| Export | Body |
| --- | --- |
| `heldWord` | the counterexample above |
| `selfRecursive` | `self_m.lock(); self_m.lock(); return 1;` (a global mutex, one thread) |
| `joinRecursive` | `var s: Shared = .{};` spawn `recursive(&s)`; `t.join(); return 1;` |
| `kidRecursive` | `var s: Shared = .{};` spawn `recursive(&s)` and drop the handle; spin until `s.locked` is 1; nap 50 ms (`Thread.Futex.timedWait` on a word that stays 0); `return 1` |
| `kidNoNap` | `kidRecursive` without the nap |
| `kidGlobal` | `kidNoNap` over a global `Shared` (passed through a helper's pointer parameter) |
| `napOnly` | the nap alone, `return 1` |
| `kidReleased` | spawn `recursive(&s)` and keep the handle; spin until `s.locked` is 1; nap 50 ms; store `0` (release) to `s.m.impl.oul._os_unfair_lock_opaque` through a `*std.atomic.Value(u32)`, `Thread.Futex.wake` it, join; `return 1` |

(`spawn` is `std.Thread.spawn(.{}, …)`; a failed spawn returns 2.)

**Model.** Export with the patched compiler (`scripts/zig-air.sh 0.15.2`), as
`scripts/fixture-exports.py` does on macOS (the `xcrun` shim):
`ZIG_AIR_JSON_FILTER="thr06_probe.,atomic.Value(u32).,<the lines of examples/threadsync/filter>"
zig build-obj -fno-emit-bin -OReleaseSafe -fno-error-tracing -target aarch64-macos -mcpu=apple_m1
thr06_probe.zig`; translate with `air2lean <dir> --namespace Thr06Probe --prefix thr06_probe.`
(the translator of f188aeaec). `Thread.Mutex.lock`/`unlock` translate to one call of
`Zig.osUnfairLockC`/`Zig.osUnfairUnlockC`, as in the committed
`Proofs/Threadsync/Gen/V0_15_2/H_64617277696e/Gen.lean`. Each export ran under
`Zig.Sched.runTrace ⟨.any, .available⟩ dispatch 400 o f (mem0 .fresh)` (`#eval`, `lake env lean`
under `scripts/build-guard.py`) for (a) every oracle prefix of up to 14 choices, each choice
over all its options and the rest 0 (at most 3000 runs), and (b) 300 pseudo-random oracles. The
distinct results:

| Export | Model, every schedule | Native, `exit(f())` in a forked child, 200 runs | Class |
| --- | --- | --- | --- |
| `heldWord` | `1` (6 prefixes, 300 oracles) | `0x103` = the caller's port name (every run) | the finding above |
| `selfRecursive` | `.deadlock` (18 prefixes) | `signal9` 200/200 | conservative: an error where native is killed |
| `joinRecursive` | `.deadlock` (17 prefixes) | `signal9` 200/200 | conservative |
| `kidRecursive` | `.illegal`, or out of fuel where `main` spins and the kid never runs (833 prefixes) | `signal9` 200/200 | conservative |
| `kidNoNap` | `.illegal` or out of fuel (609 prefixes) | `exit1` 153, `signal9` 47 | conservative |
| `kidGlobal` | `.illegal` or out of fuel (609 prefixes) | `exit1` 132–137, `signal9` 63–68 (two series) | conservative |
| `napOnly` | `1` | `exit1` 200/200 | match (the nap is no error) |
| `kidReleased` | `1`, or out of fuel (937 prefixes); every one of 300 oracles `1` | `signal9` 200/200 | **soundness: a value where native is killed** |

The new counterexample, exactly as run:

```zig
pub export fn kidReleased() u32 {
    var kid: Shared = .{};
    var nap = std.atomic.Value(u32).init(0);
    const t = std.Thread.spawn(.{}, recursive, .{&kid}) catch return 2;
    while (kid.locked.load(.acquire) == 0) {}
    std.Thread.Futex.timedWait(&nap, 0, 50 * std.time.ns_per_ms) catch {};
    const word: *std.atomic.Value(u32) = @ptrCast(&kid.m.impl.oul._os_unfair_lock_opaque);
    word.store(0, .release);
    std.Thread.Futex.wake(word, 1);
    t.join();
    return 1;
}
```

Why each model result:

- A second `lock` by the holder fails its `cmpxchg` (the word is `1`) and sleeps at the word
  (`osUnfairLockTry`). With no other runnable thread the run is `.deadlock` (`selfRecursive`;
  `joinRecursive`, whose `main` waits in the join). A spurious return retries and sleeps again.
- `main` cannot end while the kid sleeps: `main`'s end checks that it consumed every handle
  (`checkJoinedByChild 0`, `ZigLean/Conc/Sched.lean` §Ends), so a dropped `std.Thread` handle is
  `.illegal` (`kidRecursive`, `kidNoNap`, `kidGlobal`). That check, not the lock, is what makes
  these runs errors; natively a dropped handle is no error (`kidNoNap` exits normally when
  `main` wins the race). `Thread.detach` is admitted only for Zig 0.16.0, which does not select
  `DarwinImpl`, so no 0.14.1 or 0.15.2 program can end `main` while a thread sleeps in a
  recursive lock.
- So for a program that does not write the word, the answer to "a normal end where the native
  process is killed" is no. This follows from the definitions; it was run only for the programs
  above. The holder's second lock never returns, because no thread but the holder can unlock
  (`Thread.mutexOwnerCheck`). The program can neither join that thread nor end without joining
  it. Any store that covers the word counts as a write of the word, for example a plain store
  that re-initialises the struct holding a held mutex.
- With a write to the word it does: `kidReleased`'s store of `0` and wake let the sleeping
  holder's retried `cmpxchg` succeed, the kid returns, the join returns, and `main` returns `1`.
  Natively the kid's second `os_unfair_lock_lock` finds its own port name in the word and the
  C library kills the process before `main`'s nap ends (200 of 200 runs). A proof that
  `kidReleased` returns `1` when it returns would be accepted and is false. It needs the
  program to write the held word, so it is the same root as the finding above (the contract's
  held word is a program-visible `1`, and the contract has no recursion check), with the same
  reachability (a program that accesses the word itself).

Native harness: `native.zig` imports `thr06_probe.zig` as a module, built with the stock
0.15.2 (`zig-aarch64-macos-0.15.2`, as `tests/roadmap/aarch64-abi` takes it) `build-exe
-OReleaseSafe -target aarch64-macos`; it prints `heldWord()` beside
`pthread_mach_thread_np(pthread_self())`, then runs each other export in a forked child that
calls `exit(f() & 0xff)` and prints the child's `waitpid` status as `exit<code>` or
`signal<number>`. Every run is bounded by `timeout 30`; none timed out.

Not kept as a fixture: no fixture runs a macOS translation in the model beside a native macOS
run (the `aarch64-abi` rows are native only, the Threadsync macOS case has no `#eval` runner),
so the programs and results stay in this note. A fixture belongs with the fix (option 1), as its
negative tests: `heldWord` and `kidReleased` `.illegal`.

## Resolution

Premise OSL-01 (maintainer decision on PR437) replaces THR-06: no literal held value, a free
word `0`, recursive locking and foreign unlocks outside the contract. Its implementation follows
option 1 in effect, through the general model-handle mechanism instead of a per-access check:

- A word in use holds the four bytes of the model handle `.unfairLock` (`Zig.unfairHeld`,
  `ZigLean/Mem/Thread.lean` §`os_unfair_lock`). No program value equals them, so a load, an RMW,
  a futex compare or a copy of the word throws `.unspecified`, and a partial-correctness proof
  must exclude that outcome. A free word is the integer `0`.
- `heldWord`: refuted in the model. `tests/roadmap/sep-full/UnfairWordCX.lean` proves
  (kernel-checked) that locking and reading the word ends `.unspecified` (`held_load`,
  `held_atomic`) and never returns `1` (`held_ne_one`); `tests/review/MutexOwner.lean` runs the
  translated 0.15.2 `DarwinImpl` (`Thread.Mutex (macOS): held word`).
- `kidReleased`, `selfRecursive`, `joinRecursive`: a lock whose try fails checks recursion
  first (`Thread.unfairRecursionCheck`): the holder's second lock is `.illegal`
  (`recursive_illegal`), before it could sleep. A program store of `0` over the held word
  before the holder's second lock lets that lock succeed, as natively (the C library then finds
  `0` too). A store of other bytes, or of `0` followed by the old holder's unlock, is `.illegal`
  at the next try or unlock (`stray_unlock_illegal`): the store itself is not flagged.
- Native rows: `tests/roadmap/aarch64-abi/Futex.lean` runs the model's calls for every `unfair`
  row of the four versions: `trylock_*`, `word_free`, `word_released`, `control` match;
  `word_held`, `word_contended` are the model's `.unspecified` (opaque, not a match); the three
  misuses are `.illegal` where native is `signal9`
  ([aarch64-abi.md](../aarch64-abi.md#os_unfair_lock)).
- The mutex contract is proved from these operations (`DarwinMutexCode.impl`,
  `ZigLean/Sep/Full/ThreadMutex.lean`); client statements are unchanged.

## Not checked

- `unfair ulock_wait_contended` / `ulock_wake_contended` (`-EDOM`) are the known gap of a
  `COMPARE_AND_WAIT` ulock at a `Thread.Mutex` word (STD-06,
  [soundness-2026-10-14.md](soundness-2026-10-14.md), S6 finding 4).
