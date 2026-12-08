# Soundness finding: the value of a held `os_unfair_lock` word (THR-06)

Class: SOUNDNESS (the model gives a definite value where native macOS gives another). Status:
open; the contract is premise THR-06, so its change is a maintainer decision. Severity: latent
(see "Reachability"). Found by the native rows of [PR959](https://github.com/riventic/air2lean/pull/959)
(`tests/roadmap/aarch64-abi/futex.zig`, [aarch64-abi.md](../aarch64-abi.md#os_unfair_lock)).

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
false. The model's value
follows from the definition of `osUnfairLockC`; this program has no committed translation, so
the value was read from the definition, not from a kernel run.

## Reachability

- Only a macOS translation of Zig 0.14.1 or 0.15.2 selects `DarwinImpl`. Zig 0.16.0 and 0.17.1
  declare the three functions and do not call them from `Thread.Mutex` or the `Io` mutexes.
- The program must read the lock word itself. std's `DarwinImpl` does not: it only passes the
  word's address to the three C functions.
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

## Not checked

- `unfair lock_recursive` is `signal9` natively (the C library ends the process). In the
  contract a second `lock` by the holder fails its `cmpxchg` and waits at the futex. Whether the
  model can then report a normal end of the program where the native process is killed (other
  threads finish, the waiting thread is never joined) was not run.
- `unfair ulock_wait_contended` / `ulock_wake_contended` (`-EDOM`) are the known gap of a
  `COMPARE_AND_WAIT` ulock at a `Thread.Mutex` word (STD-06,
  [soundness-2026-10-14.md](soundness-2026-10-14.md), S6 finding 4).
