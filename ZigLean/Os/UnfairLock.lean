import ZigLean.Conc.Call

/-!
# macOS `os_unfair_lock_lock`, `os_unfair_lock_unlock`, `os_unfair_lock_trylock` (premise OSL-01)

Std's `Thread.Mutex.DarwinImpl` (Zig 0.14.1, 0.15.2) is three wrappers over these libc calls; the
translator cuts the call graph at the `extern "c"` symbols and calls the definitions below. The
declarations in `lib/std/c/darwin.zig` are the same in 0.16.0 and 0.17.1, whose std does not call
them. Each call is the lock's contract over the operations of `ZigLean/Conc/Call.lean`
(§`os_unfair_lock`) on the word's four bytes, with the acquire and the release edge of OSL-01;
`ZigLean/Sep/Sync/LockRules.lean` has the rules of the operations and
`ZigLean/Sep/Std/ThreadMutex.lean` those of the calls. A misuse (a recursive lock, an unlock by a
thread that does not hold the lock, a word that the program overwrote while the lock was in use)
is `.illegal`: natively the C library ends the process. No call ticks.
-/

namespace Zig
namespace Os
namespace Darwin

variable {Tgt : Type}

/-- `os_unfair_lock_lock(lock: *os_unfair_lock) void`: tries until it holds the lock
(`osUnfairLockTry`: an acquire try, else the recursion check and a sleep while the lock is in
use). -/
def os_unfair_lock_lock (p : Ptr) : ConcM Tgt Unit := do
  let _ ← (loop (osUnfairLockTry p) id : CM Tgt Unit Bool).run' ()

-- A model that holds a loop is in the kernel-run set (`ZigLean.SimpAttr`).
attribute [zig_run] os_unfair_lock_lock

/-- `os_unfair_lock_unlock(lock: *os_unfair_lock) void`: the owner check
(`Thread.mutexOwnerCheck`), the release of the word to `0` (`osUnfairReleaseC`), then a wake of one
waiter. -/
def os_unfair_lock_unlock (p : Ptr) : ConcM Tgt Unit := do
  mutexOwnerCheck p
  (osUnfairReleaseC p : CM Tgt Unit Unit).run' ()
  futexWakeAt p 1

/-- `os_unfair_lock_trylock(lock: *os_unfair_lock) bool`: one acquire try (no recursion check: the
C function returns `false` to the holder). -/
def os_unfair_lock_trylock (p : Ptr) : ConcM Tgt Bool :=
  (osUnfairTryC p : CM Tgt Unit Bool).run' ()

end Darwin
end Os
end Zig
