import ZigLean.Mem.Thread

/-!
# The word of a held `os_unfair_lock` has no program value (OSL-01; audit 2026-12-08)

The audit `docs/architecture-audit/2026-12-08-os-unfair-lock-word.md` found that THR-06's model
stored `1` in a held `os_unfair_lock` word, so a proof that `heldWord` (lock, read the word)
returns `1` was accepted, while natively the word holds the owner's Mach port name. Under OSL-01
the model writes the opaque bytes of the model handle `.unfairLock` (`Zig.unfairHeld`) while the
lock is in use, and only the three C functions read them (`ZigLean/Mem/Thread.lean`, §os_unfair_lock).

Each theorem runs the memory operations the translator binds (`Thread.unfairTryAt`,
`Thread.unfairRecursionCheck`, `Thread.mutexOwnerCheck`, `Thread.unfairReleaseAt`) on one word
from the empty memory:

* `held_load`, `held_atomic`: a plain or atomic load of the held word throws `.unspecified`,
  so `held_ne_one` refutes the counterexample: the run never returns `1` (nor any value), and a
  partial-correctness proof must exclude `.unspecified` (`ZigLean/Conc/Logic.lean`).
* `free_zero`, `released_zero`: a free word reads `0`, before the lock and after the unlock
  (OSL-01: zero iff free; the native rows `unfair word_free`, `unfair word_released`).
* `recursive_illegal`: a second lock by the holder is `.illegal` (the C library kills the
  process; the audit's `kidReleased`, `selfRecursive`).
* `stray_unlock_illegal`: an unlock after the program overwrote the held word with `0` is
  `.illegal` (outside OSL-01).

Kernel-checked; the expected axioms are `propext`, `Classical.choice`, `Quot.sound` at most. Run
under build-guard after the changed module build:
  lake env lean tests/roadmap/sep-full/UnfairWordCX.lean
-/

deriving instance DecidableEq for Except

namespace Zig.UnfairWordCX

open Zig

/-- A zeroed heap word, then `k` on it. -/
def onWord {α} (k : Ptr → MemM α) : Option (Except Error α) :=
  (((do let p ← alloc .heap 4 4; store 4 p (0#32); k p) : MemM α).run {}).run.map (·.map Prod.fst)

/-- One `os_unfair_lock_lock` try that reads the newest bytes. -/
def lock (p : Ptr) : MemM Bool := Thread.unfairTryAt 0 p

/-- `os_unfair_lock_unlock` without the wake. -/
def unlock (p : Ptr) : MemM Unit := do Thread.mutexOwnerCheck p; Thread.unfairReleaseAt 0 p

theorem free_zero : onWord (fun p => load (BitVec 32) 4 p) = some (.ok 0) := by decide +kernel

theorem lock_free : onWord lock = some (.ok true) := by decide +kernel

/-- **The held word has no value**: a plain load throws `.unspecified`. -/
theorem held_load :
    onWord (fun p => do let _ ← lock p; load (BitVec 32) 4 p) = some (.error .unspecified) := by
  decide +kernel

/-- An atomic load of the held word throws `.unspecified` too. -/
theorem held_atomic :
    onWord (fun p => do let _ ← lock p; Zig.atomicLoadAt (n := 32) 0 .acquire 4 p) =
      some (.error .unspecified) := by
  decide +kernel

/-- **The counterexample is refuted**: no run of `heldWord` returns `1`. -/
theorem held_ne_one : onWord (fun p => do let _ ← lock p; load (BitVec 32) 4 p) ≠ some (.ok 1) := by
  rw [held_load]; simp

theorem released_zero :
    onWord (fun p => do let _ ← lock p; unlock p; load (BitVec 32) 4 p) = some (.ok 0) := by
  decide +kernel

/-- A second lock by the holder fails its try and is `.illegal` at the recursion check. -/
theorem recursive_illegal :
    onWord (fun p => do
      let _ ← lock p
      if ← lock p then pure () else Thread.unfairRecursionCheck p) = some (.error .illegal) := by
  decide +kernel

theorem stray_unlock_illegal :
    onWord (fun p => do let _ ← lock p; store 4 p (0#32); unlock p) = some (.error .illegal) := by
  decide +kernel

end Zig.UnfairWordCX

#print axioms Zig.UnfairWordCX.free_zero
#print axioms Zig.UnfairWordCX.held_load
#print axioms Zig.UnfairWordCX.held_atomic
#print axioms Zig.UnfairWordCX.held_ne_one
#print axioms Zig.UnfairWordCX.released_zero
#print axioms Zig.UnfairWordCX.recursive_illegal
#print axioms Zig.UnfairWordCX.stray_unlock_illegal
