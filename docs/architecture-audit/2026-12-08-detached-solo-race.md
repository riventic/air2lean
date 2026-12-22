# Soundness finding: the race check is skipped after `Thread.detach` (MM-14, C07)

Class: SOUNDNESS (the model reports no error where the native program has a data race, which
Zig makes illegal behaviour). Status: fixed in the model (`Mem.solo`, `ZigLean/Mem/Basic.lean`);
no premise or statement changes. Found by the C07 lane while it ran the translated
`detached.detachGlobal` (`tests/roadmap/detached-threads`) under a caller that reads `slot` after
the detach.

## Finding

`recordAccess` skips the race scan while only `main` can run (`raceCheck`, MM-14): `Mem.solo`
held when the current thread is `main` and every thread record is `joined`. The skip is sound
only if each consumed record merged that thread's clock into `main`'s, as `Thread.join` does.
Two steps consume a record without the merge and mark it `released`:

- `Thread.detach` (STD-03, `ZigLean/Mem/Thread.lean`): `joined := true, released := true`, no
  clock change (`detach_clocks`);
- a Linux `clone` thread's exit (`Os.markExited`, `ZigLean/Os/Thread.lean`): the same flags.

So after a detach `Mem.solo` held while the detached thread still ran (or had run) with accesses
concurrent with `main`'s, and `main`'s next access was not checked against them.

Counterexample (Zig 0.16.0, the retained translation `tests/roadmap/detached-threads/Detached/Gen.lean`):

```zig
var slot: u32 = 0;
fn writeSlot(v: u32) void { slot = v; }
export fn detachGlobal(v: u32) u32 {
    const w = Thread.spawn(.{}, writeSlot, .{v}) catch return 0;
    w.detach();
    return 7;
}
// caller (the witness `globalReader`): detachGlobal(5); a stop; then read `slot`
```

Under the schedule where the worker runs at `main`'s stop (`pick [0, 1]`), the worker's
non-atomic write of `slot` and `main`'s later non-atomic read have no happens-before edge.
Before the fix the run returned `ok 5`; natively it is a data race. After the fix it is
`.illegal` (kernel-checked: `global_read_races`, `tests/roadmap/detached-threads/Detached/Witness.lean`).
The schedule where `main` reads first (`pick []`) gives `ok 0` both before and after: no race
was explored on it, since the worker never runs before `main`'s end.

## Fix

`Mem.solo` counts a record as joined only when it is `joined` and not `released`:

```lean
def Mem.solo (m : Mem) : Bool := m.current == 0 && m.threads.all fun r => r.joined && !r.released
```

The change only makes `raceCheck` scan in more memories, so it can only add `.illegal` results
(fail closed); every outcome where the scan was right before is unchanged, as `raceAt` decides
the same way. The cost: after a detach or a `clone` thread's exit, `main`'s accesses are scanned
(quadratic in the number of accesses, the MM-14 cost without the skip).

## Reachability

Every program that detaches a thread (0.16.0, the only version where `Thread.detach` is
qualified) and then lets `main` access memory that the detached thread accessed, and every
translated OS-thread program whose `main` goes on after a `clone` thread's exit. No committed
proof covered such a program: `Proofs/Models/Detach/Worker.lean`'s `main` makes no access after the
detach, and the full-state proofs reason with `raceAt` (`NoRace`), not with the skip.

## Mutant

The designated C07 mutant `not-released` (`tests/roadmap/detached-threads/mutations.py`) makes
the detach consume the handle as a join would, without `released`. The fixed `Mem.solo` then
counts the running thread as joined and skips the scan, as the old definition did for a detached
thread. The fixture check (`tests/roadmap/detached-threads/check.sh`) rebuilds the witnesses
against it and requires `global_read_races` to fail.
