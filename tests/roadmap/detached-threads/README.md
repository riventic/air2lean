# C07: detached threads

`detached.zig` has a worker `writeSlot(v)` that stores `v` in the global `slot`, a reader
`readLocal(p)` that copies `p.*` to the global `sink`, and three exports:

- `detachGlobal(v)`: spawns `writeSlot(v)`, detaches it, returns 7;
- `detachStack(v)`: spawns `readLocal(&x)` for its local `x`, detaches it, returns 7 (the reader
  can outlive the frame);
- `joinAfterDetach(v)`: spawns `writeSlot(v)`, detaches it, then joins the consumed handle.

Model (`ZigLean/Conc/Detach.lean`, premises STD-03 and THR-10): `Thread.detach` is the hand
model `Zig.detachC` (versions and targets below). It consumes the handle (`joined`)
without a happens-before edge (`released`). After `main`'s end the detached threads run on until the
process exits (`Sched.tail`): an error in such a turn is an error of the run.

| Acceptance | Evidence |
|---|---|
| A detached thread runs on its own; `main` may end without joining it | `detachGlobal_safe` / `detachGlobal_result` (`Detached/Global.lean`): on the translated code, for every placement, schedule and fuel, no run errs, and a run that ends returns 7 with the worker's handle consumed. `main` hands `slot` to the worker at the spawn (`FOwned.fork`); the worker keeps it. |
| A detached thread cannot retain freed stack data | `stack_read_after_exit` (`Detached/Witness.lean`): a caller of `detachStack` that goes on lets the reader run after the frame exit, and the read of the dead block is `.illegal`; `stack_read_after_main`: also when `main` ended before it; `stack_main_ends_first`: only the process exit prevents it. `freed_at_end_illegal` (`Runtime.lean`): an access that a detached thread can make only after `main`'s end is found. The race with the frame exit itself: `stack_read_before_exit` (`Runtime.lean`, hand-written; the translated `detachStack` has no stop between the spawn and the frame exit). |
| The detach spends the right to join | `detachGlobal_every` (`Detached/Rights.lean`): the same program by the general rules of `ZigLean/Sep/Sync/ForkJoin.lean`, without a protocol of its own. The worker keeps its part for ever, also after `main`'s end. |
| A detached handle cannot be joined | `join_after_detach_illegal` (`Detached/Witness.lean`): the translated join of a detached handle is `.illegal`. `joinAfterDetach_rejected` (`Detached/Rights.lean`): the rules have no walk of it. |
| A joined thread's stack is gone | `joined_stack_illegal` (`Runtime.lean`): `main` joins a worker and reads the worker's local through a published address, `.illegal` on every schedule. |
| A detached thread's accesses stay concurrent with `main`'s | `global_read_races` (`Detached/Witness.lean`): a read of `slot` by `main` after the worker wrote it is a race, `.illegal`. Before the fix of `Mem.solo` this ran without error ([audit note](../../../docs/architecture-audit/2026-12-08-detached-solo-race.md)). |
| Every version and target | `targets.py` (below). |

`Runtime.lean` holds hand-written programs, run over every schedule where the theorem or a `#guard`
after it says `every` or `exactly`:

| Rule | Theorems |
|---|---|
| A thread that the spawn happened before may join or detach | `moved_ok`, `movedDetach_ok`, `hand_over_acq_rel_ok` |
| A handle passed on without an edge (`monotonic`) is not usable | `hand_over_relaxed_illegal` |
| A handle is consumed once | `join_twice_illegal`, `join_after_detach_illegal`, `detach_after_join_illegal`, `detach_twice_illegal`, `both_join_illegal`, `both_join_sleeper_illegal`, `join_and_detach_illegal`, `detach_while_joined_illegal` |
| No thread joins itself, and no circle of threads joins | `self_join_illegal`, `circle_illegal` |
| `main` may not end with a handle that nobody consumed, whoever spawned the thread, unless a detached thread still runs | `unjoined_illegal`, `child_leak_illegal`, `lost_illegal`; `detached_ok`, `held_by_detached_ok` |
| If a detached thread still runs when `main` ends, every thread that is left runs on until the process exits, detached or not | `freed_at_end_illegal`, `stack_read_after_main`, `undetached_beside_detached_illegal` |
| A free needs an edge from the joiner of the thread that used the block | `free_unordered_illegal` |
| Any thread that the spawns of an `Io.Group`'s tasks happened before may await or cancel it | `other_awaits_ok`, `other_awaits_deferred_ok`, `await_ordered_ok`, the guards of `mixedGroup`; `await_unordered_illegal` |
| A group has one awaiter, and none of its tasks awaits it | `two_awaiters_illegal`, `inside_task_illegal`, `inside_task_awaited_illegal` |
| A use of a group after a whole await needs an edge from its end | `reuse_ordered_ok`; `reuse_unordered_illegal` |
| No new task while another thread awaits (conservative: std allows it while a task still runs) | `add_beside_awaiter_illegal` |

`mutations.py` holds the mutants, and `check.sh` runs it. A mutant of the detach (`keep-handle`: it
does not consume the handle; `not-released`: it consumes it as a join would) replaces `Zig.detachC`
in a copy of the translation. A mutant of the model edits a copy of a library module, for example the
rule of who may consume a handle. Each must break the theorems it names. `Pipeline.lean` (synthetic
AIR: admission and emission) runs in `check.sh` too.

```sh
lake build air2lean ZigLean.Conc.Detach ZigLean.Sep.Thread.ThreadOwned ZigLean.Sep.Thread.ThreadFacts
bash tests/roadmap/detached-threads/check.sh
```

## Versions and targets

| Export of `detached.zig` | 0.17.1, 0.16.0 | 0.15.2, 0.14.1 |
|---|---|---|
| `air`: Linux without libc | translated | rejected |
| `air-libc`: Linux with libc (`-lc`) | translated | translated |
| `air-macos`: macOS | translated | translated |

The ten translations are the retained `Detached/Gen.lean` (0.17.1, `air`) except for the profile
header, so the proof and the witnesses hold for each. The rejection says why: `model callee
'Thread.detach' is not qualified for this target with Zig <version>: a detached thread of std's
LinuxThreadImpl unmaps its own block and exits with CHILD_CLEARTID set`
([audit note](../../../docs/architecture-audit/2026-12-24-detach-clear-tid.md)). An export that
does not record `link_libc` is rejected too. `targets.py` checks all of this in `check.sh`.

`gate_mutants.py` holds the mutants of the gate (`every-target`: the reviews of 0.15.2 and 0.14.1
cover every target; `unrecorded-libc`: a missing `link_libc` counts as libc). Each needs a
translator build, so `check.sh` checks only their anchors:

```sh
python3 -B tests/roadmap/detached-threads/gate_mutants.py run WORK
```

## Handle moves

`handles.zig` moves a `std.Thread` value in each of the three ways Zig allows, and each export
is valid Zig (each handle is joined once, by a thread that holds it):

- `joinByArg(v)`: a joiner receives the worker's handle as a by-value spawn argument and joins it;
- `joinByShared(v)`: `main` stores the handle in the global `shared`, a joiner joins it from there;
- `joinReturned(v)`: a helper returns the handle to its caller, which joins it on the same thread.

The right to join belongs to the handle (premises THR-02 and THR-10): a thread may join or detach once
the spawn happened before. On the translated code (`Handles/Gen.lean`, Zig 0.17.1) all three return `v`,
as they do natively (`joinByArg_ok`, `joinByShared_ok`, `joinReturned_ok` in `Handles/Witness.lean`,
under three schedules).

`Handles/Moved.lean` proves this for every placement, schedule and fuel: a run that returns gives `v`, and
no run gives an error (`joinByArg_every`, `joinByShared_every`, `joinReturned_every`). The right to join is
a resource there (`joinRight`), which goes to the joiner with the spawn argument or beside the bytes of
`shared`. The rules have no walk of a second join (`double_join_rejected`, `second_join_rejected`) or of a
read of `slot` before the join (`early_read_rejected`).

Zig 0.16.0, 0.15.2 and 0.14.1 admit `handles.zig` too (`check.sh` translates each). Native:
`native_handles.zig` prints `5` for each export (stock Zig 0.17.1 and 0.16.0 on aarch64-macos; 0.17.1,
0.16.0, 0.15.2 and 0.14.1 on x86_64-linux-musl).

The rule and its reasons: [std-models.md](../../../docs/std-models.md) ("Join right of a thread handle").

## Export

`exports.json` declares every export and `exports.lock.json` pins it
(`scripts/fixture-exports.py export detached-threads`). The retained translations are those of
0.17.1:

```sh
.lake/build/bin/air2lean tests/roadmap/detached-threads/air/0.17.1 \
  -o tests/roadmap/detached-threads/Detached/Gen.lean --namespace Detached --prefix detached.
.lake/build/bin/air2lean tests/roadmap/detached-threads/air-handles/0.17.1 \
  -o tests/roadmap/detached-threads/Handles/Gen.lean --namespace Handles --prefix handles.
```

The spawn arguments are runtime values: a comptime-known spawn argument is rejected as a comptime
field, and an empty argument tuple is rejected on 0.15.2 and 0.14.1 (thread-tuple scope).

## Native runs

`native.zig` prints `detachGlobal(5)`. With stock Zig 0.17.1, 0.16.0, 0.15.2 and 0.14.1
(`zig build-exe -OReleaseSafe`) it prints `detachGlobal 7`, the model's result on every schedule, on:

- aarch64-macos (the host);
- aarch64-linux-musl, without and with `-lc` (a `--platform linux/arm64` container);
- x86_64-linux-musl, without and with `-lc` (a `--platform linux/amd64` container under Rosetta,
  linked with `${AIR2LEAN_ROSETTA_LINK_FLAGS:-}`, `docs/rosetta.md`).

One run each. On Linux without libc 0.15.2 and 0.14.1 print 7 too: the program maps no memory after
the detach, so the kernel's late write hits nothing. `clear_tid.zig` maps memory there and shows the
write on these two versions and not on 0.16.0 and 0.17.1 (counts in the audit note).

The misuses (`detachStack`'s reader after the frame exit, `joinAfterDetach`) are illegal behaviour
natively and are not run.
