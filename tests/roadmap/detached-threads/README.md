# C07: detached threads

`detached.zig` has a worker `writeSlot(v)` that stores `v` in the global `slot`, a reader
`readLocal(p)` that copies `p.*` to the global `sink`, and three exports:

- `detachGlobal(v)`: spawns `writeSlot(v)`, detaches it, returns 7;
- `detachStack(v)`: spawns `readLocal(&x)` for its local `x`, detaches it, returns 7 (the reader
  can outlive the frame);
- `joinAfterDetach(v)`: spawns `writeSlot(v)`, detaches it, then joins the consumed handle.

Model (`ZigLean/Conc/Detach.lean`, premises STD-03 and THR-10): `Thread.detach` is the hand
model `Zig.detachC`, qualified for Zig 0.16.0 only. It consumes the owner's handle (`joined`)
without a happens-before edge (`released`); `main`'s end ends the run, as the process exit does.

| Acceptance | Evidence |
|---|---|
| A detached thread runs on its own; `main` may end without joining it | `detachGlobal_safe` / `detachGlobal_result` (`Detached/Global.lean`): on the translated code, for every placement, schedule and fuel, no run errs, and a run that ends returns 7 with the worker's handle consumed. `main` hands `slot` to the worker at the spawn (`FOwned.fork`); the worker keeps it. |
| A detached thread cannot retain freed stack data | `stack_read_after_exit` (`Detached/Witness.lean`): a caller of `detachStack` that goes on lets the reader run after the frame exit, and the read of the dead block is `.illegal`; `stack_main_ends_first`: when `main` ends first the run ends. The race with the frame exit itself: `stack_read_before_exit` (`Runtime.lean`, hand-written; the translated `detachStack` has no stop between the spawn and the frame exit). |
| A detached handle has no join owner | `join_after_detach_illegal` (`Detached/Witness.lean`): the translated join of a detached handle is `.illegal`. |
| A detached thread's accesses stay concurrent with `main`'s | `global_read_races` (`Detached/Witness.lean`): a read of `slot` by `main` after the worker wrote it is a race, `.illegal`. Before the fix of `Mem.solo` this ran without error ([audit note](../../../docs/architecture-audit/2026-12-08-detached-solo-race.md)). |
| Other versions | The 0.17.1, 0.15.2 and 0.14.1 exports are rejected: `Thread.detach qualified Zig 0.16.0; no reviewed std source for Zig <version>`. Widening STD-03 is a maintainer decision. |

`mutations.py` holds the designated mutants (`keep-handle`: the detach does not consume the
handle; `not-released`: the detach consumes it as a join would); `check.sh` runs it, and it
substitutes each for `Zig.detachC` in a copy of the translation and requires the named witnesses
to fail. `Runtime.lean`
(hand-written witnesses, including the explicit handle transfer) and `Pipeline.lean` (synthetic
AIR: admission and emission) run in `check.sh` too.

```sh
lake build air2lean ZigLean.Conc.Detach ZigLean.Sep.Thread.ThreadOwned ZigLean.Sep.Thread.ThreadFacts
bash tests/roadmap/detached-threads/check.sh
```

## Handle moves

`handles.zig` moves a `std.Thread` value in each of the three ways Zig allows, and each export
is valid Zig (each handle is joined once, by a thread that holds it):

- `joinByArg(v)`: a joiner receives the worker's handle as a by-value spawn argument and joins it;
- `joinByShared(v)`: `main` stores the handle in the global `shared`, a joiner joins it from there;
- `joinReturned(v)`: a helper returns the handle to its caller, which joins it on the same thread.

The model gives a handle one owner, which alone may join or detach it (`ThreadRec.spawner`,
premises THR-02 and THR-10), and the translator emits no `Thread.transferHandle`. So on the
translated code (`Handles/Gen.lean`, Zig 0.17.1) `joinByArg` and `joinByShared` are `.illegal`
on every schedule and `joinReturned` returns `v` (`Handles/Witness.lean`): conservative, since
natively all three return `v`. Zig 0.16.0, 0.15.2 and 0.14.1 admit `handles.zig` too
(`check.sh` translates each). Native: `native_handles.zig` prints `5` for each export (stock Zig
0.17.1 and 0.16.0 on aarch64-macos; 0.17.1, 0.16.0, 0.15.2 and 0.14.1 on x86_64-linux-musl).

`Runtime.lean` also pins that a hand-written transfer to a thread that has already ended is not
detected (`transfer_to_ended_undetected`, a known limit). Why neither is fixed by a translator
rule: [std-models.md](../../../docs/std-models.md) ("Detached threads and handle ownership").

## Export

The AIR in `air/<version>` was exported with the patched compilers (`scripts/zig-air.sh`):

```sh
for v in 0.17.1 0.16.0 0.15.2 0.14.1; do
  rm -rf "tests/roadmap/detached-threads/air/$v" && mkdir -p "tests/roadmap/detached-threads/air/$v"
  (cd tests/roadmap/detached-threads &&
    ZIG_AIR_JSON_DIR="$PWD/air/$v" ZIG_AIR_JSON_FILTER=detached. "$(../../../scripts/zig-air.sh "$v")" \
      build-obj -fno-emit-bin -OReleaseSafe -fno-error-tracing -target x86_64-linux -mcpu=baseline detached.zig)
done
.lake/build/bin/air2lean tests/roadmap/detached-threads/air/0.16.0 \
  -o tests/roadmap/detached-threads/Detached/Gen.lean --namespace Detached --prefix detached.
```

`handles.zig` the same way, into `air-handles/<version>` with `ZIG_AIR_JSON_FILTER=handles.`;
its retained translation is that of 0.17.1:

```sh
.lake/build/bin/air2lean tests/roadmap/detached-threads/air-handles/0.17.1 \
  -o tests/roadmap/detached-threads/Handles/Gen.lean --namespace Handles --prefix handles.
```

The spawn arguments are runtime values: a comptime-known spawn argument is rejected as a comptime
field, and an empty argument tuple is rejected on 0.15.2 and 0.14.1 (thread-tuple scope).

## Native run

`native.zig` prints `detachGlobal(5)` with stock Zig 0.16.0 (`zig run -OReleaseSafe native.zig`
on aarch64-macos; `zig build-exe -OReleaseSafe -target x86_64-linux-musl native.zig
${AIR2LEAN_ROSETTA_LINK_FLAGS:-}` run in a `--platform linux/amd64` container,
`docs/rosetta.md`). Both print `detachGlobal 7`, the model's result on every schedule. The
misuses (`detachStack`'s reader after the frame exit, `joinAfterDetach`) are illegal behaviour
natively and are not run.
