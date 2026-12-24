# Tutorial: concurrent clients

Use a proof over all thread schedules: two threads increment a shared counter under an
`Io.Mutex` (translated from Zig 0.16.0's std code).

Source ([`examples/sync/sync.zig`](../../examples/sync/sync.zig)):

```zig
fn work(c: *Counter) void {
    for (0..2) |_| {
        c.m.lockUncancelable(c.io);
        defer c.m.unlock(c.io);
        c.n += 1;
    }
}

pub fn mutexCounter(io: Io) !u32 {
    var c: Counter = .{ .io = io };
    const t = try std.Thread.spawn(.{}, work, .{&c});
    work(&c);
    t.join();
    return c.n;
}
```

The translation is `Sync.mutexCounter` in [`Proofs/Sync/Gen.lean`](../../Proofs/Sync/Gen.lean),
run by the interleaving scheduler `Sched.run env dispatch fuel o`, where the oracle `o` picks the
next thread at each sync operation and `env` is the stated environment (here any `env` whose
thread assignment succeeds, `env.spawn = .available`). [`Proofs/Sync/Mutex.lean`](../../Proofs/Sync/Mutex.lean)
proves, for every oracle and fuel, `mutexCounter_spec` (a finished run returns `.ok 4`) and
`mutexCounter_safe` (no run ends in an error: no data race, no deadlock at the futex, no
panic).

## Steps

```sh
lake build Proofs.Sync.Mutex
lake env lean tutorials/concurrent-clients/Main.lean
```

[`Main.lean`](Main.lean) combines the two into `finished_run_returns_four`: every run that the
scheduler finishes succeeds and returns 4, unless its stack overflowed (`.stackOverflow`, which
every partial statement allows: [STK-01](../../docs/premises.md#stk-01)). Every other error is
refuted by `mutexCounter_safe`, the value fixed by `mutexCounter_spec`.

## Exercise

Prove that no schedule loses an increment, so no finished run returns 3:

```lean
theorem never_three (env : Env) (henv : env.spawn = .available) (σ : Placement) (io : Io) (fuel : Nat)
    (o : Nat → Nat) (m : Mem) :
    (Sched.run env dispatch fuel o (mutexCounter io) (mem0 σ)).run ≠ some (.ok (.ok 3, m))
```

A solution is in [`Solution.lean`](Solution.lean).

## Negative control

[`Negative.lean`](Negative.lean) keeps the proof of `finished_run_returns_four` but claims the
result is 3 (a lost update). Lean must reject it:

```sh
lake env lean tutorials/concurrent-clients/Negative.lean   # must fail
```

## Assumptions and remaining obligations

[`docs/premise-index.md`](https://github.com/riventic/air2lean/blob/generated/docs/premise-index.md) derives these premises for `Main.lean`
(definitions in [`docs/premises.md`](../../docs/premises.md)):

- [PRF-02](../../docs/premises.md#prf-02): the recorded `abi64-le-v1` profile in the first line
  of `Proofs/Sync/Gen.lean` (x86_64-linux-musl, Zig 0.16.0, ReleaseSafe).
- [THR-01](../../docs/premises.md#thr-01): threads interleave only at sync operations, and the
  result is partial correctness: a run that runs out of `fuel` (`none`) is not covered.
- [THR-02](../../docs/premises.md#thr-02): `Thread.spawn` always succeeds in an `available`
  environment (`henv : env.spawn = .available`).
- [THR-03](../../docs/premises.md#thr-03): the theorems take the run environment `env`; they
  cover `available` environments only (a `fallible` one lets thread assignment fail).
- [ALC-10](../../docs/premises.md#alc-10): the allocator is thread-safe in concurrent code.
- [THR-05](../../docs/premises.md#thr-05): the futex under the mutex is a model.
- [IOM-01](../../docs/premises.md#iom-01): the `std.Io` parameter is the model `Io`, not
  whatever `Io` a caller passes.
- [THR-08](../../docs/premises.md#thr-08): the protocol (rely-guarantee / CSL) proof rules.
- [ORD-01](../../docs/premises.md#ord-01), [ORD-02](../../docs/premises.md#ord-02),
  [ORD-04](../../docs/premises.md#ord-04), [ORD-07](../../docs/premises.md#ord-07): the RC11
  approximation for atomics, no load buffering, weak CAS failure, the SC order of `seq_cst`.
- [ORD-05](../../docs/premises.md#ord-05), [ORD-08](../../docs/premises.md#ord-08),
  [SEM-04](../../docs/premises.md#sem-04), [OSM-01](../../docs/premises.md#osm-01): not used by
  this proof (the mutex word is a plain atomic and has no `unordered` access, the theorems are
  partial, no memory is mapped). The index conservatively assumes every `@[fsym]` rule module
  (`tactic_modules`, `ZigLean.Sep.Fsym.AutoAll`) was applied, including the pointer-atomic,
  `unordered`, total and mmap rules.
- [ORD-06](../../docs/premises.md#ord-06): the compiled code's behaviours on the target are among the model's outcomes
  (memory-model adequacy).
- [SEM-01](../../docs/premises.md#sem-01), [SEM-02](../../docs/premises.md#sem-02),
  [SEM-03](../../docs/premises.md#sem-03): value/safety semantics, block memory, partial
  correctness.
- [SEM-07](../../docs/premises.md#sem-07): block addresses are the environment's placement
  (`docs/address-placement.md`); the result holds for every placement.
- [STD-02](../../docs/premises.md#std-02), [STD-05](../../docs/premises.md#std-05): the hand
  models of `Thread.spawn`/`join` and of the std futex interface (transitional;
  `docs/std-models.md` §Retiring the hand models).
- [STK-01](../../docs/premises.md#stk-01): the native stack holds every call chain; a run whose
  stack overflowed (`.stackOverflow`) is allowed, not refuted.
- [TRU-01](../../docs/premises.md#tru-01), [TRU-02](../../docs/premises.md#tru-02),
  [TRU-03](../../docs/premises.md#tru-03): Lean kernel, translation and native lowering.

The source runtime fallback additionally reports these conservative attributions from
reachable runtime declarations and their imports: ALC-01, ALC-02, ALC-03, ALC-04, ALC-05,
ALC-08, DEV-01, ENV-01, ENV-02, ENV-03,
EXT-01, EXT-04, EXT-05, EXT-06, MTH-01, MTH-02, OSF-01, OSF-02,
OSG-01, OSK-01, OSK-02, OSL-01, OSM-02, OST-01, OST-02, OST-03, OSY-01, PRF-04, SEM-05,
STD-01, STD-03, STD-06, STD-08, STK-02, THR-04, THR-07, THR-10, TRU-04 and TRU-07.
Their definitions are in the [premise catalog](../../docs/premises.md);
declaration-level precision requires separate review of the underlying semantic families.

Remaining obligations: the result is about the initial memory `mem0 σ` of this program (for every
placement `σ` of its blocks, `docs/address-placement.md`), and it
is not a liveness or fairness guarantee (no theorem says a run finishes). Spawn failure is
excluded by THR-02; see [spawn failure](../../docs/spawn-failure.md) for the fallible policy.
