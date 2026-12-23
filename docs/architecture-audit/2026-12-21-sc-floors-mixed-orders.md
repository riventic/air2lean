# Soundness finding: the SC floors exclude outcomes of programs that mix orders

Class: SOUNDNESS (the model excludes an outcome that RC11 allows and aarch64 hardware shows).
On main from C10's phase 2 (#1035, 2026-12-08) until this fix. Status: closed by removing the
floors; `seq_cst` is `acq_rel` again (premise ORD-03, since then replaced by ORD-07; the fallback that
[research/C10.md](../research/C10.md#risks-and-open-points) records). Found by comparing the
model with the RC11 oracle of `tests/roadmap/sc-order/Sc.lean` at every order of every single
operation.

## Finding

Phase 2 took the order in which the scheduler runs the `seq_cst` operations as the SC order and
enforced it by two floors (`ZigLean/Mem/Thread.lean`):

* read floor (`scReads`): a `seq_cst` load, or the read of a `seq_cst` RMW, reads the newest
  `seq_cst` message of its location or a later one;
* write floor (`scSlots`): a `seq_cst` store goes after that message in modification order.

That is right when every atomic access is `seq_cst`. Beside a weaker access it is not: a relaxed
read may see a message without synchronizing with its writer. The run then has an order (the writer
ran first) that neither happens-before nor RC11's SC condition has, and RC11's SC order may be the
opposite one. No schedule shows such an execution under the floors.

## Counterexample

Message passing with `seq_cst` data and a relaxed flag, x and y initially 0:

```zig
// thread 1                          // thread 2
@atomicStore(u32, &x, 1, .seq_cst);  const r0 = @atomicLoad(u32, &y, .monotonic);
@atomicStore(u32, &y, 1, .monotonic); const r1 = @atomicLoad(u32, &x, .seq_cst);
```

`r0 = 1, r1 = 0`:

* **RC11 allows it.** The load of y does not synchronize with the store, so nothing in thread 1
  happens before the load of x. The SC order puts the load of x (which reads 0) before the store of
  x; the only `psc` edge between the two is that one (`fr`), so it is acyclic.
* **The model with the floors excluded it.** `r0 = 1` needs the store of y to run before the load
  of y. So the `seq_cst` store of x ran before the `seq_cst` load of x, and the read floor makes
  that load return 1.
* **Hardware shows it.** aarch64 does not order the relaxed `str` of y after the `stlr` of x, nor
  the `ldar` of x after the relaxed `ldr` of y.

So "if y is 1 then x is 1" held in the model and is false for the compiled program.

The write floor has the same defect (`s`): `x = 2 (seq_cst); y = 1` against `r0 = y; x = 1
(seq_cst)`, with `r0 = 1` and final `x = 2` (outcome `121`). RC11 allows it; the floor put the
store of 1 after the store of 2.

## Extent

The oracle over every assignment of orders to the four operations of `mp`, `sb`, `s`, `r` and `2+2w`
(405 tests, `perOpFamily`): the floors lost an RC11 outcome in 10 tests. Both accesses of x are
`seq_cst`; the store and the load of y have one of these orders:

| store of y | load of y | `mp` | `s` |
| --- | --- | --- | --- |
| relaxed | relaxed | misses `10` | misses `121` |
| relaxed | acquire | misses `10` | misses `121` |
| relaxed | `seq_cst` | misses `10` | misses `121` |
| release | relaxed | misses `10` | misses `121` |
| `seq_cst` | relaxed | misses `10` | misses `121` |

The other 395 tests agreed with RC11 exactly.

Native runs, aarch64-macos (Apple M5 Pro), Zig 0.17.1 ReleaseSafe, 200 000 rounds per run, three
runs. The count is the number of rounds with the outcome the floors excluded.

| Test (both accesses of x `seq_cst`) | Outcome | Rounds |
| --- | --- | --- |
| `mp`, store and load of y relaxed | `10` | 2, 0, 0 |
| `mp`, store of y `seq_cst`, load of y relaxed | `10` | 6, 10, 4 |
| `mp`, store of y relaxed, load of y acquire | `10` | not observed |
| `s`, store and load of y relaxed | `121` | not observed |

So the read floor is refuted by hardware and by the oracle, the write floor by the oracle only. The
first, second and fourth test are now in `sc.zig` (`mp sc_x`, `mp sc_x_store_y`, `s sc_x`). In the
committed files (one run each) `10` of `mp sc_x_store_y` occurs once on aarch64-macos, and none of
the outcomes occurs on aarch64-linux (container on the same machine) or under Rosetta.

## Why phase 2's guard did not see it

Phase 2 compared the model with the oracle over 73 tests by `#guard`. A shape there gets one order
for all its stores and one for all its loads, or one order per thread (`sb` mixed). The defect needs
two orders on the accesses of one kind or one thread: `seq_cst` on x and a weaker one on y. No
test had that, so "never misses an RC11 outcome" held for the family and was read as evidence for
all programs. The design note named exactly this risk ("completeness of option 3 for mixed programs
is the main risk").

## Which theorems depended on it

None that this repository proves. The floors, their lemmas and `Msg.sc` are deleted, and every
module that imports the model was rebuilt against the model without them, which has more options
per operation. Every theorem below has a proof there.

* **Statement named the floors, now the plain options:** `loadPrep_ok`, `storePrep_ok`
  (`ZigLean/Conc/Lemmas.lean`): the options are `readOpts`, the slots `writeSlots`. The
  corollaries for orders other than `seq_cst` (`loadPrep_ok_nsc`, `storePrep_ok_nsc`) are the same
  statements now and are deleted.
* **Statement names a message, which no longer has the mark `sc`:** the message builders `storeMsg`,
  `rmwMsg`, `rmwMsgB`, `storePtrMsg`, `rmwBM` and the step lemmas that use them.
* **Statement unchanged, proof used only the shape of the options** (a floored option is an
  unfloored one, option 0 survives, the count shrinks): `atomicLoadAt_ok`, `atomicStoreAt_ok`,
  `atomicRmwAt_ok`, `unfairReleaseAt_ok`, `atomicLoadAt_native_single` (`Conc/Lemmas.lean`); `atomicStorePtrAt_ok`,
  `atomicLoadPtrAt_ok` (`Conc/PtrAtomicLemmas.lean`, `Sep/Atomic/AtomicRules.lean`);
  `Ok.load_noErr`, `Ok.rmw_noErr` (`Conc/Base/Word.lean`) and their `_native` forms
  (`Sep/Sync/Word.lean`); `WInv.load_noErr`, `WInv.rmw_noErr`, `WInv.unfairRelease_noErr` (`Sep/Sync/LockWord.lean`);
  `atomicLoad_run`, `atomicStore_run` (`Sep/Atomic/Atomic.lean`); `FTTriple.atomicLoadPtr`,
  `atomicRmw_run`, `atomicXchgPtr_run`, `loadPrep_count_le`, `storeCount_le`
  (`Sep/Atomic/AtomicRules.lean`); `slotLoad_noErr` (`Proofs/Atomics/PtrPublish.lean`),
  `rload_noErr` (`Proofs/Atomics/StackInv.lean`), `cnt_prep`, `final_prep`
  (`Proofs/Threads/CounterCode.lean`); `load_noErr`, `store_noErr`
  (`tests/roadmap/idle-loops/IdleLoop/Mem.lean`).

No proof used a floor to exclude an outcome.

## Resolution

* The model has no floor: `scReads`, `scSlots`, `ALoc.lastSc`, `Msg.sc` and `AtomicOrder.isSc` are
  removed. `seq_cst` has the rule of `acq_rel` (ORD-03), which allows more than RC11. What is lost
  is the separation of `seq_cst` from release/acquire: a proof that needs the SC order (store
  buffering, Dekker) does not go through, as before phase 2.
* `Sc.lean` compares the model with RC11 at all 405 assignments, besides the family. It shows that
  the model never misses an RC11 outcome there, and that its outcome sets equal those of RC11
  without the SC axiom. This is evidence for these tests, not a proof for all programs.
* The designated mutants `sc-read-floor-added` and `sc-write-floor-added` put a floor back. The
  guard over the 405 tests kills each, and the guard over the old family passes for each.

The rejection `SEQ_CST_LOWERING` ([2026-12-14-sc-load-128-lse2.md](2026-12-14-sc-load-128-lse2.md))
stays. It is conservative again: the model now admits the outcome that lowering has.

## Next

Done 2026-12-22 (#1334, maintainer decision): the floors are back, for the threads that depend on
others only by edges which RC11's SC order respects (`Mem.scOff`, premise ORD-07, which replaces
ORD-03; [research/C10.md](../research/C10.md#the-sc-order-2026-12-22)). `mp` `10` and `s` `121` stay
outcomes of the model. The designated mutants `sc-read-floor-for-all` and `sc-write-floor-for-all`
put back the floors of this note, and the 1280 tests kill both.
