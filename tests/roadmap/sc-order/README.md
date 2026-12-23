# sc-order: C10 litmus evidence for `seq_cst`

Evidence for requirement C10 ([docs/research/C10.md](../../../docs/research/C10.md)): what the
model's atomics (`ZigLean/Mem/Thread.lean`, `ZigLean/Mem/Unordered.lean`) can and cannot tell apart
between `unordered`, relaxed, release/acquire and `seq_cst`.

| File | What it is |
| --- | --- |
| `sc.zig` | The native litmus program (`sb`, `2+2w`, `iriw` in their relaxed, release/acquire, `seq_cst` and mixed variants, `mp` and `s` with `seq_cst` accesses around weaker ones, `sb`, `mp`, `2+2w` and `corr` with `unordered` accesses). |
| `observed/` | Its output, one file per target and host, written by `scripts/weak-ordering.py observe --suite sc-order`. The `host` of the `meta` line says where it ran; `-rosetta` is x86_64 code under Rosetta on Apple silicon, not x86 silicon. |
| `Sc.lean` | The model's outcome sets (`modelOutcomes`), the sequentially consistent interleavings (`scOutcomes`), the RC11 oracle (`oracle`), the named `checks` that compare them, and `main`, the check of observation files. |
| `Kernel.lean` | The edges between threads that are no memory access (host, device, clock, group, cancelation, futex queue, liveness, the reuse of a freed address): after each, a `seq_cst` load may still miss the other thread's store. |
| `mutations.py` | Wrong observations, and designated mutants of the model's SC order (`Sc.lean` or `Kernel.lean` must notice each) and of `Sc.lean`'s oracles and check. |
| `check.sh` | Runs all of it; no compiler (CI: "SC order litmus evidence (C10)"; the native run is the step "aarch64-linux SC order litmus tests (C10)"). |

## The RC11 oracle

`Sc.lean`'s `oracle` enumerates every candidate execution of a litmus test (reads-from and
modification order) and keeps the RC11-consistent ones (Lahav et al., PLDI 2017: coherence, no
thin air, `psc` acyclic; release sequences as in C++20). A `cmpxchg` is a read event, plus a
write event when it succeeds. An `unordered` access (premise ORD-08, not a C11 order) synchronizes
with nothing and is exempt from coherence with the accesses that happen before it, except that a
load does not read a write that a later one, which also happened before it, hides. The oracle is compared with the model over two sets of tests. `family`
has:
* 12 shapes in 5 order variants and 5 variants with `unordered` loads or stores;
* four shapes of `unordered` accesses beside RMWs, synchronization and relaxed loads;
* the mixed `sb` and `mp+rs`;
* `cmpxchg` shapes in 3 variants and exchange shapes in 2;
* the tests that the SC order's rule is about (`scRuleTests`): `seq_cst` accesses around a weaker one,
  a futex wait's compare, spawn and join, weak `cmpxchg`.

`perOpFamily` has `mp`, `sb`, `s`, `r` and `2+2w` at every order of every single
operation, `unordered` included (1280 tests).

The comparison checks (`checks`):
* the model never misses an RC11 outcome;
* its outcome sets equal those of RC11 on `perOpFamily`;
* on `family` it has one outcome more, `sb+flag` `100`: a thread that read a relaxed flag is off the SC
  order (premise ORD-07);
* nothing but RC11's SC axiom forbids that outcome.

`perOpFamily` is there because the first set missed a soundness defect: C10's phase 2 enforced an SC
order with two floors, which passed every test of `family` and excluded outcomes of programs that
mix orders ([audit](../../../docs/architecture-audit/2026-12-21-sc-floors-mixed-orders.md)). `sc.zig`
runs three of those tests natively (`mp sc_x`, `mp sc_x_store_y`, `s sc_x`).

**What it is not.** The oracle is test evidence. It is not a judgment, not a semantics the
proofs use, and not part of the trusted base: no theorem depends on it. Its checks are
run by the interpreter over a finite family, not kernel proofs, and they show agreement for these
tests only, not for all programs (that is the simulation lemma of C10's phase 5). It has no fences
(Zig has none), no RMW other than `cmpxchg` and exchange, and no non-atomic accesses yet.

Run: `bash tests/roadmap/sc-order/check.sh` (through `scripts/build-guard.py`).
Observe: `python3 scripts/weak-ordering.py observe --suite sc-order --zig ZIG --target TRIPLE
--output FILE` on a native host of TRIPLE (an x86_64-linux run in a `linux/amd64` container
sources `scripts/rosetta.sh` first).
