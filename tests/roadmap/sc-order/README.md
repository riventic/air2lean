# sc-order: C10 litmus evidence for `seq_cst`

Evidence for requirement C10 ([docs/research/C10.md](../../../docs/research/C10.md)): what the
model's atomics (`ZigLean/Mem/Thread.lean`) can and cannot tell apart between relaxed,
release/acquire and `seq_cst`.

| File | What it is |
| --- | --- |
| `sc.zig` | The native litmus program (`sb`, `2+2w`, `iriw` in their relaxed, release/acquire, `seq_cst` and mixed variants). |
| `observed/` | Its output, one file per target, written by `scripts/weak-ordering.py observe --suite sc-order`. The `host` of the `meta` line says where it ran; `-rosetta` is x86_64 code under Rosetta on Apple silicon, not x86 silicon. |
| `Sc.lean` | The model's outcome sets (`modelOutcomes`), the sequentially consistent interleavings (`scOutcomes`), the RC11 oracle (`oracle`), the `#guard`s that compare them, and `main`, the check of observation files. |
| `mutations.py` | Wrong observations and designated mutants of `Sc.lean`'s oracles and check. |
| `check.sh` | Runs all of it; no compiler (CI: "SC order litmus evidence (C10)"; the native run is the step "aarch64-linux SC order litmus tests (C10)"). |

## The RC11 oracle

`Sc.lean`'s `oracle` enumerates every candidate execution of a litmus test (reads-from and
modification order) and keeps the RC11-consistent ones (Lahav et al., PLDI 2017: coherence, no
thin air, `psc` acyclic; release sequences as in C++20). A `cmpxchg` is a read event, plus a
write event when it succeeds. The oracle is compared with the model over the family `family`:
* 11 shapes in 5 order variants;
* the mixed `sb` and `mp+rs`;
* four `cmpxchg` shapes in 3 variants;
* two exchange shapes in 2 variants.

The comparison checks three things:
* the model never misses an RC11 outcome;
* every test without `cmpxchg` has equal outcome sets. The SC floors of C10's phase 2 are in the
  model, so this includes `seq_cst`;
* the tests where the model allows more are a recorded list: `sb+cas-r` and `sb+cas-fail` with a
  `seq_cst` `cmpxchg`, outcome `00`. `cmpxchg` keeps the `acq_rel` reading (premise ORD-03),
  because its floor needs the failure order in its counts.

**What it is not.** The oracle is test evidence. It is not a judgment, not a semantics the
proofs use, and not part of the trusted base: no theorem depends on it. Its checks are `#guard`s
run by the interpreter over a finite family, not kernel proofs, and they show agreement for these
tests only, not for all programs (that is the simulation lemma of C10's phase 5). It has no fences
(Zig has none), no RMW other than `cmpxchg` and exchange, and no non-atomic accesses yet.

Run: `bash tests/roadmap/sc-order/check.sh` (through `scripts/build-guard.py`).
Observe: `python3 scripts/weak-ordering.py observe --suite sc-order --zig ZIG --target TRIPLE
--output FILE` on a native host of TRIPLE (an x86_64-linux run in a `linux/amd64` container
sources `scripts/rosetta.sh` first).
