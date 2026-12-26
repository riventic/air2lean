# Soundness audit 2026-10-14: wrong or empty proofs since the trust-chain audit

Base: `origin/main` at `e1f163c8e` (2026-10-14), 2764 commits after the trust-chain audit
([trust-chain.md](trust-chain.md), `af9ddc30`, 2026-10-08). This audit changes no code. The
question it answers: how large is the risk that a proof is wrong because something is missed or
translated wrongly? A finding is either an accepted input whose Lean model differs from Zig, or a
claimed theorem that is vacuous or says less than it appears to.

Severities as in [trust-chain.md](trust-chain.md): **SOUNDNESS** (a false or empty claim reaches
the user), **FAIL-OPEN** (the guard that should reject is missing; a constructed case shows it),
**HARDENING** (defence in depth or a wrong label).

Counterexamples are in
[`tests/roadmap/architecture-audit/soundness-1014/`](../../tests/roadmap/architecture-audit/soundness-1014/).
`check.sh` there prints `vulnerable` or `fixed` for each case and exits non-zero with
`--require-fixed` while any case is open. Every Lean file uses the standard axioms only.

## Summary

The old suite is green: `trust-chain/check.py --require-fixed` reports every case `fixed`. Its
open gap, a `for` loop with safety off whose length is not in AIR, is closed (§0).

The model changes since 2026-10-08 hold up. Each was checked for a provably false native
statement, an unsatisfiable precondition, and an adequacy path (§Reviewed and sound). The risk
now lies at the two ends of the pipeline:

* **The claim layer** can report `no-panic: proved` from a vacuous theorem (S1). It also reads
  non-strict concurrent results as covering runs that the model drops (S4).
* **The translator** has a namespace that model selection still matches by name (S2). It also
  labels unchecked illegal behaviour as a safety panic (S3).

| # | Severity | Finding | Counterexample |
|---|---|---|---|
| S1 | SOUNDNESS (claims) | A theorem without a non-vacuity witness is capped at `safety`, and `project.py absence_claims` turns every `safety` goal into `no-panic: proved`. A vacuous theorem therefore proves "no panic" for a root that panics. | `vacuous-safety/probe.py`, `Vacuity.lean` (kernel) |
| S2 | SOUNDNESS (constructed, `--allocator-model translated`) | A user file `posix.zig` binds the trusted OS primitive `Zig.Os.mmap`, because `posix` is missing from `Identity.stdNamespaces`. This is trust-chain finding 1 again, for a namespace added later. | `translator/posix-spoof` (real export, `#guard`) |
| S3 | SOUNDNESS (outcomes) | Unchecked illegal behaviour gives a safety-panic constructor (`.panic`, `.overflow`, `.divByZero`), not `.illegal`. The affected ops are `@enumFromInt`, inactive union fields (tagged and bare), plain `+ - *`, `/`, and `@intCast` with safety off, on 0.16 and 0.17. A contract that admits `panic` then admits illegal behaviour that natively returns a value. | `translator/unsafe-panic` (real export, kernel `rfl`, native output) |
| S3b | SOUNDNESS (outcomes), **fixed** | The rest of S3 (§S3, status): an inexact `@shrExact` gave `.overflow`, a safety panic, with and without safety. Without safety it is unchecked IB. With safety, Sema's `shrOverflow` check comes *after* the op, which LLVM emits as `lshr exact`: the check branches on poison, and ReleaseSafe deletes it and returns a value. | `translator/shr-unsafe` (real 0.16.0 export, kernel `rfl`); native rows in `illegal-behavior/native/` |
| S4 | SOUNDNESS (claim reading) | A non-strict protocol (`Proto.strict = false`) discharges every error leaf, including `.unspecified` and `.unsupportedTimer`. Natively the program goes on after those. `run_sound` results ("every result satisfies Q") then omit native runs. | `nonstrict-unspecified/NonStrict.lean` (kernel), `nan.zig` (native) |
| S5 | SOUNDNESS (reported 2026-10-16); model fidelity on analysis | The hand models of std's futex wake (`Thread.Futex.wake`, `Io.futexWake`; STD-05) wake exactly `min n k` of `k` waiters. Natively macOS wakes all of them for `n > 1` (`WAKE_ALL`), and Linux at most `2^31 − 1`. No false native statement was derived from it (§S5). | `futex-wake/WakeCount.lean` (kernel) |
| S6 | SOUNDNESS (primitive fidelity), **fixed (OS rows)** | Linux numeric alignment now returns EINVAL before queue effects, and `CHILD_CLEARTID` wakes at most one waiter. A macOS WAIT returns the oracle's count of other waiters. The futex queue is keyed by `FutexKey` (the domain and the `usize` of the numeric address, `Mem.keyAt`): private and shared waiters differ, and two pointers at one address share a key. These were checked state mismatches; no false shipped client theorem was claimed. Std's untimed futex calls bypass the OS rows ([finding 4](#s6-hand-rows), open). | `futex-primitive/Regression.lean` (kernel; observation boundaries in §S6) |
| F1 | FAIL-OPEN | The export's `std` module is not bound to the reviewed std sources. A std lib modified via `--zig-lib-dir` still gets the reviewed std models. | `translator/libdir-spoof` (real export from a patched lib, `#guard`) |
| F2 | FAIL-OPEN | Allocator contracts (`FAllocSpec`, `CAllocSpec`) carry no non-vacuity obligation. An invariant whose fee never holds (allowed by `fee_add`, #302) lets an allocator that traps on every call satisfy the **total** contract. No allocator proof states that its `own ⋆ fee` holds after its `init`. | `contract-vacuity/FeeFalse.lean` (kernel) |
| F3 | FAIL-OPEN | Witnesses do not link claims to the program. Non-vacuity witnesses pick any `Mem.FSeq` memory, not `mem0`. No shipped `Proofs/` claim uses `FTriple.run_init*`/`FTotalTriple.run_init*`. The `CTriple` claims of `Proofs/Lists` (`Alloc`, `Append`, `Container`) have no witness, apart from two fixtures in `tests/roadmap/lists-fba`. | survey (§F3) |
| H1 | HARDENING | `@trap()` is emitted as `throw .panic`; natively it is SIGILL. | `translator/trap` |
| H2 | HARDENING | `PageAlloc.vt.alloc` is `Sched.soloRun 16`: the shipped `fallocSpec` is a partial triple at a fixed depth of 16, although `alloc_ct` holds at every depth. | code-read |
| H3 | HARDENING | `alloc` throws `.stackOverflow` for every block kind without room: thread-local instances, `.global` runtime cells, and `Future.slotAlloc`'s `.heap` cell. Partial claims allow `.stackOverflow` under STK-01, which speaks only of the native stack. | code-read (`ZigLean/Mem/Basic.lean:942`) |
| H4 | HARDENING | A pure-mode sentinel slice parameter loses its sentinel, so `s[len]` is `.illegal`. Natively it returns the sentinel. This is conservative but undocumented. | sub-audit fixture (not committed) |
| H5 | DOC/POLICY | `docs/illegal-behavior.md` row 23 is stale: the optional/C-pointer unwraps now give `.illegal`. Several std rows added after af9ddc30 select hand-written models for std functions: `Io.async`, `Io.Future.await`/`cancel`, `Io.checkCancel`, `Thread.detach`, `Io.Group.async`/`groupDeferC`. Under CLAUDE.md ("never hand-write a model of a std module") they need a maintainer decision or a deletion plan. | code-read |

**Answer to the maintainer's question.** Inside the kernel-checked part, no wrong proof was found.
Every model change reviewed here is fail-closed for the logics that forbid errors (`FTriple`,
`FTotalTriple`, `CTriple`, strict protocols).

The risk sits at two points:

* **The reporting layer.** S1 reports a vacuous theorem as `no-panic: proved`. S3 and S4 give
  model errors a meaning they do not have natively, so the outcome-level claims about them are
  wrong.
* **Identity checks of the translator.** S2 and F1 keep a std or OS model bound to code that is
  not std's.

The SOUNDNESS findings have concrete counterexamples. S2 and F1 need deliberately crafted
input. S1, S3 and S4 apply to ordinary use.

## 0. Re-run of the trust-chain suite

`python3 tests/roadmap/architecture-audit/trust-chain/check.py --require-fixed` reports `fixed`
for all 13 cases on `e1f163c8e`.

The open gap of row 3 was a `for` loop with safety off whose second operand is a range or an
array. It is now closed, and fail-closed:

* The patched Sema of every supported version (`zig-patch/<version>/hook.patch`) emits the length
  comparison as `if (!ok) unreachable`. The bare `unreach` is `.illegal`.
* The export then lists `for_len` in `unchecked_ib`.
* `Check.checkForLenFact` (`Air2Lean/Check.lean:2966`) rejects every function that has a loop when
  the export lacks that fact.
* The sub-audit confirmed the 0.17.0 export carries `unchecked_ib: ["for_len"]`.

## S1. A vacuous theorem proves `no-panic` (SOUNDNESS, claim layer)

**Location.**

* `scripts/claims.py` `assess` (about l. 357): a functional strength without a verified
  non-vacuity witness becomes `safety` (`strength = 'safety'`).
* `scripts/outcomes.py:69` `STRENGTH_ABSENCE['safety'] = ('no-panic',)`.
* `scripts/project.py:1126` `absence_claims` counts every direct goal of a strength that carries
  an absence claim.

The cap was meant to mean "this theorem proves less". In fact the premise may be unsatisfiable,
in which case the theorem proves nothing, and `safety` still carries `no-panic`.

**Counterexample** (`vacuous-safety/probe.py`). It uses the claims-audit fixtures and the shipped
`claims`/`project` functions:

* `AuditClaims.unsat_pre` assumes `x.toNat > 300` for `x : BitVec 8`.
* `AuditClaims.total_false_pre` is `FTotalTriple (fun _ => False) spin Q`.

Each is declared as a `safety` goal with a scoped domain. Both are `accepted`, bound `direct`,
reach level `proved_scoped`, and give `absence_claims = {no-panic: proved}`.

`Vacuity.lean` proves, in the kernel, that both premises are unsatisfiable and that
`root 255 = throw .overflow`: the root panics. The claims-audit tests miss this because they
declare only `total_correctness`, and with "all inputs" the scoped domain rejects the goal.

**Structural fix.** No witness, no claim. A theorem without a verified non-vacuity witness gets
strength `none`, not `safety`. `absence_claims` also requires the witness, and refuses a goal
whose derived domain is scoped unless the manifest declares that scope. Keep `safety` for
theorems whose premises are witnessed but whose liveness is not.

**Status (2026-10-15): fixed (stop-gap).** `claims.py assess` gives a theorem without a
`verified`/`trivial` non-vacuity witness no strength, whatever its head. `project.py` binds such
a goal as `unwitnessed` (never `direct`). `absence_claims` also requires the witness and a
universal or declared-scoped domain. `vacuous-safety/probe.py` prints `fixed`. The witness is
still any `FSeq` memory; a manifest goal also needs the `mem0` companion of F3.

## S2. `posix.*` is matched by name (SOUNDNESS, constructed)

**Location.** `Air2Lean/Air/Identity.lean:66`:

```lean
stdNamespaces := #["mem","Thread","Io","atomic","time","debug"]
```

A callee in one of these namespaces gets the module-qualified key `root:…`. Every other name keeps
its bare FQN. So `posix.mmap` from module `root` stays `posix.mmap`. That key matches the OS rows
of `StdModels.lean:235-237` (`stdModel?`/`osFn?`), which were added after af9ddc30.

**Counterexample** (`translator/posix-spoof`, real 0.16.0 export, x86_64-linux):

* The user file `posix.zig` defines `mmap` with std's signature. It uses std's own `posix.PROT`
  and `posix.MAP` types, so `checkOsCall`'s check of the flag types passes.
* Its body always returns `error.OutOfMemory`.
* `spoof.mapped()` maps a page, writes 7 and reads it back. Natively it returns 0, because the
  map fails.
* `air2lean --allocator-model translated` emits `Zig.Os.mmap Zig.Os.Target.linux …`, and
  `PosixSpoof.lean` checks `word mapped (mem0 .fresh) = "ok 7"`.

In std mode the same input is rejected ("no AIR file and no model"), and with the user's AIR
included it is rejected as a conflict.

**Structural fix.** Std and OS model lookup takes the pair `(module, fqn)` and requires the std
module, as trust-chain finding 1 proposed. The key spelling then does not matter. At minimum,
derive `stdNamespaces` from the first component of every name in the model tables: StdModels,
the special types in Json, TimedCheck, the panic handlers in Op/Sem, and the name tests in
Check. Add the case to `trust-chain/check.py`.

**Status: fixed.** A root name gets the key `root:<name>` when it starts with any namespace of
`lib/std` (`Identity.stdNamespaces`, now the one complete list, 0.17.0's `lang` and `spirv`
included), so no name-matched lookup (std models, OS primitives, special types, panic handlers)
can match a root identity, whichever namespace a later model uses. The list fails closed: a
std identity outside it is rejected (`Identity.checkedKey`); `test_std_sources.py` compares it
with each present `lib/std`, and `tests/roadmap/models/StdModels.lean` checks that every model
row lies inside it. `posix-spoof` is rejected (`the callee 'root:posix.mmap' has no AIR file`);
CI runs `soundness-1014/check.sh --require-fixed posix-spoof`.

## S3. Unchecked illegal behaviour is reported as a safety panic (SOUNDNESS, outcomes)

**Location.**

* `ZigLean/Basic.lean:321` `Zig.enumOf` (`none => throw .panic`). It is reached through
  `Emit.lean` `enumIntCast` (l. 1166, 1169) and 0.17's logical `bit_cast` (l. 1210).
* The union accessor's wildcard `| _ => throw .panic` (`Emit.lean:569`, `U.get_f`), for tagged
  and bare unions.
* The plain `add`/`sub`/`mul`, `intcast` and `div_trunc` give `.overflow` and `.divByZero`.

[illegal-behavior.md](../illegal-behavior.md) says "every op's model checks its own
illegal-behaviour precondition. It throws `.illegal`". Its rows 6–9, 13, 18 and 21 then list
these exceptions. The doc defines a panic constructor as "a Sema check that fires", but no Sema
check is present here.

**Counterexample** (`translator/unsafe-panic`). `up.zig` holds `@setRuntimeSafety(false)`
versions of these ops; the AIR is the real 0.16.0 export.

* **Model:** `UnsafePanic.lean` proves by `rfl`:
  * `enumUnsafe 3#2 = throw .panic`
  * `unionUnsafe (.b 7#32) = throw .panic`
  * `bareUnsafe (.b 9#32) = throw .panic`
  * `unionLocal 11#32 = throw .panic`
* **Native** (stock 0.16.0 ReleaseSafe, `native.zig`): `enumUnsafe(3) = 3`,
  `unionUnsafe(.b=7) = 7`, `bareUnsafe(.b=9) = 9`, `unionLocal(11) = 11`,
  `addUnsafe(max, 7) = 6`. None of them panics.
* **0.17.0** behaves the same: `int_cast` and `bit_cast` reach `Zig.enumOf`, and Canon merges
  `bit_cast_safe` into `bit_cast`.

**Impact.**

* Error-forbidding triples stay sound: every `Zig.Error` refutes them.
* The outcome layer reads these constructors as a native safety panic: `outcomes.py` maps them
  to `panic`. A goal may declare `outcomes.admits: ["valid", "panic"]`, documented as "a function
  that panics on bad input", so such a contract admits illegal behaviour that natively returns a
  value.
* The differential harness reports a `mismatch` only on a sampled input.
* `--allow-unqualified-build-mode` (ReleaseFast) widens the gap to every function.

**Structural fix.** Keep checked and unchecked forms distinct through Canon and Normalize: a
`safe` flag on `Op`, as trust-chain finding 12 asked. The unchecked form throws `.illegal`. The
safe form keeps its constructor where the check is inside the op (0.17's `int_cast_safe` and
`bit_cast_safe`); elsewhere the Sema `cond_br` already fires first. `Zig.enumOf` and the union
wildcard throw `.illegal`. Then rewrite the affected rows of illegal-behavior.md.

**Status: fixed.**
- **Op.** `Mode.unchecked` (plain `add`/`sub`/`mul`) is now separate from `Mode.checked`
  (`*_safe`), and `Op.intCast` and `Op.bitcast` carry `safe`. Canon keeps 0.17.0's
  `bit_cast_safe` apart as the canonical tag `bitcast_safe`.
- **Runtime.** `Zig.add`/`sub`/`mul`/`intCast`/`enumOf` take `(safe : Bool := true)`. The plain
  form is emitted with `(safe := false)` and throws `.illegal` (`Zig.Error.ifSafe`).
- **Ops without a checked form.** Their Sema check is a `cond_br` before the op (verified on real
  0.16.0 and 0.17.0 exports). Integer division by zero, the division `minInt / -1` and the union
  accessor wildcard throw `.illegal`.
- **Unchanged safe outcomes.** For example `lightOf` (`intcast_safe` to an enum) is still
  `.panic`, and `Proofs/Variants` `lightOf_invalid` is unchanged.
- **Rules and witnesses.** The library rules over these ops (`add_step`, `add_ok`,
  `WP.liftMem_add`, `intCast_step`, the literal simprocs and the others) are generalized over
  `safe`; no new rule is added. `unsafe-panic` is fixed, and `Fixed.lean` proves `.illegal` for
  every unchecked op of `up.zig`. CI runs `soundness-1014/check.sh --require-fixed unsafe-panic`.
- **S3b: fixed.** Row 13 (`@shrExact`) gave `.overflow` for an inexact shift in both forms.
  - Without safety (`shr_exact` alone) that is unchecked IB.
  - With safety, Sema checks *after* the op: `shl` of the result by the count, `cmp_eq` with
    the operand, `cond_br` to `shrOverflow`, in 0.14.1 to 0.17.0. The LLVM backend emits the op
    as `lshr exact`/`ashr exact`, poison on an inexact shift, so the check branches on poison,
    and ReleaseSafe deletes it. In stock ReleaseSafe neither form panics on `3 >> 1`; Debug
    panics. This holds for 0.14.1 to 0.17.0 (the [upstream draft](../upstream/shr-exact-check-poison.md)
    has the runs and the IR). `illegal-behavior/native/` records the same rows for 0.16.0. So
    `.overflow` was wrong for the checked form too, and telling the two forms apart would not
    have fixed it.
  - `Zig.shrExact` throws `.illegal` on an inexact shift in both forms; the AIR, Canon and
    Normalize are unchanged. For a build that keeps the check (Debug, a self-hosted backend),
    this over-approximates its panic.
  - The other ops (`shr-unsafe/family.zig`, the same builds and versions): every other integer
    safety check panics natively on a violating input. That covers `@shlExact` (Sema emits
    `shl_with_overflow`), the count check `shiftRhsTooBig` (it does not read the result),
    `@divExact`, `@divTrunc`, `@divFloor`, `/`, `@rem` and `@mod` (zero, `minInt / -1`, remainder;
    each checked before the op), and `+`, `-`, `*` and negation, scalar and vector (overflow
    intrinsics). It also covers `@intCast`, `@intFromFloat` and `@enumFromInt`. Only
    `@shrExact`'s check reads a poison-producing op.
  - Case `translator/shr-unsafe`, a real 0.16.0 export (the 0.17.0 export of `shr.zig` is the
    same but for its version fields). `ShrUnsafe.lean` (one of the forms is `.overflow`) no
    longer holds. `Fixed.lean` proves `.illegal` for both forms and the value for an exact
    shift. CI runs `--require-fixed … shr-unsafe`.

## S4. Non-strict protocols discharge `.unspecified` (SOUNDNESS, claim reading)

**Location.** `ZigLean/Conc/Logic.lean:194`, `Proto.Safe`:

```lean
| .leaf (some (.error e)) => P.strict = false ∨ e = .stackOverflow
```

So `run_sound` states "every `ok` result satisfies `QM`" and discards every error. That is right
for an error that stops the native program (`.panic`, a trap) and for illegal behaviour
(`.illegal`). It is wrong for `.unspecified` and `.unsupportedTimer`: illegal-behavior.md defines
`.unspecified` as "Zig leaves the result open. This is not IB", so the native program goes on and
returns.

**Counterexample** (`nonstrict-unspecified/NonStrict.lean`, kernel). `main` is `@bitCast` of a NaN
to `u64`, through `Float.toBits?`. `main_never_returns` uses `run_sound` with a trivial non-strict
protocol and states, in the shape of the published results, that every result of every schedule
satisfies `False`. Natively (`nan.zig`, Zig 0.16.0 ReleaseSafe) the program prints
`7ff8000000000000` and returns.

The model throws `.unspecified` in several ordinary cases: a racing mixed-size atomic (§R1 below),
a pointer `cmpxchg` whose identity and address disagree, `@min(+0.0, -0.0)`, an `f80` conversion
of an invalid value, and undefined bytes. Every one of them is dropped from a non-strict claim.

**Affected shipped results.** These use `run_sound` with no `run_safe` companion:

* `Cancel.Group.cancelClient_spec`. "Sampled schedules give no error" is the only evidence that
  no `.unspecified` path exists.
* `Atomics.MPR.mpRelaxed_spec`. Its errors are intended races, which are `.illegal` and
  therefore fine.

Every other `run_sound` user in `Proofs/` also proves `run_safe` in strict mode. These results
are not registered claim heads, so `claims.py` does not accept them. They are, however, the
theorem-inventory statements of the concurrency case studies.

**Structural fix.** The non-strict error leaf admits only errors that stop the native program or
are illegal behaviour: `P.strict = false ∧ e.nativeStops ∨ e = .stackOverflow`, where
`nativeStops` holds exactly for `.panic`, `.overflow`, `.divByZero`, `.outOfBounds`,
`.unreachable`, `.illegal`, `.trap` and `.deadlock`. `.unspecified` and `.unsupportedTimer` then
need a proof of absence even in partial correctness, as `FTriple` already requires.

**Status (2026-10-15): fixed.**

* **The error leaf.** `Proto.Safe`'s error leaf is `Proto.ErrOk`: exactly the fix above, with
  `Error.nativeStops` in `ZigLean/Basic.lean`.
* **Scheduler errors.** A futex wait's own errors must stop too: `Step.wait` has a conjunct for
  them. `run_native` covers errors in every mode: a run's error is a native stop
  (`Error.nativeStops`, which includes a stack overflow). `run_spec`, `run_sound` and `run_safe`
  keep their statements.
* **Proof obligations.** No new judgment: each step's error premise is a plain statement about
  its outcomes, `∀ e, (x.run m).run = some (.error e) → e.nativeStops`
  (`ZigLean/Conc/Lemmas.lean`). Stores, frees, allocations and race checks throw only `.illegal`
  or `.stackOverflow`; a load's error stops when its bytes decode; an atomic op's error stops
  when it has no mixed-size location and its message decodes.
* **The shipped results.** Each proof supplies only its invariant's facts to general library
  lemmas. `Cancel.Group.cancelClient_spec` shows its futex word holds a `u32` (`status_bytes`,
  for `futexWait_native_of_curBytes`). `Atomics.MPR.mpRelaxed_spec` shows that its flag is a word
  with one atomic location (`SingleLoc`) whose messages hold 0 or 1 (`flag_single`, `flag_vals`,
  for `atomicStoreAt_native_single`/`atomicLoadAt_native_single`), and that the racing read of
  `data` throws `.illegal` before it decodes. Their `fsym` walks take each raw `liftMem` step by
  `WP.liftMem_native`, whose error premise the library's `@[fsym_run]` outcome facts discharge
  from these invariant facts (engine ledger #errok-native, closed).
* **The counterexample.** `NonStrict.lean` no longer elaborates: its NaN `@bitCast` throws
  `.unspecified`.

## S5. The hand models' futex wake count is not the native one (SOUNDNESS, reported 2026-10-16)

Added after the audit. It was raised in the coordinator/Codex design discussion on PR #397
(Event's finite wake, 2026-10-16), which asked for it to be confirmed as a model finding in its
own right. STD-05 step A files it here, with the 3-waiter scenario as the regression that the
translated wake must pass.

**Scope of evidence.** `WakeCount.lean` checks Lean model calls, not native execution,
and does not refute the unchanged singleton-waiter Event theorem. The
[seen-floor audit](seen-floor-frame-obstruction.md#native-wake-correspondence-and-lifecycle-boundary)
retains the four-version source pins and required translated-wrapper regression.
Same-state and whole-run native correspondence, and a live target-correct waiter
bound, remain separate obligations; mutable `pid_max` alone does not establish
that invariant.

**Location.** `Thread.Futex.wake` (0.14.1, 0.15.2) and `Io.futexWake` (0.16.0, 0.17.0) select
hand models (STD-05; `Zig.threadFutexWakeC`, `Zig.futexWakeC`, `ZigLean/Conc/Call.lean`). Both
emit the scheduler's `SyncOp.wake p n`, which wakes exactly `min n k` of the `k` threads queued
at `p` (`Thread.wakePick`; `Thread.wakePick_length`, `ZigLean/Sep/Os/OsFutex.lean`). Std's code
calls the OS instead:

* macOS: `__ulock_wake(UL{ .op = .COMPARE_AND_WAIT, .NO_ERRNO = true, .WAKE_ALL = max_waiters > 1 },
  ptr, 0)`. With `WAKE_ALL` every waiter wakes (0.15.2 `Thread/Futex.zig:234-242`; 0.16.0
  `Io/Threaded.zig:1141-1147`; 0.17.0 `1145-1151`).
* Linux: `futex_3arg(ptr, .{ .cmd = .WAKE, .private = true }, @min(max_waiters, maxInt(i32)))`.
  The kernel's `nr_wake` is an `int`, so at most `2^31 − 1` threads wake (0.15.2
  `Thread/Futex.zig:287-290`; 0.16.0 `Io/Threaded.zig:1128-1131`; 0.17.0 `1132-1135`).

**Counterexample** (`futex-wake/WakeCount.lean`, kernel):

* `hand_leaves_one`: with three threads asleep at `p`, the hand model's `wake(p, 2)` leaves one
  asleep, under every choice of the oracle.
* `native_wakes_all`: the OS model of macOS's call (`__ulock_wake` with `WAKE_ALL`, OSF-02) wakes
  all three, under every choice.
* `native_clamp`, `hand_wakes_more`: the Linux kernel wakes at most `2^31 − 1`
  (`Linux.wakeLimit_le`, every `val`), while the hand model's `wake(p, maxInt(u32))` wakes every
  one of `2^31` waiters.

The file `#guard`s that a std wake still selects a hand model, so it elaborates while the finding
is open. `check.sh` prints `S5-futex-wake-count: vulnerable` until then.

**Impact.** The memory after the wake differs from native in both directions. No false native
statement was derived from it:

* macOS (the model wakes fewer). A native run in which a third thread wakes has a model run with
  the same outcome. In that run the third thread returns spuriously in place of its sleep: the
  scheduler's `spuriousWake` option, or the `EINTR` option of the OS wait, which std's wait treats
  as a return. The scheduler then delays it until after the wake. Std's futex API allows spurious
  returns, and every std caller checks the word again. The model only has more outcomes, for
  example the third thread asleep at the end, which is `.deadlock`. A no-deadlock proof then
  fails; it cannot hold falsely.
* Linux (the model wakes more). The difference needs more than `2^31 − 1` threads queued at once.
  Linux's thread ids exclude that natively (`pid_max ≤ 2^22`). The model has no such bound
  (OST-03 makes ids distinct and positive, not bounded; a live-thread bound is open in the PR #397
  discussion).

So by the taxonomy above this is a model-fidelity finding, nearer HARDENING than SOUNDNESS. It
stays recorded as SOUNDNESS because the state divergence is real and kernel-checked, and the
Linux direction (the model wakes more than native) is the unsound direction in principle. Only
the native thread bound excludes it, and the model does not state that bound.

**Structural fix.** STD-05 deletes the hand rows and translates std's wake down to the OS rows
(`futex_3arg`, `__ulock_wake`; OSF-02), whose model has the native count: step D for
`Thread.Futex` and step E (an open architecture question) for the `Io` futex. Step A, the generic
rules for those rows, is in `ZigLean/Sep/Os/OsFutex.lean` and the lock, word, event and condition
rules next to them. Its regressions in `tests/roadmap/os-threads/Check.lean` check that
`__ulock_wake` with `WAKE_ALL` wakes all three waiters, and the Linux clamp.

**Status: open** (steps D and E). The hand rows bypass the OS rows in more than the wake count:
[S6, finding 4](#s6-hand-rows).

## S6. OS futex keys, validation and CHILD_CLEARTID (SOUNDNESS, fixed for the OS rows)

Reported during the Task19/STD-05 primitive review on PR #437, before activating the translated
Thread wake. The existing OS primitive needs correction independently of S5's hand-row removal.
The counterexamples use the actual definitions in `ZigLean/Os/Futex.lean` and
`ZigLean/Os/Thread.lean`; they do not replace those definitions or change a client contract.

**Regressions** (`futex-primitive/Regression.lean`; the former witnesses of
`futex-primitive/CurrentModel.lean` are replaced by the key regressions below):

* `unaligned_wake_einval` (regression): actual Linux private WAKE at address 4097 returns
  `-EINVAL` with an empty queue, as a complete `Sched.runTrace` observation. The former return-zero witness is
  replaced by this positive corrected expectation. The OS runtime controls also cover full
  unchanged state at depth zero, both accepted flag modes, timeout-copy precedence and aligned
  private WAKE without a word access. The raw WP rules expose immediate EINVAL; existing
  lock/Event headers derive aligned success from their block invariants.
* `private_wake_skips_shared` (fixed): the former witness `private_wakes_shared` showed the
  shared and private WAIT definitions equal, discarding the mode, and the private WAKE removing a
  shared waiter. The queue entry is now a `FutexKey` with the domain
  (`Thread.futexWait p e shared` queues `Block.key o shared`, Linux's `FUT_OFF_MMSHARED`): the
  two WAITs stop in their own domains, and the private WAKE leaves a shared waiter queued
  (returns 0) and wakes a private one (returns 1).
* `equal_address_wakes` (fixed): the former witness `equal_address_ptr_miss` had two live blocks
  at 4096 and 4100 give distinct provenance pointers for one-past A and start B, both at numeric
  address 4100, and the private WAKE through one-past A return 0. The key is now the `usize` of
  the numeric address (`Mem.keyAt`, as `get_futex_key`), so that WAKE wakes start B's waiter and
  returns 1.
* `cleartid_over_wake` (fixed): the former `cloneExit` continuation cleared the word and woke
  both seeded raw waiters. Linux's `mm_release` uses shared `FUTEX_WAKE` with count 1, so wakes
  at most one. `cloneExit` now wakes at most one, the oracle's choice, in the same turn and pick
  as the store. The regression `cleartid_wakes_one` replaces the witness: with two raw waiters
  queued, the pick has exactly two options, each clears the word and wakes one waiter, and the
  other stays queued. Neither witness establishes two valid std join-handle owners or a false
  shipped client termination theorem.

Every assertion here except `unaligned_wake_einval` observes the `CoN` call frontier and its
actual continuation before scheduler completion. Their definitions retain the original input thread records rather
than rewriting them to force completion. The actual primitive still performs its effects,
including `cloneExit`'s `markExited` update. Completing such a seeded run also invokes
`Thread.checkJoinedByChild`, a separate handle-ownership obligation;
the primitive assertions make no claim that those whole runs complete. They are kernel-checked
state witnesses, not native executions or proofs about every client schedule.

**Primary sources.** Linux v6.16, commit
[`038d61fd642278bab63ee8ef722c50d10ab01e8f`](https://github.com/torvalds/linux/tree/038d61fd642278bab63ee8ef722c50d10ab01e8f):
[`get_futex_key`, core.c:521–628](https://github.com/torvalds/linux/blob/038d61fd642278bab63ee8ef722c50d10ab01e8f/kernel/futex/core.c#L521-L628)
defines address validation and key construction;
[`mm_release`, fork.c:1418–1428](https://github.com/torvalds/linux/blob/038d61fd642278bab63ee8ef722c50d10ab01e8f/kernel/fork.c#L1418-L1428)
clears the word and invokes shared wake-one. These pinned source comparisons supply the native
side of the mismatch; the Lean witnesses check the current model side.

**Correction boundary.** The agreed direction is one canonical numeric-address/domain key
through the existing queue, scheduler and protocol rules, retaining `Ptr` for word access.
Validation follows each operation; unsupported shared-object aliases stay fail closed. No
default domain for an unqualified `Io` implementation, shadow queue, new proof framework or
weakened client statement is justified by this finding. The maintainer approved OST-02's
shared wake-one correction and OSL-01 in [437/6262067015](https://github.com/riventic/air2lean/pull/437#issuecomment-6262067015);
the catalogue changes are separate from this runtime correction. `cloneExit` now wakes at most
one raw waiter; the Darwin lock representation/interface is not implemented here.

**Named validation scenarios** (coordinator review465/6267927217). All of them are now
resolved: exactly where the native result is known, and otherwise as a documented conservative
refusal. The regressions are in `Regression.lean`, and the runtime controls are in
`tests/roadmap/os-threads/Check.lean`.

* **Darwin WAIT and WAKE address validation (fixed).** xnu-12377.121.6
  [`sys_ulock.c:571`](https://github.com/apple-oss-distributions/xnu/blob/ac9718fb1af618d5ce8678d0dc6e8a58f252216f/bsd/kern/sys_ulock.c#L571)
  rejects a null or unaligned WAIT with `EINVAL` before the compare. `:966` rejects a null
  WAKE with `EINVAL`, not `-ENOENT` as first recorded; an unaligned WAKE looks up its key and
  finds no waiter. `Darwin.ulockAddr` models these cases. The regression is
  `ulock_null_einval`.
* **Darwin WAIT's return value (fixed).** The model returned `0` after a wake, a spurious
  return or a mismatch. xnu-12377.121.6
  [`sys_ulock.c:826`](https://github.com/apple-oss-distributions/xnu/blob/ac9718fb1af618d5ce8678d0dc6e8a58f252216f/bsd/kern/sys_ulock.c#L826)
  returns `--ull_nwaiters`, the other threads still waiting at the key, which is non-negative
  (asserted at `:857`). Counterexample: two threads wait at a word, and a third wakes one of
  them. The woken thread returns `1` natively, but the model could only return `0`. A word
  that is not resident returns `-EFAULT` (the `copyin` at `:663` runs under a spinlock, which
  makes any VM fault fail, `:652–657`). Now the oracle picks `-EFAULT` or any non-negative
  `c_int` at one more stop (`Darwin.ulockResult`). Std tests only `status >= 0` and treats
  `EFAULT` as a spurious return, so no client theorem changed. `ENOMEM` (`:636`) cannot happen:
  `zalloc_flags(Z_WAITOK)` never fails from a zone that is not exhaustible
  (`osfmk/kern/zalloc.h:383–390`), and the kalloc-type zone of `ull_zone` never is
  (`zalloc.c:8795`, `:8805`). `EDOM` (`:646`, `:1012`) needs another opcode at the key. The rows
  make every op other than `COMPARE_AND_WAIT` `.unspecified`, but `os_unfair_lock`'s
  `UL_UNFAIR_LOCK` at a `std.Thread.Mutex` word on macOS stays a gap of the lock's rows
  ([finding 4](#s6-hand-rows)). The regression is `ulock_wait_nwaiters`.
* **Process-shared and 64-bit ulock (fail closed, unchanged).** These requests stay
  `.unspecified`, outside the process-local 32-bit model.
* **Linux `access_ok` (fixed).** An address with bits 63 and 55 set, including an aligned
  negative offset as a `usize`, returns `-EFAULT` before a key or queue lookup. It is a kernel
  address on x86_64, also with LAM, and on aarch64, also under the tagged-address ABI, whose
  `untagged_addr` sign-extends bit 55. Any other address at or above `2^63`, such as `2^63`
  itself, is a user address under that ABI and is refused (`.illegal`). The regression is
  `access_ok_efault`.
* **Linux shared key without a backing mapping (conservative refusal).** A shared key needs
  `get_user_pages_fast`. The model knows the page only for a live writable word
  (`Mem.wordAt`). At any other address it says `.illegal`, never a returned 0. Natively this
  is `-EFAULT` for an unmapped page, a key for a page mapped outside the model, or an
  inode-based key for a read-only file page. The private key needs only a user address: any
  address below the end of a block the run placed (SEM-07) forms it. A private address above
  every block depends on the target's address-space limit and is also refused. The
  regression is `private_key_shared_refusal`.

WAIT's word read after validation keeps its conservative refusal: a bad pointer is
`.illegal` where native code returns `-EFAULT`. Every refusal is `.illegal` where native code
returns an error code or forms a key, so a proof that a program never reaches it is
stronger than the native fact.

**The keyed queue** (PR #668). `Mem.waiters : Array (ThreadId × FutexKey)`; a WAIT queues the
key of its word in its domain, a WAKE (`Thread.futexWake k`) wakes at a key, and the OS rows form
the key from the validated address (`futexKeyOf`). The scheduler's `futexWakeC` resolves the
pointer's private key in the memory of the wake (`Thread.futexWakePtr`). Protocol invariants
name their word's waiters by the word's total key (`Mem.wordKey`, `LockWord.key`, `Word.key`),
which reads only the block's address; a frame step keeps every block's address
(`FStepIn.addrs`, #681), so the keys stay. Two live words have different keys only in a memory
with the live layout (`Mem.keyAt_ne`, premise OSF-02); FLock's invariant has it from its
`FOwned`. No client statement is weakened.

**Status: fixed (OS rows).** `check.sh S6-futex-primitive` reports `fixed (OS rows)` once every
regression elaborates; an elaboration failure prints `FAILED` and returns nonzero.
`--require-fixed S6-futex-primitive` passes. The std hand rows' scope stays open as
[finding 4](#s6-hand-rows). No translated Thread S5 subcase or aggregate S5 status changes in this
audit addition.

<a id="s6-hand-rows"></a>
### S6, finding 4: std's untimed futex calls bypass the OS rows (SOUNDNESS scope, in progress)

Reported 2026-11-05 (lane S6b). **Maintainer decision 2026-11-24: the end state below is
approved** (D, E and F; the refinement proof is rejected). Progress, slice by slice (engine-ledger
row `s6-futex-hand-rows` lists what is still transitional and when it is deleted):

| Slice | State |
|---|---|
| D1: the OS wake rows are bound (`os.linux.futex_3arg`, `os.linux.futex_wake` for 0.14.1, libc's `__ulock_wake`; OSF-02) | done |
| D2: `Thread.Futex.wake` (0.14.1, 0.15.2) is translated down to them; its hand row is deleted | done (decisions below; premise THR-12) |
| D3: `Thread.Futex.wait` (0.14.1, 0.15.2) is translated down to the OS wait rows; its hand row is deleted | done (maintainer decision 2026-12-21: `FLock.Fits` PartStep; the big-endian targets reject the call, OSF-01 is unchanged) |
| F: `os_unfair_lock_*` are OS rows (OSL-01); the STD-06 rows are deleted | done: `Thread.Mutex.DarwinImpl` is translated over `extern:os_unfair_lock_lock`/`_unlock`/`_trylock` (`ZigLean/Os/UnfairLock.lean`); the `-EDOM` of a `COMPARE_AND_WAIT` at a lock word stays a gap |
| E: the `Io` futex is a contract that `Io.Threaded`'s translated code proves; the last STD-05 rows are deleted | open |

**Obstruction of D2 (2026-11-24, for the maintainer).** The hand wake has no loop. The translated
macOS `Thread.Futex.DarwinImpl.wake` repeats `__ulock_wake` on `EINTR`, so it is a loop and each
repeat ticks. `ResetEvent.set` reaches it, and two statements do not admit that tick:

1. `EventImpl.set_wp` states no caller part, because `set` ticked in no implementation
   (`ZigLean/Sep/Sync/LockRules.lean`, §Caller parts). With the translated wake it ticks on
   macOS, so the contract needs the caller part of an operation that may tick (`set_pre`,
   `set_post`, `set_unmetered_pre`, as `wait` and `CondImpl.signal` have): a statement change
   of the contract and of its clients (`Proofs/Shared/Handoff/Ops.lean`,
   `Proofs/Threadsync/WaitGroup/Task.lean`).
2. WaitGroup's last `finish` sets the event at the lock place `gone` (decision 2026-11-03,
   engine-ledger row `l11-waitgroup-rwlock-impl`). The tick rule (`FLock.Fits.wp_tick_exact`)
   needs a non-gone place: a lock-gone thread has no part that pays a tick, and the scheduler
   gives it only existence, not "not joined". Failure scenario: `Proofs/Threadsync/WaitGroup`
   on the macOS translation, at the first tick of `DarwinImpl.wake`'s loop in the finisher.

A hand row for macOS only is not possible (a row has no target, and the example's `filter` is
shared) and would keep the under-waking wake (`hand_leaves_one`). On Linux the translated wake
has no loop: the branch `claude/s6-futex` deletes the row and proves the Linux translations.
Options: (a) the `set` caller part in `EventImpl`, plus a tick rule for a lock-gone thread that
still owns its part, with existence from the scheduler's resumption; (b) the `set` caller part,
plus WaitGroup's finisher keeps a non-gone place until `set` returns (the waiter's whole-`Tally`
read then needs another exclusion argument than "the only non-gone thread"). Recommended: (a).

Decided (maintainer, 2026-11-24): (a), with `FLock.PartTick` admitting a gone thread that exists
and was not joined. Existence comes from the event's invariant (`FEvent.Inv.swex`), but "not
joined" holds in no protocol invariant and the scheduler cannot give it: the model's
`Thread.detach` marks a thread joined while it keeps running. Decided (maintainer, 2026-11-25,
option (ii')): `EventImpl.set_wp_resource` takes, for a `gone` setter, the hypothesis that it is
not joined in any state where it is at a place of the event's code (premise THR-12); WaitGroup
discharges it from its `Shape` (task 1 is joined only at `j1`, after its end). Rejected: widening
`PartTick` to every gone thread.

**Step D3 finding (2026-12-21, fixed): a lock's protocol could forbid the translated wait's stack
push.** Std's `Thread.Futex.LinuxImpl.wait` pushes a 16-byte `timespec` (`allocStack 16 8`) also
for a null timeout, and the Linux `Thread.Mutex.lock` reaches it at the lock place `spin`.
`FLock.Fits` kept the protocol's rest `U` over the lock's own steps, stops and caller ticks
(`PartTick`) only, so `U₀ := m.blocks.size = N` met every obligation and the push broke it
(`soundness-1014/futex-wait/StackStep.lean`, case `S6-D3-stack-step`). Decided (Konstantin Rolf
2026-12-21, maintainer decision via coordinator: FLock.Fits PartStep, S6 D3), option (A):
`PartTick` becomes `FLock.PartStep`, every framed thread-local step on the thread's own part with
the same admission, kept by the new obligation `Fits.pstep` (`U` at a rest alike up to
`Cell.norm`, `Res.Sim`); `Fits.wp_liftPartUnjoined` is the rule and the ticks are instances.
The step carries its whole frame (`FLock.StepFrame`: the other threads' parts, the lock's word
and resource, the protocol's rest), so a `gone` thread's step writes no byte of the lock's
resource (WaitGroup's counter). Rejected: a framing premise on `MutexImpl`, a stack-free wait
model, and restricting the lock to a special `U`. The case is fixed: `U₀_step` (the old proof
under the new obligation) no longer elaborates, and `StackStepCovered.lean` shows every
protocol with the lock keeps its invariant over the push.

**Review finding of D1 (2026-11-24, fixed): a macOS wake of nobody may return `0`.** The OS
model returned `-ENOENT` for every `__ulock_wake` that woke nobody. In xnu-12377.121.6
`ulock_wake` (`bsd/kern/sys_ulock.c`), `-ENOENT` comes only from `ull_get(…, ULL_MUST_EXIST)`
finding no `ull`; the wake-one result of `waitq_wakeup64_one` is discarded and `WAKE_ALL` leaves
`ret` at `0`. A waiter holds its `ull` from the start of its wait until its cleanup after it runs
again. Counterexample: A waits at `p`; B's `__ulock_wake(p)` wakes A; C's `__ulock_wake(p)` runs
before A does, finds A's `ull`, wakes nobody and returns `0`, an outcome the model lacked, so a
caller that reads `0` as "a waiter was woken" was proved against too few outcomes. Binding the row
(D1) makes the model reachable from translated code. Fix: the code is `Darwin.wakeCode live r`,
with `-ENOENT` or `0` after a wake of nobody by the oracle's `live`, picked at a stop before the
wake (the model tracks no `ull`); rules `WP.ulock_wake`, `WP.pick_stay`, `FLock.wp_pick`;
regressions `tests/roadmap/os-threads/Check.lean`, `SepAuto/WPOsFutex.lean`. Std's
`DarwinImpl.wake` and `Io.Threaded`'s wake return on both codes, so std's behaviour is unchanged.

The text below is the finding as reported.

**Location.** Std's untimed futex calls bind to hand rows (STD-05,
`Air2Lean/StdModels.lean:243–244` for 0.14.1/0.15.2 `Thread.Futex.wait`/`wake`, `:240–242` for
0.16.0/0.17.0 `Io.futexWait`/`futexWaitUncancelable`/`futexWake`). Those rows emit the
scheduler's sync ops directly (`threadFutexWaitC`/`threadFutexWakeC`, `ZigLean/Conc/Call.lean:248`,
and `futexWaitC`/`futexWaitCancelableC`/`futexWakeC`). Only the OS *wait* rows are bound
today: std's `Thread.Futex.timedWait` (0.14.1, 0.15.2) is translated down to
`Linux.futex_4arg` and `Darwin.__ulock_wait*` (`StdModels.lean:295–300`). The OS wake rows
(`futex_3arg`, `__ulock_wake`) and `Linux.cloneExit` are bound by nothing yet. They wait for
the planned `--thread-model translated` cut points (`docs/std-models.md` §Thread model), and
std's join is the hand `joinC` (STD-02). The two paths share one queue: an OS-row timed waiter
is woken by the hand `.wake`.

The hand `.wait` needs a live in-bounds word (`Thread.futexWait`'s `access`), so a bad address
is `.illegal`, which is conservative. The hand `.wake` checks no alignment and no `access_ok`:
it resolves the private key by numeric address (`Thread.futexWakePtr`) and wakes `min n k` of
that key's waiters. The STD-06
`Thread.Mutex.DarwinImpl` rows model `os_unfair_lock` the same way, without the kernel. This
conflicts with CLAUDE.md's "Never hand-write a model of a std module": `Thread.Futex`, the futex
part of `Io.Threaded` and `os_unfair_lock` are modelled by hand in place of their translation.

**Failure scenarios.**

1. *The hand wake wakes more than the kernel* (the unsound direction, kernel-checked):
   `futex-wake/WakeCount.lean` `hand_wakes_more`. With `2^31` threads asleep at `p`, std's
   0.15.2 Linux `Thread.Futex.wake(p, maxInt(u32))` wakes all of them in the hand row. The
   kernel's `nr_wake` is at most `2^31 − 1` (`Linux.wakeLimit_le`), so natively one stays
   asleep. A default-mode no-deadlock (strict) proof of a program with that many waiters covers
   a run that ends, while natively that thread sleeps for ever. Only the absent live-thread
   bound (§S5) separates this from a false shipped theorem.
2. *Most corrections do not reach translated programs.* The wake and exit regressions
   (`cleartid_wakes_one`, `unaligned_wake_einval`, `access_ok_efault` for WAKE, S5's
   `native_wakes_all`) are statements about rows that no translation reaches yet. Only the wait
   corrections (`ulock_wait_nwaiters`, the WAIT validation) reach a translated timed wait. The
   queue key lives in the scheduler queue that both paths share, so the canonical key (#668)
   also reaches the hand rows. Even then the hand rows keep their own wake count and skip
   validation. So S6's status covers the OS rows, and it says so.
3. *EDOM at a mutex word* (unmodelled native outcome). On macOS 0.15.2, thread A blocks in
   `m.lock()` of a `std.Thread.Mutex`, so the kernel's ull at the lock word has opcode
   `UL_UNFAIR_LOCK`. Thread B calls `Thread.Futex.timedWait` on the same word (a type pun of
   `m.impl.oul`). Natively B's `__ulock_wait2` returns `-EDOM` (`sys_ulock.c:646`, before the
   compare), and std 0.15.2 reaches `else => unreachable`. In the model, A's wait is a hand
   `.wait` without an opcode, so B only mismatches or sleeps. The program is pathological, but
   the translator admits it.
4. *Each OS fix must be written twice.* macOS `WAKE_ALL` (S5) is fixed on the OS row
   (`native_wakes_all`) but still wakes `min n k` in the hand row (`hand_leaves_one`). Each
   later OS change (keys, domains, return values) drifts in the same way unless someone copies
   it into the hand row. No check ties the two together.

The pointer-keyed hand wake wakes a subset of the threads that the native numeric key would
wake. That only adds outcomes, because a missed wake is matched by the waiter's spurious
return (§S5, impact) and a strict proof then fails. So scenarios 1 and 3 are the only unsound
directions found so far.

**Proposed end state** (to agree with the maintainer):

* **`Thread.Futex` (0.14.1, 0.15.2): route through the OS rows.** Delete the
  `Thread.Futex.wait`/`wake` hand rows, and translate std's code down to `futex_4arg`/
  `futex_3arg`/`__ulock_*` in every thread model. This is STD-05 step D. The scheduler's
  `.wait`/`.wake` then stay only as the kernel queue under the OS rows (`Os.futexWait`,
  `Os.futexWake`), never as a std model. The sep-auto `WPOsFutex` rules are already the proof
  side of that path.
* **`Io.futexWait*`/`futexWake` (0.16.0, 0.17.0): a contract plus proved implementations, not a
  hand model** (STD-05 step E, `docs/interfaces.md`). `Io` is an interface (a vtable). A client
  that calls through it must hold for every implementation. So the hand op's role is the
  generic contract. That contract must over-approximate every implementation, for example "wakes
  up to `n` and at least one if any is queued". Then `Io.Threaded`'s translated futex code (over
  the OS rows) proves that contract once per version and target. An implementation without that
  proof is rejected (fail closed). Today's hand op is not such a contract, because
  `hand_wakes_more` is outside the Linux behaviour.
* **`os_unfair_lock` (STD-06): an OS row.** Model `os_unfair_lock_lock`/`unlock` as libc rows
  over the same kernel queue, with the ulock opcode in the queue entry, so that a
  `COMPARE_AND_WAIT` at a lock word returns `-EDOM` (scenario 3). Until then, the gap is
  recorded in OSF-01.
* **Rejected: keep the hand rows and prove them a refinement of the OS rows.** As stated today
  the refinement is false (scenario 1). After the hand row is fixed it would be a second copy of
  the OS semantics, which needs a re-proof after every OS change (scenario 3). It is right only
  in the contract form above, where the hand op is the interface's specification and not a
  model of `Thread.Futex`.

## F1. The `std` module is not bound to the reviewed sources (FAIL-OPEN)

**Location.** `zig-patch/air-json/identity.zig:129` writes `std` for whatever `zcu.std_mod` is.
`StdModel.qualifies` (`StdModels.lean:96`) checks the Zig version only. The `StdReview.sha256`
rows are checked only by a test (`tests/roadmap/models/test_std_sources.py`), never against the
input.

**Counterexample** (`translator/libdir-spoof`). The patched compiler's lib was copied with
`allocator-create.patch` applied, so `Allocator.create` always returns `error.OutOfMemory`. The
case was exported with `--zig-lib-dir`.

* The export still says `zig_version 0.16.0` and `module: std`.
* `h.made` translates to `Zig.Allocator.create p0 4 4`, and `LibSpoof.lean` shows the model
  result 5.
* Natively `made` returns 0.

`-Mstd=` overrides fall into the same case.

**Structural fix.** The exporter records, in the profile, the SHA-256 of each std file that
defines a model or a special type, or one digest of `lib/std`. The translator compares it with
the model's `StdReview` row and rejects a mismatch. If that is not wanted, add a premise
"unmodified std" with an ID and list it in every claim that uses a std model.

**Status: fixed, in the exporter.**
- **Why not a profile field.** A new field would change every committed export, so the binding
  sits where the module identity is made.
- **Table.** `zig-patch/build.sh` writes the SHA-256 of every file of the verified source tree's
  `lib/std` as Zig installs it (`*test.zig` blank) into the exporter. After the install it
  checks the table against the installed `lib/std`.
- **Exporter.** `identity.zig` `stdReviewed` checks that the std root file is `std.zig` and
  compares every std file the compilation loaded with that table, once per compiler update. On
  any difference (an edited `--zig-lib-dir`, `-Mstd=`) it names the module `std@modified` and
  warns.
- **Translator.** It rejects every identity of that module (`Identity.modifiedStd`), so no std
  model, special type or panic handler can bind.
- **Unchanged exports.** Exports with the unmodified std, or with an identical copy, are byte for
  byte unchanged. No premise is added: the binding is the exporter's, under TRU-02.
- **Tests.** `libdir-spoof` was re-exported with the new exporter and is rejected.
  `tests/roadmap/module-identity/check.sh` case 5 exports live on every version.

## F2. Allocator contracts have no non-vacuity obligation (FAIL-OPEN)

**Location.** `ZigLean/Sep/Alloc/AllocSpec.lean`: `FAllocInv` and `FAllocSpec`, and
`ZigLean/Sep/Iface/Dispatch.lean`: `CAllocSpec`. The implementation picks the invariant `I`:
`own`, `tok`, `fee` and `fits`. `fee_add` holds for a fee that never holds, since
`False ⋆ False = False`. `AllocNeg.not_fallocSpec` refutes bad allocators only under the extra
premise `hsat` that the fee holds somewhere. That premise is not in the contract, and no
allocator proof states it: not `AllocFba.fallocSpec`, not `PageAlloc.fallocSpec`, not the arena.

**Counterexample** (`contract-vacuity/FeeFalse.lean`, kernel). `trap` throws `.illegal` at every
entry. With `own := emp`, a token that never holds and a fee that never holds,
`trap_spec : FAllocSpec FLogic.total trap ctx I` holds. That is the total contract, satisfied by
an allocator whose every call is illegal behaviour.

Client proofs stay sound: a client must supply `I.fee φ`, which it cannot do for this `I`. But
"allocator X satisfies the allocator contract", the per-implementation half of
"build generic, prove individual items against it", is not evidence of anything without a
witness.

**Structural fix.** Make the witness part of the contract. Each implementation proves
`FAllocSpec … I` together with `I.Reachable`, an `EUpd` from the state right after the
allocator's `init`, or from its globals at program start, to `I.own ⋆ I.fee φ` for some
`φ > 0`, plus `I.fits n k` for some `n > 0`. The interface lemmas (`not_fallocSpec`) then take
`I.Reachable` instead of `hsat`. This is the mechanism of §Vacuity mechanism applied to a
contract.

**Status (2026-10-15): assigned to P09.** Maintainer decision 2026-10-15: every allocator
instance must come with a creation triple from its hand-stated creation precondition to `I.own`
and an `FAdmit` companion for that precondition ([invariant-synthesis.md](../invariant-synthesis.md),
decision 2). That is P09's acceptance; until it lands the FBA, page allocator and arena are still
open, and `contract-vacuity/FeeFalse.lean` still type-checks.

**Task10 audit follow-up: visible-family admission is unresolved.** The full-state kernel control
[`CreationFamily.lean`](../../tests/roadmap/invariant-synthesis/CreationFamily.lean) proves a
contract and total creation triple for every `n`, with `own := ⟪n = 0⟫` and the native context
capturing `n`. Its post includes state, an available positive fee and an accepted positive
`BitVec 64` request. The existing `nonvacuity_witness creation` is valid by choosing zero, but
`not_admit_pre_one` and `not_admit_post_one` rule out the member at one. The guarded variant moves
the same restriction into a proof binder. Exact visible-parameter/post matching and a single
existential `FAdmit` companion therefore do not establish admission for every instance.

The maintainer chose exact applied-instance admission on 2026-10-16
([PR400](https://github.com/riventic/air2lean/pull/400#issuecomment-6209913710)). A checked client
must carry `FAdmit` of that same creation precondition at its actual arguments; its complete
dependent context remains in the audit. Hand-stated parameter roles remain specification, not
proof that those arguments are fresh ghosts. An existential fresh post also cannot authenticate
arbitrary applied fresh values. Requiring admission for every arbitrary raw pointer/buffer is
false; accepting one convenient capacity for an entire family is insufficient.

The permanent mechanism must extract the resources and arguments of translated initialization
or program start and discharge admission through general `fsym` rules and start-memory lemmas.
The old experiment on `codex/cx-allocator-creation-wip` (commit
`54a6228c40d8c0ace742e03087e41531b26e8263`) is preserved. Its roughly 90 lines of manually
selected FBA seed storage and resource rearrangement were removed from active implementation;
they do not provide general automatic admission. The resumed generic transport/claim-checking
work remains WIP. The native Page creation and admission companions now derive the real null
hint from `PageLinux.mem0` for every placement and arbitrary input stream, using the generic
`FAdmit.At.global_aptsE` rule. Both sequential and concurrent companions have passed kernel
extraction and complete proof-and-type closure checks without legacy judgments or Strength;
the actual missing-companion environment rejects both contracts. The superseded unused
per-start wrappers were removed after the shared start-claims library reached main.

The draft application gate itself had a reproducible traversal defect: closing a let or lambda
body could recreate its parent's memo key, so the body was skipped. The original 187-theorem
kernel audit passed while `named_hidden` incorrectly verified and the invariant/let aliases
incorrectly reported no creation obligation. This was a metadata-gate defect, not a kernel
soundness finding. The collector now keys the exact scope and pending context as well as the
closed expression. It inspects local declared types at every actual use and follows checked
projection heads without rescanning a selected family at invented arguments.

The fresh 225-theorem application audit passes kernel replay and the complete causal assertions:
checked and nested lets and direct/let/projection aliases admit the exact member; mixed zero/one
calls retain both applications and reject the unadmitted member. Hidden named constructors,
invariant aliases, ignored type indices and a producer in an unselected recursor branch reject.
Conservative unsupported alias cases remain rejected. These controls do not complete actual
allocator acceptance.

Actual FBA creation, exact fresh initializer-result binding and the paired real producer/checker
regression remain open. The separate
approved `admission-at-state` engine feature is still pending; its struct, fsym part 2 and arena
prerequisites are on main. Negative vacuity rejection alone is insufficient to close F2, so
`soundness-1014 --require-fixed F2-contract-fee-false` remains nonzero until source-bound positive
FBA and Page acceptance are both wired. F2 remains open (engine ledger
#allocator-creation-admissibility). The small logical impossibility proofs are audit evidence;
the control's program proofs use `fsym` throughout.

| Creation follow-up | Scope | Acceptance |
| --- | --- | --- |
| arena-creation | Open, arena lane after its current rewrite | Derive creation and admission from actual raw initialization through the same generic full-state mechanism, including the positive fee/request and exact visible-argument domain. Reject missing or unbound evidence; no arena-specific proof engine. |

## F3. Witnesses are not tied to the program's start (FAIL-OPEN)

The full-state witnesses (`ZigLean/Sep/Core/Witness.lean`: `FAdmit`, `FLive`, `CAdmit`, `CLive`)
ask for some `Mem.FSeq` memory that holds the precondition. They do not ask for `mem0 σ` or a
memory reachable from it. The adequacy theorems exist (`Core/Init`: `FTriple.run_init`,
`run_init_ok`, `FTotalTriple.run_init`, `*_plain`; `FAdmit.Start`), but no `Proofs/` claim uses
them. Only `tests/roadmap/{global-init,lists-fba,memory-hardening}` do.

The sub-audit's survey of the 76 classified theorems of the 11 claim-carrying `Proofs/` modules
found these without any witness:

* the `CTriple` claims of `Lists.Alloc`, `Lists.Append` and `Lists.Container`; `push_spec` and
  `append_spec` have fixture witnesses in `tests/roadmap/lists-fba` only, and `freeAll_spec`,
  `linkedAdd_spec`, `arrayAdd_spec` have none anywhere;
* every step and loop lemma (capped at `safety`, see S1);
* the `FTTriple` helpers of Cancel, Detach, Deadline, Handoff and Iogroup;
* the legacy `TTriple` `wp_*` lemmas.

`claims.py` reads the generated module but does not require that a functional claim's premise is
reachable from that module's `mem0`.

**Status (2026-10-15): fixed for entry-point roots** (maintainer decision 2026-10-15, option a).
`reachability_witness T := proof` (`ZigLean/Witness.lean`) adds `T.reachable`, `T`'s premise
telescope with the memory pinned to the root's `N.mem0 σ`, computed from `T`'s kernel type and
checked by the extractor like the other companions. `claims.py check_goal` rejects and
`project.py` binds `unwitnessed` a manifest goal whose companion is not `verified`/`trivial`
(`not_required` when the claim names no start memory or no memory).
`tests/roadmap/claims/Fixture.lean` (`ClaimStart`) has a reached and an unreached goal. Library
theorems keep the non-vacuity witness. Allocator implementations: see F2.

## H1–H5

* **H1.** `Emit.lean:3491` emits `| .trap => "throw .panic"`. `@trap()` is an illegal
  instruction, and the outcome should be `.trap` (`hardware_trap`). Fixture: `translator/trap`
  (`t.zig`, `air/`).
* **H2.** `tests/roadmap/alloc-translated/PageAlloc.lean`: `vt.alloc := Sched.soloRun 16 …`. A
  run deeper than 16 has no result and satisfies the partial triple. Use the depth-generic
  `alloc_ct` in the contract (`CAllocSpec`), or quantify the depth.
* **H3.** `Mem.alloc` throws `.stackOverflow` when there is no room, for every kind
  (memory-model.md MM-18, fail-closed point 4). Partial claims allow `.stackOverflow` under
  STK-01, which is about the native stack, not about a heap cell or a thread-local instance.
  Give non-stack kinds their own outcome, or extend STK-01 by name.
* **H4.** Sentinel slices in pure mode drop the sentinel: `s[len]` is `.illegal`, natively
  defined. This is conservative; document it or carry the sentinel.
* **H5.** illegal-behavior.md row 23 is stale (now `.illegal`). For the std rows that select
  hand-written models (`Io.async`, `Future.await`/`cancel`, `Io.checkCancel`, `Thread.detach`,
  `Io.Group.async`), record a maintainer decision or a `legacy-to-retire` deletion plan.

## Reviewed and sound

Each change was checked against three questions: is a false native statement provable, is a
precondition never satisfiable, and does an adequacy path to a real run exist.

| Change | False native statement? | Vacuous precondition? | Adequacy |
|---|---|---|---|
| Mixed-size atomics R1 (#323, `ALoc.overAt`) | No. Retirement needs every access to the shared bytes to have happened before the op. A racing mixed-size access throws `.unspecified`, and an access to the other bytes of a retired location starts a new location from the newest bytes. Older values are lost only on schedules the model makes `.unspecified`. That is fail-closed for error-forbidding logics, but S4 for non-strict ones. | No (`MixedSizeCX.arena_rule`, `HeaderMixCX`) | thread rules → `CTriple` → `WP.call_fowned` → `run_sound`/`run_safe` |
| MM-20 const reads record nothing | No. No write to a `const` global is ever recorded (`accessW`, `recordAccessIn`). The consumer table of memory-model.md §MM-20 checks out. External writers fall under EXT-06. | No (`ConstReadCX`) | as above |
| `CTriple` via `CTriple.Run` (#299) | No. A stop at a non-solo op is `False` (`SyncOp.Solo`), which closes structure audit #1. Resumption needs `MsgCov` or the solo answer; `MsgCov` is carried by `FOwned` and kept by `FStepIn.msgCov`. | witnesses: see F3 | `toSolo` (in-thread `FTriple`), `WP.call_fowned` (`Run.safe`: error leaf = `.stackOverflow` only) |
| `weakCasPtr` (#304) | No. Spurious failure is an option of every matching message (`weakCasOpts`, `weakCasPtrPrep`). The pointer compare gives `.unspecified` where identity and address disagree. | — | `WP.cmpxchgWeakC`, `CTriple.weakCasPtr` |
| Ticks and stack resources (#328) | No. `Mem.ticks` is observed only by `TickAuth`, and the translator emits no `tick` yet, so no claim uses credits for cost. `sp`/`plain` keep stack pushes sound (`push_without_sp_cx`); `noStack` needs `Mem.NoStack`, which the generated `mem0` has (no `withStack`). | `plain` only from adequacy (`initRes_holds_plain`) | `FTriple.run_init_plain`, `FTotalTriple.run_init_plain` |
| Allocator fee (#302) | No for clients, which must hold the fee. | **Yes for implementations: F2** | lists-fba only (F3) |
| ResetLedger | No: ghost state only, and `Holds`/`GOk` are unchanged. The `reset` precondition (the whole epoch token) is reachable from `init`. | — | arena tests only |

## The vacuity mechanism (proposal, not built)

**One companion per claim, computed from the claim's own type, pinned to the program's start.**
`ZigLean/Witness.lean` already computes `T.nonvacuous` and `T.returns` from a theorem's premise
telescope. Add a third, `T.reachable`. For a goal whose root's generated module defines
`mem0 σ = Mem.ofGlobals σ gs`, the companion is:

```
∃ σ xs, FAdmit.Start.reach gs (P xs)
FAdmit.Start.reach gs P := ∃ R, EUpd ((globals gs ⋆ plain) ⋆ gclaims gs) (P ⋆ R)
```

where `P` and `xs` are `T`'s precondition and binders.

* For an `Eq` head it reduces to today's argument telescope.
* For a `Sched.run` statement it is `∃ σ o fuel v m, (Sched.run … (mem0 σ)).run = some (.ok (v, m))`.
  The `*_completes` theorems already have this shape; the mechanism makes them mandatory.
* For an interface implementation (F2) it is `I.Reachable`, the same `EUpd` from the
  implementation's `init`.

`claims.py` then gives no strength (`none`, not `safety`) to a functional or absence claim whose
`reachable` companion is not verified, and `absence_claims` requires it too. The extractor checks
each companion as it checks today's: its kernel type must be exactly the computed statement. One
rule closes S1, F2 and F3 together.

## Re-running

```sh
scripts/full-build.sh
python3 tests/roadmap/architecture-audit/trust-chain/check.py --require-fixed
python3 scripts/build-guard.py --report r.json --log l.log -- \
  tests/roadmap/architecture-audit/soundness-1014/check.sh   # add --require-fixed for a fix branch
```

The translator cases re-translate their committed AIR with `.lake/build/bin/air2lean` and
elaborate the witnesses (`translator/check.sh`). To regenerate the AIR, use the patched
compilers: `scripts/zig-air.sh 0.16.0` (or `0.17.0`) with
`build-obj -fno-emit-bin -OReleaseSafe -target x86_64-linux -mcpu=baseline -fno-error-tracing`.
`libdir-spoof` adds `--zig-lib-dir <copy of lib with allocator-create.patch>`.

The native results come from stock 0.16.0 ReleaseSafe on aarch64-macos: `unsafe-panic/native.zig`
and `nonstrict-unspecified/nan.zig`. `shr-unsafe/family.zig` (a manual probe; no check runs it)
was also run with 0.17.0 there, and with 0.14.1 and 0.15.2 on aarch64-linux-musl.
