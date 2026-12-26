# Build-mode and backend qualification

[`assurance/build-modes.json`](../assurance/build-modes.json) has one qualification
record for each optimize mode (`Debug`, `ReleaseSafe`, `ReleaseFast`, `ReleaseSmall`)
and backend (`llvm`, `stage2_x86_64`). A record is `qualified`, `unqualified` or
`excluded`. It also names the claim it supports, the premise that relates the safe
analyzed AIR to that build, the premise IDs from [premises.md](premises.md), and the
evidence. A qualification is evidence for a stated premise. It is not a backend
preservation theorem.

## Shipping build

| Step | Compiler | Flags | Source |
| --- | --- | --- | --- |
| AIR export | patched Zig ([zig-patch](../zig-patch/README.md)) | `build-obj -fno-emit-bin -OReleaseSafe -fno-error-tracing` | `scripts/check.sh`, `scripts/translate.sh` |
| Native differential harness | stock Zig, same version | `build-exe -OReleaseSafe -mcpu=baseline` | `scripts/diff.sh` |

Every committed schema-12 export records `backend: stage2_llvm` and
`build_mode: ReleaseSafe`. `compatibility.json` names `ReleaseSafe` as the translation
optimize mode. The differential harness relies on Zig's default LLVM backend for
release modes. It passes no backend flag.

## Records

| Mode | `llvm` | `stage2_x86_64` |
| --- | --- | --- |
| ReleaseSafe | **qualified**: analyzed-AIR model (PRF-02, SEM-01, TRU-02, TRU-03), plus native runs | **qualified**: tested-input agreement of its own translation (x86_64-linux) |
| ReleaseFast | **unqualified**, no claim: open findings BM-1, BM-4 | **unqualified**, no claim: the same |
| ReleaseSmall | **unqualified**, no claim: open findings BM-1, BM-4 | **unqualified**, no claim: the same |
| Debug | **qualified**: tested-input agreement | **qualified**: tested-input agreement (x86_64-linux) |

**ReleaseSafe/llvm** is the reference build. Proofs concern its analyzed AIR. A golden
export, the ABI-probe profiles and the export and harness commands are the evidence.
Native behaviour is related to the model only by the bounded differential tests and ABI
probes (TRU-03).

**Debug/llvm** keeps the safety checks. It is qualified only as agreement on the tested
inputs, including safety panics. Its model is the ReleaseSafe translation, except where the
translator has another rule for the Debug build ([below](#the-model-of-a-run)). No Debug translation
is committed.

The translator admits only the qualified profiles (`BuildProfile.qualifiedBuilds`:
`ReleaseSafe`/`stage2_llvm`, and `ReleaseSafe`/`stage2_x86_64` at the versions with native records,
on x86_64-linux-gnu at `-mcpu=baseline`) unless `--allow-unqualified-build-mode` is given, and that
opt-in is recorded in the generated header (`docs/air-json.md` §Schema table).

### Why ReleaseFast and ReleaseSmall are not qualified

**No theorem transfers to a ReleaseFast or ReleaseSmall build.** The records used to claim that a
proof that a function never throws in the ReleaseSafe model also shows that its unchecked build has no
illegal behaviour and returns the modelled value. The premise was that these modes compile the same
source and only remove safety checks, so that they diverge from ReleaseSafe only on executions with
illegal behaviour. It is false
([2026-11-25-build-modes-0171.md](architecture-audit/2026-11-25-build-modes-0171.md)):

- **BM-1.** A bare union has a hidden safety tag only with runtime safety. Its `@sizeOf` and the
  offset of everything after it differ, on legal executions. A no-throw proof can state a value the
  unchecked build does not return, or miss an out-of-bounds index in it
  ([reproducer](../tests/roadmap/build-modes/reproducers/bare-union-safety-tag.zig)).
- **BM-4.** Every type, constant and function body chosen by a comptime branch on the build mode can
  differ in the same way. `std.debug.SafetyLock` is 0 bytes without runtime safety, so the hash maps
  (every version) and `std.ArrayList` (0.17) are 8 bytes smaller
  ([probe](../tests/roadmap/build-modes/reproducers/safety-layout-probe.zig)).

The ReleaseSafe AIR marks a bare union's tag but contains no trace of a comptime branch, so the
translator cannot tell which programs are affected, and a claim limited to the unaffected ones could
not be enforced. The maintainer's decision on BM-4 is therefore that ReleaseFast and ReleaseSmall are
outside the claims, with no new claims for them ([T04](../assurance/register/T04.md)). To qualify
them again would need a mechanism that detects a mode-dependent program (the audit's M1 and M2). By
the same decision none is built.

`scripts/build-modes.py check` enforces this. The registry's `findings` must agree with the audit's
table, and while a layout finding is open there, no record of ReleaseFast or ReleaseSmall may be
`qualified` or claim the transfer, on any backend.

The native runs of these modes stay as observations of the differential inputs. They also confirm
what the model does where ReleaseSafe has no check: an inexact float `@divExact` quotient, on which
the unchecked builds return another value
([reproducer](../tests/roadmap/build-modes/reproducers/float-divexact-inexact.zig)), is `.illegal` in
the model ([illegal-behavior.md](illegal-behavior.md); MM-7 in
[memory-model.md](architecture-audit/memory-model.md)).

### What a no-throw proof covers in ReleaseSafe

Address observation (MM-1, MM-2): every block's address is the environment's
placement (`Mem.place`, premise SEM-07), and generated theorems hold for every placement, so a
no-throw proof covers the native layout, including the address-dependent safety checks
(`@alignCast`, the alignment check of `@ptrFromInt`). Stack overflow (MM-5): a recursive function
that uses memory charges its frame, and every stack block its size, to the thread's stack
budget (`Mem.withStack`, MM-18) and throws
`.stackOverflow` when it does not fit; a statement without a budget assumes that the native stack
holds every call chain (premise STK-01), which the claim tooling lists for such a goal.

Forming a pointer outside its allocation (MM-3): LLVM lowers `ptr_add`, `ptr_sub`,
element, field and `@fieldParentPtr` pointers to `getelementptr inbounds`, and a result outside
`[base, base+size]` of the allocation is poison. Generated code now forms these pointers with
`Zig.ptrProject`, which throws `.illegal` there (offset 0 is always allowed). This includes
the payload pointer of a pointer-form `try` and of `errunion_payload_ptr_set`
(`Zig.tryPayloadPtr`, `Zig.errSetOk`).

`scripts/diff.sh` also builds its libm and asm helper archives with `-OReleaseFast`,
as Zig builds compiler_rt. These are test oracles, not a claimed program build.

## Native runs

`AIR2LEAN_DIFF_OPTIMIZE` and `AIR2LEAN_DIFF_BACKEND` make `scripts/diff.sh` build the
native harness in another mode or backend (`-fllvm`, `-fno-llvm`). In
ReleaseFast and ReleaseSmall the safety checks are gone: an input on which the model
throws is illegal behaviour, so it is counted as `ub_excluded` and not compared. Rows for
which the harness cannot render the result of such a call count the same way, and so do those
of an input pinned illegal (`illegal_exclusion`, e.g. a slice formed outside its allocation).
`python3 scripts/build-modes.py record` writes one record per
(version, target, mode, backend) to [`assurance/build-mode-runs/`](../assurance/build-mode-runs/).
A record has the case count, the count of every outcome, each exclusion by function, the
triaged mismatches with a reproducer, and the examples left out. `scripts/build-mode-docker.sh`
runs the x86_64-linux pairs in the pinned linux/amd64 local-CI image (emulated on an arm64
host; under Rosetta the harness is linked with `-z norelro`, see [rosetta.md](rosetta.md)).

### The model of a run

`scripts/build-mode-native.sh` builds the Lean side of a run in a check tree:

- **ReleaseSafe, ReleaseFast and ReleaseSmall on LLVM**: the committed ReleaseSafe translations of the
  host.
- **Debug on LLVM**: the same, except for the examples in `mode_translations` of the registry. For
  these, a rule of the translator depends on the mode. `scripts/run-translations.py` exports their
  Debug AIR and translates it under the Debug profile. The record names them in `own_translations`.
- **stage2_x86_64, every mode**: the backend's own ReleaseSafe translations
  ([below](#own-translations-of-stage2_x86_64)).

`mode_translations` has one entry: `floatops` at Zig 0.17.1 on aarch64-linux. There LLVM lowers an `f16`
`@mulAdd` through `f32` in one Debug function and through `f64` in another
(`Dialect.f16MulAddPerFunction`, [floats.md](floats.md) §Targets,
[upstream draft](upstream/llvm-aarch64-globalisel-f16-fma.md)). The Debug model is `.unspecified` where
the two results differ (`Zig.Float.fmaRoutes` with both), and the ReleaseSafe model is the `f64` result.

The list is checked from three sides:

- `tests/roadmap/build-modes/mode_translations.py` translates the committed AIR under both modes and
  requires another translation exactly for the listed examples, and none under the stage2_x86_64
  profile.
- `scripts/diff.sh` refuses to compare a listed example with a translation of another mode
  (`check-tree.py check-models --mode`).
- `build-modes.py check` rejects a record of a listed example that does not name it in
  `own_translations`.

This covers the rules, not the program: a comptime branch on the mode can give the Debug build other
code (BM-4). Fresh Debug exports of all examples (four versions, three LLVM targets; stage2_x86_64 at
0.15.2, 0.16.0 and 0.17.1) translate to the ReleaseSafe text, but for the listed rule and **one
example: `threadsync` at 0.14.1 and 0.15.2**. The Debug `std.Thread.Mutex` is `DebugImpl`, which also stores the id of the
locking thread. Its export calls `Thread.getCurrentId`, for which there is no model, so the translator
rejects it. The Debug runs compare that build with the ReleaseSafe `threadsync`. They show that the
results agree on the tested inputs, and nothing about `DebugImpl`.

### LLVM runs

Zig 0.16.0 (stock), 88862 cases per aarch64-macos and aarch64-linux run and 90066 per x86_64-linux run,
which also has `examples/asm` (each host's own translations, `scripts/check-tree.py create
--host-goldens 0.16.0`). Every LLVM run of this section was recorded on 2026-12-24: on the Apple host, in
a native `linux/arm64` container and on x86_64 Linux hardware. Inexact float `@divExact`, MM-3 out-of-bounds pointers and
the `@fieldParentPtr` cases are pinned illegal (`illegal_exclusion`). CI uploads the summaries
(`build-mode-summaries-*`) and verifies the 0.16.0 records on every run. Which `atomics.mpRelaxed`
inputs count as `illegal_exclusion` varies from run to run (the harness prefers a schedule that matches the native result over a data race,
`tests/diff/ScheduleSearch.lean`, and the native result of that deliberate race depends on thread
timing); `record --verify` does not compare that count.

| Target | Mode | Backend | Mismatches | `ub_excluded` |
| --- | --- | --- | --- | --- |
| aarch64-macos | ReleaseSafe, Debug | llvm | 0 | 0 |
| aarch64-macos | ReleaseFast, ReleaseSmall | llvm | 155 (`layout.setNum`, BM-1) | 4922 |
| aarch64-linux | ReleaseSafe, Debug | llvm | 0 | 0 |
| aarch64-linux | ReleaseFast, ReleaseSmall | llvm | 155 (`layout.setNum`, BM-1) | 4922 |
| x86_64-linux | ReleaseSafe, Debug | llvm | 0 | 0 |
| x86_64-linux | ReleaseFast, ReleaseSmall | llvm | 155 (`layout.setNum`, BM-1) | 4922 |
| x86_64-linux | ReleaseSafe, Debug | stage2_x86_64 | 0 at 0.15.2, 0.16.0 and 0.17.1 (native, 74121–74221 cases each; `layout` rejected, `asm` not compiled) | 0 |
| x86_64-linux | ReleaseFast, ReleaseSmall | stage2_x86_64 | 0 (native, 74221 cases; without `layout`, so nothing about BM-1) | 4058 |

Each host tests its own translation, whose float rules are that target's (`docs/floats.md`
§Targets). Only the aarch64-macos runs of Zig 0.15.2 count a `host_difference` (below).
`examples/asm` is `host_excluded` on both aarch64 hosts.

**Zig 0.15.2 and 0.14.1 runs.** ReleaseSafe and Debug on LLVM, x86_64-linux (native),
aarch64-linux (native `linux/arm64` container) and aarch64-macos (Apple host), each with that
version's stock compiler and that host's translations:

| Version | Target | Cases per mode | Mismatches | `host_difference` |
| --- | --- | --- | --- | --- |
| 0.15.2 | x86_64-linux | 89966 | 0 | 0 |
| 0.15.2 | aarch64-linux | 88762 | 0 | 0 |
| 0.15.2 | aarch64-macos | 88762 | 0 | 583 |
| 0.14.1 | x86_64-linux | 67729 | 0 | 0 |
| 0.14.1 | aarch64-linux | 67729 | 0 | 0 |
| 0.14.1 | aarch64-macos | 66529 (earlier corpus) | 4, **not recorded** | 583 |

On aarch64-macos, the Zig 0.14.1 and 0.15.2 binaries import libSystem's libm (`log`, `log2`,
`log10` are undefined symbols), while the test's oracle for `Zig.Float.libm` is that version's
compiler_rt. The model states no value for these functions (premise MTH-02). The differences
are all in `floatops` selectors 18-24 (`@sin` to `@log2`). 583 are within the kinds of
`tests/diff/floatops/host.txt` (at most 2 ulp, a NaN payload, a zero sign) and are counted as
`host_difference`, never as matches. At 0.14.1 four further inputs differ by more: `@log` of an
`f64` subnormal (`floatops.op64` inputs 6903, 6905, 6989 and 6991, Debug and ReleaseSafe
alike), where 0.14.1's compiler_rt scales the unshifted bits and libSystem is right
([reproducer](../tests/roadmap/build-modes/reproducers/macos-0141-log-subnormal.zig)). A failed
run writes no record, so **0.14.1 aarch64-macos is not qualified** in Debug or ReleaseSafe.

**Zig 0.17.1 runs.** `assurance/build-mode-runs/0.17.1--<target>--<mode>--llvm.json` holds the
ReleaseSafe and Debug runs of x86_64-linux (native; 90066 cases), aarch64-linux (native
`linux/arm64` container; 88862) and aarch64-macos (Apple host; 88862), each against that host's
0.17.1 translations (`check-tree.py create --host-goldens 0.17.1`; `floatops` in aarch64-linux Debug
against its own): 0 mismatches, 0 `ub_excluded`.
`examples/threadsync` is `version_excluded` (its `zig-versions` does not list 0.17.1).

**`f16` `@mulAdd` in the 0.17.1 aarch64-linux Debug build.** Four inputs of `floatops.op16`
(selector 4) differ between the two builds of this host:

| Operands | Debug | ReleaseSafe |
| --- | --- | --- |
| `0xc290, 0xc47c, 0x0ffe` | `0x4b5c` | `0x4b5b` |
| `0xbf80, 0x74e8, 0x154e` | `0xf89a` | `0xf899` |
| `0xee40, 0xb848, 0x0643` | `0x6ab0` | `0x6ab1` |
| `0x3e00, 0x3c01, 0x8001` | `0x3e02` | `0x3e01` |

At `-mcpu=baseline` this Debug function computes the operation through `f32` (`fcvt s; fmadd s; fcvt h`,
rounded twice), the ReleaseSafe build through `f64` (`fcvt d; fmadd d; fcvt h`). The Debug run uses its
own `floatops` translation, which gives `.unspecified` on these four (pinned per mode in
`tests/diff/floatops/unspecified.Linux-aarch64.txt`), so they count as `unspecified_exclusion`, not as
matches: 1838 against 1834 in ReleaseSafe.

There is no ReleaseFast or ReleaseSmall record for 0.17.1. Its earlier runs show BM-1 in 171
`layout.setNum` cases on all three hosts (the model writes `Num`'s hidden tag byte at offset 4, which
the unchecked build's 4-byte `Num` does not have;
[reproducer](../tests/roadmap/build-modes/reproducers/bare-union-safety-tag.zig)). At 0.16.0 the
same finding is 155 cases. Earlier 0.16.0 records hid it because the oracle rendered the tag byte
(one defined bit) as a wildcard (BM-3, fixed). The other 0.17.1 mismatch, `floatops.op80`
`@trunc` of the zero-extension f80 pseudo-denormal `0x00008000000000000000` (2 cases, ReleaseSmall
on x86_64-linux), is fixed (BM-2): its result depends on the mode and target, so the model gives
`.unspecified` there (docs/floats.md group I).

**aarch64-linux runs.** They were recorded from `scripts/diff.sh` in a native `linux/arm64`
container (Ubuntu 24.04, stock Zig 0.16.0 `aarch64-linux`, the Lean toolchain from
`lean-toolchain`) on an Apple-silicon Docker VM: an aarch64 Linux kernel and aarch64 code, no
instruction emulation (`emulated: false`). The CI job `build-modes-aarch64-linux`
(`ubuntu-24.04-arm`, hosted hardware) re-runs all four modes against the records and
checks the case count, examples, mismatches and exclusions; its counts are the container's
(88862 cases; 4922 `ub_excluded` and 155 mismatches in ReleaseFast and ReleaseSmall, none otherwise).

The aarch64-linux runs include `floatops` and `floatconv`: they test the committed
aarch64-linux translations (`tests/golden/0.16.0/<ex>/Gen-linux-aarch64.lean`, whose float rules
the [reproducer](../tests/roadmap/build-modes/reproducers/aarch64-linux-float-targets.md)
measures natively), with that host's pins (`unspecified.Linux-aarch64.txt`). In an unchecked mode a pinned model `.illegal` (an
out-of-bounds slice pointer, MM-3) may leave a result that the harness cannot render;
`scripts/diff-report.py` counts it as `illegal_exclusion`.

**Crashing inputs and the hosted runner.** In ReleaseFast and ReleaseSmall about 700 of the
excluded inputs crash the tested call with SIGSEGV or SIGBUS (wild pointers in
`layout` and `slices`: `ptrFromAddr`, `applyOp`, `sumMid`, `sentinelArr`, `subZ`,
`copyWithin`); ReleaseSafe and Debug trap on them instead. The hosted `ubuntu-24.04-arm`
image has `kernel.core_pattern = |/usr/lib/systemd/systemd-coredump ...`, and
systemd-coredump hands each crash to apport (a Python process). The kernel starts a piped
handler even when `RLIMIT_CORE` is 0, and the crashed child is reaped without waiting for
it, so the harness went on to the next input while the handlers piled up: on the runner the
unmodified `layout` harness reached about 450 processes (many blocked in `vfs_coredump`), a
load average above 300 and all 16 GB of memory within five minutes. The runner then stopped
answering the service (the two earlier runs were lost; `timeout` killed `diff.sh` but the
step never ended). `ulimit -c 0` and stopping apport, as tried then, do not change that.
The Docker VM used for the container runs has `core_pattern = core`, so the same run took
about two minutes there. The harness (`tests/diff/common.zig`, `containChild` in
`compat.zig`) now starts every tested call as an undumpable child (`PR_SET_DUMPABLE 0` and
`RLIMIT_CORE 0`; no handler process appeared on the hosted runner with both set), caps its
address space at 4 GiB (Linux), makes it die with the harness (`PR_SET_PDEATHSIG`), and
kills it after 20 seconds. A killed case is a fatal `native_harness_failure`
(docs/outcome-accounting.md); none occurs in the recorded runs. With this, the four
LLVM modes run on the hosted runner in about 16 minutes, Lean build excluded.

### stage2_x86_64 runs

The self-hosted backend disagreed with the LLVM backend and the model on
legal inputs in three places
([`stage2-x86_64-divergences.zig`](../tests/roadmap/build-modes/reproducers/stage2-x86_64-divergences.zig)).
Each is now modelled with the backend's own lowering, outside the subset on a `stage2_x86_64`
profile, or no longer a divergence:

- **float `@mod`** with a remainder of the other sign (346 cases): the backend computes
  `r = fmod(a, b)` (compiler_rt's `__fmodh`, `fmodf`, `fmod`, `__fmodx`, `fmodq`/`fmodf128`) and
  adds `b` once (`__addhf3`, `addss`/`addsd`, x87 `fadd`, `__addtf3`) when `r`'s sign bit differs
  from `b`'s and its other bits are not all zero; the LLVM lowering is
  `a < 0 ? rem(rem(a, b) + b, b) : rem(a, b)`. They differ when `r + b` rounds to `b`, when `b`
  is negative or infinite, and on a zero remainder of a negative `a`. The code generator
  (`src/codegen/x86_64/CodeGen.zig`, `.mod`; `src/arch/x86_64` before 0.16.0) has this sequence,
  for scalars and vector lanes of every float width, at 0.14.1, 0.15.2, 0.16.0 and 0.17.1. The
  translator emits it on a `stage2_x86_64` profile (`Dialect.floatModLowering?` `.addOnce`,
  `Zig.Float.modAddOnceChk`/`modAddOnceRtChk`) and rejects a float `@mod` on a backend whose
  lowering it does not state (`CheckCtx.checkFloatMod`; the C backend's `zig_mod_f*` is
  `a - @divFloor(a, b) * b`, rounded twice:
  [2026-12-17-backend-optin-llvm-semantics.md](architecture-audit/2026-12-17-backend-optin-llvm-semantics.md)).
  `tests/roadmap/build-modes/float_mod.zig` runs both lowerings natively on x86_64-linux, every
  width, scalar and vector, in Debug and ReleaseSafe, at all four versions (`float_mod.expected`,
  160 rows, the same at each), and `FloatMod.lean` checks `Zig.Float.modRt` and
  `Zig.Float.modAddOnceRt` against every row in the kernel.
- **a signed packed-union field** narrower than a register (173 cases): a native probe
  (Zig 0.16.0 and 0.17.1; widths 1, 2, 3, 4, 7, 12, 20, 24, 33, 48 and 63 diverge, 8, 16, 32
  and 64 do not) shows that the backend does not sign-extend a signed field of a
  `packed union` whose width is not 8, 16, 32 or 64 bits (`i4` `-8` reads as `8`,
  also through `@as(i64, ...)` and `< 0`), while packed struct fields and `@bitCast` are
  correct. The translator rejects such a read (or a pointer to the field, or a signed enum
  tag field) on a `stage2_x86_64` profile, and on every backend other than LLVM whose sign
  extension is not recorded (`Dialect.signExtendsNarrowUnionFields`). On x86_64-linux hardware
  the `i4` case reproduces at 0.14.1, 0.15.2, 0.16.0 and 0.17.1, in Debug and ReleaseSafe
  ([upstream draft](upstream/x86_64-stage2-packed-union-signed-field.md)).
- **f80 `@min`/`@max` of signed zeros** (2 cases): the model leaves the sign of the zero
  unspecified on every target since [PR143](https://github.com/riventic/air2lean/pull/143).
- **integer multiplication above 64 bits at Zig 0.14.1** (`@mulWithOverflow`, `*%`): the 0.14.1
  backend takes the overflow of the partial products from `imul`'s signed `OF` and never
  truncates below 128 bits. The translator rejects every integer multiplication wider than 64
  bits (`*`, `*%`, `*|`, `@mulWithOverflow`, `@reduce(.Mul, …)`, scalar or vector lane) on a
  0.14.1 `stage2_x86_64` profile (`Dialect.intMulLowered`;
  [2026-12-17-stage2-0141-u128-mul-overflow.md](architecture-audit/2026-12-17-stage2-0141-u128-mul-overflow.md)).
  0.15.2 rewrote the lowering and is right.
- **`<<|`, atomics on padded integers and padded packed unions**: the backend saturates `<<|`
  wrongly, and does not mask the padding bits of an atomic load's or RMW's result or of a packed
  union (a `u24` can come out as `0x1000000`). A ReleaseSafe `stage2_x86_64` binary is qualified
  only outside these constructs: on this backend, at every version, the translator rejects every
  `<<|` (`Dialect.shlSatLowered`), every `@atomicLoad`, `@atomicRmw` and `cmpxchg` on an integer
  representation whose width is not a multiple of its storage size, and every value or field pointer
  of a packed union with padding bits (`Dialect.masksPadding`); the LLVM backend is not affected
  ([2026-12-21-stage2-padding-and-shl-sat.md](architecture-audit/2026-12-21-stage2-padding-and-shl-sat.md)).
  No case of the run records has one of them.
- **`@atomicRmw` `.Max`/`.Min` on a packed struct**: the backend orders by the signed backing integer
  of a `packed struct(i8)`, LLVM and the model by its bits. The export does not give the backing
  integer's type, so the translator rejects both ops on every packed struct unless the backend is
  LLVM (`CheckCtx.checkPackedMinMax`;
  [2026-12-24-stage2-packed-rmw-minmax.md](architecture-audit/2026-12-24-stage2-packed-rmw-minmax.md)).
- **packed struct padding and `*|` at Zig 0.14.1**: `==` on a packed struct compares its padding
  bits, and `*|` saturates at the limits of the register. The translator rejects a value of a packed
  struct with padding bits (`Dialect.masksPackedStruct`; also on the C backend, at every version) and
  a `*|` of a width other than 8, 16, 32 and 64 bits (`Dialect.mulSatLowered`) on that profile
  ([2026-12-21-packed-struct-padding-0141-and-c.md](architecture-audit/2026-12-21-packed-struct-padding-0141-and-c.md),
  with the C backend's signed `@byteSwap` and `@bitReverse` above 64 bits). 0.15.2 is right.
- **errors at an `--error-limit` whose code is not 2 bytes** (1–8 and 17–32 bits): the
  self-hosted backends write the code of every constant error as 2 bytes, so a constant `E!u8` of 7
  reads as an error. The translator rejects a function with an error set or error union type at
  these widths on every backend but LLVM (`Dialect.errorWidthLowered`;
  [2026-12-24-stage2-error-width.md](architecture-audit/2026-12-24-stage2-error-width.md)). The
  run records have the default limit.
- **`@enumFromInt` at Zig 0.14.1** (253 cases of `variants.lightOf` in the 0.14.1 run): Sema
  gives a backend without the feature `safety_checked_instructions` (every backend but LLVM)
  an unchecked `bitcast` to the enum, then `is_named_enum_value` and an `invalidEnumValue`
  safety check, instead of `intcast_safe`. The model read the unchecked cast as illegal
  behaviour (`.illegal`) where the binary panics. Under `Dialect.enumFromIntExpanded` (the
  self-hosted x86_64 backend at 0.14.1, the only one with that check) the translator reads such
  a cast, directly followed by its check, as checked (`checkExpandedEnumCasts`), for every
  exhaustive enum and tag type; any other shape stays `.illegal`.
  `tests/roadmap/build-modes/stage2-air-enum/` holds the exports of
  `reproducers/stage2-0141-enum-from-int.zig` at 0.14.1 and 0.15.2 (`stage2_rules.py`
  `test_enum_from_int_expansion_checked`).

`tests/roadmap/build-modes/stage2-air/<version>/` holds the patched compilers' self-hosted
exports of the reproducer's `modF16` and `setNib` (0.16.0, 0.17.1; declared in
`tests/roadmap/build-modes/exports.json`, pinned by its `exports.lock.json`); `stage2_rules.py` checks
that `setNib` is rejected under its profile and accepted when the profile names stage2_llvm, and
that `modF16` is translated with each backend's `@mod` lowering and rejected under stage2_c.

#### Own translations of stage2_x86_64

A stage2_x86_64 run tests the backend's own translation. `scripts/build-mode-native.sh` (on a
native x86_64-linux host) and `scripts/build-mode-docker.sh` first run
`scripts/run-translations.py`: each example is exported by the patched compiler with
`-OReleaseSafe -fno-llvm -target x86_64-linux-gnu -mcpu=baseline` and translated under that
stage2_x86_64 profile, and the run's Lean side builds that translation in place of the committed one (a
check tree, `check-tree.py create --replace`); `own-lowering` lists the examples where it
differs from the committed one (a float `@mod`, the self-hosted backend's vector layouts). A
rejected example is left out with its diagnostics in the run record's `excluded_examples`, as is
`examples/asm`, which the backend cannot compile at `-mcpu=baseline` (it cannot encode the
`lzcnt` and `popcnt` inline asm). So the runs compare the stage2 binary with its own model.

The records (`assurance/build-mode-runs/<version>--x86_64-linux--<mode>--stage2_x86_64.json`) come from
`scripts/build-mode-native.sh` on x86_64 Linux hardware (`emulated: false`): Debug and ReleaseSafe at
each version, ReleaseFast and ReleaseSmall at 0.16.0.

**Zig 0.14.1 stage2_x86_64 is not qualified.** The backend miscompiles two constructs at 0.14.1
(not at 0.15.2), which the translator rejects on that profile (`Dialect.masksPackedStruct`,
`Dialect.mulSatLowered`)
([reproducer](../tests/roadmap/build-modes/reproducers/stage2-0141-padded-eq-satmul.zig)):

- `==` on a packed struct with padding in its backing integer (`eqP(1, 2)`: model `true`,
  binary `false`);
- `*|` on an integer with padding bits (`mulSat(0xffffff, 2)` on `u24`: model `0xffffff`, binary
  `0x1fffffe`).

The native 0.14.1 Debug and ReleaseSafe runs of the examples (53088 cases per mode,
`layout` rejected, `asm` not selected for the version) have no mismatch, but **the examples use
neither construct, so those runs do not cover them and are no qualification**. Their records are
not committed here or listed as evidence, and 0.14.1 `stage2_x86_64` AIR still needs
`--allow-unqualified-build-mode`.
ReleaseSafe stage2_x86_64 AIR of a version with both records is translated without
`--allow-unqualified-build-mode` (`BuildProfile.qualifiedBuilds`; `stage2_rules.py` derives the
versions from the records and checks the translator's list against them).

### Fresh inputs

The committed inputs (`tests/diff/<ex>/inputs/`) are fixed: edge values plus values from one PRNG
seed (`tests/diff/input_seed.zig`). `scripts/fresh-inputs.sh SEED SUMMARY` tests other inputs: in
a check tree it writes SEED to `input_seed.zig`, regenerates the inputs with
`tests/diff/gen_inputs.zig`, and runs `scripts/diff.sh` on every example of this host whose inputs
changed. The per-input exclusion pins name the committed inputs, so in this mode
(`AIR2LEAN_DIFF_FRESH_INPUTS`, `diff-report.py --fresh-inputs`) a model `.illegal` or
`.unspecified` result is an exclusion on any input, never a match, and no pin is checked; a
value, returned-error or panic disagreement is a mismatch and fails the run. The summary records
`fresh_input_seed`, so a failure reproduces from the seed. An example with per-input pins on the
host (`unspecified.<host>.txt`, else `unspecified.txt`) is not re-tested: its pins stand for
classes where the model and the native run do not agree by value (on x86_64-linux, x87 `f80`
pseudo and invalid encodings in `floatops`; data races in `threads`), and a fresh input of such a
class has no pin (on x86_64-linux in a `linux/amd64` container, seed `0xd477d9590eede18`
gave `floatops.op80` mismatches in exactly those classes before this rule).

CI runs it on every commit of the 0.16.0 full golden row with a seed taken from the commit hash
(`Differential test on fresh inputs`), so each commit is tested on inputs no earlier commit
saw. The claim stays bounded: agreement on the inputs that were run, never on all inputs.

## Changed semantics

The records exclude these separately:

- **fast-math** (`@setFloatMode(.optimized)`): value-changing float rewrites are outside
  the IEEE and compiler-rt models (MTH-01, MTH-03). ReleaseFast does not select it.
  An `*_optimized` tag has a model of its own, under premise MTH-09 and for the LLVM backend only
  ([research/F03.md](research/F03.md)); no record of this file qualifies it, and a qualified source may not
  set the float mode. The profile requires `float_mode: per-instruction`.
- **mode-dependent-layout** (BM-1, BM-4): ReleaseFast and ReleaseSmall have other type layouts
  and other comptime branches, so nothing transfers to them
  ([above](#why-releasefast-and-releasesmall-are-not-qualified)). The translator rejects their AIR
  without `--allow-unqualified-build-mode`.
- **shipping-binary**: a profile whose `export_stage` is not `analyzed-air` is rejected.

## Check

```sh
python3 scripts/build-modes.py check
python3 -B -m unittest discover -s tests/roadmap/build-modes -v
python3 scripts/build-modes.py commands   # heavy commands still needed (Linux, stock Zig)
```

`check` needs no Zig or Lean. It requires one record for every pair. Each cited profile
must record the stated `build_mode` and backend. Each cited command must select
`-O<mode>` and the right backend and must appear in its source. A qualified record must
cite a profile and a command, or a run for each target. Premise IDs must exist. The shipping flags must appear
in their sources and agree with `compatibility.json`. Changed-semantics guards must be
present in the translator. Every paragraph in `README.md` or `docs/*.md` that names
ReleaseFast or ReleaseSmall must link this page.

`check` also validates each run record: its counts add up, only ReleaseFast and ReleaseSmall
exclude model-throwing inputs, the mismatches of every function are triaged with an existing
reproducer and fall under an exception (qualified) or finding (unqualified) of the record, every
example left out is explained, no tested source uses `@setFloatMode`, and a run of an example in
`mode_translations` used its own translation. A qualified record needs a run for each target it lists.

`record` writes nothing for a run whose mismatches are not exactly the triaged ones (`--triage FILE`,
one entry per function with its case count), for an incomplete run or one with exclusion pin
violations. The record names the mismatching inputs of each function by digest.

In CI, the 0.16.0 full job runs Debug, ReleaseFast and ReleaseSmall on LLVM with
`scripts/diff.sh` and `build-modes.py record --verify`, which compares the fresh run with
the committed x86_64-linux record: the same cases and the same mismatching inputs. A known mismatch
(BM-1) stays visible in the log and in the record; any other mismatch, or a missing one, fails the
job.

