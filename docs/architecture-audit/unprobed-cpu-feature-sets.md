# Unprobed CPU feature sets are translated without a record

Audit of 2026-12-17 on `coord/batch-1217ae` `6a6757288`. Class: SOUNDNESS (fail closed). The
translator admits a profile whose CPU feature set no native probe has observed. Status: the
features with a known effect are closed by rejection (§Closed); the class stays open. The full
fix (a feature-set table as data; any other set is rejected) is pending the maintainer's
decision on which CPU the committed goldens are about
([export-host-cpu.md](export-host-cpu.md), draft PR #1120).

## Finding

T04 observes seven aarch64 CPUs natively (`CPUS` in `scripts/aarch64-abi.py`, plus each
profile's `baseline`):

| Profile | Probed CPUs |
| --- | --- |
| aarch64-linux-gnu | `baseline` (`generic`), `generic+fullfp16`, `generic+lse+rcpc`, `generic+outline_atomics` |
| aarch64-macos-none | `baseline` (`apple_m1`), `generic`, `generic+lse`, `apple_m1-fullfp16`, `apple_m1+outline_atomics` |

The translator reads single features of the profile (`Dialect.features`):

- `fp_armv8`, which is required (`Target.requiredFeatures`);
- `fullfp16` (`Dialect.f16MulAdd`);
- `outline_atomics` and `lse` (`Dialect.cas16ViaHelper`);
- `lse2` (`Dialect.scLoad16ViaLdp`).

It admits every other feature set by these rules. [aarch64-abi.md](../aarch64-abi.md) §Scope
states this: "A profile with another feature set is translated by the same rules, without a
native observation of that set." So the claim "the lowering of every atomic operation is at
least the ARMv8 mapping" (`Lowering.lean`) and the native float and layout rows hold for the
seven CPUs only. A translation for any other CPU uses them all the same.

## Reproducers

1. **Probe** (p0 job `t04-abi-p1-20261217-171624-39769`, Zig 0.17.1 patched exporter). The
   source has an `f16` `@mulAdd`, add and `@sqrt`, a `u64` `seq_cst` RMW, a `u128` `acquire`
   load, a `u128` `seq_cst` `.Xchg` and a `u128` `seq_cst` store. It was exported and
   translated with `--diagnostics-json`. Every unprobed CPU gives `status checked`, exit 0:
   - aarch64-linux-gnu: `cortex_a76` (`lse`, `rcpc`, `fullfp16`), `neoverse_n2` (`lse2`, `sve2`,
     `mte`, `rcpc_immo`), `generic+lse+lse2+rcpc3+lse128`, and `generic-neon` (no `neon`);
   - aarch64-macos-none: `apple_m4`, and `apple_m1-lse2`.
2. **Committed goldens.** Every 0.17.1 aarch64-macos golden export records `cpu` `apple_m5`
   (`tests/golden/0.17.1/{atomics,sync,threads,floatops,floatconv,variants}/air/*.json`).
   `scripts/check.sh` exports for the host CPU on macOS. Compared with `apple_m1`, `apple_m5`
   adds `v8_5a`…`v8_7a`, `mte`, `sme`/`sme2`, `cssc`, `hbc`, `bti` and others, and drops `zcz`,
   `aggressive_fma` and others. These exports are translated and differentially tested, but no
   `lower` row and no `cpu` row is about `apple_m5`. The x86_64-linux goldens are the same case
   at `znver4` ([export-host-cpu.md](export-host-cpu.md)).
3. **Tests that expect it.** `tests/roadmap/aarch64-abi/test_outline_atomics.py` translates at
   `neoverse_v1` (unprobed) and requires every operation but the 16-byte `seq_cst` load to be
   accepted there.

## Failure scenario

The checker classifies a feature set by the four features it reads. Suppose a CPU feature
changes the code LLVM emits for an operation in a way the rules do not read. That CPU is still
admitted, and its translation inherits the seven CPUs' evidence. This has happened twice before:

- `fullfp16` changes an `f16` `@mulAdd` result: PR900, the model was wrong at 0.17.1;
- `outline_atomics` without `lse` turns a 16-byte `cmpxchg` into a call of a helper that can
  return a torn pair ([2026-12-08-outline-cas16-torn-read.md](2026-12-08-outline-cas16-torn-read.md)).

Both were found only because a probe row existed for that feature. The class that is open now:

- `rcpc3` (`ldiapp`/`stilp` for 16-byte acquire loads and release stores with `lse2`);
- `lse128` (`swpp`, `ldsetp`, `ldclrp` for 16-byte `.Xchg`/`.Or`/`.And`).

`Lowering.lean` refuses these mnemonics as unknown (fail closed), but the translator never asks
it.

## Probe 3: an admitted instruction selection that no probe covers

p0 job `t04-abi-p3-20261217-172053-50819`. Stock Zig 0.17.1 compiled `lowering.zig` to assembly
(`scripts/aarch64-abi.py`'s `lowering_rows`) at ten unprobed CPUs. `Lowering.lean` then checked
the rows, in files that carry each CPU's `lse2`.

- **Pass.** `cortex_a76`, `neoverse_n2`, `neoverse_v2`, `apple_m4` and `apple_m5` meet the ARMv8
  mapping at every operation. The only exception is the 16-byte `seq_cst` load with `lse2`, which
  is already declared and rejected. So the atomics lowering of today's `apple_m5` goldens holds.
- **Fail.** Every CPU with `lse128` or `rcpc3` fails the check with unknown instructions:
  - `lse128` (`generic+lse+lse128`, `generic+outline_atomics+lse2+lse128`,
    `generic+lse+lse2+rcpc3+lse128`, `apple_m1+rcpc3+lse128`): `swpp`/`swppa`/`swppl`/`swppal`
    for a 16-byte `.Xchg`, and for monotonic, release and `seq_cst` stores. `ldsetp*` for `.Or`
    and `ldclrp*` for `.And`.
  - `rcpc3` (`generic+lse2+rcpc3` and the above): `ldiapp` for a 16-byte `acquire` load and
    `stilp` for a `release` store.

Probe 1 shows that the translator admits `generic+lse+lse2+rcpc3+lse128` and translates these
operations. They are admitted with an instruction selection that differs from every probed row
and that the lowering check refuses. That is the concrete counterexample to fail-closed
admission.

No wrong value follows from it as far as the Arm ARM states these instructions:

- `swpp`, `ldsetp` and `ldclrp` are single-copy atomic 128-bit RMWs (FEAT_LSE128).
- `ldiapp` is an RCpc acquire, which is enough for `acquire`.
- `stilp` is a Store-Release.

These instructions are still unobserved and unchecked. Admitting them rests on reading the
manual, not on a record.

## x86_64: f64 arithmetic on the x87 (a wrong value)

The x86_64-linux row required no CPU feature. A profile without `sse2` (`-mcpu=x86_64-sse-sse2`)
was admitted: p4 (arc job `t04-abi-p4-20261217-173546-40417`, Zig 0.17.1 patched exporter)
exported `fn mul(a: *const f64, b: *const f64, r: *f64) void { r.* = a.* * b.*; }` at that CPU
and the translator reported `status checked`, exit 0, with the IEEE `f64` product as the model.

Without SSE, LLVM computes `f64` (and, without `sse`, `f32`) arithmetic on the x87. Linux runs
the x87 at 64-bit precision, so the product is rounded twice. p6 (arc job
`t04-abi-p6-20261217-174855-13361`) compiled the same function with stock Zig 0.17.1 at both CPUs
and linked it into a baseline executable (Zig cannot link a whole no-SSE executable: compiler_rt
needs SSE returns). For a = `0x1.9dc6db51c7e3ep+0`, b = `0x1.38a962921b56bp+0`:

| `-mcpu` | Code | Native result |
| --- | --- | --- |
| `baseline` | `movsd`, `mulsd`, `movsd` | `0x3fff95c22e4bc293` (IEEE) |
| `x86_64-sse-sse2` | `fldl`, `fmull`, `fstpl` | `0x3fff95c22e4bc292` (one ulp below) |

So the admitted translation states a result the program does not compute.

Other x86_64 features checked against the rules:

- `cx16` makes Zig's `max_atomic_bits` 128. The row's `atomicBits` is 64 at every CPU, so a
  16-byte atomic stays rejected (conservative).
- `fma` turns `@mulAdd` into `vfmadd`: the same value as compiler_rt's `fma`.
- `avx512fp16` makes an `f16` `@mulAdd` one rounding: already rejected per operation
  (`CheckCtx.checkMulAdd`, `tests/roadmap/mul-add-lowering`).
- `f16c` converts `f16` with `vcvtph2ps`/`vcvtps2ph`: exact or correctly rounded, as the routines
  (by the manuals, not a record; NaN payloads not compared).

## Closed: the features with a known effect

- **aarch64.** A feature is admitted only on evidence. `tests/roadmap/aarch64-abi/feature_sweep.py`
  switches each of Zig's aarch64 features on or off at the probed CPUs (`generic`, `apple_m1`,
  and the target's outline-atomics CPU), compiles `lowering.zig` and records whether the `lower` rows are
  the same, differ and pass `Lowering.lean`, or differ and fail it
  (`tests/roadmap/aarch64-abi/features/<target>/<version>.txt`, every recorded version). At a Zig
  version the translator admits exactly the features whose every row in that version's record
  is `same` or `checked` (`Target.sweptFeatures`, `Air2Lean/Air/CpuFeatures.lean`, generated
  from the records by `feature_sweep.py emit`; `scripts/normalize-generated.py` reads the same
  module). Every other feature is rejected with `CPU_FEATURE_UNMODELLED`, naming it: one with an
  `unchecked` or `no-compile` row, and one the record does not name, as a feature a later Zig
  adds (it needs that version's record first). A hand-written reject list would admit such a
  feature silently; the first one missed six of the eight `unchecked` features below.
  `test_cpu_features.py --self-test` fails when the module is not the records'.
- **x86_64.** The row requires `sse` and `sse2` (`Target.requiredFeatures`). A profile without
  them is rejected with `CPU_FEATURE_UNMODELLED`, as an aarch64 profile without `fp_armv8` now is.

The Zig 0.17.1 Linux sweep (`feature_sweep.py record`, every feature switched at `generic`,
`apple_m1` and `generic+outline_atomics`) finds `unchecked` rows for eight features:

- `lse128`, and `d128`, which brings it: `swpp`, `ldsetp`, `ldclrp` (above).
- `rcpc3`: `ldiapp`, `stilp` (above; only at `apple_m1`, which has `lse2`).
- `cmpbr`, and `v9_6a`/`v9_7a`, which bring it: the retry loops branch with the FEAT_CMPBR
  compare-and-branch instructions (`cbge`, `cbne`, `cbhi`, …), which `Lowering.lean` does not know.
- `disable_ldp` and `ldp_aligned_only` (at `apple_m1`): the first read of a 16-byte `casp` loop
  (the 55 `u128`/`i128` `@atomicRmw` rows that lower to one) is two `ldr`s, not one `ldp`. The `casp` compares the whole pair,
  so a torn first read only costs a retry; the check refuses the pattern, so these two are a
  conservative rejection, not a finding.

Every other feature lowers as at its base (`same`), is checked (`checked`; the architecture
versions up to `v9_5a`, `lse`, `lse2`, `rcpc`, `rcpc_immo`, `outline_atomics`,
`harden_sls_retbr`), or does not compile (`no-compile`).

`test_cpu_features.py --self-test` requires a sweep record for each supported Zig version
and checks every golden CPU and baseline against its version's model. Without a record,
the translator and normalizer reject that target and version. The table keys each
record by architecture, OS and ABI after stripping version suffixes from the triple.
Linux and macOS never share records. The third CPU is `generic+outline_atomics`
on Linux and `apple_m1+outline_atomics` on macOS, matching each target's ABI probes.

Run `feature_sweep.py record --target TRIPLE --zig STOCK_ZIG --jobs N` under the build
guard for each missing target and compiler pair. Each pair publishes its file atomically
after all checks, so interrupted runs can restart at the missing pair. Run
`feature_sweep.py emit` after the writers finish, then `test_cpu_features.py --self-test`.

Mutant `cpu-feature-admission-dropped` (`tests/roadmap/aarch64-abi/outline_mutants.py`)
drops the rejection. The CLI test requires a diagnostic for every unadmitted feature.

### Darwin outline helpers block the macOS baseline

The [sweep records](../../tests/roadmap/aarch64-abi/features) for Zig 0.17.1, 0.16.0,
0.15.2 and 0.14.1 all show the same target difference. The third CPU starts without
`lse` on Linux and with `lse` on macOS.

| Target | `generic+lse` | `apple_m1-lse` | Toggle `lse` at the outline CPU | `generic+outline_atomics` |
|---|---|---|---|---|
| `aarch64-linux-gnu` | checked | checked | checked | checked |
| `aarch64-macos-none` | checked | checked | no-compile | no-compile |

On macOS, `apple_m1+outline_atomics-lse` enables out-of-line atomics while disabling
the LSE instructions. The emitted assembly calls `___aarch64_cas16_acq_rel` among other
helpers. All four Zig releases omit `compiler_rt/aarch64_outline_atomics.zig` on Darwin
(`lib/compiler_rt.zig`), so the checker cannot obtain the helper bodies. The Zig source
points to libSystem, but the tested Mac did not export `__aarch64_cas16_acq` there.
Reproduce the link failure with each stock Zig release from the repository root:

```sh
work=$(mktemp -d)
zig build-exe -fllvm -OReleaseSafe -target aarch64-macos-none \
  -mcpu=apple_m1+outline_atomics-lse -femit-bin="$work/probe" \
  -Mroot="$PWD/tests/roadmap/aarch64-abi/lowering.zig"
```

The link reports undefined symbols including `___aarch64_cas4_acq` on 0.17.1 and
0.16.0 and `___aarch64_cas8_relax` on 0.15.2 and 0.14.1.
The table's `no-compile` includes the inability to obtain
the complete helper assembly. No existing contract covers those unavailable bodies.
The all-rows admission rule therefore excludes both `lse` and `outline_atomics` on this
target, even though `lse` alone passes on the two ordinary CPUs. This blocks the
`apple_m1` baseline on all four versions and the macOS golden profiles on 0.17.1
(`apple_m5`), 0.16.0 and 0.15.2 (`apple_m1`). The missing evidence must remain visible
when deciding whether to qualify feature combinations separately.

The golden checks compare complete profiles. Grouping by CPU name hid six M5 exports
without `fuse_aes` among 77 with it and collapsed different macOS version ranges.
The four baseline and six distinct golden profile checks each reject `lse`. The two
M5 feature sets differ from the probed M1 baseline. A shared CPU name or a subset of
recorded flags cannot establish an exact profile match.

What stays open is the class: a feature whose effect lies outside `lowering.zig` (floats,
layouts) at a CPU no probe ran. The full fix below closes it.

## Fix (pending the export-CPU decision)

One mechanism for every target:

- **The table.** The probed feature sets per target and Zig version are a row of data each,
  derived from the native records.
- **Admission.** The translator admits a profile only when its feature set equals a probed
  row's set. Every rule that depends on the CPU is checked against each row of the table.
- **Rejection.** Any other set is rejected with a diagnostic that names the nearest probed row.

The goldens must then be exported at a probed CPU (`-mcpu=baseline`, as #1120 recommends), or
the export CPU must be probed and added as a row.
