# Unprobed CPU feature sets are translated without a record

Audit of 2026-12-17 on `coord/batch-1217ae` `6a6757288`. Class: SOUNDNESS (fail closed). The
translator admits a profile whose CPU feature set no native probe has observed. Status: open. The
single-feature sweeps below are diagnostic evidence only. They neither qualify complete
profiles nor change translator admission. PR #1141 records the decision to qualify the
resolved feature set for each target and Zig version.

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
   at `znver4` (PR #1120).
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
  is already declared and rejected. That run concerns only the tested CPU configuration.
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

The translation stated a result the program did not compute. For profiles with an explicit
feature list, the x86_64-linux row now requires both SSE and SSE2. The normalizer enforces
the same requirement. Legacy schema 11 still requires an explicit profile assumption.

Other x86_64 features checked against the rules:

- `cx16` makes Zig's `max_atomic_bits` 128. The row's `atomicBits` is 64 at every CPU, so a
  16-byte atomic stays rejected (conservative).
- `fma` turns `@mulAdd` into `vfmadd`: the same value as compiler_rt's `fma`.
- `avx512fp16` makes an `f16` `@mulAdd` one rounding: already rejected per operation
  (`CheckCtx.checkMulAdd`, `tests/roadmap/mul-add-lowering`).
- `f16c` converts `f16` with `vcvtph2ps`/`vcvtps2ph`: exact or correctly rounded, as the routines
  (by the manuals, not a record; NaN payloads not compared).

## Single-feature sweeps

`tests/roadmap/aarch64-abi/feature_sweep.py` toggles each AArch64 feature at three CPUs
per target. It compares the assembly for `lowering.zig` with that of the base CPU.
`same` records identical instructions, `checked` a change accepted by `Lowering.lean`,
`unchecked` a refused change and `no-compile` an incomplete assembly probe. Identical
instructions alone cannot establish that two CPUs give the same guarantees.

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

`test_cpu_features.py --self-test` validates the records for both targets and all four
versions and reproduces the failure below on distinct golden profiles. To repeat a
sweep, run `feature_sweep.py record --target TRIPLE --zig STOCK_ZIG --jobs N` under
the build guard. Each target and compiler pair publishes its file atomically.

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
The rejected proposal to require every row to pass would exclude both `lse` and `outline_atomics` on this
target, even though `lse` alone passes on the two ordinary CPUs. This would block the
`apple_m1` baseline on all four versions and the macOS golden profiles on 0.17.1
(`apple_m5`), 0.16.0 and 0.15.2 (`apple_m1`). The missing evidence must remain visible
when deciding whether to qualify feature combinations separately.

The golden checks compare complete profiles. Grouping by CPU name hid six M5 exports
without `fuse_aes` among 77 with it and collapsed different macOS version ranges.
The four baseline and six distinct golden profile checks each reject `lse`. The two
M5 feature sets differ from the probed M1 baseline. A shared CPU name or a subset of
recorded flags cannot establish an exact profile match.

## Required follow-up

For complete qualification, include effects outside `lowering.zig`, including floats and layouts.
The two M5 configurations require separate evidence.

One mechanism for every target:

- **The table.** The probed feature sets per target and Zig version are a row of data each,
  derived from the native records.
- **Admission.** The translator admits a profile only when its feature set equals a probed
  row's set. Every rule that depends on the CPU is checked against each row of the table.
- **Rejection.** Any other set is rejected with a diagnostic that names the nearest probed row.

The goldens must then be exported at a probed CPU (`-mcpu=baseline`, as #1120 selects for Linux), or
the export CPU must be probed and added as a row.
