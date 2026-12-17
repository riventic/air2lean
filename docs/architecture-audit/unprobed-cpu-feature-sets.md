# Unprobed CPU feature sets are translated without a record

Audit of 2026-12-17 on `coord/batch-1217ae` `6a6757288`. Class: SOUNDNESS (fail closed). The
translator admits a profile whose CPU feature set no native probe has observed. Status: open.
The fix (a feature-set table as data; any other set is rejected) is pending the maintainer's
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

## Fix (pending the export-CPU decision)

One mechanism for every target:

- **The table.** The probed feature sets per target and Zig version are a row of data each,
  derived from the native records.
- **Admission.** The translator admits a profile only when its feature set equals a probed
  row's set. Every rule that depends on the CPU is checked against each row of the table.
- **Rejection.** Any other set is rejected with a diagnostic that names the nearest probed row.

The goldens must then be exported at a probed CPU (`-mcpu=baseline`, as #1120 recommends), or
the export CPU must be probed and added as a row.
