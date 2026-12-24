# The x86_64-linux goldens carry the export host's CPU

Audit of 2026-12-17 on main `71fadb4b8` (measurements on `coord/batch-1217ae`, which has the
same `scripts/check.sh` CPU rule). PR #1120 selects baseline for x86_64-linux. The export paths follow it since 2026-12-20; the
other families' profile records are re-recorded later (§Implementation). Engine-ledger row `floatops-linux-export` (closed 2026-12-20) pointed here.

## Facts

- **The rule.** `scripts/check.sh` (and `tests/roadmap/dispatch/check.sh`,
  `tests/roadmap/air-semantics/conformance.py`'s `export_air`) passes `-mcpu=baseline` only on
  aarch64-linux. On x86_64-linux the export is for the host's native CPU, and the profile records
  it.
- **The committed goldens.** Of the x86_64-linux golden AIR files with a profile, 697 record
  `cpu` `znver4` with `avx512`/`fma` features (most examples, every version). 211 record `x86_64`,
  the baseline CPU: `basic`, `threadsync`, `sync` at 0.16.0 and 0.17.1, and `floatops` at 0.17.1,
  which were exported under Rosetta (`docs/rosetta.md`) or on a host without those features.
  The aarch64-linux goldens record `generic`, the baseline CPU. The other targets already pin
  one: the fixture exports (`tests/roadmap/*/exports.json`, `scripts/fixture-exports.py`) pass
  `-target` and an explicit `-mcpu` (`baseline`, or a named CPU where the fixture is about one,
  as `mul-add-lowering`'s `haswell`/`sapphirerapids`). The native differential harness
  (`scripts/diff.sh`) and the build-mode runs (`scripts/build-modes.py`,
  `assurance/build-modes.json`) pass `-mcpu=baseline`. Only aarch64-macos records the host CPU
  (`apple_m1`/`apple_m5`).
- **What the model says it follows.** `docs/floats.md` names the reference as "x86_64-linux,
  `-mcpu=baseline`, the CI target". `assurance/build-modes.json`'s premise TRU-03 trusts "LLVM
  lowering of the same source with -OReleaseSafe -mcpu=baseline". The committed x86_64-linux
  translations come from `znver4` AIR.
- **The CPU changes the profile, not the bodies (outside `floatops`).** The same patched
  compiler on one x86_64-linux host (arc, a `znver4` CPU) exported every example twice, once at
  the native CPU and once at `-mcpu=baseline`. Every file's profile differs. The raw JSON without
  the profile differed in these files:

  | Zig | example: files whose raw JSON differs |
  |---|---|
  | 0.17.1 | atomics 3, layout 4, lists 2, sync 6, threads 3 |
  | 0.16.0 | atomics 4, iogroup 3, layout 4, lists 8, slices 1, sync 14, threads 4 |
  | 0.15.2 | atomics 5, threads 5, threadsync 37 |
  | 0.14.1 | threadsync 59 |

  After the compiler-identity normalization `check.sh` applies (`normalize-air.py`:
  `__func_N`, `__anon_N`, …), each of these examples has **0** differing files at every
  version. The raw differences are identity numbering only. The translations of the two exports
  are equal line for line (the profile's `cpu` lines aside) for each example in the table. So
  no committed `Gen.lean`, `AirCert` or proof changes under baseline. Only the profile records
  change. This confirms `golden-host.md`'s "the CPU does not change these translations" for
  the corpus outside `floatops`.
- **`floatops`.** At a CPU with `fma` the f32 (0.17.1 also f16) `@mulAdd` is the CPU's
  instruction, and the model states compiler_rt's routine, so the translator rejects the export
  (`Dialect.mulAddModel`, `docs/floats.md` §Targets). That rejection is right. So on a `znver4` host
  `floatops` has no x86_64-linux translation at all. At `-mcpu=baseline` on the same host the
  export translates and `check.sh` passes at 0.17.1 and 0.16.0 (host-local, not committed).
- **CI.** The golden jobs (`ubuntu-24.04` runners, `matrix.part == 'golden'`) run `check.sh` at
  the runner's native CPU and compare the fresh export with the goldens after normalization.
  On main run 50028133227 (`71fadb4b8`) all four failed. Two causes:
  1. `floatops`: "`@mulAdd` on f32 (0.17.1: f16) is outside the subset for this profile", at
     every version. The runner CPU has `fma`.
  2. `slices`: "AIR output for slices does not match its golden files" (0.15.2, 0.16.0, 0.17.1).
     This is an exporter change (a pointer type's `sentinel_value`), not the CPU.

  The other examples pass there, as the normalized comparison above predicts. So today the
  fresh-export check depends on the host CPU through `floatops` alone. It passes on a host
  without `fma` (the Rosetta container) and fails on every `fma` host, the CI runners included.

## Finding

The x86_64-linux case of a claim is "the program as compiled for the exporting host's CPU", and
which CPU that is depends on where the goldens were last exported. That is not the
documented reference (`-mcpu=baseline`, TRU-03). It is also not one CPU across the corpus
(`znver4` and `x86_64` side by side, in one version). A re-export on another host changes
every profile record, and on an `fma` host it makes `floatops` untranslatable. It changes no
other body or translation (measured above). Nothing false is committed: each
translation is a faithful model of the AIR it was made from, and the profile names its CPU. The
gap is that the claim's target is chosen by accident, and fresh-export checks are
host-dependent.

## Options

- **(a) Baseline everywhere.** `check.sh`, `dispatch/check.sh` and `conformance.py` pass
  `-mcpu=baseline` on every Linux host (one rule with aarch64-linux). Then every x86_64-linux
  golden is re-exported once.
  - Cost: one re-export of the 697 `znver4` golden files. Only their profile records change, and
    the profile records in the `Gen.lean` headers and `AirCert`s that quote them; no translation
    body and no proof changes (measured above). Every claim's x86_64-linux CPU becomes `x86_64`
    (baseline).
  - Gains: the export is host-independent (any x86_64 host, CI runner or the Rosetta container
    gives the same AIR). The claims match `docs/floats.md` and TRU-03, which are about baseline.
    The native differential harness and the AIR describe the same CPU. `floatops` translates on
    x86_64-linux, so ledger row `floatops-linux-export` (1) closes, and the interpreter's
    conformance gains `floatops.cmp64`.
- **(b) Keep `znver4` and pass `-mcpu=znver4` explicitly.** The export is host-independent, and
  the goldens stay.
  - Cost: the 211 `x86_64` goldens (basic, threadsync, sync 0.16.0/0.17.1, floatops 0.17.1) are
    re-exported at `znver4`. `floatops` stays rejected on x86_64-linux for good (its f32 `@mulAdd`
    is an instruction there), so row `floatops-linux-export` (1) cannot close. The native
    harness (`-mcpu=baseline`) and the build-mode runs test another CPU than the claims'.
    `docs/floats.md` and TRU-03 would have to be restated for `znver4`. A host that cannot run
    `znver4` code (the Rosetta container, older CI runners) can still export it, but cannot run
    the native differential at that CPU.
- **(c) Both profiles.** Each x86_64-linux case is exported and translated at baseline and at
  `znver4`, the latter as an `air-linux-x86_64-znver4/` overlay.
  - Cost: a second profile per case whose bodies are identical outside `floatops`, a second case per claim in the
    inventory and the case-family machinery, two CI exports. A CPU selector in `check.sh`'s
    golden lookup would be new mechanism. `floatops` exists only in the baseline profile.

**Decision (a).** It is the one rule the rest of the repository already states (aarch64-linux,
fixtures, native harness, build modes, `docs/floats.md`, TRU-03). It makes every fresh-export
check host-independent, and it is the only option under which `floatops` has an x86_64-linux
translation. (b) keeps a CPU no other part of the trust chain uses, and keeps `floatops` out
permanently. (c) doubles the x86_64-linux cases for no claim anyone has asked for.

Update all three export paths together with a fresh export of the x86_64-linux goldens,
their generated headers and the AirCert records. Rewriting the CPU field on old evidence
would falsely attribute a native export to the baseline CPU. This audit leaves those
artifacts and the profiles they establish unchanged.

## Implementation (2026-12-20, lane floatops)

- **Export paths.** `scripts/check.sh`, `tests/roadmap/dispatch/check.sh` and
  `tests/roadmap/air-semantics/conformance.py` pass `-mcpu=baseline` on every Linux host.
- **`floatops`.** Its four x86_64-linux overlays (`tests/golden/<v>/floatops/air-linux`, all
  seven functions) were already baseline exports (`x86_64`). A fresh
  `scripts/regen.sh --export-example floatops <v> x86_64-linux-gnu baseline` is byte-identical
  to each of them at 0.14.1, 0.15.2, 0.16.0 and 0.17.1.
- **The other families are not re-exported yet.** The committed `znver4` profile records (the
  golden AIR files counted above and the first-line headers of the generated modules that quote
  them) stay until one coordinator-owned regeneration batch after Lists and Layout land. That
  batch runs `scripts/regen.sh --rerecord-profiles <example>...`, then `scripts/regen.sh --pr`
  for the headers and certificates. `--rerecord-profiles` re-exports each x86_64-linux golden
  file that records another CPU than `x86_64`, at the baseline CPU. It replaces a file only when
  the fresh AIR equals the committed AIR after `check.sh`'s normalization, the profile left out.
  Any other difference fails before a file is written.
- **What the mixed state means.** No check gets weaker. `check.sh` still validates the fresh
  export's own profile against its translation report (`normalize-air.py --actual`), and the
  fresh AIR without its profile must equal the goldens. So on every run the baseline export has
  the same AIR as the `znver4` golden it is compared with. A theorem over such a translation
  therefore holds for the baseline program too, through that comparison. The `znver4` record
  still truthfully says which export the committed file came from. Readers of the recorded CPU
  model:
  - `scripts/premises.py` reads the header's `profile.features` only for a target entry with a
    `condition` (`absent_cpu_features`). Only the wasm32 entries of ORD-06 have one; x86_64-linux
    has none.
  - The fixture exports (`normalize-generated.py` `fresh_linux_profile`, the fixtures'
    `check-export.py`) require `x86_64` and are baseline already.
  - `libmImpl` (MTH-02) quotes the profile in the translation body. Only `floats` and `floatops`
    emit it, and both are baseline already.
  - `examples/asm` translates with `--assume-asm-cpu-features lzcnt,popcnt` (ASM-09). At
    `znver4` the profile has both features and the admission is redundant. At baseline it is
    load-bearing, which is the case the premise states ("the CPU that runs the program has
    them, although the profile's CPU does not list them"). The asm headers already record the
    admission, so the claims already list ASM-09. The premise's statement is unchanged.
  - The re-recording batch changes the bytes of the generated modules whose headers it
    rewrites, so the hashes pinned for them (theorem-inventory runs, provenance pins) go stale
    and are regenerated in that batch.

## The whole target, not only the CPU (2026-12-24)

The libm key of `floatops` (`BuildProfile.libmKey`) names the full target triple. A detected host puts
its own kernel and glibc versions there (`x86_64-linux.7.0...7.0-gnu.2.39` on a CI runner), so the
translation still differed per host and all golden jobs failed. `scripts/check.sh` now passes a fixed
`-target` (`<arch>-linux-gnu`, `aarch64-macos`) with `-mcpu=baseline` on every host. With it `floatops`
equals its golden at every version on x86_64-linux, aarch64-linux and aarch64-macos. The dispatch check
and `conformance.py` still pass only the CPU.
