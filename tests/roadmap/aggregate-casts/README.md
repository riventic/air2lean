# Aggregate representation casts and optional pointers (L07)

Zig ≤0.16 `@bitCast` of arrays, `extern` structs and `extern` unions is a memory
reinterpretation with padding bytes undefined (`Zig.reprCast`). Optional pointers convert with
null = address 0, and unwrapping requires non-null. `docs/aggregate-casts.md` gives the rules
and their scope.

| File | Role |
|---|---|
| `probe.zig` | Native probe: the casts' result bytes and the optional-pointer null rules |
| `aarch64-macos-ReleaseSafe.txt` | Its output with stock Zig 0.16.0 (Debug and ReleaseFast print the same) |
| `aggregate_casts.zig` | Source of the exported functions: the probe's casts on runtime operands |
| `air/<version>` | Compiler exports of `aggregate_casts.zig` (0.16.0, 0.15.2, 0.14.1; x86_64-linux ReleaseSafe) |
| `exports.json`, `exports.lock.json` | The export (`scripts/fixture-exports.py`) and its pins: manifest, sources, compilers and every file |
| `air-fast/0.16.0` | The ReleaseFast export of the same source (no safety checks); it translates, all 14 functions |
| `AggregateCasts/Gen.lean` | Retained translation of `air/0.16.0` (the 0.15.2 and 0.14.1 exports translate to the same text apart from the profile header) |
| `AggregateCasts/Proofs.lean` | Round trips without padding, `.unspecified` padding results, failed round trips, optional-pointer rules |
| `Model.lean` | The translated casts against a probe output (padding bytes match any native byte) |
| `Checker.lean` | Accepted for 0.14.1/0.15.2/0.16.0 only; layout, bit-size and optional-pointer rejections |
| `opt_pointers.zig` | Source of the optional-pointer exports of every version: `@intFromPtr`, `@ptrFromInt`, `@ptrCast` unwrap and wrap, `@ptrCast(@alignCast(p))` |
| `air-opt/<version>` | Its compiler exports (0.17.1, 0.16.0, 0.15.2, 0.14.1; x86_64-linux ReleaseSafe) |
| `AggregateCasts/OptPointers.lean` | Retained translation of `air-opt/0.17.1` (the other versions' exports translate to the same text apart from the profile header) |
| `AggregateCasts/OptProofs.lean` | Null rules, alignment and null panics, wrap/unwrap, on that translation |
| `OptModel.lean` | Its model lines, compared with `opt-native/<version>.txt` |
| `opt_probe.zig`, `opt_panic.zig` | Native probes running the exported functions (`check.sh --native-opt VERSION`: x86_64-linux in Docker, ReleaseSafe and Debug) |
| `opt-native/<version>.txt`, `opt-native/wrong.txt` | Retained native output of each version; results of wrong models (designated mutants) |

```sh
lake build ZigLean ZigLean.ReprCast Air2Lean air2lean
bash tests/roadmap/aggregate-casts/check.sh            # add --native with AIR2LEAN_ZIG_NATIVE=<stock zig>
source scripts/rosetta.sh; AIR2LEAN_ZIG_NATIVE=<stock zig VERSION> \
  bash tests/roadmap/aggregate-casts/check.sh --native-opt VERSION
```

## Safety checks and padded integers

ReleaseSafe emits two safety checks in these functions:

- `optFromAddr` (`@ptrFromInt` to `?*u32`): `addr & 3 == 0`, else the `incorrectAlignment` panic,
  then the `bitcast`. A misaligned address panics; the model reproduces it
  (`optFromAddr_misaligned`).
- `optUnwrap` (`@ptrCast` of `?*u32` to `*u32`): `bitcast` to `usize`, `addr != 0`, else the
  `castToNull` panic, then the `bitcast`. `optUnwrap_some` and `wrap_unwrap` need a nonzero
  address.

The compiled functions use `pub fn` plus a `comptime` reference because array parameters are not
allowed in `export fn`.

A representation cast decodes its bytes with the backend's storage encoding, and the backends
differ on a padded integer: LLVM (up to 0.16.0) ignores a `u24`'s padding byte, the self-hosted
x86_64 backend reads it as part of the value. A backend whose encoding the model does not have
(fail closed, as `checkPaddedStorage` rejects a padded integer in memory) rejects the two casts of
`[2]u24`: `check.sh` alters only `profile.backend` of their export to `stage2_c` and requires the
rejection and its diagnostic. The exported `u24x2ToU56` and `u56ToU24x2` (LLVM) translate, and
their theorems (`u24x2ToU56_padding`, `u56ToU24x2_lossy`) and model lines are about that
translation.

```sh
python3 -B scripts/fixture-exports.py verify aggregate-casts   # a fresh export equals air/
python3 -B scripts/fixture-exports.py check aggregate-casts    # no compiler: the lock
```
