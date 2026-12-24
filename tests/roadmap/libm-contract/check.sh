#!/usr/bin/env bash
# F02: the contract of a transcendental routine (docs/floats.md §Contract of a transcendental
# function). The library LibmClient (tests/roadmap/lakefile.toml) proves the stable logistic function
# of logistic.zig if every `@exp` that the build uses has the contract, and the Hann window of hann.zig if
# every `@cos` is faithful (docs/floats.md §Error bounds), over the translations of Zig
# 0.17.1, 0.16.0, 0.15.2 and 0.14.1 without libc, and LibmClient/Platform.lean for the platform's `@exp` by premise
# MTH-08. The retained AIR is the export that exports.lock.json pins, the retained translations are
# the translator's output, and every proof is the 0.17.1 one renamed. LibmClient/Refute.lean refutes the
# bounds and the monotonicity that a recorded native row breaks. The judgements of native.py, bounds.py and
# mono.py are tested on recorded wrong results; mutants of the contract and of the calls must break it
# (mutations.py), and the folding counterexample (architecture-audit/libm-fold) stays a run.
# Run it under scripts/build-guard.py. Needs a built translator; runs no patched compiler. With
# AIR2LEAN_NATIVE_ZIG (a stock Zig with records for this host), also compares native.json,
# and with AIR2LEAN_NATIVE_BOUNDS=1 too bounds.json and mono.json (about six minutes per build mode and libc).
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
here=tests/roadmap/libm-contract
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-libm-contract.XXXXXX")
trap 'rm -rf "$work"' EXIT
python3 -B scripts/fixture-exports.py check libm-contract
python3 -B "$here/test_native.py"
python3 -B "$here/test_bounds.py"
python3 -B "$here/test_mono.py"
platform=(--allow-unqualified-build-mode --assume-platform-libm)
translate() { # VERSION MODULE EXPORT [FLAG...]
  local namespace=V${1//./_}.$2 primary=X64 prefix=logistic.
  [ "$2" != Hann ] || { primary=Hann; prefix=hann.; }
  "$translator" "$here/air/$1/$3" -o "$work/Gen.lean" --namespace "LibmClient.$namespace" --prefix "$prefix" "${@:4}"
  cmp "$work/Gen.lean" "$here/LibmClient/${namespace//.//}/Gen.lean"
  [ "$namespace" = "V0_17_1.$primary" ] || python3 -B scripts/fixtures.py instance \
    "$here/LibmClient/V0_17_1/$primary/Proofs.lean" --subst "V0_17_1=V${1//./_}" ${5:+--subst "X64=$2"}
}
for version in 0.17.1 0.16.0 0.15.2 0.14.1; do
  translate "$version" X64 x86_64-linux
  translate "$version" Hann hann-x86_64-linux
done
translate 0.14.1 Musl x86_64-linux-musl "${platform[@]}"
translate 0.15.2 Macos aarch64-macos "${platform[@]}"
# Without libc the routine is compiler_rt's: the platform premise is refused.
if "$translator" "$here/air/0.17.1/x86_64-linux" -o "$work/Refused.lean" --namespace Refused \
    --prefix logistic. "${platform[@]}" 2> "$work/refused.txt"; then
  echo 'libm-contract: --assume-platform-libm accepted without libc' >&2; exit 1
fi
grep -q "are compiler_rt's, not the platform's" "$work/refused.txt"
python3 -B scripts/fixtures.py build LibmClient
python3 -B scripts/fixtures.py audit --library LibmClient \
  --declaration LibmClient.V0_17_1.X64.logistic64_total \
  --declaration LibmClient.V0_17_1.Hann.hann32_total \
  --declaration LibmClient.V0_14_1.Hann.hann64_total \
  --declaration LibmClient.V0_14_1.Musl.logistic64_platform \
  --declaration LibmClient.V0_15_2.Macos.logistic64_platform \
  --declaration LibmClient.sin_f128_via_f64 \
  --declaration LibmClient.cos_f128_not_mono \
  --declaration LibmClient.faithful_not_mono
# Two calls on one operand can differ, and the native result of the folding finding is a run.
bash tests/roadmap/architecture-audit/libm-fold/check.sh --require-fixed libm-congruence
python3 -B "$here/mutations.py" "$work"
[ -z "${AIR2LEAN_NATIVE_ZIG:-}" ] || python3 -B "$here/native.py" run "$AIR2LEAN_NATIVE_ZIG"
if [ -n "${AIR2LEAN_NATIVE_BOUNDS:-}" ]; then
  python3 -B "$here/bounds.py" run "${AIR2LEAN_NATIVE_ZIG:?}"
  python3 -B "$here/mono.py" run "$AIR2LEAN_NATIVE_ZIG"
fi
echo 'libm-contract: ok'
