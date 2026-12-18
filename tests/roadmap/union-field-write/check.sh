#!/usr/bin/env bash
# A write of part of an `extern` or `packed` union field keeps the other bytes
# (docs/architecture-audit/2026-12-17-union-field-write-default.md, README.md).
#
#   check.sh [--check]            translate each retained export (0.14.1 0.15.2 0.16.0 0.17.1),
#                                 compare with UnionFieldWrite/<version>/Gen.lean, check that each
#                                 version's Model.lean is the 0.17.1 one with the version renamed,
#                                 build the library UnionFieldWrite (tests/roadmap/lakefile.toml: the
#                                 translations and the kernel proofs of the models), audit the
#                                 models' axioms, and compare the lines each model's `main` prints
#                                 with the recorded native outputs expected/<version>-{x86_64,aarch64}.txt
#                                 (a model line `unspecified` matches any native value)
#   check.sh --native VERSION     build native.zig with a stock Zig VERSION (AIR2LEAN_ZIG_NATIVE)
#                                 for x86_64-linux-musl and aarch64-linux-musl (ReleaseSafe and
#                                 Debug), run them (Docker linux/amd64 and linux/arm64, unless
#                                 AIR2LEAN_X86_64_RUN / AIR2LEAN_AARCH64_RUN is set; empty: the
#                                 host), and compare with expected/VERSION-<arch>.txt
#
# The exports are declared in exports.json and pinned by exports.lock.json
# (scripts/fixture-exports.py check|verify|export union-field-write; the default run checks the
# lock). Needs a built translator; Lake builds the library with what it imports
# (scripts/fixtures.py; run it under scripts/build-guard.py). The mutants are mutations.py.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
# shellcheck source=../../../scripts/rosetta.sh
source scripts/rosetta.sh
dir=tests/roadmap/union-field-write
versions=(0.14.1 0.15.2 0.16.0 0.17.1)
arches=(x86_64:amd64 aarch64:arm64)

# `model` against `native`: equal lines, except that `unspecified` matches any value.
compare() {
  python3 - "$1" "$2" <<'PY'
import sys
model, native = (open(p).read().splitlines() for p in sys.argv[1:3])
ok = len(model) == len(native)
for m, n in zip(model, native):
    mn, _, mv = m.partition(": ")
    nn, _, nv = n.partition(": ")
    if mn != nn or (mv != "unspecified" and mv != nv):
        print(f"model {m!r} != native {n!r}", file=sys.stderr); ok = False
if not ok:
    sys.exit(f"{sys.argv[1]} does not match {sys.argv[2]}")
PY
}

case "${1:---check}" in
  --native)
    [ "$#" -eq 2 ] || { echo 'usage: check.sh --native VERSION' >&2; exit 2; }
    : "${AIR2LEAN_ZIG_NATIVE:?set a stock Zig of that version}"
    work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-union-field-write.XXXXXX")
    trap 'rm -rf "$work"' EXIT
    for entry in "${arches[@]}"; do
      IFS=: read -r arch platform <<<"$entry"
      for mode in ReleaseSafe Debug; do
        exe="native-$arch-$mode"
        # shellcheck disable=SC2086
        "$AIR2LEAN_ZIG_NATIVE" build-exe ${AIR2LEAN_ROSETTA_LINK_FLAGS:-} "-O$mode" -target "$arch-linux-musl" \
          -femit-bin="$work/$exe" "$dir/native.zig"
        runner_var="AIR2LEAN_$(tr '[:lower:]' '[:upper:]' <<<"$arch")_RUN"
        if [ -n "${!runner_var+set}" ]; then
          # shellcheck disable=SC2086
          ${!runner_var} "$work/$exe" > "$work/$exe.txt" 2>&1 ||
            { echo "native $arch-linux-musl $mode ($2) failed:" >&2; cat "$work/$exe.txt" >&2; exit 1; }
        else
          docker run --rm --platform "linux/$platform" -v "$work:/w:ro" alpine:3 \
            sh -c "/w/$exe 2>&1" > "$work/$exe.txt"
        fi
        cmp "$dir/expected/$2-$arch.txt" "$work/$exe.txt" ||
          { echo "native $arch-linux-musl $mode ($2) differs from expected/$2-$arch.txt" >&2; exit 1; }
        echo "native $arch-linux-musl $mode ($2) matches expected/$2-$arch.txt"
      done
    done
    exit ;;
  --check) [ "$#" -le 1 ] || { echo 'usage: check.sh [--check]' >&2; exit 2; } ;;
  *) echo 'usage: check.sh [--check|--native VERSION]' >&2; exit 2 ;;
esac
python3 -B scripts/fixture-exports.py check union-field-write
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-union-field-write.XXXXXX")
trap 'rm -rf "$work"' EXIT
primary="$dir/UnionFieldWrite/V0_17_1/Model.lean"
models=() mains=() theorems=()
for v in "${versions[@]}"; do
  t="V${v//./_}"
  # The retained translation is the fresh one, byte for byte (Lake builds the retained file).
  "$translator" "$dir/air/$v/union_field_write" -o "$work/$t.lean" --namespace "UnionFieldWrite.$t" \
    --prefix union_field_write.
  cmp "$work/$t.lean" "$dir/UnionFieldWrite/$t/Gen.lean"
  # Every version's model states the same theorems: the 0.17.1 one, the version renamed.
  [ "$t" = V0_17_1 ] || python3 -B scripts/fixtures.py instance "$primary" --subst "V0_17_1=$t"
  models+=("UnionFieldWrite.$t.Model")
  mains+=("UnionFieldWrite.$t.Model:UnionFieldWrite.$t.Model.main")
  theorems+=(--declaration "UnionFieldWrite.$t.Model.externByte_keeps"
    --declaration "UnionFieldWrite.$t.Model.errorKept_busy"
    --declaration "UnionFieldWrite.$t.Model.externPointer_keeps"
    --declaration "UnionFieldWrite.$t.Model.packedBits_keeps")
done
python3 -B scripts/fixtures.py build UnionFieldWrite
# Compiled and audited (axioms, sorry, kernel replay), not only run: they are indexed (F2).
python3 -B scripts/fixtures.py audit "${models[@]}" "${theorems[@]}"
# Each model's lines against the retained native observations of both targets.
python3 -B scripts/fixtures.py run "$work/lines" "${mains[@]}"
for v in "${versions[@]}"; do
  lines="$work/lines/UnionFieldWrite.V${v//./_}.Model.main.txt"
  for entry in "${arches[@]}"; do
    compare "$lines" "$dir/expected/$v-${entry%%:*}.txt"
  done
  echo "$v: translation, kernel proofs and $(wc -l < "$lines" | tr -d ' ') model lines match x86_64 and aarch64"
done
# Mutants of the retained 0.17.1 translation (mutations.py): each builds and fails the model.
python3 -B "$dir/mutations.py" --self-test
python3 -B "$dir/mutations.py" generate "$work/mutants" | while read -r name module; do
  python3 -B scripts/fixtures.py mutant "union-field-write-$name" --src "$work/mutants/$name" --fails "$module"
  python3 -B "$dir/mutations.py" kill "$name"
done
echo 'union-field-write translation, proof and native-agreement gates passed'
