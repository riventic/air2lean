#!/usr/bin/env bash
# std's `Io.Threaded` behind the futex slots of `std.Io` (README.md; engine-ledger row
# s6-futex-hand-rows, step E2): the committed exports of its three slot functions translate under
# `--io-model translated` for every version and target, elaborate, and the proofs hold over each.
# Needs a built translator and the library modules the proofs import (`scripts/lean-deps.py
# --build` builds them); runs no compiler.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
here=tests/roadmap/io-threaded
[ "$#" -eq 0 ] || { echo 'usage: check.sh' >&2; exit 2; }
python3 -B scripts/lean-deps.py --build "$here"
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
lean_cmd=(python3 -B scripts/lean-deps.py --lean)  # `lake env lean` with Lake's native fsym
if [ -n "${AIR2LEAN_LEAN:-}" ]; then lean_cmd=("$AIR2LEAN_LEAN"); fi
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-io-threaded.XXXXXX")
trap 'rm -rf "$work"' EXIT
python3 -B scripts/fixture-exports.py check io-threaded
root=$work/root
export LEAN_PATH="$root:$repo_root/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"
mkdir -p "$root/IoThreaded"
elaborate() { # elaborate MODULE: $root/IoThreaded/MODULE.lean, its messages on stdout
  "${lean_cmd[@]}" -R "$root" -o "$root/IoThreaded/$1.olean" "$root/IoThreaded/$1.lean"
}
# proofs MODULE: it elaborates over the last translation, with only the standard axioms in every
# theorem and definition.
proofs() {
  local out="$work/$1.txt" source="$here/IoThreaded/$1.lean" names
  names=$(grep -oE '^(theorem|def) [^ :({[]+' "$source" | cut -d' ' -f2)
  { cat "$source"; echo
    for name in $names; do echo "#print axioms IoThreaded.$1.$name"; done
  } > "$root/IoThreaded/$1.lean"
  elaborate "$1" > "$out" 2>&1 || { cat "$out" >&2; exit 1; }
  python3 - "$out" "$(wc -w <<< "$names")" <<'PY'
import re, sys
text, n = open(sys.argv[1]).read(), int(sys.argv[2])
groups = re.findall(r"depends on axioms: \[([^\]]*)\]|(does not depend on any axioms)", text)
used = {a.strip() for g, _ in groups for a in g.split(",") if a.strip()}
assert ": error" not in text and len(groups) == n, text
assert used <= {"propext", "Classical.choice", "Quot.sound"}, text
PY
}
for version in 0.16.0 0.17.1; do
  for target in linux:Linux macos:Macos; do
    "$translator" "$here/air-${target%%:*}/$version" -o "$root/IoThreaded/Slots.lean" \
      --namespace IoThreaded.Slots --profile abi64-le-v1 --io-model translated
    elaborate Slots > "$work/Slots.txt" 2>&1 || { cat "$work/Slots.txt" >&2; exit 1; }
    for module in "${target##*:}" Cancel; do
      proofs "$module"
      echo "io-threaded: $module holds over the $version ${target%%:*} translation"
    done
  done
done
echo 'io-threaded gate passed: 2 versions x 2 targets'
