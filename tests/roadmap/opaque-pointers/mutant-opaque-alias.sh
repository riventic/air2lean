#!/usr/bin/env bash
# Negative check (X01, designated mutant `opaque-alias-admits-all`): a checker that admits every
# constant opaque pointer to a global, whatever the global's storage (Air2Lean/Check.lean,
# `checkGlobalAliasAt` with an unconditional return for opaque pointers), must translate
# reject.zig's `errorEq`. Comparing the handle with a parameter avoids the independent
# rejection of escaping aliases that catches returns and integer conversions.
# The mutated checker replaces the file in a check tree (scripts/check-tree.py), where the
# translator is rebuilt. The mutant is killed when that translator accepts `errorEq`'s export
# of every supported version.
#
#   mutant-opaque-alias.sh    (needs `lake build air2lean` in the checkout; run under
#                              scripts/build-guard.py: the check tree rebuilds the translator)
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
here=tests/roadmap/opaque-pointers
checker=Air2Lean/Check.lean
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-opaque-alias.XXXXXX")
trap 'rm -rf "$work"' EXIT
python3 -B - "$checker" "$work/Check.lean" <<'EOF'
import sys
text = open(sys.argv[1]).read()
old = "  if opaqueTy f.types child then\n"
if text.count(old) != 1:
    sys.exit('opaque-pointers mutant: the opaque-alias test of checkGlobalAliasAt is not the text this mutant changes')
open(sys.argv[2], 'w').write(text.replace(old, '  if opaqueTy f.types child then return\n' + old))
EOF
tree=$repo_root/.lake/check-tree/opaque-alias-mutant
python3 -B scripts/check-tree.py create "$tree" --replace "$checker=$work/Check.lean"
(cd "$tree" && lake build air2lean >/dev/null)
for version in 0.17.1 0.16.0 0.15.2 0.14.1; do
  mkdir -p "$work/$version"
  cp "$here/air-reject/$version/reject.errorEq.json" "$work/$version/"
  if "$repo_root/.lake/build/bin/air2lean" "$work/$version" -o "$work/base-$version.lean" --namespace Mutant \
      --profile abi64-le-v1 > "$work/base-$version.log" 2>&1 ||
      ! grep -Fq 'would erase symbolic error storage' "$work/base-$version.log"; then
    cat "$work/base-$version.log" >&2
    echo "opaque-pointers mutant: errorEq ($version) did not exercise the opaque-alias check" >&2
    exit 1
  fi
  if ! "$tree/.lake/build/bin/air2lean" "$work/$version" -o "$work/$version.lean" --namespace Mutant \
      --profile abi64-le-v1 > "$work/$version.log" 2>&1; then
    cat "$work/$version.log" >&2
    echo "opaque-pointers mutant: errorEq ($version) is still rejected with every opaque alias admitted" >&2
    exit 1
  fi
done
echo "opaque-pointers mutant: killed (admitting every opaque alias translates errorEq, which check.sh rejects)"
python3 -B scripts/mutation_kill_log.py --check "$here/check.sh" "$here/mutant-opaque-alias.sh" 'opaque-alias-admits-all'
