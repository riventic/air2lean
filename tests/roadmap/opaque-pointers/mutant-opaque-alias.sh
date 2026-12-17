#!/usr/bin/env bash
# Negative check (X01, designated mutant `opaque-alias-admits-all`): a checker that admits every
# constant opaque pointer to a global, whatever the global's storage (Air2Lean/Check.lean,
# `checkGlobalAliasAt`: the error-storage test of an opaque alias replaced by `true`), must
# translate reject.zig's `errorAddr` (the address of a `*Handle` constant of a
# `var anyerror!u32`, which does not escape), which the unmutated checker rejects (check.sh).
# The mutated checker replaces the file in a check tree (scripts/check-tree.py), where the
# translator is rebuilt; the mutant is killed when that translator accepts `errorAddr`'s export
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
start = "    if hasErrorStorage f.types global.ty then\n"
end = "        closedErrorFreeAliasGraph f.types global.ty global.ty then return\n"
i = text.find(start)
j = text.find(end, i)
old = text[i:j + len(end)] if i >= 0 and j >= 0 else start
if text.count(old) != 1:
    sys.exit('opaque-pointers mutant: the opaque-alias test of checkGlobalAliasAt is not the text this mutant changes')
open(sys.argv[2], 'w').write(text.replace(old, '    if true then return\n'))
EOF
tree=$repo_root/.lake/check-tree/opaque-alias-mutant
python3 -B scripts/check-tree.py create "$tree" --replace "$checker=$work/Check.lean"
(cd "$tree" && lake build air2lean >/dev/null)
for version in 0.17.1 0.16.0 0.15.2 0.14.1; do
  mkdir -p "$work/$version"
  cp "$here/air-reject/$version/reject.errorAddr.json" "$work/$version/"
  if ! "$tree/.lake/build/bin/air2lean" "$work/$version" -o "$work/$version.lean" --namespace Mutant \
      --profile abi64-le-v1 > "$work/$version.log" 2>&1; then
    cat "$work/$version.log" >&2
    echo "opaque-pointers mutant: errorAddr ($version) is still rejected with every opaque alias admitted" >&2
    exit 1
  fi
done
echo "opaque-pointers mutant: killed (admitting every opaque alias translates errorAddr, which check.sh rejects)"
python3 -B scripts/mutation_kill_log.py --check "$here/check.sh" "$here/mutant-opaque-alias.sh" 'opaque-alias-admits-all'
