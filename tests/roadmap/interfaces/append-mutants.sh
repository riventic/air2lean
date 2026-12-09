#!/usr/bin/env bash
# P06: designated mutants of the capacity that `append` retains (Proofs/Lists/Append.lean,
# Q02: assurance/mutation-map.json). Each changes one place of a statement or of the bound, and
# Proofs.Lists.Append, rebuilt in a check tree (scripts/check-tree.py) over the checkout's 0.17.1
# lists translation with the mutant in place of Append.lean, must fail:
#
#   "append-growth-factor-dropped"   the retained-capacity bound `capBound n` loses the half of
#                                    the length that a growth adds (`n + 33`): a full list grows
#                                    past it, `grown_le` fails.
#   "append-grows-to-plus-one"       a full list is stated to grow to one more item than it holds
#                                    (`xs.length + 1`), not to the translation's `growTo`:
#                                    `append_pos_cap` fails.
#   "append-oom-capacity-changed"    `error.OutOfMemory` is stated to leave the grown capacity:
#                                    the failed growth keeps the old buffer, `append_pos_cap`
#                                    fails.
#
# Called by tests/roadmap/interfaces/check.sh after the checkout's Proofs.Lists build; runs
# under that check's build guard.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-append-mutants.XXXXXX")
trap 'rm -rf "$work"' EXIT

# append_mutant NAME OLD NEW: Append.lean with its one OLD replaced by NEW must fail to build.
append_mutant() {
  local name=$1 tree=$repo_root/.lake/check-tree/interfaces-append-$1
  python3 - Proofs/Lists/Append.lean "$2" "$3" "$work/$name.lean" <<'EOF'
import sys
src, old, new, dst = sys.argv[1:]
text = open(src).read()
assert text.count(old) == 1, (old, text.count(old))
open(dst, 'w').write(text.replace(old, new))
EOF
  python3 scripts/check-tree.py create "$tree" --replace "Proofs/Lists/Append.lean=$work/$name.lean"
  if (cd "$tree" && env -u LEAN_PATH lake build Proofs.Lists.Append) > "$work/$name.log" 2>&1; then
    echo "append mutant: $name builds (it must fail)" >&2
    exit 1
  fi
  grep -q 'error: .*Proofs/Lists/Append.lean' "$work/$name.log" || {
    echo "append mutant: $name failed outside Append.lean" >&2; tail -20 "$work/$name.log" >&2; exit 1; }
  echo "append mutant: $name rejected"
}

append_mutant append-growth-factor-dropped 'def capBound (n : Nat) : Nat := n + n / 2 + 33' \
  'def capBound (n : Nat) : Nat := n + 33'
append_mutant append-grows-to-plus-one \
  '(c ≤ xs.length ∧ c'"'"' = growTo (xs.length + 1))) p (xs ++ [v])' \
  '(c ≤ xs.length ∧ c'"'"' = xs.length + 1)) p (xs ++ [v])'
append_mutant append-oom-capacity-changed \
  '| .error e => ⟪e = "OutOfMemory"⟫ ⋆ alistCap I φ p xs c' \
  '| .error e => ⟪e = "OutOfMemory"⟫ ⋆ alistCap I φ p xs (growTo (xs.length + 1))'
python3 -B scripts/mutation_kill_log.py --check tests/roadmap/interfaces/check.sh \
  tests/roadmap/interfaces/append-mutants.sh append-growth-factor-dropped append-grows-to-plus-one \
  append-oom-capacity-changed
echo "append mutants: ok"
