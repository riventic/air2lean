#!/usr/bin/env bash
# Negative checks: mutants of the program's own allocator (AllocBudget/Gen.lean, the retained translation of
# budget.zig) must not satisfy its specification. Each mutant is well-typed; the walk of its entries
# (AllocBudget.Spec, or AllocBudget.Total for the last one) fails for it. M01.
#
#   budget-free-keeps-count    `free` does not count the bytes off: the budget is never given back
#   budget-limit-off-by-one    a request one byte above what is left is admitted: the bytes that are out pass the
#                              limit
#   budget-no-rollback         `alloc` keeps the charge when the child has no room: a refusal changes the count
#   budget-resize-keeps-count  a `resize` that succeeds does not move the count
#   budget-alloc-retries       `alloc` asks again when the child has no room: it need not return. The walk stops at
#                              the call of itself, for which there is no total rule. That the fault is only one of
#                              termination is proved for the same entry in AllocBudget/Retry.lean.
#
# The mutants are built by Lake apart from the fixture (scripts/fixtures.py mutant); run from anywhere, under
# scripts/build-guard.py.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
here=tests/roadmap/alloc-budget
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-alloc-budget-mutant.XXXXXX")
trap 'rm -rf "$work"' EXIT
python3 - "$here/AllocBudget/Gen.lean" "$work" <<'EOF'
import pathlib, sys
text, work = open(sys.argv[1]).read(), pathlib.Path(sys.argv[2])
# mutant -> (function, text in it, replacement)
edits = {
    "budget-free-keeps-count":
        ("Budget_free", "        let _i26 ← Zig.store (α := BitVec 64) 8 i22 i25\n", ""),
    "budget-limit-off-by-one":
        ("Budget_admits", "Zig.le false i15 i16", "Zig.le false i15 (i16 + 1)"),
    "budget-no-rollback":
        ("Budget_alloc", "              let _i42 ← Zig.store (α := BitVec 64) 8 i39 i41\n", ""),
    "budget-resize-keeps-count":
        ("Budget_resize", "          let _i42 ← Zig.store (α := BitVec 64) 8 i36 i41\n", ""),
    "budget-alloc-retries":
        ("Budget_alloc", "8 i39 i41\n              pure (.ret none)",
         "8 i39 i41\n              pure (.ret (← Zig.callC (Budget_alloc p0 p1 p2 p3)))"),
}
for name, (fn, before, after) in edits.items():
    start = text.index(f"\ndef {fn} ")
    end = text.index("\ndef ", start + 1)
    body = text[start:end]
    assert body.count(before) == 1, f"{name}: the mutated text is not once in {fn}"
    out = work / name / "AllocBudget" / "Gen.lean"
    out.parent.mkdir(parents=True)
    out.write_text(text[:start] + body.replace(before, after) + text[end:])
(work / "mutants").write_text("".join(f"{name}\n" for name in edits))
EOF
mutants=()
while read -r name; do
  mutants+=("$name")
  module=Spec expect=()
  if [ "$name" = budget-alloc-retries ]; then module=Total expect=(--expect $'no rule for the command\n  Budget_alloc '); fi
  cp "$here/AllocBudget/Inv.lean" "$here/AllocBudget/Impl.lean" "$here/AllocBudget/$module.lean" "$work/$name/AllocBudget/"
  python3 -B scripts/fixtures.py mutant "$name" --src "$work/$name" --fails "AllocBudget.$module" ${expect[@]+"${expect[@]}"}
  echo "alloc-budget mutant $name: rejected (AllocBudget.$module fails for it)"
done < "$work/mutants"
# Q02: the kills of the designated mutants (assurance/mutation-map.json, M01).
python3 -B scripts/mutation_kill_log.py --check "$here/check.sh" "$here/mutant.sh" "${mutants[@]}"
