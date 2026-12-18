#!/usr/bin/env bash
# Negative check (M03, designated mutant `budget-ignores-mappings`): a model whose allocation
# budget counts only heap blocks, not OS mappings (`Mem.liveAllocBytes` in ZigLean/Mem/Alloc.lean
# as before M03's OS-level cases), must fail the OS-level policy cases. Under
# `--allocator-model translated` every allocation is a mapping, so such a budget bounds each
# request but not the live total: `budget-held` gives `11111` instead of the native `11010`. The
# mutated model replaces the file in a check tree (scripts/check-tree.py); there the fixture's
# `AllocPolicy.Os` must fail to elaborate at its `#guard` of `budget-held`.
#
# Run by check.sh, under scripts/build-guard.py.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
here=tests/roadmap/allocation-policy
model=ZigLean/Mem/Alloc.lean
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-allocation-policy-mutant.XXXXXX")
trap 'rm -rf "$work"' EXIT
sed 's/^  | \.mapped lo => blk\.bytes\.size - lo$/  | .mapped _ => 0/' "$model" > "$work/Alloc.lean"
if cmp -s "$model" "$work/Alloc.lean"; then
  echo "allocation-policy mutant: $model has no line that counts a mapping's bytes" >&2
  exit 1
fi
# check.sh passes its stock Zig's version: runs that share a checkout need a tree each.
tree=$repo_root/.lake/check-tree/allocation-policy-budget${1:+-zig-$1}
python3 -B scripts/check-tree.py create "$tree" --replace "$model=$work/Alloc.lean"
if (cd "$tree" && python3 -B scripts/fixtures.py build AllocPolicy.Os) > "$work/build.log" 2>&1; then
  echo "allocation-policy mutant: a budget that ignores mappings survives AllocPolicy.Os" >&2
  exit 1
fi
if ! grep -q 'AllocPolicy/Os.lean' "$work/build.log" || ! grep -q 'did not evaluate to' "$work/build.log" ||
    ! grep -qF 'lineOf "budget-held"' "$work/build.log"; then
  cat "$work/build.log" >&2
  echo "allocation-policy mutant: the build failed, but not at AllocPolicy.Os's #guard" >&2
  exit 1
fi
echo "allocation-policy mutant: rejected (a budget that ignores mappings fails budget-held)"
# Q02: the kill of the designated mutant (assurance/mutation-map.json, M03).
python3 -B scripts/mutation_kill_log.py --check "$here/check.sh" "$here/mutant.sh" 'budget-ignores-mappings'
