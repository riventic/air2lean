#!/usr/bin/env bash
# Negative checks of the generated slot pool invariants (P09): the generator is untrusted, so a wrong invariant and a
# wrong program must fail the proof. Each mutant is well-typed; the walks of the entries (AllocPools.Spec) fail.
#
# The invariant (AllocPools/Inv.lean):
#   pool-other-size       `Cells` hands out slots of 16 bytes, not 24
#   pool-other-reading    `Cells`' word counts the slots that were cut, not those that were not
#   pool-item-alignment   the slots of `Lines` have the alignment of the item, not the one of the slice
#   pool-list-forgotten   `Lines`' memory lacks the head of the free list
# The program (AllocPools/Gen.lean):
#   pool-left-kept        `Cells`' `take` does not count the slot that it cuts
#
# The mutants are built by Lake apart from the fixture (scripts/fixtures.py mutant); run from anywhere, under
# scripts/build-guard.py.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
here=tests/roadmap/alloc-pools
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-alloc-pools-mutant.XXXXXX")
trap 'rm -rf "$work"' EXIT
python3 - "$here/AllocPools" "$work" <<'EOF_PY'
import pathlib, shutil, sys
src, work = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2])
# mutant -> (file, definition, text in it, replacement)
edits = {
    "pool-other-size":
        ("Inv.lean", "abbrev Cells.inv ", "N 24 3", "N 16 3"),
    "pool-other-reading":
        ("Inv.lean", "def Cells.mem ", "w.toNat + c = m.toNat", "w.toNat = c"),
    "pool-item-alignment":
        ("Inv.lean", "abbrev Lines.inv ", "N 64 6", "N 64 3"),
    "pool-list-forgotten":
        ("Inv.lean", "def Lines.mem ", " ⋆ up (pts (ctx.add 24) 8 hd)", ""),
    "pool-left-kept":
        ("Gen.lean", "def Cells_take ", "              let _i66 ← Zig.store (α := BitVec 64) 8 i63 i65\n", ""),
}
for name, (file, head, before, after) in edits.items():
    out = work / name / "AllocPools"
    out.mkdir(parents=True)
    for module in ("Gen.lean", "Inv.lean", "Impl.lean", "Spec.lean"):
        shutil.copy(src / module, out)
    text = (src / file).read_text()
    assert text.count("\n" + head) == 1, f"{name}: {file} does not have one `{head}`"
    start = text.index("\n" + head)
    end = text.index("\n\n", start + 1)
    body = text[start:end]
    assert body.count(before) == 1, f"{name}: the mutated text is not once in `{head}`"
    (out / file).write_text(text[:start] + body.replace(before, after) + text[end:])
(work / "mutants").write_text("".join(f"{name}\n" for name in edits))
EOF_PY
mutants=()
while read -r name; do
  mutants+=("$name")
  python3 -B scripts/fixtures.py mutant "$name" --src "$work/$name" --fails AllocPools.Spec
  echo "alloc-pools mutant $name: rejected (AllocPools.Spec fails for it)"
done < "$work/mutants"
# Q02: the kills of the designated mutants (assurance/mutation-map.json, P09).
python3 -B scripts/mutation_kill_log.py --check "$here/check.sh" "$here/mutant.sh" "${mutants[@]}"
