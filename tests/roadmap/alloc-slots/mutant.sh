#!/usr/bin/env bash
# Negative checks: mutants of the program's slot pool (AllocSlots/Gen.lean, the retained translation of slots.zig)
# must not satisfy its specification. Each mutant is well-typed; the walk of its entries (AllocSlots.Spec) fails for
# it. M01.
#
#   slots-cut-not-advanced     `alloc` does not count the slot that it cuts: the next request gets the same one
#   slots-pop-keeps-head       `alloc` leaves the slot that it hands out on the free list
#   slots-size-off-by-one      a request one byte longer than a slot is admitted
#   slots-alignment-unchecked  a request at an alignment that the slots do not have is admitted
#   slots-free-no-link         `free` does not write the link: the freed slot leads to whatever the grant held
#   slots-free-lost            `free` does not put the slot on the list: it is never handed out again
#
# The mutants are built by Lake apart from the fixture (scripts/fixtures.py mutant); run from anywhere, under
# scripts/build-guard.py.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
here=tests/roadmap/alloc-slots
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-alloc-slots-mutant.XXXXXX")
trap 'rm -rf "$work"' EXIT
python3 - "$here/AllocSlots/Gen.lean" "$work" <<'EOF'
import pathlib, sys
text, work = open(sys.argv[1]).read(), pathlib.Path(sys.argv[2])
# mutant -> (function, text in it, replacement)
edits = {
    "slots-cut-not-advanced":
        ("Pool_alloc", "              let _i59 ← Zig.store (α := BitVec 64) 8 i56 i58\n", ""),
    "slots-pop-keeps-head":
        ("Pool_alloc", "            let _i28 ← Zig.store (α := Option (Zig.Ptr)) 8 i25 i27\n", ""),
    "slots-size-off-by-one":
        ("Pool_fits", "Zig.le false i2 (16 : BitVec 64)", "Zig.le false i2 (17 : BitVec 64)"),
    "slots-alignment-unchecked":
        ("Pool_fits", "Zig.le false i7 (8 : BitVec 64)", "true"),
    "slots-free-no-link":
        ("Pool_free", "        let _i36 ← Zig.store (α := Option (Zig.Ptr)) 8 i33 i35\n", ""),
    "slots-free-lost":
        ("Pool_free", "        let _i39 ← Zig.store (α := Option (Zig.Ptr)) 8 i37 i38\n", ""),
}
for name, (fn, before, after) in edits.items():
    start = text.index(f"\ndef {fn} ")
    end = text.index("\ndef ", start + 1)
    body = text[start:end]
    assert body.count(before) == 1, f"{name}: the mutated text is not once in {fn}"
    out = work / name / "AllocSlots" / "Gen.lean"
    out.parent.mkdir(parents=True)
    out.write_text(text[:start] + body.replace(before, after) + text[end:])
(work / "mutants").write_text("".join(f"{name}\n" for name in edits))
EOF
mutants=()
while read -r name; do
  mutants+=("$name")
  cp "$here/AllocSlots/Inv.lean" "$here/AllocSlots/Impl.lean" "$here/AllocSlots/Spec.lean" "$work/$name/AllocSlots/"
  python3 -B scripts/fixtures.py mutant "$name" --src "$work/$name" --fails AllocSlots.Spec
  echo "alloc-slots mutant $name: rejected (AllocSlots.Spec fails for it)"
done < "$work/mutants"
# Q02: the kills of the designated mutants (assurance/mutation-map.json, M01).
python3 -B scripts/mutation_kill_log.py --check "$here/check.sh" "$here/mutant.sh" "${mutants[@]}"
