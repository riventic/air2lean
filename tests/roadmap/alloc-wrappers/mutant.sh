#!/usr/bin/env bash
# Negative checks of the generated wrapper invariants (P09): the generator is untrusted, so a wrong invariant and a
# wrong program must fail the proof. Each mutant is well-typed; the walks of the entries (AllocWrappers.Spec) fail.
#
# The invariant (AllocWrappers/Inv.lean):
#   wrapper-limit-other-word    `Quota`'s limit is its word `seed`
#   wrapper-count-other-word    `Quota`'s count and its word `cap` change places
#   wrapper-invented-limit      `Counter`, which has no limit, is said to keep one
#   wrapper-word-forgotten      `Forward`'s memory lacks the word `largest`
# The program (AllocWrappers/Gen.lean):
#   wrapper-give-keeps-count    `Quota`'s `give` does not count the bytes off
#   wrapper-counter-unchecked   `Counter`'s `alloc` does not refuse what its count cannot hold
#   wrapper-forward-writes      `Forward`'s `free` changes the word `largest`
#
# The mutants are built by Lake apart from the fixture (scripts/fixtures.py mutant); run from anywhere, under
# scripts/build-guard.py.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
here=tests/roadmap/alloc-wrappers
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-alloc-wrappers-mutant.XXXXXX")
trap 'rm -rf "$work"' EXIT
python3 - "$here/AllocWrappers" "$work" <<'EOF_PY'
import pathlib, shutil, sys
src, work = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2])
# mutant -> (file, definition, text in it, replacement)
edits = {
    "wrapper-limit-other-word":
        ("Inv.lean", "abbrev Quota.inv ", "w24.toNat", "w32.toNat"),
    "wrapper-count-other-word":
        ("Inv.lean", "def Quota.mem ", "up (pts ctx 8 u) ⋆ up (pts (ctx.add 8) 8 (⟨CI.cctx, CI.vtp⟩ : mem_Allocator)) ⋆ "
         "up (pts (ctx.add 24) 8 w24)", "up (pts ctx 8 w24) ⋆ up (pts (ctx.add 8) 8 (⟨CI.cctx, CI.vtp⟩ : mem_Allocator)) ⋆ "
         "up (pts (ctx.add 24) 8 u)"),
    "wrapper-invented-limit":
        ("Inv.lean", "abbrev Counter.inv ", "(2 ^ 64 - 1)", "w24.toNat"),
    "wrapper-word-forgotten":
        ("Inv.lean", "def Forward.mem ", "up (pts ctx 8 w0) ⋆ ", ""),
    "wrapper-give-keeps-count":
        ("Gen.lean", "def Quota_give ", "      let _i17 ← Zig.store (α := BitVec 64) 8 i13 i16\n", ""),
    "wrapper-counter-unchecked":
        ("Gen.lean", "def Counter_alloc ", "let i19 ← pure (Zig.gt false i17 i18)", "let i19 ← pure false"),
    "wrapper-forward-writes":
        ("Gen.lean", "def Forward_free ", "      let i14 ← Zig.load (mem_Allocator) 8 i13\n",
         "      let i14 ← Zig.load (mem_Allocator) 8 i13\n      let _ ← Zig.store (α := BitVec 64) 8 i12 (0 : BitVec 64)\n"),
}
for name, (file, head, before, after) in edits.items():
    out = work / name / "AllocWrappers"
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
  python3 -B scripts/fixtures.py mutant "$name" --src "$work/$name" --fails AllocWrappers.Spec
  echo "alloc-wrappers mutant $name: rejected (AllocWrappers.Spec fails for it)"
done < "$work/mutants"
# Q02: the kills of the designated mutants (assurance/mutation-map.json, P09).
python3 -B scripts/mutation_kill_log.py --check "$here/check.sh" "$here/mutant.sh" "${mutants[@]}"
