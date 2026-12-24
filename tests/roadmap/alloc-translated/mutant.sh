#!/usr/bin/env bash
# Negative checks: mutants of the translated PageAllocator's `realloc`
# (AllocTranslated/PageLinux.lean) must not satisfy the full-state specification: PageSpec.lean,
# rechecked against each mutated translation, fails. Each mutant runs without an error of its own,
# so the specification is what rejects it:
#
#   page-shrink-tail-kept-mapped   a shrink of the page count does not unmap the cut pages (the
#                                  tail `munmap` is deleted). The token that holds the mapping's
#                                  extent authority (`PageTok.ptok`) rejects it: the shrunk grant's
#                                  token needs the mapping's extent at the new page end, which
#                                  only the tail `munmap` gives (`resize_spec`).
#   page-remap-failure-unmaps-old  a `mremap` that fails unmaps the old mapping before `realloc`
#                                  returns `null`: `remapPost`'s failure case keeps the grant
#                                  (`remap_spec`).
#   page-remap-keeps-old-length    `mremap` is asked for the old page count: the returned block
#                                  does not have the new length (`remap_spec`).
#
# The mutants are built by Lake apart from the fixture (scripts/fixtures.py mutant); run from
# anywhere, under scripts/build-guard.py.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
here=tests/roadmap/alloc-translated
mutants=(page-shrink-tail-kept-mapped page-remap-failure-unmaps-old page-remap-keeps-old-length)
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-alloc-translated-mutant.XXXXXX")
trap 'rm -rf "$work"' EXIT
python3 - "$here/AllocTranslated/PageLinux.lean" "$work" "${mutants[@]}" <<'EOF'
import pathlib, sys
src, work, names = sys.argv[1], pathlib.Path(sys.argv[2]), sys.argv[3:]
text = open(src).read()
start = text.index("def heap_PageAllocator_realloc ")
end = text.index("\ndef ", start + 1)
body = text[start:end]
failed = ("                    let _i55 ← Zig.callR (Zig.unwrapErr i50)\n"
          "                    pure (.ret none)")
unmap_old = "                    let _ ← Zig.callM (Zig.Os.munmap Zig.Os.Target.linux ⟨i47, i32⟩)\n"
edits = {
    "page-shrink-tail-kept-mapped":
        ("                    let _i90 ← Zig.callM (Zig.Os.munmap Zig.Os.Target.linux i89)\n", ""),
    "page-remap-failure-unmaps-old":
        (failed, failed.replace("                    pure", unmap_old + "                    pure")),
    "page-remap-keeps-old-length":
        ("(Zig.Os.mremap Zig.Os.Target.linux i48 i32 i29 ", "(Zig.Os.mremap Zig.Os.Target.linux i48 i32 i32 "),
}
assert sorted(edits) == sorted(names), "the mutants of this script and its edits differ"
for name, (before, after) in edits.items():
    assert body.count(before) == 1, f"{name}: the mutated text is not once in realloc"
    out = work / name / "AllocTranslated" / "PageLinux.lean"
    out.parent.mkdir(parents=True)
    out.write_text(text[:start] + body.replace(before, after) + text[end:])
EOF
for name in "${mutants[@]}"; do
  cp "$here/PageTok.lean" "$here/PageAlign.lean" "$here/PageSpec.lean" "$work/$name/"
  # The proof fails in PageSpec itself (the mutated translation, PageTok and PageAlign build).
  python3 -B scripts/fixtures.py mutant alloc-translated --src "$work/$name" --fails PageSpec
  echo "alloc-translated mutant $name: rejected (PageSpec fails for it)"
done
# Q02: the kills of the designated mutants (assurance/mutation-map.json, M01 and M02).
python3 -B scripts/mutation_kill_log.py --check "$here/check.sh" "$here/mutant.sh" "${mutants[@]}"
