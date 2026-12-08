#!/usr/bin/env bash
# Negative checks: mutants of the translated FixedBufferAllocator (AllocFba/Gen.lean, the retained
# Zig 0.17.1 translation) must not satisfy the full-state specification. Each mutant is well-typed
# and runs without an error of its own, so the specification is what rejects it: the proof module
# named after it, rechecked against the mutated translation, fails.
#
#   fba-alloc-end-index-kept            `alloc` does not advance `end_index` (its store is deleted):
#                                       two allocations would grant the same bytes (AllocFba.Full,
#                                       `FBA.fallocSpec`'s `alloc`). M01.
#   fba-resize-failure-moves-end-index  a `resize` that fails (the growth does not fit the buffer)
#                                       still stores the grown end index: a failed resize changes
#                                       the capacity (AllocFba.Full, `resize`'s failure case keeps
#                                       the allocator's state and the grant). M02.
#   fba-resize-grow-keeps-end-index     a `resize` that grows the last allocation in place returns
#                                       `true` without storing the new end index: the grown bytes
#                                       stay free for the next allocation (AllocFba.Full,
#                                       `resize`'s success case). M02.
#   fba-remap-failure-returns-pointer   `remap` returns the old pointer when its `resize` fails: a
#                                       "moved" grant of the old length (AllocFba.Full, `remap`'s
#                                       success case needs `n` bytes). M02.
#   fba-realloc-moved-keeps-old         `Allocator.reallocAdvanced` copies to the new grant but does
#                                       not free the old one: the old block stays live and the
#                                       second fee does not come back (AllocFba.Wrappers,
#                                       `reallocAdvanced_spec`, `realloc_spec`). M02.
#
# The mutants are built by Lake apart from the fixture (scripts/fixtures.py mutant); run from
# anywhere, under scripts/build-guard.py.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
here=tests/roadmap/alloc-fba
mutants=(fba-alloc-end-index-kept fba-resize-failure-moves-end-index fba-resize-grow-keeps-end-index
  fba-remap-failure-returns-pointer fba-realloc-moved-keeps-old)
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-alloc-fba-mutant.XXXXXX")
trap 'rm -rf "$work"' EXIT
python3 - "$here/AllocFba/Gen.lean" "$work" "${mutants[@]}" <<'EOF'
import pathlib, sys
src, work, names = sys.argv[1], pathlib.Path(sys.argv[2]), sys.argv[3:]
text = open(src).read()
fail = ("            if i55 then (do\n"
        "              pure (.ret false))\n")
# mutant -> (function, text in it, replacement)
edits = {
    "fba-alloc-end-index-kept":
        ("heap_FixedBufferAllocator_alloc", "          Zig.store (α := BitVec 64) 8 i41 i30\n", ""),
    "fba-resize-failure-moves-end-index":
        ("heap_FixedBufferAllocator_resize", fail,
         fail.replace("              pure", "              Zig.store (α := BitVec 64) 8 i47 i49\n              pure")),
    "fba-resize-grow-keeps-end-index":
        ("heap_FixedBufferAllocator_resize", "            Zig.store (α := BitVec 64) 8 i59 i61\n", ""),
    "fba-remap-failure-returns-pointer":
        ("heap_FixedBufferAllocator_remap", "pure (.br8 none)", "pure (.br8 (some ((← get).local5).ptr))"),
    "fba-realloc-moved-keeps-old":
        ("mem_Allocator_reallocAdvanced__anon_0df1ef68623e",
         "Zig.callM (heap_FixedBufferAllocator_free i124 i34 i119 p3)", "pure ()"),
}
assert sorted(edits) == sorted(names), "the mutants of this script and its edits differ"
for name, (fn, before, after) in edits.items():
    start = text.index(f"def {fn} ")
    end = text.index("\ndef ", start + 1)
    body = text[start:end]
    assert body.count(before) == 1, f"{name}: the mutated text is not once in {fn}"
    out = work / name / "AllocFba" / "Gen.lean"
    out.parent.mkdir(parents=True)
    out.write_text(text[:start] + body.replace(before, after) + text[end:])
EOF
for name in "${mutants[@]}"; do
  cp "$here/AllocFba/Impl.lean" "$here/AllocFba/Full.lean" "$work/$name/AllocFba/"
  # The proof fails in its own module (the mutated translation and the modules it imports build).
  case $name in
    fba-realloc-moved-keeps-old)
      cp "$here/AllocFba/Wrappers.lean" "$work/$name/AllocFba/"
      fails=AllocFba.Wrappers ;;
    *) fails=AllocFba.Full ;;
  esac
  python3 -B scripts/fixtures.py mutant "$name" --src "$work/$name" --fails "$fails"
  echo "alloc-fba mutant $name: rejected ($fails fails for it)"
done
# Q02: the kills of the designated mutants (assurance/mutation-map.json, M01 and M02).
python3 -B scripts/mutation_kill_log.py --check "$here/check.sh" "$here/mutant.sh" "${mutants[@]}"
