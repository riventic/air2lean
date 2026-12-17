#!/usr/bin/env bash
# Designated mutants of an enum's tag tree (`Zig.TagTree`, docs/generated-code.md §Enums and
# unions; M04), run by check.sh after BigEnum.lean holds against the fresh translations:
#   enum_mutants.sh WORK LEAN_CMD...
#     `tag-tree-node-misplaced` moves the sparse enum's node of the smallest tag to the place of
#     its largest (a wrong split: the tree still names each value by its own tag, `tagged`, but
#     is no longer ordered, so a lookup of either tag goes the wrong way);
#     `tag-tree-item-dropped` leaves the full `u8` enum's tag 0 out of its tree (a split bound
#     off by one: `v0` has no tag). Each mutated translation still elaborates; each is killed only
#     by BigEnum.lean failing against it.
set -euo pipefail
work=$1
shift
mutate() {  # NAME NS PYTHON-REWRITE
  local mutant=$1 ns=$2 rewrite=$3 dir=$work/enum-mutant-$1
  mkdir -p "$dir/$ns"
  python3 -B -c "$rewrite" "$work/$ns/Gen.lean" "$dir/$ns/Gen.lean"
  "${lean_cmd[@]}" -R "$dir" -o "$dir/$ns/Gen.olean" "$dir/$ns/Gen.lean"
  local status=0
  LEAN_PATH="$dir:$LEAN_PATH" "${lean_cmd[@]}" -R tests/roadmap/emit-large \
    tests/roadmap/emit-large/BigEnum.lean >"$dir/lean.log" 2>&1 || status=$?
  if [ "$status" -eq 0 ] || ! grep -q 'BigEnum.lean:[0-9]*:[0-9]*: error' "$dir/lean.log"; then
    cat "$dir/lean.log" >&2
    echo "emit-large: mutant $mutant was not killed by BigEnum.lean (status $status)" >&2
    exit 1
  fi
  python3 -B scripts/mutation_kill_log.py --check tests/roadmap/emit-large/check.sh \
    tests/roadmap/emit-large/enum_mutants.sh "$mutant"
}
lean_cmd=("$@")
mutate tag-tree-node-misplaced BigEnumSparse '
import re, sys
text = open(sys.argv[1]).read()
leaves = list(re.finditer(r"\(\.node \.nil (\d+) (\.v\d+) \.nil\)", text))
lo = min(leaves, key=lambda m: int(m.group(1)))
hi = max(leaves, key=lambda m: int(m.group(1)))
assert lo.start() < hi.start()
text = text[:lo.start()] + hi.group(0) + text[lo.end():hi.start()] + lo.group(0) + text[hi.end():]
open(sys.argv[2], "w").write(text)
'
mutate tag-tree-item-dropped BigEnumDense256 '
import sys
text = open(sys.argv[1]).read()
assert text.count("(.node .nil 0 .v0 .nil)") == 1
open(sys.argv[2], "w").write(text.replace("(.node .nil 0 .v0 .nil)", ".nil"))
'
