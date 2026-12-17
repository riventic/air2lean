#!/usr/bin/env bash
# Designated mutants of an enum's tag tree (`Zig.TagTree`, docs/generated-code.md §Enums and
# unions; M04), run by check.sh after BigEnum.lean holds against the fresh translations:
#   enum_mutants.sh WORK LEAN_CMD...
#     `tag-tree-node-misplaced` swaps two leaves of the sparse enum's tree, the one of the smallest
#     tag and the one of the largest leaf tag (a wrong split: each node still names its value by
#     its own tag, `tagged`, but the tree is no longer ordered, so the lookup of tag 0 goes the
#     wrong way);
#     `tag-tree-item-dropped` leaves the full `u8` enum's tag 0 out of its tree (a split bound
#     off by one: `v0` has no tag). Each mutated translation still elaborates; each is killed only
#     by an error in the proof of the theorem it breaks (`sparse_of_tag`, `dense256_of_tag`).
set -euo pipefail
work=$1
shift
mutate() {  # NAME NS THEOREM PYTHON-REWRITE
  local mutant=$1 ns=$2 thm=$3 rewrite=$4 dir=$work/enum-mutant-$1
  local file=tests/roadmap/emit-large/BigEnum.lean
  mkdir -p "$dir/$ns"
  python3 -B -c "$rewrite" "$work/$ns/Gen.lean" "$dir/$ns/Gen.lean"
  "${lean_cmd[@]}" -R "$dir" -o "$dir/$ns/Gen.olean" "$dir/$ns/Gen.lean"
  local status=0
  LEAN_PATH="$dir:$LEAN_PATH" "${lean_cmd[@]}" -R tests/roadmap/emit-large "$file" \
    >"$dir/lean.log" 2>&1 || status=$?
  # The theorem's proof: from its `theorem` line to the next blank line.
  local first last
  first=$(grep -n "^theorem $thm " "$file" | cut -d: -f1)
  last=$(awk -v s="$first" 'NR > s && /^$/ { print NR; exit }' "$file")
  if [ "$status" -eq 0 ] || ! grep -oE 'BigEnum\.lean:[0-9]+:[0-9]+: error' "$dir/lean.log" \
      | cut -d: -f2 | awk -v a="$first" -v b="$last" '$1 >= a && $1 < b { f = 1 } END { exit !f }'
  then
    cat "$dir/lean.log" >&2
    echo "emit-large: mutant $mutant was not killed by $thm (status $status)" >&2
    exit 1
  fi
  python3 -B scripts/mutation_kill_log.py --check tests/roadmap/emit-large/check.sh \
    tests/roadmap/emit-large/enum_mutants.sh "$mutant"
}
lean_cmd=("$@")
mutate 'tag-tree-node-misplaced' BigEnumSparse sparse_of_tag '
import re, sys
text = open(sys.argv[1]).read()
leaves = list(re.finditer(r"\(\.node \.nil (\d+) (\.v\d+) \.nil\)", text))
lo = min(leaves, key=lambda m: int(m.group(1)))
hi = max(leaves, key=lambda m: int(m.group(1)))
assert int(lo.group(1)) == 0 and lo.start() < hi.start()
text = text[:lo.start()] + hi.group(0) + text[lo.end():hi.start()] + lo.group(0) + text[hi.end():]
open(sys.argv[2], "w").write(text)
'
mutate 'tag-tree-item-dropped' BigEnumDense256 dense256_of_tag '
import sys
text = open(sys.argv[1]).read()
assert text.count("(.node .nil 0 .v0 .nil)") == 1
open(sys.argv[2], "w").write(text.replace("(.node .nil 0 .v0 .nil)", ".nil"))
'
