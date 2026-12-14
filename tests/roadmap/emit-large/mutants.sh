#!/usr/bin/env bash
# Designated mutants of the recursive-group bound and its prefix parts (docs/generated-code.md
# §Split bodies, Q02), run by check.sh:
#   mutants.sh TRANSLATOR AIR_DIR WORK LEAN_CMD...
#     `recursive-group-bound-ignored` translates clique.zig's AIR with group bounds beyond any
#     group (--split-group-weight and --split-group-members 2^32), the emitter without
#     `DeclGroup.overLimit`: no group is lowered again into `prefix` parts, each ring member is
#     split per definition only, and its `mutual` block must then exceed Lean's default
#     heartbeats. Killed only by that timeout; any other failure, or success, fails the check.
#   mutants.sh --prefix-order SPLIT_ROOT WORK LEAN_CMD...
#     `prefix-resume-order` takes the split translation of tally.zig (SPLIT_ROOT/Tally/Gen.lean)
#     and swaps the two values its `prefix` part returns in its `res<id>` constructor, a
#     `lowerPrefix` whose returned values and the rest's pattern disagree on their order (both are
#     `BitVec 32`, so the module still elaborates). Killed only by TallySpec.lean failing against it.
set -euo pipefail
if [ "${1:-}" = --prefix-order ]; then
  split=$2 work=$3
  shift 3
  mutant='prefix-resume-order'
  mkdir -p "$work/prefix-mutant/Tally"
  python3 -B - "$split/Tally/Gen.lean" "$work/prefix-mutant/Tally/Gen.lean" <<'EOF'
import re, sys
text = open(sys.argv[1]).read()
mutated, n = re.subn(r"pure \(\.(res\d+) ([^\s()]+) ([^\s()]+)\)", r"pure (.\1 \3 \2)", text)
assert n >= 1, 'no prefix part returns two values'
open(sys.argv[2], 'w').write(mutated)
EOF
  "$@" -R "$work/prefix-mutant" -o "$work/prefix-mutant/Tally/Gen.olean" "$work/prefix-mutant/Tally/Gen.lean"
  status=0
  LEAN_PATH="$work/prefix-mutant:$LEAN_PATH" "$@" -R tests/roadmap/emit-large \
    tests/roadmap/emit-large/TallySpec.lean >"$work/prefix-mutant/lean.log" 2>&1 || status=$?
  if [ "$status" -eq 0 ] || ! grep -q 'TallySpec.lean:[0-9]*:[0-9]*: error' "$work/prefix-mutant/lean.log"; then
    cat "$work/prefix-mutant/lean.log" >&2
    echo "emit-large: mutant $mutant was not killed by TallySpec.lean (status $status)" >&2
    exit 1
  fi
  python3 -B scripts/mutation_kill_log.py --check tests/roadmap/emit-large/check.sh \
    tests/roadmap/emit-large/mutants.sh "$mutant"
  exit 0
fi
translator=$1 air=$2 work=$3
shift 3
mutant='recursive-group-bound-ignored'
mkdir "$work/CliqueMutant"
"$translator" "$air" -o "$work/CliqueMutant/Gen.lean" --namespace CliqueMutant --prefix clique. \
  --split-group-weight 4294967296 --split-group-members 4294967296
status=0
"$@" -R "$work" "$work/CliqueMutant/Gen.lean" >"$work/CliqueMutant/lean.log" 2>&1 || status=$?
if [ "$status" -eq 0 ] || ! grep -q '(deterministic) timeout at `«LCNF simp»`' "$work/CliqueMutant/lean.log"; then
  cat "$work/CliqueMutant/lean.log" >&2
  echo "emit-large: mutant $mutant was not killed by Lean's heartbeat limit (status $status)" >&2
  exit 1
fi
python3 -B scripts/mutation_kill_log.py --check tests/roadmap/emit-large/check.sh \
  tests/roadmap/emit-large/mutants.sh "$mutant"
