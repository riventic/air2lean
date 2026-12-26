#!/usr/bin/env bash
# The generated states of slot pools (pools.zig; P09, docs/invariant-synthesis.md): the retained translation is the
# fresh one, and Inv.lean is what the generator writes for it: an invariant for the two pools of the family, whose
# slots differ in size and alignment and whose words count what was cut and what was not, and none, each with its
# reason in the record, for the four that are outside it. The two meet the allocator contract (Spec.lean), the
# program evaluates to the native results (Eval.lean), and mutated invariants and programs fail the proof
# (mutant.sh). Every Lean file is a module of the library AllocPools (tests/roadmap/lakefile.toml), built by Lake
# with what it imports (scripts/fixtures.py; run it under scripts/build-guard.py). Needs a built translator; runs
# no compiler. With AIR2LEAN_NATIVE_ZIG (a stock Zig 0.17.1), also builds and runs native.zig and compares it with
# expected.txt.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
here=tests/roadmap/alloc-pools
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-alloc-pools.XXXXXX")
trap 'rm -rf "$work"' EXIT
python3 -B scripts/fixture-exports.py check alloc-pools
"$translator" "$here/air/0.17.1/pools-linux" -o "$work/Gen.lean" --namespace AllocPools.Gen --prefix pools. \
  --allocator-model translated --model-registry tests/roadmap/interfaces/registry-alloc.json
cmp "$work/Gen.lean" "$here/AllocPools/Gen.lean"
AIR2LEAN_TRANSLATOR=$translator python3 -B scripts/invgen.py check --offline "$here/AllocPools/Inv.lean"
# The family of each state, and why the others have none.
python3 -B - "$here/AllocPools/Inv.lean" <<'EOF_PY'
import json, sys
record = json.loads(open(sys.argv[1]).readline().split(': ', 1)[1])
states = {s['state']: s for s in record['states']}
want = {'Cells': None, 'Lines': None,
        'Loose': 'the state is no slot pool',
        'Tails': 'the item `pools.Tail` has its links to the next item at [16], not one at 0',
        'Blocks': '`free` points to `pools.Link`, not to an item of `blocks` (`array`)',
        'Counted': 'the state has 2 fields that are a 64-bit word, not one'}
if states.keys() != want.keys():
    sys.exit(f'alloc-pools: the states are {sorted(states)}, not {sorted(want)}')
for name, why in want.items():
    state = states[name]
    if (state.get('family') != 'slots') if why is None else (why not in state.get('none', '')):
        sys.exit(f'alloc-pools: `{name}`: {state}, not {why or "the slot pool family"}')
EOF_PY
python3 -B scripts/fixtures.py build AllocPools
# Axioms of every theorem of the proof module, from the built environment: only the standard ones.
python3 -B scripts/fixtures.py audit AllocPools.Spec --declaration AllocPools.cells --declaration AllocPools.lines
bash "$here/mutant.sh"
if [ -n "${AIR2LEAN_NATIVE_ZIG:-}" ]; then
  "$AIR2LEAN_NATIVE_ZIG" build-exe ${AIR2LEAN_ROSETTA_LINK_FLAGS:-} -OReleaseSafe "$here/native.zig" \
    --cache-dir "$work/cache" --global-cache-dir "$work/cache" -femit-bin="$work/native"
  "$work/native" 2> "$work/native.txt"
  diff "$here/expected.txt" "$work/native.txt"
fi
echo "alloc-pools: ok"
