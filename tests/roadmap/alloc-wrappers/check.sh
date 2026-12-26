#!/usr/bin/env bash
# The generated state of allocators that wrap one child (wrappers.zig; P09, docs/invariant-synthesis.md): the
# retained translation is the fresh one, and Inv.lean is what the generator writes for it: an invariant for the
# counting wrapper with a limit, for the one without and for the one that only forwards, and for `Peak`, just
# outside the family, none with the reason in the record. The three meet the allocator contract over every child
# and on top of each other (Spec.lean), the program evaluates to the native results (Eval.lean), and mutated
# invariants and programs fail the proof (mutant.sh). Every Lean file is a module of the library AllocWrappers
# (tests/roadmap/lakefile.toml), built by Lake with what it imports (scripts/fixtures.py; run it under
# scripts/build-guard.py). Needs a built translator; runs no compiler. With AIR2LEAN_NATIVE_ZIG (a stock Zig
# 0.17.1), also builds and runs native.zig and compares it with expected.txt.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
here=tests/roadmap/alloc-wrappers
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-alloc-wrappers.XXXXXX")
trap 'rm -rf "$work"' EXIT
python3 -B scripts/fixture-exports.py check alloc-wrappers
"$translator" "$here/air/0.17.1/wrappers-linux" -o "$work/Gen.lean" --namespace AllocWrappers.Gen --prefix wrappers. \
  --allocator-model translated --model-registry tests/roadmap/interfaces/registry-alloc.json
cmp "$work/Gen.lean" "$here/AllocWrappers/Gen.lean"
AIR2LEAN_TRANSLATOR=$translator python3 -B scripts/invgen.py check --offline "$here/AllocWrappers/Inv.lean"
# The family of each state, and the one that has none.
python3 -B - "$here/AllocWrappers/Inv.lean" <<'EOF_PY'
import json, sys
record = json.loads(open(sys.argv[1]).readline().split(': ', 1)[1])
got = {s['state']: s.get('family') for s in record['states']}
# (a state whose struct is not found has its creator's name)
want = {'Counter': 'wrapper', 'Forward': 'wrapper', 'Quota': 'wrapper', 'Peak': None, 'Twin_allocator': None,
        'heap_FixedBufferAllocator': 'bump'}
if got != want:
    sys.exit(f'alloc-wrappers: the families are {got}, not {want}')
why, = (s['none'] for s in record['states'] if s['state'] == 'Twin_allocator')
if 'it is 2 translated structures, not one' not in why:
    sys.exit(f'alloc-wrappers: `Twin` has no state for another reason: {why}')
EOF_PY
# The lookup of a header's struct by the names of its fields, renamed ones among them.
lake env lean "$here/Headers.lean"
python3 -B scripts/fixtures.py build AllocWrappers
# Axioms of every theorem of the proof module, from the built environment: only the standard ones.
python3 -B scripts/fixtures.py audit AllocWrappers.Spec --declaration AllocWrappers.quota \
  --declaration AllocWrappers.counter --declaration AllocWrappers.forward --declaration AllocWrappers.stack
bash "$here/mutant.sh"
if [ -n "${AIR2LEAN_NATIVE_ZIG:-}" ]; then
  "$AIR2LEAN_NATIVE_ZIG" build-exe ${AIR2LEAN_ROSETTA_LINK_FLAGS:-} -OReleaseSafe "$here/native.zig" \
    --cache-dir "$work/cache" --global-cache-dir "$work/cache" -femit-bin="$work/native"
  "$work/native" 2> "$work/native.txt"
  diff "$here/expected.txt" "$work/native.txt"
fi
echo "alloc-wrappers: ok"
