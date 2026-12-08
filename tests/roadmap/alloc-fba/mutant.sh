#!/usr/bin/env bash
# Negative check: a FixedBufferAllocator whose `alloc` does not advance `end_index` (the store of
# the new end index is deleted from the translated code) must not satisfy the full-state
# `FAllocSpec`: the proof in AllocFba/Full.lean (`FBA.fallocSpec`), rechecked against the mutated
# translation, fails. Two allocations would grant the same bytes. The mutant is built by Lake apart
# from the fixture (scripts/fixtures.py mutant); run from anywhere, under scripts/build-guard.py.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
here=tests/roadmap/alloc-fba
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-alloc-fba-mutant.XXXXXX")
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/AllocFba"
python3 - "$here/AllocFba/Gen.lean" "$work/AllocFba/Gen.lean" <<'EOF'
import sys
src, dst = sys.argv[1], sys.argv[2]
text = open(src).read()
start = text.index("def heap_FixedBufferAllocator_alloc ")
store = "          Zig.store (α := BitVec 64) 8 i41 i30\n"
at = text.index(store, start)
assert at < text.index("\ndef ", start + 1), "the end_index store is not in alloc"
open(dst, "w").write(text[:at] + text[at + len(store):])
EOF
cp "$here/AllocFba/Impl.lean" "$here/AllocFba/Full.lean" "$work/AllocFba/"
# The proof fails in its own module (Gen and Impl build).
python3 -B scripts/fixtures.py mutant alloc-fba --src "$work" --fails AllocFba.Full
echo "alloc-fba mutant: rejected (the FAllocSpec proof fails for the non-advancing alloc)"
# Q02: the kill of the designated mutant (assurance/mutation-map.json, M01).
python3 -B scripts/mutation_kill_log.py --check "$here/check.sh" "$here/mutant.sh" 'fba-alloc-end-index-kept'
# The same mutation of the wasm32 translation (T02, the 4-byte `end_index` store): its
# evaluation no longer gives the native results (AllocFba/Wasm32/V0_17_1/Eval.lean's `#guard`s).
mkdir -p "$work/wasm32/AllocFba/Wasm32/V0_17_1"
python3 - "$here/AllocFba/Wasm32/V0_17_1/Gen.lean" "$work/wasm32/AllocFba/Wasm32/V0_17_1/Gen.lean" <<'EOF'
import sys
src, dst = sys.argv[1], sys.argv[2]
text = open(src).read()
start = text.index("def heap_FixedBufferAllocator_alloc ")
store = "          Zig.store (α := BitVec 32) 4 i41 i30\n"
at = text.index(store, start)
assert at < text.index("\ndef ", start + 1), "the end_index store is not in alloc"
open(dst, "w").write(text[:at] + text[at + len(store):])
EOF
cp "$here/AllocFba/Wasm32/V0_17_1/Eval.lean" "$work/wasm32/AllocFba/Wasm32/V0_17_1/"
python3 -B scripts/fixtures.py mutant alloc-fba-wasm32 --src "$work/wasm32" --fails AllocFba.Wasm32.V0_17_1.Eval
echo "alloc-fba wasm32 mutant: rejected (the evaluation differs from the native results)"
python3 -B scripts/mutation_kill_log.py --check "$here/check.sh" "$here/mutant.sh" 'fba-wasm32-alloc-end-index-kept'
