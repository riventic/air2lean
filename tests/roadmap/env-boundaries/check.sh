#!/usr/bin/env bash
# E03 environment boundary gate: documentation checks, the hand-written Env client, the ENV-03
# registry translation of real std I/O (Zig 0.15.2 and 0.16.0) and the proofs about it.
# Run under scripts/build-guard.py. Build first: lake build ZigLean air2lean ZigLean.Env.Linux
set -euo pipefail
repo=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo"
python3 -B scripts/lean-deps.py --build tests/roadmap/env-boundaries
here=tests/roadmap/env-boundaries
lean_cmd=(lake env lean)
if [ -n "${AIR2LEAN_LEAN:-}" ]; then lean_cmd=("$AIR2LEAN_LEAN"); fi
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-env-boundaries.XXXXXX")
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work:$repo/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"

python3 -B "$here/test_env_boundaries.py"
python3 -B scripts/fixture-exports.py check env-boundaries
"${lean_cmd[@]}" "$here/WriteAll.lean"
# OSK-01's clock reads are an instance of ENV-02's clock operation.
"${lean_cmd[@]}" "$here/OsClock.lean"
"$here/translate.sh" "$work"
# Every translated closure elaborates, with its ENV-03 bindings' evidence (x86_64- and
# aarch64-linux; std I/O and writev/readv).
for gen in "$work"/Env*/Gen.lean; do
  ns=$(basename "$(dirname "$gen")")
  "${lean_cmd[@]}" -R "$work" -o "$work/$ns/Gen.olean" "$gen"
done
# The lemmas shared by the proofs of every version.
"${lean_cmd[@]}" -R "$here" -o "$work/EnvStdIo.olean" "$here/EnvStdIo.lean"
# `posix.read`/`Io.Threaded.closeFd`: the 0.17.1 proofs are written, the 0.16.0 ones are them
# with that version's names.
python3 -B scripts/fixtures.py instance "$here/ReadClose/EnvStd17.lean" --subst EnvStd17=EnvStd16 \
  --rename os_linux_errno__anon_e364564323c2=os_linux_errno
# The `Io.Writer` client for every writer of the drain/flush contract: the same way.
python3 -B scripts/fixtures.py instance "$here/Writer/EnvWriter17.lean" --subst EnvWriter17=EnvWriter16
# Compiled and audited (axioms, sorry, kernel replay), not only elaborated: they are indexed (F2).
for proofs in StdIo ReadClose/EnvStd17 ReadClose/EnvStd16 Writer/EnvWriter17 Writer/EnvWriter16; do
  python3 -B scripts/theorem_universe.py gate "$here/$proofs.lean" --root "$here" \
    --lean-path "$work" --output-dir "$work/universe/$proofs"
done
# Mutants (mutations.py): contract-violating instances of the scripted client and changed
# translations of std I/O; WriteAll.lean and StdIo.lean fail in the theorems of the changed fact.
python3 -B "$here/mutations.py" --self-test
python3 -B "$here/mutations.py" run "$work"
echo "env-boundaries passed: contract client, ENV-03 bindings, translated std I/O and its proofs"
