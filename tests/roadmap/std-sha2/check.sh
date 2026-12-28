#!/usr/bin/env bash
# std's software SHA-2 against FIPS 180-4 (A02): the exports of sha2.zig for every Zig version, the retained
# 0.17.1 translation and the loop invariants generated from it, the proofs that `round` of SHA-256 and SHA-512 is
# the compression function of ZigLean/Sha2.lean and that `update` and `final`, and std's `hash`, write the digest of a message of any length, the same proof
# text over the 0.16.0 translation, and mutants that fail the proofs. The
# translations of 0.15.2 and 0.14.1, whose `round` has no theorem yet, give the published digests (Runner.lean).
# Every proof is a module of the fixture's library (tests/roadmap/lakefile.toml, scripts/fixtures.py; run
# under scripts/build-guard.py). Needs a built translator; runs no compiler. `native.sh` has the native rows.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
dir=tests/roadmap/std-sha2
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-std-sha2.XXXXXX")
trap 'rm -rf "$work"' EXIT
python3 -B scripts/fixture-exports.py check std-sha2
for version in 0.17.1 0.16.0 0.15.2 0.14.1; do
  mkdir -p "$work/$version/StdSha2"
  "$translator" "$dir/air/linux/$version" -o "$work/$version/StdSha2/Gen.lean" --namespace StdSha2 \
    --prefix sha2. --profile abi64-le-v1
done
cmp "$work/0.17.1/StdSha2/Gen.lean" "$dir/StdSha2/Gen.lean"
# The generated invariants: of the loops that write an array, and of the ones that fold the blocks by `round`.
AIR2LEAN_TRANSLATOR=$translator python3 -B scripts/invgen.py check --offline "$dir"/StdSha2/{Inv,CallsInv,BlocksInv}.lean
python3 -B scripts/fixtures.py build StdSha2
python3 -B scripts/fixtures.py audit StdSha2.Rules StdSha2.Proofs StdSha2.Stream StdSha2.Hash --declaration StdSha2.round256_spec \
  --declaration StdSha2.round512_spec --declaration StdSha2.hash256_spec --declaration StdSha2.hash512_spec
# The same files over 0.16.0, with the invariants generated from its translation.
cp "$dir"/StdSha2/{Calls,Rules,Proofs,Blocks,Stream,Hash}.lean "$work/0.16.0/StdSha2/"
for inv in Inv CallsInv BlocksInv; do
  AIR2LEAN_TRANSLATOR=$translator python3 -B scripts/invgen.py retranslate "$dir/StdSha2/$inv.lean" "$dir/air/linux/0.16.0" \
    "$work/0.16.0"
done
python3 -B scripts/fixtures.py workspace std-sha2-0-16-0 --src "$work/0.16.0"
python3 -B scripts/fixtures.py axioms --workspace std-sha2-0-16-0 StdSha2.Proofs StdSha2.Stream StdSha2.Hash
# 0.15.2 and 0.14.1: the published digests.
for version in 0.15.2 0.14.1; do
  python3 -B scripts/fixtures.py workspace "std-sha2-${version//./-}" --src "$work/$version"
  LEAN_PATH="$repo_root/tests/roadmap/.lake/workspaces/std-sha2-${version//./-}/.lake/build/lib/lean" \
    lake env lean --run "$dir/Runner.lean" --published
done
python3 -B "$dir/mutations.py" --self-test
python3 -B "$dir/mutations.py" run "$work/mutants"
echo "std-sha2: round is the compression function; update, final and hash write the digest"
