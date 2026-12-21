#!/usr/bin/env bash
# Two nested mutexes with a lock order (engine ledger #two-lock-product).
#
#   check.sh   translate each retained export (0.17.1, 0.16.0 and the three mutants of
#              mutants/*.zig, exports.json), compare with TwoLocks/**/Gen.lean, check that the
#              0.16.0 proofs are the 0.17.1 ones with the version renamed, build the library
#              TwoLocks (tests/roadmap/lakefile.toml: the client for every `MutexImpl`, its
#              instances, the wrong clients' negatives, and each mutant's failing schedule), audit
#              its axioms, and require that the proofs reject each mutant's translation.
#
# Needs a built translator; Lake builds the library with what it imports (scripts/fixtures.py; run
# it under scripts/build-guard.py). No compiler: `scripts/fixture-exports.py export two-locks`
# makes the exports.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
dir=tests/roadmap/two-locks
[ "$#" -eq 0 ] || { echo 'usage: check.sh' >&2; exit 2; }
python3 -B scripts/fixture-exports.py check two-locks
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-two-locks.XXXXXX")
trap 'rm -rf "$work"' EXIT

# `retained AIR NAMESPACE PREFIX GEN`: the retained translation is the fresh one, byte for byte.
retained() {
  "$translator" "$dir/$1" -o "$work/Gen.lean" --namespace "$2" --prefix "$3."
  cmp "$work/Gen.lean" "$dir/$4"
}
retained air/0.17.1 TwoLocks.V0_17_1 two_locks TwoLocks/V0_17_1/Gen.lean
retained air/0.16.0 TwoLocks.V0_16_0 two_locks TwoLocks/V0_16_0/Gen.lean
python3 -B scripts/fixtures.py instance "$dir/TwoLocks/V0_17_1/Proofs.lean" --subst V0_17_1=V0_16_0

# The mutants: source and module.
mutants=(wrong_release:WrongRelease other_resource:OtherResource lock_order:LockOrder)
audited=()
for entry in "${mutants[@]}"; do
  IFS=: read -r name module <<<"$entry"
  # The clean source with two changed lines, so a change of two_locks.zig reaches the mutant.
  changed=$(diff "$dir/two_locks.zig" "$dir/mutants/$name.zig" | grep -c '^[<>]' || true)
  [ "$changed" -eq 2 ] ||
    { echo "mutants/$name.zig differs from two_locks.zig in $changed lines, expected 2" >&2; exit 1; }
  retained "mutants/air/$name" "TwoLocks.Mutant.$module" "$name" "TwoLocks/Mutant/$module/Gen.lean"
  audited+=(--declaration "TwoLocks.Mutant.$module.fails")
done
python3 -B scripts/fixtures.py build TwoLocks
python3 -B scripts/fixtures.py audit --library TwoLocks "${audited[@]}" \
  --declaration Zig.TwoLocksClient.TwoLockCode.run_spec \
  --declaration Zig.TwoLocksClient.TwoLockCode.run_safe \
  --declaration Zig.TwoLocksClient.not_holdsA --declaration Zig.TwoLocksClient.not_holdsB \
  --declaration TwoLocks.V0_17_1.twoLocks_completes --declaration TwoLocks.V0_16_0.twoLocks_completes

# The proofs over a mutant's translation in place of the clean one fail in the proof module, while
# everything it imports builds.
for entry in "${mutants[@]}"; do
  IFS=: read -r name module <<<"$entry"
  tree="$work/mutants/$name/TwoLocks"
  mkdir -p "$tree/V0_17_1"
  cp "$dir/TwoLocks/Protocol.lean" "$dir/TwoLocks/Ops.lean" "$dir/TwoLocks/Code.lean" "$tree/"
  cp "$dir/TwoLocks/V0_17_1/Proofs.lean" "$tree/V0_17_1/"
  "$translator" "$dir/mutants/air/$name" -o "$tree/V0_17_1/Gen.lean" --namespace TwoLocks.V0_17_1 \
    --prefix "$name."
  python3 -B scripts/fixtures.py mutant "two-locks-$name" --src "$work/mutants/$name" \
    --fails TwoLocks.V0_17_1.Proofs
  python3 -B scripts/mutation_kill_log.py --check "$dir/check.sh" "$dir/mutants/$name.zig" "$name"
done
echo 'two-locks translations, proofs, negatives and mutants passed'
