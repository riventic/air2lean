#!/usr/bin/env bash
# Store buffering with `seq_cst`, from its Zig source (C10; README.md §The Zig client).
#
#   check-store-buffer.sh   translate each retained export (store_buffer.zig for every enrolled
#              version, the mutants of mutants/*.zig; exports.json), compare with
#              StoreBuffer/**/Gen.lean, check that the older versions' proofs are the 0.17.1 ones
#              with the version renamed, build the library StoreBuffer
#              (tests/roadmap/lakefile.toml: the client over `ScWords` and each mutant's failing
#              schedule), audit its axioms, and require that the proofs reject each mutant's
#              translation.
#
# Needs a built translator; Lake builds the library with what it imports (scripts/fixtures.py; run
# it under scripts/build-guard.py). No compiler: `scripts/fixture-exports.py export sc-order`
# makes the exports.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
dir=tests/roadmap/sc-order
[ "$#" -eq 0 ] || { echo 'usage: check-store-buffer.sh' >&2; exit 2; }
python3 -B scripts/fixture-exports.py check sc-order
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-store-buffer.XXXXXX")
trap 'rm -rf "$work"' EXIT

# `retained AIR NAMESPACE PREFIX GEN`: the retained translation is the fresh one, byte for byte.
retained() {
  "$translator" "$dir/$1" -o "$work/Gen.lean" --namespace "$2" --prefix "$3."
  cmp "$work/Gen.lean" "$dir/$4"
}
audited=()
for version in 0.17.1 0.16.0 0.15.2 0.14.1; do
  module=V${version//./_}
  retained "air/$version" "StoreBuffer.$module" store_buffer "StoreBuffer/$module/Gen.lean"
  [ "$version" = 0.17.1 ] || python3 -B scripts/fixtures.py instance \
    "$dir/StoreBuffer/V0_17_1/Proofs.lean" --subst "V0_17_1=$module"
  for theorem in ne_zero safe completes; do
    audited+=(--declaration "StoreBuffer.$module.storeBuffer_$theorem")
  done
done

# The mutants: source, module and the number of lines changed (the diff's two sides).
mutants=(monotonic:Monotonic:8 release_acquire:ReleaseAcquire:8 acquire_load:AcquireLoad:2
         release_store:ReleaseStore:2 early_read:EarlyRead:2)
for entry in "${mutants[@]}"; do
  IFS=: read -r name module lines <<<"$entry"
  # The clean source with these lines changed, so a change of store_buffer.zig reaches the mutant.
  changed=$(diff "$dir/store_buffer.zig" "$dir/mutants/$name.zig" | grep -c '^[<>]' || true)
  [ "$changed" -eq "$lines" ] ||
    { echo "mutants/$name.zig differs from store_buffer.zig in $changed lines, expected $lines" >&2; exit 1; }
  retained "mutants/air/$name" "StoreBuffer.Mutant.$module" "$name" "StoreBuffer/Mutant/$module/Gen.lean"
  audited+=(--declaration "StoreBuffer.Mutant.$module.fails")
done
python3 -B scripts/fixtures.py build StoreBuffer
# Every module of the library, by name: `--library` takes sc-order's other Lean files for strays.
modules=()
while IFS= read -r file; do
  module=${file#"$dir/"}; module=${module%.lean}
  modules+=("${module//\//.}")
done < <(find "$dir/StoreBuffer" -name '*.lean' | sort)
python3 -B scripts/fixtures.py audit "${modules[@]}" "${audited[@]}"

# The proofs over a mutant's translation in place of the clean one fail in the proof module, while
# everything it imports builds.
for entry in "${mutants[@]}"; do
  IFS=: read -r name module _ <<<"$entry"
  tree="$work/mutants/$name/StoreBuffer"
  mkdir -p "$tree/V0_17_1"
  cp "$dir/StoreBuffer/Protocol.lean" "$dir/StoreBuffer/Ops.lean" "$tree/"
  cp "$dir/StoreBuffer/V0_17_1/Proofs.lean" "$tree/V0_17_1/"
  "$translator" "$dir/mutants/air/$name" -o "$tree/V0_17_1/Gen.lean" --namespace StoreBuffer.V0_17_1 \
    --prefix "$name."
  python3 -B scripts/fixtures.py mutant "store-buffer-$name" --src "$work/mutants/$name" \
    --fails StoreBuffer.V0_17_1.Proofs
  python3 -B scripts/mutation_kill_log.py --check "$dir/check-store-buffer.sh" "$dir/mutants/$name.zig" "$name"
done
echo 'store-buffer translations, proofs and mutants passed'
