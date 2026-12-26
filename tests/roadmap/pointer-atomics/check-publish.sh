#!/usr/bin/env bash
# A pointer published through an atomic word, from its Zig source (C09, M01;
# docs/pointer-atomics.md).
#
#   check-publish.sh   translate each retained export (publish.zig for every enrolled version,
#              its closed run publish_run.zig, the mutants of mutants/*.zig; exports.json), compare
#              with Publish/**/Gen.lean, check that the older versions' proofs are the 0.17.1 ones
#              with the version renamed, build the library Publish (tests/roadmap/lakefile.toml: the
#              client over every allocator, a start that admits its hypotheses, the runs, each
#              mutant's failing schedule), audit its axioms, and require that the proofs reject each
#              mutant's translation in the walk of the function it changes.
#
# Needs a built translator; Lake builds the library with what it imports (scripts/fixtures.py; run
# it under scripts/build-guard.py). No compiler: `scripts/fixture-exports.py export pointer-atomics`
# makes the exports.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
dir=tests/roadmap/pointer-atomics
[ "$#" -eq 0 ] || { echo 'usage: check-publish.sh' >&2; exit 2; }
python3 -B scripts/fixture-exports.py check pointer-atomics
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-publish.XXXXXX")
trap 'rm -rf "$work"' EXIT

# `open_client AIR NAMESPACE PREFIX OUT`: publish.zig's translation, its allocator an open interface.
open_client() {
  "$translator" "$dir/$1" -o "$4" --namespace "$2" --prefix "$3." --allocator-model translated \
    --model-registry tests/roadmap/interfaces/registry-alloc.json
}
# `retained_run AIR NAMESPACE GEN`: the retained translation of a closed run is the fresh one.
retained_run() {
  "$translator" "$dir/$1" -o "$work/Gen.lean" --namespace "$2" --prefix publish_run. \
    --allocator-model translated
  cmp "$work/Gen.lean" "$dir/$3"
}

audited=()
for version in 0.17.1 0.16.0 0.15.2 0.14.1; do
  module=V${version//./_}
  open_client "air/$version/publish" "Publish.$module" publish "$work/Gen.lean"
  cmp "$work/Gen.lean" "$dir/Publish/$module/Gen.lean"
  [ "$version" = 0.17.1 ] || python3 -B scripts/fixtures.py instance \
    "$dir/Publish/V0_17_1/Proofs.lean" --subst "V0_17_1=$module"
  audited+=(--declaration "Publish.$module.publishRead_spec" --declaration "Publish.$module.publishRead_safe")
done
retained_run air/0.17.1/publish_run Publish.Run Publish/Run/Gen.lean
audited+=(--declaration Publish.Admission.admitted)
for theorem in reads reads_nothing no_room; do
  audited+=(--declaration "Publish.Run.$theorem")
done

# The mutants: source, module, the number of lines changed (the diff's two sides) and the theorem of
# Publish/V0_17_1/Proofs.lean that must fail: the walk of the function the mutant changes.
mutants=(relaxed_publish:RelaxedPublish:2:producer_wp free_before_join:FreeBeforeJoin:2:main_wp)
for entry in "${mutants[@]}"; do
  IFS=: read -r name module lines _ <<<"$entry"
  # The clean source with these lines changed, so a change of publish.zig reaches the mutant.
  changed=$(diff "$dir/publish.zig" "$dir/mutants/$name.zig" | grep -c '^[<>]' || true)
  [ "$changed" -eq "$lines" ] ||
    { echo "mutants/$name.zig differs from publish.zig in $changed lines, expected $lines" >&2; exit 1; }
  retained_run "mutants/air/${name}_run" "Publish.Mutant.$module" "Publish/Mutant/$module/Gen.lean"
  audited+=(--declaration "Publish.Mutant.$module.fails")
done
python3 -B scripts/fixtures.py build Publish
# Every module of the library, by name: `--library` takes the fixture's other Lean files for strays.
modules=()
while IFS= read -r file; do
  module=${file#"$dir/"}; module=${module%.lean}
  modules+=("${module//\//.}")
done < <(find "$dir/Publish" -name '*.lean' | sort)
python3 -B scripts/fixtures.py audit "${modules[@]}" "${audited[@]}"

# The proofs over a mutant's translation in place of the clean one fail in the proof module, while
# everything it imports builds, and the first error is in the named theorem.
for entry in "${mutants[@]}"; do
  IFS=: read -r name module _ theorem <<<"$entry"
  tree="$work/mutants/$name/Publish"
  mkdir -p "$tree/V0_17_1"
  cp "$dir/Publish/Protocol.lean" "$dir/Publish/Ops.lean" "$tree/"
  cp "$dir/Publish/V0_17_1/Proofs.lean" "$tree/V0_17_1/"
  open_client "mutants/air/$name" Publish.V0_17_1 "$name" "$tree/V0_17_1/Gen.lean"
  python3 -B scripts/fixtures.py mutant "publish-$name" --src "$work/mutants/$name" \
    --fails Publish.V0_17_1.Proofs --messages "$work/$name.log"
  # The declaration that holds the first error's line.
  line=$(sed -nE 's/^[^ ]*Publish\/V0_17_1\/Proofs\.lean:([0-9]+):[0-9]+: error: .*/\1/p' "$work/$name.log" | sed -n 1p)
  failed=$(head -n "${line:?no error position}" "$tree/V0_17_1/Proofs.lean" |
    sed -nE 's/^theorem ([^ ]+).*/\1/p' | tail -1)
  [ "$failed" = "$theorem" ] ||
    { echo "$name: the first error is in $failed (line $line), expected $theorem" >&2; exit 1; }
  python3 -B scripts/mutation_kill_log.py --check "$dir/check-publish.sh" "$dir/mutants/$name.zig" "$name"
done
echo 'publish translations, proofs and mutants passed'
