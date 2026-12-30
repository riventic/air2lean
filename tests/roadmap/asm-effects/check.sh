#!/usr/bin/env bash
# Inline asm effect contract (A01): retained translation, effect proofs, CLI rejections and the
# test-only interpreter run of the generated wrappers with mutants. Needs a built translator and
# `lake build ZigLean Proofs.Asm.Effects`; runs no compiler.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
python3 -B scripts/lean-deps.py --build tests/roadmap/asm-effects
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
lean_cmd=(lake env lean)
if [ -n "${AIR2LEAN_LEAN:-}" ]; then lean_cmd=("$AIR2LEAN_LEAN"); fi
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-asm-effects.XXXXXX")
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/AsmEffects"
export LEAN_PATH="$work:$repo_root/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"
# The retained translation is the fresh one, byte for byte.
"$translator" tests/roadmap/asm-effects/air/0.16.0 --profile abi64-le-v1 --allow-unqualified-build-mode \
  -o "$work/AsmEffects/Gen.lean" --namespace AsmEffects --prefix asm_effects.
cmp "$work/AsmEffects/Gen.lean" tests/roadmap/asm-effects/AsmEffects/Gen.lean
"${lean_cmd[@]}" -R "$work" -o "$work/AsmEffects/Gen.olean" "$work/AsmEffects/Gen.lean"
"${lean_cmd[@]}" -R tests/roadmap/asm-effects tests/roadmap/asm-effects/AsmEffects/Proofs.lean
# A02: each rule of the footprint check is needed for placement independence
# (`Block.check_placement`): a block that only this rule rejects computes another value on the
# machine. Q02: the kills of the designated mutants (assurance/mutation-map.json, A02).
"${lean_cmd[@]}" tests/roadmap/asm-effects/Placement.lean
python3 -B scripts/mutation_kill_log.py --check tests/roadmap/asm-effects/check.sh \
  tests/roadmap/asm-effects/Placement.lean \
  stale-read-unchecked stale-address-unchecked undefined-read-unchecked undeclared-write-unchecked \
  mem-width-unchecked output-undefined-unchecked register-file-unchecked
# A02 backend rule (ASM-08 row): the self-hosted backend's two miscompiles are rejected, and each
# arm of the shape is needed for it (Backends.lean).
"${lean_cmd[@]}" tests/roadmap/asm-effects/Backends.lean
python3 -B scripts/mutation_kill_log.py --check tests/roadmap/asm-effects/check.sh \
  tests/roadmap/asm-effects/Backends.lean suffix-unchecked pin-unchecked
PYTHONDONTWRITEBYTECODE=1 python3 tests/roadmap/asm-effects/test_cli.py "$translator"
PYTHONDONTWRITEBYTECODE=1 python3 tests/roadmap/asm-effects/harness.py
# A01 environment reads, memory inputs and memory-region contracts on fresh 0.17.1/0.16.0/0.15.2
# exports of asm_env.zig (exports.json, pinned by exports.lock.json): retained translation, proofs,
# CLI rejections.
python3 -B scripts/fixture-exports.py check asm-effects
mkdir -p "$work/AsmEnv"
"$translator" tests/roadmap/asm-effects/air-env/0.17.1 --profile abi64-le-v1 -o "$work/AsmEnv/Gen.lean" \
  --namespace AsmEnv --prefix asm_env.
cmp "$work/AsmEnv/Gen.lean" tests/roadmap/asm-effects/AsmEnv/Gen.lean
"${lean_cmd[@]}" -R "$work" -o "$work/AsmEnv/Gen.olean" "$work/AsmEnv/Gen.lean"
"${lean_cmd[@]}" -R tests/roadmap/asm-effects tests/roadmap/asm-effects/AsmEnv/Proofs.lean
# The generated functions on the rows that conformance.py runs in the AIR interpreter.
"${lean_cmd[@]}" -R tests/roadmap/asm-semantics -o "$work/Rows.olean" tests/roadmap/asm-semantics/Rows.lean
"${lean_cmd[@]}" --run "tests/roadmap/asm-effects/RunRows.lean"
python3 -B tests/roadmap/callbacks/mutants.py generate asm-env "$work/mutants" | while IFS=: read -r name module proofs; do
  mroot="$work/mutants/$name"
  "${lean_cmd[@]}" -R "$mroot" -o "$mroot/${module%.lean}.olean" "$mroot/$module"
  cp "tests/roadmap/asm-effects/$proofs" "$mroot/$proofs"
  status=0
  LEAN_PATH="$mroot:$LEAN_PATH" "${lean_cmd[@]}" -R "$mroot" "$mroot/$proofs" > "$mroot/log" 2>&1 || status=$?
  python3 -B tests/roadmap/callbacks/mutants.py classify "$name" "$status" "$mroot/log" "$mroot/$proofs"
done
PYTHONDONTWRITEBYTECODE=1 python3 tests/roadmap/asm-effects/test_env_cli.py "$translator"
