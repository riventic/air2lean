#!/usr/bin/env bash
# P09 retranslation (docs/invariant-synthesis.md, "Retranslation"): a retranslation of a program
# with generated loop invariants, for another Zig version or with permuted struct fields, needs a
# regeneration and no hand edit. Each client in invgen_variants.py has variants
# (scripts/invgen.py VARIANTS) from other Zig versions, and the list with its node's fields
# permuted, each with the module names of the first translation and its own generated Inv.lean.
# For every variant, invgen_variants.py checks that the translation and the invariants are what
# the translator and the generator give for the committed AIR, elaborates the client's one set of
# hand-written specifications and proofs against the variant, unchanged, and checks that the
# client's seeded mutants of the generated invariants still fail there. One variant of the list
# changes the node's layout (`extern struct`) and one its size and alignment (a field more, `wide`);
# specifications that state another layout, size, alignment or field type than the variant's are
# rejected (lists/spec-controls.json). Last, the invariants of wrong
# list functions (lists/program-mutants.json) are generated again: none checks.
# Needs a built translator (lake build air2lean); no Zig compiler.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
# The variants' AIR: exports of this fixture, and for the list's other Zig versions the exports
# of tests/roadmap/interfaces.
python3 -B scripts/fixture-exports.py check loop-tactics interfaces
python3 -B tests/roadmap/loop-tactics/invgen_variants.py --all
# Wrong list functions get no checking invariant when the invariants are generated again from them.
python3 -B tests/roadmap/loop-tactics/invgen_program_mutants.py \
  tests/roadmap/loop-tactics/lists/program-mutants.json tests/roadmap/loop-tactics/check-variants.sh
echo 'retranslated loop-invariant clients: regeneration only, seeded mutants and wrong layouts rejected'
