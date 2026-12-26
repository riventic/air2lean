#!/usr/bin/env bash
# P09 offer family (loops that offer the rest of a slice to a call with a contract and advance an index
# by its result): retranslate the retained AIR of offer.zig (Zig 0.17.1), check the callees' contracts
# (OfferSpec.lean), regenerate the loops' invariants and exit posts from them (air2lean-invgen
# `--contract`), kernel-check Proof.lean, whose bare `fsym` walks apply each loop's generated invariant,
# and its seeded mutants (mutants.json): the contract's relation dropped or at another count, an exit
# that does not say that the index reached the end, a strict index bound, an unstated error exit, a
# local's slot not pinned or too small, a measure that does not go down. Each must fail its function's theorem. The four loops outside the
# family have no invariant: Offer/Inv.lean's record, which is regenerated, states why.
# Needs a built translator (lake build air2lean); no Zig compiler.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../../.." && pwd)
cd "$repo_root"
source tests/roadmap/loop-tactics/invgen-fixture.sh
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-offer-loops.XXXXXX")
trap 'rm -rf "$work"' EXIT
invgen_fixture tests/roadmap/loop-tactics/offer Offer offer. "$work" OfferSpec
echo 'offer translation, generated invariants and full-state proof checks passed'
