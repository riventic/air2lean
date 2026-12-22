#!/usr/bin/env bash
# P09 prefix family (searches and comparisons): retranslate the retained AIR of search.zig (Zig 0.17.1), regenerate
# the loops' invariants, measures and exit posts (air2lean-invgen, `@[fsym_inv]`, over the library
# atom `prefixLen`), kernel-check search/Proof.lean, whose bare `fsym` walks apply each loop's
# generated invariant (`std.mem.findSentinel` at 8, 16 and 32 bits, `memcmp`, the loop of
# `std.mem.eql`, a bounded scalar search, and two exact step counts), and its seeded mutants
# (mutants.json). Of the searches: the content fact dropped, a content fact about another
# sentinel, a measure that does not decrease, an exit one past the sentinel, a strict index bound, a wrong
# step count. Of the comparisons: the content fact dropped, one about the wrong list, a strict bound
# within the second region, a wrong payload of the side exit, an exit one past the first
# difference, a measure that does not decrease, a step count without the side exit. Each must fail
# its function's theorem, all through ../invgen-fixture.sh.
# Needs a built translator (lake build air2lean); no Zig compiler.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../../.." && pwd)
cd "$repo_root"
source tests/roadmap/loop-tactics/invgen-fixture.sh
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-search-loops.XXXXXX")
trap 'rm -rf "$work"' EXIT
invgen_fixture tests/roadmap/loop-tactics/search Search search. "$work"
echo 'search translation, generated invariants and full-state proof checks passed'
