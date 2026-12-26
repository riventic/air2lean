#!/usr/bin/env bash
# Allocator milestone 2: std.heap.ArenaAllocator (Zig 0.16.0, lock-free) translated from its AIR with
# its child allocators (FixedBufferAllocator, page_allocator) down to posix.mmap/munmap/mremap
# (docs/alloc-arena.md). Checks: the retained translations are the
# fresh ones (the stock arena on both targets, the patched one of upstream/arena-fix.patch on
# x86_64-linux); they elaborate; the one-thread results equal the native ones (AllocArena/Eval.lean;
# the stock arena's O-E run is illegal where native code has undefined behaviour); obstructions
# O-A and O-E are kernel-checked (ArenaObstruction.lean); `free`, `resize` and `remap` are proved
# against FAllocSpec for each module (ArenaSpec*.lean, by fsym over the invariant of AllocArena/Core.lean);
# the admissions fail closed (test_cli.py). The negative checks are steps of their own (check-mutants.sh): an alloc
# that reserves nothing, a retaining reset that keeps no node, wrong invariants and wrong steps of the patched arena's
# alloc are rejected. The production-style client (M01), a request-scoped session
# (session.zig, the library modules Session.*), is proved for every allocator with a reset, and over the
# patched arena over a fixed buffer from the program's start; its runs equal the native ones.
# Every Lean file is a module of the fixture's library AllocArena (tests/roadmap/lakefile.toml),
# built by Lake with what it imports (scripts/fixtures.py; run it under scripts/build-guard.py).
# Zig 0.17.1: the stock arena's clients exported by exports.json (pinned by exports.lock.json) and
# translated afresh; the same library and audit over them in a check tree (one proof text).
# Needs a built translator; runs no compiler. With
# AIR2LEAN_NATIVE_ZIG (a stock Zig 0.16.0), also builds and runs native.zig against expected.txt, and
# against expected-fixed.txt with the patched arena as a local module (needs `patch`).
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
here=tests/roadmap/alloc-arena
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-alloc-arena.XXXXXX")
trap 'rm -rf "$work"' EXIT
python3 - "$here" <<'EOF'
import hashlib, json, pathlib, sys
here = pathlib.Path(sys.argv[1])
record = json.loads((here / 'provenance.json').read_text())
for name, digest in record['source_sha256'].items():
    assert hashlib.sha256((here / name).read_bytes()).hexdigest() == digest, name
# Zig 0.16.0's AIR; 0.17.1's is exports.json's (scripts/fixture-exports.py, exports.lock.json).
files = {str(p.relative_to(here / 'air')): hashlib.sha256(p.read_bytes()).hexdigest()
         for p in sorted((here / 'air' / '0.16.0').rglob('*.json'))}
assert files == record['air_sha256'], 'AIR fixtures differ from provenance.json'
EOF
python3 -B scripts/fixture-exports.py check alloc-arena
translate() {  # translate VERSION DIR MODULE OUT: OUT is AllocArena.MODULE from air/VERSION/DIR
  "$translator" "$here/air/$1/$2" -o "$4" \
    --namespace "AllocArena.$3" --prefix "arena."
}
# The stock arena (both targets) and the patched one (upstream/arena-fix.patch, x86_64-linux).
for pair in "arena-linux ArenaLinux" "arena-macos ArenaMacos" "arena-fixed-linux ArenaFixedLinux"; do
  dir=${pair% *}
  module=${pair#* }
  # The retained translation is the fresh one, byte for byte (Lake builds the retained file).
  translate 0.16.0 "$dir" "$module" "$work/$module.lean"
  cmp "$work/$module.lean" "$here/AllocArena/$module.lean"
done
# The library: the translations, AllocArena/Eval.lean (`#guard`s), the obstructions, `reset`'s
# retaining modes (HeaderTagCX.lean: a fresh node over a stale atomic location has no `apts`
# header, only a `wpts` one; HeaderMixCX.lean: a `wpts` header word has a thread rule after
# reuse, MM-21), the arena as an instance of the library's node family (AllocArena/Inv.lean, generated, over
# ZigLean/Sep/Inv/NodeBump.lean: the invariant, its ghost updates and `reset`'s ghost part) and the
# specs.
python3 -B scripts/fixtures.py build AllocArena
# Axioms of every theorem of the proof modules, from the built environment: only the standard
# ones. Named: the obstructions; the specification, stated once for every translation
# (AllocArena/Code.lean, `Code`'s theorems from the walks' contracts): `free`, `resize` and `remap`
# against FAllocSpec over the ghost-epoch invariant, `reset_free_all_spec` and
# `reset_retain_capacity_spec`, `reset_retain_with_limit_spec` (`reset`'s retaining modes: the
# next epoch with no grant and the capacity each list keeps); each module's walks by `fsym` over
# its own code with the shared invariant (the creation by `allocator`, `free`, `resize`, `remap`,
# `countListCapacity`, `deinit`, `reset` in each mode, which discharge the contracts; the stock
# arena on both targets and the patched one, whose `free` and `resize` add a bounds check; the walks
# of the other translations are `ArenaSpec*.lean`'s derived by `scripts/gen-integrity.py`); the M01
# statement `reset_free_all_frame` (`reset(.free_all)` keeps every other resource); and the
# walks that give nodes back (`free_node`, one step; `loop19_ct`, `deinit`: the whole list;
# `loop78_ct`, `reset`'s retaining modes: every node of a list but the last). The node family's
# theorems (`Zig.node_granted`, M01; `node_releaseC`, `node_keep`, `chain_cap_le`) are the
# library's, audited with it.
theorems=()
for name in foreign_free_panics oob_free_illegal aligned_index_overflows memTop_unbounded \
    node_buf_low aligned_index_ok not_fallocSpec_arena not_reset_own; do
  theorems+=(--declaration "AllocArena.ArenaObstruction.$name")
done
for name in fresh_node no_apts no_header_apts_triple header_wpts; do
  theorems+=(--declaration "Zig.HeaderTagCX.$name")
done
theorems+=(--declaration Zig.HeaderMixCX.size_load_reads --declaration Zig.HeaderMixCX.size_load_rule)
# The specification, once for every translation (AllocArena/Code.lean: `Code`'s theorems), and
# each translation's walks, which discharge its contracts.
for name in free_spec resize_spec remap_spec reset_free_all_spec reset_free_all_frame \
    reset_retain_capacity_spec reset_retain_with_limit_spec; do
  theorems+=(--declaration "AllocArena.Code.$name")
done
for spec in ArenaSpec ArenaSpecMacos ArenaSpecFixed; do
  for name in creation free_ct resize_ct remap_ct count_spec deinit_ct reset_free_all_ct \
      reset_retain_capacity_ct reset_retain_with_limit_ct; do
    theorems+=(--declaration "AllocArena.$spec.$name")
  done
done
# `alloc` of the patched arena against FAllocSpec's field, for every child; the patched arena as an instance of
# the whole contract, with its creation; no instance has its state next to a full step meter
# (ArenaSpecFixed/Bound.lean).
for name in Code.alloc_spec Code.cAllocSpec Code.reset_free_all_inst ArenaSpecFixed.alloc_ct \
    ArenaSpecFixed.cAllocSpec ArenaSpecFixed.cAllocSpec_dispatch ArenaSpecFixed.fallocSpec \
    ArenaSpecFixed.cAllocSpec.creation ArenaSpecFixed.Bound.alloc_ticks ArenaSpecFixed.Bound.no_spec_under_meter; do
  theorems+=(--declaration "AllocArena.$name")
done
theorems+=(--declaration AllocArena.Core.free_node --declaration AllocArena.ArenaSpec.loop19_ct
  --declaration AllocArena.ArenaSpec.loop78_ct --declaration AllocArena.Admission.creation_start)
# The session: once for every scope, its two instances, closed from the program's start; the wrong clients' runs.
for name in answer_spec serve_spec twoRequests_spec arenaScope fixedScope arena_session_spec arena_session_start \
    Eval.stale_illegal Eval.cross_free_stops Eval.close_ends Eval.unclosed_leaks; do
  theorems+=(--declaration "Session.$name")
done
# Each spec is split into modules that build in parallel (ArenaSpec/Entries.lean's module doc).
specs=()
for spec in ArenaSpec ArenaSpecMacos ArenaSpecFixed; do
  specs+=("$spec")
  for part in "$here/$spec"/*.lean; do part=${part##*/}; specs+=("$spec.${part%.lean}"); done
done
sessions=()
for part in "$here"/Session/*.lean; do part=${part##*/}; sessions+=("Session.${part%.lean}"); done
audit() {
  python3 -B scripts/fixtures.py audit ArenaObstruction HeaderTagCX HeaderMixCX AllocArena.Inv AllocArena.Core AllocArena.Walk \
    AllocArena.Code AllocArena.Admission "${sessions[@]}" "${specs[@]}" "${theorems[@]}"
}
audit
# Zig 0.17.1 (exports.json; its AIR is pinned by exports.lock.json): the stock arena on both
# targets, translated afresh, in place of the 0.16.0 translations in a check tree
# (scripts/check-tree.py: only the translations and what imports them are elaborated again). The
# same library (Eval's `#guard`s, the obstructions, the specs) builds over them, and the same
# audit holds: one proof text over both versions.
replace=()
for pair in "arena-linux ArenaLinux" "arena-macos ArenaMacos"; do
  dir=${pair% *}
  module=${pair#* }
  translate 0.17.1 "$dir" "$module" "$work/$module-0.17.1.lean"
  replace+=(--replace "$here/AllocArena/$module.lean=$work/$module-0.17.1.lean")
done
tree=$repo_root/.lake/check-tree/alloc-arena-0.17.1
python3 -B scripts/check-tree.py create "$tree" "${replace[@]}"
(cd "$tree" && python3 -B scripts/fixtures.py build AllocArena && audit)
PYTHONDONTWRITEBYTECODE=1 python3 "$here/test_cli.py" "$translator"
if [ -n "${AIR2LEAN_NATIVE_ZIG:-}" ]; then
  cp "$here/arena.zig" "$here/native.zig" "$work/"
  "$AIR2LEAN_NATIVE_ZIG" build-exe -OReleaseSafe "$work/native.zig" --cache-dir "$work/cache" \
    --global-cache-dir "$work/cache" -femit-bin="$work/native"
  "$work/native" 2> "$work/native.txt"
  diff "$here/expected.txt" "$work/native.txt"
  # Same local module and client preparation as the fixed AIR export.
  lib_dir=$("$AIR2LEAN_NATIVE_ZIG" env | sed -n 's/^ *\.lib_dir = "\(.*\)",$/\1/p')
  [ -d "$lib_dir/std" ] || { echo "no lib directory from '$AIR2LEAN_NATIVE_ZIG env'" >&2; exit 1; }
  python3 -B "$here/provenance.py" --prepare-fixed "$lib_dir" "$work/fixed"
  "$AIR2LEAN_NATIVE_ZIG" build-exe -OReleaseSafe "$work/fixed/native.zig" \
    --cache-dir "$work/cache" --global-cache-dir "$work/cache" -femit-bin="$work/native-fixed"
  "$work/native-fixed" 2> "$work/native-fixed.txt"
  # The requests of ArenaSpecFixed/Bound.lean, natively.
  "$AIR2LEAN_NATIVE_ZIG" build-exe -OReleaseSafe "$work/fixed/native_edge.zig" \
    --cache-dir "$work/cache" --global-cache-dir "$work/cache" -femit-bin="$work/native-edge"
  "$work/native-edge" 2>> "$work/native-fixed.txt"
  diff "$here/expected-fixed.txt" "$work/native-fixed.txt"
  # The sessions (Session/Eval.lean runs the translation on the same requests).
  "$AIR2LEAN_NATIVE_ZIG" build-exe -OReleaseSafe "$work/fixed/native_session.zig" \
    --cache-dir "$work/cache" --global-cache-dir "$work/cache" -femit-bin="$work/native-session"
  "$work/native-session" 2> "$work/native-session.txt"
  diff "$here/expected-session.txt" "$work/native-session.txt"
fi
echo "alloc-arena: ok (not run here: its mutants, bash $here/check-mutants.sh)"
