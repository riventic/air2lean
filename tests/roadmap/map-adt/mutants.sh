#!/usr/bin/env bash
# Negative checks of the map fixture (Q02: assurance/mutation-map.json, P04). Each seeded mutant
# changes one place of the translation or of a statement, and the proof that covers it, rechecked
# against the mutant, must fail in its own module:
#
#   "map-direct-put-no-flag"        Direct's put stores the value but not the key's flag
#                                   (Gen.lean): the key stays absent, MapAdt.Direct's put fails.
#   "map-bits-get-bit-zero"         Bits' get tests bit 0 of the mask for every key, not bit `k`
#                                   (Gen.lean): MapAdt.Bits' get fails.
#   "map-swap-premise-dropped"      swap's theorem with the premise that `b` is present replaced
#                                   by one about `a` (Clients.lean; the name `hb` stays, so the
#                                   proof fails on the semantics, not on a missing name): the
#                                   second `get` may return null, `true` is not provable,
#                                   MapAdt.Clients fails.
#   "map-bool-encoding-loose"       the 0.17.1 translation names the older versions' `bool` encoding
#                                   (`boolEnc := Zig.boolEncLoose`, Gen.lean), so `direct` states
#                                   other bytes than the code loads and stores: MapAdt.Direct fails.
#   "map-bool-encoding-registered"  the 0.16.0 translation (the argument) names 0.17.1's (the
#                                   registered `Enc Bool`): MapAdt.Direct fails.
#
# The mutants are built by Lake apart from the fixture (scripts/fixtures.py mutant); run from
# anywhere, under scripts/build-guard.py: mutants.sh GEN_0_16_0 (check.sh's 0.16.0 translation).
set -euo pipefail
[ "$#" -eq 1 ] || { echo 'usage: mutants.sh GEN_0_16_0' >&2; exit 2; }
gen_0_16_0=$(cd -- "$(dirname -- "$1")" && pwd)/$(basename -- "$1")
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
here=tests/roadmap/map-adt
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-map-adt-mutants.XXXXXX")
trap 'rm -rf "$work"' EXIT

# mutate FILE FUNCTION OLD NEW DEST: FILE with the one occurrence of OLD after "def FUNCTION "
# (the whole file if FUNCTION is empty: then every occurrence, at least one) replaced by NEW.
mutate() {
  python3 - "$@" <<'EOF'
import sys
src, function, old, new, dst = sys.argv[1:]
text = open(src).read()
if function:
    start = text.index("def " + function + " ")
    end = text.index("\ndef ", start + 1) if "\ndef " in text[start + 1:] else len(text)
    assert text.count(old, start, end) == 1, (function, old, text.count(old, start, end))
    at = text.index(old, start)
    text = text[:at] + new + text[at + len(old):]
else:
    assert old in text, old
    text = text.replace(old, new)
open(dst, "w").write(text)
EOF
}

# 1. Direct's put without the flag
mkdir -p "$work/flag/MapAdt"
mutate "$here/MapAdt/Gen.lean" Direct_put \
  $'          let _i33 ← Zig.store (α := Bool) 1 i32 true\n' '' "$work/flag/MapAdt/Gen.lean"
cp "$here/MapAdt/Direct.lean" "$work/flag/MapAdt/"
python3 -B scripts/fixtures.py mutant "map-direct-put-no-flag" --src "$work/flag" --fails MapAdt.Direct
echo "map-adt mutant: map-direct-put-no-flag rejected (Direct's put fails the contract when it sets no flag)"

# 2. Bits' get on bit 0
mkdir -p "$work/bit/MapAdt"
mutate "$here/MapAdt/Gen.lean" Bits_get \
  'let i30 ← pure (Zig.shr false i29 i26)' 'let i30 ← pure i29' "$work/bit/MapAdt/Gen.lean"
cp "$here/MapAdt/Bits.lean" "$work/bit/MapAdt/"
python3 -B scripts/fixtures.py mutant "map-bits-get-bit-zero" --src "$work/bit" --fails MapAdt.Bits
echo "map-adt mutant: map-bits-get-bit-zero rejected (Bits' get fails the contract when it tests the wrong bit)"

# 3. swap's theorem without the second key's presence
mkdir -p "$work/swap/MapAdt"
mutate "$here/MapAdt/Clients.lean" "" '(ha : m a = some va) (hb : m b = some vb)' \
  '(ha : m a = some va) (hb : m a = some vb)' "$work/swap/MapAdt/Clients.lean"
cp "$here/MapAdt/Gen.lean" "$work/swap/MapAdt/"
python3 -B scripts/fixtures.py mutant "map-swap-premise-dropped" --src "$work/swap" --fails MapAdt.Clients
echo "map-adt mutant: map-swap-premise-dropped rejected (swap's result needs both keys present)"

# 4. and 5. `direct` over another version's `bool` encoding
wrong_encoding() {  # wrong_encoding NAME GEN RIGHT WRONG
  mkdir -p "$work/$1/MapAdt"
  mutate "$2" "" "abbrev boolEnc : Zig.Enc Bool := $3" "abbrev boolEnc : Zig.Enc Bool := $4" \
    "$work/$1/MapAdt/Gen.lean"
  cp "$here/MapAdt/Direct.lean" "$work/$1/MapAdt/"
  python3 -B scripts/fixtures.py mutant "$1" --src "$work/$1" --fails MapAdt.Direct
}
wrong_encoding "map-bool-encoding-loose" "$here/MapAdt/Gen.lean" inferInstance Zig.boolEncLoose
echo "map-adt mutant: map-bool-encoding-loose rejected (Direct's walk fails over the older versions' bool encoding)"
wrong_encoding "map-bool-encoding-registered" "$gen_0_16_0" Zig.boolEncLoose inferInstance
echo "map-adt mutant: map-bool-encoding-registered rejected (Direct's walk fails over 0.17.1's bool encoding)"
python3 -B scripts/mutation_kill_log.py --check tests/roadmap/map-adt/check.sh "$here/mutants.sh" \
  map-direct-put-no-flag map-bits-get-bit-zero map-swap-premise-dropped \
  map-bool-encoding-loose map-bool-encoding-registered
echo "map-adt mutants: ok"
