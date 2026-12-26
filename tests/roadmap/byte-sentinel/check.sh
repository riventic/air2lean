#!/usr/bin/env bash
# M04 byte sentinel gate. Root's global guard serializes all compiler execution, including this gate.
# A fresh export of source.zig: scripts/fixture-exports.py verify byte-sentinel.
set -euo pipefail
repo=$(cd "$(dirname "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo"
here=tests/roadmap/byte-sentinel
python3 -B scripts/lean-deps.py --build tests/roadmap/byte-sentinel
zig_native=${AIR2LEAN_SENTINEL_ZIG_NATIVE:?set shipping Zig 0.16.0 compiler}
translator=${AIR2LEAN_SENTINEL_TRANSLATOR:-"$repo/.lake/build/bin/air2lean"}
[ "$("$zig_native" version)" = '0.16.0' ]
work=$(mktemp -d "${TMPDIR:-/tmp}/air2lean-byte-sentinel.XXXXXX")
case "${AIR2LEAN_SENTINEL_KEEP_WORK:-0}" in
  0) trap 'rm -rf "$work"' EXIT ;;
  1) trap 'echo "retained fresh byte sentinel artifacts: $work"' EXIT ;;
  *) rm -rf "$work"; echo 'AIR2LEAN_SENTINEL_KEEP_WORK must be 0 or 1' >&2; exit 2 ;;
esac
lake build air2lean ZigLean
lake env lean --run "$here/Pipeline.lean"
python3 -B scripts/fixture-exports.py check byte-sentinel
# The comptime sentinel in the compilers' own exports: the exact byte from Zig 0.16.0 on, and only
# the flag before (docs/air-json.md).
python3 -I -B - "$here/air" <<'PY'
import json, sys
from pathlib import Path
for version, exported in (('0.17.1', True), ('0.16.0', True), ('0.15.2', False), ('0.14.1', False)):
    for name, sentinel in (('makeZero', '0'), ('makeByte', '42')):
        f = json.loads((Path(sys.argv[1]) / version / f'source.{name}.json').read_text())
        assert f['zig_version'] == version
        p = f['types'][f['types'][f['ret']]['payload']]
        assert p['k'] == 'ptr' and p['size'] == 'slice' and p['sentinel'] is True
        assert p.get('sentinel_byte') == (sentinel if exported else None), (version, name, p)
PY
# The observations: the open translation (every allocator is an environment), over the translated
# TestAllocator, for every Zig version, and the native run of this one.
source tests/diff/observations.sh
AIR2LEAN_TRANSLATOR=$translator test_allocator_lines "$work" "$here/ByteSentinel/Gen.lean" \
  ByteSentinel.Gen source. "$here/air/{v}" "$here/ByteSentinel/Observations.lean" "$here/expected.txt"
cp "$here"/{source,native,overflow}.zig "$work/"
for program in native overflow; do
  "$zig_native" build-exe ${AIR2LEAN_ROSETTA_LINK_FLAGS:-} -OReleaseSafe -mcpu=baseline -femit-bin="$work/$program" --dep common \
    -Mroot="$work/$program.zig" -Mcommon=tests/diff/common.zig --cache-dir "$work/native-cache"
  "$work/$program" > "$work/$program.stdout" 2> "$work/$program.txt"
  [ ! -s "$work/$program.stdout" ]
done
diff -u "$here/expected.txt" <(cat "$work/native.txt" "$work/overflow.txt")
echo 'byte sentinel gate: 13 exact policy/ownership observations and the overflow panic, native (Zig 0.16.0, ReleaseSafe) and over the translated allocator (four versions); the exported sentinel byte; 3 emitted sentinel checks and 4 rejections'
