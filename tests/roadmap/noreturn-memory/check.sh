#!/usr/bin/env bash
# `noreturn` in memory (B1): the encodings' laws (Laws.lean) and the CLI checks of every export
# and its mutants (test_cli.py). Needs a built translator and `lake build ZigLean`; runs no
# compiler (README.md has the export and native commands).
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
here=tests/roadmap/noreturn-memory
python3 -B scripts/lean-deps.py --build tests/roadmap/noreturn-memory
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
lean_cmd=(lake env lean)
if [ -n "${AIR2LEAN_LEAN:-}" ]; then lean_cmd=("$AIR2LEAN_LEAN"); fi
"${lean_cmd[@]}" "$here/Laws.lean"
PYTHONDONTWRITEBYTECODE=1 python3 "$here/test_cli.py" "$translator"
