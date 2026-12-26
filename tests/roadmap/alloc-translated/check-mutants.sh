#!/usr/bin/env bash
# The negative checks of this fixture: mutants.py, each group a CI step of its own. Run it from anywhere, under
# scripts/build-guard.py: without an argument every group; --group GROUP, --only NAME, --jobs N, --list.
set -euo pipefail
cd "$(dirname -- "${BASH_SOURCE[0]}")/../../.."
exec python3 -B tests/roadmap/alloc-translated/mutants.py "$@"
