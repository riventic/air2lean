#!/usr/bin/env bash
# The one proof logic's library pieces on small library-only examples (docs/proof-framework.md):
# the strength harness (legacy statements from full-state ones), loops, the start memory, blocks.
# Every `*.lean` here is checked: each is a module of the fixture's library OneLogic (OneLogic/),
# and every theorem must use only the standard three axioms. The examples of `fsym` import only
# the umbrella `Fsym/AutoAll`, which must reach every rule of the library. Runs no compiler.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
# The umbrella `Fsym/AutoAll` reaches every library module that declares an `fsym` rule.
python3 -B tests/roadmap/one-logic/test_auto_all.py
# Every example is a module of the library OneLogic (tests/roadmap/lakefile.toml), built by Lake
# with what it imports; the axioms of every theorem, from the built environment (scripts/fixtures.py).
python3 -B scripts/fixtures.py build OneLogic
python3 -B scripts/fixtures.py audit --library OneLogic
echo "one-logic: ok"
