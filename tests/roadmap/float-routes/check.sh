#!/usr/bin/env bash
# F02 (docs/floats.md §Routes): the translator's table of the float operations with one native route
# is the record of the generated code (record.txt), it fails closed for every build without a row,
# and a value of `Float.agree` is what every route gives; the folding counterexamples 2 and 3
# (architecture-audit/libm-fold) stay fixed; each mutant of mutations.py fails
# Routes.lean. Runs no Zig; `probe.py --check` repeats the record with the stock compilers.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
dir=tests/roadmap/float-routes
python3 -B scripts/lean-deps.py --build tests/roadmap/float-routes tests/roadmap/architecture-audit/libm-fold
lean_cmd=(lake env lean)
if [ -n "${AIR2LEAN_LEAN:-}" ]; then lean_cmd=("$AIR2LEAN_LEAN"); fi
python3 -B "$dir/probe.py" --self-test
"${lean_cmd[@]}" "$dir/Routes.lean"
bash tests/roadmap/architecture-audit/libm-fold/check.sh --require-fixed compiler-rt-fma
python3 -B "$dir/mutations.py" --self-test
python3 -B "$dir/mutations.py"
echo 'float-routes: table, record and mutant gates passed'
