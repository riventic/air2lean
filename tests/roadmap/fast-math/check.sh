#!/usr/bin/env bash
# F03 flagged float operations (docs/research/F03.md). Runs no Zig:
#   - check.py: the recorded native results show the rewrites that the research note lists;
#   - test_regions.py: the regions of regions.zig that the translator finds, and why it rejects each;
#   - mutations.py: the analysis with one way into a region dropped finds other regions;
#   - Membership.lean: each recorded native result of a region is permitted by the model.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
here=tests/roadmap/fast-math
python3 -B "$here/check.py"
lake build air2lean ZigLean.Float.FastOps
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
python3 -B "$here/test_regions.py" "$translator"
python3 -B "$here/mutations.py"
lake env lean --run "$here/Membership.lean" "$here/operands.json" "$here"/records/*.json
echo 'fast-math passed'
