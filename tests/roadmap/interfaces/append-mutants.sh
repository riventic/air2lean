#!/usr/bin/env bash
# P06: designated mutants of the capacity that `append` retains (Proofs/Lists/AppendCode.lean,
# its instances in Proofs/Lists/Append.lean and AppendCases.lean, and the exact growth of each
# translation in Proofs/Lists/GrowthCases.lean; Q02: assurance/mutation-map.json). Each changes one
# place of a statement, of the bound or of a case's growth, and the named modules, rebuilt in a
# check tree (scripts/check-tree.py) with the mutant in place of its file, must fail exactly at
# the declarations named (each file's errors mapped to the enclosing declaration):
#
#   "append-growth-factor-dropped"        the retained-capacity bound `capBound n` loses the half
#                                         of the length that a growth adds (`n + 33`): a full
#                                         list grows past it, `grown_le` fails.
#   "append-grows-to-plus-one"            the growth request of a full list is stated to be the
#                                         new length `n` (one item more than it holds), not the
#                                         translation's `growTo n`: the shared rule
#                                         `Growth.Code.step` fails.
#   "append-oom-capacity-changed"         `ensureTotalCapacityPrecise` is stated to leave the
#                                         requested capacity in the header on
#                                         `error.OutOfMemory`: the failed growth keeps the header,
#                                         so its contracts and those of `append` fail, in the
#                                         public instance and in every case.
#   "append-growth-base-length-0152"      Zig 0.15.2's growth is stated from the new length, not
#                                         from the capacity: the formula still meets the bound,
#                                         but its exact growth proof `Growth.linux0152` fails.
#   "append-growth-base-capacity-0171"    Zig 0.17.1's growth is stated from the capacity, not
#                                         from the new length: `Growth.linux0171` fails.
#
# Called by tests/roadmap/interfaces/check.sh after the checkout's Proofs.Lists build; runs
# under that check's build guard.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-append-mutants.XXXXXX")
trap 'rm -rf "$work"' EXIT

# append_mutant NAME FILE OLD NEW MODULES EXPECT: FILE with its one OLD replaced by NEW; building
# MODULES (space-separated) must fail, and the declarations with errors must be EXPECT
# (space-separated `File.lean:decl`; nothing else may fail).
append_mutant() {
  local name=$1 file=$2 old=$3 new=$4 modules=$5 expect=$6
  local tree=$repo_root/.lake/check-tree/interfaces-append-$name
  python3 - "$file" "$old" "$new" "$work/$name.lean" <<'EOF'
import sys
src, old, new, dst = sys.argv[1:]
text = open(src).read()
assert text.count(old) == 1, (old, text.count(old))
open(dst, 'w').write(text.replace(old, new))
EOF
  python3 scripts/check-tree.py create "$tree" --replace "$file=$work/$name.lean"
  # shellcheck disable=SC2086
  if (cd "$tree" && env -u LEAN_PATH lake build $modules) > "$work/$name.log" 2>&1; then
    echo "append mutant: $name builds (it must fail)" >&2
    exit 1
  fi
  python3 - "$tree" "$work/$name.log" "$name" $expect <<'EOF' || { tail -40 "$work/$name.log" >&2; exit 1; }
import re, sys
tree, log, name, *expect = sys.argv[1:]
text = open(log).read()
# A resource limit is no refutation: the mutant must fail by a goal that does not hold.
limit = re.search(r"deterministic\) timeout|maximum recursion depth|heartbeats", text)
assert not limit, f"append mutant {name}: failed by a resource limit ({limit.group(0)}), not by its goal"
failed, first = set(), None
for m in re.finditer(r"error: (?:\S*/)?(Proofs/Lists/\w+\.lean):(\d+):\d+", text):
    path, line = m.groups()
    source = open(f"{tree}/{path}").read().splitlines()[:int(line)]
    decl = next(d.group(1) for src in reversed(source)
                if (d := re.match(r"(?:@\[[^\]]*\] )?(?:private )?(?:theorem|def|abbrev) (\S+)", src)))
    failed.add(f"{path.rsplit('/', 1)[1]}:{decl}")
    first = first or (decl, text[m.start():m.start() + 600])
assert failed == set(expect), f"append mutant {name}: failing {sorted(failed)}, want {sorted(expect)}"
print(f"append mutant {name}: first error, in {first[0]}:\n" + "\n".join(first[1].splitlines()[:10]))
EOF
  echo "append mutant: $name rejected at $expect"
}

code=Proofs/Lists/AppendCode.lean
walks='Proofs.Lists.Append Proofs.Lists.AppendCases'
contracts=
for file in Append.lean AppendCases.lean; do
  for decl in precise_pos precise_zero append_pos_cap append_zero_cap; do contracts+=" $file:$decl"; done
done
append_mutant append-growth-factor-dropped $code 'def capBound (n : Nat) : Nat := n + n / 2 + 33' \
  'def capBound (n : Nat) : Nat := n + 33' Proofs.Lists.AppendCode 'AppendCode.lean:grown_le'
append_mutant append-grows-to-plus-one Proofs/Lists/Growth.lean \
  '(fun g => ⟪g.toNat = G.growTo n.toNat ∧' '(fun g => ⟪g.toNat = n.toNat ∧' \
  Proofs.Lists.Growth 'Growth.lean:Code.step'
append_mutant append-oom-capacity-changed $code \
  '| .error e => ⟪e = "OutOfMemory"⟫ ⋆ (up (pts p 8 (hdr ptr len cap)) ⋆ old)' \
  '| .error e => ⟪e = "OutOfMemory"⟫ ⋆ (up (pts p 8 (hdr ptr len g)) ⋆ old)' "$walks" "$contracts"
append_mutant append-growth-base-length-0152 Proofs/Lists/GrowthCases.lean \
  'def linux0152 : Code where
  toGrowth := ofCall array_list_Aligned_u32_null_growCapacity' \
  'def linux0152 : Code where
  toGrowth := fromLength' Proofs.Lists.GrowthCases 'GrowthCases.lean:linux0152'
append_mutant append-growth-base-capacity-0171 Proofs/Lists/GrowthCases.lean \
  'def linux0171 : Code where
  toGrowth := ofCall array_list_Aligned_u32_null_growCapacity' \
  'def linux0171 : Code where
  toGrowth := fromCapacity' Proofs.Lists.GrowthCases 'GrowthCases.lean:linux0171'
python3 -B scripts/mutation_kill_log.py --check tests/roadmap/interfaces/check.sh \
  tests/roadmap/interfaces/append-mutants.sh append-growth-factor-dropped append-grows-to-plus-one \
  append-oom-capacity-changed append-growth-base-length-0152 append-growth-base-capacity-0171
echo "append mutants: ok"
