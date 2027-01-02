# Sourced by the check.sh of a fixture with generated loop invariants (P09,
# docs/invariant-synthesis.md), from the repository root:
#
#   invgen_fixture DIR NAMESPACE PREFIX WORK [SPEC...]
#
# checks the retained AIR in DIR/air against its fixture's exports.lock.json, retranslates it and
# compares the result with the committed DIR/NAMESPACE/Gen.lean, regenerates the loop invariants and measures
# (air2lean-invgen, the fixture's target of scripts/invgen.py) and compares them with the committed
# DIR/NAMESPACE/Inv.lean, kernel-checks DIR/Proof.lean, and runs the seeded mutants of
# DIR/mutants.json (invgen_mutants.py): the generator is untrusted, and only the check accepts its
# output. SPEC: the modules DIR/SPEC.lean with the contracts that the invariants are generated from,
# in the order of their imports; one named NAMESPACE/… is a generated file itself (its own target of
# scripts/invgen.py), and DIR/NAMESPACE/Inv.lean is the last where the list does not name it. The oleans go to WORK/olean, which leads LEAN_PATH afterwards.
# Needs a built translator (lake build air2lean); builds the generator (Air2Lean.InvGenMain)
# and the full-state library modules the proof imports itself; no Zig compiler.
invgen_fixture() {
  local dir=$1 ns=$2 prefix=$3 work=$4 spec
  shift 4
  python3 -B scripts/lean-deps.py --build "$dir"
  # DIR/air is an export of the fixture's exports.json (tests/roadmap/<fixture>/...), pinned by its
  # exports.lock.json.
  python3 -B scripts/fixture-exports.py check "$(cut -d/ -f3 <<<"$dir")"
  local translator=${AIR2LEAN_TRANSLATOR:-"$PWD/.lake/build/bin/air2lean"}
  [ -x "$translator" ] || { echo 'build the translator first: lake build air2lean' >&2; return 1; }
  "$translator" "$dir/air" -o "$work/Gen.lean" --namespace "$ns" --prefix "$prefix"
  cmp "$work/Gen.lean" "$dir/$ns/Gen.lean"
  mkdir -p "$work/olean/$ns"
  export LEAN_PATH="$work/olean:$PWD/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"
  lake env lean -R "$dir" -o "$work/olean/$ns/Gen.olean" "$dir/$ns/Gen.lean"
  [[ " $* " == *" $ns/Inv "* ]] || set -- "$@" "$ns/Inv"
  for spec in "$@"; do
    # A generated file is reproduced byte for byte from the committed translation, with the
    # functions' semantic fingerprints (scripts/invgen.py, its target for this fixture).
    [[ $spec != "$ns/"* ]] || AIR2LEAN_TRANSLATOR=$translator python3 -B scripts/invgen.py check --offline "$dir/$spec.lean"
    python3 -B scripts/lean-deps.py --lean -R "$dir" -o "$work/olean/$spec.olean" "$dir/$spec.lean"
  done
  # With Lake's native fsym (scripts/lean-deps.py --lean).
  python3 -B scripts/lean-deps.py --lean -R "$dir" -o "$work/olean/Proof.olean" "$dir/Proof.lean"
  python3 -B tests/roadmap/loop-tactics/invgen_mutants.py "$dir" "$ns" "$work" "$@"
}
