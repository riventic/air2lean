#!/usr/bin/env bash
# E03 environment boundary gate: documentation checks, the hand-written Env client, the ENV-03
# registry translation of real std I/O (Zig 0.14.1 through 0.17.1) and the proofs about it.
# Run under scripts/build-guard.py. Build first: lake build ZigLean air2lean ZigLean.Env.Linux
set -euo pipefail
repo=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo"
python3 -B scripts/lean-deps.py --build tests/roadmap/env-boundaries
here=tests/roadmap/env-boundaries
lean_cmd=(lake env lean)
if [ -n "${AIR2LEAN_LEAN:-}" ]; then lean_cmd=("$AIR2LEAN_LEAN"); fi
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-env-boundaries.XXXXXX")
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work:$repo/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"

python3 -B "$here/test_env_boundaries.py"
python3 -B scripts/fixture-exports.py check env-boundaries
parallel_lean=(python3 -B scripts/par.py --mem-mib 2560 -- "${lean_cmd[@]}")
"${parallel_lean[@]}" "$here/{}.lean" ::: WriteAll OsClock Iovec
"$here/translate.sh" "$work"
# Every translated closure elaborates, with its ENV-03 bindings' evidence (x86_64- and
# aarch64-linux; std I/O and writev/readv).
"${parallel_lean[@]}" -R "$work" -o "{}/Gen.olean" "{}/Gen.lean" ::: "$work"/Env*/
# The lemmas shared by the proofs of every version.
"${lean_cmd[@]}" -R "$here" -o "$work/EnvStdIo.olean" "$here/EnvStdIo.lean"
# The proofs about std's own loops, for every translation that has them: `fs.File.writeAll`/`readAll`/`close` of Zig
# 0.14.1 and 0.15.2 (FileClose/), and `posix.read`/`Io.Threaded.closeFd` of 0.16.0 and 0.17.1 (ReadClose/), on x86_64-
# and aarch64-linux. <NS>/PosixSpec.lean states what `posix.write` and `posix.read` promise, and air2lean-invgen generates
# the invariants of their loops from it (<NS>/PosixInv.lean); <NS>/StdWriteSpec.lean has the contracts of one write,
# of one read and of the close, and the invariants and measures of `writeAll` and `readAll` are generated from them
# (<NS>/Inv.lean; P09, docs/invariant-synthesis.md). The slot `fileClose` of `Io.Threaded` (ThrFile/), of a program with
# one thread (EnvThr*) and of a concurrent one (EnvThrConc*): <NS>/CloseSpec.lean has the contract of `closeFd`, and
# the invariant of the slot's loop is generated from it (<NS>/Inv.lean). The generated files are regenerated and compared byte for byte. The 0.15.2 and the 0.17.1
# x86_64-linux files are written, the other translations' are them with those names. All are committed with the
# translation they import (<NS>/Gen.lean), so scripts/theorem_universe.py audits their theorems with the other fixtures'.
for ns in EnvStd14 EnvStdA64v15 EnvStdA64v14; do
  for written in EnvStd15/PosixSpec EnvStd15/StdWriteSpec FileClose/EnvStd15; do
    python3 -B scripts/fixtures.py instance "$here/$written.lean" --subst "EnvStd15=$ns"
  done
done
for ns in EnvStd16 EnvStdA64v16; do
  python3 -B scripts/fixtures.py instance "$here/EnvStd17/PosixSpec.lean" --subst "EnvStd17=$ns" \
    --rename os_linux_errno__anon_e364564323c2=os_linux_errno
done
python3 -B scripts/fixtures.py instance "$here/EnvStd17/PosixSpec.lean" --subst EnvStd17=EnvStdA64v17
for ns in EnvStd16 EnvStdA64v16 EnvStdA64v17; do
  python3 -B scripts/fixtures.py instance "$here/ReadClose/EnvStd17.lean" --subst "EnvStd17=$ns"
done
for ns in 16 A64v16 A64v17; do
  rename=()
  [ "$ns" = A64v17 ] || rename=(--rename os_linux_errno__anon_e364564323c2=os_linux_errno)
  for thr in EnvThr EnvThrConc; do
    python3 -B scripts/fixtures.py instance "$here/${thr}17/CloseSpec.lean" --subst "${thr}17=$thr$ns" \
      ${rename[@]+"${rename[@]}"}
    python3 -B scripts/fixtures.py instance "$here/ThrFile/${thr}17.lean" --subst "${thr}17=$thr$ns"
  done
done
file=(EnvStd14 EnvStd15 EnvStdA64v14 EnvStdA64v15)
read=(EnvStd16 EnvStd17 EnvStdA64v16 EnvStdA64v17)
threaded=(EnvThr{,Conc}{16,17,A64v16,A64v17})
AIR2LEAN_TRANSLATOR=${AIR2LEAN_TRANSLATOR:-"$repo/.lake/build/bin/air2lean"} \
  python3 -B scripts/invgen.py check --offline "$here"/EnvStd*/PosixInv.lean "$here"/EnvStd*/Inv.lean \
  "$here"/EnvThr*/Inv.lean
mkdir -p "$work/FileClose" "$work/ReadClose" "$work/ThrFile"
build() {  # MODULE... ::: NAMESPACE...: the modules in turn, each for every namespace at once
  local modules=()
  while [ "$1" != ::: ]; do modules+=("$1"); shift; done
  shift
  for module in "${modules[@]}"; do
    "${parallel_lean[@]}" -R "$here" -o "$work/$module.olean" "$here/$module.lean" ::: "$@"
  done
}
build {}/PosixSpec {}/PosixInv ::: "${file[@]}" "${read[@]}"
build {}/StdWriteSpec {}/Inv FileClose/{} ::: "${file[@]}"
build ReadClose/{} ::: "${read[@]}"
build {}/CloseSpec {}/Inv ThrFile/{} ::: "${threaded[@]}"
# The `Io.Writer` client for every writer of the drain/flush contract: the same way.
python3 -B scripts/fixtures.py instance "$here/Writer/EnvWriter17.lean" --subst EnvWriter17=EnvWriter16
# Compiled and audited (axioms, sorry, kernel replay), not only elaborated: they are indexed (F2).
for proofs in Writer/EnvWriter{17,16}; do
  python3 -B scripts/theorem_universe.py gate "$here/$proofs.lean" --root "$here" \
    --lean-path "$work" --output-dir "$work/universe/$proofs"
done
# Mutants (mutations.py): contract-violating instances of the scripted client and changed
# translations of std I/O; WriteAll.lean and the proofs fail in the theorems of the changed fact.
python3 -B "$here/mutations.py" --self-test
python3 -B "$here/mutations.py" run "$work"
echo "env-boundaries passed: contract client, ENV-03 bindings, translated std I/O and its proofs"
