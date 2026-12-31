#!/usr/bin/env python3
"""Bounded mutation-script tests using copied sources and mock tools only."""
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[3]
SCRIPT = (ROOT / "scripts/mutate.sh").read_text()
SOURCE_PATHS = re.findall(r'^[a-z_]+="((?:ZigLean|Proofs|tests)/[^"$]+)"$', SCRIPT, re.M)
# The translator and proof sources edited in isolated trees.
TREE_PATHS = sorted(set(re.findall(r'^tree_mutation [a-z]+ \S+ (\S+)', SCRIPT, re.M)))
# Mock check scripts: `check.sh --example` translates (a changed translator source changes the
# translation), `check-tree.py create` copies the work tree with its replacements, and a named
# fixture check fails with the comparison message when a translator source changed.
MOCK_CHECK = '''#!/usr/bin/env bash
set -euo pipefail
[ "$1" = --example ] || exit 2
if ! diff -qr "$MOCK_BASELINE/Air2Lean" Air2Lean >/dev/null; then
  Ex="$(printf '%s' "${2:0:1}" | tr '[:lower:]' '[:upper:]')${2:1}"
  mkdir -p "$AIR2LEAN_CHECK_REPORT_DIR" "Proofs/$Ex"
  echo '/- mutated translator -/' >"$AIR2LEAN_CHECK_REPORT_DIR/$2.Gen.lean"
  echo "Proofs/$Ex/Gen.lean=$AIR2LEAN_CHECK_REPORT_DIR/$2.Gen.lean" > "$3"
fi
'''
MOCK_CHECK_TREE = '''import shutil, sys
from pathlib import Path
if sys.argv[1] == "host-goldens":
    golden = Path("tests/golden", sys.argv[2], "layout/Gen.lean")
    if golden.is_file():
        print("Proofs/Layout/Gen.lean=%s" % golden)
    sys.exit()
assert sys.argv[1] == "create"
dest = Path(sys.argv[2])
shutil.rmtree(dest, ignore_errors=True)
shutil.copytree(".", dest, ignore=shutil.ignore_patterns(".lake"))
for flag, spec in zip(sys.argv[3::2], sys.argv[4::2]):
    assert flag == "--replace"
    path, source = spec.split("=", 1)
    shutil.copy2(source, dest / path)
'''
MOCK_FIXTURE_CHECK = '''#!/usr/bin/env bash
cmp "$MOCK_BASELINE/Proofs/Layout/Gen.lean" Proofs/Layout/Gen.lean || exit 1  # the public module
for root in Air2Lean ZigLean; do
  diff -qr "$MOCK_BASELINE/$root" "$root" >/dev/null || { echo %s; exit 1; }
done
'''
# A Python fixture check (mutate.sh runs it with python3): fails with the kill pattern of every
# mutation that names it when a translator source changed.
MOCK_FIXTURE_CHECK_PY = '''import filecmp, os, sys
def same(a, b):
    c = filecmp.dircmp(a, b)
    return not (c.left_only or c.right_only or c.diff_files or c.funny_files) and all(
        same(os.path.join(a, d), os.path.join(b, d)) for d in c.common_dirs)
if not same(os.path.join(os.environ["MOCK_BASELINE"], "Air2Lean"), "Air2Lean"):
    print(%r)
    sys.exit(1)
'''
VERSION_GATED = re.findall(r'([a-z]+):[0-9.,]+', re.search(r'^version_mutations="([^"]*)"$', SCRIPT, re.M).group(1))
# The mutations' fixture checks: script -> the kill patterns mutate.sh greps for, one per line (the
# mock of a script that several mutations name prints them all).
FIXTURE_CHECKS = {}
for _script, _pattern in re.findall(r"' check (tests/\S+)\s+'([^']*)'", SCRIPT.replace("\\\n", " ")):
    if _pattern not in FIXTURE_CHECKS.setdefault(_script, []):
        FIXTURE_CHECKS[_script].append(_pattern)


class MutationHarnessTests(unittest.TestCase):
    def run_fixture(self, shard, mode="detected", args=()):
        with tempfile.TemporaryDirectory(prefix="weak-cas-mutation-mock-") as temporary:
            work = Path(temporary) / "repo"
            work.mkdir()
            for relative in [*SOURCE_PATHS, *TREE_PATHS, "scripts/mutate.sh", "scripts/zig-default.sh",
                             "scripts/compat.py", "compatibility.json", "scripts/mutation-shards.txt",
                             "scripts/example-selection.sh"]:
                dest = work / relative
                dest.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(ROOT / relative, dest)
            for relative, text in [("scripts/check.sh", MOCK_CHECK), ("scripts/check-tree.py", MOCK_CHECK_TREE),
                                   *[(script, MOCK_FIXTURE_CHECK_PY % "\n".join(patterns) if script.endswith(".py")
                                      else MOCK_FIXTURE_CHECK % shlex.quote("\n".join(patterns)))
                                     for script, patterns in FIXTURE_CHECKS.items()]]:
                (work / relative).parent.mkdir(parents=True, exist_ok=True)
                (work / relative).write_text(text)
            for path in [*(ROOT / "examples").glob("*/*.zig"), *(ROOT / "examples").glob("*/zig-versions")]:
                dest = work / path.relative_to(ROOT)
                dest.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(path, dest)
            originals = {relative: (work / relative).read_bytes() for relative in SOURCE_PATHS}
            baseline = Path(temporary) / "baseline"
            shutil.copytree(work / "ZigLean", baseline / "ZigLean")
            shutil.copytree(work / "Air2Lean", baseline / "Air2Lean")
            shutil.copytree(work / "Proofs", baseline / "Proofs")
            tools = Path(temporary) / "mock-tools"
            tools.mkdir()
            # The mock translation is a pure function of the Zig source (mutate.sh aborts when a
            # mutation leaves every generated file unchanged): zig records the source, `lake exe
            # air2lean` writes it into the output as a Lean comment.
            (tools / "zig").write_text('#!/usr/bin/env bash\ncp "${@: -1}" "$ZIG_AIR_JSON_DIR/source.zig"\n')
            # The default example selection skips `asm` off x86_64, which would skip mutation (i)
            # on an arm64 host: pin the architecture so every shard runs all its mutations.
            (tools / "uname").write_text('#!/usr/bin/env bash\n[ "${1:-}" = -m ] && echo x86_64 || exec /usr/bin/uname "$@"\n')
            (tools / "lake").write_text('''#!/usr/bin/env bash
set -euo pipefail
if [ "$1" = exe ]; then
  air=$3
  out=
  while [ $# -gt 0 ]; do [ "$1" = -o ] && out=$2; shift; done
  { echo '/- mock translation'; cat "$air/source.zig"; echo '-/'; } > "$out"
  exit 0
fi
# A fixture checks a well-typed mutant after the translator has built successfully.
[ "$*" != "build -q air2lean" ] || exit 0
printf 'full-import:%s\n' "$*" >> "$MOCK_EVENTS"
if [ "$1" = build ] && ! diff -qr "$MOCK_BASELINE/ZigLean" ZigLean >/dev/null; then
  echo 'error: Fixture.lean:1:1: expected mock proof rejection'
  exit 1
fi
exit 0
''')
            (work / "scripts/diff.sh").write_text('''#!/usr/bin/env bash
set -euo pipefail
if [ "$MOCK_MODE" = host ]; then
  grep -qE 'golden of 0\\.15\\.2|mutated translator' Proofs/Layout/Gen.lean || exit 2
fi
if ! grep -qx baseline "$MOCK_EVENTS" 2>/dev/null; then  # the first run is the unmutated baseline
  echo baseline >> "$MOCK_EVENTS"
  echo 'TOTAL: mismatch=0'
  exit 0
fi
echo differential >> "$MOCK_EVENTS"
# The gate of check-tree.py check-models: a mutated Proofs/<Ex>/Gen.lean is declared with its
# original, and nothing else is. A mutation tree holds a fresh translation, with its own record.
if [ "$MOCK_MODE" = detected ] && [ "$PWD" -ef "$MOCK_BASELINE/../repo" ]; then
  first=$(printf '%s' "${AIR2LEAN_EXAMPLES:0:1}" | tr '[:lower:]' '[:upper:]')
  module="Proofs/$first${AIR2LEAN_EXAMPLES:1}/Gen.lean" declared=${AIR2LEAN_DIFF_MUTANT:-}
  # The copy holds only the modules that mutate.sh edits (SOURCE_PATHS): an absent one is unchanged.
  if [ ! -e "$module" ] && [ ! -e "$MOCK_BASELINE/$module" ] || cmp -s "$MOCK_BASELINE/$module" "$module"; then
    [ -z "$declared" ] || { echo "undue mutant: $declared"; exit 1; }
  else
    [ "${declared%%=*}" = "$module" ] && cmp "$MOCK_BASELINE/$module" "${declared#*=}" ||
      { echo "undeclared mutant: $module"; exit 1; }
  fi
fi
case "$MOCK_MODE" in
  missing-total) echo 'error: Fixture.lean:1:1: mock build failure'; exit 1 ;;
  signal) kill -TERM "$PPID"; exit 143 ;;
  no-evidence) echo 'TOTAL: mismatch=0'; exit 1 ;;
  *) echo 'TOTAL: mismatch=1'; exit 1 ;;
esac
''')
            for path in tools.iterdir():
                path.chmod(0o755)
            events = Path(temporary) / "events"
            env = dict(os.environ, PATH=str(tools) + os.pathsep + os.environ["PATH"],
                       AIR2LEAN_ZIG_AIR=str(tools / "zig"), AIR2LEAN_MUTATION_SHARD=str(shard),
                       AIR2LEAN_MUTATION_SHARDS="5", MOCK_MODE=mode, MOCK_EVENTS=str(events),
                       MOCK_BASELINE=str(baseline), TMPDIR=temporary)
            env.pop("AIR2LEAN_EXAMPLES", None)
            if mode == "host":
                env["AIR2LEAN_ZIG_VERSION"] = "0.15.2"
                env["AIR2LEAN_EXAMPLES"] = "layout"
                golden = work / "tests/golden/0.15.2/layout/Gen.lean"
                golden.parent.mkdir(parents=True)
                golden.write_bytes(originals["Proofs/Layout/Gen.lean"] + b"-- golden of 0.15.2\n")
            if shard is None:
                del env["AIR2LEAN_MUTATION_SHARD"], env["AIR2LEAN_MUTATION_SHARDS"]
            result = subprocess.run(["bash", "scripts/mutate.sh", *args], cwd=work, env=env,
                                    capture_output=True, text=True, timeout=10)
            for relative, source in originals.items():
                self.assertEqual((work / relative).read_bytes(), source, relative)
            return result, events.read_text().splitlines() if events.exists() else []

    def test_only_retains_baseline_and_cannot_narrow_a_shard(self):
        result, events = self.run_fixture(None, args=("--only", "au"))
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual([e for e in events if not e.startswith("full-import:")], ["baseline", "differential"])
        self.assertEqual(re.findall(r"^mutation \(([a-z]+)\): detected", result.stdout, re.M), ["au"])
        for shard, label in [(None, "zzz"), (None, "a\nb"), (1, "au")]:
            result, events = self.run_fixture(shard, args=("--only", label))
            self.assertEqual(result.returncode, 2)
            self.assertFalse(events)

    def test_other_version_uses_host_goldens_for_control_and_mutation(self):
        result, events = self.run_fixture(None, "host", ("--only", "aw"))
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual([e for e in events if not e.startswith("full-import:")], ["baseline", "differential"])
        self.assertIn("mutation (aw): detected", result.stdout)
        # A whole shard too: its in-place mutations run on the same models (run_fixture checks
        # that the committed ones are back at the end).
        result, _ = self.run_fixture(2, "host")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertLessEqual({"m", "n", "o"},
                             set(re.findall(r"^mutation \(([a-z]+)\): detected", result.stdout, re.M)))
        # Its fixture checks see the public modules, as the CI steps do (bc: a check on layout).
        result, _ = self.run_fixture(None, "host", ("--only", "bc"))
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("mutation (bc): detected", result.stdout)

    def test_all_five_shards_keep_baselines_and_proof_builds_full(self):
        for shard in range(1, 6):
            with self.subTest(shard=shard):
                result, events = self.run_fixture(shard)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                selected = (ROOT / "scripts/mutation-shards.txt").read_text().splitlines()[shard - 1].split()
                detected = re.findall(r'^mutation \(([a-z]+)\): detected', result.stdout, re.M)
                # A mutation of a rule the default version's AIR does not reach is skipped, never
                # run as a survivor (mutate.sh `version_mutations`).
                equivalent = re.findall(r'^mutation \(([a-z]+)\): skipped \(equivalent on Zig', result.stdout, re.M)
                self.assertLessEqual(set(equivalent), set(VERSION_GATED))
                self.assertEqual(set(detected) | set(equivalent), set(selected))
                self.assertIn("baseline", events)
                self.assertIn("differential", events)
                # Shard 2 contains differential and fixture checks. Every other shard
                # includes a proof-target mutation and its unmutated proof baseline.
                self.assertEqual(any(e.startswith("full-import:build") for e in events), shard != 2)

    def test_missing_total_is_rejected_and_restored(self):
        result, _ = self.run_fixture(1, "missing-total")
        self.assertEqual(result.returncode, 1)
        self.assertIn("no TOTAL line", result.stderr)
        self.assertNotIn("mutation (k): detected", result.stdout)

    def test_nonzero_exit_without_differential_evidence_is_rejected(self):
        result, _ = self.run_fixture(1, "no-evidence")
        self.assertEqual(result.returncode, 1)
        self.assertIn("mutation (k): NOT detected", result.stdout)

    def test_signal_restores_all_sources(self):
        result, _ = self.run_fixture(1, "signal")
        self.assertEqual(result.returncode, 143)
        self.assertIn("mutation interrupted by TERM", result.stderr)

    def test_mutate_does_not_edit_the_runtime_root(self):
        # The differential window builds the runtime root as committed: no import is cut out of
        # it (the proof-only modules are kept out by assurance/runtime-root.json instead).
        self.assertNotIn("ZigLean/Conc.lean", SCRIPT)
        self.assertNotIn("WeakCas", SCRIPT)

    def test_runtime_root_reaches_no_proof_only_module(self):
        result = subprocess.run([sys.executable, "-B", "scripts/lean-deps.py", "--runtime-root", "check"],
                                cwd=ROOT, capture_output=True, text=True, timeout=60)
        self.assertEqual(result.returncode, 0, result.stderr)


if __name__ == "__main__":
    unittest.main()
