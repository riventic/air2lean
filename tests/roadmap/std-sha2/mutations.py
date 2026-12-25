#!/usr/bin/env python3
"""A02 mutants of std's software SHA-2 (check.sh).

    mutations.py --self-test   every anchor is in the retained translation
    mutations.py run WORK      the mutants, written below WORK, must fail the proof

Each generated function (a loop, or a tail call of about six rounds) has its own theorem in Proofs.lean. So
one copy of the 0.17.1 translation carries one fault in each of several functions, and the unchanged
Proofs.lean must fail in exactly the theorems of those functions: a mutant that passes, or an error
elsewhere, is a finding. A loop's fault shows in the function that enters it, so faults of two loops of one
function are in two copies.
"""
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.dont_write_bytecode = True
sys.path[:0] = [str(ROOT / "scripts"), str(HERE)]
from lean_mutant import error_decls  # noqa: E402
from mutation_kill_log import killed  # noqa: E402
import proofs  # noqa: E402

SELF = "tests/roadmap/std-sha2/mutations.py"
CHECK = "tests/roadmap/std-sha2/check.sh"
GEN = Path("StdSha2/Gen.lean")

def number(change):
    """The replacement that changes the number between two groups."""
    return lambda match: f"{match[1]}{change(int(match[2]))}{match[3]}"


# The faults of each copy: name -> (function, where, its last text, the text in its place). The last text of a
# tail call is in its last round, so that the walk reaches the call of the next part, whose specification does
# not fit. `where` is `part K` (the K-th tail call from the end, whose theorem must fail), or a loop by its
# place in the function with the theorem that must fail: the last loop is in the last tail call, the others
# in `round`.
COPIES = [
    {
        "state-not-added": ("256", "loop 2", r"Zig.addWrap (i\d+) (i\d+)", r"Zig.addWrap \2 \2"),
        "big-sigma1-amount": ("256", "part 1", r"\(25 : BitVec 32\)", "(24 : BitVec 32)"),
        "big-sigma0-amount": ("256", "part 2", r"\(13 : BitVec 32\)", "(12 : BitVec 32)"),
        "ch-or": ("256", "part 3", r"&&&( i\d+\)\n.*\^\^\^)", r"|||\1"),
        "maj-and": ("256", "part 4", r"\|\|\|", "&&&"),
        "round-word-repeated": ("256", "part 5", r"(i2\.elem 4 \()(\d+)( )", number(lambda n: n - 1)),
        "sum-as-difference": ("256", "part 6", r"Zig\.addWrap", "Zig.subWrap"),
        "register-shifted": ("256", "part 7", r"\.elem 4 \(5 : BitVec 64\)", ".elem 4 (4 : BitVec 64)"),
        "small-sigma0-shift": ("256", "loop 1", r"\(3 : BitVec 5\)", "(4 : BitVec 5)"),
        "constant-truncated": ("512", "part 1", r"(Zig\.addWrap i\d+ \()(\d{12,})( )",
                               number(lambda n: n % 2**32)),
        "big-sigma1-amount-512": ("512", "part 2", r"\(41 : BitVec 64\)", "(25 : BitVec 64)"),
        "block-word-unswapped": ("512", "loop 0", r"Zig\.byteSwap (i\d+)", r"\1"),
    },
    {
        "block-index-fixed": ("256", "loop 0", r"i6 \(·\.elem 4 (i\d+)\)", "i6 (·.elem 4 0)"),
        "schedule-lag": ("512", "loop 1", r"\(15 : BitVec 64\)", "(14 : BitVec 64)"),
    },
]


def mutate(copy):
    """(the translation with the faults of COPIES[copy], the declarations that must fail)."""
    text = retained = (HERE / GEN).read_text(encoding="utf-8")
    broken = {}
    for name, (family, where, old, new) in COPIES[copy].items():
        sub = proofs.member(retained, family)
        parts = re.findall(r"theorem (part\d+)_spec", sub["PARTS"])
        kind, k = where.split()
        function = parts[int(k)] if kind == "part" else f"loop{sub[f'L{k}']}"
        theorem = f"{function}_spec" if kind == "part" else f"{parts[0]}_spec" if k == "2" else \
            f"_root_.StdSha2.round{family}_spec"
        start = text.index(f"\ndef {sub['R']}.{function} ")
        end = text.index("\n\n", start)
        body = text[start:end]
        at = [match.start() for match in re.finditer(old, body)]
        if not at:
            raise SystemExit(f"{name}: mutation anchor not found in {function}: {old!r}")
        body = body[:at[-1]] + re.sub(old, new, body[at[-1]:], count=1)
        if theorem in broken:
            raise SystemExit(f"{name}: {theorem} has two faults, {broken[theorem]} too")
        text = text[:start] + body + text[end:]
        broken[theorem] = name
    return text, broken


def main(argv):
    if argv[1:] == ["--self-test"]:
        for copy in range(len(COPIES)):
            mutate(copy)
        print(f"std-sha2 mutant self-test: {sum(map(len, COPIES))}")
        return
    if len(argv) != 3 or argv[1] != "run":
        raise SystemExit("usage: mutations.py --self-test | run WORK")
    work = Path(argv[2])
    for copy in range(len(COPIES)):
        text, broken = mutate(copy)
        src, log = work / str(copy), work / f"{copy}.log"
        shutil.copytree(HERE / "StdSha2", src / "StdSha2")
        (src / GEN).write_text(text, encoding="utf-8")
        done = subprocess.run([sys.executable, "-B", "scripts/fixtures.py", "mutant", f"std-sha2-{copy}", "--src",
                               str(src), "--fails", "StdSha2.Proofs", "--messages", str(log)], cwd=ROOT, check=False)
        output = log.read_text(encoding="utf-8")
        failed, stray = error_decls(output, src / "StdSha2" / "Proofs.lean")
        if done.returncode or stray or failed != set(broken) or re.search("timeout|maximum recursion", output):
            sys.stderr.write(output[-4000:])
            raise SystemExit(f"std-sha2 mutants: errors in {sorted(failed)}, want {broken}; elsewhere {stray[:3]}")
        for theorem, name in broken.items():
            print(f"{name}: rejected, error in {theorem}")
            killed(SELF, name, CHECK)


if __name__ == "__main__":
    main(sys.argv)
