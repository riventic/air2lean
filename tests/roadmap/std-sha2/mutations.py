#!/usr/bin/env python3
"""A02 mutants of std's software SHA-2 (check.sh).

    mutations.py --self-test   every anchor is in the retained translation
    mutations.py run WORK      the mutants, written below WORK, must fail the proof

Proofs.lean has one theorem for each `round`. So one copy of the 0.17.1 translation carries one fault in each
of the two functions, and the unchanged Proofs.lean must fail in exactly the two theorems: a mutant that
passes, or an error elsewhere, is a finding.
"""
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.dont_write_bytecode = True
sys.path.insert(0, str(ROOT / "scripts"))
from lean_mutant import error_decls  # noqa: E402
from mutation_kill_log import killed  # noqa: E402

SELF = "tests/roadmap/std-sha2/mutations.py"
CHECK = "tests/roadmap/std-sha2/check.sh"
GEN = Path("StdSha2/Gen.lean")

def number(change):
    """The replacement that changes the number between two groups."""
    return lambda match: f"{match[1]}{change(int(match[2]))}{match[3]}"


# The faults of each copy: name -> (family member, function, its last text, the text in its place). The
# function is a loop of `round` or its last tail call, whose last text is in the last round.
LAST = {"256": "part3246", "512": "part4004"}
COPIES = [
    {
        "state-not-added": ("256", "loop3513", r"Zig.addWrap (i\d+) (i\d+)", r"Zig.addWrap \2 \2"),
        "big-sigma0-amount": ("512", LAST["512"], r"\(39 : BitVec 64\)", "(38 : BitVec 64)"),
    },
    {
        "big-sigma1-amount": ("256", LAST["256"], r"\(25 : BitVec 32\)", "(24 : BitVec 32)"),
        "maj-and": ("512", LAST["512"], r"\|\|\|", "&&&"),
    },
    {
        "ch-or": ("256", LAST["256"], r"&&&( i\d+\)\n.*\^\^\^)", r"|||\1"),
        "round-word-repeated": ("512", LAST["512"], r"(i2\.elem 8 \()(\d+)( )", number(lambda n: n - 1)),
    },
    {
        "register-shifted": ("256", LAST["256"], r"\.elem 4 \(5 : BitVec 64\)", ".elem 4 (4 : BitVec 64)"),
        "constant-truncated": ("512", LAST["512"], r"(Zig\.addWrap i\d+ \()(\d{12,})( )",
                               number(lambda n: n % 2**32)),
    },
    {
        "sum-as-difference": ("256", LAST["256"], r"Zig\.addWrap", "Zig.subWrap"),
        "big-sigma1-amount-512": ("512", LAST["512"], r"\(41 : BitVec 64\)", "(25 : BitVec 64)"),
    },
    {
        "small-sigma0-shift": ("256", "loop38", r"\(3 : BitVec 5\)", "(4 : BitVec 5)"),
        "block-word-unswapped": ("512", "loop7", r"Zig\.byteSwap (i\d+)", r"\1"),
    },
    {
        "block-index-fixed": ("256", "loop8", r"i6 \(·\.elem 4 (i\d+)\)", "i6 (·.elem 4 0)"),
        "schedule-lag": ("512", "loop46", r"\(15 : BitVec 64\)", "(14 : BitVec 64)"),
    },
]


def mutate(copy):
    """(the translation with the faults of COPIES[copy], the declarations that must fail)."""
    text = (HERE / GEN).read_text(encoding="utf-8")
    broken = {}
    for name, (family, function, old, new) in COPIES[copy].items():
        theorem = f"_root_.StdSha2.round{family}_spec"
        start = re.search(rf"\ndef crypto_sha2_\w+__{family}_round\.{function} ", text).start()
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
