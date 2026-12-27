#!/usr/bin/env python3
"""A02 mutants of std's software SHA-2 (check.sh).

    mutations.py --self-test   every anchor is in the retained translation
    mutations.py run WORK      the mutants, written below WORK, must fail the proof

Each generated function (`init`, `hash`, `update`, `final`, `round` and its tail calls of about six rounds) has
its own theorem, in Proofs.lean, Stream.lean or Hash.lean. So one copy of the 0.17.1 translation carries one
fault in each of several functions of one of the modules, and that unchanged module must fail in exactly the theorems of
those functions: a mutant that passes, or an error elsewhere, is a finding. A loop's fault shows in its own
contract, or else in the function that enters it, so two faults of one theorem are in two copies.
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
LIMIT = "timeout|maximum recursion"

def number(change):
    """The replacement that changes the number between two groups."""
    return lambda match: f"{match[1]}{change(int(match[2]))}{match[3]}"


# The module that must fail and the faults of each copy: name -> (family member, function, its last text, the
# text in its place). The function is `init`, `hash`, `update`, `final`, a tail call `partN` of `round` or a loop `loopN` that
# fills its schedule, whose own theorem must fail, or `loopN in F`, a loop and the function that enters it, whose theorem
# must fail. The last text of a tail call is in its last round, so that
# the walk reaches the call of the next part, whose contract does not fit.
COPIES = [
    ("Proofs", {
        "state-not-added": ("256", "loop3513 in part3246", r"Zig.addWrap (i\d+) (i\d+)", r"Zig.addWrap \2 \2"),
        "big-sigma1-amount": ("256", "part2931", r"\(25 : BitVec 32\)", "(24 : BitVec 32)"),
        "big-sigma0-amount": ("256", "part2616", r"\(13 : BitVec 32\)", "(12 : BitVec 32)"),
        "ch-or": ("256", "part2353", r"&&&( i\d+\)\n.*\^\^\^)", r"|||\1"),
        "maj-and": ("256", "part2038", r"\|\|\|", "&&&"),
        "round-word-repeated": ("256", "part1723", r"(i2\.elem 4 \()(\d+)( )", number(lambda n: n - 1)),
        "sum-as-difference": ("256", "part1461", r"Zig\.addWrap", "Zig.subWrap"),
        "register-shifted": ("256", "part1146", r"\.elem 4 \(5 : BitVec 64\)", ".elem 4 (4 : BitVec 64)"),
        "small-sigma0-shift": ("256", "loop38", r"\(3 : BitVec 5\)", "(4 : BitVec 5)"),
        "constant-truncated": ("512", "part3692", r"(Zig\.addWrap i\d+ \()(\d{12,})( )",
                               number(lambda n: n % 2**32)),
        "big-sigma1-amount-512": ("512", "part3380", r"\(41 : BitVec 64\)", "(25 : BitVec 64)"),
        "block-word-unswapped": ("512", "loop7", r"Zig\.byteSwap (i\d+)", r"\1"),
        "block-index-fixed": ("256", "loop8", r"i6 \(·\.elem 4 (i\d+)\)", "i6 (·.elem 4 0)"),
        "schedule-lag": ("512", "loop46", r"\(15 : BitVec 64\)", "(14 : BitVec 64)"),
    }),
    ("Stream", {
        "buffer-not-emptied": ("256", "update", r"(Zig\.store \(α := BitVec 8\) 1 i\d+ \()0 ", r"\g<1>1 "),
        "extra-block-late": ("256", "final", r"(Zig\.lt false i\d+ \()8( : BitVec 8)", r"\g<1>7\2"),
        "total-length-lost": ("512", "update", r"Zig\.add false (i\d+) (i\d+)", r"Zig.add false \2 \2"),
        "length-byte-shift": ("512", "loop75 in final", r"(Zig\.shr false i\d+ \()8 ", r"\g<1>7 "),
    }),
    ("Stream", {
        "blocks-overlap": ("512", "loop83 in update", r"\(128 : BitVec 64\)", "(127 : BitVec 64)"),
        "digest-unswapped": ("256", "loop111 in final", r"Zig\.byteSwap (i\d+)", r"\1"),
        "short-buffer-flushed": ("256", "update", r"(Zig\.ge false i\d+ \()64 ", r"\g<1>63 "),
        "padding-mark": ("512", "final", r"(Zig\.store \(α := BitVec 8\) 1 i\d+ \()128 ", r"\g<1>64 "),
    }),
    ("Hash", {
        "init-word": ("256", "init", r"\(1779033703 : BitVec 32\)", "(1779033704 : BitVec 32)"),
        "init-buffer-defined": ("512", "init", r"\(Array\.replicate 128 \.undef\)",
                                "(Array.replicate 128 (Zig.Byte.int 0))"),
        "message-dropped": ("256", "hash", r"_update i2 p0", "_update i2 { p0 with len := 0 }"),
        "digest-into-state": ("512", "hash", r"_final i2 p1", "_final i2 i2"),
    }),
]


def mutate(copy):
    """(the translation with the faults of COPIES[copy], the declarations that must fail)."""
    text = (HERE / GEN).read_text(encoding="utf-8")
    broken = {}
    for name, (family, where, old, new) in COPIES[copy][1].items():
        function, _, entered = where.partition(" in ")
        entered = entered or function
        public = entered in ("init", "round", "update", "final", "hash")
        theorem = (f"init{family}_eq" if entered == "init" else  # Hash.lean states `init` as an equation
                   f"_root_.StdSha2.{entered}{family}_spec" if public else f"{entered}_spec")
        if function != entered or not public:
            function = f"{entered if public else 'round'}.{function}"
        start = re.search(rf"\ndef crypto_sha2_\w+__{family}_{re.escape(function)} ", text).start()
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


def refutations(output):
    """`output` without the messages that name a resource limit, also in a nested error on a later
    line. Such an error is no evidence: each theorem needs another one, an unsolved goal say."""
    messages = re.split(r"(?m)^(?=\S+\.lean:\d+:\d+: )", output)
    return "".join(m for m in messages if not re.search(LIMIT, m))


def main(argv):
    if argv[1:] == ["--self-test"]:
        for copy in range(len(COPIES)):
            mutate(copy)
        print(f"std-sha2 mutant self-test: {sum(len(faults) for _, faults in COPIES)}")
        return
    if len(argv) != 3 or argv[1] != "run":
        raise SystemExit("usage: mutations.py --self-test | run WORK")
    work = Path(argv[2])
    for copy, (module, _) in enumerate(COPIES):
        text, broken = mutate(copy)
        src, log = work / str(copy), work / f"{copy}.log"
        shutil.copytree(HERE / "StdSha2", src / "StdSha2")
        (src / GEN).write_text(text, encoding="utf-8")
        done = subprocess.run([sys.executable, "-B", "scripts/fixtures.py", "mutant", f"std-sha2-{copy}", "--src",
                               str(src), "--fails", f"StdSha2.{module}", "--messages", str(log)], cwd=ROOT, check=False)
        output = log.read_text(encoding="utf-8")
        failed, stray = error_decls(refutations(output), src / "StdSha2" / f"{module}.lean")
        if done.returncode or stray or failed != set(broken):
            sys.stderr.write(output[-4000:])
            raise SystemExit(f"std-sha2 mutants: errors in {sorted(failed)}, want {broken}; elsewhere {stray[:3]}")
        for theorem, name in broken.items():
            print(f"{name}: rejected, error in {theorem}")
            killed(SELF, name, CHECK)


if __name__ == "__main__":
    main(sys.argv)
