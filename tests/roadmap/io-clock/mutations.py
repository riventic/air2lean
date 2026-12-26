#!/usr/bin/env python3
"""E03 mutants of std's clock path (check.sh).

`run ROOT` makes one change per mutant. A change of the retained 0.17.1 translation
(`IoClock/V0_17_1/Gen.lean`) must give the named run of `Runs.lean` another outcome: the kernel proves
the negation of its theorem. The named declaration of `Clock.lean` or `Threads.lean` must fail too
(scripts/lean_mutant.py). It is left out where the failed proof only runs out of heartbeats, which
says nothing. A change of the clock rules (`ZigLean/Sep/Os/EnvClock.lean`) must break that module.
ROOT holds the sources and the built modules (`ROOT/IoClock`).
`--self-test` checks every anchor.
"""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from lean_mutant import build_gen, edit, reject, run, shadow  # noqa: E402
from mutation_kill_log import killed  # noqa: E402

AWAKE = "| .awake => (do\n        pure (.br1 os_linux_clockid_t."
SUM = "let i8 ← Zig.add true i4 "
# name -> (the function, (anchor, replacement), the run of Runs.lean with another outcome, the
# module and its declaration that must fail)
MUTANTS = {
    # The slot answers `awake` with a clock that can be set back.
    "awake-reads-wall-clock": (
        "Io_Threaded_clockToPosix", (AWAKE + "MONOTONIC", AWAKE + "REALTIME"), "threaded_awake", None),
    # Two reads in one second then look like one.
    "nanoseconds-dropped": (
        "Io_Threaded_nanosecondsFromPosix", (SUM + "i7", "let i8 ← pure i4"), "threaded_awake",
        ("Clock", "nowPosix_ct")),
    # The nanoseconds of the `timespec` are a second or more.
    "nanoseconds-past-a-second": (
        "Io_Threaded_nanosecondsFromPosix", (SUM + "i7", SUM + "(i7 + 1000000000)"),
        "threaded_awake", ("Clock", "nowPosix_ct")),
    # The duration is from the later read to the earlier one: the clock runs backwards for the client.
    "duration-reversed": (
        "Io_Timestamp_durationTo", ("Zig.sub true i4 i5", "Zig.sub true i5 i4"),
        "elapsed_awake", ("Clock", "elapsed_spec")),
    # The second read is of the wall clock.
    "until-now-reads-wall-clock": (
        "Io_Timestamp_untilNow", ("Io_Clock_now p2 p1", "Io_Clock_now Io_Clock.real p1"),
        "raw_awake", None),
    # The client calls the slot after `now`.
    "now-wrong-entry": (
        "Io_Clock_Timestamp_now", ("(·.add 704)", "(·.add 712)"), "elapsed_awake", ("Clock", "elapsed_spec")),
    # Both threads write the first result: a data race.
    "laps-one-result": (
        "laps", ("let i15 ← pure (p0, i2, i5)", "let i15 ← pure (p0, i2, i3)"), "laps_awake",
        ("Threads", "laps_wp")),
    # `main` reads the second result before that thread has ended.
    "laps-one-join": ("laps", ("let _i28 ← Zig.joinC v14\n", ""), "laps_awake", ("Threads", "laps_wp")),
}

SELF = "tests/roadmap/io-clock/mutations.py"
CHECK = "tests/roadmap/io-clock/check.sh"
GEN = Path("IoClock/V0_17_1/Gen.lean")
RULES = Path("ZigLean/Sep/Os/EnvClock.lean")
# A `timespec` whose nanoseconds are not below one second is no reading (`toNat_nsecOf`), and no store
# of the host's row (`clockRead_eq`).
NSEC = ("BitVec.ofNat 64 (v % 1000000000)", "BitVec.ofNat 64 v")
# A thread that shares the clock would know that nobody read since its own last reading.
NEWEST = ("⟪n ≤ i ∧ v = env.clock k i⟫ ⋆ clockAtLeast", "⟪n = i ∧ v = env.clock k i⟫ ⋆ clockAtLeast")
RULE_MUTANTS = {
    "timespec-not-normalized": (NSEC, ["Os.toNat_nsecOf", "Os.clockRead_eq"]),
    "shared-read-is-newest": (NEWEST, ["FTotalTriple.readClock_shared"]),
}


def mutants():
    text = (HERE / GEN).read_text(encoding="utf-8")
    for name, (function, change, broken, code) in MUTANTS.items():
        start = text.index(f"def {function} ")
        end = text.index("\n\n", start)
        yield name, text[:start] + edit(text[start:end], [change], name) + text[end:], broken, code


def negated_run(target, name):
    """A copy of Runs.lean whose one run is the negation of the run NAME."""
    blocks = (HERE / "IoClock/V0_17_1/Runs.lean").read_text(encoding="utf-8").split("\n\n")
    text = "\n\n".join(b for b in blocks if "decide +kernel" not in b or f"theorem {name} " in b)
    start = text.index(f"theorem {name} :") + len(f"theorem {name} :")
    end = text.index(" := by", start)
    source = target / "Runs.lean"
    source.write_text(f"{text[:start]} ¬ ({text[start:end]}){text[end:]}", encoding="utf-8")
    return source


def rules_mutants():
    text = (ROOT / RULES).read_text(encoding="utf-8")
    for name, (change, broken) in RULE_MUTANTS.items():
        yield name, edit(text, [change], name), broken


def main(argv):
    if argv[1:] == ["--self-test"]:
        print(f"io-clock mutant self-test: {len(list(mutants())) + len(list(rules_mutants()))}")
    elif len(argv) == 3 and argv[1] == "run":
        lib = Path(argv[2])
        for name, text, broken, code in mutants():
            target = lib.parent / name
            shadow(lib, GEN, target)
            build_gen(name, target, GEN, text, target)
            rc, out = run([negated_run(target, broken)], target)
            if rc != 0:
                sys.stderr.write(out[-4000:])
                raise SystemExit(f"{name}: SURVIVED: no proof that {broken} has another outcome")
            print(f"{name}: {broken} has another outcome")
            if code:
                module, declaration = code
                source = lib / f"IoClock/V0_17_1/{module}.lean"
                reject(name, *run([source], target), source, [declaration])
            killed(SELF, name, CHECK)
        for name, text, broken in rules_mutants():
            source = lib.parent / RULES.name
            source.write_text(text, encoding="utf-8")
            reject(name, *run([source]), source, broken)
            killed(SELF, name, CHECK)
    else:
        raise SystemExit("usage: mutations.py --self-test | run ROOT")


if __name__ == "__main__":
    main(sys.argv)
