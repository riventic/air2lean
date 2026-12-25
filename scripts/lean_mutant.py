#!/usr/bin/env python3
"""Helpers of fixture-local Lean mutants (Q02, docs/mutation-map.md).

A fixture's `mutations.py` applies one well-typed change to a retained Lean file (`edit`), builds
the copy and runs the fixture's own check on it with `lean`. The mutant is killed only for the
right reason: `lean` fails, every error lies in the checked file and the declarations that contain
the errors (`error_decls`) include the ones the mutant must break, or the run's output carries the
check's own failure message. A mutant that still passes, or fails elsewhere (an import, a syntax or
type error of the copy), is no kill: `reject` exits with the finding.
"""
import os
from pathlib import Path
import re
import subprocess
import sys

sys.dont_write_bytecode = True
ERROR = re.compile(r"^(?P<file>[^\s:][^:]*):(?P<line>\d+):\d+: error", re.M)
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:private |protected |partial |noncomputable )*(?:theorem|lemma|def|instance|abbrev)\s+([^\s:({\[]+)")

# The lines that can stand before the declaration in its command.
PREFIX = re.compile(r"/--|@\[|set_option .* in$")


def edit(text, edits, name):
    """TEXT with each (old, new) of EDITS applied; each `old` occurs exactly once."""
    for old, new in edits:
        if text.count(old) != 1:
            raise SystemExit(f"{name}: mutation anchor not found exactly once: {old!r}")
        text = text.replace(old, new)
    return text


def lean_command():
    """The Lean command of the fixture checks: AIR2LEAN_LEAN, else `lake env lean`."""
    return [os.environ["AIR2LEAN_LEAN"]] if os.environ.get("AIR2LEAN_LEAN") else ["lake", "env", "lean"]


def run(args, *dirs):
    """Run `lean ARGS` with the DIRS first on LEAN_PATH; return (returncode, stdout and stderr)."""
    env, command = dict(os.environ), lean_command()
    if dirs and command[:2] == ["lake", "env"]:
        # `lake env` puts the workspace before an inherited LEAN_PATH, so the DIRS go in after it.
        command = ["lake", "env", "sh", "-c", 'LEAN_PATH="$0:$LEAN_PATH" exec lean "$@"',
                   os.pathsep.join(map(str, dirs))]
    elif dirs:
        env["LEAN_PATH"] = os.pathsep.join([*map(str, dirs), *filter(None, [env.get("LEAN_PATH")])])
    done = subprocess.run(command + [str(a) for a in args], env=env, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False)
    return done.returncode, done.stdout


def shadow(lib, source, target):
    """Make TARGET the tree LIB of built modules without the outputs of the module SOURCE, for
    `build_gen` to add them: Lean takes all modules of one package from the first directory of
    LEAN_PATH that has it. Everything beside the path to SOURCE is a link."""
    source, here = Path(source), Path(".")
    for part in source.parts:
        (target / here).mkdir(parents=True, exist_ok=True)
        for entry in (lib / here).iterdir():
            if here == Path(".") and entry.name.split(".")[0] != part:
                continue  # another package
            if entry.name != part and (entry.is_dir() or entry.name.split(".")[0] != source.stem
                                       or here != source.parent):
                (target / here / entry.name).symlink_to(entry)
        here /= part


def build_gen(name, target, gen, text, work):
    """Write the mutated translation TEXT to TARGET/GEN and build its olean there (the other
    modules' oleans come from WORK on LEAN_PATH); an invalid mutant aborts the run."""
    (target / gen).parent.mkdir(parents=True, exist_ok=True)
    (target / gen).write_text(text, encoding="utf-8")
    rc, out = run(["-R", target, "-o", (target / gen).with_suffix(".olean"), target / gen], target, work)
    if rc != 0:
        sys.stderr.write(out[-4000:])
        raise SystemExit(f"{name}: the mutated translation does not build (an invalid mutant)")


def negated_run(source, name, target, prefix=""):
    """Write to TARGET a copy of the module SOURCE of kernel-computed runs whose one theorem is the
    negation of the run NAME, and return its path: over a mutant that changes the run it elaborates.
    (A check that the run fails would say less, and a failed kernel evaluation takes several times the
    memory.) PREFIX is what the statement starts with that stays outside the negation (a `letI`)."""
    blocks = Path(source).read_text(encoding="utf-8").split("\n\n")
    theorem = re.compile(r"^theorem (\w+)", re.M)
    text = "\n\n".join(b for b in blocks if set(theorem.findall(b)) <= {name})
    head = re.search(rf"^theorem {re.escape(name)}\s*:\s*{re.escape(prefix)}\s*", text, re.M)
    if not head:
        raise SystemExit(f"{name}: no such run in {source}")
    start, end = head.end(), text.index(" := by\n", head.end())
    copy = Path(target) / Path(source).name
    copy.write_text(f"{text[:start]}¬ ({text[start:end]}){text[end:]}", encoding="utf-8")
    return copy


def other_outcome(name, source, broken, target, prefix=""):
    """Fail unless the run BROKEN of SOURCE has another outcome over the mutant NAME built in TARGET."""
    rc, out = run([negated_run(source, broken, target, prefix)], target)
    if rc != 0:
        sys.stderr.write(out[-4000:])
        raise SystemExit(f"{name}: SURVIVED: no proof that {broken} has another outcome")
    print(f"{name}: {broken} has another outcome")


def error_decls(output, source):
    """(declarations of SOURCE that contain an error, errors reported in another file). An error at the
    start of a command (its doc comment, say) belongs to the declaration that follows."""
    source = Path(source)
    lines = source.read_text(encoding="utf-8").splitlines()
    decls, stray = set(), []
    for match in ERROR.finditer(output):
        if Path(match["file"]).name != source.name:
            stray.append(match[0])
            continue
        at = int(match["line"]) - 1
        for number in range(at, len(lines)) if PREFIX.match(lines[at]) else range(at, -1, -1):
            hit = DECL.match(lines[number])
            if hit:
                decls.add(hit[1])
                break
    return decls, stray


def reject(name, rc, output, source, broken):
    """Fail unless the run (RC, OUTPUT) rejected mutant NAME for the right reason: Lean failed, no
    error lies outside SOURCE and every declaration of SOURCE in BROKEN has an error."""
    decls, stray = error_decls(output, source)
    problems = []
    if rc == 0:
        problems.append("the check still passes")
    if stray:
        problems.append(f"errors outside {Path(source).name}: {stray[:3]}")
    missing = sorted(set(broken) - decls)
    if missing:
        problems.append(f"no error in {missing} (errors in {sorted(decls)})")
    if problems:
        sys.stderr.write(output[-4000:])
        raise SystemExit(f"{name}: SURVIVED or rejected for another reason: " + "; ".join(problems))
    print(f"{name}: rejected, errors in {sorted(decls)}")
