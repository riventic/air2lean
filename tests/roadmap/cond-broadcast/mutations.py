#!/usr/bin/env python3
"""C14 mutants of the broadcast clients (`handoffAll` of `examples/threadsync` and `examples/sync`,
and `gatePair` of `examples/sync`).

`run` builds, per client and mutant, a check tree (scripts/check-tree.py) with one mutated copy of
the committed translation in place of the client's `Gen.lean`, and builds the client's proofs
there with Lake (so the precompiled `fsym` engine runs as in the real build). The mutant must be
valid Lean on which the contract proofs of the sync objects still build (`imports`: the mutant
changes only the client), and the client's module must fail: Lake's failed targets are that
module alone, every error lies in its source, and each theorem the mutant must break contains
one. A mutant that still builds, or fails elsewhere, aborts the run: a survivor is a finding. Only
a rejected mutant reports its kill. `--self-test` checks every anchor.

The `handoffAll` clients have one waiter (the main thread), so `broadcast-is-signal` is a program
that is still correct: its kill is that the client's proof has no `signal` there, not a wrong
result. `threadsync`'s walk `producerAll_spec` has no rule for one (it is proved from
`CondImpl.broadcast_wp` alone); `sync`'s `handoffAll` has no walk of its own but the code
structure `allCode`, whose producer equation states the contract's `broadcast` as the wake-up.
`broadcast-dropped` is a wrong program (a lost wake-up: the main thread can wait for good), which
the proof and the kernel-computed run `handoffAll_completes` both reject. `gatePair` has two
waiters, so its `gate-broadcast-is-signal` is a wrong program: the kernel-computed run
`gatePair_completes` puts both waiters to sleep before the gate opens, and the signal wakes one;
the proof for every schedule rejects it too (the code structure `code`, whose `gateOpen` equation
states the contract's `broadcast`).
"""
from pathlib import Path
import re
import subprocess
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from lean_mutant import edit, error_decls  # noqa: E402
from mutation_kill_log import killed as log_kill  # noqa: E402

# A client: its committed translation, the translated function that calls the broadcast (`fn`),
# its proof module, the contract proofs of its sync objects (they must build on every mutant), the
# translated names of the condition's broadcast and signal, and the declarations that prove the
# broadcasting function (`proof`: a walk; or the code structure with its code equation, which a
# failed equation leaves undefined, and the theorems that are its results). `names` gives the
# client's name of each of its mutants of `MUTANTS` (the names assurance/mutation-map.json
# designates) and the declarations the mutant must break besides `proof`.
CLIENTS = [
    {"gen": "Proofs/Threadsync/Gen.lean", "fn": "producerAll", "client": "Proofs.Threadsync.Handoff",
     "imports": ["Proofs.Threadsync.Cond", "Proofs.Threadsync.Event"],
     "broadcast": "Thread_Condition_broadcast", "signal": "Thread_Condition_signal",
     "proof": ["producerAll_spec"],
     "names": {"is-signal": ("broadcast-is-signal", []),
               "dropped": ("broadcast-dropped", ["handoffAll_completes"])}},
    {"gen": "Proofs/Sync/Gen.lean", "fn": "producerAll", "client": "Proofs.Sync.Handoff",
     "imports": ["Proofs.Sync.Cond", "Proofs.Sync.Event"],
     "broadcast": "Io_Condition_broadcast", "signal": "Io_Condition_signal",
     "proof": ["allCode", "handoffAll_spec", "handoffAll_safe"],
     "names": {"is-signal": ("io-broadcast-is-signal", []),
               "dropped": ("io-broadcast-dropped", ["handoffAll_completes"])}},
    # Two waiters: under the schedule of `gatePair_completes` both sleep before the gate opens,
    # and a signal wakes one of them, so `main`'s join waits for good (a deadlock). The code
    # structure `code` states the contract's `broadcast` in `gateOpen`'s equation.
    {"gen": "Proofs/Sync/Gen.lean", "fn": "gateOpen", "client": "Proofs.Sync.Gate",
     "imports": ["Proofs.Sync.Cond"],
     "broadcast": "Io_Condition_broadcast", "signal": "Io_Condition_signal",
     "proof": ["code", "gatePair_spec", "gatePair_safe"],
     "names": {"is-signal": ("gate-broadcast-is-signal", ["gatePair_completes"])}},
]

# mutant -> what replaces the line of the broadcast `b` given the signal `s`.
MUTANTS = {
    # The function signals instead of broadcasting.
    "is-signal": lambda line, b, s: line.replace(b, s),
    # The function wakes no waiter: under the schedule of `handoffAll_completes` the main thread
    # sleeps and is never woken.
    "dropped": lambda line, b, s: "",
}
# Lake prints a Lean error as `error: FILE:LINE:COL: message`; lean_mutant reads `FILE:LINE:COL: error`.
LAKE_ERROR = re.compile(r"^error: (\S+?):(\d+):(\d+): ", re.M)


def lake(tree, targets):
    done = subprocess.run(["lake", "build", *targets], cwd=tree, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, check=False)
    return done.returncode, done.stdout


def block(source, fn):
    """A translated function's declarations: from its `<fn>Locals` structure to the
    `attribute [zig_run]` line that ends with its name."""
    found = re.search(rf"^structure {fn}Locals where\n(?:.*\n)*?attribute \[zig_run\] .*\b{fn}\n",
                      source, re.M)
    if found is None:
        raise SystemExit(f"no declarations of {fn} in the translation")
    return found[0]


def mutants():
    """(client, name, mutated translation, declarations that must fail) of every mutant."""
    for client in CLIENTS:
        source = (ROOT / client["gen"]).read_text(encoding="utf-8")
        # The one call of the broadcast in the client's function; the numbers of the temporaries
        # are the translator's, so the line is found by its shape.
        decls = block(source, client["fn"])
        call = re.compile(
            rf"^ *let _i\d+ ← Zig\.callC \({client['broadcast']}(?: i\d+)+\)\n", re.M)
        lines = call.findall(decls)
        if len(lines) != 1:
            raise SystemExit(f"{client['gen']}: {len(lines)} calls of {client['broadcast']} in "
                             f"{client['fn']}, expected one")
        for mutant, (name, broken) in client["names"].items():
            mutated = MUTANTS[mutant](lines[0], client["broadcast"], client["signal"])
            changed = decls.replace(lines[0], mutated)
            yield client, name, edit(source, [(decls, changed)], name), [*client["proof"], *broken]


def run(work):
    work = Path(work)
    for client, name, text, broken in mutants():
        module = client["client"]
        module_source = ROOT / (module.replace(".", "/") + ".lean")
        mutated = work / f"{name}.Gen.lean"
        mutated.write_text(text, encoding="utf-8")
        tree = ROOT / ".lake/check-tree" / f"cond-broadcast-{name}"
        subprocess.run([sys.executable, "-B", str(ROOT / "scripts/check-tree.py"), "create", str(tree),
                        "--replace", f"{client['gen']}={mutated}"], cwd=ROOT, check=True)
        # One build: a contract proof that fails is among Lake's failed targets (an invalid mutant).
        rc, out = lake(tree, [*client["imports"], module])
        failed = re.search(r"^Some required targets logged failures:\n((?:- .*\n?)*)", out, re.M)
        failed = {line[2:].strip() for line in failed.group(1).splitlines()} if failed else set()
        decls, stray = error_decls(LAKE_ERROR.sub(r"\1:\2:\3: error: ", out), module_source)
        problems = []
        if rc == 0:
            problems.append("the client's proofs still build")
        elif failed != {module}:
            problems.append(f"failed targets {sorted(failed)}, not {module} alone")
        if stray:
            problems.append(f"errors outside {module_source.name}: {stray[:3]}")
        if sorted(decls) != sorted(broken):
            problems.append(f"errors in {sorted(decls)}, expected in {sorted(broken)}")
        if problems:
            sys.stderr.write(out[-4000:])
            raise SystemExit(f"{name}: SURVIVED or rejected for another reason: " + "; ".join(problems))
        print(f"{name}: rejected, errors in {sorted(decls)}")
        log_kill("tests/roadmap/cond-broadcast/mutations.py", name, "tests/roadmap/cond-broadcast/check.sh")


def main(argv):
    if argv[1:] == ["--self-test"]:
        count = 0
        for client, name, text, _ in mutants():
            assert text != (ROOT / client["gen"]).read_text(encoding="utf-8"), name
            count += 1
        assert count == sum(len(client["names"]) for client in CLIENTS), count
        print(f"cond-broadcast mutant self-test: {count}")
    elif len(argv) == 3 and argv[1] == "run":
        run(argv[2])
    else:
        raise SystemExit("usage: mutations.py --self-test | run WORK")


if __name__ == "__main__":
    main(sys.argv)
