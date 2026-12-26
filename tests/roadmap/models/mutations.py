#!/usr/bin/env python3
"""Mutants of the checks that EXT-04 rests on (docs/external-models.md, "Callback contracts").

`run WORK` elaborates each fixture against a mutated copy of one library module, which shadows its
original (`lean_mutant.shadow`; LEAN_PATH must reach the Lake libraries). The named theorems must fail
(`lean_mutant.reject`). A mutant that fails to build, or fails for another reason, aborts the run.
`--self-test` checks every anchor.
"""
from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from lean_mutant import build_gen, edit, reject, run as run_lean, shadow  # noqa: E402
from mutation_kill_log import killed as log_kill  # noqa: E402

LIB = ROOT / ".lake/build/lib/lean"
SELF = "tests/roadmap/models/mutations.py"
CHECK = "scripts/model-contracts.sh"
EXTERNAL = "ZigLean/External.lean"
RECORDED = "ZigLean/External/Recorded.lean"
OPEN = "  blk.live = true ∧ (blk.bytes.size = 0 ∨ blk.kind.accessLo t < blk.bytes.size)\n"

# name -> (module, edits, fixture, theorems that must fail)
MUTANTS = {
    # A claim of a dead block passes: a use after a free.
    "claim-of-dead-block": (EXTERNAL, [(OPEN, OPEN.replace("blk.live = true ∧ (", "True ∧ ("))], "Claim.lean",
                            ["freed", "dead"]),
    # A claim of another thread's `errno` cell passes: the owner's libc calls change it without an entry.
    "claim-of-foreign-errno": (EXTERNAL, [(OPEN, "  blk.live = true ∧ (True ∨ blk.kind.accessLo t < 0)\n")],
                               "Claim.lean", ["errno_store", "errno_libc", "errno_read"]),
    # An atomic read counts as a plain entry of a `recorded` model: it hides the race with an atomic write.
    "recorded-atomic-read": (RECORDED, [("Prop := k = .read ∨ k = .write\n", "Prop := k ≠ .atomicWrite\n")],
                             "Recorded.lean", ["atomicPeek_refused"]),
    # The evidence of a `recorded` model does not ask that the thread may access the bytes of its entries.
    "recorded-access-unchecked": (RECORDED, [
        ("""  access : ∃ blk, m.access ⟨some e.block, e.off⟩ e.len 1 = pure (e.block, blk, e.off) ∧
    (e.kind.isWrite = true → blk.kind ≠ .constGlobal)
""", "  access : True ∨ e.kind = .read\n"),
        ("""    obtain ⟨blk, ha, hw⟩ := c.access
    obtain ⟨blk', ha', -, hf⟩ := access_forms (fun b => (h.forms b).symm) h.current.symm ha
    exact ⟨blk', ha', fun hk => (blockForm_eq hf).2.1 ▸ hw hk⟩
""", "    exact c.access\n"),
        ("⟨blk, ?_, hw⟩", "?_"),
        ("""    exact access_of_live (p := ⟨some b, o⟩) rfl hb hl (Int.natCast_nonneg o)
      (by show (o : Int) + l ≤ _; omega) (Nat.mod_one _) (access_lo ha)
""", "    exact .inl trivial\n")], "Recorded.lean", ["peek_refused_at"]),
    # `readv`/`writev` do not read the base of an empty iovec, which the kernel copies.
    "iovec-empty-base-unread": ("ZigLean/Env/Linux.lean", [("loadDiscardBytes 8 8 (iovAt iov i)",
                                                           "loadDiscardBytes 0 1 (iovAt iov i)")], "Recorded.lean",
                                ["empty_base_writev", "empty_base_writev'", "empty_base_readv", "empty_base_readv'"]),
}


def mutated(name):
    module, edits, _, _ = MUTANTS[name]
    return edit((ROOT / module).read_text(encoding="utf-8"), edits, name)


def run(work):
    for name, (module, _, fixture, broken) in MUTANTS.items():
        target = Path(work) / "mutants" / name
        shadow(LIB, module, target)
        build_gen(name, target, module, mutated(name), work)
        # The fixtures import each other as `tests.roadmap.models.*`, built in WORK.
        rc, out = run_lean([HERE / fixture], target, work)
        reject(name, rc, out, HERE / fixture, broken)
        log_kill(SELF, name, CHECK)


def main(argv):
    if argv[1:] == ["--self-test"]:
        for name, (module, _, _, _) in MUTANTS.items():
            assert mutated(name) != (ROOT / module).read_text(encoding="utf-8"), name
        print(f"model mutant self-test: {len(MUTANTS)}")
    elif len(argv) == 3 and argv[1] == "run":
        run(argv[2])
    else:
        raise SystemExit("usage: mutations.py --self-test | run WORK")


if __name__ == "__main__":
    main(sys.argv)
