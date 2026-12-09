#!/usr/bin/env python3
"""Classification mutants of the retained pointer-value translation (`purity_mutants.py <work dir>`).

`address_read_pure` is the translation the translator wrote before `Func.ptrValueAt`
(`Air2Lean/Memory.lean`, docs/generated-code.md §Memory): `addrOfUnion`, whose pointer is read
out of an extern union local, classified pure (`Zig.Result`, `Zig.M`, `Zig.call`) while its
`@intFromPtr` still reads `Zig.Mem` (`Zig.callM … Zig.ptrAddr`). Lean must reject it inside
`addrOfUnion` and nowhere else (`scripts/lean_mutant.py`'s `reject`): a pure classification of an
address read cannot elaborate. Unlike `mutants.py`, whose mutants elaborate and are killed by the
native comparison, this mutant is killed by the elaboration. Run from the repository root with the
translator's Lean libraries built (check.sh does).
"""
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2] / "scripts"))
import lean_mutant  # noqa: E402
from mutation_kill_log import killed as log_kill  # noqa: E402

LIB = HERE.parents[2] / ".lake/build/lib/lean"

# name: (namespace, function, the pure classification's (old, new) edits inside the function)
MUTANTS = {
    "address_read_pure": ("PtrValues", "addrOfUnion", [
        ("def addrOfUnion (p0 : BitVec 64) : Zig.MemM (BitVec 64) := do",
         "def addrOfUnion (p0 : BitVec 64) : Zig.Result (BitVec 64) := do"),
        ("Zig.callR (Word.get_ptr", "Zig.call (Word.get_ptr"),
        (": Zig.MM addrOfUnionLocals", ": Zig.M addrOfUnionLocals"),
    ]),
}


def main():
    work = Path(sys.argv[1])
    for name, (ns, function, edits) in MUTANTS.items():
        source = (HERE / "LangLongTail" / f"{ns}.lean").read_text(encoding="utf-8")
        # The function's definition: from its `def` to its `zig_run` attribute.
        span = re.search(rf"^def {function} .*?^attribute \[zig_run\] {function}$", source, re.S | re.M)
        assert span, f"{name}: no definition of {function}"
        mutated = source[:span.start()] + lean_mutant.edit(span[0], edits, name) + source[span.end():]
        root = work / name / "LangLongTail"
        root.mkdir(parents=True, exist_ok=True)
        module = root / f"{ns}.lean"
        module.write_text(mutated, encoding="utf-8")
        rc, out = lean_mutant.run(["-R", root.parent, "-o", module.with_suffix(".olean"), module],
                                  root.parent, LIB)
        lean_mutant.reject(name, rc, out, module, [function])
        log_kill("tests/roadmap/lang-long-tail/purity_mutants.py", name, "tests/roadmap/lang-long-tail/check.sh")


if __name__ == "__main__":
    main()
