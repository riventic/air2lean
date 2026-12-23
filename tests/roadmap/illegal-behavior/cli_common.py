"""The CLI plumbing of shift_cli.py and operand_cli.py: hand-made AIR edits run through the
translator, once per supported version.

A case is `(function, edits, message, accepted)`: the committed export of `function` with the
`edits` applied (each a function of the decoded JSON) is rejected with `message` in the
diagnostics, or, when `message` is None, translates to text that contains `accepted`
(without the instruction of an error, `unsited`).
Never builds or invokes compilers.
"""
import json
import re
from pathlib import Path
import subprocess
import sys
import tempfile

VERSIONS = ["0.17.1", "0.16.0", "0.15.2", "0.14.1"]


def default_binary(here):
    """The translator named by argv[1], else the built one of the repository."""
    return Path(sys.argv[1] if len(sys.argv) > 1 else here.parents[2] / ".lake/build/bin/air2lean")


def translator(binary, stem, args):
    """`translate(name, doc)`: the translator's result and output for the one function `doc`
    of the export `<stem>.<name>.json`, with the translator arguments `args`."""
    def translate(name, doc):
        with tempfile.TemporaryDirectory(prefix=f"air2lean-{stem}-cli-") as d:
            air = Path(d) / "air"
            air.mkdir()
            (air / f"{stem}.{name}.json").write_text(json.dumps(doc))
            out = Path(d) / "Gen.lean"
            out.write_text("sentinel\n")
            result = subprocess.run([str(binary), str(air), "-o", str(out), *args], text=True,
                                    capture_output=True, check=False, timeout=60)
            return result, out.read_text()
    return translate


def load(here, directory, version, stem, name):
    """The committed export of the function `name`."""
    return json.loads((here / directory / version / f"{stem}.{name}.json").read_text())


def check_case(translate, name, case, doc, message, accepted):
    """Assert the accepted or rejected outcome of the translation of `doc`, the function `name`;
    `case` labels a failure."""
    result, gen = translate(name, doc)
    if message is None:
        assert result.returncode == 0 and accepted in unsited(gen), (case, result.stderr, gen)
    else:
        assert result.returncode == 1 and message in result.stderr, (case, result.stderr)
        assert gen == "sentinel\n", "a rejected input replaced the output"


def unsited(gen):
    """The generated text `gen` with every error's instruction (`Zig.Error.site`) left out."""
    return re.sub(r"\(\.site \w+ \d+ (\.\w+)\)", r"\1", gen)


def insts(body):
    """Every instruction of `body`, nested ones included."""
    for inst in body:
        yield inst
        for key in ("body", "then", "else"):
            yield from insts(inst.get(key, []))
