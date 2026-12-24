#!/usr/bin/env python3
"""Which float operations a stock Zig build always computes by the compiler_rt helper.

`probe.zig` has one function per operation, format and operand pattern. For every build
(`BUILDS`: backend, target, Zig version, the four build modes) this script compiles it and reads the
code. An operation has one route (`one`) only on positive evidence: in every build mode and in every
pattern the function calls the helper. Everything else is `differ`, with the first pattern that has no
such call: LLVM folds a known operand, rewrites the operation to another helper, or the target has an
instruction for it.

    probe.py --out FILE [--zig VERSION=PATH]...    write the record (record.txt)
    probe.py --check [--zig VERSION=PATH]...       compare it with record.txt
    probe.py --self-test

A stock Zig is looked up in ~/.cache/air2lean/host-<version>/zig unless `--zig` names it. The record
is checked against the translator's table (`Air2Lean.Dialect.helperOnly`) by Routes.lean. Nothing
runs: the evidence is the generated code. The self-hosted x86_64 backend has no assembly output, so
its object file is read with `objdump -tdr`.
"""
import argparse
import concurrent.futures
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
RECORD = HERE / "record.txt"
VERSIONS = ("0.14.1", "0.15.2", "0.16.0", "0.17.1")
MODES = ("Debug", "ReleaseSafe", "ReleaseFast", "ReleaseSmall")
LLVM_TARGETS = ("x86_64-linux", "aarch64-linux", "aarch64-macos", "s390x-linux", "mips64-linux",
                "wasm32-wasi", "wasm32-freestanding")
BUILDS = [("stage2_llvm", target, version) for target in LLVM_TARGETS for version in VERSIONS] + \
    [("stage2_x86_64", "x86_64-linux", version) for version in VERSIONS]

# The helper of each operation, without leading underscores. `f80`/`f128` helpers have several
# names (`fmaq` before 0.17, `fmaf128` from it, `fmal` where `long double` is the format).
HELPERS = {
    "mul_80": r"mulxf3", "mul_128": r"multf3", "div_80": r"divxf3", "div_128": r"divtf3",
    "conv16_80": r"truncxfhf2", "conv16_128": r"trunctfhf2",
    "mulAdd_16": r"fmah", "mulAdd_32": r"fmaf", "mulAdd_64": r"fma",
    **{f"{op}_{bits}": names for op, base in (("mulAdd", "fma"), ("rem", "fmod"), ("sqrt", "sqrt"),
                                             ("floor", "floor"), ("ceil", "ceil"), ("trunc", "trunc"))
       for bits, names in ((80, f"{base}[xl]"), (128, f"{base}(?:q|l|f128)"))},
}
# A label that starts no function.
LOCAL = re.compile(r"^(?:\.?L(?:BB|tmp|CPI|JTI|func_|loh|str|debug)|\$|\.?Ltmp|__anon)")
LABEL = re.compile(r'^(?:"([^"]+)"|([^\s:"]+)):')
ALIAS = re.compile(r'^\s*(?:\.set\s+)?(?:"([^"]+)"|([\w.$]+))\s*[=,]\s*(?:"([^"]+)"|([\w.$]+))\s*$')
COMMENT = {"x86_64": "#", "aarch64": "//", "s390x": "#", "mips64": "#", "wasm32": "#"}


def references(text, target):
    """label -> the symbols that its instructions name, from an assembly listing."""
    comment = ";" if target == "aarch64-macos" else COMMENT[target.split("-")[0]]
    out, alias, current = {}, {}, None
    for line in text.splitlines():
        line = line.split(comment)[0].rstrip()
        if not line:
            continue
        label = LABEL.match(line)
        if label:
            name = label[1] or label[2]
            if not LOCAL.match(name):
                current = out.setdefault(name, [])
            continue
        named = ALIAS.match(line)
        if named and (line.lstrip().startswith(".set") or "=" in line):
            alias[named[1] or named[2]] = named[3] or named[4]
            continue
        if current is None or line.lstrip().startswith("."):
            continue
        # The first word is the mnemonic.
        operands = line.split(None, 1)[1] if len(line.split(None, 1)) == 2 else ""
        current += [quoted or word for quoted, word in re.findall(r'"([^"]+)"|([\w.$]+)', operands)]
    for name, target_name in alias.items():
        if target_name in out:
            out.setdefault(name, out[target_name])
    return out


def object_references(text):
    """As `references`, from `objdump -tdr` of an x86_64 ELF object: the code is listed under one
    symbol of its address, so the symbol table names the others."""
    out, symbols, current = {}, {}, None
    for line in text.splitlines():
        symbol = re.match(r"^([0-9a-f]+) .{7} \.text\s+[0-9a-f]+ (.+)$", line)
        if symbol:
            symbols.setdefault(symbol[1], []).append(symbol[2])
            continue
        label = re.match(r"^[0-9a-f]+ <(.+)>:$", line)
        if label:
            current = out.setdefault(label[1], [])
            continue
        relocation = re.search(r"R_X86_64_\w+\s+(\S+?)(?:[-+]0x[0-9a-f]+)?$", line)
        if relocation and current is not None:
            current.append(relocation[1])
    for names in symbols.values():
        listed = next((name for name in names if name in out), None)
        for name in names:
            if listed:
                out.setdefault(name, out[listed])
    return out


def calls(refs, function, helper):
    """`function` names `helper`, itself or through the local functions that it jumps to."""
    want, seen, todo = re.compile(rf"_*(?:{helper})"), set(), [function]
    while todo:
        name = todo.pop()
        if name in seen:
            continue
        seen.add(name)
        for ref in refs.get(name, []):
            if want.fullmatch(ref):
                return True
            if ref in refs:
                todo.append(ref)
    return False


def probe_functions(refs):
    """`<op>_<bits>` -> {pattern: the function's label}."""
    out = {}
    for label in refs:
        found = re.fullmatch(r"_?p_(\w+?_\d+)__(\w+)", label)
        if found:
            out.setdefault(found[1], {})[found[2]] = label
    return out


def compile_probe(zig, backend, target, mode, directory):
    llvm = backend == "stage2_llvm"
    output = directory / f"{backend}-{target}-{mode}.{'s' if llvm else 'o'}"
    command = [zig, "build-obj", f"-O{mode}", "-target", target, "-mcpu=baseline", "-fstrip",
               "--cache-dir", str(directory / "cache"), "--global-cache-dir", str(directory / "global")]
    command += ["-fllvm", "-fno-emit-bin", f"-femit-asm={output}"] if llvm else \
        ["-fno-llvm", "-fno-lld", f"-femit-bin={output}"]
    subprocess.run(command + [str(HERE / "probe.zig")], check=True, capture_output=True, text=True)
    if llvm:
        return references(output.read_text(), target)
    dump = subprocess.run(["objdump", "-tdr", str(output)], check=True, capture_output=True, text=True)
    return object_references(dump.stdout)


def verdicts(by_mode):
    """The record's rows of one build: `<op> <bits> one` or `<op> <bits> differ <mode>:<pattern>`."""
    functions = {mode: probe_functions(refs) for mode, refs in by_mode.items()}
    rows = []
    for key, helper in HELPERS.items():
        patterns = {mode: functions[mode].get(key, {}) for mode in by_mode}
        names = set().union(*patterns.values())
        if not names or any(set(found) != names for found in patterns.values()):
            raise SystemExit(f"float-routes: the functions of {key} are not in every build mode")
        missing = [f"{mode}:{pattern}" for mode in by_mode for pattern in sorted(patterns[mode])
                   if not calls(by_mode[mode], patterns[mode][pattern], helper)]
        op, bits = key.split("_")
        rows.append(f"{op} {bits} " + (f"differ {missing[0]}" if missing else "one"))
    return rows


def record(zigs):
    with tempfile.TemporaryDirectory(prefix="air2lean-float-routes-") as tmp:
        def build(job):
            index, (backend, target, version) = job
            directory = Path(tmp) / str(index)
            directory.mkdir()
            by_mode = {mode: compile_probe(zigs[version], backend, target, mode, directory)
                       for mode in MODES}
            return [f"{backend} {target} {version} {row}" for row in verdicts(by_mode)]
        with concurrent.futures.ThreadPoolExecutor(min(6, os.cpu_count() or 1)) as pool:
            return "".join(line + "\n" for rows in pool.map(build, enumerate(BUILDS)) for line in rows)


class SelfTest(unittest.TestCase):
    ASM = """
.Lprobe.Run(.mul,f128).f:
\tpushq\t%rax
\tcallq\t__multf3@PLT      # a comment naming __divtf3
"_probe.Known(.mul,f128).f":
.LBB1_0:
\tmovaps\t.LCPI1_0(%rip), %xmm0
p_div_128__lit_y_8:
\tjmp\t.Lshared
.Lshared:
\tjmp\t__multf3@PLT
\t.quad\t__divtf3
p_mul_128__run = ".Lprobe.Run(.mul,f128).f"
\t.set\tp_mul_128__known, "_probe.Known(.mul,f128).f"
"""

    def test_references(self):
        refs = references(self.ASM, "x86_64-linux")
        self.assertTrue(calls(refs, "p_mul_128__run", HELPERS["mul_128"]))
        self.assertFalse(calls(refs, "p_mul_128__run", HELPERS["div_128"]))
        self.assertFalse(calls(refs, "p_mul_128__known", HELPERS["mul_128"]))
        # A rewrite to another helper is no call of its own helper; a tail jump is followed.
        self.assertFalse(calls(refs, "p_div_128__lit_y_8", HELPERS["div_128"]))
        self.assertTrue(calls(refs, "p_div_128__lit_y_8", HELPERS["mul_128"]))
        self.assertEqual(probe_functions(refs)["mul_128"],
                         {"run": "p_mul_128__run", "known": "p_mul_128__known"})

    def test_whole_names(self):
        for text, key, want in (("fmaf", "mulAdd_64", False), ("___fmax", "mulAdd_80", True),
                                ("fmaq", "mulAdd_128", True), ("fmaf", "mulAdd_128", False)):
            self.assertEqual(calls({"f": [text]}, "f", HELPERS[key]), want, text)

    def test_object(self):
        refs = object_references("0000000000000010 l     F .text\t000000000000000a probe.f\n"
                                 "0000000000000010 g     F .text\t000000000000000a p_mulAdd_128__run\n"
                                 "0000000000000010 <probe.f>:\n  1f: e8 00 callq 0x24 <probe.f+0x14>\n"
                                 "\t\t0000000000000020:  R_X86_64_PLT32\tfmaq-0x4\n")
        self.assertTrue(calls(refs, "p_mulAdd_128__run", HELPERS["mulAdd_128"]))

    def test_one_needs_every_mode_and_pattern(self):
        called, folded = {}, {}
        for key, helper in HELPERS.items():
            name = {"mulAdd_128": "fmaq", "mulAdd_80": "__fmax"}.get(key)
            if name is None:
                name = helper.replace("[xl]", "l").replace("(?:q|l|f128)", "q")
            for pattern in ("run", "known"):
                called[f"p_{key}__{pattern}"] = [name]
                folded[f"p_{key}__{pattern}"] = [name] if pattern == "run" else []
        self.assertTrue(all(row.endswith(" one") for row in verdicts({"Debug": called})))
        rows = verdicts({"Debug": called, "ReleaseSmall": folded})
        self.assertIn("mul 128 differ ReleaseSmall:known", rows)
        self.assertFalse(any(row.endswith(" one") for row in rows))
        with self.assertRaises(SystemExit):
            verdicts({"Debug": called, "ReleaseSmall": {}})


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--out", type=Path)
    action.add_argument("--check", action="store_true")
    action.add_argument("--self-test", action="store_true")
    parser.add_argument("--zig", action="append", default=[], metavar="VERSION=PATH")
    args = parser.parse_args()
    if args.self_test:
        unittest.main(argv=[sys.argv[0]])
        return
    cache = Path(os.environ.get("HOME", "~")).expanduser() / ".cache/air2lean"
    zigs = {version: str(cache / f"host-{version}/zig") for version in VERSIONS}
    zigs.update(entry.split("=", 1) for entry in args.zig)
    for version in VERSIONS:
        found = subprocess.run([zigs[version], "version"], capture_output=True, text=True).stdout.strip()
        if found != version:
            raise SystemExit(f"float-routes: {zigs[version]} is Zig {found or 'unknown'}, not {version}")
    text = record(zigs)
    if args.out:
        args.out.write_text(text)
    elif text != RECORD.read_text():
        observed = Path(tempfile.gettempdir()) / "float-routes-observed.txt"
        observed.write_text(text)
        subprocess.run(["diff", "-u", str(RECORD), str(observed)])
        raise SystemExit("float-routes: the generated code differs from record.txt")
    print(f"float-routes: {text.count(' one' + chr(10))} rows with one route, "
          f"{text.count(' differ ')} that may differ")


if __name__ == "__main__":
    main()
