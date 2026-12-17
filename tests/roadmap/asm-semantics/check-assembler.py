#!/usr/bin/env python3
"""A02 assemble-and-disassemble row: which backend encodes which modelled x86_64 instruction.

    check-assembler.py [--translator BIN] [--versions 0.17.1,...] [--jobs N] [--report JSON]

`air2lean --print-asm-backend-probes` gives every instance of every instruction form of the model
(Air2Lean/AsmBackends.lean): a template with its operand constraints and the instruction the
translator decodes from it. For each Zig version, each x86_64 backend (`stage2_llvm`: -fllvm,
`stage2_x86_64`: -fno-llvm) and each CPU of a mode (`has`: the baseline CPU plus the
instruction's features, and x86_64_v4; `lacks`: the baseline CPU, for an instruction with
features), every instance is compiled into an object (`zig build-obj -target x86_64-linux`, a
cross-compilation on any host), with `int3` before and after the template in the same asm
statement. `llvm-objdump` disassembles the object; between the markers there must be exactly the
decoded instruction: mnemonic with size suffix, each pinned register, an `r` operand as some
register of its width (the same one for the same operand), a memory operand, the immediate
modulo the width (`xchg` either way round).

A shape is qualified for a (version, backend, mode) when every instance at every CPU of the mode
compiled and matched. The script fails unless that set is exactly the one the translator's table
qualifies (`asmBackendTable`, printed by the same flag), and when an instance does not decode
back to its form (a shape all of whose instances the footprint check rejects is reported as
undeclarable: the translator never emits it). Not part of any proof.

Stock compilers come from `scripts/cas.py host-zig <version>`; `llvm-objdump` from $LLVM_OBJDUMP,
PATH, or an `objdump` that is LLVM's.
"""
from __future__ import annotations

import argparse
import collections
import concurrent.futures
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
BACKENDS = {"stage2_llvm": "-fllvm", "stage2_x86_64": "-fno-llvm"}
TOP_CPU = "x86_64_v4"
VIOLATION = "the declared operands do not match the instructions"
GPRS = {
    64: ["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi"] + [f"r{k}" for k in range(8, 16)],
    32: ["eax", "ecx", "edx", "ebx", "esp", "ebp", "esi", "edi"] + [f"r{k}d" for k in range(8, 16)],
    16: ["ax", "cx", "dx", "bx", "sp", "bp", "si", "di"] + [f"r{k}w" for k in range(8, 16)],
    8: ["al", "cl", "dl", "bl", "spl", "bpl", "sil", "dil"] + [f"r{k}b" for k in range(8, 16)],
}
REG_BITS = {name: bits for bits, names in GPRS.items() for name in names}


def objdump_tool() -> str:
    for candidate in (os.environ.get("LLVM_OBJDUMP"), shutil.which("llvm-objdump"), shutil.which("objdump")):
        if not candidate:
            continue
        version = subprocess.run([candidate, "--version"], capture_output=True, text=True).stdout
        if "LLVM" in version:
            return candidate
    sys.exit("check-assembler: no llvm-objdump (set LLVM_OBJDUMP)")


def host_zig(version: str) -> str:
    out = subprocess.run([sys.executable, "-B", str(ROOT / "scripts/cas.py"), "host-zig", version],
                         capture_output=True, text=True, check=True).stdout.strip().splitlines()
    return out[-1]


def zig_type(bits: int) -> str:
    return f"u{bits}"


def struct_clobbers(version: str) -> bool:
    """Zig 0.15 made asm clobbers a struct (`.{ .cc = true }`); before, a list of strings."""
    return tuple(int(x) for x in version.split(".")[:2]) >= (0, 15)


def render(version: str, units: list[tuple[str, dict]]) -> tuple[str, dict[int, str]]:
    """One exported function per instance; returns the source and the first line of each."""
    clobbers = ".{ .cc = true }" if struct_clobbers(version) else '"cc"'
    lines: list[str] = []
    starts: dict[int, str] = {}
    for name, inst in units:
        params = ", ".join(f"a{op['name'][1:]}: {zig_type(op['bits'])}"
                           for op in inst["outputs"] + inst["inputs"])
        starts[len(lines) + 1] = name
        lines.append(f"export fn {name}({params}) void {{")
        for op in inst["outputs"]:
            init = f"a{op['name'][1:]}" if op["constraint"].startswith("+") else "undefined"
            lines.append(f"    var {op['name']}: {zig_type(op['bits'])} = {init};")
        for op in inst["outputs"]:
            if not op["constraint"].startswith("+"):
                lines.append(f"    _ = a{op['name'][1:]};")
        outs = ", ".join(f"[{op['name']}] \"{op['constraint']}\" ({op['name']})" for op in inst["outputs"])
        ins = ", ".join(f"[{op['name']}] \"{op['constraint']}\" (a{op['name'][1:]})" for op in inst["inputs"])
        lines.append(f"    asm volatile (\"int3\\n{inst['template']}\\nint3\"")
        lines.append(f"        : {outs}")
        lines.append(f"        : {ins}")
        lines.append(f"        : {clobbers});")
        lines.append("}")
        lines.append("")
    return "\n".join(lines), starts


Group = list[tuple[str, dict]]


def compile_groups(zig: str, version: str, backend: str, cpu: str, groups: list[Group],
                   work: Path) -> tuple[dict[str, str], dict[str, list[tuple[str, list[str]]]]]:
    """Compile the instances of `groups` (one group per shape) into one object, leaving out each
    instance the compiler refuses: an error at a source line names its function; a crash
    without a line splits the groups in halves, and a single group into its instances. Returns
    the refused instances with the error and the disassembly of the rest (function ->
    instructions between the markers)."""
    refused: dict[str, str] = {}
    pending = [g for g in groups if g]
    work.mkdir(parents=True, exist_ok=True)
    zig_file, obj = work / "probe.zig", work / "probe.o"
    while pending:
        src, starts = render(version, [u for g in pending for u in g])
        zig_file.write_text(src)
        result = subprocess.run(
            [zig, "build-obj", str(zig_file), "-target", "x86_64-linux", f"-mcpu={cpu}",
             BACKENDS[backend], "-OReleaseSafe", "-fomit-frame-pointer", f"-femit-bin={obj}",
             "--cache-dir", str(work / "cache"), "--global-cache-dir", str(work / "gcache")],
            capture_output=True, text=True)
        if result.returncode == 0:
            return refused, disassemble(obj)
        first_lines = sorted(starts)
        failing: dict[str, str] = {}
        for m in re.finditer(rf"{re.escape(zig_file.name)}:(\d+):\d+: error: (.*)", result.stderr):
            owner = max((s for s in first_lines if s <= int(m.group(1))), default=None)
            if owner is not None:
                failing.setdefault(starts[owner], m.group(2).strip())
        if failing:
            refused.update(failing)
            pending = [g for g in ([u for u in g if u[0] not in failing] for g in pending) if g]
            continue
        if len(pending) == 1 and len(pending[0]) == 1:
            lines = result.stderr.strip().splitlines() or ["?"]
            refused[pending[0][0][0]] = next((l for l in lines if "ERROR" in l or "error" in l),
                                             lines[-1]).strip()
            return refused, {}
        parts = ([pending[: len(pending) // 2], pending[len(pending) // 2:]] if len(pending) > 1
                 else [[[u]] for u in pending[0]])
        disasm: dict[str, list[tuple[str, list[str]]]] = {}
        for k, part in enumerate(parts):
            r, d = compile_groups(zig, version, backend, cpu, part, work / str(k))
            refused.update(r)
            disasm.update(d)
        return refused, disasm
    return refused, {}


def disassemble(obj: Path) -> dict[str, list[tuple[str, list[str]]]]:
    text = subprocess.run([objdump_tool(), "-d", "--no-show-raw-insn", str(obj)],
                          capture_output=True, text=True, check=True).stdout
    funcs: dict[str, list[tuple[str, list[str]]]] = collections.defaultdict(list)
    current = None
    for line in text.splitlines():
        m = re.match(r"^[0-9a-f]+ <([^>]+)>:", line)
        if m:
            current = m.group(1).rsplit(".", 1)[-1]  # LLVM names it `probe.p17`
            continue
        m = re.match(r"^\s*[0-9a-f]+:\s+(\S+)\s*(.*)$", line)
        if m and current:
            funcs[current].append((m.group(1), split_operands(m.group(2))))
    marked = {}
    for name, instrs in funcs.items():
        mnemonics = [mn for mn, _ in instrs]
        if "int3" not in mnemonics:
            continue
        start = mnemonics.index("int3")
        end = mnemonics.index("int3", start + 1) if "int3" in mnemonics[start + 1:] else len(instrs)
        marked[name] = instrs[start + 1:end]
    return marked


def split_operands(text: str) -> list[str]:
    text = text.split("#")[0].strip()
    if not text:
        return []
    out, depth, cur = [], 0, ""
    for c in text:
        if c == "(":
            depth += 1
        elif c == ")":
            depth -= 1
        if c == "," and depth == 0:
            out.append(cur.strip())
            cur = ""
        else:
            cur += c
    out.append(cur.strip())
    return out


def match(inst: dict, got: list[tuple[str, list[str]]]) -> str | None:
    """None when the disassembly is the decoded instruction, else the difference."""
    if len(got) != 1:
        return f"{len(got)} instructions between the markers: {got}"
    mnemonic, ops = got[0]
    if mnemonic != inst["mnemonic"]:
        return f"mnemonic {mnemonic}, expected {inst['mnemonic']}"
    bits = int(inst["shape"].split(".")[1])
    orders = [ops, list(reversed(ops))] if inst["commutative"] else [ops]
    reasons = []
    for order in orders:
        reason = match_operands(inst["expect"], order, bits)
        if reason is None:
            return None
        reasons.append(reason)
    return reasons[0]


def match_operands(expect: list[dict], ops: list[str], bits: int) -> str | None:
    if len(ops) != len(expect):
        return f"operands {ops}, expected {expect}"
    bound: dict[int, str] = {}
    for want, op in zip(expect, ops):
        if "reg" in want:
            if op != "%" + want["reg"]:
                return f"operand {op}, expected %{want['reg']}"
        elif "vreg" in want:
            name = op.removeprefix("%")
            if not op.startswith("%") or REG_BITS.get(name) != want["bits"]:
                return f"operand {op}, expected a {want['bits']}-bit general register"
            if bound.setdefault(want["vreg"], op) != op:
                return f"operand {want['vreg']} in {bound[want['vreg']]} and {op}"
        elif "mem" in want:
            if "(" not in op or op.startswith("$") or op.startswith("%"):
                return f"operand {op}, expected memory"
        elif "imm" in want:
            if not op.startswith("$"):
                return f"operand {op}, expected an immediate"
            if int(op[1:], 0) % (1 << bits) != want["imm"]:
                return f"immediate {op}, expected {want['imm']} modulo 2^{bits}"
    return None


def cpus(inst: dict, mode: str) -> list[str]:
    features = inst["features"]
    if mode == "has":
        return ["baseline" + "".join("+" + f for f in features), TOP_CPU]
    return ["baseline"] if features else []


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--translator", default=str(ROOT / ".lake/build/bin/air2lean"))
    ap.add_argument("--versions", help="comma-separated (default: every ZigVersion)")
    ap.add_argument("--jobs", type=int, default=3)
    ap.add_argument("--report", help="write the per-shape results (JSON)")
    args = ap.parse_args()

    probes = json.loads(subprocess.run([args.translator, "--print-asm-backend-probes"],
                                       capture_output=True, text=True, check=True).stdout)
    versions = args.versions.split(",") if args.versions else probes["versions"]
    instances = collections.defaultdict(list)
    errors = collections.defaultdict(list)
    for k, inst in enumerate(probes["instances"]):
        if "error" in inst:
            errors[inst["shape"]].append(inst["error"])
        else:
            instances[inst["shape"]].append((f"p{k}", inst))
    failed = 0
    # A shape decodes in every instance, or in none and only through a footprint violation (no
    # declaration of it passes the check, so the translator never emits it).
    for shape, errs in sorted(errors.items()):
        if shape in instances or any(VIOLATION not in e for e in errs):
            print(f"FAIL {shape}: an instance does not decode back to its form: {errs[0]}")
            failed += 1
        else:
            print(f"undeclarable (the footprint check rejects every instance): {shape}")

    # The shapes each CPU compiles (a shape at every CPU of the modes it serves).
    per_cpu: dict[str, list[Group]] = collections.defaultdict(list)
    for shape, insts in instances.items():
        for cpu in {c for mode in ("has", "lacks") for c in cpus(insts[0][1], mode)}:
            per_cpu[cpu].append(insts)
    jobs = []
    work_root = Path(tempfile.mkdtemp(prefix="air2lean-asm08-"))
    try:
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
            for version in versions:
                zig = host_zig(version)
                for backend in BACKENDS:
                    for cpu, groups in per_cpu.items():
                        work = work_root / f"{version}-{backend}-{cpu.replace('+', '_')}"
                        jobs.append(((version, backend, cpu), pool.submit(
                            compile_groups, zig, version, backend, cpu, groups, work)))
            results = {key: fut.result() for key, fut in jobs}
    finally:
        shutil.rmtree(work_root, ignore_errors=True)

    # Per (version, backend, mode, shape): every instance at every CPU of the mode is matched,
    # mismatched (compiled to another instruction) or refused (the compiler rejects it: no
    # binary). Qualified: no mismatch, and at every CPU an instance whose register operands the
    # compiler allocates (`r`) is matched.
    probed, report = set(), {}
    for version in versions:
        for backend in BACKENDS:
            for mode in ("has", "lacks"):
                for shape, insts in sorted(instances.items()):
                    shape_cpus = cpus(insts[0][1], mode)
                    if not shape_cpus:
                        continue
                    entry = {"matched": 0, "refused": {}, "mismatched": []}
                    free_matched = set()
                    for cpu in shape_cpus:
                        refused, disasm = results[(version, backend, cpu)]
                        for name, inst in insts:
                            if name in refused:
                                entry["refused"].setdefault(refused[name][:160], []).append(
                                    f"{cpu} {inst['template']}")
                                continue
                            reason = match(inst, disasm.get(name, []))
                            if reason:
                                entry["mismatched"].append(f"{cpu} '{inst['template']}': {reason}")
                            else:
                                entry["matched"] += 1
                                if not inst["pinned"]:
                                    free_matched.add(cpu)
                    key = f"{version} {backend} {mode} {shape}"
                    report[key] = entry
                    for m in entry["mismatched"]:
                        print(f"MISMATCH {key}: {m}")
                    if not entry["mismatched"] and free_matched == set(shape_cpus):
                        probed.add(key)
    table = {q for q in probes["qualified"] if q.split()[0] in versions}
    for key in sorted(probed - table):
        print(f"FAIL qualified by the probe, not by the table: {key}")
        failed += 1
    for key in sorted(table - probed):
        entry = report.get(key, {})
        why = entry.get("mismatched") or list(entry.get("refused", {})) or ["not probed"]
        print(f"FAIL qualified by the table, not by the probe: {key}: {why[:2]}")
        failed += 1
    total = sum(len(v) for v in instances.values())
    print(f"check-assembler: {len(instances)} shapes, {total} instances, versions {versions}: "
          f"{len(probed)} (version, backend, mode, shape) qualified, {len(report) - len(probed)} not")
    if args.report:
        Path(args.report).write_text(json.dumps(report, indent=1, sort_keys=True) + "\n")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
