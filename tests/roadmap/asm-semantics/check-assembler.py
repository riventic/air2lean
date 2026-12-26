#!/usr/bin/env python3
"""A02 assemble-and-disassemble row: which backend encodes which modelled x86_64 instruction.

    check-assembler.py [--translator BIN] [--versions 0.17.1,...] [--jobs N] [--report JSON]

`air2lean --print-asm-backend-probes` gives every instance of every instruction form of the model
(Air2Lean/AsmBackends.lean): a template with its operand constraints and the instruction the
translator decodes from it. For each Zig version, each x86_64 backend (`stage2_llvm`: -fllvm,
`stage2_x86_64`: -fno-llvm) and each CPU of a mode (`has`: the baseline CPU and x86_64_v4, each
with the instruction's features; `lacks`: the baseline CPU, for an instruction with
features), every instance is compiled into an object (`zig build-obj -target x86_64-linux`, a
cross-compilation on any host), with `int3` before and after the template in the same asm
statement. `llvm-objdump` disassembles the object; between the markers there must be exactly the
zeroing instructions for any clobbered registers it reads, then the decoded instruction:
mnemonic with size suffix, each pinned or named register, an `r` or `x` operand as
some register of its width (the same one for the same operand, distinct from the other operands'
registers unless it is an input tied to an output), a memory operand, the immediate modulo its
width. The first two operands may be exchanged where that is the same instruction's result (`xchg`;
`vpaddd`, whose sources LLVM exchanges for a shorter encoding). A 128-bit operand is a `@Vector(4, u32)`.

Each instance at each CPU is matched, mismatched (the backend assembled another instruction) or
refused (a compile error: no binary exists). A shape is qualified for a (version, backend, mode)
when no instance mismatches and some instance matches at every CPU of the mode. The script fails unless that set is exactly the one the translator's table
qualifies (`asmBackendTable`, printed by the same flag), and when an instance does not decode
back to its form (a shape all of whose instances the footprint check rejects is reported as
undeclarable: the translator never emits it). Not part of any proof.

Stock compilers come from `scripts/cas.py host-zig <version>`; `llvm-objdump` from $LLVM_OBJDUMP,
PATH, or an `objdump` that is LLVM's.
"""
from __future__ import annotations

import argparse
import atexit
from bisect import bisect_right
import collections
import concurrent.futures
import functools
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
BACKENDS = {"stage2_llvm": "-fllvm", "stage2_x86_64": "-fno-llvm"}
TOP_CPU = "x86_64_v4"
VIOLATION = "the declared operands do not match the instructions"
PROBE_FIRST = 3
GPRS = {
    64: ["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi"] + [f"r{k}" for k in range(8, 16)],
    32: ["eax", "ecx", "edx", "ebx", "esp", "ebp", "esi", "edi"] + [f"r{k}d" for k in range(8, 16)],
    16: ["ax", "cx", "dx", "bx", "sp", "bp", "si", "di"] + [f"r{k}w" for k in range(8, 16)],
    8: ["al", "cl", "dl", "bl", "spl", "bpl", "sil", "dil"] + [f"r{k}b" for k in range(8, 16)],
}
XMMS = [f"xmm{k}" for k in range(16)]
REG_BITS = {name: bits for bits, names in (GPRS | {128: XMMS}).items() for name in names}


@functools.cache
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
    return "@Vector(4, u32)" if bits == 128 else f"u{bits}"


def struct_clobbers(version: str) -> bool:
    """Zig 0.15 made asm clobbers a struct (`.{ .cc = true }`); before, a list of strings."""
    return tuple(int(x) for x in version.split(".")[:2]) >= (0, 15)


def render(version: str, units: list[tuple[str, dict]]) -> tuple[str, dict[int, str]]:
    """One exported function per instance; returns the source and the first line of each."""
    lines: list[str] = []
    starts: dict[int, str] = {}
    for name, inst in units:
        regs = ["cc"] + inst["clobbers"]
        clobbers = (".{ " + ", ".join(f".{r} = true" for r in regs) + " }" if struct_clobbers(version)
                    else ", ".join(f'"{r}"' for r in regs))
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
        # Keep multiline register initialization inside one Zig string and one
        # source line so compiler diagnostics still map to the right probe.
        literal = json.dumps("int3\n" + inst["template"] + "\nint3", ensure_ascii=False)
        lines.append(f"    asm volatile ({literal}")
        lines.append(f"        : {outs}")
        lines.append(f"        : {ins}")
        lines.append(f"        : {clobbers});")
        lines.append("}")
        lines.append("")
    return "\n".join(lines), starts


Group = list[tuple[str, dict]]


class Disk:
    """The run's temporary root: one Zig cache for every compilation of the run, a fresh
    directory per compilation removed as soon as its result is read, and a hard stop when the
    root grows past `cap_bytes` (checked at most every 10 s)."""

    def __init__(self, root: Path, cap_bytes: int):
        self.root, self.cap = root, cap_bytes
        self.cache = root / "zig-cache"
        self.lock = threading.Lock()
        self.checked = 0.0

    def size(self) -> int:
        total = 0
        for dirpath, _, files in os.walk(self.root):
            for f in files:
                try:
                    total += os.lstat(os.path.join(dirpath, f)).st_size
                except OSError:
                    pass
        return total

    def guard(self) -> None:
        with self.lock:
            if time.monotonic() - self.checked < 10:
                return
            self.checked = time.monotonic()
            used = self.size()
        if used > self.cap:
            raise RuntimeError(f"check-assembler: {self.root} holds {used >> 20} MiB, over the cap "
                               f"of {self.cap >> 20} MiB (--max-mib); stopping")


def build(disk: Disk, zig: str, version: str, backend: str, cpu: str, units: Group
          ) -> tuple[subprocess.CompletedProcess, dict[int, str], str,
                     dict[str, list[tuple[str, list[str]]]]]:
    """Compile `units` in a directory of their own, disassemble a success, remove the directory."""
    disk.guard()
    work = Path(tempfile.mkdtemp(dir=disk.root, prefix="unit-"))
    try:
        src, starts = render(version, units)
        zig_file, obj = work / "probe.zig", work / "probe.o"
        zig_file.write_text(src)
        result = subprocess.run(
            [zig, "build-obj", str(zig_file), "-target", "x86_64-linux", f"-mcpu={cpu}",
             BACKENDS[backend], "-OReleaseSafe", "-fomit-frame-pointer", f"-femit-bin={obj}",
             "--cache-dir", str(disk.cache), "--global-cache-dir", str(disk.cache)],
            capture_output=True, text=True)
        disasm = disassemble(obj) if result.returncode == 0 else {}
        return result, starts, zig_file.name, disasm
    finally:
        shutil.rmtree(work, ignore_errors=True)


def compile_groups(disk: Disk, zig: str, version: str, backend: str, cpu: str, groups: list[Group]
                   ) -> tuple[dict[str, str], dict[str, list[tuple[str, list[str]]]]]:
    """Compile the instances of `groups` (one group per shape) into one object, leaving out each
    instance the compiler refuses: an error at a source line names its function; a crash
    without a line splits the groups in halves, and a single group into its instances (the
    first `PROBE_FIRST` alone first: when the compiler refuses each of them, the rest count as
    refused unprobed, so the shape has no match at this CPU and is not qualified). Returns the refused instances with the
    error and the disassembly of the rest (function -> instructions between the markers)."""
    refused: dict[str, str] = {}
    pending = [g for g in groups if g]
    while pending:
        result, starts, zig_name, disasm = build(disk, zig, version, backend, cpu,
                                                 [u for g in pending for u in g])
        if result.returncode == 0:
            return refused, disasm
        first_lines = sorted(starts)
        failing: dict[str, str] = {}
        for m in re.finditer(rf"{re.escape(zig_name)}:(\d+):\d+: error: (.*)", result.stderr):
            # The last function starting at or before this diagnostic owns it.
            index = bisect_right(first_lines, int(m.group(1)))
            if index:
                failing.setdefault(starts[first_lines[index - 1]], m.group(2).strip())
        if failing:
            refused.update(failing)
            pending = [g for g in ([u for u in g if u[0] not in failing] for g in pending) if g]
            # Some backends stop after the first error. Retrying nearly the
            # entire file for each refusal would render quadratic source.
            # Bisect survivors by instance, even within a large shape. Keep
            # singleton groups so crash handling cannot skip any survivor.
            if len(starts) > 8 * len(failing):
                survivors = [[u] for g in pending for u in g]
                mid = len(survivors) // 2
                decoded = {}
                for part in (survivors[:mid], survivors[mid:]):
                    r, d = compile_groups(disk, zig, version, backend, cpu, part)
                    refused.update(r)
                    decoded.update(d)
                return refused, decoded
            continue
        if len(pending) == 1 and len(pending[0]) == 1:
            lines = result.stderr.strip().splitlines() or ["?"]
            refused[pending[0][0][0]] = next((l for l in lines if "ERROR" in l or "error" in l),
                                             lines[-1]).strip()
            return refused, {}
        disasm: dict[str, list[tuple[str, list[str]]]] = {}
        if len(pending) > 1:
            parts = [pending[: len(pending) // 2], pending[len(pending) // 2:]]
        else:
            # One shape: its first instances alone. When the compiler refuses each of them, the
            # rest count as refused unprobed: no match at this CPU, so the shape is not qualified.
            first, rest = pending[0][:PROBE_FIRST], pending[0][PROBE_FIRST:]
            for u in first:
                r, d = compile_groups(disk, zig, version, backend, cpu, [[u]])
                refused.update(r)
                disasm.update(d)
            if all(u[0] in refused for u in first):
                for name, _ in rest:
                    refused[name] = f"not probed: {refused[first[0][0]]}"
                return refused, disasm
            # A matching shape still needs every remaining instance checked. Batch them
            # and bisect on failure, keeping singleton groups so none can be skipped.
            if not rest:
                return refused, disasm
            parts = [[[u] for u in rest]]
        for part in parts:
            r, d = compile_groups(disk, zig, version, backend, cpu, part)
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
        if mnemonics.count("int3") < 2:
            continue
        start = mnemonics.index("int3")
        end = mnemonics.index("int3", start + 1)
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
    """None when the disassembly is the decoded instructions (the zeroing of the clobbered
    registers it reads, then the instruction), else the difference."""
    zeroing = [("xorl", [f"%{r}", f"%{r}"]) for r in inst["zeroed"]]
    if len(got) != len(zeroing) + 1:
        return f"{len(got)} instructions between the markers: {got}"
    if got[:-1] != zeroing:
        return f"{got[:-1]}, expected the zeroing {zeroing}"
    mnemonic, ops = got[-1]
    # LLVM prints the repeat prefix in the mnemonic column and spells out
    # both implicit operands. Check address size, segment and accumulator too.
    if inst["mnemonic"].startswith("rep "):
        source = {"b": "%al", "w": "%ax", "l": "%eax", "q": "%rax"}[inst["mnemonic"][-1]] \
            if inst["stem"] == "stos" else "(%rsi)"
        expected = [inst["mnemonic"].split()[1], source, "%es:(%rdi)"]
        if mnemonic != "rep" or len(ops) != 2 or [*ops[0].split(), ops[1]] != expected:
            return f"{got}, expected {expected}"
        return None
    if mnemonic != inst["mnemonic"]:
        return f"mnemonic {mnemonic}, expected {inst['mnemonic']}"
    orders = [ops, ops[1::-1] + ops[2:]] if inst["commutative"] else [ops]
    reasons = []
    for order in orders:
        bound: dict[int, str] = {}
        reason = match_operands(inst["expect"], order, bound) or placement(inst, bound, order)
        if reason is None:
            return None
        reasons.append(reason)
    return reasons[0]


def family(name: str) -> int | str | None:
    """The register `name` is a part of: a general register's number, or the vector register."""
    if name in XMMS:
        return name
    for names in GPRS.values():
        if name in names:
            return names.index(name)
    return None


def placement(inst: dict, bound: dict[int, str], ops: list[str]) -> str | None:
    """The registers the compiler gave the operands are admissible: an `r` operand gets no
    other operand's register (except that an input may share the register of an output without
    `&`), and neither an `r` operand nor a memory operand's address is in a clobbered register."""
    clobbered = {family(r) for r in inst["clobbers"]}
    for op in ops:
        names = re.findall(r"%(\w+)", op) if "(" in op else []
        if any(family(n) in clobbered for n in names):
            return f"memory operand {op} is addressed through a clobbered register"
    for k, name in bound.items():
        if family(name.removeprefix("%")) in clobbered:
            return f"operand o{k} is in the clobbered register {name}"
    operands = inst["outputs"] + inst["inputs"]
    outputs = len(inst["outputs"])
    regs: dict[int, int | str | None] = {}
    for k, op in enumerate(operands):
        c = op["constraint"].lstrip("=+&")
        regs[k] = family(c[1:-1]) if c.startswith("{") else None
    for k, name in bound.items():
        regs[k] = family(name.removeprefix("%"))
    for k in bound:
        for j, f in regs.items():
            if j == k or f is None or f != regs[k]:
                continue
            out, inp = (k, j) if k < outputs else (j, k)
            shareable = out < outputs <= inp and operands[out]["constraint"].startswith("=") \
                and "&" not in operands[out]["constraint"]
            if not shareable:
                return f"operand o{k} is in the register of operand o{j} ({bound[k]})"
    return None


def match_operands(expect: list[dict], ops: list[str], bound: dict[int, str]) -> str | None:
    if len(ops) != len(expect):
        return f"operands {ops}, expected {expect}"
    for want, op in zip(expect, ops):
        if "reg" in want:
            if op != "%" + want["reg"]:
                return f"operand {op}, expected %{want['reg']}"
        elif "vreg" in want:
            name = op.removeprefix("%")
            if not op.startswith("%") or REG_BITS.get(name) != want["bits"]:
                return f"operand {op}, expected a {want['bits']}-bit register"
            if bound.setdefault(want["vreg"], op) != op:
                return f"operand {want['vreg']} in {bound[want['vreg']]} and {op}"
        elif "mem" in want:
            if "(" not in op or op.startswith("$") or op.startswith("%"):
                return f"operand {op}, expected memory"
        elif "imm" in want:
            if not op.startswith("$"):
                return f"operand {op}, expected an immediate"
            if int(op[1:], 0) % (1 << want["bits"]) != want["imm"]:
                return f"immediate {op}, expected {want['imm']} modulo 2^{want['bits']}"
    return None


TEMP_PREFIX = "air2lean-asm08-"


def temp_root() -> Path:
    """The run's temporary root, `<tmp>/air2lean-asm08-<pid>`, removed at exit, on SIGINT,
    SIGTERM and SIGHUP too. A root left by a run of this script whose process is gone (one killed
    with SIGKILL) is removed first; no other directory is touched."""
    tmp = Path(tempfile.gettempdir())
    for old in tmp.glob(TEMP_PREFIX + "*"):
        pid = old.name.removeprefix(TEMP_PREFIX)
        if pid.isdigit() and not pid_alive(int(pid)):
            shutil.rmtree(old, ignore_errors=True)
    root = tmp / f"{TEMP_PREFIX}{os.getpid()}"
    shutil.rmtree(root, ignore_errors=True)
    root.mkdir()
    atexit.register(shutil.rmtree, root, True)

    def on_signal(signum, _frame):
        shutil.rmtree(root, ignore_errors=True)
        os._exit(128 + signum)
    for sig in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP):
        signal.signal(sig, on_signal)
    return root


def pid_alive(pid: int) -> bool:
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return False
    except PermissionError:
        return True
    return True


def cpus(inst: dict, mode: str) -> list[str]:
    features = inst["features"]
    if mode == "has":
        return [cpu + "".join("+" + f for f in features) for cpu in ("baseline", TOP_CPU)]
    return ["baseline"] if features else []


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--translator", default=str(ROOT / ".lake/build/bin/air2lean"))
    ap.add_argument("--versions", help="comma-separated (default: every ZigVersion)")
    ap.add_argument("--jobs", type=int, default=3)
    ap.add_argument("--report", help="write the per-shape results (JSON)")
    ap.add_argument("--max-mib", type=int, default=4096,
                    help="stop when the run's temporary root passes this size (default 4096)")
    args = ap.parse_args()

    probes = json.loads(subprocess.run([args.translator, "--print-asm-backend-probes"],
                                       capture_output=True, text=True, check=True).stdout)
    versions = args.versions.split(",") if args.versions else probes["versions"]
    instances = collections.defaultdict(list)
    errors = collections.defaultdict(list)
    decoded_forms, seen = set(), set()
    for k, inst in enumerate(probes["instances"]):
        if "error" in inst:
            errors[inst["form"]].append(inst["error"])
            continue
        decoded_forms.add(inst["form"])
        # Identical instances (a form without register slots) are one function: the linker
        # folds identical code into one symbol.
        ident = json.dumps([inst["template"], inst["outputs"], inst["inputs"], inst["clobbers"]])
        if ident not in seen:
            seen.add(ident)
            instances[inst["shape"]].append((f"p{k}", inst))
    failed = 0
    # An instance that does not decode back is a footprint violation (the translator rejects
    # that declaration, so it emits no such block; a declaration the probe did not try gives a
    # shape without probe rows, which the table does not qualify), never a decoder disagreement.
    for form, errs in sorted(errors.items()):
        wrong = [e for e in errs if VIOLATION not in e]
        if wrong:
            print(f"FAIL {form}: an instance does not decode back to its form: {wrong[0]}")
            failed += 1
        else:
            print(f"undeclarable in {len(errs)} spelling(s) (the footprint check rejects them):"
                  f" {form}{'' if form in decoded_forms else ', in every spelling'}")

    # The shapes each CPU compiles (a shape at every CPU of the modes it serves).
    per_cpu: dict[str, list[Group]] = collections.defaultdict(list)
    for shape, insts in instances.items():
        for cpu in {c for mode in ("has", "lacks") for c in cpus(insts[0][1], mode)}:
            per_cpu[cpu].append(insts)
    jobs = []
    disk = Disk(temp_root(), args.max_mib << 20)
    # Before the pool: `host_zig` may run a compiler itself, on top of the pool's `--jobs`.
    zigs = {version: host_zig(version) for version in versions}
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for version, zig in zigs.items():
            for backend in BACKENDS:
                for cpu, groups in per_cpu.items():
                    jobs.append(((version, backend, cpu), pool.submit(
                        compile_groups, disk, zig, version, backend, cpu, groups)))
        try:
            results = {key: fut.result() for key, fut in jobs}
        except BaseException:
            for _, fut in jobs:
                fut.cancel()
            raise
    print(f"check-assembler: temporary root {disk.size() >> 20} MiB at the end (cap {args.max_mib})")

    # Per (version, backend, mode, shape): every instance at every CPU of the mode is matched,
    # mismatched (compiled to another instruction) or refused (the compiler rejects it: no
    # binary). Qualified: no mismatch, and at every CPU some instance matched.
    probed, report = set(), {}
    for version in versions:
        for backend in BACKENDS:
            for mode in ("has", "lacks"):
                for shape, insts in sorted(instances.items()):
                    shape_cpus = cpus(insts[0][1], mode)
                    if not shape_cpus:
                        continue
                    entry = {"matched": 0, "refused": {}, "mismatched": []}
                    matched_at = set()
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
                                matched_at.add(cpu)
                    key = f"{version} {backend} {mode} {shape}"
                    report[key] = entry
                    for m in entry["mismatched"]:
                        print(f"MISMATCH {key}: {m}")
                    entry["qualified"] = not entry["mismatched"] and matched_at == set(shape_cpus)
                    if entry["qualified"]:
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
