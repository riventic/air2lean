#!/usr/bin/env python3
"""ORD-06 evidence for wasm32 (assurance/premises.json `memory_model.targets.wasm32-*`): what a
linked wasm32 module shows about shared memory, threads and atomic instructions.

`inspect WASM` prints the facts of one module as JSON:
  * `shared_memories`: memories (defined or imported) whose limits carry the threads proposal's
    `shared` flag. Only a shared memory is a `SharedArrayBuffer` that several agents (threads)
    access; an import of a shared memory into an unshared declaration is a validation error
    (WebAssembly threads proposal, Overview.md, "Shared Linear Memory").
  * `thread_imports`, `thread_exports`: the wasi-threads interface (`wasi.thread-spawn`,
    `wasi_thread_start`).
  * `atomic_instructions`: the atomic instructions of the code section by mnemonic
    (`wasm-objdump -d`, wabt), and `target_features`: the linker's `target_features` section.

`check-sequential WASM` fails unless the module has no shared memory, no wasi-threads import or
export and no atomic instruction: the module runs on one agent, so the interleaving model's
single-thread executions are all its executions.
`check-threaded WASM` is the control: the module has a shared memory and atomic instructions
(the detector sees what it is meant to exclude).

Standard library only; `wasm-objdump` (wabt: PATH, else `scripts/wabt.sh install`) is needed for
`atomic_instructions`.
"""
from __future__ import annotations

import argparse
import json
import re
import shutil
import subprocess
import sys
from pathlib import Path

MAGIC = b"\0asm\1\0\0\0"
SHARED = 0x02  # limits flag bit of the threads proposal
ATOMIC = re.compile(r"(?:^|\.)atomic(?:\.|$)")


class Reader:
    def __init__(self, data: bytes, pos: int = 0, end: int | None = None):
        self.data, self.pos, self.end = data, pos, len(data) if end is None else end

    def byte(self) -> int:
        if self.pos >= self.end:
            raise ValueError("truncated wasm module")
        self.pos += 1
        return self.data[self.pos - 1]

    def uleb(self) -> int:
        result = shift = 0
        while True:
            b = self.byte()
            result |= (b & 0x7F) << shift
            if not b & 0x80:
                return result
            shift += 7

    def name(self) -> str:
        n = self.uleb()
        if self.pos + n > self.end:
            raise ValueError("truncated wasm name")
        self.pos += n
        return self.data[self.pos - n:self.pos].decode()

    def limits(self) -> int:
        flags = self.uleb()
        if flags & ~0x07:  # max, shared, memory64; a later flag (custom page sizes) adds fields
            raise ValueError(f"unknown limits flags {flags:#x}")
        self.uleb()
        if flags & 0x01:
            self.uleb()
        return flags


def sections(data: bytes):
    if data[:8] != MAGIC:
        raise ValueError("not a wasm 1 module")
    pos = 8
    while pos < len(data):
        r = Reader(data, pos)
        sid, size = r.byte(), r.uleb()
        if size > len(data) - r.pos:
            raise ValueError("truncated wasm section")
        yield sid, Reader(data, r.pos, r.pos + size)
        pos = r.pos + size


def inspect(path: Path) -> dict:
    data = path.read_bytes()
    shared, imports, exports, features = [], [], [], []
    for sid, r in sections(data):
        if sid == 0:
            if r.name() == "target_features":
                features = [f"{chr(r.byte())}{r.name()}" for _ in range(r.uleb())]
        elif sid == 2:
            for _ in range(r.uleb()):
                module, field, kind = r.name(), r.name(), r.byte()
                imports.append(f"{module}.{field}")
                if kind == 0:
                    r.uleb()
                elif kind == 1:
                    r.byte()
                    r.limits()
                elif kind == 2:
                    if r.limits() & SHARED:
                        shared.append(f"import {module}.{field}")
                elif kind == 3:
                    r.byte()
                    r.byte()
                elif kind == 4:
                    r.byte()
                    r.uleb()
                else:
                    raise ValueError(f"unknown import kind {kind}")
        elif sid == 5:
            for index in range(r.uleb()):
                if r.limits() & SHARED:
                    shared.append(f"memory {index}")
        elif sid == 7:
            for _ in range(r.uleb()):
                exports.append(r.name())
                r.byte()
                r.uleb()
    return {"shared_memories": shared,
            "thread_imports": [i for i in imports if i == "wasi.thread-spawn"],
            "thread_exports": [e for e in exports if e == "wasi_thread_start"],
            "atomic_instructions": atomic_instructions(path),
            "target_features": features}


def find_objdump() -> str:
    """`wasm-objdump` on PATH, else the pinned wabt that `scripts/wabt.sh install` keeps (no root)."""
    found = shutil.which("wasm-objdump")
    if found is None:
        pinned = subprocess.run([str(Path(__file__).resolve().parents[3] / "scripts/wabt.sh"), "path"],
                                capture_output=True, text=True)
        if pinned.returncode == 0:
            found = shutil.which("wasm-objdump", path=pinned.stdout.strip())
    if found is None:
        raise SystemExit("wasm_threads.py: wasm-objdump (wabt) is needed to list the instructions: "
                         "install wabt with the system package manager, or run scripts/wabt.sh install "
                         "(pinned release, sha256-checked, no root)")
    return found


def atomic_instructions(path: Path) -> dict:
    """Mnemonic -> count of the atomic instructions in the code section (`wasm-objdump -d`)."""
    objdump = find_objdump()
    out = subprocess.run([objdump, "-d", str(path)], check=True, capture_output=True, text=True).stdout
    counts: dict = {}
    for line in out.splitlines():
        _, bar, text = line.partition(" | ")
        mnemonic = text.split()[0] if bar and text.split() else ""
        if ATOMIC.search(mnemonic):
            counts[mnemonic] = counts.get(mnemonic, 0) + 1
    return dict(sorted(counts.items()))


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("mode", choices=["inspect", "check-sequential", "check-threaded"])
    parser.add_argument("wasm", type=Path)
    args = parser.parse_args()
    facts = inspect(args.wasm)
    if args.mode == "inspect":
        print(json.dumps(facts, indent=2))
        return 0
    if args.mode == "check-sequential":
        bad = {k: facts[k] for k in ("shared_memories", "thread_imports", "thread_exports", "atomic_instructions")
               if facts[k]}
        if bad or "+atomics" in facts["target_features"]:
            bad["target_features"] = facts["target_features"]
            print(f"{args.wasm}: not a single-agent module: {json.dumps(bad)}", file=sys.stderr)
            return 1
        print(f"{args.wasm}: no shared memory, no wasi-threads interface, no atomic instruction")
        return 0
    if not facts["shared_memories"] or not facts["atomic_instructions"]:
        print(f"{args.wasm}: the control shows no shared memory or no atomic instruction: {json.dumps(facts)}",
              file=sys.stderr)
        return 1
    print(f"{args.wasm}: control: shared memory {facts['shared_memories']}, "
          f"{sum(facts['atomic_instructions'].values())} atomic instructions")
    return 0


if __name__ == "__main__":
    sys.exit(main())
