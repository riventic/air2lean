#!/usr/bin/env python3
"""CLI regressions for the inline asm effect contract (A01), for a root-built translator.

The retained translation of air/0.16.0 (hand-written AIR in the exporter's schema) is checked
byte for byte, and every operand, alias and clobber form outside the contract is rejected with a
named reason through the CLI and `--diagnostics-json`. Never builds or invokes compilers.
"""
import copy
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
AIR = HERE / "air" / "0.16.0"
GEN = HERE / "AsmEffects" / "Gen.lean"
# The fixture AIR names the self-hosted x86_64 backend (README.md): a build the profile does not
# qualify, admitted explicitly.
PROFILE = ["--profile", "abi64-le-v1", "--allow-unqualified-build-mode"]
ARGS = ["--namespace", "AsmEffects", "--prefix", "asm_effects.", *PROFILE]


def fixtures():
    return {p.name: json.loads(p.read_text()) for p in sorted(AIR.glob("*.json"))}


def translate(binary, documents, directory, extra=()):
    air = directory / "air"
    air.mkdir()
    for name, document in documents.items():
        (air / name).write_text(json.dumps(document))
    out = directory / "Gen.lean"
    out.write_text("sentinel\n")
    result = subprocess.run([str(binary), str(air), "-o", str(out), *ARGS, *extra], text=True,
                            capture_output=True, check=False, timeout=60)
    return result, out


def accept(binary, documents):
    with tempfile.TemporaryDirectory(prefix="air2lean-asm-effects-") as d:
        result, out = translate(binary, documents, Path(d))
        assert result.returncode == 0, result.stderr
        return out.read_text()


def reject(binary, documents, marker, code="INSTRUCTION_FAILURE"):
    """CLI rejection naming `marker`; `--diagnostics-json` reports the same message."""
    with tempfile.TemporaryDirectory(prefix="air2lean-asm-effects-") as d:
        result, out = translate(binary, documents, Path(d))
        assert result.returncode == 1, (marker, result.returncode, result.stderr)
        assert marker in result.stderr, (marker, result.stderr)
        assert out.read_text() == "sentinel\n", "a rejected input replaced the output"
        diagnostics = subprocess.run([str(binary), "--diagnostics-json", str(Path(d) / "air"), *PROFILE],
                                     text=True, capture_output=True, check=False, timeout=60)
        assert diagnostics.returncode == 1, diagnostics.stderr
        report = json.loads(diagnostics.stdout)
        hits = [e for e in report["diagnostics"] if marker in e["message"]]
        assert hits, (marker, report)
        assert all(e["code"] == code for e in hits), hits
    return 1


def asm_inst(document):
    return next(i for i in document["body"] if i["tag"] == "assembly")


def only(name, edit):
    document = copy.deepcopy(fixtures()[f"asm_effects.{name}.json"])
    edit(asm_inst(document), document)
    return {f"asm_effects.{name}.json": document}


def main():
    binary = Path(sys.argv[1] if len(sys.argv) > 1 else ROOT / ".lake/build/bin/air2lean")
    checks = 0

    # Positive: the retained translation, byte for byte, with the effect contract's shape.
    text = accept(binary, fixtures())
    assert text == GEN.read_text(), "fresh translation differs from AsmEffects/Gen.lean"
    for needle in [
        # `+m`: old value loaded, passed after the inputs, new value stored to the same place.
        "    let a1o0 ← Zig.load (BitVec 32) 4 p0\n    let a1 := airIsaFx_3456402958 a1o0\n"
        "    let _i1 ← Zig.store (α := BitVec 32) 4 p0 a1\n",
        # `=m`: no read, one store.
        "    let a2 := airIsaFx_3092405345 p1\n    let _i2 ← Zig.store (α := BitVec 64) 8 p0 a2\n",
        # Two memory operands: the alias guard first, then reads, call, stores in output order.
        "    let _i2 ← Zig.Asm.guard [(p0, 4), (p1, 4)]\n    let a2o0 ← Zig.load (BitVec 32) 4 p0\n"
        "    let a2o1 ← Zig.load (BitVec 32) 4 p1\n    let a2 := airIsaFx_465322390 a2o0 a2o1\n"
        "    let _i2 ← Zig.store (α := BitVec 32) 4 p0 a2.1\n    let _i2 ← Zig.store (α := BitVec 32) 4 p1 a2.2\n",
        # `+r` on a local: the input, then the old value.
        "    let a4o0 ← pure ((← get).local2)\n    let a4 := airIsaFx_3178824796 p1 a4o0\n",
        # A02: every block of this fixture is a defined function over the instruction model,
        # with its kernel-checked footprint theorem.
        "def airIsaFx_465322390_block : Zig.Isa.X86.Block where\n"
        "  instrs := [.bin .mov .w32 (.loc (.mem 0)) (.reg (.gpr 0)), "
        ".xchg .w32 (.reg (.gpr 0)) (.mem 1), "
        ".bin .mov .w32 (.loc (.reg (.gpr 0))) (.mem 0)]\n",
        "theorem airIsaFx_465322390_wf : airIsaFx_465322390_block.check = none := by decide\n",
        "def airIsaFx_1986575099 : Unit :=\n  ()\n",
    ]:
        assert needle in text, needle
    assert "def airIsa_" not in text, "an effect-form op kept the register-only name"
    assert "opaque" not in text and "airAsm" not in text, "a covered block stayed uninterpreted"
    checks += 1

    # A02 (premise ASM-07): an allowlisted template whose instructions do not fit this op's
    # operand widths is rejected with the instruction and the location.
    def wide_incl(i, d):  # `incl` on a 64-bit memory operand
        d["types"][4] = dict(d["types"][4], child=1)
    checks += reject(binary, only("incm", wide_incl),
                     "instruction 0 ('incl %[x]') accesses operand 0 (memory) at another size")

    def narrow_addq(i, d):  # `addq` on 32-bit register operands: the whole function at u32
        narrow = {1: 0, 5: 4}  # u64 -> u32, *u64 -> *u32
        for inst in d["body"]:
            inst["ty"] = narrow.get(inst["ty"], inst["ty"])
        d["params"] = [narrow.get(t, t) for t in d["params"]]
        d["ret"] = narrow.get(d["ret"], d["ret"])
    checks += reject(binary, only("addr", narrow_addq), "(A02, premise ASM-07)")

    def narrow_movq(i, d):  # `movq` to a 32-bit memory operand
        d["types"][5] = dict(d["types"][5], child=0)
    checks += reject(binary, only("setm", narrow_movq), "(A02, premise ASM-07)")

    # The register-only goldens keep their exact translation (A03 pins Proofs/Asm/Gen.lean).
    with tempfile.TemporaryDirectory(prefix="air2lean-asm-effects-") as d:
        out = Path(d) / "Gen.lean"
        result = subprocess.run([str(binary), str(ROOT / "tests/golden/asm/air"), "-o", str(out),
                                 "--namespace", "Asm", "--prefix", "asm.", "--profile", "abi64-le-v1",
                                 "--assume-asm-cpu-features", "lzcnt,popcnt"], text=True,
                                capture_output=True, check=False, timeout=60)
        assert result.returncode == 0, result.stderr
        # check.sh may have rewritten Proofs/Asm/Gen.lean with this host's profile header first
        # (CI's x86_64 job does): compare the translations without it.
        def body(text: str) -> str:
            return "\n".join(l for l in text.split("\n") if not l.startswith("-- air2lean-profile:"))
        fresh = body(out.read_text())
        assert fresh == body((ROOT / "Proofs/Asm/Gen.lean").read_text()), "register-only asm changed"
    checks += 1

    # The same template without the clobber is a register-only op with its own definition: the clobbers
    # are part of the identity (`Air2Lean/AsmIdentity.lean`).
    documents = fixtures()
    plain = copy.deepcopy(documents["asm_effects.barrier.json"])
    plain["name"] = "asm_effects.plain"
    asm_inst(plain)["clobbers"] = []
    documents["asm_effects.plain.json"] = plain
    text = accept(binary, documents)
    assert "def airIsaFx_1986575099 : Unit :=\n" in text and "def airIsa_3017790409 : Unit :=\n" in text
    assert "pure (airIsa_3017790409)" in text and "pure (airIsaFx_1986575099)" in text
    checks += 1

    # "memory" clobber: only the reviewed registry block (empty template, no operands).
    def memory(i, _):
        i["clobbers"] = ["cc", "memory"]
    checks += reject(binary, only("incm", memory), "an asm 'memory' clobber is outside the subset")

    def barrier_nop(i, _):
        i["source"] = "nop"
    checks += reject(binary, only("barrier", barrier_nop), "declares this block pure")

    def barrier_nonvolatile(i, _):
        i["volatile"] = False
    checks += reject(binary, only("barrier", barrier_nonvolatile), "declares this block pure")

    # Read-write or memory output without a location (the expression's own result).
    def rw_result(i, d):
        i["outputs"] = [{"constraint": "+r", "name": "x"}]
        i["ty"] = 0
    checks += reject(binary, only("incm", rw_result), "needs an lvalue operand")

    def mem_result(i, d):
        i["outputs"] = [{"constraint": "=m", "name": "x"}]
        i["ty"] = 0
    checks += reject(binary, only("incm", mem_result), "needs an lvalue operand")

    # Constraints outside the grammar.
    for c in ["=&m", "+&r", "=rm", "=g", "&r"]:
        def bad_out(i, _, c=c):
            i["outputs"][0]["constraint"] = c
        checks += reject(binary, only("incm", bad_out),
                         f"asm output constraint '{c}' is not a register, read-write or memory")
    for c in ["i", "rm", "+r"]:
        def bad_in(i, _, c=c):
            i["inputs"][0]["constraint"] = c
        checks += reject(binary, only("setm", bad_in), f"asm input constraint '{c}' is not a register")
    # An integer `m` input is a value (A01), but this template with it has no allowlist entry.
    def mem_in(i, _):
        i["inputs"][0]["constraint"] = "m"
    checks += reject(binary, only("setm", mem_in), "is not on the reviewed asm allowlist",
                     code="ASM_VOLATILE_EFFECT")

    # A memory operand must be a whole 1/2/4/8 byte integer.
    def odd_width(i, d):
        d["types"].append({"k": "int", "signed": False, "bits": 24, "abi_size": 4, "abi_align": 4})
        d["types"][4] = dict(d["types"][4], child=len(d["types"]) - 1)
    checks += reject(binary, only("incm", odd_width),
                     "is a 24-bit integer, not a whole 1, 2, 4 or 8 byte memory operand")

    # A write through a const pointer.
    def const_ptr(i, d):
        d["types"][4] = dict(d["types"][4], const=True)
    checks += reject(binary, only("incm", const_ptr), "writes through a const pointer")

    # Aliases: the same pointer value (or the same local) for two written outputs.
    def same_ptr(i, _):
        i["outputs"][1]["ref"] = {"inst": 0}
    checks += reject(binary, only("swapm", same_ptr), "two asm outputs write the same location")

    def same_local(i, _):
        i["outputs"] = [{"constraint": "+r", "name": "x", "ref": {"inst": 3}},
                        {"constraint": "=r", "name": "y", "ref": {"inst": 3}}]
    checks += reject(binary, only("addr", same_local), "two asm outputs write the same location")

    # Clobbers: a clobbered register cannot carry an operand (sub-register aliases count).
    def clobber_pin(i, _):
        i["outputs"][0]["constraint"] = "+{eax}"
        i["clobbers"] = ["cc", "rax"]
    checks += reject(binary, only("addr", clobber_pin), "clobber names a register that also carries")

    def clobber_input(i, _):
        i["inputs"][0]["constraint"] = "{rcx}"
        i["clobbers"] = ["cl"]
    checks += reject(binary, only("setm", clobber_input), "clobber names a register that also carries")

    # Two outputs pinned to one register; an input pinned to an early-clobber output's register.
    def two_pins(i, _):
        i["outputs"] = [{"constraint": "={eax}", "name": "a", "ref": {"inst": 0}},
                        {"constraint": "={ax}", "name": "b", "ref": {"inst": 1}}]
        i["clobbers"] = []
    checks += reject(binary, only("swapm", two_pins), "pin the same register")

    def early_pin(i, _):
        i["outputs"][0]["constraint"] = "=&{rdx}"
        i["inputs"][0]["constraint"] = "{edx}"
    checks += reject(binary, only("setm", early_pin), "pins the register of an early-clobber")

    def rw_pin(i, _):
        i["outputs"][0]["constraint"] = "+{rax}"
        i["inputs"][0]["constraint"] = "{eax}"
        i["clobbers"] = []
    checks += reject(binary, only("addr", rw_pin), "pins the register of an early-clobber")

    # A matching input tied to a read-write or memory output.
    def tie_rw(i, _):
        i["inputs"][0]["constraint"] = "0"
    checks += reject(binary, only("addr", tie_rw), "ties to a read-write or memory output")
    checks += reject(binary, only("setm", tie_rw), "ties to a read-write or memory output")

    print(f"{checks} asm-effect CLI checks passed")


if __name__ == "__main__":
    main()
