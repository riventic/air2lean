#!/usr/bin/env python3
"""CLI regressions for aarch64 asm blocks (A02, the aarch64 half of premise ASM-07).

`air/<os>/<version>` are fresh exports of `limbs.zig` (exports.json). The 0.17.1 aarch64-linux
translation is the retained `Limbs/Gen.lean`; 0.16.0, 0.15.2 and aarch64-macos translate to the
same text apart from the profile header. 0.14.1 exports no inline asm on any architecture, so its
functions are rejected. A block with one uncovered instruction, a wrong clobber, a missing CPU
feature, an unprobed backend or another architecture is rejected, and names the reason. Never
builds or invokes compilers.
"""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
RETAINED = HERE / "Limbs" / "Gen.lean"
VERSIONS = ("0.17.1", "0.16.0", "0.15.2")
CRC = {"schema": 1, "device": "cpu", "registers": [], "asm": [
    {"template": "crc32w %[r:w], %[n:w], w9", "constraints": ["=r", "r", "{w9}"], "clobbers": ["x17"]}]}


def load(system, version):
    docs = [json.loads(p.read_text()) for p in sorted((HERE / "air" / system / version).glob("*.json"))]
    return {d["name"].split(".", 1)[1]: d for d in docs}


def translate(binary, docs, contract=None, extra=()):
    """The result of the CLI and the output file; `contract` is a device contract."""
    with tempfile.TemporaryDirectory(prefix="air2lean-asm-a64-") as d:
        air, out = Path(d) / "air", Path(d) / "Gen.lean"
        air.mkdir()
        for name, document in docs.items():
            (air / f"{name}.json").write_text(json.dumps(document))
        out.write_text("sentinel\n")
        if contract is not None:
            (Path(d) / "cpu.json").write_text(json.dumps(contract))
            extra = (*extra, "--device-contract", str(Path(d) / "cpu.json"))
        prefix = next(iter(docs.values()))["name"].split(".", 1)[0] + "."
        result = subprocess.run([str(binary), str(air), "-o", str(out), "--namespace", "Limbs", "--prefix", prefix,
                                 "--profile", "abi64-le-v1", *extra],
                                text=True, capture_output=True, check=False, timeout=120)
        return result, out.read_text()


def edited(name, mutate):
    """The 0.17.1 aarch64-linux export of one function, its asm instruction edited."""
    document = load("linux", "0.17.1")[name]
    mutate(next(i for i in document["body"] if i["tag"] == "assembly"), document)
    return {name: document}


def reject(binary, name, mutate, *markers, contract=None, extra=()):
    result, text = translate(binary, edited(name, mutate), contract, extra)
    assert result.returncode == 1 and text == "sentinel\n", (name, markers, result.stderr)
    for marker in markers:
        assert marker in result.stderr, (marker, result.stderr)
    return 1


def replace(old, new):
    def mutate(i, _):
        assert old in i["source"], (old, i["source"])
        i["source"] = i["source"].replace(old, new)
    return mutate


def environment(binary):
    """`mrs` reads the environment: it is one device event if a contract declares the block (DEV-01), of
    a register that every CPU has, and is rejected otherwise."""
    def read(register):
        return lambda i, _: i.update(source=f"isb\nmrs %[r], {register}", volatile=True)
    def contract(register):
        return {**CRC, "asm": [{**CRC["asm"][0], "template": f"isb\nmrs %[r], {register}"}]}
    for register in ("cntvct_el0", "TPIDR_EL0"):
        result, text = translate(binary, edited("rem32", read(register)), contract(register))
        assert result.returncode == 0 and "Zig.vasm air2lean_device" in text and "airIsa" not in text, result.stderr
    checks = 2 + reject(binary, "rem32", read("cntvct_el0"), "is not on the reviewed asm allowlist",
                        "'mrs' reads the environment")
    for register in ("cntpct_el0", "nzcv", "pmccntr_el0"):
        checks += reject(binary, "rem32", read(register), f"mrs %[r], {register}': the system register is not in",
                         contract=contract(register))
    return checks


def main(binary):
    checks = 0
    retained = RETAINED.read_text()
    for system in ("linux", "macos"):
        for version in VERSIONS:
            result, text = translate(binary, load(system, version))
            assert result.returncode == 0, (system, version, result.stderr)
            if (system, version) == ("linux", "0.17.1"):
                assert text == retained, "Limbs/Gen.lean is not the fresh 0.17.1 aarch64-linux translation"
            assert text.splitlines()[1:] == retained.splitlines()[1:], (system, version)
            checks += 1
        for name, document in load(system, "0.14.1").items():
            result, text = translate(binary, {name: document})
            assert result.returncode == 1 and text == "sentinel\n", (system, name, result.stderr)
            assert "0.14.1 inline-assembly AIR uses a layout the exporter does not decode" in result.stderr, result.stderr
            checks += 1
    # Every block is a definition over the aarch64 model with its footprint theorem.
    assert retained.count("_block : Zig.Isa.A64.Block where") == 5, retained
    assert retained.count(".check = none := by decide") == 5, retained
    assert "opaque" not in retained and "Isa.X86" not in retained, retained
    checks += 1

    # One uncovered instruction or operand: no entry, with the reason.
    off = "is not on the reviewed asm allowlist"
    for new, why in (("cnt v17.8b, v9.8b", "'cnt' is not in the CPU-feature table"),
                     ("ldr w17, [x9]", "'ldr' is not in the CPU-feature table"),
                     ("wfe", "'wfe' is not in the CPU-feature table"),
                     ("hint #2", "'hint #2': only nop (#0), yield (#1), sev (#4) and sevl (#5) are modelled"),
                     ("isb ish", "'isb ish': no modelled form has these operands"),
                     ("mrs x17, cntvct_el0", "'mrs' reads the environment"),
                     ("mov w17, w31", "'w31'"),
                     ("udiv %[n], %[n:w], w9", "")):
        checks += reject(binary, "rem32", replace("udiv w17, %[n:w], w9", new), off, why)
    checks += reject(binary, "rem32", replace("\n", "; "), off, "starts a comment")
    # The clobbers: each declares what the block writes.
    checks += reject(binary, "add256", lambda i, _: i.update(clobbers=[]), "nzcv", "ASM-07")
    checks += reject(binary, "rem32", lambda i, _: i.update(clobbers=[]), "writes x17", "ASM-07")
    checks += reject(binary, "rem32", lambda i, _: i.update(clobbers=["x16"]), "writes x17", "ASM-07")
    checks += reject(binary, "rem32", lambda i, _: i.update(clobbers=["x17", "memory"]), "memory")
    # An output that the block writes before it reads its last input shares no register with one.
    def late(i, _):
        i["outputs"][1]["constraint"] = "=r"
    checks += reject(binary, "add256", late, "after a write to an output", "ASM-07")
    # `bfi` keeps the bits around the field, so it reads the destination; a field ends in the
    # operand's 8 bits; `ccmp` reads flags that an instruction before it sets.
    checks += reject(binary, "rgb565", replace("ubfx %[p:w], %[b:w], #3, #5\n", ""), "reads bits of operand 0",
                     "ASM-07")
    checks += reject(binary, "rgb565", replace("%[g:w], #2, #6", "%[g:w], #2, #7"), "reads bits of operand 2", "ASM-07")
    checks += reject(binary, "between", replace("cmp %[x], %[lo]\n", ""), "reads bits of the condition flags", "ASM-07")
    # Only LLVM's aarch64 assembler is probed.
    def self_hosted(_, d):
        d["profile"]["backend"] = "stage2_aarch64"
    checks += reject(binary, "rem32", self_hosted, "stage2_aarch64", "(A02)", extra=("--allow-unqualified-build-mode",))
    # The template of one architecture is no block of the other's model.
    def other(_, d):
        d["profile"]["target_triple"] = d["profile"]["target_triple"].replace("aarch64", "x86_64")
        d["profile"]["features"] = ["sse", "sse2"]
    checks += reject(binary, "rem32", other, off)
    # A missing CPU feature, whichever way the block is accepted.
    def crc(i, d):
        i["source"] = CRC["asm"][0]["template"]
        i["volatile"] = True
    checks += reject(binary, "rem32", crc, "crc", contract=CRC)
    def with_crc(i, d):
        crc(i, d)
        d["profile"]["features"] = sorted([*d["profile"]["features"], "crc"])
    # A covered block is defined over the model, also where a contract declares it (only an uncovered
    # block or an environment read becomes a device event, see `environment`).
    for contract in (None, CRC):
        result, text = translate(binary, edited("rem32", with_crc), contract)
        assert result.returncode == 0 and ".crc32 false .w32" in text, result.stderr
        assert "let i2 ← pure (airIsa_" in text and "Zig.vasm air2lean_device" not in text, text
    checks += 2
    checks += environment(binary)
    print(f"PASS asm-a64 CLI: {checks} checks")


if __name__ == "__main__":
    main(Path(sys.argv[1] if len(sys.argv) > 1 else HERE.parents[2] / ".lake/build/bin/air2lean"))
