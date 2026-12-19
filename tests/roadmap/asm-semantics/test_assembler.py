"""Offline controls for the ASM-08 probe. No compiler or disassembler required."""
import importlib.util
from pathlib import Path
import subprocess
import unittest
from unittest.mock import patch


spec = importlib.util.spec_from_file_location("assembler", Path(__file__).with_name("check-assembler.py"))
probe = importlib.util.module_from_spec(spec)
spec.loader.exec_module(probe)


class ProbeTests(unittest.TestCase):
    def test_string_prefix_and_implicit_operands(self):
        for stem in ("movs", "stos"):
            for suffix, reg in zip("bwlq", ("%al", "%ax", "%eax", "%rax")):
                mnemonic = stem + suffix
                inst = {"mnemonic": "rep " + mnemonic, "stem": stem, "zeroed": []}
                src = reg if stem == "stos" else "(%rsi)"
                ops = [mnemonic + "\t" + src, "%es:(%rdi)"]
                self.assertIsNone(probe.match(inst, [("rep", ops)]))
                for bad in [("repne", ops), ("rep", [ops[0], "%es:(%edi)"]),
                            ("rep", [mnemonic + "\t%rbx", ops[1]]), (mnemonic, [])]:
                    self.assertIsNotNone(probe.match(inst, [bad]))

    def test_multiline_template_keeps_function_boundaries(self):
        inst = {"template": "xorl %%eax, %%eax\nadd %%ax, %%si",
                "inputs": [], "outputs": [], "clobbers": ["eax", "esi"]}
        source, starts = probe.render("0.16.0", [("p1", inst), ("p2", inst)])
        self.assertIn(r'"int3\nxorl %%eax, %%eax\nadd %%ax, %%si\nint3"', source)
        for line, name in starts.items():
            self.assertTrue(source.splitlines()[line - 1].startswith(f"export fn {name}("))

    def test_error_lines_belong_to_preceding_function(self):
        units = [(name, {}) for name in ("p1", "p2", "p3", "p4")]
        errors = "probe.zig:1:1: error: preamble\nprobe.zig:9:3: error: end\n" \
                 "probe.zig:10:1: error: start\nprobe.zig:11:1: error: duplicate"
        failed = (subprocess.CompletedProcess([], 1, stderr=errors),
                  {15: "p4", 10: "p3", 5: "p2", 2: "p1"}, "probe.zig", {})
        passed = (subprocess.CompletedProcess([], 0), {}, "probe.zig", {})
        with patch.object(probe, "build", side_effect=[failed, passed]) as compiler:
            refused, _ = probe.compile_groups(None, "zig", "0.17.1", "stage2_llvm", "baseline", [units])
        self.assertEqual(refused, {"p2": "end", "p3": "start"})
        self.assertEqual(compiler.call_args.args[-1], [units[0], units[3]])

    def test_first_error_only_bounds_repeated_source(self):
        units = [(f"p{i}", {}) for i in range(1024)]
        bad = {name for name, _ in units[::3]}
        rendered = 0

        def build(*args):
            nonlocal rendered
            starts = dict(enumerate((name for name, _ in args[-1]), 1))
            rendered += len(starts)
            for line, name in starts.items():
                if name in bad:
                    error = f"probe.zig:{line}:1: error: refused"
                    return subprocess.CompletedProcess([], 1, stderr=error), starts, "probe.zig", {}
            return subprocess.CompletedProcess([], 0), starts, "probe.zig", dict.fromkeys(starts.values())

        with patch.object(probe, "build", side_effect=build):
            refused, decoded = probe.compile_groups(None, "zig", "0.17.1", "stage2_llvm", "baseline", [units])
        self.assertEqual(set(refused), bad)
        self.assertEqual(set(decoded), {name for name, _ in units} - bad)
        self.assertLess(rendered, 16 * len(units))

    def test_require_both_markers_in_same_function(self):
        text = """0 <probe.p1>:
 0: int3
 1: nop
2 <p2>:
 2: int3
 3: nop
 4: int3
"""
        with patch.object(probe, "objdump_tool", return_value="objdump"), \
                patch.object(subprocess, "run", return_value=subprocess.CompletedProcess([], 0, text)):
            self.assertEqual(probe.disassemble(Path("probe.o")), {"p2": [("nop", [])]})

    def test_clobbers_cover_aliases_and_address_registers(self):
        inst = {"clobbers": ["rcx"], "outputs": [], "inputs": [{"constraint": "r"}]}
        self.assertIn("clobbered", probe.placement(inst, {0: "%cl"}, []))
        self.assertIn("clobbered", probe.placement(inst, {}, ["8(%rax,%rcx,4)"]))
        self.assertIsNone(probe.placement(inst, {0: "%dl"}, ["(%rax)"]))

    def test_batch_surviving_instances_after_compiler_crash(self):
        units = [(f"p{i}", {}) for i in range(100)]

        crashes = {"p0"}

        def build(*args):
            names = [name for name, _ in args[-1]]
            crash = not crashes.isdisjoint(names)
            result = subprocess.CompletedProcess([], -6 if crash else 0, stderr="aborted" if crash else "")
            return result, {}, "probe.zig", {} if crash else dict.fromkeys(names, [("nop", [])])

        with patch.object(probe, "build", side_effect=build) as compiler:
            refused, decoded = probe.compile_groups(None, "zig", "0.17.1", "stage2_llvm", "baseline", [units])
        self.assertEqual(refused, {"p0": "aborted"})
        self.assertEqual(set(decoded), {name for name, _ in units[1:]})
        self.assertLessEqual(compiler.call_count, probe.PROBE_FIRST + 2)

        # A second failing batch must still probe every survivor, including the last
        # instance even if the first three of the remaining batch all crash.
        crashes.update(["p3", "p4", "p5", "p98"])
        with patch.object(probe, "build", side_effect=build):
            refused, decoded = probe.compile_groups(None, "zig", "0.17.1", "stage2_llvm", "baseline", [units])
        self.assertEqual(set(refused), crashes)
        self.assertEqual(set(decoded), {name for name, _ in units} - crashes)


if __name__ == "__main__":
    unittest.main()
