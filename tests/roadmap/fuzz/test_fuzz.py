#!/usr/bin/env python3
"""Offline Q01 regressions: generator determinism, oracles and shrinker minimality.

Synthetic oracles stand in for the translator and compilers; nothing here runs a tool.
"""
import hashlib
import json
import math
from pathlib import Path
import random
import struct
import sys
import tempfile
import unittest
from unittest import mock

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import air_fuzz  # noqa: E402
import shrink  # noqa: E402
import softfloat  # noqa: E402
import zig_gen  # noqa: E402
import start_memory  # noqa: E402  (in scripts/, on the path through zig_gen)

# A generated module's start memory: without and with the oracle of arbitrary words.
MEM0 = "def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ []"
MEM0_WORDS = "def mem0 (σ : Zig.Placement) (arbitrary : Array (BitVec 64)) : Zig.Mem := { Zig.Mem.ofGlobals σ [] with arbitrary }"


class DeltaDebugging(unittest.TestCase):
    def test_ddmin_is_one_minimal(self):
        calls = []

        def fails(items):
            calls.append(len(items))
            return 3 in items and 11 in items

        self.assertEqual(shrink.ddmin(range(20), fails), [3, 11])

    def test_ddmin_can_remove_everything(self):
        self.assertEqual(shrink.ddmin([1, 2, 3], lambda items: True), [])

    def test_json_shrinks_to_failing_core(self):
        doc = {"a": [1, 2, {"bad": 7, "x": "long string"}], "b": "y", "c": {"d": [None, True]}}

        def fails(value):
            return any(isinstance(n, dict) and n.get("bad") == 7 for _, n in shrink.nodes(value))

        self.assertEqual(shrink.shrink_json(doc, fails), {"bad": 7})

    def test_bytes_shrink_to_failing_token(self):
        data = b'{"schema": 11, "extra": "\\uZZZZ", "name": "f"}'
        self.assertEqual(shrink.shrink_bytes(data, lambda b: b"\\uZ" in b), b"\\uZ")


class AirFuzz(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.corpus = air_fuzz.load_corpus()
        cls.vocab = air_fuzz._vocabulary(cls.corpus)

    def test_generation_is_reproducible(self):
        for seed in range(40):
            first = air_fuzz.generate(seed, self.corpus, self.vocab)
            self.assertEqual(first, air_fuzz.generate(seed, self.corpus, self.vocab))
        distinct = {tuple(air_fuzz.generate(s, self.corpus, self.vocab)[0]) for s in range(40)}
        self.assertGreater(len(distinct), 35)

    def test_legacy_corpus_keeps_its_seeds(self):
        # The mixed corpus (CI's first run, the committed regressions' seeds) is unchanged: the
        # schema-11 in-file seeds first, then every golden file.
        names = [name for name, _ in self.corpus[:3]]
        self.assertEqual(names, ["builtin:ident", "builtin:call", "builtin:global"])
        self.assertTrue(all(docs[0]["schema"] == 11 and docs[0]["zig_version"] == "0.16.0"
                            for _, docs in self.corpus[:3]))
        self.assertEqual(self.vocab[3:], ([], []))

    def test_version_corpus_is_that_versions_air_only(self):
        for version in air_fuzz.supported_versions():
            corpus = air_fuzz.load_corpus(version)
            seeds = corpus[:4]
            self.assertEqual([name for name, _ in seeds], ["builtin:ident", "builtin:call", "builtin:global", "builtin:void"])
            for _, docs in corpus:
                for doc in docs:
                    self.assertEqual(doc["zig_version"], version)
                    # Older versions also have legacy schema-11 goldens (no profile).
                    if doc["schema"] == 12:
                        self.assertEqual(doc["profile"]["zig_version"], version)
            self.assertTrue(all(docs[0]["schema"] == 12 for _, docs in seeds))
            # The seeds use the version's schema-12 fields: module, typed callee, full pointer type.
            self.assertEqual(seeds[1][1][0]["body"][1]["callee"]["module"], "root")
            self.assertIn("address_space", seeds[2][1][0]["types"][3])
            sources = {name for name, _ in corpus[4:]}
            self.assertTrue(any(name.startswith("tests/golden/") for name in sources), version)
        corpus = air_fuzz.load_corpus("0.17.1")
        tags, _, _, foreign, others = air_fuzz._vocabulary(corpus, "0.17.1")
        # 0.17's renamed tags come from its exports (fixture manifests too), 0.16's names are foreign.
        self.assertTrue({"bit_cast", "bit_cast_safe", "ptr_cast", "int_cast", "div_ceil"} <= set(tags))
        self.assertTrue({"bitcast", "intcast", "struct_field_val", "bool_and"} <= set(foreign))
        self.assertFalse(set(foreign) & set(tags))
        self.assertEqual(sorted(others), sorted(set(air_fuzz.supported_versions()) - {"0.17.1"}))

    def test_type_sweep_changes_one_type_of_every_tag(self):
        corpus = air_fuzz.seed_set("0.17.1")
        before = json.dumps(corpus)
        cases = list(air_fuzz.type_sweep(corpus, 1))
        self.assertEqual(json.dumps(corpus), before)  # each case is a changed copy
        self.assertEqual({tag for _, tag, _ in cases},
                         {"arg", "ret", "call", "load", "block", "br", "wrap_optional", "is_non_null", "is_null", "cmp_eq"})
        by_what = {what: docs for docs, _, what in cases}
        self.assertEqual(len(by_what), len(cases))
        load = "builtin:global inst 0 load: result -> ('ptr', 'one')"
        self.assertEqual(by_what[load][0]["body"][0]["ty"], 3)
        # The operand becomes a new parameter, or an earlier instruction, of the wrong type.
        doc = by_what["builtin:void inst 2 wrap_optional: operand 0 -> parameter ('bool', None)"][0]
        self.assertEqual((doc["params"], doc["body"][0]), ([4], dict(id=9, tag="arg", ty=4, param=0)))
        self.assertEqual(doc["body"][2]["args"], [{"inst": 9}])
        doc = by_what["builtin:void inst 7 cmp_eq: operand 1 -> instruction ('optional', None)"][0]
        self.assertEqual(doc["body"][6]["args"], [{"inst": 3}, {"inst": 2}])

    def test_version_generation_is_reproducible_and_uses_the_version_mutations(self):
        corpus = air_fuzz.load_corpus("0.17.1")
        vocab = air_fuzz._vocabulary(corpus, "0.17.1")
        steps = []
        for seed in range(300):
            first = air_fuzz.generate(seed, corpus, vocab)
            self.assertEqual(first, air_fuzz.generate(seed, corpus, vocab))
            steps += first[1]["steps"]
        self.assertTrue(any("zig_version" in step for step in steps))
        foreign = set(vocab[3])
        self.assertTrue(any(step.startswith("doc") and " tag " in step and step.rsplit("-> ", 1)[1] in foreign
                            for step in steps))

    def test_emit_oracle(self):
        header = "-- air2lean-profile: {}\n"
        self.assertIsNone(air_fuzz.classify_emit(0, "", header + "def f := 1\n"))
        self.assertEqual(air_fuzz.classify_emit(
            0, "", header + '(air2lean_emitter_placeholder "unbound inst 3")'), "emit:placeholder")
        # The CLI's fail-closed rejection of a placeholder is still a checker gap, so a finding.
        self.assertEqual(air_fuzz.classify_emit(
            1, "error: EMITTER_PLACEHOLDER: translator bug", air_fuzz.SENTINEL), "emit:placeholder")
        self.assertEqual(air_fuzz.classify_emit(0, "", "garbage"), "emit:bad-output")
        self.assertIsNone(air_fuzz.classify_emit(1, "x.json: offset 3: expected: \"", air_fuzz.SENTINEL))
        self.assertEqual(air_fuzz.classify_emit(1, "", air_fuzz.SENTINEL), "emit:untyped-rejection")
        self.assertEqual(air_fuzz.classify_emit(1, "e", header), "emit:partial-output")
        self.assertEqual(air_fuzz.classify_emit(1, "PANIC at Foo", air_fuzz.SENTINEL), "emit:internal-panic")
        self.assertEqual(air_fuzz.classify_emit(-11, "", ""), "emit:exit--11")
        self.assertEqual(air_fuzz.classify_emit(None, "", ""), "emit:timeout")

    def test_diagnostics_oracle(self):
        def report(status, codes):
            return json.dumps({"kind": "air2lean-check-diagnostics", "status": status,
                               "diagnostics": [{"code": c} for c in codes]})

        self.assertIsNone(air_fuzz.classify_diagnostics(0, report("checked", []), ""))
        self.assertIsNone(air_fuzz.classify_diagnostics(1, report("rejected", ["JSON_SYNTAX"]), ""))
        self.assertEqual(air_fuzz.classify_diagnostics(1, report("checked", []), ""), "diag:status-mismatch")
        self.assertEqual(air_fuzz.classify_diagnostics(1, report("rejected", ["NEW_CODE"]), ""),
                         "diag:unknown-code")
        self.assertEqual(air_fuzz.classify_diagnostics(1, report("rejected", ["PREREQUISITE_SKIPPED"]), ""),
                         "diag:untyped-rejection")
        self.assertEqual(air_fuzz.classify_diagnostics(1, report("rejected", ["EMITTER_PLACEHOLDER"]), ""),
                         "diag:placeholder")
        self.assertIsNone(air_fuzz.classify_diagnostics(1, report("rejected", ["PACKED_LAYOUT"]), ""))
        self.assertEqual(air_fuzz.classify_diagnostics(0, "{", ""), "diag:not-json")
        self.assertEqual(air_fuzz.classify_diagnostics(134, "", ""), "diag:exit-134")

    def test_modes_must_agree_except_for_diagnostic_limits(self):
        self.assertIsNone(air_fuzz.disagreement(1, 1, {"JSON_SYNTAX"}))
        self.assertIsNone(air_fuzz.disagreement(0, 1, {"INPUT_LIMIT"}))
        self.assertEqual(air_fuzz.disagreement(0, 1, {"INPUT_LIMIT", "TYPE_FAILURE"}), "mode-disagreement")
        self.assertEqual(air_fuzz.disagreement(1, 0, set()), "mode-disagreement")
        report = json.dumps({"diagnostics": [{"code": "INPUT_LIMIT"}, {"code": "PREREQUISITE_SKIPPED"}]})
        self.assertEqual(air_fuzz.diagnostic_codes(report), {"INPUT_LIMIT"})
        self.assertEqual(air_fuzz.diagnostic_codes("{"), set())

    def test_case_shrinks_to_minimal_input(self):
        def fake(binary, files, modes=("emit", "diag"), timeout=0):
            for data in files:
                try:
                    doc = json.loads(data)
                except ValueError:
                    continue
                if any(isinstance(n, dict) and n.get("tag") == "bad" for _, n in shrink.nodes(doc)):
                    return "emit:placeholder", {}
            return None, {}

        big = json.loads(json.dumps(self.corpus[0][1][0]))
        big["body"][0]["tag"] = "bad"
        files = [air_fuzz._dump(self.corpus[1][1][0]), air_fuzz._dump(big), b"{"]
        with mock.patch.object(air_fuzz, "evaluate", fake):
            shrunk = air_fuzz.shrink_case("unused", files, "emit:placeholder")
        self.assertEqual([json.loads(f) for f in shrunk], [{"tag": "bad"}])

    def test_committed_regressions_are_well_formed(self):
        cases = sorted(p for p in air_fuzz.REGRESSIONS.glob("seed-*") if p.is_dir())  # `zig-*`: the test below
        self.assertTrue(cases, "expected at least one committed shrunk regression")
        for case in cases:
            meta = json.loads((case / "case.json").read_text())
            self.assertEqual(case.name, air_fuzz.case_name(meta["seed"], meta.get("zig_version")))
            self.assertIn(meta["expected_exit"], (0, 1))
            self.assertTrue(meta["original_failure"])
            self.assertTrue(list(case.glob("[0-9][0-9].json")))


def _program(body, ret=("lit", "u32", 0), funcs=(), globals_=(), profile=None):
    work = {"name": "work", "params": [["p0", "u32"], ["p1", "u32"]], "err": False,
            "body": json.loads(json.dumps(body)), "ret": list(ret)}
    program = {"seed": 0, "globals": [dict(g) for g in globals_], "funcs": list(funcs) + [work]}
    if profile:
        program["profile"] = profile
    return program


LIT = lambda ty, v: ["lit", ty, v]  # noqa: E731
EXT_TYPES = {"ints": ["i7", "u9", "i33"], "floats": ["f32"], "elem": "i7", "len": 3, "fields": {"x": "i7", "y": "u9"},
             "opt": "u9"}


def _ext(body, ret=("lit", "u32", 0), funcs=(), globals_=(), types=EXT_TYPES):
    return {**_program(body, ret, funcs, globals_, "ext"), "types": json.loads(json.dumps(types))}


LANG_TYPES = {**EXT_TYPES, "packed": {"a": "u5", "c": "i9"}, "vec": {"len": 3, "elem": "u7"}, "tuple": ["u32", "i7"],
              "mat": {"rows": 2, "cols": 3}, "bunion": {"a": "u32", "b": "i16"}, "sarr": 3}


def _lang(body, ret=("lit", "u32", 0), funcs=(), globals_=()):
    return {**_program(body, ret, funcs, globals_, "lang"), "types": json.loads(json.dumps(LANG_TYPES))}


MEM_TYPES = {**LANG_TYPES, "mu": {"a": "u32", "b": "i7"}, "pu": 5}


def _mem(body, ret=("lit", "u32", 0)):
    return {**_program(body, ret, (), (), "mem"), "types": json.loads(json.dumps(MEM_TYPES))}


class MemProfile(unittest.TestCase):
    """The mem profile: unions in memory (`MemGen`)."""

    def run_mem(self, body, ret, zig=None):
        program = _mem(body, ret)
        self.assertIsNone(zig_gen.typecheck_error(program))
        return zig_gen.evaluate(program, zig)[0]

    def test_generation_is_deterministic_well_typed_and_covers_the_family(self):
        found = set()
        for seed in range(60):
            program = zig_gen.generate(seed, "mem")
            self.assertEqual(program, zig_gen.generate(seed, "mem"))
            self.assertIsNone(zig_gen.typecheck_error(program), seed)
            found |= zig_gen.features(program)
            self.assertIn("const MU = union(enum)", zig_gen.render(program))
        self.assertLessEqual({"union_mem", "union_ptr", "extern_union", "packed_union"}, found)
        # The mem tags are not lang: a lang program with one is rejected.
        self.assertEqual(zig_gen.typecheck_error(_lang([["let_xu", "xu1", LIT("u32", 1)]])), "TypeError_: statement let_xu")

    def test_tagged_union_places(self):
        var = lambda n: ["var", n]  # noqa: E731
        # Field writes and reads check the tag; a payload pointer and a field pointer write in place.
        body = [["let_mu", "mu1", "a", LIT("u32", 5)], ["fset_u", ["uv", "mu1"], "a", "+%=", LIT("u32", 2)],
                ["fptr_u", "q2", ["uv", "mu1"], "a"], ["store", "q2", "+%=", LIT("u32", 10)],
                ["swp_u", ["uv", "mu1"], ["pp3", "+%=", LIT("u32", 100)], ["pp4", "=", LIT("i7", 1)]]]
        self.assertEqual(self.run_mem(body, ["ufield", ["uv", "mu1"], "a"]), {"ok": 117})
        self.assertEqual(self.run_mem(body + [["fset_u", ["uv", "mu1"], "b", "=", LIT("i7", 1)]], LIT("u32", 0)),
                         {"panic": "inactiveUnionField"})
        bad_ptr = [["let_mu", "mu1", "n", None], ["fptr_u", "q2", ["uv", "mu1"], "a"]]
        self.assertEqual(self.run_mem(bad_ptr, LIT("u32", 0)), {"panic": "inactiveUnionField"})
        # Through a `*MU` to an array item and a struct field; a value capture is a copy.
        body = [["let_mua", "ma1", [["n", None], ["b", LIT("i7", -3)]]], ["ptr_u", "uq2", ["ua", "ma1", 1]],
                ["let_ms", "ms3", LIT("u8", 7), "a", LIT("u32", 1)], ["let", "x4", "i7", LIT("i7", 0)],
                ["let", "x5", "u32", LIT("u32", 0)],
                ["sw_u", ["up", "uq2"], [["c6", []], ["c7", [["set_u", ["ua", "ma1", 1], "a", LIT("u32", 9)],
                                                             ["set", "x4", "=", var("c7")],
                                                             ["set_msk", "ms3", "+%=", LIT("u8", 3)]]], []]],
                ["if", ["uis", ["ua", "ma1", 0], "n"], [["set", "x5", "=", LIT("u32", 1)]], []]]
        self.assertEqual(self.run_mem(body, ["ufield", ["up", "uq2"], "a"]), {"ok": 9})
        self.assertEqual(self.run_mem(body, ["conv", "widen", "u8", "u32", ["msk", "ms3"]]), {"ok": 10})
        self.assertEqual(self.run_mem(body, ["conv", "bitcast", "i32", "u32", ["conv", "widen", "i7", "i32", var("x4")]]),
                         {"ok": 4294967293})
        self.assertEqual(self.run_mem(body, var("x5")), {"ok": 1})

    def test_extern_and_packed_unions_alias_their_bits(self):
        body = [["let_xu", "xu1", LIT("u32", 0x11223344)], ["set_xu", "xu1", "b", 3, "=", LIT("u8", 0xAA)],
                ["xptr", "q2", "xu1", "h", 0], ["store", "q2", "+%=", LIT("u16", 1)],
                ["let_pu", "pn3", "y", LIT("i5", -1)]]
        self.assertEqual(self.run_mem(body, ["xread", "xu1", "w", 0]), {"ok": 0xAA223345})
        self.assertEqual(self.run_mem(body, ["conv", "widen", "u16", "u32", ["xread", "xu1", "h", 1]]), {"ok": 0xAA22})
        # `i5` has padding bits. From 0.17 LLVM code extends them by the type of the member written,
        # so the member of the other sign is poison when the top bit is set, and only then.
        poison = {"illegal": "packedUnionPadding", "model": "unspecified"}
        unsigned = ["conv", "widen", "u5", "u32", ["pread", "pn3", "x"]]
        signed = ["conv", "bitcast", "i32", "u32", ["conv", "widen", "i5", "i32", ["pread", "pn3", "y"]]]
        self.assertEqual(self.run_mem(body, unsigned, "0.16.0"), {"ok": 31})
        self.assertEqual(self.run_mem(body, unsigned, "0.17.1"), poison)
        self.assertEqual(self.run_mem(body, unsigned), poison)
        self.assertEqual(self.run_mem(body, signed), {"ok": 0xFFFFFFFF})
        self.assertEqual(self.run_mem(body + [["set_pu", "pn3", "y", LIT("i5", 15)]], unsigned), {"ok": 15})
        body.append(["set_pu", "pn3", "x", LIT("u5", 30)])
        self.assertEqual(self.run_mem(body, unsigned), {"ok": 30})
        self.assertEqual(self.run_mem(body, signed), poison)
        self.assertEqual(zig_gen.verify([poison], "FUZZ 0 fail Zig.Error.unspecified\n", "lean"), [])
        self.assertEqual(len(zig_gen.verify([poison], "FUZZ 0 ok 31\n", "lean")), 1)

    def test_mem_control_program_and_seeded_bugs(self):
        program = zig_gen.mem_control_program()
        outcomes = zig_gen.evaluate(program)
        self.assertEqual([o.get("panic") for o in outcomes].count("inactiveUnionField"), 2)
        self.assertEqual(outcomes[1], {"ok": 503})
        # The shapes the translator emits for it on Zig 0.17.1 (`work` of the control's Gen.lean).
        gen = ("let i12 ← pure (i11 == MUTag.a)\n"
               "Zig.store (α := MUTag) 1 (i23.add 4) MUTag.b\n"
               "let i64 ← Zig.callM (Zig.ptrProject i63 (·.elem 1 (1 : BitVec 64)))\n"
               "let i27 ← Zig.callM (Zig.ptrProject i22 (·.elem 8 (1 : BitVec 64)))\n")
        bugs = zig_gen.control_bugs("mem")
        self.assertEqual(bugs, ["union-tag-unchecked", "union-tag-at-payload", "extern-byte-off-by-one"])
        seeded = {name: zig_gen.seed_bug(gen, name) for name in bugs}
        self.assertIn("let i12 ← pure true\n", seeded["union-tag-unchecked"])
        self.assertIn("(i23.add 0) MUTag.b", seeded["union-tag-at-payload"])
        self.assertIn("(·.elem 1 (2 : BitVec 64))", seeded["extern-byte-off-by-one"])
        self.assertIn("(·.elem 8 (1 : BitVec 64))", seeded["extern-byte-off-by-one"])  # a union item: unchanged
        self.assertNotIn("union-tag-unchecked", zig_gen.control_bugs("ext"))

    def test_a_union_with_a_live_field_pointer_is_not_written_whole(self):
        pinned = [["let_mu", "mu1", "a", LIT("u32", 5)], ["fptr_u", "q2", ["uv", "mu1"], "a"],
                  ["ptr_u", "uq3", ["uv", "mu1"]], ["set_u", ["up", "uq3"], "b", LIT("i7", 1)]]
        self.assertEqual(zig_gen.typecheck_error(_mem(pinned)),
                         "TypeError_: a union with a live field pointer written whole")
        # Once the pointer's block ends, the union may be written whole again.
        scoped = [["let_mu", "mu1", "a", LIT("u32", 5)], ["if", LIT("bool", True), [["fptr_u", "q2", ["uv", "mu1"], "a"]], []],
                  ["set_u", ["uv", "mu1"], "b", LIT("i7", 1)]]
        self.assertIsNone(zig_gen.typecheck_error(_mem(scoped)))
        for seed in range(60):
            for _, node in shrink.nodes(zig_gen.generate(seed, "mem")):
                if isinstance(node, list) and node[:1] == ["swp_u"]:
                    self.assertEqual(len(node), 4)


def _conc(cells, tasks, ret=("var", "pr1"), relaxed=0, opts=(0, 0, 0)):
    """A conc program with one block `pr1`; a task is `(args, body, ret)`."""
    par = ["par", "pr1", list(opts), cells, [{"args": a, "body": b, "ret": r} for a, b, r in tasks]]
    return {**_program([par], ret, (), (), "conc"), "types": json.loads(json.dumps(LANG_TYPES)), "relaxed": relaxed}


class ConcProfile(unittest.TestCase):
    """The conc profile: threads (`ConcGen`)."""

    SUM = ["rmw", "ca2", "u32", "add", 0, LIT("u32", 5)]
    LOCK = ["lock", "cm3", "mutex", [["cg4", "u8", "xor", LIT("u8", 1)]], ["cp5", "u8", LIT("u8", 250), LIT("u8", 9)]]
    EVENT = ["pub", "cd6", "u32", LIT("u32", 7), 1]

    def test_generation_is_deterministic_well_typed_and_covers_the_family(self):
        found, outcomes = set(), []
        for seed in range(150):
            program = zig_gen.generate(seed, "conc")
            self.assertEqual(program, zig_gen.generate(seed, "conc"))
            self.assertIsNone(zig_gen.typecheck_error(program), seed)
            found |= zig_gen.features(program)
            outcomes += zig_gen.evaluate(program)
            for zig in (None, "0.15.2"):
                source = zig_gen._renderer(program, zig).source("fuzz_c", [])
                self.assertEqual("std.Io" in source, zig is None and zig_gen._renderer(program).needs_io, seed)
        self.assertEqual(found, set(zig_gen.CONC_FEATURES))
        # Most outcomes are values; some inputs have several threads that panic.
        self.assertGreater(sum("ok" in o for o in outcomes), len(outcomes) * 2 // 3)
        self.assertTrue(any("also" in o for o in outcomes))

    def test_a_block_has_the_value_of_every_schedule(self):
        update = lambda v: [["c_rmw", "ca2", "Add", "acq_rel", LIT("u32", v)],  # noqa: E731
                            ["c_lock", "cm3", "defer", [["g_set", "cg4", "^=", LIT("u8", v)], ["g_pair", "cp5", LIT("u8", v)]]]]
        tasks = [([], update(3) + [["c_pub", "cd6"]], ["tl"]),
                 ([["v7", "i7", LIT("i7", -1)]],
                  update(4) + [["c_obs", "cl8", "u8", "cm3", 1], ["c_wait", "cl9", "u32", "cd6"], ["tl_set", "+%=", ["var", "cl9"]]],
                  ["bin", "+%", ["tl"], ["conv", "widen", "u8", "u32", ["var", "cl8"]]])]
        want = 0
        # out[0], out[1] = 7 + 7 + (250 + 9) % 256, ca2, cg4, cp5[0], cp5[1], cd6
        for value in (7, 17, 5 + 3 + 4, 1 ^ 3 ^ 4, (250 + 7) % 256, 9 - 7, 7):
            want = (want * 31 + value) % 2**32
        cells = [self.SUM, self.LOCK, self.EVENT]
        program = _conc(cells, tasks)
        self.assertIsNone(zig_gen.typecheck_error(program))
        self.assertEqual(zig_gen.evaluate(program)[0], {"ok": want})

    def test_programs_with_a_schedule_dependent_result_are_rejected(self):
        done = ([], [["c_pub", "cd6"]], LIT("u32", 0))
        wait = ([], [["c_wait", "cl9", "u32", "cd6"]], ["var", "cl9"])
        self.assertIsNone(zig_gen.typecheck_error(_conc([self.EVENT], [done, wait])))
        cases = {
            "another group's update": _conc([self.SUM], [([], [["c_rmw", "ca2", "Xor", "acq_rel", LIT("u32", 1)]], LIT("u32", 0))]),
            "a wait before the task that publishes": _conc([self.EVENT], [wait, done]),
            "an event that is never set": _conc([self.EVENT], [([], [], LIT("u32", 0))]),
            "two publications": _conc([self.EVENT], [done, done]),
            "a publication that may not happen": _conc([self.EVENT], [([], [["if", LIT("bool", True), [["c_pub", "cd6"]], []]],
                                                                      LIT("u32", 0))]),
            "a guarded variable without its lock": _conc([self.LOCK], [([], [["g_set", "cg4", "^=", LIT("u8", 1)]], LIT("u32", 0))]),
            "a lock taken twice": _conc([self.LOCK], [([], [["c_lock", "cm3", "end", [["c_lock", "cm3", "end", []]]]], LIT("u32", 0))]),
            "a cell outside its block": {**_conc([self.SUM], [([], [], LIT("u32", 0))]), "funcs": [
                {"name": "work", "params": [], "err": False, "ret": LIT("u32", 0),
                 "body": [["c_rmw", "ca2", "Add", "acq_rel", LIT("u32", 1)]]}]},
        }
        # Locks are taken in one order: the second one inside the first, never the other way round.
        second = ["lock", "cm7", "spin", [], ["cp8", "u8", LIT("u8", 1), LIT("u8", 2)]]
        nest = lambda a, b: _conc([self.LOCK, second], [([], [["c_lock", a, "end", [["c_lock", b, "end", []]]]], LIT("u32", 0))])  # noqa: E731
        self.assertIsNone(zig_gen.typecheck_error(nest("cm3", "cm7")))
        cases["a lock order cycle"] = nest("cm7", "cm3")
        for name, program in cases.items():
            self.assertIsNotNone(zig_gen.typecheck_error(program), name)

    def test_several_panicking_threads(self):
        zero = LIT("u32", 0)
        divide = ([["v7", "u32", ["var", "p1"]]], [["let", "x8", "u32", ["div", "/", "u32", LIT("u32", 9), ["var", "v7"], False]]],
                  ["var", "x8"])
        narrow = ([["v9", "u32", ["var", "p0"]]], [["let", "x10", "u8", ["conv", "intcast", "u32", "u8", ["var", "v9"]]]],
                  ["conv", "widen", "u8", "u32", ["var", "x10"]])
        program = _conc([], [divide, narrow])
        self.assertIsNone(zig_gen.typecheck_error(program))
        outcomes = dict(zip(zig_gen.EXT_INPUTS, zig_gen.evaluate(program)))
        self.assertIn("ok", outcomes[(1, 2)])
        self.assertEqual(outcomes[(7, 0)], {"panic": "divideByZero"})
        both = {**_conc([], [divide, narrow]), "funcs": json.loads(json.dumps(program["funcs"]).replace('["var", "p1"]', json.dumps(zero)))}
        outcomes = dict(zip(zig_gen.EXT_INPUTS, zig_gen.evaluate(both)))
        self.assertEqual(outcomes[(4294967295, 7)], {"panic": "divideByZero", "also": ["integerOutOfBounds"]})
        self.assertEqual(outcomes[(1, 2)], {"panic": "divideByZero"})

    def test_verify_accepts_any_first_panic_and_no_other_schedule_difference(self):
        policy = zig_gen.panic_policy()
        first, second = (f"fail Zig.Error.{policy[p]}" for p in ("divideByZero", "integerOutOfBounds"))
        expected = [{"ok": 3}, {"panic": "divideByZero", "also": ["integerOutOfBounds"]}]
        lean = lambda *lines: zig_gen.verify(expected, "\n".join(lines), "lean")  # noqa: E731
        self.assertEqual(lean("FUZZ 0 ok 3", f"FUZZ 1 {second}", f"FUZZALT 1 {first}"), [])
        self.assertTrue(lean("FUZZ 0 ok 3", "FUZZALT 0 ok 4", f"FUZZ 1 {first}"))
        self.assertTrue(lean("FUZZ 0 ok 3", f"FUZZALT 0 {first}", f"FUZZ 1 {first}"))
        self.assertTrue(lean("FUZZ 0 ok 3", f"FUZZ 1 {first}", "FUZZALT 1 fail Zig.Error.illegal"))
        self.assertTrue(lean("FUZZ 0 ok 3", f"FUZZ 1 {first}", "FUZZALT 1 ok 0"))
        native = lambda *lines: zig_gen.verify(expected, "\n".join(lines), "native")  # noqa: E731
        self.assertEqual(native("FUZZSTART 0", "FUZZ 0 ok 3", "FUZZ 1 panic integerOutOfBounds", "FUZZSTOP"), [])
        self.assertTrue(native("FUZZSTART 0", "FUZZ 0 varies 3", "FUZZ 1 panic divideByZero", "FUZZSTOP"))
        self.assertTrue(native("FUZZSTART 0", "FUZZ 0 ok 3", "FUZZSTOP"))  # it stopped without a panic
        self.assertTrue(native("FUZZSTART 0", "FUZZ 0 ok 3", "FUZZEXIT 124"))  # a deadlock

    def test_harness_goes_on_after_a_panic_and_stops_a_deadlock(self):
        script = ("import sys, time\nfirst = int(sys.argv[1])\nprint('FUZZSTART', first, file=sys.stderr, flush=True)\n"
                  "for k in range(first, 4):\n"
                  "    if k == 1: print('FUZZ 1 panic divideByZero\\nFUZZSTOP', file=sys.stderr); sys.exit(0)\n"
                  "    if k == 3: time.sleep(60)\n"
                  "    print('FUZZ', k, 'ok', k, file=sys.stderr, flush=True)\n")
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(zig_gen, "HARNESS_TIMEOUT", 2):
            path = Path(tmp) / "harness.py"
            path.write_text(script)
            text = zig_gen.run_harness([sys.executable, str(path)], 4)
        self.assertEqual(text.splitlines(), ["FUZZSTART 0", "FUZZ 0 ok 0", "FUZZ 1 panic divideByZero", "FUZZSTOP",
                                             "FUZZSTART 2", "FUZZ 2 ok 2", "FUZZEXIT 124"])
        expected = [{"ok": 0}, {"panic": "divideByZero"}, {"ok": 2}]
        self.assertEqual(zig_gen.verify(expected, "\n".join(text.splitlines()[:-1]), "native"), [])
        self.assertTrue(zig_gen.verify(expected + [{"ok": 3}], text, "native"))

    def test_lean_checks_run_a_spawning_entry_under_many_schedules(self):
        gen = (f"\n{MEM0}\ndef dispatch : Tgt → Zig.ConcM Tgt Unit\n"
               "def entry (p0 : Zig.Io) (p1 : BitVec 32) (p2 : BitVec 32) : Zig.ConcM Tgt (BitVec 32) := do")
        text = zig_gen.lean_checks(gen, "Fuzzc1", [{"ok": 1}] * 8)
        self.assertIn("(Fuzzc1.entry {} 1#32 2#32)", text)
        self.assertIn("Fuzzc1.dispatch", text)
        self.assertIn(f"List.range {zig_gen.MODEL_SCHEDULES}", text)
        single = zig_gen.lean_checks(f"{MEM0}\ndef entry (p0 : BitVec 32) (p1 : BitVec 32) : Zig.ConcM Tgt (BitVec 32) := do",
                                     "Fuzzc1", [{"ok": 1}] * 8)
        self.assertIn("(fun t => nomatch t)", single)
        self.assertNotIn("HasEnv", text + single)
        legacy = zig_gen.lean_checks(f"\n{MEM0}\ndef dispatch [Zig.Os.HasEnv] : Tgt → Zig.ConcM Tgt Unit\ndef entry [Zig.Os.HasEnv] "
                                     "(p0 : BitVec 32) (p1 : BitVec 32) : Zig.ConcM Tgt (BitVec 32) := do", "Fuzzc1", [{"ok": 1}] * 8)
        self.assertIn("instance : Zig.Os.HasEnv", legacy)
        self.assertIn("Fuzzc1.dispatch", legacy)
        # A program whose block is never reached spawns nothing and keeps the `std.Io` parameter.
        unreached = zig_gen.lean_checks(f"{MEM0}\ndef entry (p0 : Zig.Io) (p1 : BitVec 32) (p2 : BitVec 32) : Zig.MemM (BitVec 32) := do",
                                        "Fuzzc1", [{"ok": 1}] * 8)
        self.assertIn("((Fuzzc1.entry {} 1#32 2#32).run' (Fuzzc1.mem0 .fresh))", unreached)

    def test_control_program_and_seeded_bugs(self):
        program = zig_gen.conc_control_program()
        self.assertTrue(all("ok" in o for o in zig_gen.evaluate(program)))
        # The shapes the translator emits on Zig 0.17.1 (first line of the lock) and 0.15.2 (second).
        gen = ("let i6 ← Zig.cmpxchgAsC Zig.AtomicOrder.acquire Zig.AtomicOrder.relaxed 4 i5 Io_Mutex_State.unlocked x\n"
               "let i7 ← Zig.atomicRmwC Zig.RmwOp.or false Zig.AtomicOrder.acquire 4 i5 (1 : BitVec 32)\n"
               "let _i8 ← Zig.atomicRmwC Zig.RmwOp.add false Zig.AtomicOrder.acqRel 4 i5 (1 : BitVec 32)\n"
               "Zig.atomicStoreC Zig.AtomicOrder.release 4 i7 (1 : BitVec 32)\n"
               "let _i60 ← Zig.joinC v32\n"
               "let i117 ← Zig.callMC (Zig.tlsPtr 0)\n")
        seeded = {name: zig_gen.seed_bug(gen, name) for name in zig_gen.control_bugs("conc")}
        self.assertEqual(len(set(seeded.values()) - {gen}), 5)
        self.assertIn("cmpxchgAsC Zig.AtomicOrder.relaxed Zig.AtomicOrder.relaxed", seeded["lock-relaxed"])
        self.assertIn("RmwOp.or false Zig.AtomicOrder.relaxed", seeded["lock-relaxed"])
        self.assertIn("RmwOp.add false Zig.AtomicOrder.acqRel", seeded["lock-relaxed"])
        self.assertIn("← pure ()\n", seeded["join-dropped"])

    def test_shrinker_reduces_threads_cells_and_the_source(self):
        def fails(program):  # a compare-exchange loop on a lock-guarded block's neighbour
            return '["c_cas"' in json.dumps(program["funcs"])

        seed = next(s for s in range(100) if fails(zig_gen.generate(s, "conc")))
        program = zig_gen.generate(seed, "conc")
        reduced = zig_gen.shrink(program, fails)
        self.assertTrue(zig_gen.typecheck(reduced) and fails(reduced))
        for candidate in zig_gen.candidates(reduced):
            self.assertFalse(zig_gen.size(candidate) < zig_gen.size(reduced) and zig_gen.typecheck(candidate) and fails(candidate))
        pars = [n for _, n in shrink.nodes(reduced) if isinstance(n, list) and n[:1] == ["par"]]
        self.assertEqual([(len(p[3]), len(p[4])) for p in pars], [(1, 1)])
        self.assertEqual([f["name"] for f in reduced["funcs"]], ["work"])
        with tempfile.TemporaryDirectory() as tmp:
            whole = zig_gen.write_case(reduced, Path(tmp) / "a").read_text()
            pruned = zig_gen.write_case(reduced, Path(tmp) / "b", prune=True).read_text()
        self.assertLess(len(pruned.splitlines()), 60)
        self.assertLess(len(pruned), len(whole))
        for kept in ("cmpxchg", "std.Thread.spawn", "pub fn entry("):
            self.assertIn(kept, pruned)

    def test_shrinking_stops_at_the_deadline_with_a_failing_program(self):
        program = zig_gen.generate(3, "conc")
        with mock.patch.object(zig_gen.time, "monotonic", side_effect=[0] + [1] * 5 + [100] * 10):
            reduced = zig_gen.shrink(program, lambda p: True, seconds=50)
        self.assertTrue(zig_gen.typecheck(reduced))
        self.assertLess(zig_gen.size(reduced), zig_gen.size(program))


class ZigGenerator(unittest.TestCase):
    def test_generation_is_deterministic_and_well_typed(self):
        for seed in range(150):
            program = zig_gen.generate(seed)
            self.assertIsNone(zig_gen.typecheck_error(program), seed)
            self.assertEqual(program, zig_gen.generate(seed))
            self.assertEqual(zig_gen.render(program), zig_gen.render(zig_gen.generate(seed)))

    def test_every_feature_is_generated(self):
        seen = set()
        for seed in range(150):
            seen |= zig_gen.features(zig_gen.generate(seed))
        self.assertEqual(seen, set(zig_gen.FEATURES))

    def test_core_profile_is_the_original_subset(self):
        # The heavy differential verified these seeds (docs/fuzzing.md): the core generator must not drift.
        digest = hashlib.sha256()
        for seed in range(40):
            digest.update(zig_gen.render(zig_gen.generate(seed)).encode())
        self.assertEqual(digest.hexdigest(), "719bcb5aae6b56ba6b99942d0afa02e3c08e728e799dcb969bd47c5f5db2149f")
        for seed in range(150):
            self.assertNotIn("profile", zig_gen.generate(seed))
            text = json.dumps(zig_gen.generate(seed))
            for tag in sorted(zig_gen.WIDE_STMT_TAGS) + ['"u16"', '"u64"', '"i64"', '"index"', '"field"']:
                self.assertNotIn(tag if tag.startswith('"') else f'["{tag}"', text)

    def test_wide_profile_is_deterministic_well_typed_and_covers_its_features(self):
        seen = set()
        for seed in range(150):
            program = zig_gen.generate(seed, "wide")
            self.assertEqual(program["profile"], "wide")
            self.assertIsNone(zig_gen.typecheck_error(program), seed)
            self.assertEqual(program, zig_gen.generate(seed, "wide"))
            self.assertEqual(zig_gen.render(program), zig_gen.render(json.loads(json.dumps(program))))
            seen |= zig_gen.features(program)
        self.assertEqual(seen, set(zig_gen.WIDE_FEATURES))

    def test_wide_constructs_are_rejected_in_the_core_profile(self):
        body = [["let_array", "ar1", [LIT("u32", 1)] * 4]]
        self.assertTrue(zig_gen.typecheck(_program(body, profile="wide")))
        self.assertFalse(zig_gen.typecheck(_program(body)))
        self.assertFalse(zig_gen.typecheck(_program([["let", "x1", "u64", LIT("u64", 1)]])))
        self.assertTrue(zig_gen.typecheck(_program([["let", "x1", "u64", LIT("u64", 1)]], profile="wide")))

    def test_typecheck_rejects_invalid_wide_programs(self):
        array = ["let_array", "ar1", [LIT("u32", 1)] * 4]
        bad = [
            [["let_array", "ar1", [LIT("u32", 1)] * 3]],                                     # wrong length
            [array, ["arr_set", "ar1", ["call", "f0", []], "=", LIT("u32", 0)]],            # impure index
            [array, ["arr_set", "ar1", ["var", "g0"], "=", LIT("u32", 0)]],                  # global index
            [array, ["let_slice", "sl2", "ar1", 3, 5]],                                      # bounds
            [array, ["let_slice", "sl2", "ar1", 2, 2], ["sstore", "sl2", LIT("u32", 0), "=", LIT("u32", 1)]],  # empty
            [["arr_set", "nope", LIT("u32", 0), "=", LIT("u32", 0)]],                        # unbound
            [["let_opt", "op1", LIT("bool", True), LIT("u32", 1)],
             ["let", "x2", "u32", ["field", "op1", "x"]]],                                   # not a struct
            [["let_struct", "st1", LIT("u32", 1), LIT("u32", 1)]],                           # y is i32
            [["let_opt", "op1", LIT("bool", True), LIT("u32", 1)],
             ["if_opt", "op1", "o2", [["return", LIT("u32", 1)]], [["return", LIT("u32", 2)]]]],  # unreachable return
            [["defer", [["let_array", "ar1", [LIT("u32", 1)] * 4]]]],                        # wide statement in defer
            [["let", "x1", "u32", ["cast", "widen64", LIT("u32", 1)]]],                      # cast to the wrong type
        ]
        globals_ = [{"name": "g0", "ty": "u32", "init": 0}]
        for body in bad:
            self.assertFalse(zig_gen.typecheck(_program(body, profile="wide", globals_=globals_,
                                                        funcs=[{"name": "f0", "params": [], "err": False, "body": [],
                                                                "ret": LIT("u32", 0)}])), body)

    def test_wide_evaluator_semantics(self):
        W = lambda body, ret=("lit", "u32", 0): _program(body, ret=ret, profile="wide")  # noqa: E731
        ones = [LIT("u32", n) for n in (10, 20, 30, 40)]
        # Element pointers and slices alias the array; indexes wrap modulo the length.
        body = [["let_array", "ar1", ones], ["ptr_elem", "q2", "ar1", LIT("u32", 5)],
                ["store", "q2", "+%=", LIT("u32", 1)],
                ["let_slice", "sl3", "ar1", 1, 3], ["sstore", "sl3", LIT("u32", 3), "=", LIT("u32", 99)]]
        program = W(body, ret=("bin", "+%", ["index", "ar1", LIT("u32", 1)],
                              ["bin", "*%", ["index", "ar1", LIT("u32", 2)], LIT("u32", 1000)]))
        self.assertTrue(zig_gen.typecheck(program))
        # ar1 = 10, 21, 30, 40; sl3 = [21, 30], index 3 % 2 = 1 -> ar1[2] = 99.
        self.assertEqual(zig_gen.evaluate(program)[0], 21 + 99 * 1000)
        # A for loop over a slice reads each element when its iteration starts.
        body = [["let_array", "ar1", ones], ["let_slice", "sl2", "ar1", 0, 3], ["let", "x3", "u32", LIT("u32", 0)],
                ["for_slice", "sl2", "e4", [["set", "x3", "+%=", ["var", "e4"]],
                                            ["arr_set", "ar1", LIT("u32", 2), "=", LIT("u32", 1)]]]]
        self.assertEqual(zig_gen.evaluate(W(body, ret=("var", "x3")))[0], 10 + 20 + 1)
        # Optionals: orelse, a capturing if and a reset to null; the condition decides before the value runs.
        body = [["let_opt", "op1", LIT("bool", False), LIT("u32", 5)], ["let", "x2", "u32", ["orelse", "op1", LIT("u32", 7)]],
                ["set_opt", "op1", LIT("bool", True), LIT("u32", 9)],
                ["if_opt", "op1", "o3", [["set", "x2", "+%=", ["var", "o3"]]], [["set", "x2", "=", LIT("u32", 0)]]]]
        self.assertEqual(zig_gen.evaluate(W(body, ret=("var", "x2")))[0], 7 + 9)
        # Structs copy by value; field pointers and the pointer-taking helper alias the original.
        body = [["let_struct", "st1", LIT("u32", 1), LIT("i32", -1)], ["copy_struct", "st2", "st1"],
                ["ptr_field", "q3", "st1", "x"], ["store", "q3", "=", LIT("u32", 50)],
                ["bump_struct", "st1", LIT("u32", 4294967295)], ["set_field", "st2", "y", "+%=", LIT("i32", 3)]]
        program = W(body, ret=("bin", "+%", ["bin", "*%", ["field", "st1", "x"], LIT("u32", 1000)],
                              ["cast", "i2u", ["bin", "+%", ["field", "st1", "y"], ["field", "st2", "y"]]]))
        self.assertTrue(zig_gen.typecheck(program))
        # st1.x = 50 + (2^32 - 1) = 49; st1.y = -1 + (-1) = -2; st2.y = 2; sum 0.
        self.assertEqual(zig_gen.evaluate(program)[0], (49 * 1000) & 0xFFFFFFFF)
        # Wide integers wrap at their own width; casts truncate or reinterpret.
        body = [["let", "x1", "u64", ["bin", "+%", LIT("u64", 18446744073709551615), LIT("u64", 2)]],
                ["let", "x2", "i64", ["cast", "u2l", ["bin", "-%", LIT("u64", 0), LIT("u64", 1)]]],
                ["let", "x3", "u16", ["cast", "trunc16", LIT("u32", 70000)]]]
        ret = ("bin", "+%", ["bin", "+%", ["cast", "trunc64", ["var", "x1"]], ["cast", "i2u", ["cast", "l2i", ["var", "x2"]]]],
               ["cast", "widen16", ["var", "x3"]])
        self.assertEqual(zig_gen.evaluate(W(body, ret=ret))[0], (1 + 0xFFFFFFFF + (70000 & 0xFFFF)) & 0xFFFFFFFF)

    def test_wide_renderer_follows_zig_local_rules(self):
        body = [["let_array", "ar1", [LIT("u32", n) for n in (1, 2, 3, 4)]], ["let_array", "ar2", [LIT("u32", 0)] * 4],
                ["let_slice", "sl3", "ar2", 1, 3], ["for_slice", "sl3", "e4", []],
                ["let_opt", "op5", LIT("bool", True), LIT("u32", 1)], ["if_opt", "op5", "o6", [], []],
                ["let_struct", "st7", LIT("u32", 1), LIT("i32", 1)], ["ptr_field", "q8", "st7", "y"]]
        source = zig_gen.render(_program(body, profile="wide"))
        self.assertIn("const ar1: [4]u32", source)   # never mutated
        self.assertIn("var ar2: [4]u32", source)     # a slice may write it
        self.assertIn("const sl3: []u32 = ar2[1..3];", source)
        self.assertIn("for (sl3) |_| {", source)     # unused capture
        self.assertIn("const op5: ?u32 = if (true) @as(u32, 1) else null;", source)
        self.assertIn("if (op5) |_| {", source)
        self.assertIn("var st7: P", source)
        self.assertIn("_ = q8;", source)
        self.assertIn("const P = struct { x: u32, y: i32 };", source)
        self.assertIn("fn bumpP(", source)
        self.assertIn("_ = ar1;", source)

    def test_wide_shrinker_is_minimal_for_synthetic_oracle(self):
        def has_slice_loop(program):
            return '"for_slice"' in json.dumps(program)

        seeds = [s for s in range(600) if has_slice_loop(zig_gen.generate(s, "wide"))][:3]
        self.assertTrue(seeds)
        for seed in seeds:
            reduced = zig_gen.shrink(zig_gen.generate(seed, "wide"), has_slice_loop)
            self.assertTrue(zig_gen.typecheck(reduced))
            self.assertEqual(reduced["profile"], "wide")
            # 1-minimal: no well-typed single-step reduction still fails.
            for candidate in zig_gen.candidates(reduced):
                if zig_gen.typecheck(candidate) and zig_gen.size(candidate) < zig_gen.size(reduced):
                    self.assertFalse(has_slice_loop(candidate))
            # The loop needs a slice, and the slice needs an array: nothing else survives.
            [carrier] = [f for f in reduced["funcs"] if f["body"]]
            self.assertEqual([s[0] for s in carrier["body"]], ["let_array", "let_slice", "for_slice"])
            self.assertEqual(carrier["body"][2][3], [])

    def test_typecheck_rejects_invalid_programs(self):
        ret = ["return", LIT("u32", 1)]
        bad = [
            [ret, ["let", "x1", "u32", LIT("u32", 0)]],                     # unreachable code
            [["if", LIT("bool", True), [ret, ["let", "x1", "u32", LIT("u32", 0)]], []]],  # unreachable code in a nested block
            [["break"]],                                                     # break outside a loop
            [["set", "x1", "=", LIT("u32", 0)]],                             # unbound
            [["let", "p0", "u32", LIT("u32", 0)]],                           # shadows a parameter
            [["set", "p0", "=", LIT("u32", 0)]],                             # parameters are immutable
            [["errdefer", []]],                                              # errdefer in a non-error fn
            [["if", LIT("bool", True), [ret], [ret]]],                       # unreachable final return
            [["while", "i1", 9, []]],                                        # unbounded loop
            [["let", "x1", "u8", LIT("u8", 256)]],                           # literal out of range
            [["defer", [["return", LIT("u32", 0)]]]],                        # return inside defer
        ]
        for body in bad:
            self.assertFalse(zig_gen.typecheck(_program(body)), body)
        self.assertTrue(zig_gen.typecheck(_program([["if", LIT("bool", True), [ret], []]])))

    def test_evaluator_semantics(self):
        globals_ = [{"name": "g0", "ty": "u32", "init": 5}]
        # The return value is computed before the defer increments the global.
        body = [["defer", [["set", "g0", "+%=", LIT("u32", 10)]]]]
        program = _program(body, ret=("var", "g0"), globals_=globals_)
        self.assertTrue(zig_gen.typecheck(program))
        self.assertEqual(zig_gen.evaluate(program)[0], 5 ^ 15)
        # errdefer runs only on an error return; catch supplies the fallback.
        fail = {"name": "f0", "params": [["p0", "u32"]], "err": True,
                "body": [["errdefer", [["set", "g0", "+%=", LIT("u32", 1)]]],
                         ["if", ["cmp", "==", ["var", "p0"], LIT("u32", 0)], [["fail"]], []]],
                "ret": ["lit", "u32", 7]}
        program = _program([], ret=("bin", "+%", ["catch", "f0", [["var", "p0"]], LIT("u32", 100)],
                                    ["var", "g0"]), funcs=[fail], globals_=globals_)
        self.assertTrue(zig_gen.typecheck(program))
        # p0 == 0: error -> errdefer bumps g0 to 6; 100 + 6, then ^ g0.
        self.assertEqual(zig_gen.evaluate(program)[0], (100 + 6) ^ 6)
        self.assertEqual(zig_gen.evaluate(program)[1], (7 + 5) ^ 5)
        # swap(&x, &x) aliases; bump through a pointer alias; wrapping casts.
        body = [["let", "x1", "u32", LIT("u32", 4294967295)], ["ptr", "q2", "x1"],
                ["helper", "swap", [["addr", "x1"], ["pvar", "q2"]]],
                ["helper", "bump", [["pvar", "q2"], LIT("u32", 2)]],
                ["let", "x3", "i32", ["cast", "u2i", ["var", "x1"]]]]
        program = _program(body, ret=("cast", "i2u", ["bin", "*%", ["var", "x3"], LIT("i32", -1)]))
        self.assertTrue(zig_gen.typecheck(program))
        self.assertEqual(zig_gen.evaluate(program)[0], 4294967295)
        # A compound assignment loads its target before evaluating its operand.
        bump = {"name": "f0", "params": [], "err": False,
                "body": [["set", "g0", "=", LIT("u32", 100)]], "ret": ["lit", "u32", 1]}
        program = _program([["set", "g0", "+%=", ["call", "f0", []]]], ret=("lit", "u32", 0),
                           funcs=[bump], globals_=globals_)
        self.assertEqual(zig_gen.evaluate(program)[0], 6)

    def test_renderer_follows_zig_local_rules(self):
        body = [["let", "x1", "u32", LIT("u32", 1)], ["let", "x2", "u32", LIT("u32", 2)],
                ["let", "x3", "u32", LIT("u32", 3)], ["set", "x2", "+%=", ["var", "x3"]],
                ["ptr", "q4", "x1"]]
        source = zig_gen.render(_program(body))
        self.assertIn("var x1: u32", source)    # address taken
        self.assertIn("var x2: u32", source)    # assigned
        self.assertIn("const x3: u32", source)  # only read
        self.assertIn("_ = q4;", source)        # unused
        self.assertIn("_ = p0;", source)
        self.assertNotIn("_ = x3;", source)

    def test_shrinker_is_minimal_for_synthetic_oracle(self):
        def has_cast_in_loop(program):
            def walk(node, in_loop):
                if isinstance(node, list) and node[:1] == ["cast"] and node[1] == "u2i" and in_loop:
                    return True
                if isinstance(node, list) and node[:1] == ["while"]:
                    return walk(node[3], True)
                children = node.values() if isinstance(node, dict) else node if isinstance(node, list) else []
                return any(walk(c, in_loop) for c in children)
            return any(walk(f["body"], False) for f in program["funcs"])

        seeds = [s for s in range(400) if has_cast_in_loop(zig_gen.generate(s))][:3]
        self.assertTrue(seeds)
        for seed in seeds:
            reduced = zig_gen.shrink(zig_gen.generate(seed), has_cast_in_loop)
            self.assertTrue(zig_gen.typecheck(reduced))
            self.assertTrue(has_cast_in_loop(reduced))
            # 1-minimal: no well-typed single-step reduction still fails.
            for candidate in zig_gen.candidates(reduced):
                if zig_gen.typecheck(candidate) and zig_gen.size(candidate) < zig_gen.size(reduced):
                    self.assertFalse(has_cast_in_loop(candidate))
            # A global assignment can be the shortest carrier of the cast.
            self.assertLessEqual(len(reduced["globals"]), 1)
            self.assertLess(zig_gen.size(reduced)[0], 300)
            self.assertEqual([f["name"] for f in reduced["funcs"]], ["work"])
            work = reduced["funcs"][0]
            self.assertIn(work["ret"][0], ("lit", "var"))
            [loop] = work["body"]
            self.assertEqual(loop[0], "while")
            self.assertEqual(loop[2], 1)
            [statement] = loop[3]
            # The cast's operand is a leaf (a literal, or a shorter variable reference).
            casts = [e for e in _subexpressions(statement) if e[:2] == ["cast", "u2i"]]
            self.assertEqual(len(casts), 1)
            self.assertIn(casts[0][2][0], ("lit", "var"))

    # --- ext profile -----------------------------------------------------------------------

    def test_ext_profile_is_deterministic_well_typed_and_covers_its_features(self):
        seen, kinds = set(), set()
        for seed in range(300):
            program = zig_gen.generate(seed, "ext")
            self.assertEqual(program["profile"], "ext")
            self.assertIsNone(zig_gen.typecheck_error(program), seed)
            self.assertEqual(program, zig_gen.generate(seed, "ext"))
            seen |= zig_gen.features(program)
            if seed < 40:
                self.assertEqual(zig_gen.render(program), zig_gen.render(json.loads(json.dumps(program))))
            kinds |= {outcome.get("panic", "ok") for outcome in zig_gen.evaluate(program)}
        self.assertEqual(seen, set(zig_gen.EXT_FEATURES))
        # Every safety check of the families is reached, and so are inputs without illegal behaviour.
        self.assertEqual(kinds, {"ok", "divideByZero", "exactDivisionRemainder", "integerOverflow", "shiftRhsTooBig",
                                 "shlOverflow", "integerOutOfBounds", "integerPartOutOfBounds", "outOfBounds",
                                 "unwrapNull", "unwrapError", "reachedUnreachable"})
        self.assertLessEqual(kinds - {"ok"}, set(zig_gen.panic_policy()))

    def test_ext_types_cover_every_width_and_signedness(self):
        seen = set()
        for seed in range(2000):
            seen |= set(zig_gen.Gen(seed, "ext").shape["ints"])
        # u32, i32, u64 and i64 are in every program, so they are not drawn again.
        self.assertEqual({zig_gen.bits(t) for t in seen} | {32, 64}, set(range(1, 129)))
        self.assertEqual({t[0] for t in seen}, {"u", "i"})
        self.assertEqual([zig_gen.shift_type(t) for t in ("u1", "i7", "u8", "u9", "i128")], ["u0", "u3", "u3", "u4", "u7"])
        self.assertEqual([zig_gen.byte_size(t) for t in ("u1", "u8", "i9", "u24", "i33", "u65", "i128")],
                         [1, 1, 2, 4, 8, 16, 16])

    def test_ext_constructs_are_rejected_outside_the_ext_profile(self):
        div = ["let", "x1", "u32", ["div", "/", "u32", LIT("u32", 1), ["var", "p0"], False]]
        self.assertTrue(zig_gen.typecheck(_ext([div])))
        self.assertFalse(zig_gen.typecheck(_program([div], profile="wide")))
        self.assertFalse(zig_gen.typecheck(_program([div])))
        self.assertFalse(zig_gen.typecheck(_program([["let", "x1", "u7", LIT("u7", 1)]], profile="wide")))
        self.assertFalse(zig_gen.typecheck(_program([["unreach_if", LIT("bool", False)]], profile="wide")))
        # A program's own types belong to the ext profile only, and an ext program must have them.
        self.assertFalse(zig_gen.typecheck({**_program([], profile="wide"), "types": EXT_TYPES}))
        self.assertFalse(zig_gen.typecheck(_program([], profile="ext")))

    def test_typecheck_rejects_invalid_ext_programs(self):
        fallible = {"name": "f0", "params": [], "err": True, "body": [], "ret": LIT("u32", 0)}
        heap = lambda body, mode="defer": ["with_alloc", "hp1", 2, LIT("i7", 1), mode, 0, body]  # noqa: E731
        bad = [
            [["let", "x1", "i7", ["div", "/", "i7", LIT("i7", 1), LIT("i7", 1), True]]],        # no `/` for signed
            [["let", "x1", "u9", ["shift", "shrExact", "u9", LIT("u9", 1), LIT("u32", 1), False]]],  # unchecked IB
            [["let", "x1", "u9", ["shift", "<<", "u9", LIT("u9", 1), LIT("u9", 1), True]]],     # the count is a u32
            [["let", "x1", "u32", ["try", "f0", []]]],                                          # work returns no error
            [["let", "x1", "u9", ["conv", "widen", "i7", "u9", LIT("i7", 1)]]],                 # i7 does not fit u9
            [["let", "x1", "u9", ["conv", "trunc", "u32", "i7", LIT("u32", 1)]]],               # result type
            [["let", "x1", "i7", ["conv", "trunc", "u32", "i7", LIT("u32", 1)]]],               # @truncate keeps the sign
            [["let", "x1", "u9", ["neg", "u9", LIT("u9", 1)]]],                                 # no unsigned negation
            [["let", "x1", "f64", LIT("f64", 0)]],                                              # not one of its floats
            [["let", "x1", "f32", LIT("f32", 0x7FC00000)]],                                     # a NaN literal
            [["let", "x1", "f32", LIT("f32", 0)], ["set", "x1", "+%=", LIT("f32", 0)]],         # no wrapping floats
            [["let", "x1", "u32", ["fbits", "f16", LIT("f16", 0)]]],                            # f16 has 16 bits
            [["let", "x1", "u9", ["gscale", "u9", 512, LIT("u9", 1)]]],                         # 512 is no u9
            [["let", "x1", "u9", ["grep", "u9", 4, LIT("u9", 1)]]],                             # at most 3 rounds
            [["defer", [heap([])]]],                                                            # allocation in a defer
            [heap([["return", LIT("u32", 1)]]), ["let", "x2", "u32", LIT("u32", 0)]],           # unreachable code
            [heap([]), ["sstore", "hp1", LIT("u32", 0), "=", LIT("i7", 1)]],                    # out of its scope
            [["with_alloc", "hp1", 9, LIT("i7", 1), "defer", 0, []]],                           # length
            [["with_alloc", "hp1", 2, LIT("i7", 1), "later", 0, []]],                           # free mode
            [["let", "x1", "i7", ["uindex", "nope", LIT("u32", 0)]]],                           # unbound
        ]
        for body in bad:
            self.assertFalse(zig_gen.typecheck(_ext(body, funcs=[fallible])), body)
        # `try` belongs to an error function, outside its defers.
        inner = lambda body: _ext([], funcs=[fallible, {"name": "f1", "params": [], "err": True, "body": body,  # noqa: E731
                                                       "ret": LIT("u32", 0)}])
        self.assertTrue(zig_gen.typecheck(inner([["let", "x1", "u32", ["try", "f0", []]]])))
        self.assertFalse(zig_gen.typecheck(inner([["defer", [["let", "x1", "u32", ["try", "f0", []]]]]])))

    def test_ext_integer_semantics(self):
        def run(expr, ty="i7"):
            program = _ext([["let", "x1", ty, expr]], ret=("lit", "u32", 5))
            self.assertIsNone(zig_gen.typecheck_error(program), expr)
            return zig_gen.evaluate(program)[0]

        def value(expr, ty="i7"):
            program = _ext([], ret=("conv", "bitcast", "i32", "u32", ["conv", "widen", ty, "i32", expr]))
            self.assertIsNone(zig_gen.typecheck_error(program), expr)
            return zig_gen.wrap("i32", zig_gen.evaluate(program)[0]["ok"])

        div = lambda op, a, b, guarded=False, ty="i7": ["div", op, ty, LIT(ty, a), LIT(ty, b), guarded]  # noqa: E731
        # Division by zero, minInt / -1 and an inexact @divExact: a panic, or the dividend when guarded.
        for op in ("divTrunc", "divFloor", "divExact", "rem", "mod"):
            self.assertEqual(run(div(op, 5, 0)), {"panic": "divideByZero"})
            self.assertEqual(value(div(op, 5, 0, True)), 5)
        for op in ("divTrunc", "divFloor", "divExact"):
            self.assertEqual(run(div(op, -64, -1)), {"panic": "integerOverflow"})
            self.assertEqual(value(div(op, -64, -1, True)), -64)
        self.assertEqual(run(div("divExact", 7, 2)), {"panic": "exactDivisionRemainder"})
        self.assertEqual(value(div("divExact", 7, 2, True)), 7)
        self.assertEqual(run(div("/", 5, 0, ty="u9"), "u9"), {"panic": "divideByZero"})
        # Rounding: truncation, floor; @rem takes the dividend's sign, @mod the divisor's; by -1 they are 0.
        self.assertEqual([value(div(op, -7, 2)) for op in ("divTrunc", "divFloor", "rem", "mod")], [-3, -4, -1, 1])
        self.assertEqual([value(div(op, 7, -2)) for op in ("divTrunc", "divFloor", "rem", "mod")], [-3, -4, 1, -1])
        self.assertEqual([value(div(op, -64, -1)) for op in ("rem", "mod")], [0, 0])
        self.assertEqual(value(div("divExact", -6, 3)), -2)
        # Shifts: the count is truncated to Log2Int (u3 for i7), so 7 is too big and 8 is 0; a guard reduces it.
        shift = lambda op, a, n, guarded=False, ty="i7": ["shift", op, ty, LIT(ty, a), LIT("u32", n), guarded]  # noqa: E731
        self.assertEqual(run(shift("<<", 1, 7)), {"panic": "shiftRhsTooBig"})
        self.assertEqual(value(shift("<<", 1, 8)), 1)
        self.assertEqual(value(shift("<<", 1, 7, True)), 1)
        self.assertEqual(value(shift("<<", 1, 6)), -64)             # `<<` discards bits without a check
        self.assertEqual(value(shift(">>", -64, 2)), -16)           # arithmetic for a signed operand
        self.assertEqual(run(shift("shlExact", 1, 6)), {"panic": "shlOverflow"})
        self.assertEqual(value(shift("shlExact", -1, 6)), -64)
        self.assertEqual(value(shift("shlExact", 3, 6, True)), 3)
        self.assertEqual(value(shift("shrExact", 7, 1, True)), 3)
        self.assertEqual(value(shift("<<", 1, 5, ty="u1"), "u1"), 1)  # a u0 count is always 0
        # Checked arithmetic, negation and @intCast.
        self.assertEqual(run(["arith", "+", "i7", LIT("i7", 63), LIT("i7", 1)]), {"panic": "integerOverflow"})
        self.assertEqual(value(["arith", "*", "i7", LIT("i7", -8), LIT("i7", 8)]), -64)
        self.assertEqual(run(["neg", "i7", LIT("i7", -64)]), {"panic": "integerOverflow"})
        self.assertEqual(run(["conv", "intcast", "u32", "i7", LIT("u32", 64)]), {"panic": "integerOutOfBounds"})
        self.assertEqual(value(["conv", "intcast", "u32", "i7", LIT("u32", 63)]), 63)
        self.assertEqual(value(["conv", "bitcast", "u7", "i7", LIT("u7", 127)]), -1)
        self.assertEqual(value(["conv", "trunc", "i33", "i7", LIT("i33", 65)]), -63)
        # Generic functions are instantiated at the operand type.
        self.assertEqual(value(["gcall", "gmix", "i7", [LIT("i7", 9), LIT("i7", 9)]]), zig_gen.wrap("i7", 90))
        self.assertEqual(value(["gcall", "gsel", "i7", [LIT("bool", False), LIT("i7", 1), LIT("i7", 2)]]), 2)
        self.assertEqual(value(["gpair", "i7", "second", LIT("i7", 1), LIT("i7", 2)]), 2)
        self.assertEqual(value(["grep", "i7", 2, LIT("i7", 3)]), zig_gen.wrap("i7", (3 * 3 + 3) * 3 + 3))
        self.assertEqual(value(["gscale", "i7", 5, LIT("i7", 30)]), zig_gen.wrap("i7", 150))

    def test_ext_aggregate_and_error_semantics(self):
        fallible = {"name": "f0", "params": [["p2", "u32"]], "err": True,
                    "body": [["if", ["cmp", "==", ["var", "p2"], LIT("u32", 0)], [["fail"]], []]], "ret": ["var", "p2"]}
        array = ["let_array", "ar1", [LIT("i7", n) for n in (1, 2, 3)]]
        run = lambda body, ret: zig_gen.evaluate(_ext(body, ret=ret, funcs=[fallible]))  # noqa: E731
        widen = lambda e: ("conv", "intcast", "i7", "u32", e)  # noqa: E731
        # An unguarded index panics past the length; the first two inputs are p0 = 0 and 1.
        outcomes = run([array], widen(["uindex", "ar1", ["bin", "+%", ["var", "p0"], LIT("u32", 2)]]))
        self.assertEqual(outcomes[:2], [{"ok": 3}, {"panic": "outOfBounds"}])
        outcomes = run([array, ["let_slice", "sl2", "ar1", 1, 3]], widen(["usindex", "sl2", LIT("u32", 2)]))
        self.assertEqual(outcomes[0], {"panic": "outOfBounds"})
        # `.?` of null, `catch unreachable` of an error and a true `unreachable` condition.
        body = [["let_opt", "op1", ["cmp", "!=", ["var", "p0"], LIT("u32", 0)], LIT("u9", 9)]]
        outcomes = run(body, ("conv", "widen", "u9", "u32", ["unwrap", "op1"]))
        self.assertEqual(outcomes[:2], [{"panic": "unwrapNull"}, {"ok": 9}])
        self.assertEqual(run([], ("cunreach", "f0", [["var", "p0"]]))[:2], [{"panic": "unwrapError"}, {"ok": 1}])
        outcomes = run([["unreach_if", ["cmp", "==", ["var", "p0"], LIT("u32", 1)]]], ("lit", "u32", 4))
        self.assertEqual(outcomes[:2], [{"ok": 4}, {"panic": "reachedUnreachable"}])
        # `try` returns the callee's error: the caller's errdefer runs, and its own caller catches it.
        globals_ = [{"name": "g0", "ty": "u32", "init": 0}]
        caller = {"name": "f1", "params": [["p3", "u32"]], "err": True,
                  "body": [["errdefer", [["set", "g0", "=", LIT("u32", 100)]]]], "ret": ["try", "f0", [["var", "p3"]]]}
        program = _ext([], ret=("catch", "f1", [["var", "p0"]], LIT("u32", 7)), funcs=[fallible, caller], globals_=globals_)
        self.assertIsNone(zig_gen.typecheck_error(program))
        self.assertEqual(zig_gen.evaluate(program)[:2], [{"ok": 7 ^ 100}, {"ok": 1}])

    def test_ext_float_semantics(self):
        f32 = lambda x: struct.unpack("<I", struct.pack("<f", x))[0]  # noqa: E731
        f64 = lambda x: struct.unpack("<Q", struct.pack("<d", x))[0]  # noqa: E731
        types = {**EXT_TYPES, "floats": ["f32", "f64"]}
        bits = lambda fmt, e: zig_gen.evaluate(_ext([], ret=("conv", "trunc", f"u{softfloat.width(fmt)}", "u32",  # noqa: E731
                                                              ["fbits", fmt, e]), types=types))[0]
        # One rounding of the exact result: 0.1 + 0.2 in f64, and the same sum in f32.
        self.assertEqual(bits("f64", ["fbin", "+", LIT("f64", f64(0.1)), LIT("f64", f64(0.2))])["ok"],
                         f64(0.1 + 0.2) & 0xFFFFFFFF)
        self.assertEqual(bits("f32", ["fbin", "+", LIT("f32", f32(0.1)), LIT("f32", f32(0.2))])["ok"],
                         f32(struct.unpack("<f", struct.pack("<f", 0.1))[0] + struct.unpack("<f", struct.pack("<f", 0.2))[0]))
        self.assertEqual(bits("f32", ["fun", "sqrt", LIT("f32", f32(2.0))])["ok"], f32(math.sqrt(2.0)))
        self.assertEqual(bits("f32", ["fconv", "f64", "f32", LIT("f64", f64(1e300))])["ok"], softfloat.inf("f32"))
        self.assertEqual(bits("f32", ["i2f", "u32", "f32", LIT("u32", 16777217)])["ok"], f32(16777216.0))  # ties to even
        self.assertEqual(bits("f32", ["fun", "neg", LIT("f32", 0)])["ok"], 0x80000000)                  # -0.0
        # A NaN is only ever seen as the canonical quiet NaN, and the input is marked.
        nan = bits("f32", ["fbin", "/", LIT("f32", 0), LIT("f32", 0)])
        self.assertEqual(nan, {"ok": softfloat.qnan("f32"), "nan": True})
        # @intFromFloat truncates; outside the type it panics (0 when guarded); a NaN is always 0.
        to_int = lambda x, guarded=False: zig_gen.evaluate(_ext(  # noqa: E731
            [], ret=("conv", "bitcast", "i32", "u32", ["conv", "widen", "i7", "i32", ["f2i", "f32", "i7", x, guarded]]),
            types=types))[0]
        self.assertEqual(to_int(LIT("f32", f32(-64.9))), {"ok": zig_gen.wrap("u32", -64)})
        self.assertEqual(to_int(LIT("f32", f32(64.0))), {"panic": "integerPartOutOfBounds"})
        self.assertEqual(to_int(LIT("f32", f32(64.0)), True), {"ok": 0})
        self.assertEqual(to_int(LIT("f32", softfloat.inf("f32", 1))), {"panic": "integerPartOutOfBounds"})
        self.assertEqual(to_int(["fun", "sqrt", LIT("f32", f32(-1.0))]), {"ok": 0, "nan": True})
        # Comparisons are IEEE: a NaN is unordered and -0 equals +0.
        cmp = lambda op, a, b: zig_gen.evaluate(_ext(  # noqa: E731
            [["let", "x1", "bool", ["cmp", op, a, b]]],
            ret=("gcall", "gsel", "u32", [["var", "x1"], LIT("u32", 1), LIT("u32", 0)]), types=types))[0]["ok"]
        quiet = ["fbin", "/", LIT("f32", 0), LIT("f32", 0)]
        self.assertEqual([cmp(op, quiet, quiet) for op in ("<", "==", "!=", ">=")], [0, 0, 1, 0])
        self.assertEqual(cmp("==", LIT("f32", 0), LIT("f32", 0x80000000)), 1)

    def test_softfloat_rounds_like_the_host(self):
        rng = random.Random(7)
        for fmt, code, word in (("f64", "<d", "<Q"), ("f32", "<f", "<I"), ("f16", "<e", "<H")):
            exp_bits, frac_bits = softfloat.FORMATS[fmt]
            to_float = lambda b: struct.unpack(code, struct.pack(word, b))[0]  # noqa: E731

            def to_bits(x):
                try:
                    return struct.unpack(word, struct.pack(code, x))[0]
                except OverflowError:  # struct refuses to round a finite double to an infinity
                    return softfloat.inf(fmt, x < 0)
            for _ in range(3000):
                bias = (1 << (exp_bits - 1)) - 1
                a, b = ((rng.getrandbits(1) << (exp_bits + frac_bits)) | ((bias + rng.randint(-9, 9)) << frac_bits)
                        | rng.getrandbits(frac_bits) for _ in range(2))
                x, y = to_float(a), to_float(b)
                # The host computes in f64: one more rounding to a narrower format is exact for these.
                self.assertEqual(softfloat.add(fmt, a, b), to_bits(x + y))
                self.assertEqual(softfloat.sub(fmt, a, b), to_bits(x - y))
                self.assertEqual(softfloat.mul(fmt, a, b), to_bits(x * y))
                self.assertEqual(softfloat.div(fmt, a, b), to_bits(x / y))
                self.assertEqual(softfloat.sqrt(fmt, softfloat.fabs(fmt, a)), to_bits(math.sqrt(abs(x))))
                self.assertEqual(softfloat.to_int(fmt, a), int(x))
                self.assertEqual(softfloat.compare(fmt, "<", a, b), x < y)
                self.assertEqual(softfloat.convert(fmt, "f16", a), softfloat.convert("f64", "f16", softfloat.convert(fmt, "f64", a)))
        # Specials: signed zeros, infinities and the invalid operations.
        one, zero, minus_zero, inf = softfloat.from_int("f32", 1), 0, 0x80000000, softfloat.inf("f32")
        self.assertEqual(softfloat.add("f32", minus_zero, minus_zero), minus_zero)
        self.assertEqual(softfloat.add("f32", minus_zero, zero), zero)
        self.assertEqual(softfloat.sub("f32", one, one), zero)
        self.assertEqual(softfloat.div("f32", one, minus_zero), softfloat.inf("f32", 1))
        self.assertEqual(softfloat.sqrt("f32", minus_zero), minus_zero)
        self.assertEqual(softfloat.ceil("f32", softfloat.neg("f32", softfloat.power_of_two("f32", -1))), minus_zero)
        self.assertEqual(softfloat.round_("f32", softfloat.power_of_two("f32", -1)), one)   # ties away from zero
        for invalid in (softfloat.sub("f32", inf, inf), softfloat.mul("f32", inf, zero), softfloat.div("f32", zero, zero),
                        softfloat.sqrt("f32", softfloat.neg("f32", one))):
            self.assertEqual(invalid, softfloat.qnan("f32"))
        self.assertEqual(softfloat.encode("f32", 0, softfloat.decode("f32", 1)[2] / 2), 0)  # half the least subnormal

    def test_ext_allocation_follows_the_fixed_buffer_allocator(self):
        heap = lambda name, count, mode, body, fail=77: ["with_alloc", name, count, LIT("i7", 1), mode, fail, body]  # noqa: E731
        types = {**EXT_TYPES, "elem": "u64"}
        heap64 = lambda name, count, mode, body, fail=77: ["with_alloc", name, count, LIT("u64", 1), mode, fail, body]  # noqa: E731
        run = lambda body, ret=("lit", "u32", 0), types=EXT_TYPES: zig_gen.evaluate(_ext(body, ret=ret, types=types))[0]  # noqa: E731
        # 64 bytes: eight u64 fit, nine do not (two allocations).
        self.assertEqual(run([heap64("hp1", 8, "defer", [])], types=types), {"ok": 0})
        self.assertEqual(run([heap64("hp1", 5, "leak", []), heap64("hp2", 4, "defer", [])], types=types), {"ok": 77})
        # A freed last allocation gives its bytes back; a leak, or a free that is not the last one, does not.
        self.assertEqual(run([heap64("hp1", 5, "end", []), heap64("hp2", 5, "defer", [])], types=types), {"ok": 0})
        self.assertEqual(run([heap64("hp1", 5, "defer", []), heap64("hp2", 5, "defer", [])], types=types), {"ok": 0})
        inner_leak = [heap64("hp1", 3, "end", [heap64("hp2", 2, "leak", [])]), heap64("hp3", 4, "defer", [])]
        self.assertEqual(run(inner_leak, types=types), {"ok": 77})
        # Alignment: one i7 byte, then a u64 at offset 8.
        mixed = [heap("hp1", 1, "leak", []), ["with_create", "hq2", "u64", LIT("u64", 3), "leak", 5, []],
                 heap("hp3", 5, "leak", []), ["with_create", "hq4", "u64", LIT("u64", 3), "leak", 6,
                                              [["with_create", "hq5", "u64", LIT("u64", 3), "leak", 8, []]]]]
        machine = zig_gen.Machine(_ext(mixed))
        self.assertEqual([machine.fba_alloc(1, 1), machine.fba_alloc(8, 8), machine.fba_alloc(5, 1), machine.fba_alloc(8, 8)],
                         [0, 8, 16, 24])
        # The slice is initialized, writable and read through for loops; a `defer` free runs on return.
        body = [heap("hp1", 3, "defer", [["sstore", "hp1", LIT("u32", 4), "+%=", LIT("i7", 5)],
                                         ["for_slice", "hp1", "e2", [["set", "x0", "+%=", ["var", "e2"]]]],
                                         ["if", ["cmp", "==", ["var", "p0"], LIT("u32", 1)], [["return", LIT("u32", 9)]], []]]),
                heap("hp3", 5, "defer", [])]
        program = _ext([["let", "x0", "i7", LIT("i7", 0)]] + body, ret=("conv", "intcast", "i7", "u32", ["var", "x0"]))
        self.assertIsNone(zig_gen.typecheck_error(program))
        self.assertEqual(zig_gen.evaluate(program)[:2], [{"ok": 8}, {"ok": 9}])

    def test_ext_renderer_and_case_files(self):
        body = [["let", "x1", "i7", ["div", "divTrunc", "i7", ["conv", "intcast", "u32", "i7", ["var", "p0"]], LIT("i7", 0), True]],
                ["let", "x2", "f32", ["i2f", "i7", "f32", ["var", "x1"]]],
                ["let", "x3", "u32", ["f2i", "f32", "u32", ["var", "x2"], True]],
                ["with_alloc", "hp4", 2, ["var", "x1"], "end", 7,
                 [["if", ["cmp", "==", ["var", "p0"], LIT("u32", 1)], [["return", ["var", "x3"]]], []]]]]
        program = _ext(body)
        self.assertIsNone(zig_gen.typecheck_error(program))
        source = zig_gen.render(program)
        # Operands of an operation with illegal behaviour are runtime values, whatever they are in the source.
        self.assertIn("var tb2: i7 = @as(i7, 0); _ = &tb2;", source)
        self.assertIn("if (tb2 == 0 or (ta2 == -64 and tb2 == -1)) ta2 else @divTrunc(ta2, tb2)", source)
        # A float operation too: Sema would fold it on comptime-known operands.
        self.assertIn("var ta3: i7 = x1; _ = &ta3; break :blk3 @as(f32, @floatFromInt(ta3));", source)
        self.assertIn("if (ta4 != ta4 or !(@trunc(ta4) >= ", source)
        self.assertIn("var fuzz_fba: std.heap.FixedBufferAllocator", source)
        self.assertIn("const hp4 = fuzz_fba.allocator().alloc(i7, 2) catch return @as(u32, 7);", source)
        # The buffer's alignment is its type's, and `entry` gives the allocator its bytes at run time.
        self.assertIn("var fuzz_buf: [4]u128 = undefined;", source)
        self.assertIn("fuzz_fba = .{ .end_index = 0, .buffer = @as([*]u8, @ptrCast(fuzz_base))[0..64] };", source)
        self.assertNotIn("align(", source)
        self.assertIn("        fuzz_fba.allocator().free(hp4);\n    }\n    return @as(u32, 0);", source)
        self.assertNotIn('test "', source)                # the harness, not a test, runs an ext program
        self.assertIn("fn GPair(comptime T: type) type", source)
        self.assertIn("const P = struct { x: i7, y: u9 };", source)
        with tempfile.TemporaryDirectory() as tmp:
            zig_gen.write_case(program, tmp)
            case = json.loads((Path(tmp) / "expected.json").read_text())
            driver = (Path(tmp) / "driver.zig").read_text()
        self.assertEqual(case["inputs"], [list(pair) for pair in zig_gen.EXT_INPUTS])
        self.assertEqual(case["translate_args"][-2:], ["--allocator-model", "translated"])
        self.assertIn("--closure", case["translate_args"])
        self.assertIn('const fuzz = @import("fuzz_e0.zig");', driver)
        for member in zig_gen.panic_policy():
            if member not in ("doubleFree", "panic", "SIGFPE"):   # not `std.builtin.panic` members
                self.assertIn(f"pub fn {member}(", driver)
        # A program without an allocation needs no allocator code and no translated allocator.
        plain = _ext(body[:3])
        self.assertNotIn("fuzz_fba", zig_gen.render(plain))
        with tempfile.TemporaryDirectory() as tmp:
            zig_gen.write_case(plain, tmp)
            self.assertEqual(json.loads((Path(tmp) / "expected.json").read_text())["translate_args"], [])

    def test_ext_control_program_and_seeded_bugs(self):
        program = zig_gen.control_program()
        self.assertEqual(zig_gen.evaluate(program), [
            {"ok": 4294967286}, {"ok": 20}, {"panic": "integerOverflow"}, {"panic": "outOfBounds"},
            {"panic": "outOfBounds"}, {"ok": 15}, {"panic": "integerOutOfBounds"}, {"panic": "outOfBounds"}])
        # The shapes the translator emits (docs/fuzzing.md); a bug rewrites every use and nothing else.
        gen = ("let i3 ← Zig.add false p0 (1 : BitVec 32)\n"
               "let i5 ← Zig.intCast false true 32 i24\n"
               "let i6 ← Zig.intCast false false 64 i24 (safe := false)\n"
               "let i7 ← Zig.callM (Zig.checkIndex (3 : BitVec 64) i6 >>= fun _ => Zig.load (BitVec 32) 4 (i2.elem 4 i6))\n"
               "let i8 ← pure (Zig.lt false i6 i7)\nlet i9 ← Zig.divTrunc true i1 i2\nlet i10 ← pure (Zig.Float.add i3 i4)\n")
        seeded = {name: zig_gen.seed_bug(gen, name) for name in zig_gen.control_bugs("ext")}
        self.assertEqual(len(set(seeded.values()) - {gen}), len(zig_gen.control_bugs("ext")))
        self.assertIn("Zig.sub false p0", seeded["add-is-sub"])
        self.assertNotIn("Zig.Float.sub", seeded["add-is-sub"])
        self.assertIn("Zig.intCast false true 32 i24 (safe := false)\n", seeded["intcast-unchecked"])
        self.assertEqual(seeded["intcast-unchecked"].count("(safe := false)"), 2)
        self.assertIn("Zig.checkIndex (3 : BitVec 64) i6 >>= fun _ => Zig.load (BitVec 32) 4 (i2.elem 4 (i6 + 1))", seeded["elem-off-by-one"])
        with self.assertRaises(ValueError):    # a control that seeds nothing would pass for no reason
            zig_gen.seed_bug("let i1 ← pure p0\n", "add-is-sub")
        self.assertEqual(zig_gen.recorded({"expected_failure": None}), "pass")
        self.assertEqual(zig_gen.recorded({"expected_failure": {"stage": "translate", "signature": "error: x"}}),
                         "translate [error: x]")

    def test_defer_free_runs_when_the_initializer_fails(self):
        # `defer free(hp)` is registered before `@memset(hp, try f1())`, so the failing `try` frees it;
        # the two `leak` allocations after it then both fit in the 64-byte buffer.
        types = {"ints": ["i7", "u9", "i33"], "floats": ["f32"], "elem": "u32", "len": 3,
                 "fields": {"x": "u32", "y": "i32"}, "opt": "u32"}
        program = {"seed": 0, "profile": "ext", "globals": [], "types": types, "funcs": [
            {"name": "f1", "params": [], "err": True, "ret": LIT("u32", 0),
             "body": [["if", ["cmp", "==", LIT("u32", 1), LIT("u32", 1)], [["fail"]], []]]},
            {"name": "f0", "params": [], "err": True, "ret": LIT("u32", 5),
             "body": [["with_alloc", "hp1", 4, ["try", "f1", []], "defer", 77, [["let", "x2", "u32", LIT("u32", 1)]]]]},
            {"name": "work", "params": [["p0", "u32"], ["p1", "u32"]], "err": False, "ret": ["var", "x3"],
             "body": [["let", "x3", "u32", ["catch", "f0", [], LIT("u32", 9)]],
                      ["with_alloc", "hp4", 8, LIT("u32", 1), "leak", 123, [["let", "x5", "u32", LIT("u32", 2)]]],
                      ["with_alloc", "hp6", 8, LIT("u32", 1), "leak", 124, [["let", "x7", "u32", LIT("u32", 2)]]]]}]}
        self.assertIsNone(zig_gen.typecheck_error(program))
        self.assertEqual(zig_gen.evaluate(program)[0], {"ok": 9})

    def test_committed_program_reproducers_are_well_formed(self):
        cases = sorted((HERE / "regressions").glob("zig-*"))
        self.assertTrue(cases, "expected at least one committed generated-program reproducer")
        for case in cases:
            program = json.loads((case / "program.json").read_text())
            self.assertIsNone(zig_gen.typecheck_error(program), case.name)
            meta = json.loads((case / "case.json").read_text())
            self.assertEqual((meta["profile"], meta["seed"]), (program.get("profile", "core"), program["seed"]), case.name)
            self.assertIn(meta["classification"], ("translator", "model", "upstream-zig", "generator"), case.name)
            zig_gen.recorded(meta)

    def test_ext_outcomes_are_compared_by_kind(self):
        expected = [{"ok": 5}, {"panic": "divideByZero"}, {"panic": "shiftRhsTooBig"}, {"ok": 1, "nan": True}]
        native = "noise\nFUZZSTART 0\nFUZZ 0 ok 5\nFUZZ 1 panic divideByZero\nFUZZ 2 panic shiftRhsTooBig\nFUZZ 3 ok 1\n"
        self.assertEqual(zig_gen.verify(expected, native, "native"), [])
        lean = "FUZZ 0 ok 5\nFUZZ 1 fail Zig.Error.divByZero\nFUZZ 2 fail Zig.Error.overflow\nFUZZ 3 fail Zig.Error.unspecified\n"
        self.assertEqual(zig_gen.verify(expected, lean, "lean"), [])
        # Another value, another check, a value where a panic is due, a missing line: all mismatches.
        wrong = "FUZZ 0 ok 6\nFUZZ 1 fail Zig.Error.overflow\nFUZZ 2 ok 0\n"
        errors = zig_gen.verify(expected, wrong, "lean")
        self.assertEqual(len(errors), 4)
        self.assertIn("input 1: expected fail Zig.Error.divByZero, got fail Zig.Error.overflow", errors[1])
        self.assertIn("no outcome line", errors[3])
        # `.unspecified` stands in only for an input that made a NaN; natively a panic's check must be the same one.
        self.assertEqual(len(zig_gen.verify(expected, lean.replace("ok 5", "fail Zig.Error.unspecified"), "lean")), 1)
        self.assertEqual(len(zig_gen.verify(expected, native.replace("shiftRhsTooBig", "shlOverflow"), "native")), 1)
        text = zig_gen.lean_checks(f"{MEM0}\ndef entry (p0 : BitVec 32) (p1 : BitVec 32) : Zig.MemM (BitVec 32) := do",
                                   "Fuzze1", expected)
        self.assertIn('#eval IO.println s!"FUZZ 3 {outcome ((Fuzze1.entry 305419896#32 2863311530#32).run\' '
                      '(Fuzze1.mem0 .fresh))}"', text)
        self.assertNotIn("#guard", text)

    def test_zig_0_14_1_safety_checks(self):
        """The reference follows Zig 0.14.1's Sema where it checks differently (LEGACY_CHECKS)."""
        def run(program, zig):
            self.assertIsNone(zig_gen.typecheck_error(program))
            return zig_gen.evaluate(program, zig)[0]

        cast = lambda src, dst, v: _ext([], ret=("conv", "widen", dst, "u32", ["conv", "intcast", src, dst, LIT(src, v)]))  # noqa: E731
        # One `integerOutOfBounds` later; 0.14.1's LLVM backend names the bound that fails: below an
        # unsigned destination's least value `negativeToUnsigned`, every other `castTruncatedData`.
        self.assertEqual(run(cast("i33", "u9", -1), None), {"panic": "integerOutOfBounds"})
        self.assertEqual(run(cast("i33", "u9", -1), "0.14.1"), {"panic": "negativeToUnsigned"})
        self.assertEqual(run(cast("i7", "u9", -1), "0.14.1"), {"panic": "negativeToUnsigned"})
        self.assertEqual(run(cast("i33", "u9", 600), "0.14.1"), {"panic": "castTruncatedData"})
        self.assertEqual(run(cast("u32", "u9", 600), "0.14.1"), {"panic": "castTruncatedData"})
        self.assertEqual(run(cast("u32", "u9", 6), "0.14.1"), {"ok": 6})
        # `<<|` checks its count in 0.14.1 when the width is not a power of two.
        shl = lambda ty, c: _lang([], ret=("conv", "widen", ty, "u32", ["sat", "<<|", ty, LIT(ty, 1), LIT(ty, c)]))  # noqa: E731
        self.assertEqual(run(shl("u7", 7), None), {"ok": 127})
        self.assertEqual(run(shl("u7", 7), "0.14.1"), {"panic": "shiftRhsTooBig"})
        self.assertEqual(run(shl("u7", 6), "0.14.1"), {"ok": 64})
        self.assertEqual(run(shl("u8", 9), "0.14.1"), {"ok": 255})
        # 0.14.1's `@intFromFloat` converts before its check: out of range is unchecked illegal behaviour.
        to_int = _ext([], ret=("conv", "bitcast", "i32", "u32", ["conv", "widen", "i7", "i32",
                                                                  ["f2i", "f32", "i7", LIT("f32", 0x42800000), False]]))
        self.assertEqual(run(to_int, None), {"panic": "integerPartOutOfBounds"})
        self.assertEqual(run(to_int, "0.14.1"), {"illegal": "integerPartOutOfBounds", "model": "illegal"})
        # Such an input has any native outcome, a harness that crashed at it included (`FUZZEXIT`), and
        # `.illegal` in the model; a harness that ended at any other input is a mismatch.
        expected = [{"ok": 5}, {"illegal": "integerPartOutOfBounds", "model": "illegal"}, {"ok": 1}]
        self.assertEqual(zig_gen.verify(expected, "FUZZSTART 0\nFUZZ 0 ok 5\nFUZZ 1 ok 77\nFUZZ 2 ok 1\n", "native"), [])
        # After the crash the harness runs again from the next input, which is compared as usual.
        crash = "FUZZSTART 0\nFUZZ 0 ok 5\nFUZZEXIT 139\nFUZZSTART 2\n"
        self.assertEqual(zig_gen.verify(expected, crash + "FUZZ 2 ok 1\n", "native"), [])
        errors = zig_gen.verify(expected, crash + "FUZZ 2 ok 2\n", "native")
        self.assertEqual(errors, ["error: native input 2: expected ok 1, got ok 2"])
        self.assertIn("input 2: expected ok 1, got no outcome line", zig_gen.verify(expected, crash, "native")[0])
        errors = zig_gen.verify(expected, "FUZZSTART 0\nFUZZEXIT 139\n", "native")
        self.assertIn("harness ended at input 0 with status 139", errors[0])
        self.assertEqual(len(zig_gen.verify(expected, "FUZZSTART 0\nFUZZ 0 ok 5\nFUZZ 1 ok 7\nFUZZ 2 ok 1\nFUZZEXIT 1\n",
                                            "native")), 1)
        # A harness killed before its start marker ran no input, even where input 0 would be illegal.
        first_illegal = [{"illegal": "integerPartOutOfBounds", "model": "illegal"}, {"ok": 1}]
        self.assertEqual(zig_gen.verify(first_illegal, "FUZZSTART 0\nFUZZEXIT 139\nFUZZSTART 1\nFUZZ 1 ok 1\n", "native"), [])
        errors = zig_gen.verify(first_illegal, "FUZZEXIT 139\n", "native")
        self.assertIn("ended with status 139 before its start marker", errors[0])
        self.assertIn("no start marker", errors[1])
        self.assertIn("error: native harness printed no start marker (FUZZSTART)",
                      zig_gen.verify([{"ok": 1}], "FUZZ 0 ok 1\n", "native"))
        lean = "FUZZ 0 ok 5\nFUZZ 1 fail Zig.Error.illegal\nFUZZ 2 ok 1\n"
        self.assertEqual(zig_gen.verify(expected, lean, "lean"), [])
        self.assertEqual(len(zig_gen.verify(expected, lean.replace("illegal", "overflow"), "lean")), 1)

    def test_harness_docker_options_are_separate_from_the_command(self):
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(zig_gen, "run_harness", return_value="") as run:
            case = Path(tmp) / "expected.json"
            case.write_text(json.dumps({"expected": [{"ok": 0}]}))
            command = ["docker", "run", "--rm", "--platform", "linux/amd64", "image", "/case/driver"]
            status = zig_gen.main(["harness", str(case), str(Path(tmp) / "output"),
                                   "--not-started", "125,126,127", "--", *command])
            self.assertEqual(status, 0)
            run.assert_called_once_with(command, 1, (125, 126, 127))

    def test_harness_rejects_missing_or_misordered_evidence(self):
        expected = [{"illegal": "integerPartOutOfBounds", "model": "illegal"}, {"ok": 7}]
        for text in ["FUZZSTART 0\nFUZZ 1 ok 7\n",
                     "FUZZSTART 0\nFUZZEXIT 139\nFUZZSTART 0\nFUZZ 1 ok 7\n",
                     "FUZZSTART 0\nFUZZEXIT 0\nFUZZSTART 1\nFUZZ 1 ok 7\n",
                     "FUZZSTART 0\nFUZZ 0 ok 0\nFUZZ 1 ok 6\nFUZZ 1 ok 7\n"]:
            self.assertTrue(zig_gen.verify(expected, text, "native"), text)
        self.assertTrue(zig_gen.verify(expected[:1], "FUZZSTART 0\n", "native"))
        self.assertTrue(zig_gen.verify(expected[:1], "FUZZSTART 0\nFUZZEXIT 139\n", "lean"))

    def test_harness_restarts_after_a_crash(self):
        """`run_harness` starts the harness again after the input it crashed at; every other input
        gets its own outcome line, and a harness that did not start is reported."""
        script = ("import os, sys\nfirst = int(sys.argv[-1])\nprint(f'FUZZSTART {first}', file=sys.stderr)\n"
                  "for k in range(first, 4):\n"
                  "    if k in CRASH:\n        sys.stderr.write(f'FUZZ {k} o'); sys.stderr.flush(); os._exit(139)\n"
                  "    print(f'FUZZ {k} ok {k}', file=sys.stderr)\n")
        expected = [{"ok": 0}, {"illegal": "integerPartOutOfBounds", "model": "illegal"}, {"illegal": "integerPartOutOfBounds", "model": "illegal"}, {"ok": 3}]
        with tempfile.TemporaryDirectory() as tmp:
            def run(crash, not_started=(126, 127)):
                path = Path(tmp) / "harness.py"
                path.write_text(f"CRASH = {crash!r}\n" + script)
                return zig_gen.run_harness([sys.executable, str(path)], 4, not_started)
            text = run({1, 2})
            self.assertEqual([line for line in text.splitlines() if line.startswith("FUZZSTART")],
                             ["FUZZSTART 0", "FUZZSTART 2", "FUZZSTART 3"])
            self.assertEqual(zig_gen.verify(expected, text, "native"), [])
            self.assertEqual(zig_gen.verify(expected, run(set()), "native"), [])
            # A crash at a legal input is a mismatch; the inputs after it are still compared.
            errors = zig_gen.verify(expected, run({0}), "native")
            self.assertEqual(errors, ["error: native harness ended at input 0 with status 139"])
            self.assertIsNone(run({0}, not_started=(139,)))

    def test_ext_shrinker_is_minimal_for_synthetic_oracle(self):
        def panics_on_division(program):
            return any(outcome.get("panic") == "divideByZero" for outcome in zig_gen.evaluate(program))

        seeds = [s for s in range(200) if panics_on_division(zig_gen.generate(s, "ext"))][:3]
        self.assertTrue(seeds)
        for seed in seeds:
            reduced = zig_gen.shrink(zig_gen.generate(seed, "ext"), panics_on_division)
            self.assertTrue(zig_gen.typecheck(reduced))
            self.assertTrue(panics_on_division(reduced))
            for candidate in zig_gen.candidates(reduced):
                if zig_gen.typecheck(candidate) and zig_gen.size(candidate) < zig_gen.size(reduced):
                    self.assertFalse(panics_on_division(candidate))
            # One unguarded division is left, in `work` or in a function on the call path to it.
            self.assertLessEqual(len(reduced["funcs"]), 3)
            divisions = [e for f in reduced["funcs"] for e in _subexpressions([f["body"], f["ret"]]) if e[0] == "div"]
            self.assertEqual([e[5] for e in divisions], [False])
            self.assertLess(zig_gen.size(reduced)[0], 460 if len(reduced["funcs"]) == 1 else 900)
        # Guarding an operation is a reduction step of its own.
        program = _ext([["let", "x1", "i7", ["div", "rem", "i7", LIT("i7", 1), LIT("i7", 0), False]]])
        self.assertIn(True, [c["funcs"][-1]["body"][0][3][5] for c in zig_gen.candidates(program)
                             if c["funcs"][-1]["body"] and c["funcs"][-1]["body"][0][3][0] == "div"])

    # --- lang profile ----------------------------------------------------------------------

    def test_lang_profile_is_deterministic_well_typed_and_covers_its_features(self):
        seen, kinds = set(), set()
        for seed in range(300):
            program = zig_gen.generate(seed, "lang")
            self.assertEqual(program["profile"], "lang")
            self.assertIsNone(zig_gen.typecheck_error(program), seed)
            self.assertEqual(program, zig_gen.generate(seed, "lang"))
            seen |= zig_gen.features(program)
            if seed < 40:
                self.assertEqual(zig_gen.render(program), zig_gen.render(json.loads(json.dumps(program))))
            kinds |= {outcome.get("panic", "ok") for outcome in zig_gen.evaluate(program)}
        self.assertEqual(seen, set(zig_gen.LANG_FEATURES))
        self.assertLessEqual({"invalidEnumValue", "inactiveUnionField", "memcpyAlias", "sentinelMismatch",
                              "unwrapNull"}, kinds)
        self.assertLessEqual(kinds - {"ok"}, set(zig_gen.panic_policy()))

    def test_old_profiles_do_not_change_with_lang(self):
        # The lang hooks draw nothing in core/wide/ext: their seeds keep their meaning.
        for seed in range(60):
            for profile in ("core", "wide", "ext"):
                text = json.dumps(zig_gen.generate(seed, profile))
                for tag in sorted(zig_gen.LANG_STMT_TAGS | zig_gen.LANG_EXPR_TAGS):
                    self.assertNotIn(f'["{tag}"', text)

    def test_lang_constructs_are_rejected_outside_the_lang_profile(self):
        body = [["let_enum", "en1", ["elit", "a"]]]
        self.assertTrue(zig_gen.typecheck(_lang(body)))
        self.assertFalse(zig_gen.typecheck(_ext(body)))
        self.assertFalse(zig_gen.typecheck({**_lang([]), "types": EXT_TYPES}))  # lang needs its own types

    def test_typecheck_rejects_invalid_lang_programs(self):
        loop = lambda body: [["while", "lp1", 2, body]]  # noqa: E731
        good = [loop([["continue"]]), loop([["break_to", "lp1"]]), [["lblock", "lb1", [["break_blk", "lb1"]]]],
                [["let_array", "ar1", [LIT("i7", 0)] * 3], ["memcpy", "ar1", 0, "ar1", 1, 2]]]
        for body in good:
            self.assertIsNone(zig_gen.typecheck_error(_lang(body)), body)
        # Each is rejected for its own reason; an exit sits in an `if` so the final return stays reachable.
        maybe = lambda stmt: ["if", ["cmp", "==", LIT("u32", 1), LIT("u32", 2)], [stmt], []]  # noqa: E731
        bad = [
            ([maybe(["continue"])], "continue outside a loop"),
            (loop([["break_to", "lp9"]]), "label"),
            (loop([["defer", [["break_to", "lp1"]]]]), "break_to inside defer"),
            ([["lblock", "lb1", [["return", LIT("u32", 1)]]]], "unreachable final return"),  # noreturn block
            ([["let_enum", "en1", ["elit", "a"]], ["switch_enum", "en1", [[["a", "b"], []]]]], "switch_enum prongs"),
            ([["let_array", "ar1", [LIT("i7", 0)] * 3], ["memcpy", "ar1", 2, "ar1", 0, 2]], "count"),
            ([["switch2", LIT("u8", 1), [[[["range", 0, 9]], []], [[5], []]], []]], "overlapping switch items"),
            ([["switch2", LIT("u8", 1), [[[["range", 0, 127]], []], [[["range", 128, 255]], []]], []]],
             "switch covers every value"),
            ([maybe(["fail2"])], "fail outside an error function"),
            ([["let", "x1", "u7", LIT("u7", 0)], ["atomic_store", "x1", "seq_cst", LIT("u7", 1)]], "atomic target"),
        ]
        for body, reason in bad:
            self.assertEqual(zig_gen.typecheck_error(_lang(body)), f"TypeError_: {reason}", body)

    def test_lang_error_captures_do_not_shadow(self):
        # An error branch may hold another `eu_val`/`catch_sw`; Zig rejects a shadowing capture.
        text = zig_gen.LangRenderer(_lang([])).expr(
            ["eu_val", "e1", ["eu_val", "e2", LIT("u32", 1), LIT("u32", 2)], LIT("u32", 3)])
        self.assertEqual(text.count("|err"), 2)
        self.assertNotIn("|err|", text)
        self.assertEqual(len({part.split("|")[0] for part in text.split("else |")[1:]}), 2)

    def test_lang_semantics(self):
        def run(body, ret, funcs=(), globals_=()):
            program = _lang(body, ret, funcs, globals_)
            self.assertIsNone(zig_gen.typecheck_error(program), body)
            return zig_gen.evaluate(program)[0]

        var = lambda name: ["var", name]  # noqa: E731
        # Packed struct bits: a (u5) lowest, then b, then c (i9); a field pointer aliases the struct.
        packed = [["let_packed", "pk1", LIT("u5", 3), LIT("bool", True), LIT("i9", -2)],
                  ["ptr_pfield", "q2", "pk1", "a"], ["store", "q2", "+%=", LIT("u5", 30)]]
        self.assertEqual(run(packed, ["pbits", "pk1"]), {"ok": 1 + (1 << 5) + (510 << 6)})
        # Vectors wrap lane by lane; @reduce(.Add) wraps too.
        vec = [["let_vec", "vc1", [LIT("u7", 100), LIT("u7", 100), LIT("u7", 100)]], ["set_lane", "vc1", 1, LIT("u7", 1)]]
        self.assertEqual(run(vec, ["conv", "widen", "u7", "u32", ["vreduce", "Add", ["vvar", "vc1"]]]), {"ok": 73})
        # continue runs the loop's continue expression; break_to leaves the outer loop.
        loops = [["let", "x1", "u32", LIT("u32", 0)],
                 ["while", "lp2", 4, [["if", ["cmp", "==", var("lp2"), LIT("u32", 1)], [["continue"]], []],
                                      ["while", "lp3", 3, [["if", ["cmp", "==", var("lp2"), LIT("u32", 3)],
                                                            [["break_to", "lp2"]], []],
                                                           ["set", "x1", "+%=", LIT("u32", 1)]]]]]]
        self.assertEqual(run(loops, var("x1")), {"ok": 6})
        # A labelled block is left by its break; its defers run first.
        block = [["let", "x1", "u32", LIT("u32", 0)],
                 ["lblock", "lb2", [["defer", [["set", "x1", "^=", LIT("u32", 8)]]],
                                    ["if", ["cmp", "==", var("p0"), LIT("u32", 0)], [["break_blk", "lb2"]], []],
                                    ["set", "x1", "+%=", LIT("u32", 1)]]]]
        self.assertEqual(run(block, var("x1")), {"ok": 8})
        # @memcpy panics on overlapping ranges of one array, copies otherwise.
        arr = [["let_array", "ar1", [LIT("i7", 1), LIT("i7", 2), LIT("i7", 3)]]]
        self.assertEqual(run(arr + [["memcpy", "ar1", 0, "ar1", 1, 2]], LIT("u32", 0)), {"panic": "memcpyAlias"})
        self.assertEqual(run(arr + [["memcpy", "ar1", 0, "ar1", 2, 1]],
                             ["conv", "bitcast", "i32", "u32", ["conv", "widen", "i7", "i32", ["index", "ar1", LIT("u32", 0)]]]),
                         {"ok": 3})
        # @enumFromInt of a value that is no tag; reading the inactive field of a bare union; a sentinel slice.
        self.assertEqual(run([["let_enum", "en1", ["efrom", LIT("u8", 5), False]]], LIT("u32", 0)),
                         {"panic": "invalidEnumValue"})
        self.assertEqual(run([["let_enum", "en1", ["efrom", LIT("u8", 9), False]]],
                             ["conv", "widen", "u8", "u32", ["eint", ["evar", "en1"]]]), {"ok": 9})
        self.assertEqual(run([["let_bunion", "bu1", "a", LIT("u32", 4)]], ["bfield", "bu1", "a"]), {"ok": 4})
        self.assertEqual(run([["let_bunion", "bu1", "b", LIT("i16", 4)]], ["bfield", "bu1", "a"]),
                         {"panic": "inactiveUnionField"})
        sarr = [["let_sarr", "sa1", [LIT("u8", 1), LIT("u8", 0), LIT("u8", 2)]]]
        self.assertEqual(run(sarr, ["sslice", "sa1", LIT("u32", 1)]), {"ok": 1})
        self.assertEqual(run(sarr, ["sslice", "sa1", LIT("u32", 3)]), {"ok": 3})
        self.assertEqual(run(sarr, ["sslice", "sa1", LIT("u32", 2)]), {"panic": "sentinelMismatch"})
        # Single-threaded atomics: the old value, wrapping, Nand; a strong cmpxchg's fallback on success.
        atomics = [["let", "x1", "u8", LIT("u8", 0xF0)], ["atomic_rmw", "ar2", "Nand", "seq_cst", "x1", LIT("u8", 0x3C)],
                   ["cmpxchg", "cx3", "x1", LIT("u8", 0xCF), LIT("u8", 5), LIT("u8", 77)]]
        self.assertEqual(run(atomics, ["bin", "+%", ["conv", "widen", "u8", "u32", var("ar2")],
                                       ["conv", "widen", "u8", "u32", ["bin", "+%", var("x1"), var("cx3")]]]),
                         {"ok": 0xF0 + 5 + 77})
        # Errors by name: catch with a switch, an error union local, try passes the error on.
        fallible = {"name": "f0", "params": [["p0", "u32"]], "err": True,
                    "body": [["if", ["cmp", "==", var("p0"), LIT("u32", 0)], [["fail2"]], []]], "ret": var("p0")}
        relay = {"name": "f1", "params": [], "err": True, "body": [], "ret": ["try", "f0", [LIT("u32", 0)]]}
        self.assertEqual(run([], ["catch_sw", "f1", [], LIT("u32", 1), LIT("u32", 2)], [fallible, relay]), {"ok": 2})
        self.assertEqual(run([["let_eu", "eu1", "f0", [LIT("u32", 7)]]], ["eu_val", "eu1", LIT("u32", 1), LIT("u32", 2)],
                             [fallible]), {"ok": 7})
        # Recursion, multi-item switches, saturation and bit counts.
        self.assertEqual(run([], ["rdown", LIT("u32", 4), LIT("u32", 7), LIT("u32", 0)]), {"ok": 11})
        self.assertEqual(run([], ["rdown", LIT("u32", 4), LIT("u32", 2), LIT("u32", 99)]), {"ok": 99})
        self.assertEqual(run([], ["rcall", "u32", LIT("u32", 2), LIT("u32", 3)]), {"ok": 30})
        switch = [["let", "x1", "u32", LIT("u32", 0)],
                  ["switch2", LIT("u8", 5), [[[1, ["range", 4, 6]], [["set", "x1", "=", LIT("u32", 1)]]]],
                   [["set", "x1", "=", LIT("u32", 2)]]]]
        self.assertEqual(run(switch, var("x1")), {"ok": 1})
        self.assertEqual(run([], ["conv", "widen", "u7", "u32", ["sat", "<<|", "u7", LIT("u7", 3), LIT("u7", 6)]]),
                         {"ok": 127})
        self.assertEqual(run([], ["bitop", "clz", "u7", LIT("u7", 1)]), {"ok": 6})
        # A 2-D loop iterates a copy taken at its start.
        mat = [["let_mat", "mt1", [[LIT("i7", 1), LIT("i7", 2), LIT("i7", 3)], [LIT("i7", 4), LIT("i7", 5), LIT("i7", 6)]]],
               ["let", "x2", "u32", LIT("u32", 0)],
               ["for_mat", "mt1", "e3", [["mat_set", "mt1", LIT("u32", 1), LIT("u32", 2), "=", LIT("i7", 0)],
                                         ["set", "x2", "+%=", ["conv", "bitcast", "i32", "u32",
                                                               ["conv", "widen", "i7", "i32", var("e3")]]]]]]
        self.assertEqual(run(mat, var("x2")), {"ok": 21})

    def test_lang_arena_filter_names_each_versions_declaration(self):
        program = zig_gen.generate(252, "lang")
        self.assertIn('["with_arena"', json.dumps(program["funcs"]))
        for zig, name in ((None, "heap.ArenaAllocator"), ("0.16.0", "heap.ArenaAllocator"),
                          ("0.15.2", "heap.arena_allocator."), ("0.14.1", "heap.arena_allocator.")):
            with tempfile.TemporaryDirectory() as tmp:
                zig_gen.write_case(program, tmp, zig)
                names = json.loads((Path(tmp) / "expected.json").read_text())["translate_args"][1].split(",")
            self.assertIn(name, names, zig)
            self.assertEqual("SinglyLinkedList." in names, zig == "0.15.2")
            self.assertEqual("linked_list." in names, zig == "0.14.1")
            self.assertNotIn({"heap.ArenaAllocator": "heap.arena_allocator.",
                              "heap.arena_allocator.": "heap.ArenaAllocator"}[name], names, zig)

    def test_lang_blocks_that_never_complete(self):
        self.assertTrue(zig_gen._exits(["lblock", "lb1", [["return", LIT("u32", 0)]]]))
        self.assertFalse(zig_gen._exits(["lblock", "lb1", [["if", LIT("bool", True), [["break_blk", "lb1"]], []],
                                                            ["return", LIT("u32", 0)]]]))
        for seed in range(80):
            program = zig_gen.generate(seed, "lang")
            for _, node in shrink.nodes(program):
                if zig_gen._tagged(node, ("lblock",)) and len(node) == 3:
                    self.assertFalse(zig_gen._exits(node), seed)

    def test_lang_renders_labels_only_when_used(self):
        program = _lang([["let", "x5", "u32", LIT("u32", 0)], ["while", "lp1", 2, [["break"]]],
                         ["while", "lp2", 2, [["while", "lp3", 1, [["continue_to", "lp2"]]]]],
                         ["lblock", "lb4", [["set", "x5", "=", LIT("u32", 1)]]]], ["var", "x5"])
        self.assertIsNone(zig_gen.typecheck_error(program))
        text = zig_gen.render(program)
        self.assertIn("wl_lp2: while", text)
        self.assertIn("continue :wl_lp2;", text)
        self.assertNotIn("wl_lp1", text)
        self.assertNotIn("lb4:", text)

    def test_lang_shrinker_is_minimal_for_synthetic_oracle(self):
        def panics_on_enum(program):
            return any(outcome.get("panic") == "invalidEnumValue" for outcome in zig_gen.evaluate(program))

        seeds = [s for s in range(200) if panics_on_enum(zig_gen.generate(s, "lang"))][:2]
        self.assertTrue(seeds)
        for seed in seeds:
            reduced = zig_gen.shrink(zig_gen.generate(seed, "lang"), panics_on_enum)
            self.assertTrue(panics_on_enum(reduced))
            for candidate in zig_gen.candidates(reduced):
                if zig_gen.typecheck(candidate) and zig_gen.size(candidate) < zig_gen.size(reduced):
                    self.assertFalse(panics_on_enum(candidate))
            self.assertEqual([e[2] for f in reduced["funcs"] for e in _subexpressions([f["body"], f["ret"]])
                              if e[0] == "efrom"], [False])

    def test_lean_checks_follow_the_translated_signature(self):
        pure = "def entry (p0 : BitVec 32) (p1 : BitVec 32) : Zig.Result (BitVec 32) := do"
        memory = f"{MEM0}\ndef entry (p0 : BitVec 32) (p1 : BitVec 32) : Zig.MemM (BitVec 32) := do"
        expected = [1, 2, 3, 4]
        text = zig_gen.lean_checks(pure, "Fuzzs1", expected)
        self.assertIn("#guard successful (Fuzzs1.entry 0#32 0#32) == some 1#32", text)
        text = zig_gen.lean_checks(memory, "Fuzzs1", expected)
        self.assertIn(".run' (Fuzzs1.mem0 .fresh)", text)
        for bad in ("def other", memory.replace(MEM0, "")):
            with self.assertRaises(ValueError):
                zig_gen.lean_checks(bad, "Fuzzs1", expected)

    def test_lean_checks_pass_the_arbitrary_words(self):
        """A program that reads the oracle (a heap program, through `@returnAddress`) has them in `mem0`."""
        entry = "\ndef entry (p0 : BitVec 32) (p1 : BitVec 32) : Zig.{} (BitVec 32) := do"
        for monad, before in (("MemM", ".run' "), ("ConcM Tgt", " o m ")):
            for mem0, start in ((MEM0, "Fuzzw1.mem0 .fresh"),
                                (MEM0_WORDS, f"Fuzzw1.mem0 .fresh {start_memory.WORDS}")):
                text = zig_gen.lean_checks(mem0 + entry.format(monad), "Fuzzw1", [{"ok": 1}] * 8)
                self.assertIn(f"{before}({start})", text)


def _subexpressions(node):
    out = []
    if isinstance(node, list):
        if node and isinstance(node[0], str) and node[0] in zig_gen.EXPR_TAGS:
            out.append(node)
        for child in node:
            out.extend(_subexpressions(child))
    return out


if __name__ == "__main__":
    unittest.main()
