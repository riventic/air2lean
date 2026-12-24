#!/usr/bin/env python3
"""Zig 0.17.1 translator regressions on hand-written, 0.17-shaped AIR (not compiler output).

Usage: test_cli.py BINARY [--elaborate]

1. `air/`: every new or renamed 0.17.1 tag that the subset admits translates; with
   `--elaborate` the generated Lean is checked by `lake env lean` together with kernel-checked
   semantic examples (`@divCeil`, `@fromBackingInt`'s enum check, ...).
2. `reject/`: each file fails with exit status 1 and the stable diagnostic in `expect.json`, and
   leaves the output file untouched.
3. Upgrade: the committed 0.16.0 golden AIR of every example (of its newest version for an
   example not selected for 0.16.0, which must then be rejected), rewritten to 0.17.1 spelling (tag
   renames, the `bitcast` split, `bool_and`/`bool_or` as `bit_and`/`bit_or`, the `safe` build
   mode), translates to the same Lean as the 0.16.0 AIR, apart from the profile's version and the
   intended 0.17.1 semantic changes (integers with padding bits stored extended, the f80
   `@trunc` routine).
"""
import copy
import json
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from example_args import example_args  # noqa: E402
SEMANTICS = """
open Zig017 in
section
example : divCeilU 7#32 2#32 = pure 4#32 := by rfl
example : divCeilU 6#32 3#32 = pure 2#32 := by rfl
example : divCeilU 0#32 5#32 = pure 0#32 := by rfl
example : divCeilU 4294967295#32 2#32 = pure 2147483648#32 := by rfl
-- The hand-written `div_ceil` has no Sema check before it (real 0.17.1 AIR does, and
-- divceil/check.sh compares that export with native): a zero divisor and `minInt / -1` reach
-- the op unchecked, illegal behaviour (S3, illegal-behavior.md rows 7, 8).
example : divCeilU 1#32 0#32 = throw .illegal := by rfl
example : divCeilI 5#8 3#8 = pure 2#8 := by rfl
example : divCeilI (-5#8) 3#8 = pure (-1#8) := by rfl
example : divCeilI 5#8 (-3#8) = pure (-1#8) := by rfl
example : divCeilI (-5#8) (-3#8) = pure 2#8 := by rfl
example : divCeilI (-6#8) 3#8 = pure (-2#8) := by rfl
example : divCeilI (-128#8) (-1#8) = throw .illegal := by rfl
example : divCeilI 1#8 0#8 = throw .illegal := by rfl
example : fromBacking 1#8 = pure .green := by rfl
example : fromBacking 3#8 = throw .panic := by rfl
example : toBacking .blue = pure 2#8 := by rfl
example : enumFromInt 2#32 = pure .blue := by rfl
example : enumFromInt 258#32 = throw .panic := by rfl
example : narrow 300#32 = throw .overflow := by rfl
example : widen 200#8 = pure 200#32 := by rfl
example : both true false = pure false := by rfl
example : both false true = pure true := by rfl
example : field { a := 1#16, b := 7#32 } = pure 7#32 := by rfl
example : twice 21#32 = pure 42#32 := by rfl
example : fill 7#16 = pure #v[7#16, 7#16, 7#16] := by rfl
example : toVec #v[1#8, 2#8, 3#8, 4#8] = pure ⟨#v[1#8, 2#8, 3#8, 4#8]⟩ := by rfl
-- The sentinel, the array's last item, is not a lane.
example : toVecSentinel #v[1#8, 2#8, 3#8, 0#8] = pure ⟨#v[1#8, 2#8, 3#8]⟩ := by rfl
end
"""


def translate(binary, air, output, namespace, prefix=None, extra=()):
    command = [str(binary), str(air), "-o", str(output), "--namespace", namespace, *extra]
    if prefix:
        command += ["--prefix", prefix]
    return subprocess.run(command, text=True, capture_output=True, check=False, timeout=120)


def positive(binary, elaborate):
    with tempfile.TemporaryDirectory(prefix="air2lean-zig017-") as directory:
        output = Path(directory) / "Gen.lean"
        result = translate(binary, HERE / "air", output, "Zig017", "zig017.")
        assert result.returncode == 0, result.stderr
        text = output.read_text()
        header = json.loads(text.splitlines()[0].removeprefix("-- air2lean-profile: "))
        assert header["profile"]["zig_version"] == "0.17.1", header
        # 0.17.1's `safe` build mode keeps the version-independent profile spelling.
        assert header["profile"]["build_mode"] == "ReleaseSafe", header
        assert "__func_" not in text, "a 0.17.1 instance name leaked into the translation"
        for needle in ("Zig.divCeil false", "Zig.divCeil true", "Zig.Float.divCeil",
                       "Zig.Vec.map2M (fun x0 x1 => Zig.divCeil true x0 x1)",
                       "Zig.enumOf (Color.ofInt?", "(p0 && p1)", "(i2 || p1)", "(p0 &&& p1)",
                       "Zig.load (BitVec 32) 4 i1", "Zig.Float.toBits? p0",
                       # Every `&v[i]` is a lane pointer (`u32` lanes here): the vector's
                       # address and alignment, lane `i` at bit `32 * i` of its 16 bytes.
                       "Zig.storeLane (α := BitVec 32) 16 16 64 i2 p1",
                       "Zig.loadLane (BitVec 32) 16 4 32 i4",
                       # A runtime `@splat` to an array is the array of copies of its operand.
                       "(Vector.replicate 3 p0 : Vector (BitVec 16) 3)",
                       # `array_to_vector`: lane `i` is item `i`; a sentinel is dropped.
                       "(⟨p0⟩ : Zig.Vec (BitVec 8) 4)",
                       "(⟨(p0 : Vector (BitVec 8) 4).pop⟩ : Zig.Vec (BitVec 8) 3)",
                       # A `__func_<n>` generic instance gets the stable `__anon_<k>` name.
                       "def double__anon_1"):
            assert needle in text, f"missing {needle!r}"
        checks = 1
        if elaborate:
            checked = Path(directory) / "Zig017Check.lean"
            checked.write_text(text + SEMANTICS)
            run = subprocess.run(["lake", "env", "lean", str(checked)], cwd=ROOT, text=True,
                                 capture_output=True, check=False, timeout=1800)
            assert run.returncode == 0, run.stdout + run.stderr
            checks += SEMANTICS.count("example")
        return checks


def rejections(binary):
    expect = json.loads((HERE / "reject" / "expect.json").read_text())
    files = sorted(p.stem for p in (HERE / "reject").glob("*.json") if p.name != "expect.json")
    assert files == sorted(expect), "every rejection fixture needs exactly one expected diagnostic"
    for name, fragment in sorted(expect.items()):
        with tempfile.TemporaryDirectory(prefix="air2lean-zig017-reject-") as directory:
            air = Path(directory) / "air"
            air.mkdir()
            (air / f"{name}.json").write_text((HERE / "reject" / f"{name}.json").read_text())
            output = Path(directory) / "Gen.lean"
            output.write_text("sentinel\n")
            result = translate(binary, air, output, "Reject")
            assert result.returncode == 1, (name, result.returncode, result.stderr)
            assert fragment in result.stderr, (name, fragment, result.stderr)
            assert output.read_text() == "sentinel\n", f"{name}: rejected input replaced output"
    return len(expect)


def pointer_like(types, ty):
    t = types[ty]
    if t["k"] == "optional":
        t = types[t["child"]]
    return t["k"] == "ptr"


def upgrade_tag(doc, inst, producers):
    """The 0.17.1 spelling of a 0.16.0 instruction (`docs/zig-0.17-delta.md` §(a))."""
    tag, types = inst["tag"], doc["types"]
    renamed = {"intcast": "int_cast", "intcast_safe": "int_cast_safe",
               "struct_field_val": "agg_field_val", "bool_and": "bit_and", "bool_or": "bit_or"}
    if tag in renamed:
        return renamed[tag]
    if tag != "bitcast":
        return tag
    operand = inst["args"][0]
    source = operand.get("ty") if "inst" not in operand else producers.get(operand["inst"])
    if source is None:
        return "bit_cast_safe"
    src, dst = types[source]["k"], types[inst["ty"]]["k"]
    if pointer_like(types, source) and pointer_like(types, inst["ty"]):
        return "ptr_cast"
    if pointer_like(types, inst["ty"]):
        return "ptr_from_int"
    if pointer_like(types, source):
        return "int_from_ptr"
    if src in ("error_set", "error_union") and dst in ("error_set", "error_union"):
        return "error_cast"
    if src == "error_set":
        return "int_from_error"
    if dst == "error_set":
        return "error_from_int"
    return "bit_cast_safe"


def walk(body):
    for inst in body:
        yield inst
        for key in ("body", "then", "else"):
            yield from walk(inst.get(key, []))
        for case in inst.get("cases", []):
            yield from walk(case.get("body", []))


def upgraded(doc):
    doc = copy.deepcopy(doc)
    producers = {i["id"]: i.get("ty") for i in walk(doc["body"])}
    for inst in walk(doc["body"]):
        inst["tag"] = upgrade_tag(doc, inst, producers)
    doc["zig_version"] = "0.17.1"
    if "profile" in doc:
        doc["profile"]["zig_version"] = "0.17.1"
        doc["profile"]["build_mode"] = {"Debug": "debug", "ReleaseSafe": "safe", "ReleaseFast": "fast",
                                        "ReleaseSmall": "small"}[doc["profile"]["build_mode"]]
    return doc


NORMALIZE_AIR = runpy.run_path(str(ROOT / "scripts" / "normalize-air.py"))


def overlay_key(doc):
    """The identity under which `scripts/normalize-air.py`'s overlay replaces a golden file: the
    function's storage name with compiler identities normalized. The file name is not it: a name
    outside the portable alphabet is stored hashed (`~air2lean-sha256-…`) in a newer directory and
    literally in an older one (`atomic.Value(u32).init`)."""
    name = NORMALIZE_AIR["IDENTITY_MARKER"].sub(r"__\1_N", doc["name"])
    return NORMALIZE_AIR["storage_name"](name, doc)


def golden_version(example):
    """The version whose committed golden set stands in for `example`'s 0.16.0 AIR: 0.16.0, or
    for an example not selected for 0.16.0 (threadsync) the newest version it is selected for."""
    if selectable(example, "0.16.0"):
        return "0.16.0"
    versions = (ROOT / "examples" / example / "zig-versions").read_text().split()
    return max(versions, key=lambda v: tuple(map(int, v.split("."))))


def golden_set(example):
    """`scripts/check.sh`'s golden set of `example` on the x86_64-linux reference host: the
    shared `air/`, then the version's `air/` and `air-linux/`. A later directory replaces every
    earlier file of the same function up to compiler identities (`wake__anon_9723` by
    `wake__anon_11486`), as `scripts/normalize-air.py`'s overlay does (`overlay_key`).

    check.sh compares the set without profiles (`normalize-air.py` drops them): a shared file keeps
    the profile of the version it was exported with. One translation needs one profile, so a set
    whose files carry different profiles takes the newest layer's, the version's own."""
    layers, newest = {}, None
    version = golden_version(example)
    for directory in (ROOT / "tests/golden" / example / "air", ROOT / "tests/golden" / version / example / "air",
                      ROOT / "tests/golden" / version / example / "air-linux"):
        layer = {}
        for path in sorted(directory.glob("*.json")) if directory.is_dir() else []:
            doc = json.loads(path.read_text())
            layer.setdefault(overlay_key(doc), {})[path.name] = doc
            newest = doc.get("profile", newest)
        layers.update(layer)
    files = {name: doc for layer in layers.values() for name, doc in layer.items()}
    if len({"profile" in doc for doc in files.values()}) > 1:
        # A golden set that mixes schema-12 and legacy files: compare it on the legacy profile.
        for name, doc in files.items():
            doc.pop("profile", None)
            doc["schema"] = min(doc["schema"], 11)
            # A legacy (schema-11) program names no modules (docs/air-json.md §Identity).
            files[name] = strip_identities(doc)
    elif any(doc.get("profile") != newest for doc in files.values()):
        for doc in files.values():
            doc["profile"] = copy.deepcopy(newest)
    return files


def strip_identities(value, root=True):
    """`value` without the module identity keys (as scripts/gen-integrity.py's compose)."""
    if isinstance(value, list):
        return [strip_identities(v, False) for v in value]
    if not isinstance(value, dict):
        return value
    named = root or "func" in value or "name" in value
    return {k: strip_identities(v, False) for k, v in value.items()
            if k not in ("comptime_fn_module", "instance_key", "comptime_fn_instance_key")
            and not (k == "module" and named)}


def legacy_args(files):
    """A legacy (schema 1-11) set needs the named reference profile explicitly."""
    return ["--profile", "legacy-abi64-le"] if any(d["schema"] < 12 for d in files.values()) else []


def as_version(doc, version):
    doc = copy.deepcopy(doc)
    doc["zig_version"] = version
    if "profile" in doc:
        doc["profile"]["zig_version"] = version
    return doc


EXT_LET = re.compile(r"\(letI : Zig\.Enc \(BitVec (\d+)\) := Zig\.intEncExt \.(?:little|big) (?:true|false) \1; ")
LOOSE_LET = re.compile(r"\(letI : Zig\.Enc \(Bool\) := Zig\.boolEncLoose; ")
EXT_ENC = re.compile(r"\(Zig\.intEncExt \.(?:little|big) (?:true|false) \d+\)\.(encode|decode)\b")


def balanced(text, i):
    """The end of the parenthesized term that starts at `text[i]`."""
    depth = 0
    for j in range(i, len(text)):
        depth += {"(": 1, ")": -1}.get(text[j], 0)
        if depth == 0:
            return j + 1
    raise AssertionError(f"unbalanced term at {i}")


def without_int_ext(text):
    """`text` with 0.17.1's extended encoding of integers with padding bits (`Zig.intEncExt`,
    `Dialect.intPadding`) replaced by the default instance, as a 0.16.0 translation spells it."""
    return without_let(EXT_ENC.sub(r"Zig.Enc.\1", text), EXT_LET)


def without_loose_bools(text):
    """`text` with the encoding of a `bool` that 0.16.0's LLVM backend stores as an `i1`
    (`Zig.boolEncLoose`) replaced by the default instance: 0.17.1 stores the extended byte."""
    text = text.replace("(Zig.boolEncLoose)", "(inferInstance : Zig.Enc (Bool))")
    return without_let(text, LOOSE_LET)


def without_let(text, pattern):
    """`text` with every `(letI … := …; term)` whose head matches `pattern` replaced by `term`."""
    while m := pattern.search(text):
        end = balanced(text, m.start())
        text = text[:m.start()] + text[m.end():end - 1] + text[end:]
    return text


# The key of the profile's transcendental functions starts with the profile's version
# (`BuildProfile.libmKey`, premise MTH-02: the version's compiler_rt routine).
OLD_LIBM, NEW_LIBM = (r'def libmImpl : Zig.LibmImpl := { key := "[\"' + v + r'\",' for v in ("0.16.0", "0.17.1"))
F16_FMA_VIA_F64 = re.compile(r"\(Zig\.Float\.viaF64 (Zig\.Float\.fma(?:Rt017)?Chk)\)")


def without_f16_fma_via_f64(text):
    """`text` with 0.17.1's x86_64 `f16` `@mulAdd` (`Dialect.f16MulAdd` `.viaF64`, PR #900: the
    `f64` op on the widened operands, rounded to `f16`) spelled as before 0.17.1, the `f16` op."""
    return F16_FMA_VIA_F64.sub(r"\1", text)


F128_MUL = re.compile(r"Zig\.Float\.mulRoutes (\w+ \w+)")
F128_DIV = re.compile(r"Zig\.Float\.divRoutes Zig\.Float\.divRt016 (id|Zig\.Float\.trunc|Zig\.Float\.floor) (\w+ \w+)")


def without_f128_routes(text):
    """`text` with 0.17.1's x86_64 `f128` `*` and `/`, which LLVM lowers there in several ways
    (`Dialect.severalRoutes`, docs/floats.md §Routes), spelled as before 0.17.1, the helper alone."""
    name = {"id": "div", "Zig.Float.trunc": "divTrunc", "Zig.Float.floor": "divFloor"}
    text = F128_MUL.sub(r"pure (Zig.Float.mulRt \1)", text)
    return F128_DIV.sub(lambda m: f"pure (Zig.Float.{name[m[1]]}Rt016 {m[2]})", text)


def selectable(example, version):
    """`scripts/example-selection.sh`'s version rule (no `zig-versions` file: every version)."""
    versions = ROOT / "examples" / example / "zig-versions"
    return not versions.exists() or version in versions.read_text().split()


def upgrades(binary):
    compared = 0
    for example in sorted(p.name for p in (ROOT / "examples").iterdir() if p.is_dir()):
        files = golden_set(example)
        assert files, f"{example}: no committed golden AIR"
        extra = example_args(ROOT, example)
        namespace = example[0].upper() + example[1:]
        with tempfile.TemporaryDirectory(prefix="air2lean-zig017-upgrade-") as directory:
            directory = Path(directory)
            outputs = {}
            for version, rewrite in (("0.16.0", lambda d: as_version(d, "0.16.0")),
                                     ("0.17.1", lambda d: upgraded(as_version(d, "0.16.0")))):
                air = directory / version
                air.mkdir()
                for name, doc in files.items():
                    (air / name).write_text(json.dumps(rewrite(doc)))
                result = translate(binary, air, directory / f"{version}.lean", namespace, f"{example}.",
                                   extra + legacy_args(files))
                outputs[version] = (result.returncode, result.stderr,
                                    (directory / f"{version}.lean").read_text() if result.returncode == 0 else "")
            (old_rc, old_err, old), (new_rc, new_err, new) = outputs["0.16.0"], outputs["0.17.1"]
            if old_rc != 0:
                # The relabelled set is outside the translator's 0.16.0 scope only for an example
                # not selected for 0.16.0 whose std models were reviewed only for older versions
                # (threadsync: 0.15.2's Thread.Futex); 0.17.1 must agree. Anything else is a
                # translator regression.
                assert not selectable(example, "0.16.0") and "qualified Zig" in old_err, (example, old_err)
                assert new_rc == old_rc, (example, old_err, new_err)
                continue
            if new_rc != 0 and not selectable(example, "0.17.1") and "qualified Zig" in new_err:
                # A 0.17.1-unselected example whose std models are not qualified for 0.17.1
                # (threadsync: 0.15.2's Thread.Futex): the version table rejects it, as intended.
                continue
            assert new_rc == 0, (example, new_err)
            old_head, _, old_body = old.partition("\n")
            new_head, _, new_body = new.partition("\n")
            assert new_head == old_head.replace('"zig_version":"0.16.0"', '"zig_version":"0.17.1"'), example
            # The libm key's profile version (OLD_LIBM), declared once iff the module calls libm.
            assert old_body.count(OLD_LIBM) == new_body.count(NEW_LIBM) == int("libmImpl" in old_body), example
            new_body = new_body.replace(NEW_LIBM, OLD_LIBM)
            # The intended 0.17.1 semantic changes in these goldens: LLVM stores integers with
            # padding bits extended (`Dialect.intPadding`, docs/architecture-audit/enc-exactness.md)
            # compiler-rt f80 `@trunc` (docs/floats.md group I, `Zig.Float.truncRt017Chk`),
            # compiler-rt `@mulAdd` through 0.17.1's `fma.zig` (`Zig.Float.fmaRt017*` for `fmaRt*`),
            # an x86_64 `f16` `@mulAdd` done in `f64` (`without_f16_fma_via_f64`), an x86_64 `f128`
            # `*` or `/` in compiler-rt mode with several routes (`without_f128_routes`)
            # and a `bool` stored as an `i1` before 0.17.1 (`without_loose_bools`).
            # Anything else is a spelling bug.
            assert "Zig.intEncExt" not in old_body and "Zig.boolEncLoose" not in new_body, example
            old_body = without_loose_bools(old_body)
            assert not F16_FMA_VIA_F64.search(old_body), example
            new_body = without_f16_fma_via_f64(without_int_ext(new_body))
            if "--float-semantics" in extra:
                assert old_body.count("Zig.Float.truncChk") >= new_body.count("Zig.Float.truncRt017Chk"), example
                new_body = new_body.replace("Zig.Float.truncRt017Chk", "Zig.Float.truncChk")
                assert "Zig.Float.mulRoutes" not in old_body and "Zig.Float.divRoutes" not in old_body, example
                new_body = without_f128_routes(new_body)
                assert old_body.count("Zig.Float.fmaRt") == new_body.count("Zig.Float.fmaRt017"), example
                new_body = new_body.replace("Zig.Float.fmaRt017", "Zig.Float.fmaRt")
            assert new_body == old_body, f"{example}: 0.17.1 spelling changed the translation"
            compared += 1
    return compared


def main():
    binary = Path(sys.argv[1]).resolve(strict=True)
    elaborate = "--elaborate" in sys.argv[2:]
    checks = positive(binary, elaborate)
    checks += rejections(binary)
    checks += upgrades(binary)
    print(f"{checks} Zig 0.17.1 translator checks passed")


if __name__ == "__main__":
    main()
