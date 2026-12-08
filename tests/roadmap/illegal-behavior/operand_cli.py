#!/usr/bin/env python3
"""CLI regression: value ops whose operands or result disagree in type, as hand-made AIR
(`CheckCtx.checkOperandTypes`, docs/input-validation.md §Operand agreement).

Sema gives the operands of an arithmetic, division, `@min`/`@max`, bitwise, overflow, `@mulAdd`,
`@select`, `not`, `neg`, `@abs` and comparison op one type, and the result follows from it. The
emitter reads the signedness from one operand, so before the rule `cmp_lt(u8, i8)` was translated
as `Zig.lt false p0 p1`, an unsigned comparison of a signed operand, and `add_safe(i8, u8)` as
`Zig.add true p0 p1`.

Each case edits a committed export of `operands.zig` for every supported version; each export
unedited, among them `cmpErr` (two error sets, which Sema compares without a coercion), is the
accepted control. `sentinelItems`, the `aggregate_init` of a sentinel-terminated array whose
sentinel Sema does not pass, takes it from the type's `sentinel_value`; an export without one, or
with one of another type, is rejected.
Never builds or invokes compilers.
"""
import copy
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
VERSIONS = ["0.17.1", "0.16.0", "0.15.2", "0.14.1"]
ARGS = ["--namespace", "Operands", "--prefix", "operands."]


def translate(binary, name, doc):
    """The translator's result and output for the one function `doc`."""
    with tempfile.TemporaryDirectory(prefix="air2lean-operand-cli-") as d:
        air = Path(d) / "air"
        air.mkdir()
        (air / f"operands.{name}.json").write_text(json.dumps(doc))
        out = Path(d) / "Gen.lean"
        out.write_text("sentinel\n")
        result = subprocess.run([str(binary), str(air), "-o", str(out), *ARGS], text=True,
                                capture_output=True, check=False, timeout=60)
        return result, out.read_text()


def insts(body):
    for inst in body:
        yield inst
        for key in ("body", "then", "else"):
            yield from insts(inst.get(key, []))


BOOL = {"k": "bool", "abi_size": 1, "abi_align": 1}


def add_type(doc, ty):
    doc["types"].append(ty)
    return len(doc["types"]) - 1


def retype_param(doc, k, change):
    """Parameter `k` (the signature and its `arg`) gets the type `change(old type)`."""
    new = add_type(doc, change(copy.deepcopy(doc["types"][doc["params"][k]])))
    doc["params"][k] = new
    for inst in insts(doc["body"]):
        if inst["tag"] == "arg" and inst["param"] == k:
            inst["ty"] = new


def retype_result(doc, tag, change):
    """The `tag` instruction's result (and the function's return type) gets `change(old)`."""
    [inst] = [i for i in insts(doc["body"]) if i["tag"] == tag]
    old = inst["ty"]
    inst["ty"] = add_type(doc, change(copy.deepcopy(doc["types"][old])))
    if doc["ret"] == old:
        doc["ret"] = inst["ty"]


def flip_sign(ty):
    """An integer type with the other signedness."""
    ty["signed"] = not ty["signed"]
    return ty


def other_sign(k):
    """Parameter `k` with the other signedness."""
    return lambda doc: retype_param(doc, k, flip_sign)


def other_lane_sign(k):
    """Parameter `k`, an integer vector, with lanes of the other signedness."""
    def edit(doc):
        lane = add_type(doc, flip_sign(copy.deepcopy(doc["types"][doc["types"][doc["params"][k]]["child"]])))
        retype_param(doc, k, lambda ty: {**ty, "child": lane})
    return edit


def result_sign(tag):
    """The `tag` instruction gives the other signedness."""
    return lambda doc: retype_result(doc, tag, flip_sign)


def result_u1(tag):
    return lambda doc: retype_result(doc, tag, lambda _: {"k": "int", "signed": False, "bits": 1,
                                                           "abi_size": 1, "abi_align": 1})


def retag(old, new):
    """The function's one `old` instruction as `new`."""
    def edit(doc):
        [inst] = [i for i in insts(doc["body"]) if i["tag"] == old]
        inst["tag"] = new
    return edit


def neg_int(doc):
    """`negFloat` on an `i8`."""
    i8 = add_type(doc, {"k": "int", "signed": True, "bits": 8, "abi_size": 1, "abi_align": 1})
    doc["params"][0] = doc["ret"] = i8
    for inst in insts(doc["body"]):
        if inst["tag"] in ("arg", "neg"):
            inst["ty"] = i8


def vector_eq_bool(doc):
    """`vecLt` as a scalar `cmp_eq` of the two vectors, giving one `bool`."""
    [inst] = [i for i in insts(doc["body"]) if i["tag"] == "cmp_vector"]
    inst["tag"] = "cmp_eq"
    del inst["op"]
    inst["ty"] = doc["ret"] = add_type(doc, dict(BOOL))


def order_bools(doc):
    """`cmpLt` on two `bool`s."""
    b = add_type(doc, dict(BOOL))
    doc["params"] = [b, b]
    for inst in insts(doc["body"]):
        if inst["tag"] == "arg":
            inst["ty"] = b


def widen_result(doc):
    """`truncTo` giving an `i32`."""
    retype_result(doc, "trunc", lambda ty: {**ty, "bits": 32, "abi_size": 4, "abi_align": 4})


def drop_item(doc):
    """The function's `aggregate_init` without its last operand."""
    [inst] = [i for i in insts(doc["body"]) if i["tag"] == "aggregate_init"]
    inst["args"].pop()


def sentinel_array(doc):
    """The type entry of the function's one array with a sentinel."""
    [ty] = [t for t in doc["types"] if t["k"] == "array" and t["sentinel"]]
    return ty


def drop_sentinel_value(doc):
    """The export of an exporter without `sentinel_value`."""
    del sentinel_array(doc)["sentinel_value"]


def sentinel_of_other_type(doc):
    """`sentinel_value` of an item type with the other signedness."""
    ty = sentinel_array(doc)
    value = ty["sentinel_value"]
    value["ty"] = add_type(doc, flip_sign(copy.deepcopy(doc["types"][value["ty"]])))


def sentinel_on_plain_array(doc):
    """The sentinel's value on an array type without a sentinel."""
    sentinel_array(doc)["sentinel"] = False


AGREE = "operands of two types are outside the subset"
RESULT = "result must have its operands' type"

# (function, edits, rejection message or None, a text of the accepted translation).
CASES = [
    ("cmpLt", [], None, "Zig.lt false p0 p1"),
    ("cmpLt", [other_sign(1)], "comparison " + AGREE, None),
    ("cmpLt", [result_u1("cmp_lt")], "comparison result must be `bool`", None),
    ("cmpLt", [order_bools], "a comparison of a type that Zig does not compare", None),
    ("cmpErr", [], None, 'p0 == "A"'),
    ("cmpErr", [retag("cmp_eq", "cmp_lt")], "a comparison of a type that Zig does not compare", None),
    ("vecLt", [], None, "Zig.lt true x0 x1"),
    ("vecLt", [other_lane_sign(1)], "comparison " + AGREE, None),
    ("vecLt", [vector_eq_bool], "comparison result must be `bool`, lane by lane", None),
    ("add", [], None, "Zig.add true p0 p1"),
    ("add", [other_sign(1)], "arithmetic " + AGREE, None),
    ("add", [result_sign("add_safe")], "arithmetic " + RESULT, None),
    # Sema's checks of the divisor (`!= 0`, `!= -1`) compare it first.
    ("divTrunc", [other_sign(1)], "comparison " + AGREE, None),
    ("divTrunc", [result_sign("div_trunc")], "division " + RESULT, None),
    ("divFloat", [], None, "Zig.Float.div"),
    ("minOf", [other_sign(1)], "@min/@max " + AGREE, None),
    ("bitAnd", [other_sign(1)], "bitwise op " + AGREE, None),
    ("bitAnd", [result_sign("bit_and")], "bitwise op " + RESULT, None),
    ("addOverflows", [], None, "Zig.addWithOverflow true p0 p1"),
    ("addOverflows", [other_sign(1)], "overflow op " + AGREE, None),
    ("mulAdd", [], None, "p0 p1 p2"),
    ("notBits", [result_sign("not")], "not " + RESULT, None),
    ("absInt", [], None, "Zig.absInt true p0"),
    ("absInt", [result_sign("abs")], "@abs of an integer must give the unsigned integer", None),
    ("negFloat", [], None, "Zig.Float.neg p0"),
    ("negFloat", [neg_int], "negation of an integer is outside the subset", None),
    ("vecSelect", [], None, "Zig.Vec.select p0 p1 p2"),
    ("vecSelect", [other_lane_sign(2)], "@select " + AGREE, None),
    # `trunc` keeps the signedness and narrows: `Zig.trunc` of a wider result zero-extends.
    ("truncTo", [], None, "Zig.trunc 8 p0"),
    ("truncTo", [result_sign("trunc")], "@truncate must give an integer of the operand's", None),
    ("truncTo", [widen_result], "@truncate must give an integer of the operand's", None),
    # `aggregate_init` of an array: its items, each of the item type.
    ("arrayItems", [], None, "#v[p0, p0]"),
    ("arrayItems", [other_sign(0)], "`aggregate_init` operands must have the item type", None),
    ("arrayItems", [drop_item], "`aggregate_init` has 1 operands for the 2 items", None),
    # Sema passes no sentinel item: the type's `sentinel_value` follows the items. Without it (an
    # older export) the value is unknown; one of another type than the item is malformed.
    ("sentinelItems", [], None, "#v[p0, p0, (7 : BitVec 32)]"),
    ("sentinelItems", [drop_sentinel_value], "`aggregate_init` of a sentinel-terminated array "
     "needs the sentinel's value", None),
    ("sentinelItems", [sentinel_of_other_type], "constant does not match type", None),
    ("sentinelItems", [sentinel_on_plain_array], "'sentinel_value' on a type other than an array "
     "with a sentinel", None),
]


def main():
    binary = Path(sys.argv[1] if len(sys.argv) > 1 else HERE.parents[2] / ".lake/build/bin/air2lean")
    checks = 0
    for version in VERSIONS:
        for name, edits, message, accepted in CASES:
            doc = json.loads((HERE / "operand-air" / version / f"operands.{name}.json").read_text())
            for edit in edits:
                edit(doc)
            case = (version, name, message or accepted)
            result, gen = translate(binary, name, doc)
            if message is None:
                assert result.returncode == 0 and accepted in gen, (case, result.stderr, gen)
            else:
                assert result.returncode == 1 and message in result.stderr, (case, result.stderr)
                assert gen == "sentinel\n", "a rejected input replaced the output"
            checks += 1
    print(f"operand CLI regression: {checks} checks passed")


if __name__ == "__main__":
    main()
