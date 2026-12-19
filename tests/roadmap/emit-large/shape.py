#!/usr/bin/env python3
"""The shape of a split translation (docs/generated-code.md §Split bodies).

    shape.py --whole GEN.lean FN require that FN is one definition (no part)
    shape.py --split GEN.lean FN require that FN has parts
    shape.py --prefix GEN.lean N require N `prefix` parts, each outside every `mutual` block, and
                                 every definition in a `mutual` block calling one
    shape.py --scaling GEN.lean  require that the `chain` bodies of scale1, scale2, scale4 (1, 2
                                 and 4 times the same steps) grow linearly: total lines and parts
                                 in proportion, the largest single definition bounded

A function's definitions are its own `def <fn> ` and every `def <fn>.part<...>` and
`def <fn>.prefix<...>`. `@fn` names the function that `fn` calls (emit_large.zig's `chain`
instance).
"""
import re
import sys


def defs(text):
    """Each top-level `def`: name -> number of lines (up to the next top-level line)."""
    out, name, n = {}, None, 0
    for line in text.split("\n"):
        if line and not line[0].isspace() and not line.startswith("|"):
            if name:
                out[name] = n
            m = re.match(r"def (\S+)", line)
            name, n = (m.group(1), 0) if m else (None, 0)
        n += 1
    if name:
        out[name] = n
    return out


def resolve(text, fn):
    """`fn`, or for `@fn` the function `fn`'s definition calls."""
    if not fn.startswith("@"):
        return fn
    own = re.search(rf"^def {re.escape(fn[1:])} .*?(?=^\S)", text + "\n.", re.S | re.M)
    m = own and re.search(r"Zig\.callM \((\S+)", own.group(0))
    if not m:
        raise SystemExit(f"error: {fn[1:]} calls no function")
    return m.group(1)


def shape(text, fn):
    name = resolve(text, fn)
    own = {k: v for k, v in defs(text).items()
           if k == name or k.startswith((name + ".part", name + ".prefix"))}
    if name not in own:
        raise SystemExit(f"error: no definition {name}")
    return {"name": name, "defs": len(own), "parts": len(own) - 1, "lines": sum(own.values()),
            "largest": max(own.values())}


def main(argv):
    if len(argv) == 2 and argv[0] == "--scaling":
        text = open(argv[1]).read()
        s = [shape(text, f"@scale{k}") for k in (1, 2, 4)]
        for x in s:
            print(x)
        ok = all(x["parts"] > 0 for x in s)
        for k, x in ((2, s[1]), (4, s[2])):
            ok &= 0.8 * k <= x["lines"] / s[0]["lines"] <= 1.2 * k
            ok &= 0.7 * k <= x["parts"] / s[0]["parts"] <= 1.3 * k
            ok &= x["largest"] <= 1.2 * s[0]["largest"]
        if not ok:
            raise SystemExit("error: the split translation does not grow linearly")
        print("scaling: linear")
        return 0
    if len(argv) == 3 and argv[0] == "--prefix":
        text = open(argv[1]).read()
        blocks = re.findall(r"^mutual\n(.*?)^end$", text, re.S | re.M)
        prefixes = [k for k in defs(text) if re.search(r"\.prefix\d+$", k)]
        inside = [k for k in prefixes if any(f"def {k} " in b for b in blocks)]
        members = [b2 for b in blocks for b2 in re.split(r"^(?=def )", b, flags=re.M)
                   if b2.startswith("def ")]
        bare = [m.split()[1] for m in members if not re.search(r"\.prefix\d+ ", m)]
        print({"prefixes": len(prefixes), "blocks": len(blocks), "members": len(members)})
        if len(prefixes) != int(argv[2]) or inside or bare or not blocks:
            raise SystemExit(f"error: prefix parts {prefixes}, in a block {inside}, "
                             f"block members without one {bare}")
        return 0
    if len(argv) == 3 and argv[0] in ("--whole", "--split"):
        x = shape(open(argv[1]).read(), argv[2])
        if (x["parts"] == 0) != (argv[0] == "--whole"):
            raise SystemExit(f"error: {argv[0][2:]} expected: {x}")
        print(x)
        return 0
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
