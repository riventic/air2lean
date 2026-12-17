"""Write the Zig source of one large enum of emit-large's enum family (check.sh, docs/generated-code.md
§Enums): the enum `E` and the functions that use each emitted helper over it: `tag`
(`@intFromEnum`: `toBits`), `of` (`@enumFromInt`: `ofInt?`, and `isNamed` for a non-exhaustive
enum), `name` (`@tagName`: `tagName`), `store`/`load` (its `Enc`) and, for an exhaustive enum,
`unpack` (a packed struct's field: its `Packed` instance). Usage: big_enum.py KIND OUT

KIND: `dense<N>` (exhaustive `enum(u8)`, tags 0..N-1, N <= 256), `sparse` (exhaustive `enum(u16)`
of 200 items, explicit unordered tags spread over the whole range), `signed` (exhaustive `enum(i8)`
of all 256 tags, declared in a shuffled order), `open<N>` (non-exhaustive `enum(u8)` of N named
tags), `openwide` (non-exhaustive `enum(u16)` of 300 named sparse tags). A non-exhaustive enum's
first two names are `none` and `some`."""
import sys


def shuffled(xs, seed):
    """A fixed permutation of `xs` (a linear congruential generator: the same on every host)."""
    xs, s = list(xs), seed
    for i in range(len(xs) - 1, 0, -1):
        s = (s * 1103515245 + 12345) % 2**31
        j = s % (i + 1)
        xs[i], xs[j] = xs[j], xs[i]
    return xs


def spread(n, bits, seed):
    """`n` distinct tags of `bits` bits, both ends included, in an unordered declaration order."""
    top = 2**bits - 1
    vals = sorted({0, top} | {(k * 40503 + seed) % (top + 1) for k in range(n * 2)})
    return shuffled([0, top] + [v for v in vals if v not in (0, top)][::2][:n - 2], seed)


def main():
    kind, out = sys.argv[1], sys.argv[2]
    if kind.startswith("dense"):
        n = int(kind[5:])
        assert 1 <= n <= 256, n
        tag_ty, tags, open_ = "u8", list(range(n)), False
    elif kind == "sparse":
        tag_ty, tags, open_ = "u16", spread(200, 16, 7), False
    elif kind == "signed":
        tag_ty, tags, open_ = "i8", shuffled(range(-128, 128), 11), False
    elif kind.startswith("open") and kind != "openwide":
        tag_ty, tags, open_ = "u8", list(range(int(kind[4:]))), True
    elif kind == "openwide":
        tag_ty, tags, open_ = "u16", spread(300, 16, 3), True
    else:
        sys.exit(f"big_enum.py: unknown kind {kind}")
    # A non-exhaustive enum's first two names are `none` and `some`: the emitted helpers live in
    # the enum's namespace, where these names are the enum's and not `Option`'s.
    names = [f"v{i}" for i in range(len(tags))]
    if open_:
        names[:2] = ["none", "some"]
    items = [f"{x} = {t}" for x, t in zip(names, tags)] + (["_"] if open_ else [])
    body = ",\n    ".join(items)
    bits = int(tag_ty[1:])
    src = f"""pub const E = enum({tag_ty}) {{
    {body},
}};

pub fn tag(e: E) {tag_ty} {{
    return @intFromEnum(e);
}}

pub fn of(x: {tag_ty}) E {{
    return @enumFromInt(x);
}}

pub fn name(e: E) [:0]const u8 {{
    return @tagName(e);
}}

pub fn store(p: *E, e: E) void {{
    p.* = e;
}}

pub fn load(p: *const E) E {{
    return p.*;
}}
"""
    if not open_:
        src += f"""
const P = packed struct(u{bits + 8}) {{ e: E, pad: u8 }};

pub fn unpack(x: u{bits + 8}) E {{
    const p: P = @bitCast(x);
    return p.e;
}}
"""
    names = ["tag", "of", "name", "store", "load"] + ([] if open_ else ["unpack"])
    src += "\ncomptime {\n" + "".join(f"    _ = &{f};\n" for f in names) + "}\n"
    with open(out, "w") as f:
        f.write(src)


if __name__ == "__main__":
    main()
