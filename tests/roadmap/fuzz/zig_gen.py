#!/usr/bin/env python3
"""Q01 seeded typed Zig program generator, reference evaluator and AST shrinker.

  zig_gen.py light [--seeds N] [--start S]   # generate + typecheck + evaluate; no tools
  zig_gen.py emit SEED OUT_DIR               # write fuzz_s<SEED>.zig, program.json, expected.json
  zig_gen.py lean-checks SEED GEN.lean OUT   # append #guard value checks to a translated file
  zig_gen.py control [OUT_DIR]               # the ext negative control: its seeded model bugs, or its case
  zig_gen.py shrink PROGRAM.json --command 'CMD {dir}' OUT_DIR
                                             # reduce a failing program (command exit != 0)

A program is a JSON-serializable AST. `typecheck` states the generator's invariants (scoping,
types, no shadowing, Zig's unused/never-mutated/unreachable-code rules, bounded loops, acyclic
calls); `evaluate` is the Python reference semantics (wrapping arithmetic, left-to-right
evaluation, LIFO defers, errdefer only on error return). Programs exercise pointer aliasing,
globals, defer/errdefer cleanup, tagged unions, casts and nested loops/switches. The `wide` profile
adds u16/u64/i64 arithmetic and a cast table, arrays (also aliased through element pointers),
slices with `for` loops, optionals with `orelse`/capturing `if`, and structs (value copies, field
pointers, pointer-taking helpers). `ext`, `lang` and `mem` add illegal behaviour, the other language
families and unions in memory, and `conc` adds threads. The `core` profile generates exactly the
original subset, so its seeds keep their meaning. The heavy differential (native Zig test, AIR
export, translation, Lean evaluation) is check.sh --heavy.
"""
import argparse
import copy
import json
import os
from pathlib import Path
import random
from typing import NamedTuple
import re
import shlex
import subprocess
import sys
import tempfile
import time

sys.path[:0] = [str(Path(__file__).resolve().parent), str(Path(__file__).resolve().parents[3] / "scripts")]
from shrink import get_path as _get, nodes as _nodes, with_path as _set  # noqa: E402
import softfloat  # noqa: E402
from start_memory import start_memory  # noqa: E402

INPUTS = [(0, 0), (1, 2), (4294967295, 7), (305419896, 2863311530)]
# The ext profile also reaches illegal behaviour, so it runs more inputs (zero and small divisors
# and shift counts, both signs of the reinterpreted parameters).
EXT_INPUTS = INPUTS + [(7, 0), (0, 5), (2147483648, 4294967295), (100, 3)]
CORE_SCALARS = ("u32", "i32", "u8")
SCALARS = CORE_SCALARS + ("u16", "u64", "i64")  # what the typechecker accepts; the core profile uses CORE_SCALARS
MAX_INT_BITS = 128
FLOATS = tuple(softfloat.FORMATS)
MAX_LOOP = 4
ARRAY_LEN = 4
FEATURES = ("alias", "global", "defer", "errdefer", "union", "cast", "nested_control")
WIDE_FEATURES = FEATURES + ("wide_int", "array", "slice", "optional", "struct")
# The ext profile: every integer width and signedness, operations with illegal behaviour (with and
# without guards), floats, allocation through a translated allocator and generic functions.
EXT_FEATURES = WIDE_FEATURES + ("int_width", "divmod", "shift", "checked", "conv", "bounds", "unwrap", "try",
                                "float", "alloc", "generic")
# The lang profile: ext plus the remaining language families the translator accepts (packed structs,
# vectors, tuples, enums, error sets, recursion, two-dimensional arrays, labelled control flow, bit
# operations, optional pointers, bare unions, @memcpy/@memset, function pointers, sentinel arrays, an
# ArenaAllocator, single-threaded atomics, multi-item switches and overflow builtins).
LANG_FEATURES = EXT_FEATURES + ("packed", "vector", "tuple", "enum", "errset", "recursion", "multidim", "labels",
                                "bitops", "optptr", "bare_union", "memcpy", "fnptr", "sentinel", "arena", "atomic",
                                "switch_items", "overflow")
# The mem profile: lang plus unions in memory (`MemGen`): tagged unions as locals, struct fields and
# array items, written whole and by field, through pointers to the union, its payload and its
# fields; `extern` and `packed` unions read and written through every member.
MEM_FEATURES = LANG_FEATURES + ("union_mem", "union_ptr", "extern_union", "packed_union")
# The conc profile: threads (`ConcGen`). Fork-join blocks whose tasks compute with the lang families and
# share state only in ways that make the block's result independent of the schedule.
CONC_FEATURES = ("spawn", "inline_task", "nested_spawn", "shared_global", "atomic_cell", "cas_loop", "mutex", "rwlock",
                 "semaphore", "spinlock", "lock_pair", "publish", "event", "claim", "own_slot", "threadlocal",
                 "alias", "global", "defer", "cast", "nested_control", "atomic")
PROFILES = {"core": FEATURES, "wide": WIDE_FEATURES, "ext": EXT_FEATURES, "lang": LANG_FEATURES, "mem": MEM_FEATURES,
            "conc": CONC_FEATURES}
EXT_PROFILES = ("ext", "lang", "mem", "conc")  # the profiles with illegal behaviour, their own types and a native harness
LANG_PROFILES = ("lang", "mem", "conc")  # the profiles with the lang families


def is_ext(program):
    return program.get("profile") in EXT_PROFILES


FIELD_TY = {"x": "u32", "y": "i32"}
# The types of a program's aggregates. core/wide use this fixed shape; an ext program draws its own
# (`program["types"]`), with the integer and float types it computes in.
DEFAULT_SHAPE = {"elem": "u32", "len": ARRAY_LEN, "fields": FIELD_TY, "opt": "u32", "ints": [], "floats": []}
FBA_BYTES = 64  # the fixed buffer of an ext program's allocator: small, so allocation failure is reached
DIV_OPS = ("/", "%", "divTrunc", "divFloor", "divExact", "rem", "mod")
SHIFT_OPS = ("<<", ">>", "shlExact", "shrExact")
FLOAT_UNARY = ("sqrt", "floor", "ceil", "trunc", "round", "abs", "neg")
GENERIC_FNS = {"gsel": 3, "gmix": 2, "gany": 1}  # name -> argument count (gsel's first is a bool)


def shape_of(program):
    return program.get("types", DEFAULT_SHAPE)


def is_int(ty):
    return isinstance(ty, str) and ty[:1] in ("u", "i") and ty[1:].isascii() and ty[1:].isdigit() and ty[1:2] != "0" \
        and 1 <= int(ty[1:]) <= MAX_INT_BITS


def bits(ty):
    return int(ty[1:])


def int_range(ty):
    return (-(1 << (bits(ty) - 1)), (1 << (bits(ty) - 1)) - 1) if ty[0] == "i" else (0, (1 << bits(ty)) - 1)


def fits(ty, v):
    lo, hi = int_range(ty)
    return lo <= v <= hi


def shift_type(ty):
    """`std.math.Log2Int(ty)`: the type of a shift count."""
    return f"u{(bits(ty) - 1).bit_length()}"


def byte_size(ty):
    """`@sizeOf` and `@alignOf` of an integer on x86_64-linux and aarch64-macos."""
    return max(1, 1 << ((bits(ty) + 7) // 8 - 1).bit_length())
# name -> (source type, target type, form); the legacy core casts come first.
CASTS = {"i2u": ("i32", "u32", "bitcast"), "widen8": ("u8", "u32", "widen"), "u2i": ("u32", "i32", "bitcast"),
         "trunc8": ("u32", "u8", "trunc"), "intcast8": ("u32", "u8", "intcast8"),
         "widen16": ("u16", "u32", "widen"), "trunc16": ("u32", "u16", "trunc"),
         "widen64": ("u32", "u64", "widen"), "trunc64": ("u64", "u32", "trunc"),
         "i2l": ("i32", "i64", "widen"), "l2i": ("i64", "i32", "trunc"),
         "u2l": ("u64", "i64", "bitcast"), "l2u": ("i64", "u64", "bitcast"),
         "w8to16": ("u8", "u16", "widen"), "intcast16": ("u32", "u16", "intcast16")}
WIDE_LITS = {"u16": [0, 1, 255, 256, 32768, 65535],
             "u64": [0, 1, 4294967296, 81985529216486895, 18446744073709551615],
             "i64": [0, 1, -1, 4294967296, 9223372036854775807, -9223372036854775808]}


class TypeError_(Exception):
    pass


# --- values ------------------------------------------------------------------------------

def wrap(ty, v):
    v &= (1 << bits(ty)) - 1
    if ty[0] == "i" and v >= 1 << (bits(ty) - 1):
        v -= 1 << bits(ty)
    return v


# --- generator ---------------------------------------------------------------------------

class Gen:
    def __init__(self, seed, profile="core"):
        self.rng = random.Random(seed)
        self.seed = seed
        self.profile = profile
        self.ext = profile in EXT_PROFILES
        self.lang = profile in LANG_PROFILES
        self.wide = profile != "core"
        self.scalars = SCALARS if self.wide else CORE_SCALARS
        self.shape = DEFAULT_SHAPE
        self.floats = ()
        self.in_defer = False
        if self.ext:
            self.shape = self.draw_shape()
            self.scalars += tuple(t for t in self.shape["ints"] if t not in self.scalars)
            self.floats = tuple(self.shape["floats"])
        self.elem, self.alen, self.fields, self.opt = (self.shape[k] for k in ("elem", "len", "fields", "opt"))
        self.counter = 0
        self.funcs = []
        self.globals = []

    def fresh(self, prefix):
        self.counter += 1
        return f"{prefix}{self.counter}"

    # --- ext profile: the program's own types --------------------------------------------
    EDGE_WIDTHS = (1, 2, 3, 7, 8, 9, 15, 16, 17, 24, 31, 32, 33, 48, 63, 64, 65, 127, 128)

    def int_type(self):
        """Any integer type: half the draws are widths at a byte, word or power-of-two edge."""
        rng = self.rng
        width = rng.choice(self.EDGE_WIDTHS) if rng.random() < 0.5 else rng.randint(1, MAX_INT_BITS)
        return f"{rng.choice('ui')}{width}"

    def draw_shape(self):
        rng = self.rng
        ints = []
        while len(ints) < 3:
            ty = self.int_type()
            if ty not in ints and ty not in SCALARS:
                ints.append(ty)
        return {"ints": ints, "floats": sorted(rng.sample(FLOATS, rng.randint(1, 2))),
                "elem": rng.choice(ints + ["u32"]), "len": rng.randint(1, 6),
                "fields": {"x": rng.choice(ints + ["u32"]), "y": rng.choice(ints + ["i32"])},
                "opt": rng.choice(ints + ["u32"])}

    def int_lit(self, ty):
        lo, hi = int_range(ty)
        pool = {lo, hi, 0, 1, 2, 3, 7, hi // 2, hi - 1, lo + 1, -1, self.rng.randint(lo, hi)}
        return ["lit", ty, self.rng.choice(sorted(v for v in pool if lo <= v <= hi))]

    def float_lit(self, fmt):
        rng = self.rng
        e, f = softfloat.FORMATS[fmt]
        top = softfloat.width(fmt) - 1
        named = [softfloat.from_int(fmt, v) for v in (0, 1, -1, 2, 3, 10, 255, -128, 65535)]
        named += [softfloat.zero(fmt, 1), softfloat.inf(fmt), softfloat.inf(fmt, 1), 1, softfloat.inf(fmt) - 1,
                  1 << f, softfloat.power_of_two(fmt, -1), softfloat.power_of_two(fmt, f + 1) + 1]
        pick = rng.random()
        if pick < 0.6:
            return ["lit", fmt, rng.choice(named)]
        # A finite value: any sign and fraction, an exponent near 1 or anywhere.
        bias = (1 << (e - 1)) - 1
        exp = bias + rng.randint(-4, 8) if pick < 0.85 else rng.randint(0, (1 << e) - 2)
        return ["lit", fmt, (rng.getrandbits(1) << top) | (exp << f) | rng.getrandbits(f)]

    def global_decl(self, k):
        rng = self.rng
        ty = rng.choice(["u32", "i32"])
        return {"name": f"g{k}", "ty": ty, "init": rng.choice([0, 1, 5, 1000, 70000])
                if ty == "u32" else rng.choice([0, -1, 3, -70000])}

    def extra_scope(self):
        """Scope kinds of a profile's own statements (the lang profile's)."""
        return {}

    def lang_kinds(self, depth):
        return []

    def program(self):
        rng = self.rng
        for k in range(rng.randint(0, 2)):
            self.globals.append(self.global_decl(k))
        for k in range(rng.randint(0, 2)):
            err = rng.random() < (0.7 if self.ext else 0.5)  # ext: `try` needs two error functions
            params = [[f"p{j}", rng.choice(["u32", "i32"])] for j in range(rng.randint(0, 2))]
            self.funcs.append(self.function(f"f{k}", params, err))
        self.funcs.append(self.function("work", [["p0", "u32"], ["p1", "u32"]], False))
        program = {"seed": self.seed, "globals": self.globals, "funcs": self.funcs}
        if self.wide:
            program["profile"] = self.profile
        if self.ext:
            program["types"] = self.shape
        return program

    def function(self, name, params, err):
        self.scope = {"vals": {n: ty for n, ty in params}, "muts": {}, "ptrs": {}, "unions": [],
                      "arrays": [], "slices": {}, "opts": [], "structs": [], **self.extra_scope()}
        for g in self.globals:
            self.scope["muts"][g["name"]] = g["ty"]
        self.err = err
        # ext: an error is an outcome of its own (`catch unreachable`, `try`), so half the error
        # functions start with a conditional failure over their parameters.
        guard = [["if", self.expr("bool", 1), [["fail"]], []]] if self.ext and err and self.rng.random() < 0.5 else []
        # The final return sits in the body's scope, so it may read the body's locals.
        body = guard + self.block(depth=0, loop=False, allow_exit=False, keep_scope=True)
        return {"name": name, "params": params, "err": err, "body": body,
                "ret": self.expr("u32", 2)}

    # Scope helpers. Names are unique per program, so a flat visible set per block suffices.
    def visible(self, ty):
        names = [n for n, t in self.scope["vals"].items() if t == ty]
        names += [n for n, t in self.scope["muts"].items() if t == ty]
        return names

    def block(self, depth, loop, allow_exit, in_defer=False, keep_scope=False):
        saved = None if keep_scope else copy.deepcopy(self.scope)
        stmts = [self.stmt(depth, loop, in_defer) for _ in range(self.rng.randint(1, 3 if depth else 5))]
        if allow_exit and not in_defer and self.rng.random() < 0.35:
            choices = [["return", self.expr("u32", 2)]]
            if loop:
                choices.append(["break"])
            if self.err:
                # ext: an error is an outcome of its own (`catch unreachable`, `try`), so it is likelier.
                choices += [["fail"]] * (3 if self.ext else 1)
            stmts.append(self.rng.choice(choices))
        if saved is not None:
            self.scope = saved
        return stmts

    def stmt(self, depth, loop, in_defer):
        rng = self.rng
        kinds = ["let", "set", "store", "helper"]
        if not in_defer:
            kinds += ["let", "ptr", "let_union", "set_union"]
            if self.wide:
                kinds += ["let_array", "arr_set", "ptr_elem", "let_slice", "let_slice", "sstore", "let_opt",
                          "set_opt", "let_struct", "set_field", "copy_struct", "ptr_field", "bump_struct"]
            if self.ext:
                kinds += ["let", "let", "unreach_if"]
            if depth < 3:
                kinds += ["if", "while", "switch", "switch_union", "defer"]
                if self.wide:
                    kinds += ["for_slice", "for_slice", "if_opt"]
                if self.ext:
                    kinds += ["with_alloc", "with_alloc", "with_create"]
                if self.err:
                    kinds.append("errdefer")
            kinds += self.lang_kinds(depth)
        elif depth < 2:
            kinds.append("if")
        for _ in range(20):
            kind = rng.choice(kinds)
            built = getattr(self, "s_" + kind)(depth, loop, in_defer)
            if built is not None:
                return built
        expr = self.expr("u32", 2)
        name = self.fresh("x")
        self.scope["muts"][name] = "u32"
        return ["let", name, "u32", expr]

    def s_let(self, depth, loop, in_defer):
        ty = self.rng.choice(self.scalars + ("bool",) + self.floats)
        name = self.fresh("x")
        expr = self.expr(ty, 2)
        self.scope["muts"][name] = ty
        return ["let", name, ty, expr]

    def s_set(self, depth, loop, in_defer):
        names = [n for n, t in self.scope["muts"].items() if t in self.scalars or t in self.floats]
        if not names:
            return None
        name = self.rng.choice(names)
        ty = self.scope["muts"][name]
        if ty in FLOATS:
            return ["set", name, "=", self.expr(ty, 2)]
        return ["set", name, self.rng.choice(["=", "+%=", "^="] if ty[0] != "i" else ["=", "+%="]),
                self.expr(ty, 2)]

    # --- ext profile: statements ---------------------------------------------------------
    def s_unreach_if(self, depth, loop, in_defer):
        return ["unreach_if", ["cmp", "==", self.expr("u32", 1), self.expr("u32", 1)]]

    def s_with_alloc(self, depth, loop, in_defer):
        """A heap slice of the program's element type, visible in the body; `mode` says how it is freed."""
        rng = self.rng
        name, count = self.fresh("hp"), rng.randint(1, 5)
        built = ["with_alloc", name, count, self.expr(self.elem, 1), rng.choice(["defer", "end", "leak"]),
                 rng.choice([0, 1, 77, 4294967295])]
        self.scope["slices"][name] = count
        built.append(self.block(depth + 1, loop, False))
        del self.scope["slices"][name]
        return built

    def s_with_create(self, depth, loop, in_defer):
        rng = self.rng
        name, ty = self.fresh("hq"), rng.choice(self.scalars)
        built = ["with_create", name, ty, self.expr(ty, 1), rng.choice(["defer", "end", "leak"]),
                 rng.choice([0, 1, 77, 4294967295])]
        self.scope["ptrs"][name] = ty
        built.append(self.block(depth + 1, loop, False))
        del self.scope["ptrs"][name]
        return built

    def s_store(self, depth, loop, in_defer):
        if not self.scope["ptrs"]:
            return None
        name = self.rng.choice(sorted(self.scope["ptrs"]))
        ty = self.scope["ptrs"][name]
        return ["store", name, self.rng.choice(["=", "+%="]), self.expr(ty, 2)]

    def pointer_arg(self):
        ptrs = [n for n, t in self.scope["ptrs"].items() if t == "u32"]
        targets = [n for n, t in self.scope["muts"].items() if t == "u32"]
        options = [["pvar", n] for n in ptrs] + [["addr", n] for n in targets]
        return self.rng.choice(options) if options else None

    def s_helper(self, depth, loop, in_defer):
        a = self.pointer_arg()
        if a is None:
            return None
        if self.rng.random() < 0.5:
            return ["helper", "bump", [a, self.expr("u32", 1)]]
        b = a if self.rng.random() < 0.4 else self.pointer_arg()  # aliasing swap(&x, &x)
        return ["helper", "swap", [a, b]]

    def s_ptr(self, depth, loop, in_defer):
        names = [n for n, t in self.scope["muts"].items() if t in ("u32", "i32") or (self.ext and is_int(t))]
        if not names:
            return None
        target = self.rng.choice(names)
        name = self.fresh("q")
        self.scope["ptrs"][name] = self.scope["muts"][target]
        return ["ptr", name, target]

    def s_let_union(self, depth, loop, in_defer):
        name = self.fresh("un")
        tag = self.rng.choice("ab")
        self.scope["unions"].append(name)
        return ["let_union", name, tag, self.expr("u32" if tag == "a" else "i32", 2)]

    def s_set_union(self, depth, loop, in_defer):
        if not self.scope["unions"]:
            return None
        tag = self.rng.choice("ab")
        return ["set_union", self.rng.choice(self.scope["unions"]), tag,
                self.expr("u32" if tag == "a" else "i32", 2)]

    # --- wide profile: arrays, slices, optionals, structs --------------------------------
    def index(self):
        """A side-effect-free index: a literal or locals (never globals, which a call may change)."""
        local = [n for n in self.visible("u32") if n not in {g["name"] for g in self.globals}]
        pick = self.rng.random()
        if not local or pick < 0.3:
            return ["lit", "u32", self.rng.choice([0, 1, 2, 3, 5, 4294967295])]
        if pick < 0.7:
            return ["var", self.rng.choice(local)]
        return ["bin", self.rng.choice(["+%", "^"]), ["var", self.rng.choice(local)],
                ["lit", "u32", self.rng.choice([1, 2, 3])]]

    def s_let_array(self, depth, loop, in_defer):
        name = self.fresh("ar")
        elems = [self.expr(self.elem, 1) for _ in range(self.alen)]
        self.scope["arrays"].append(name)
        return ["let_array", name, elems]

    def s_arr_set(self, depth, loop, in_defer):
        if not self.scope["arrays"]:
            return None
        name = self.rng.choice(self.scope["arrays"])
        return ["arr_set", name, self.index(), self.rng.choice(["=", "+%="]), self.expr(self.elem, 2)]

    def s_ptr_elem(self, depth, loop, in_defer):
        if not self.scope["arrays"]:
            return None
        name = self.fresh("q")
        self.scope["ptrs"][name] = self.elem
        return ["ptr_elem", name, self.rng.choice(self.scope["arrays"]), self.index()]

    def s_let_slice(self, depth, loop, in_defer):
        if not self.scope["arrays"]:
            return None
        lo = self.rng.randint(0, self.alen - 1)
        hi = self.rng.randint(lo, self.alen)
        name = self.fresh("sl")
        self.scope["slices"][name] = hi - lo
        return ["let_slice", name, self.rng.choice(self.scope["arrays"]), lo, hi]

    def s_for_slice(self, depth, loop, in_defer):
        if not self.scope["slices"]:
            return None
        cap = self.fresh("e")
        self.scope["vals"][cap] = self.elem
        body = self.block(depth + 1, True, True)
        del self.scope["vals"][cap]
        return ["for_slice", self.rng.choice(sorted(self.scope["slices"])), cap, body]

    def s_sstore(self, depth, loop, in_defer):
        names = sorted(n for n, length in self.scope["slices"].items() if length)
        if not names:
            return None
        return ["sstore", self.rng.choice(names), self.index(), self.rng.choice(["=", "+%="]),
                self.expr(self.elem, 2)]

    def s_let_opt(self, depth, loop, in_defer):
        name = self.fresh("op")
        built = ["let_opt", name, self.expr("bool", 2), self.expr(self.opt, 2)]
        self.scope["opts"].append(name)
        return built

    def s_set_opt(self, depth, loop, in_defer):
        if not self.scope["opts"]:
            return None
        return ["set_opt", self.rng.choice(self.scope["opts"]), self.expr("bool", 2), self.expr(self.opt, 2)]

    def s_if_opt(self, depth, loop, in_defer):
        if not self.scope["opts"]:
            return None
        name, cap = self.rng.choice(self.scope["opts"]), self.fresh("o")
        self.scope["vals"][cap] = self.opt
        then = self.block(depth + 1, loop, not in_defer, in_defer)
        del self.scope["vals"][cap]
        other = self.block(depth + 1, loop, False, in_defer) if self.rng.random() < 0.6 else []
        return ["if_opt", name, cap, then, other]

    def s_let_struct(self, depth, loop, in_defer):
        name = self.fresh("st")
        built = ["let_struct", name, self.expr(self.fields["x"], 2), self.expr(self.fields["y"], 2)]
        self.scope["structs"].append(name)
        return built

    def s_set_field(self, depth, loop, in_defer):
        if not self.scope["structs"]:
            return None
        field = self.rng.choice("xy")
        return ["set_field", self.rng.choice(self.scope["structs"]), field, self.rng.choice(["=", "+%="]),
                self.expr(self.fields[field], 2)]

    def s_copy_struct(self, depth, loop, in_defer):
        if not self.scope["structs"]:
            return None
        name = self.fresh("st")
        source = self.rng.choice(self.scope["structs"])
        self.scope["structs"].append(name)
        return ["copy_struct", name, source]

    def s_ptr_field(self, depth, loop, in_defer):
        if not self.scope["structs"]:
            return None
        field, name = self.rng.choice("xy"), self.fresh("q")
        self.scope["ptrs"][name] = self.fields[field]
        return ["ptr_field", name, self.rng.choice(self.scope["structs"]), field]

    def s_bump_struct(self, depth, loop, in_defer):
        if not self.scope["structs"]:
            return None
        return ["bump_struct", self.rng.choice(self.scope["structs"]), self.expr("u32", 1)]

    def s_if(self, depth, loop, in_defer):
        cond = self.expr("bool", 2)
        then = self.block(depth + 1, loop, not in_defer, in_defer)
        other = self.block(depth + 1, loop, False, in_defer) if self.rng.random() < 0.6 else []
        return ["if", cond, then, other]

    def s_while(self, depth, loop, in_defer):
        name = self.fresh("lp")
        self.scope["vals"][name] = "u32"
        body = self.block(depth + 1, True, True)
        del self.scope["vals"][name]
        return ["while", name, self.rng.randint(0, MAX_LOOP), body]

    def s_switch(self, depth, loop, in_defer):
        keys = sorted(self.rng.sample(range(4), self.rng.randint(1, 3)))
        arms = [[k, self.block(depth + 1, loop, True)] for k in keys]
        return ["switch", ["mod", self.expr("u32", 1), 4], arms, self.block(depth + 1, loop, False)]

    def s_switch_union(self, depth, loop, in_defer):
        if not self.scope["unions"]:
            return None
        arms = {}
        for tag, ty in (("a", "u32"), ("b", "i32")):
            cap = self.fresh("c")
            self.scope["vals"][cap] = ty
            arms[tag] = [cap, self.block(depth + 1, loop, tag == "a")]
            del self.scope["vals"][cap]
        return ["switch_union", self.rng.choice(self.scope["unions"]), arms]

    def s_defer(self, depth, loop, in_defer, tag="defer"):
        outer, self.in_defer = self.in_defer, True  # no `try` inside a defer
        body = self.block(depth + 1, False, False, in_defer=True)
        self.in_defer = outer
        return [tag, body]

    def s_errdefer(self, depth, loop, in_defer):
        return self.s_defer(depth, loop, in_defer, "errdefer")

    def callable(self, err):
        out = []
        for f in self.funcs:
            if f["err"] == err:
                out.append(f)
        return out

    # --- ext profile: expressions --------------------------------------------------------
    def float_expr(self, fmt, depth):
        rng = self.rng
        options = ["lit"] + ["var", "var"] * bool(self.visible(fmt))
        if depth > 0 and rng.random() >= 0.3:
            options += ["fbin", "fbin", "fun", "i2f"] + ["fconv"] * (len(self.floats) > 1)
        kind = rng.choice(options)
        if kind == "lit":
            return self.float_lit(fmt)
        if kind == "var":
            return ["var", rng.choice(self.visible(fmt))]
        if kind == "fbin":
            return ["fbin", rng.choice("+-*/"), self.float_expr(fmt, depth - 1), self.float_expr(fmt, depth - 1)]
        if kind == "fun":
            return ["fun", rng.choice(FLOAT_UNARY), self.float_expr(fmt, depth - 1)]
        if kind == "i2f":
            source = rng.choice(self.scalars)
            return ["i2f", source, fmt, self.expr(source, depth - 1)]
        source = rng.choice([f for f in self.floats if f != fmt])
        return ["fconv", source, fmt, self.float_expr(source, depth - 1)]

    def conv_forms(self, source, target):
        """The casts from one integer type to another: implicit widening, `@truncate`, `@bitCast`, `@intCast`."""
        forms = ["intcast"]
        lo, hi = int_range(source)
        if fits(target, lo) and fits(target, hi):
            forms += ["widen", "widen"]
        if source[0] == target[0] and bits(target) <= bits(source):
            forms.append("trunc")
        if bits(source) == bits(target):
            forms.append("bitcast")
        return forms

    def ext_expr(self, ty, depth):
        """An ext-only integer expression of type `ty`, or None when no form applies."""
        rng = self.rng
        kinds = []
        if ty == self.elem and self.scope["arrays"]:
            kinds.append("uindex")
        if ty == self.elem and any(self.scope["slices"].values()):
            kinds.append("usindex")
        if ty == self.opt and self.scope["opts"]:
            kinds.append("unwrap")
        if depth > 0:
            kinds += ["div", "div", "shift", "shift", "arith", "conv", "conv", "generic", "generic", "f2i"]
            if ty[0] == "i":
                kinds.append("neg")
            if ty[0] == "u" and any(softfloat.width(f) == bits(ty) for f in self.floats):
                kinds += ["fbits", "fbits"]
            if ty == "u32" and self.callable(True):
                kinds += ["cunreach"] * 3
                if self.err and not self.in_defer:
                    kinds += ["try"] * 6
        if not kinds:
            return None
        kind = rng.choice(kinds)
        sub = depth - 1
        if kind == "uindex":
            return ["uindex", rng.choice(self.scope["arrays"]), self.index()]
        if kind == "usindex":
            return ["usindex", rng.choice(sorted(n for n, length in self.scope["slices"].items() if length)),
                    self.index()]
        if kind == "unwrap":
            return ["unwrap", rng.choice(self.scope["opts"])]
        if kind == "div":
            op = rng.choice(DIV_OPS if ty[0] == "u" else DIV_OPS[2:])
            return ["div", op, ty, self.expr(ty, sub), self.expr(ty, sub), rng.random() < 0.6]
        if kind == "shift":
            op = rng.choice(SHIFT_OPS)
            count = self.expr("u32", sub) if rng.random() < 0.5 else ["lit", "u32", rng.randint(0, bits(ty) + 1)]
            return ["shift", op, ty, self.expr(ty, sub), count, op == "shrExact" or rng.random() < 0.6]
        if kind == "arith":
            # One small operand keeps overflow possible but not certain.
            small = self.int_lit(ty) if rng.random() < 0.5 else self.expr(ty, sub)
            return ["arith", rng.choice("+-*"), ty, self.expr(ty, sub), small]
        if kind == "neg":
            return ["neg", ty, self.expr(ty, sub)]
        if kind == "conv":
            source = rng.choice([t for t in self.scalars if t != ty])
            return ["conv", rng.choice(self.conv_forms(source, ty)), source, ty, self.expr(source, sub)]
        if kind == "generic":
            name = rng.choice(["gsel", "gmix", "gany", "gpair", "grep", "gscale"])
            if name == "gsel":
                return ["gcall", name, ty, [self.expr("bool", sub), self.expr(ty, sub), self.expr(ty, sub)]]
            if name in GENERIC_FNS:
                return ["gcall", name, ty, [self.expr(ty, sub) for _ in range(GENERIC_FNS[name])]]
            if name == "gpair":
                return ["gpair", ty, rng.choice(["sum", "second"]), self.expr(ty, sub), self.expr(ty, sub)]
            if name == "grep":
                return ["grep", ty, rng.randint(0, 3), self.expr(ty, sub)]
            return ["gscale", ty, rng.randint(0, min(5, int_range(ty)[1])), self.expr(ty, sub)]
        # A float is observed only through these two, so its expression gets depth of its own:
        # at the integer expression's remaining depth it would nearly always be a literal.
        if kind == "f2i":
            fmt = rng.choice(self.floats)
            return ["f2i", fmt, ty, self.float_expr(fmt, max(sub, 2)), rng.random() < 0.6]
        if kind == "fbits":
            fmt = rng.choice([f for f in self.floats if softfloat.width(f) == bits(ty)])
            return ["fbits", fmt, self.float_expr(fmt, max(sub, 2))]
        f = rng.choice(self.callable(True))
        return [kind, f["name"], [self.expr(t, sub) for _, t in f["params"]]]

    def expr(self, ty, depth):
        rng = self.rng
        if self.ext:
            if ty in FLOATS:
                return self.float_expr(ty, depth)
            if self.lang and rng.random() < 0.3:
                built = self.lang_expr(ty, depth)
                if built is not None:
                    return built
            if ty != "bool" and rng.random() < 0.4:
                built = self.ext_expr(ty, depth)
                if built is not None:
                    return built
        leaf = depth <= 0 or rng.random() < 0.3
        options = ["lit"]
        if self.visible(ty):
            options += ["var", "var"]
        if (ty in ("u32", "i32") or self.ext) and any(t == ty for t in self.scope["ptrs"].values()):
            options.append("deref")
        if self.wide and ty == self.elem:
            if self.scope["arrays"]:
                options.append("index")
            if any(length for length in self.scope["slices"].values()):
                options.append("sindex")
        if self.wide and ty == self.opt and self.scope["opts"]:
            options.append("orelse")
        if self.wide and ty in self.fields.values() and self.scope["structs"]:
            options.append("field")
        if not leaf:
            if ty == "bool":
                options += ["cmp", "cmp", "not", "logic"]
            else:
                options += ["bin", "bin"] + ["cast"] * (not self.ext or any(c[1] == ty for c in CASTS.values()))
                if ty == "u32":
                    options += ["shr", "mod"]
                    if self.callable(False):
                        options.append("call")
                    if self.callable(True):
                        options.append("catch")
        kind = rng.choice(options)
        if kind == "lit":
            if ty == "bool":
                return ["lit", "bool", rng.random() < 0.5]
            if ty == "i32":
                return ["lit", ty, rng.choice([0, 1, -1, 7, -2147483648, 2147483647, 1234])]
            if ty == "u8":
                return ["lit", ty, rng.choice([0, 1, 127, 128, 255])]
            if ty in WIDE_LITS:
                return ["lit", ty, rng.choice(WIDE_LITS[ty])]
            if ty != "u32":
                return self.int_lit(ty)
            return ["lit", ty, rng.choice([0, 1, 2, 3, 255, 65536, 4294967295, 2654435761])]
        if kind == "var":
            return ["var", rng.choice(self.visible(ty))]
        if kind == "deref":
            return ["deref", rng.choice([n for n, t in self.scope["ptrs"].items() if t == ty])]
        if kind == "index":
            return ["index", rng.choice(self.scope["arrays"]), self.index()]
        if kind == "sindex":
            return ["sindex", rng.choice(sorted(n for n, length in self.scope["slices"].items() if length)),
                    self.index()]
        if kind == "orelse":
            return ["orelse", rng.choice(self.scope["opts"]), self.expr(self.opt, depth - 1)]
        if kind == "field":
            field = rng.choice([f for f, t in self.fields.items() if t == ty])
            return ["field", rng.choice(self.scope["structs"]), field]
        if kind == "cmp":
            sub = rng.choice(self.scalars + self.floats)
            return ["cmp", rng.choice(["<", "==", "!=", ">="]), self.expr(sub, depth - 1), self.expr(sub, depth - 1)]
        if kind == "not":
            return ["not", self.expr("bool", depth - 1)]
        if kind == "logic":
            return ["bin", rng.choice(["and", "or"]), self.expr("bool", depth - 1), self.expr("bool", depth - 1)]
        if kind == "bin":
            ops = ["+%", "-%", "*%"] + (["^", "&", "|"] if ty[0] != "i" else [])
            return ["bin", rng.choice(ops), self.expr(ty, depth - 1), self.expr(ty, depth - 1)]
        if kind == "shr":
            return ["shr", self.expr("u32", depth - 1), rng.randint(0, 31)]
        if kind == "mod":
            return ["mod", self.expr("u32", depth - 1), rng.randint(1, 9)]
        if kind == "cast" and self.wide:
            name = rng.choice([c for c, (_, target, _) in CASTS.items() if target == ty])
            return ["cast", name, self.expr(CASTS[name][0], depth - 1)]
        if kind == "cast":
            if ty == "u32":
                return rng.choice([["cast", "i2u", self.expr("i32", depth - 1)],
                                   ["cast", "widen8", self.expr("u8", depth - 1)]])
            if ty == "i32":
                return ["cast", "u2i", self.expr("u32", depth - 1)]
            return ["cast", rng.choice(["trunc8", "intcast8"]), self.expr("u32", depth - 1)]
        f = rng.choice(self.callable(kind == "catch"))
        args = [self.expr(t, depth - 1) for _, t in f["params"]]
        if kind == "call":
            return ["call", f["name"], args]
        return ["catch", f["name"], args, self.expr("u32", depth - 1)]


def generate(seed, profile="core"):
    return profile_classes(profile).gen(seed, profile).program()


# --- typechecker (the generator's invariants) --------------------------------------------

CORE_CASTS = ("i2u", "widen8", "u2i", "trunc8", "intcast8")
WIDE_STMT_TAGS = {"let_array", "arr_set", "ptr_elem", "let_slice", "for_slice", "sstore", "let_opt", "set_opt",
                  "if_opt", "let_struct", "set_field", "copy_struct", "ptr_field", "bump_struct"}


def _exits(stmt):
    tag = stmt[0]
    if tag in EXIT:
        return True
    if tag == "if":
        return bool(stmt[2]) and bool(stmt[3]) and _block_exits(stmt[2]) and _block_exits(stmt[3])
    if tag == "switch":
        return all(_block_exits(b) for _, b in stmt[2]) and _block_exits(stmt[3])
    if tag == "switch_union":
        return all(_block_exits(arm[1]) for arm in stmt[2].values())
    if tag == "if_opt":
        return bool(stmt[3]) and bool(stmt[4]) and _block_exits(stmt[3]) and _block_exits(stmt[4])
    if tag in ("with_alloc", "with_create"):
        return _block_exits(stmt[6])
    if tag in LANG_STMT_TAGS:
        return lang_exits(stmt)
    return False


def _block_exits(block):
    return any(_exits(s) for s in block)


RESERVED = {"U", "P", "FuzzError", "std", "bump", "bumpP", "swap", "entry", "r", "a", "b", "t", "p", "d",
            "fuzz_buf", "fuzz_fba", "fuzz_base", "gsel", "gmix", "gany", "grep", "gscale", "GPair", "T",
            # the lang profile's declarations (`LangRenderer.lang_source`, `REC_SOURCE`)
            "K", "V", "Tu", "M", "E", "B", "rec", "even", "odd", "rdown",
            # the mem profile's (`MemRenderer.lang_source`)
            "MU", "MS", "XU", "PU",
            # the conc profile's (`ConcRenderer`; its other names contain an underscore)
            "io", "fuzz_tl"}
PURE_TAGS = {"lit", "var", "bin", "shr", "mod", "cast"}
EXT_STMT_TAGS = {"unreach_if", "with_alloc", "with_create"}
EXT_EXPR_TAGS = {"div", "shift", "arith", "neg", "conv", "uindex", "usindex", "unwrap", "cunreach", "try", "gcall",
                 "gpair", "grep", "gscale", "fbin", "fun", "i2f", "fconv", "f2i", "fbits"}
FREE_MODES = ("defer", "end", "leak")
# lang profile. Exits (`continue`, labelled `break`/`continue`, `fail2` = `return error.Other`) are
# statements of their own; `@V` and `@E` are the static types of vector and enum expressions.
LANG_EXIT_TAGS = {"continue", "break_to", "continue_to", "break_blk", "fail2"}
EXIT = {"return", "fail", "break"} | LANG_EXIT_TAGS
LANG_COMPOUND = ("switch_enum", "switch2", "for_mat", "lblock", "if_optp", "with_arena", "sw_u")
# mem profile (`MemGen`): a union place is `["uv", u]` (a `MU` local), `["us", s]` (`s.u` of an `MS`),
# `["ua", a, i]` (`a[i]` of a `[2]MU`) or `["up", q]` (`q.*` of a `*MU`).
MEM_STMT_TAGS = {"let_mu", "let_ms", "let_mua", "set_u", "fset_u", "ptr_u", "fptr_u", "swp_u", "set_msk",
                 "let_xu", "set_xu", "xptr", "let_pu", "set_pu", "sw_u"}
MEM_EXPR_TAGS = {"ufield", "uis", "msk", "xread", "pread"}
MEM_SHAPE_KEYS = ("mu", "pu")
# `const XU = extern union { w: u32, h: [2]u16, b: [4]u8 };`: member -> (item type, items).
XU_MEMBERS = {"w": ("u32", 1), "h": ("u16", 2), "b": ("u8", 4)}
# conc profile (`ConcGen` gives the forms and why no result depends on the schedule).
CONC_LOCALS = {"c_obs", "c_sub", "c_wait"}  # each declares a local: `[tag, name, type, cell, ...]`
CONC_STMT_TAGS = {"par", "c_rmw", "c_cas", "c_lock", "g_set", "g_pair", "c_pub", "c_claim", "c_ptr", "tl_set"} | CONC_LOCALS
# A shared cell's update group -> its `@atomicRmw` operations; any two of a group commute.
RMW_GROUPS = {"add": ("Add", "Sub"), "and": ("And",), "or": ("Or",), "xor": ("Xor",), "max": ("Max",), "min": ("Min",)}
LOCK_KINDS = ("mutex", "rw", "sem", "spin")
TL_INIT = 7  # `threadlocal var fuzz_tl: u32 = 7;`
NATIVE_REPEATS = 20  # native runs of an input of a conc program, each with the OS scheduler's interleaving
MODEL_SCHEDULES = 24  # schedules the model runs an input of a conc program under
HARNESS_TIMEOUT = 120  # seconds a native harness may take; a deadlocked one is a failure
LANG_STMT_TAGS = {"let_packed", "set_pfield", "ptr_pfield", "set_pbits", "let_vec", "set_vec", "set_lane",
                  "let_tuple", "set_titem", "ptr_titem", "let_enum", "set_enum", "let_eu", "let_mat", "mat_set",
                  "ptr_row", "row_set", "let_optp", "let_bunion", "set_bunion", "memcpy", "memset", "let_sarr",
                  "sarr_set", "atomic_rmw", "atomic_store", "cmpxchg"} | set(LANG_COMPOUND) | LANG_EXIT_TAGS \
    | MEM_STMT_TAGS | CONC_STMT_TAGS
VEC_TAGS = {"vvar", "vsplat", "vbin"}
ENUM_TAGS = {"evar", "elit", "efrom"}
LANG_EXPR_TAGS = {"pfield", "pbits", "vreduce", "vlane", "vall", "titem", "ovf", "eint", "catch_sw", "eu_val",
                  "rcall", "reven", "rdown", "mindex", "rindex", "lblk", "bitop", "sat", "minmax", "iabs",
                  "optp_deref", "bfield", "fpcall", "sindex0", "sslice", "aload", "tl"} | VEC_TAGS | ENUM_TAGS \
    | MEM_EXPR_TAGS
LANG_SHAPE_KEYS = ("packed", "vec", "tuple", "mat", "bunion", "sarr")
LANG_GLOBAL_TYPES = ("u8", "u16", "u64", "i64")
ATOMIC_TYPES = ("u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64")
RMW_OPS = ("Xchg", "Add", "Sub", "And", "Nand", "Or", "Xor", "Max", "Min")
# The orderings Zig accepts per atomic op (generator and checker).
RMW_ORDERS = ("monotonic", "acquire", "release", "acq_rel", "seq_cst")
STORE_ORDERS = ("monotonic", "release", "seq_cst")
LOAD_ORDERS = ("monotonic", "acquire", "seq_cst")
ENUM_VALUES = {"a": 0, "b": 1, "c": 2, "d": 9}  # `const E = enum(u8) { a, b, c, d = 9 };`
ENUM_NAMES = {v: k for k, v in ENUM_VALUES.items()}
BIT_OPS = ("popCount", "clz", "ctz", "bitReverse", "byteSwap")
# The name slots of lang nodes (`_refs`): (index, how).
LANG_NAME_REFS = {
    "set_pfield": [(1, "write")], "ptr_pfield": [(2, "addr")], "set_pbits": [(1, "write")], "pfield": [(1, "read")],
    "pbits": [(1, "read")], "set_vec": [(1, "write")], "set_lane": [(1, "write")], "vvar": [(1, "read")],
    "vlane": [(1, "read")], "set_titem": [(1, "write")], "ptr_titem": [(2, "addr")], "titem": [(1, "read")],
    "set_enum": [(1, "write")], "switch_enum": [(1, "read")], "evar": [(1, "read")], "eu_val": [(1, "read")],
    "mat_set": [(1, "write")], "ptr_row": [(2, "addr")], "row_set": [(1, "read")], "for_mat": [(1, "read")],
    "mindex": [(1, "read")], "rindex": [(1, "read")], "let_optp": [(3, "addr")], "if_optp": [(1, "read")],
    "optp_deref": [(1, "read")], "set_bunion": [(1, "write")], "bfield": [(1, "read")],
    "memcpy": [(1, "write"), (3, "read")], "memset": [(1, "write")], "sarr_set": [(1, "write")],
    "sindex0": [(1, "read")], "sslice": [(1, "read")], "atomic_rmw": [(4, "addr")], "atomic_store": [(1, "addr")],
    "cmpxchg": [(2, "addr")], "aload": [(1, "addr")],
    # mem: a union, `extern` or `packed` union is always a `var` with `_ = &x;` (`MemRenderer`).
    "uv": [(1, "read")], "us": [(1, "read")], "ua": [(1, "read")], "up": [(1, "read")], "set_msk": [(1, "read")],
    "set_xu": [(1, "read")], "xptr": [(2, "read")], "set_pu": [(1, "read")], "msk": [(1, "read")],
    "xread": [(1, "read")], "pread": [(1, "read")],
    # conc: cells are fields of the block's shared struct, not locals.
    **{tag: [] for tag in CONC_STMT_TAGS},
}


def infer_type(e, name_type, shape):
    """The static type of an expression; `name_type(name)` gives a variable's or pointee's type."""
    tag = e[0]
    if tag == "lit":
        return e[1]
    if tag in ("var", "deref"):
        return name_type(e[1])
    if tag in ("cmp", "not"):
        return "bool"
    if tag in ("shr", "mod", "call", "catch", "cunreach", "try"):
        return "u32"
    if tag == "cast":
        return CASTS[e[1]][1]
    if tag in ("index", "sindex", "uindex", "usindex"):
        return shape["elem"]
    if tag in ("orelse", "unwrap"):
        return shape["opt"]
    if tag == "field":
        return shape["fields"][e[2]]
    if tag == "bin":
        return "bool" if e[1] in ("and", "or") else infer_type(e[2], name_type, shape)
    if tag in ("div", "shift", "arith", "gcall", "i2f", "f2i", "fconv"):
        return e[2]
    if tag in ("neg", "gpair", "grep", "gscale"):
        return e[1]
    if tag == "conv":
        return e[3]
    if tag in ("fbin", "fun"):
        return infer_type(e[2], name_type, shape)
    if tag == "fbits":
        return f"u{softfloat.width(e[1])}"
    if tag in LANG_EXPR_TAGS:
        return lang_infer(e, name_type, shape)
    raise TypeError_("infer")


class Checker:
    def __init__(self, program):
        self.program = program
        profile = program.get("profile", "core")
        if profile not in PROFILES or type(self) is not profile_classes(profile).checker:
            raise TypeError_("profile")
        self.ext = profile in EXT_PROFILES
        self.lang = profile in LANG_PROFILES
        self.wide = profile != "core"
        self.shape = shape_of(program)
        if ("types" in program) != self.ext:
            raise TypeError_("only an ext program has its own types")
        if self.ext:
            self.check_shape()
        self.in_defer = False
        self.funcs = {}
        self.globals = {}
        self.top = set(RESERVED)
        for f in program["funcs"]:
            self._unique(self.top, f["name"])
        for g in program["globals"]:
            self._unique(self.top, g["name"])
            if g["ty"] not in ("u32", "i32") + (LANG_GLOBAL_TYPES if self.lang else ()):
                raise TypeError_(f"global {g['name']} type")
            self._lit(g["ty"], g["init"])
            self.globals[g["name"]] = g["ty"]

    @staticmethod
    def _unique(names, name):
        if not isinstance(name, str) or name in names:
            raise TypeError_(f"duplicate or reserved name {name}")
        names.add(name)

    def check_shape(self):
        shape = self.shape
        keys = list(DEFAULT_SHAPE) + (list(LANG_SHAPE_KEYS) if self.lang else []) \
            + (list(MEM_SHAPE_KEYS) if self.program.get("profile") == "mem" else [])
        if sorted(shape) != sorted(keys) or \
                sorted(shape["fields"]) != ["x", "y"]:
            raise TypeError_("types")
        ints, floats = shape["ints"], shape["floats"]
        if not all(is_int(t) for t in ints) or not floats or not all(f in FLOATS for f in floats) or \
                len(set(floats)) != len(floats):
            raise TypeError_("types: ints and floats")
        if isinstance(shape["len"], bool) or not isinstance(shape["len"], int) or not 1 <= shape["len"] <= 8:
            raise TypeError_("types: array length")
        if not all(is_int(t) for t in (shape["elem"], shape["opt"], *shape["fields"].values())):
            raise TypeError_("types: aggregate members")

    def int_ok(self, ty):
        return ty in SCALARS or (self.ext and is_int(ty))

    def float_ok(self, ty):
        return self.ext and ty in self.shape["floats"]

    def _lit(self, ty, v):
        if ty == "bool":
            if not isinstance(v, bool):
                raise TypeError_("bool literal")
            return
        if isinstance(v, bool) or not isinstance(v, int):
            raise TypeError_(f"{ty} literal {v}")
        if ty in FLOATS:
            # Bits of a number or an infinity: a NaN's sign and payload are never written down.
            if not 0 <= v < 1 << softfloat.width(ty) or softfloat.is_nan(ty, v):
                raise TypeError_(f"{ty} literal bits")
        elif not is_int(ty) or wrap(ty, v) != v:
            raise TypeError_(f"{ty} literal {v}")

    def check(self):
        funcs = self.program["funcs"]
        if not funcs or funcs[-1]["name"] != "work" or funcs[-1]["err"] or \
                funcs[-1]["params"] != [["p0", "u32"], ["p1", "u32"]]:
            raise TypeError_("last function must be work(p0: u32, p1: u32) u32")
        for f in funcs:
            self.function(f)
            self.funcs[f["name"]] = f
        return True

    def function(self, f):
        self.err = f["err"]
        self.scopes = [{}]
        self.locals = set(self.top)  # Zig forbids shadowing globals, functions and outer locals
        for name, ty in f["params"]:
            if ty not in ("u32", "i32"):
                raise TypeError_("param type")
            self._declare(name, ("param", ty))
        if _block_exits(f["body"]):
            raise TypeError_("unreachable final return")
        self.block(f["body"] + [["return", f["ret"]]], loop=False, in_defer=False)

    def _declare(self, name, info):
        self._unique(self.locals, name)
        self.scopes[-1][name] = info

    def lookup(self, name):
        for scope in reversed(self.scopes):
            if name in scope:
                return scope[name]
        if name in self.globals:
            return ("mut", self.globals[name])
        raise TypeError_(f"unbound {name}")

    def block(self, stmts, loop, in_defer):
        if not isinstance(stmts, list):
            raise TypeError_("block")
        self.scopes.append({})
        for k, s in enumerate(stmts):
            self.stmt(s, loop, in_defer)
            if _exits(s) and k != len(stmts) - 1:
                raise TypeError_("unreachable code after exit")
        self.scopes.pop()

    def scalar_target(self, name):
        kind, ty = self.lookup(name)
        if kind != "mut" or not (self.int_ok(ty) or self.float_ok(ty)):
            raise TypeError_(f"{name} is not a mutable scalar")
        return ty

    def pure(self, e):
        """An index expression with no calls, array/slice reads or globals: evaluation order cannot matter."""
        if not isinstance(e, list) or not e or e[0] not in PURE_TAGS:
            raise TypeError_("impure index")
        if e[0] == "var" and e[1] in self.globals:
            raise TypeError_("global in an index")
        for child in e[1:]:
            if isinstance(child, list):
                self.pure(child)

    def need(self, name, kind):
        found, info = self.lookup(name)
        if found != kind:
            raise TypeError_(f"{name} is not a {kind}")
        return info

    def wide_stmt(self, s, loop, in_defer):
        tag = s[0]
        if not self.wide:
            raise TypeError_(f"statement {tag} outside the wide profile")
        elem, length, fields, opt = (self.shape[k] for k in ("elem", "len", "fields", "opt"))
        if tag == "let_array":
            _, name, elems = s
            if not isinstance(elems, list) or len(elems) != length:
                raise TypeError_("array length")
            for e in elems:
                self.expr(e, elem)
            self._declare(name, ("array", length))
        elif tag == "arr_set":
            _, name, idx, op, e = s
            self.need(name, "array")
            self.pure(idx)
            self.expr(idx, "u32")
            if op not in ("=", "+%="):
                raise TypeError_("arr_set op")
            self.expr(e, elem)
        elif tag == "ptr_elem":
            _, name, arr, idx = s
            self.need(arr, "array")
            self.pure(idx)
            self.expr(idx, "u32")
            self._declare(name, ("ptr", elem))
        elif tag == "let_slice":
            _, name, arr, lo, hi = s
            self.need(arr, "array")
            if any(not isinstance(v, int) or isinstance(v, bool) for v in (lo, hi)) or not 0 <= lo <= hi <= length:
                raise TypeError_("slice bounds")
            self._declare(name, ("slice", hi - lo))
        elif tag == "for_slice":
            _, name, cap, body = s
            self.need(name, "slice")
            self.scopes.append({})
            self._declare(cap, ("val", elem))
            self.block(body, True, False)
            self.scopes.pop()
        elif tag == "sstore":
            _, name, idx, op, e = s
            if self.need(name, "slice") < 1 or op not in ("=", "+%="):
                raise TypeError_("sstore")
            self.pure(idx)
            self.expr(idx, "u32")
            self.expr(e, elem)
        elif tag == "let_opt":
            _, name, cond, e = s
            self.expr(cond, "bool")
            self.expr(e, opt)
            self._declare(name, ("opt", opt))
        elif tag == "set_opt":
            _, name, cond, e = s
            self.need(name, "opt")
            self.expr(cond, "bool")
            self.expr(e, opt)
        elif tag == "if_opt":
            _, name, cap, then, other = s
            self.need(name, "opt")
            self.scopes.append({})
            self._declare(cap, ("val", opt))
            self.block(then, loop, in_defer)
            self.scopes.pop()
            self.block(other, loop, in_defer)
        elif tag == "let_struct":
            _, name, ex, ey = s
            self.expr(ex, fields["x"])
            self.expr(ey, fields["y"])
            self._declare(name, ("struct", "P"))
        elif tag == "set_field":
            _, name, field, op, e = s
            self.need(name, "struct")
            if field not in fields or op not in ("=", "+%="):
                raise TypeError_("set_field")
            self.expr(e, fields[field])
        elif tag == "copy_struct":
            _, name, source = s
            self.need(source, "struct")
            self._declare(name, ("struct", "P"))
        elif tag == "ptr_field":
            _, name, source, field = s
            self.need(source, "struct")
            if field not in fields:
                raise TypeError_("ptr_field")
            self._declare(name, ("ptr", fields[field]))
        elif tag == "bump_struct":
            _, name, e = s
            self.need(name, "struct")
            self.expr(e, "u32")

    def ext_stmt(self, s, loop, in_defer):
        tag = s[0]
        if not self.ext:
            raise TypeError_(f"statement {tag} outside the ext profile")
        if tag == "unreach_if":
            self.expr(s[1], "bool")
            return
        _, name, what, init, mode, fail, body = s
        if mode not in FREE_MODES or isinstance(fail, bool) or not isinstance(fail, int) or wrap("u32", fail) != fail:
            raise TypeError_(tag)
        self.scopes.append({})
        if tag == "with_alloc":
            if isinstance(what, bool) or not isinstance(what, int) or not 1 <= what <= 8:
                raise TypeError_("allocation length")
            self.expr(init, self.shape["elem"])
            self._declare(name, ("slice", what))
        else:
            if not self.int_ok(what):
                raise TypeError_("created type")
            self.expr(init, what)
            self._declare(name, ("ptr", what))
        self.block(body, loop, False)
        self.scopes.pop()

    def pointer_arg(self, arg):
        if arg[0] == "pvar":
            kind, ty = self.lookup(arg[1])
            if kind != "ptr" or ty != "u32":
                raise TypeError_("pointer arg")
        elif arg[0] == "addr":
            if self.scalar_target(arg[1]) != "u32":
                raise TypeError_("address arg")
        else:
            raise TypeError_("pointer arg form")

    def stmt(self, s, loop, in_defer):
        tag = s[0]
        if in_defer and tag not in ("set", "store", "helper", "if", "let"):
            raise TypeError_(f"{tag} inside defer")
        self.in_defer = in_defer
        if tag in WIDE_STMT_TAGS:
            self.wide_stmt(s, loop, in_defer)
        elif tag in EXT_STMT_TAGS:
            self.ext_stmt(s, loop, in_defer)
        elif tag == "let":
            _, name, ty, e = s
            if not (self.int_ok(ty) or self.float_ok(ty) or ty == "bool") or \
                    (ty not in CORE_SCALARS + ("bool",) and not self.wide):
                raise TypeError_("let type")
            self.expr(e, ty)
            self._declare(name, ("mut", ty))
        elif tag == "set":
            _, name, op, e = s
            ty = self.scalar_target(name)
            if op not in ("=", "+%=", "^=") or (op == "^=" and ty[0] == "i") or (op != "=" and ty in FLOATS):
                raise TypeError_("set op")
            self.expr(e, ty)
        elif tag == "store":
            _, name, op, e = s
            kind, ty = self.lookup(name)
            if kind != "ptr" or op not in ("=", "+%="):
                raise TypeError_("store")
            self.expr(e, ty)
        elif tag == "helper":
            _, name, args = s
            if name == "bump" and len(args) == 2:
                self.pointer_arg(args[0])
                self.expr(args[1], "u32")
            elif name == "swap" and len(args) == 2:
                self.pointer_arg(args[0])
                self.pointer_arg(args[1])
            else:
                raise TypeError_("helper")
        elif tag == "ptr":
            _, name, target = s
            ty = self.scalar_target(target)
            if ty not in ("u32", "i32") and not (self.ext and is_int(ty)):
                raise TypeError_("pointer target")
            self._declare(name, ("ptr", ty))
        elif tag == "let_union":
            _, name, t, e = s
            self.expr(e, {"a": "u32", "b": "i32"}[t])
            self._declare(name, ("union", "U"))
        elif tag == "set_union":
            _, name, t, e = s
            if self.lookup(name)[0] != "union":
                raise TypeError_("set_union")
            self.expr(e, {"a": "u32", "b": "i32"}[t])
        elif tag == "if":
            _, cond, then, other = s
            self.expr(cond, "bool")
            self.block(then, loop, in_defer)
            self.block(other, loop, in_defer)
        elif tag == "while":
            _, name, bound, body = s
            if not isinstance(bound, int) or isinstance(bound, bool) or not 0 <= bound <= MAX_LOOP:
                raise TypeError_("loop bound")
            self.scopes.append({})
            self._declare(name, ("val", "u32"))
            self.block(body, True, False)
            self.scopes.pop()
        elif tag == "switch":
            _, e, arms, other = s
            self.expr(e, "u32")
            keys = [k for k, _ in arms]
            if len(set(keys)) != len(keys) or any(not isinstance(k, int) or isinstance(k, bool)
                                                  or not 0 <= k < 4 for k in keys):
                raise TypeError_("switch keys")
            for _, body in arms:
                self.block(body, loop, False)
            self.block(other, loop, False)
        elif tag == "switch_union":
            _, name, arms = s
            if self.lookup(name)[0] != "union" or sorted(arms) != ["a", "b"]:
                raise TypeError_("switch_union")
            for t, (cap, body) in sorted(arms.items()):
                self.scopes.append({})
                self._declare(cap, ("val", {"a": "u32", "b": "i32"}[t]))
                self.block(body, loop, False)
                self.scopes.pop()
        elif tag in ("defer", "errdefer"):
            if tag == "errdefer" and not self.err:
                raise TypeError_("errdefer outside an error function")
            self.block(s[1], False, True)
        elif tag == "return":
            self.expr(s[1], "u32")
        elif tag == "fail":
            if not self.err:
                raise TypeError_("fail outside an error function")
        elif tag == "break":
            if not loop:
                raise TypeError_("break outside a loop")
        else:
            raise TypeError_(f"statement {tag}")

    def expr(self, e, ty):
        tag = e[0]
        if tag == "lit":
            if e[1] != ty:
                raise TypeError_("literal type")
            self._lit(ty, e[2])
        elif tag == "var":
            kind, t = self.lookup(e[1])
            if kind not in ("val", "mut", "param") or t != ty:
                raise TypeError_(f"var {e[1]} type")
        elif tag == "deref":
            kind, t = self.lookup(e[1])
            if kind != "ptr" or t != ty:
                raise TypeError_("deref")
        elif tag == "cmp":
            _, op, a, b = e
            if ty != "bool" or op not in ("<", "==", "!=", ">="):
                raise TypeError_("cmp")
            sub = self.infer(a)
            if not (self.int_ok(sub) or self.float_ok(sub)):
                raise TypeError_("cmp operand")
            self.expr(a, sub)
            self.expr(b, sub)
        elif tag == "not":
            if ty != "bool":
                raise TypeError_("not")
            self.expr(e[1], "bool")
        elif tag == "bin":
            _, op, a, b = e
            if ty == "bool":
                allowed = ("and", "or")
            elif not self.int_ok(ty):
                raise TypeError_("bin type")
            else:
                allowed = ("+%", "-%", "*%") + (("^", "&", "|") if ty[0] == "u" else ())
            if op not in allowed:
                raise TypeError_("bin op")
            self.expr(a, ty)
            self.expr(b, ty)
        elif tag in EXT_EXPR_TAGS:
            self.ext_expr(e, ty)
        elif tag in ("shr", "mod"):
            if ty != "u32" or not isinstance(e[2], int) or isinstance(e[2], bool) or \
                    not (0 <= e[2] <= 31 if tag == "shr" else 1 <= e[2] <= 9):
                raise TypeError_(tag)
            self.expr(e[1], "u32")
        elif tag == "cast":
            source, target, _ = CASTS[e[1]]
            if target != ty or (not self.wide and e[1] not in CORE_CASTS):
                raise TypeError_("cast")
            self.expr(e[2], source)
        elif tag in ("index", "sindex", "orelse", "field"):
            if not self.wide:
                raise TypeError_(f"expression {tag} outside the wide profile")
            if tag == "index":
                self.need(e[1], "array")
                self.pure(e[2])
                self.expr(e[2], "u32")
            elif tag == "sindex":
                if self.need(e[1], "slice") < 1:
                    raise TypeError_("sindex of an empty slice")
                self.pure(e[2])
                self.expr(e[2], "u32")
            elif tag == "orelse":
                self.need(e[1], "opt")
                self.expr(e[2], self.shape["opt"])
            elif e[2] not in self.shape["fields"]:
                raise TypeError_("field")
            else:
                self.need(e[1], "struct")
            if ty != infer_type(e, None, self.shape):
                raise TypeError_(f"{tag} type")
        elif tag in ("call", "catch"):
            f = self.funcs.get(e[1])
            if f is None or f["err"] != (tag == "catch") or ty != "u32" or len(e[2]) != len(f["params"]):
                raise TypeError_("call")
            for arg, (_, t) in zip(e[2], f["params"]):
                self.expr(arg, t)
            if tag == "catch":
                self.expr(e[3], "u32")
        else:
            raise TypeError_(f"expression {tag}")

    def infer(self, e):
        return infer_type(e, lambda name: self.lookup(name)[1], self.shape)

    def ext_expr(self, e, ty):
        tag = e[0]
        if not self.ext:
            raise TypeError_(f"expression {tag} outside the ext profile")
        if ty != self.infer(e):
            raise TypeError_(f"{tag} type")
        if tag in ("div", "shift"):
            _, op, _, a, b, guarded = e
            if not self.int_ok(ty) or not isinstance(guarded, bool):
                raise TypeError_(tag)
            if tag == "div":
                # Zig has no `/` or `%` for signed runtime integers.
                if op not in DIV_OPS or (ty[0] == "i" and op in ("/", "%")):
                    raise TypeError_("div op")
            elif op not in SHIFT_OPS or (op == "shrExact" and not guarded):
                # An unguarded `@shrExact` that shifts bits out is unchecked illegal behaviour in
                # ReleaseSafe (docs/illegal-behavior.md row 13): no native outcome to compare.
                raise TypeError_("shift op")
            self.expr(a, ty)
            self.expr(b, ty if tag == "div" else "u32")
        elif tag == "arith":
            _, op, _, a, b = e
            if not self.int_ok(ty) or op not in ("+", "-", "*"):
                raise TypeError_("arith")
            self.expr(a, ty)
            self.expr(b, ty)
        elif tag == "neg":
            if not self.int_ok(ty) or ty[0] != "i":
                raise TypeError_("neg")
            self.expr(e[2], ty)
        elif tag == "conv":
            _, form, source, target, inner = e
            if not (self.int_ok(source) and self.int_ok(target)):
                raise TypeError_("conv types")
            lo, hi = int_range(source)
            if not {"intcast": True, "widen": fits(target, lo) and fits(target, hi),
                    "trunc": source[0] == target[0] and bits(target) <= bits(source),
                    "bitcast": bits(source) == bits(target)}.get(form, False):
                raise TypeError_("conv form")
            self.expr(inner, source)
        elif tag in ("uindex", "usindex"):
            if self.need(e[1], "array" if tag == "uindex" else "slice") < 1:
                raise TypeError_("index of an empty slice")
            self.pure(e[2])
            self.expr(e[2], "u32")
        elif tag == "unwrap":
            self.need(e[1], "opt")
        elif tag in ("cunreach", "try"):
            f = self.funcs.get(e[1])
            if f is None or not f["err"] or len(e[2]) != len(f["params"]):
                raise TypeError_(tag)
            if tag == "try" and (not self.err or self.in_defer):
                raise TypeError_("try outside an error function or inside a defer")
            for arg, (_, t) in zip(e[2], f["params"]):
                self.expr(arg, t)
        elif tag == "gcall":
            _, name, _, args = e
            if not self.int_ok(ty) or name not in GENERIC_FNS or len(args) != GENERIC_FNS[name]:
                raise TypeError_("generic call")
            for k, arg in enumerate(args):
                self.expr(arg, "bool" if name == "gsel" and k == 0 else ty)
        elif tag == "gpair":
            if not self.int_ok(ty) or e[2] not in ("sum", "second"):
                raise TypeError_("gpair")
            self.expr(e[3], ty)
            self.expr(e[4], ty)
        elif tag in ("grep", "gscale"):
            k = e[2]
            if not self.int_ok(ty) or isinstance(k, bool) or not isinstance(k, int) or \
                    not (0 <= k <= 3 if tag == "grep" else 0 <= k and fits(ty, k)):
                raise TypeError_(tag)
            self.expr(e[3], ty)
        elif tag == "fbin":
            if not self.float_ok(ty) or e[1] not in ("+", "-", "*", "/"):
                raise TypeError_("fbin")
            self.expr(e[2], ty)
            self.expr(e[3], ty)
        elif tag == "fun":
            if not self.float_ok(ty) or e[1] not in FLOAT_UNARY:
                raise TypeError_("fun")
            self.expr(e[2], ty)
        elif tag == "i2f":
            if not self.int_ok(e[1]) or not self.float_ok(ty):
                raise TypeError_("i2f")
            self.expr(e[3], e[1])
        elif tag == "fconv":
            if not self.float_ok(e[1]) or not self.float_ok(ty) or e[1] == ty:
                raise TypeError_("fconv")
            self.expr(e[3], e[1])
        elif tag == "f2i":
            if not self.float_ok(e[1]) or not self.int_ok(ty) or not isinstance(e[4], bool):
                raise TypeError_("f2i")
            self.expr(e[3], e[1])
        elif tag == "fbits":
            if not self.float_ok(e[1]):
                raise TypeError_("fbits")
            self.expr(e[2], e[1])


def _checker(program):
    return profile_classes(program.get("profile") if isinstance(program, dict) else None).checker(program)


# What an ill-formed program raises in the checker (a mutated or hand-written AST).
CHECK_ERRORS = (TypeError_, KeyError, IndexError, TypeError, ValueError, AttributeError)


def typecheck(program):
    try:
        return _checker(program).check()
    except CHECK_ERRORS:
        return False


def typecheck_error(program):
    try:
        _checker(program).check()
        return None
    except CHECK_ERRORS as error:
        return f"{type(error).__name__}: {error}"


# --- reference evaluator -----------------------------------------------------------------

class _Return(Exception):
    def __init__(self, value):
        self.value = value


class _Fail(Exception):
    def __init__(self, name="Fuzz"):
        super().__init__(name)
        self.name = name  # the error: `Fuzz`, or the lang profile's `Other`


class _Break(Exception):
    """`break` (target None: the innermost loop) or `break :label` of a labelled loop."""

    def __init__(self, target=None):
        super().__init__(target)
        self.target = target


class _Continue(_Break):
    """`continue` or `continue :label`: leaves the body like a break (defers run), resumes the loop."""


class _BlockBreak(_Break):
    """`break :label` of a labelled block (`target`); loops pass it on."""


class _Panic(Exception):
    """A safety check fired: `kind` is the `std.builtin.panic` member (scripts/panic-policy.tsv).
    `also`: the kinds that other threads' panics have under other schedules (`ConcMachine`)."""

    def __init__(self, kind):
        super().__init__(kind)
        self.kind = kind
        self.also = []


class _Illegal(_Panic):
    """Illegal behaviour that no native safety check reports reliably: the native outcome of the
    input is unconstrained, the model's is `Zig.Error.<error>`. `kind` names the check that later
    versions make (`LEGACY_CHECKS`) or the poison value (`EXACT_PADDING`)."""

    def __init__(self, kind, error="illegal"):
        super().__init__(kind)
        self.error = error


# The Zig versions that check three operations as Zig 0.14.1 does (its src/Sema.zig and the LLVM
# backend), not as later versions do:
# - `@intCast` of a value out of range (`intcast_safe`, `airIntCast` in src/codegen/llvm.zig) panics
#   `negativeToUnsigned` below the least value of an unsigned destination, else
#   `castTruncatedData`; later versions have one `integerOutOfBounds`.
# - `<<|` checks its count like the other shifts: a count of the width or more panics
#   `shiftRhsTooBig` when the width is not a power of two; later versions saturate.
# - `@intFromFloat` converts first and then checks the round trip, so an integer part out of range
#   is a poison value the optimizer may let through: native code panics, panics elsewhere or crashes.
#   The model says `.illegal` (`int_from_float`, docs/floats.md).
LEGACY_CHECKS = ("0.14.1",)
# From 0.17 LLVM code stores an integer with padding bits sign- or zero-extended by its type and
# loads it as `trunc nsw`/`trunc nuw`. A `packed union` member read after a write of the member of
# the other sign is then poison when the top bit is set; the model says `.unspecified`
# (docs/architecture-audit/enc-exactness.md, BUG-4). The versions before it:
EXACT_PADDING = ("0.14.1", "0.15.2", "0.16.0")
# Before 0.16 the arena delegates to the standard singly linked list. The
# list became non-generic and moved out of linked_list.zig in 0.15.
ARENA_FILTERS = {
    "0.14.1": "heap.arena_allocator.,linked_list.",
    "0.15.2": "heap.arena_allocator.,SinglyLinkedList.",
}
# The std code under a conc program's locks and events: `std.Io` since 0.16, `std.Thread` before
# (examples/sync/filter, examples/threadsync/filter).
CONC_FILTERS = ["Io.Mutex.", "Io.RwLock.", "Io.Semaphore.", "Io.Condition.", "Io.Event.", "atomic.Value", "debug.assert"]
LEGACY_CONC_FILTERS = ["Thread.Mutex.", "Thread.RwLock.", "Thread.Semaphore.", "Thread.Condition.", "Thread.ResetEvent.",
                       "Thread.Futex.", "time.Timer.", "time.Instant.", "posix.clock_gettime", "posix.errno",
                       "posix.unexpectedErrno", "os.linux.errnoFromSyscall", "math.", "atomic.Value", "debug.assert"]


class Machine:
    def __init__(self, program, fuel=200000, zig=None):
        # `zig`: the Zig version whose safety checks the evaluation follows (`LEGACY_CHECKS`);
        # `None` is the newest.
        self.legacy = zig in LEGACY_CHECKS
        self.extended_padding = zig not in EXACT_PADDING
        self.var_types = _var_types(program)
        self.shape = shape_of(program)
        self.funcs = {f["name"]: f for f in program["funcs"]}
        self.globals = {g["name"]: [g["init"]] for g in program["globals"]}
        self.fuel = fuel
        self.fba_end = 0  # std.heap.FixedBufferAllocator.end_index over FBA_BYTES bytes
        self.nan_seen = False  # some float operation gave a NaN (docs/floats.md, "NaN in memory")

    def infer(self, e):
        return infer_type(e, self.var_types.get, self.shape)

    # std.heap.FixedBufferAllocator: a bump pointer; only the last allocation gives its bytes back.
    def fba_alloc(self, size, align):
        start = -(-self.fba_end // align) * align  # the buffer itself is aligned for every type
        if start + size > FBA_BYTES:
            return None
        self.fba_end = start + size
        return start

    def fba_free(self, start, size):
        if start + size == self.fba_end:
            self.fba_end -= size

    def tick(self):
        self.fuel -= 1
        if self.fuel < 0:
            raise RuntimeError("evaluation fuel exhausted")

    def call(self, name, args):
        f = self.funcs[name]
        env = [dict(self.globals), {n: [v] for (n, _), v in zip(f["params"], args)}]
        try:
            # The final return is inside the body block: its value precedes the body's defers.
            self.block(f["body"] + [["return", f["ret"]]], env)
            raise AssertionError("function body fell through")
        except _Return as r:
            return ("ok", r.value)
        except _Fail as fail:
            return ("err", fail.name)

    def cell(self, env, name):
        for scope in reversed(env):
            if name in scope:
                return scope[name]
        raise KeyError(name)

    def block(self, stmts, env):
        env.append({})
        defers = []
        try:
            for s in stmts:
                self.stmt(s, env, defers)
        except _Fail:
            self.run_defers(defers, env, error=True)
            raise
        except (_Return, _Break):
            self.run_defers(defers, env, error=False)
            raise
        else:
            self.run_defers(defers, env, error=False)
        finally:
            env.pop()

    def run_defers(self, defers, env, error):
        for kind, body in reversed(defers):
            if kind == "defer" or error:
                self.block(body, env)

    def ptr_cell(self, arg, env):
        cell = self.cell(env, arg[1])
        return cell[0] if arg[0] == "pvar" else cell

    def stmt(self, s, env, defers):
        self.tick()
        tag = s[0]
        if tag == "let":
            env[-1][s[1]] = [self.expr(s[3], env)]
        elif tag in ("set", "store"):
            cell = self.cell(env, s[1])
            if tag == "store":
                cell = cell[0]
            if s[2] == "=":
                cell[0] = self.expr(s[3], env)
            else:
                # Zig loads a compound assignment's target before evaluating its operand.
                old = cell[0]
                value = self.expr(s[3], env)
                cell[0] = wrap(self.var_types[s[1]], old + value) if s[2] == "+%=" else old ^ value
        elif tag == "helper":
            if s[1] == "bump":
                p = self.ptr_cell(s[2][0], env)
                d = self.expr(s[2][1], env)
                p[0] = wrap("u32", p[0] + d)
            else:
                a, b = self.ptr_cell(s[2][0], env), self.ptr_cell(s[2][1], env)
                a[0], b[0] = b[0], a[0]
        elif tag == "ptr":
            env[-1][s[1]] = [self.cell(env, s[2])]
        elif tag in WIDE_STMT_TAGS:
            self.wide_stmt(s, env)
        elif tag == "unreach_if":
            if self.expr(s[1], env):
                raise _Panic("reachedUnreachable")
        elif tag in ("with_alloc", "with_create"):
            self.with_heap(s, env)
        elif tag in ("let_union", "set_union"):
            value = (s[2], self.expr(s[3], env))
            if tag == "let_union":
                env[-1][s[1]] = [value]
            else:
                self.cell(env, s[1])[0] = value
        elif tag == "if":
            self.block(s[2] if self.expr(s[1], env) else s[3], env)
        elif tag == "while":
            env.append({s[1]: [0]})
            try:
                while env[-1][s[1]][0] < s[2]:
                    self.tick()
                    try:
                        self.block(s[3], env)
                    except _Break:
                        break
                    env[-1][s[1]][0] += 1
            finally:
                env.pop()
        elif tag == "switch":
            key = self.expr(s[1], env)
            body = next((b for k, b in s[2] if k == key), s[3])
            self.block(body, env)
        elif tag == "switch_union":
            t, payload = self.cell(env, s[1])[0]
            cap, body = s[2][t]
            env.append({cap: [payload]})
            try:
                self.block(body, env)
            finally:
                env.pop()
        elif tag in ("defer", "errdefer"):
            defers.append((tag, s[1]))
        elif tag == "return":
            raise _Return(self.expr(s[1], env))
        elif tag == "fail":
            raise _Fail()
        elif tag == "break":
            raise _Break()

    def assign(self, cell, op, ty, value_of):
        """`cell op= value`: a compound assignment loads its target before evaluating the operand."""
        if op == "=":
            cell[0] = value_of()
        else:
            old = cell[0]
            cell[0] = wrap(ty, old + value_of())

    def with_heap(self, s, env):
        """`with_alloc`/`with_create`: allocate (or return `fail`), initialize, run the body, free by `mode`.

        The body is a block of its own, so its defers run before an `end` free; a `defer` free runs on
        every exit but a panic; `leak` never frees.
        """
        tag, name, what, init, mode, fail, body = s
        ty = self.shape["elem"] if tag == "with_alloc" else what
        count = what if tag == "with_alloc" else 1
        size = count * byte_size(ty)
        start = self.fba_alloc(size, byte_size(ty))
        if start is None:
            raise _Return(fail)
        try:
            value = self.expr(init, env)
        except (_Return, _Break, _Fail):
            # The `defer` free is registered before the initializer runs, so a `try` in it still frees.
            if mode == "defer":
                self.fba_free(start, size)
            raise
        cells = [[value] for _ in range(count)]
        env.append({name: [cells if tag == "with_alloc" else cells[0]]})
        try:
            self.block(body, env)
        except (_Return, _Break, _Fail):
            if mode == "defer":
                self.fba_free(start, size)
            raise
        else:
            if mode != "leak":
                self.fba_free(start, size)
        finally:
            env.pop()

    def wide_stmt(self, s, env):
        tag = s[0]
        elem, length, fields = self.shape["elem"], self.shape["len"], self.shape["fields"]
        if tag == "let_array":
            env[-1][s[1]] = [[[self.expr(e, env)] for e in s[2]]]
        elif tag == "arr_set":
            cell = self.cell(env, s[1])[0][self.expr(s[2], env) % length]
            self.assign(cell, s[3], elem, lambda: self.expr(s[4], env))
        elif tag == "ptr_elem":
            env[-1][s[1]] = [self.cell(env, s[2])[0][self.expr(s[3], env) % length]]
        elif tag == "let_slice":
            env[-1][s[1]] = [self.cell(env, s[2])[0][s[3]:s[4]]]
        elif tag == "for_slice":
            for cell in list(self.cell(env, s[1])[0]):
                self.tick()
                env.append({s[2]: [cell[0]]})
                try:
                    self.block(s[3], env)
                except _Break:
                    break
                finally:
                    env.pop()
        elif tag == "sstore":
            cells = self.cell(env, s[1])[0]
            cell = cells[self.expr(s[2], env) % len(cells)]
            self.assign(cell, s[3], elem, lambda: self.expr(s[4], env))
        elif tag in ("let_opt", "set_opt"):
            value = self.expr(s[3], env) if self.expr(s[2], env) else None
            if tag == "let_opt":
                env[-1][s[1]] = [value]
            else:
                self.cell(env, s[1])[0] = value
        elif tag == "if_opt":
            value = self.cell(env, s[1])[0]
            if value is None:
                self.block(s[4], env)
            else:
                env.append({s[2]: [value]})
                try:
                    self.block(s[3], env)
                finally:
                    env.pop()
        elif tag == "let_struct":
            x = self.expr(s[2], env)
            env[-1][s[1]] = [{"x": [x], "y": [self.expr(s[3], env)]}]
        elif tag == "set_field":
            cell = self.cell(env, s[1])[0][s[2]]
            self.assign(cell, s[3], fields[s[2]], lambda: self.expr(s[4], env))
        elif tag == "copy_struct":
            env[-1][s[1]] = [{f: [c[0]] for f, c in self.cell(env, s[2])[0].items()}]
        elif tag == "ptr_field":
            env[-1][s[1]] = [self.cell(env, s[2])[0][s[3]]]
        elif tag == "bump_struct":
            d = self.expr(s[2], env)
            cells = self.cell(env, s[1])[0]
            for field in ("x", "y"):
                cells[field][0] = wrap(fields[field], cells[field][0] + d)
        else:
            raise ValueError(tag)

    def expr(self, e, env):
        self.tick()
        tag = e[0]
        if tag == "lit":
            return e[2]
        if tag == "index":
            return self.cell(env, e[1])[0][self.expr(e[2], env) % self.shape["len"]][0]
        if tag == "sindex":
            cells = self.cell(env, e[1])[0]
            return cells[self.expr(e[2], env) % len(cells)][0]
        if tag == "orelse":
            value = self.cell(env, e[1])[0]
            return value if value is not None else self.expr(e[2], env)
        if tag == "field":
            return self.cell(env, e[1])[0][e[2]][0]
        if tag == "var":
            return self.cell(env, e[1])[0]
        if tag == "deref":
            return self.cell(env, e[1])[0][0]
        if tag in EXT_EXPR_TAGS:
            return self.ext_expr(e, env)
        if tag == "cmp":
            a, b = self.expr(e[2], env), self.expr(e[3], env)
            ty = self.infer(e[2])
            if ty in FLOATS:
                return softfloat.compare(ty, e[1], a, b)
            return {"<": a < b, "==": a == b, "!=": a != b, ">=": a >= b}[e[1]]
        if tag == "not":
            return not self.expr(e[1], env)
        if tag == "bin":
            op = e[1]
            if op == "and":
                return self.expr(e[2], env) and self.expr(e[3], env)
            if op == "or":
                return self.expr(e[2], env) or self.expr(e[3], env)
            ty = self.infer(e)
            a, b = self.expr(e[2], env), self.expr(e[3], env)
            raw = {"+%": a + b, "-%": a - b, "*%": a * b, "^": a ^ b, "&": a & b, "|": a | b}[op]
            return wrap(ty, raw)
        if tag == "shr":
            return self.expr(e[1], env) >> e[2]
        if tag == "mod":
            return self.expr(e[1], env) % e[2]
        if tag == "cast":
            v = self.expr(e[2], env)
            _, target, form = CASTS[e[1]]
            if form == "widen":
                return v
            if form == "intcast8":
                return v & 0x7F  # @intCast(v & 0x7f)
            if form == "intcast16":
                return v & 0x7FFF  # @intCast(v & 0x7fff)
            return wrap(target, v)  # bitcast and truncate both reinterpret the low bits
        if tag in ("call", "catch"):
            args = [self.expr(a, env) for a in e[2]]
            status, value = self.call(e[1], args)
            if status == "err":
                return self.expr(e[3], env)
            return value
        raise ValueError(tag)

    # --- ext profile ---------------------------------------------------------------------
    @staticmethod
    def divide(op, ty, a, b, guarded):
        """Zig's integer divisions. Unguarded, a zero divisor, `minInt / -1` and an inexact
        `@divExact` panic; guarded, they give the dividend. `@rem`/`@mod` by `-1` are 0 (rendered
        as a special case: `minInt` by `-1` is illegal behaviour that no safety check catches)."""
        overflow = ty[0] == "i" and b == -1 and a == int_range(ty)[0]
        remainder = op in ("%", "rem", "mod")
        inexact = op == "divExact" and b != 0 and not overflow and a % b != 0
        if guarded and (b == 0 or (overflow and not remainder) or inexact):
            return a
        if b == 0:
            raise _Panic("divideByZero")
        if remainder:
            if b == -1:
                return 0
            floored = a % b  # the sign of the divisor
            return floored if op == "mod" or floored == 0 or (a < 0) == (b < 0) else floored - b
        if overflow:
            raise _Panic("integerOverflow")
        if inexact:
            raise _Panic("exactDivisionRemainder")
        quotient = abs(a) // abs(b)
        if (a < 0) != (b < 0):
            quotient = -quotient if op != "divFloor" or abs(a) % abs(b) == 0 else -quotient - 1
        return quotient

    @staticmethod
    def shift(op, ty, a, count, guarded):
        """Zig's shifts by a `Log2Int` count: guarded, the count is reduced modulo the width;
        unguarded, it is truncated to the count type and a count of the width or more panics."""
        width = bits(ty)
        s = count % width if guarded else count & ((1 << (width - 1).bit_length()) - 1)
        if s >= width:
            raise _Panic("shiftRhsTooBig")
        if op in (">>", "shrExact"):  # a guarded @shrExact clears the low bits first
            return a >> s
        shifted = wrap(ty, a << s)
        if op == "shlExact" and shifted >> s != a:
            if guarded:
                return a
            raise _Panic("shlOverflow")
        return shifted

    def float_result(self, fmt, value):
        if softfloat.is_nan(fmt, value):
            self.nan_seen = True
        return value

    def float_to_int(self, fmt, ty, x, guarded):
        """`@intFromFloat`: a NaN is 0 (always guarded: unchecked illegal behaviour); an integer part
        outside the type panics, or is 0 when guarded."""
        whole = softfloat.to_int(fmt, x)
        if whole == "nan":
            return 0
        if whole == "inf" or not fits(ty, whole):
            if guarded:
                return 0
            raise (_Illegal if self.legacy else _Panic)("integerPartOutOfBounds")
        return whole

    def ext_expr(self, e, env):
        tag = e[0]
        if tag in ("div", "shift"):
            a, b = self.expr(e[3], env), self.expr(e[4], env)
            return (self.divide if tag == "div" else self.shift)(e[1], e[2], a, b, e[5])
        if tag == "arith":
            a, b = self.expr(e[3], env), self.expr(e[4], env)
            result = {"+": a + b, "-": a - b, "*": a * b}[e[1]]
            if not fits(e[2], result):
                raise _Panic("integerOverflow")
            return result
        if tag == "neg":
            value = -self.expr(e[2], env)
            if not fits(e[1], value):
                raise _Panic("integerOverflow")
            return value
        if tag == "conv":
            value = self.expr(e[4], env)
            if e[1] == "intcast" and not fits(e[3], value):
                if not self.legacy:
                    raise _Panic("integerOutOfBounds")
                below = value < int_range(e[3])[0]
                raise _Panic("negativeToUnsigned" if below and e[3][0] == "u" else "castTruncatedData")
            return wrap(e[3], value)
        if tag in ("uindex", "usindex"):
            cells = self.cell(env, e[1])[0]
            index = self.expr(e[2], env)
            if index >= len(cells):
                raise _Panic("outOfBounds")
            return cells[index][0]
        if tag == "unwrap":
            value = self.cell(env, e[1])[0]
            if value is None:
                raise _Panic("unwrapNull")
            return value
        if tag in ("cunreach", "try"):
            status, value = self.call(e[1], [self.expr(a, env) for a in e[2]])
            if status == "err":
                if tag == "try":
                    raise _Fail(value)
                raise _Panic("unwrapError")
            return value
        if tag == "gcall":
            ty, args = e[2], [self.expr(a, env) for a in e[3]]
            if e[1] == "gsel":
                return args[1] if args[0] else args[2]
            return wrap(ty, args[0] * args[1] + args[0]) if e[1] == "gmix" else wrap(ty, args[0] * args[0])
        if tag == "gpair":
            a, b = self.expr(e[3], env), self.expr(e[4], env)
            return wrap(e[1], a + b) if e[2] == "sum" else b
        if tag == "grep":
            x = result = self.expr(e[3], env)
            for _ in range(e[2]):
                result = wrap(e[1], result * x + x)
            return result
        if tag == "gscale":
            return wrap(e[1], self.expr(e[3], env) * e[2])
        if tag == "fbin":
            fmt = self.infer(e)
            a, b = self.expr(e[2], env), self.expr(e[3], env)
            op = {"+": softfloat.add, "-": softfloat.sub, "*": softfloat.mul, "/": softfloat.div}[e[1]]
            return self.float_result(fmt, op(fmt, a, b))
        if tag == "fun":
            fmt = self.infer(e)
            op = {"sqrt": softfloat.sqrt, "floor": softfloat.floor, "ceil": softfloat.ceil, "trunc": softfloat.trunc,
                  "round": softfloat.round_, "abs": softfloat.fabs, "neg": softfloat.neg}[e[1]]
            return self.float_result(fmt, op(fmt, self.expr(e[2], env)))
        if tag == "i2f":
            return softfloat.from_int(e[2], self.expr(e[3], env))
        if tag == "fconv":
            return self.float_result(e[2], softfloat.convert(e[1], e[2], self.expr(e[3], env)))
        if tag == "f2i":
            return self.float_to_int(e[1], e[2], self.expr(e[3], env), e[4])
        if tag == "fbits":
            return self.expr(e[2], env)  # a NaN is already the canonical quiet NaN
        raise ValueError(tag)


def _infer_static(e, var_types, shape=DEFAULT_SHAPE):
    return infer_type(e, var_types.__getitem__, shape)


def _var_types(program):
    """Names are unique per program, so one flat name -> scalar/pointee type map suffices."""
    types = {g["name"]: g["ty"] for g in program["globals"]}
    shape = shape_of(program)

    def walk(node):
        if isinstance(node, list) and node and isinstance(node[0], str):
            tag = node[0]
            if tag == "let":
                types[node[1]] = node[2]
            elif tag == "ptr":
                types[node[1]] = types.get(node[2])
            elif tag == "while":
                types[node[1]] = "u32"
            elif tag in ("for_slice", "if_opt"):
                types[node[2]] = shape["elem" if tag == "for_slice" else "opt"]
            elif tag == "ptr_elem":
                types[node[1]] = shape["elem"]
            elif tag == "ptr_field":
                types[node[1]] = shape["fields"][node[3]]
            elif tag == "with_create":
                types[node[1]] = node[2]
            elif tag == "switch_union":
                types[node[2]["a"][0]] = "u32"
                types[node[2]["b"][0]] = "i32"
            elif tag in LANG_STMT_TAGS:
                lang_var_types(node, types, shape)
        if isinstance(node, list):
            for child in node:
                walk(child)
        elif isinstance(node, dict):
            for child in node.values():
                walk(child)

    for f in program["funcs"]:
        for name, ty in f["params"]:
            types[name] = ty
    # Source order declares every pointer target before the pointer.
    for f in program["funcs"]:
        walk(f["body"])
    return types


def inputs_of(program):
    return EXT_INPUTS if is_ext(program) else INPUTS


def evaluate(program, zig=None):
    """Expected `entry(a, b)` for each input pair under Zig `zig`'s safety checks (`None`: the
    newest); globals reset on each entry.

    core/wide: the values. ext: an outcome per input, `{"ok": value}` or `{"panic": kind}` (the
    safety check that fires first) or `{"illegal": kind, "model": error}` (unchecked illegal
    behaviour, `_Illegal`), with `"nan": true` when a float operation produced a NaN. conc: `"also"` lists the other checks
    that may fire first under another schedule (several threads panic)."""
    ext = is_ext(program)
    results = []
    for a, b in inputs_of(program):
        machine = profile_classes(program.get("profile")).machine(program, zig=zig)
        try:
            status, value = machine.call("work", [a, b])
            assert status == "ok"
            for g in program["globals"]:
                value ^= machine.globals[g["name"]][0] & 0xFFFFFFFF
            outcome = {"ok": value}
        except _Panic as panic:
            if not ext:
                raise
            outcome = {"illegal": panic.kind, "model": panic.error} if isinstance(panic, _Illegal) \
                else {"panic": panic.kind}
            if panic.also:
                outcome["also"] = panic.also
        if machine.nan_seen:
            outcome["nan"] = True
        results.append(outcome if ext else value)
    return results


# --- renderer ----------------------------------------------------------------------------

def _refs(node, out):
    """Collect (name, how) references; how is 'read', 'write' or 'addr'."""
    if isinstance(node, dict):
        for child in node.values():
            _refs(child, out)
        return
    if not isinstance(node, list) or not node:
        return
    tag = node[0] if isinstance(node[0], str) else None
    if tag in LANG_NAME_REFS:
        # Name slots as listed; every list child (expressions, argument lists, blocks) is walked.
        for k, how in LANG_NAME_REFS[tag]:
            if k < len(node) and isinstance(node[k], str):
                out.append((node[k], how))
        for child in node[1:]:
            if isinstance(child, (list, dict)):
                _refs(child, out)
        return
    if tag in ("var", "deref", "unwrap") and len(node) == 2:
        out.append((node[1], "read"))
    elif tag in ("set", "set_union") and len(node) == 4:
        out.append((node[1], "write"))
        _refs(node[3], out)
        return
    elif tag == "store" and len(node) == 4:
        out.append((node[1], "read"))
        _refs(node[3], out)
        return
    elif tag == "ptr" and len(node) == 3:
        out.append((node[2], "addr"))
        return
    elif tag in ("addr",) and len(node) == 2:
        out.append((node[1], "addr"))
        return
    elif tag == "pvar" and len(node) == 2:
        out.append((node[1], "read"))
        return
    elif tag in ("index", "sindex", "orelse", "field", "uindex", "usindex") and len(node) == 3:
        out.append((node[1], "read"))
        _refs(node[2], out)
        return
    elif tag in ("arr_set", "sstore", "set_field") and len(node) == 5:
        out.append((node[1], "write" if tag != "sstore" else "read"))
        _refs(node[2], out)
        _refs(node[4], out)
        return
    elif tag == "ptr_elem" and len(node) == 4:
        out.append((node[2], "addr"))
        _refs(node[3], out)
        return
    elif tag in ("let_slice", "ptr_field") and len(node) in (4, 5):
        out.append((node[2], "addr"))
        return
    elif tag == "for_slice" and len(node) == 4:
        out.append((node[1], "read"))
        _refs(node[3], out)
        return
    elif tag == "set_opt" and len(node) == 4:
        out.append((node[1], "write"))
        _refs(node[2], out)
        _refs(node[3], out)
        return
    elif tag == "if_opt" and len(node) == 5:
        out.append((node[1], "read"))
        _refs(node[3], out)
        _refs(node[4], out)
        return
    elif tag == "copy_struct" and len(node) == 3:
        out.append((node[2], "read"))
        return
    elif tag == "bump_struct" and len(node) == 3:
        out.append((node[1], "addr"))
        _refs(node[2], out)
        return
    elif tag == "switch_union" and len(node) == 3:
        out.append((node[1], "read"))
        _refs(node[2], out)
        return
    elif tag in ("let", "let_union", "let_opt") and len(node) == 4:
        _refs(node[2] if tag == "let_opt" else node[3], out)
        if tag == "let_opt":
            _refs(node[3], out)
        return
    elif tag == "let_struct" and len(node) == 4:
        _refs(node[2], out)
        _refs(node[3], out)
        return
    elif tag == "let_array" and len(node) == 3:
        _refs(node[2], out)
        return
    elif tag == "while" and len(node) == 4:
        _refs(node[3], out)
        return
    for child in node[1:] if tag else node:
        _refs(child, out)




class Renderer:
    needs_io = False  # `entry` takes a `std.Io` first (`ConcRenderer`)

    def __init__(self, program, zig=None):
        self.program = program
        self.zig = zig  # the Zig version of the source; `None` is the newest
        self.var_types = _var_types(program)
        self.shape = shape_of(program)
        self.slice_len = {}
        self.blocks = 0  # labels and temporaries of ext expression blocks
        self.errs = 0  # error captures of lang expressions (`errN`)
        self.heap = False
        self.arena = False  # a lang program's `with_arena` (LangRenderer)

        def walk(node):
            if isinstance(node, list):
                if len(node) == 5 and node[0] == "let_slice":
                    self.slice_len[node[1]] = node[4] - node[3]
                if len(node) == 7 and node[0] in ("with_alloc", "with_create"):
                    self.heap = True
                    if node[0] == "with_alloc":
                        self.slice_len[node[1]] = node[2]
                for child in node:
                    walk(child)
            elif isinstance(node, dict):
                for child in node.values():
                    walk(child)
        walk([f["body"] for f in program["funcs"]])

    def lit(self, ty, v):
        if ty == "bool":
            return "true" if v else "false"
        if ty in FLOATS:  # the exact bits: no decimal rounding, and an infinity has no literal
            return f"@as({ty}, @bitCast(@as(u{softfloat.width(ty)}, 0x{v:x})))"
        return f"@as({ty}, {v})"

    def runtime(self, bindings, result):
        """A block expression whose operands are runtime values: `var`s whose address is taken, so
        Sema neither folds the operation nor rejects comptime-known illegal behaviour."""
        self.blocks += 1
        n = self.blocks
        names = [f"t{chr(ord('a') + k)}{n}" for k in range(len(bindings))]
        decls = "".join(f"var {name}: {ty} = {init}; _ = &{name}; " for name, (ty, init) in zip(names, bindings))
        return f"(blk{n}: {{ {decls}break :blk{n} {result(*names)}; }})"

    def ext_expr(self, e):
        tag = e[0]
        if tag == "div":
            _, op, ty, a, b, guarded = e
            signed, remainder = ty[0] == "i", op in ("%", "rem", "mod")

            def body(x, y):
                call = f"{x} {op} {y}" if op in ("/", "%") else f"@{op}({x}, {y})"
                if remainder and signed:  # minInt by -1 is unchecked illegal behaviour; the result is 0
                    call = f"(if ({y} == -1) @as({ty}, 0) else {call})"
                conds = []
                if guarded:
                    conds.append(f"{y} == 0")
                    if signed and not remainder:
                        conds.append(f"({x} == {int_range(ty)[0]} and {y} == -1)")
                    if op == "divExact":
                        conds.append(f"@rem({x}, {y}) != 0")
                return f"if ({' or '.join(conds)}) {x} else {call}" if conds else call
            return self.runtime([(ty, self.expr(a)), (ty, self.expr(b))], body)
        if tag == "shift":
            _, op, ty, a, b, guarded = e
            count_ty = shift_type(ty)
            count = f"@as({count_ty}, @intCast({self.expr(b)} % {bits(ty)}))" if guarded else \
                f"@as({count_ty}, @truncate({self.expr(b)}))"

            def body(x, s):
                if op in ("<<", ">>"):
                    return f"{x} {op} {s}"
                if op == "shrExact":
                    return f"@shrExact(({x} >> {s}) << {s}, {s})"
                exact = f"@shlExact({x}, {s})"
                return f"if (({x} << {s}) >> {s} != {x}) {x} else {exact}" if guarded else exact
            return self.runtime([(ty, self.expr(a)), (count_ty, count)], body)
        if tag == "arith":
            return self.runtime([(e[2], self.expr(e[3])), (e[2], self.expr(e[4]))], lambda x, y: f"{x} {e[1]} {y}")
        if tag == "neg":
            return self.runtime([(e[1], self.expr(e[2]))], lambda x: f"-{x}")
        if tag == "conv":
            _, form, source, target, inner = e
            if form == "intcast":
                return self.runtime([(source, self.expr(inner))], lambda x: f"@as({target}, @intCast({x}))")
            return {"widen": f"@as({target}, {self.expr(inner)})",
                    "trunc": f"@as({target}, @truncate({self.expr(inner)}))",
                    "bitcast": f"@as({target}, @bitCast({self.expr(inner)}))"}[form]
        if tag in ("uindex", "usindex"):
            return self.runtime([("usize", self.expr(e[2]))], lambda i: f"{e[1]}[{i}]")
        if tag == "unwrap":
            return self.runtime([(f"?{self.shape['opt']}", e[1])], lambda o: f"{o}.?")
        if tag in ("cunreach", "try"):
            call = f"{e[1]}({', '.join(self.expr(a) for a in e[2])})"
            return f"({call} catch unreachable)" if tag == "cunreach" else f"(try {call})"
        if tag == "gcall":
            args = ", ".join(self.expr(a) for a in e[3])
            return f"gany({args})" if e[1] == "gany" else f"{e[1]}({e[2]}, {args})"
        if tag == "gpair":
            pair = f"(GPair({e[1]}){{ .a = {self.expr(e[3])}, .b = {self.expr(e[4])} }})"
            return f"{pair}.sum()" if e[2] == "sum" else f"{pair}.flip().a"
        if tag in ("grep", "gscale"):
            return f"{tag}({e[1]}, {e[2]}, {self.expr(e[3])})"
        # Float operations run at run time too: on literals Sema would fold them, and the comparison
        # would be of Zig's comptime arithmetic with the reference, not of the model with native code.
        if tag in ("fbin", "fun"):
            fmt = infer_type(e, self.var_types.get, self.shape)
            if tag == "fbin":
                return self.runtime([(fmt, self.expr(e[2])), (fmt, self.expr(e[3]))], lambda x, y: f"{x} {e[1]} {y}")
            return self.runtime([(fmt, self.expr(e[2]))], lambda x: f"-{x}" if e[1] == "neg" else f"@{e[1]}({x})")
        if tag == "i2f":
            return self.runtime([(e[1], self.expr(e[3]))], lambda x: f"@as({e[2]}, @floatFromInt({x}))")
        if tag == "fconv":
            return self.runtime([(e[1], self.expr(e[3]))], lambda x: f"@as({e[2]}, @floatCast({x}))")
        if tag == "f2i":
            _, fmt, ty, inner, guarded = e
            signed = ty[0] == "i"
            low = softfloat.power_of_two(fmt, bits(ty) - 1, 1) if signed else softfloat.zero(fmt)
            high = softfloat.power_of_two(fmt, bits(ty) - signed)
            low_op = ">" if low == softfloat.inf(fmt, 1) else ">="

            def body(x):
                conds = [f"{x} != {x}"]
                if guarded:  # the integer part lies in the type (an unrepresentable bound is an infinity)
                    conds += [f"!(@trunc({x}) {low_op} {self.lit(fmt, low)})", f"!(@trunc({x}) < {self.lit(fmt, high)})"]
                return f"if ({' or '.join(conds)}) @as({ty}, 0) else @as({ty}, @intFromFloat({x}))"
            return self.runtime([(fmt, self.expr(inner))], body)
        if tag == "fbits":
            word = f"u{softfloat.width(e[1])}"
            return self.runtime([(e[1], self.expr(e[2]))], lambda x: f"if ({x} != {x}) @as({word}, 0x"
                                f"{softfloat.qnan(e[1]):x}) else @as({word}, @bitCast({x}))")
        raise ValueError(tag)

    def expr(self, e):
        tag = e[0]
        if tag in EXT_EXPR_TAGS:
            return self.ext_expr(e)
        if tag == "lit":
            return self.lit(e[1], e[2])
        if tag == "var":
            return e[1]
        if tag == "deref":
            return f"{e[1]}.*"
        if tag == "index":
            return f"{e[1]}[({self.expr(e[2])} % {self.shape['len']})]"
        if tag == "sindex":
            return f"{e[1]}[({self.expr(e[2])} % {self.slice_len[e[1]]})]"
        if tag == "orelse":
            return f"({e[1]} orelse {self.expr(e[2])})"
        if tag == "field":
            return f"{e[1]}.{e[2]}"
        if tag == "cmp":
            return f"({self.expr(e[2])} {e[1]} {self.expr(e[3])})"
        if tag == "not":
            return f"!{self.expr(e[1])}"
        if tag == "bin":
            return f"({self.expr(e[2])} {e[1]} {self.expr(e[3])})"
        if tag == "shr":
            return f"({self.expr(e[1])} >> {e[2]})"
        if tag == "mod":
            return f"({self.expr(e[1])} % {e[2]})"
        if tag == "cast":
            inner = self.expr(e[2])
            _, target, form = CASTS[e[1]]
            return {"bitcast": f"@as({target}, @bitCast({inner}))", "widen": f"@as({target}, {inner})",
                    "trunc": f"@as({target}, @truncate({inner}))",
                    "intcast8": f"@as(u8, @intCast({inner} & 0x7f))",
                    "intcast16": f"@as(u16, @intCast({inner} & 0x7fff))"}[form]
        if tag == "call":
            return f"{e[1]}({', '.join(self.expr(a) for a in e[2])})"
        if tag == "catch":
            return f"({e[1]}({', '.join(self.expr(a) for a in e[2])}) catch {self.expr(e[3])})"
        raise ValueError(tag)

    def ptr_arg(self, arg):
        return arg[1] if arg[0] == "pvar" else f"&{arg[1]}"

    def block(self, stmts, indent, refs):
        return [line for s in stmts for line in self.stmt(s, indent, refs)]

    def _uses(self, name, refs):
        return [how for n, how in refs if n == name]

    def decl(self, pad, name, ty, init, refs):
        uses = self._uses(name, refs)
        mutable = any(h in ("write", "addr") for h in uses)
        keyword = "var" if mutable else "const"
        lines = [f"{pad}{keyword} {name}: {ty} = {init};"]
        if not uses:
            lines.append(f"{pad}_ = {name};")
        return lines

    def stmt(self, s, indent, refs):
        pad = "    " * indent
        tag = s[0]
        if tag == "let":
            return self.decl(pad, s[1], s[2], self.expr(s[3]), refs)
        if tag == "unreach_if":
            return [f"{pad}if ({self.expr(s[1])}) unreachable;"]
        if tag in ("with_alloc", "with_create"):
            return self.heap_stmt(s, indent, refs)
        if tag == "let_union":
            return self.decl(pad, s[1], "U", f".{{ .{s[2]} = {self.expr(s[3])} }}", refs)
        if tag == "ptr":
            lines = [f"{pad}const {s[1]} = &{s[2]};"]
            if not self._uses(s[1], refs):
                lines.append(f"{pad}_ = {s[1]};")
            return lines
        if tag == "set":
            return [f"{pad}{s[1]} {s[2]} {self.expr(s[3])};"]
        if tag == "store":
            return [f"{pad}{s[1]}.* {s[2]} {self.expr(s[3])};"]
        if tag == "set_union":
            return [f"{pad}{s[1]} = .{{ .{s[2]} = {self.expr(s[3])} }};"]
        if tag in WIDE_STMT_TAGS:
            return self.wide_stmt(s, indent, refs)
        if tag == "helper":
            if s[1] == "bump":
                return [f"{pad}bump({self.ptr_arg(s[2][0])}, {self.expr(s[2][1])});"]
            return [f"{pad}swap({self.ptr_arg(s[2][0])}, {self.ptr_arg(s[2][1])});"]
        if tag == "if":
            lines = [f"{pad}if ({self.expr(s[1])}) {{"] + self.block(s[2], indent + 1, refs)
            if s[3]:
                lines += [f"{pad}}} else {{"] + self.block(s[3], indent + 1, refs)
            return lines + [f"{pad}}}"]
        if tag == "while":
            return ([f"{pad}{{", f"{pad}    var {s[1]}: u32 = 0;",
                     f"{pad}    while ({s[1]} < {s[2]}) : ({s[1]} += 1) {{"]
                    + self.block(s[3], indent + 2, refs) + [f"{pad}    }}", f"{pad}}}"])
        if tag == "switch":
            lines = [f"{pad}switch ({self.expr(s[1])}) {{"]
            for key, body in s[2]:
                lines += [f"{pad}    {key} => {{"] + self.block(body, indent + 2, refs) + [f"{pad}    }},"]
            lines += [f"{pad}    else => {{"] + self.block(s[3], indent + 2, refs) + [f"{pad}    }},"]
            return lines + [f"{pad}}}"]
        if tag == "switch_union":
            lines = [f"{pad}switch ({s[1]}) {{"]
            for t in ("a", "b"):
                cap, body = s[2][t]
                capture = f" |{cap}|" if self._uses(cap, refs) else ""
                lines += [f"{pad}    .{t} =>{capture} {{"] + self.block(body, indent + 2, refs) + [f"{pad}    }},"]
            return lines + [f"{pad}}}"]
        if tag in ("defer", "errdefer"):
            return [f"{pad}{tag} {{"] + self.block(s[1], indent + 1, refs) + [f"{pad}}}"]
        if tag == "return":
            return [f"{pad}return {self.expr(s[1])};"]
        if tag == "fail":
            return [f"{pad}return error.Fuzz;"]
        if tag == "break":
            return [f"{pad}break;"]
        raise ValueError(tag)

    def heap_stmt(self, s, indent, refs):
        """An allocation from the program's FixedBufferAllocator: a failed one returns `fail`; the
        body is a block of its own (its defers run before an `end` free)."""
        tag, name, what, init, mode, fail, body = s
        pad = "    " * indent
        gpa = "fuzz_fba.allocator()"
        if tag == "with_alloc":
            get, free = f"alloc({self.shape['elem']}, {what})", f"{gpa}.free({name});"
            fill = f"@memset({name}, {self.expr(init)});"
        else:
            get, free, fill = f"create({what})", f"{gpa}.destroy({name});", f"{name}.* = {self.expr(init)};"
        lines = [f"{pad}{{", f"{pad}    const {name} = {gpa}.{get} catch return @as(u32, {fail});"]
        if mode == "defer":
            lines.append(f"{pad}    defer {free}")
        lines += [f"{pad}    {fill}", f"{pad}    {{"] + self.block(body, indent + 2, refs) + [f"{pad}    }}"]
        if mode == "end" and not _block_exits(body):
            lines.append(f"{pad}    {free}")
        return lines + [f"{pad}}}"]

    def wide_stmt(self, s, indent, refs):
        pad = "    " * indent
        tag = s[0]
        elem, length, opt = self.shape["elem"], self.shape["len"], self.shape["opt"]
        if tag == "let_array":
            return self.decl(pad, s[1], f"[{length}]{elem}", ".{ " + ", ".join(self.expr(e) for e in s[2]) + " }", refs)
        if tag in ("arr_set", "sstore"):
            length = length if tag == "arr_set" else self.slice_len[s[1]]
            return [f"{pad}{s[1]}[({self.expr(s[2])} % {length})] {s[3]} {self.expr(s[4])};"]
        if tag == "ptr_elem":
            lines = [f"{pad}const {s[1]} = &{s[2]}[({self.expr(s[3])} % {length})];"]
        elif tag == "ptr_field":
            lines = [f"{pad}const {s[1]} = &{s[2]}.{s[3]};"]
        elif tag == "let_slice":
            return self.decl(pad, s[1], f"[]{elem}", f"{s[2]}[{s[3]}..{s[4]}]", refs)
        elif tag == "for_slice":
            capture = s[2] if self._uses(s[2], refs) else "_"
            return ([f"{pad}for ({s[1]}) |{capture}| {{"] + self.block(s[3], indent + 1, refs) + [f"{pad}}}"])
        elif tag == "let_opt":
            return self.decl(pad, s[1], f"?{opt}", f"if ({self.expr(s[2])}) {self.expr(s[3])} else null", refs)
        elif tag == "set_opt":
            return [f"{pad}{s[1]} = if ({self.expr(s[2])}) {self.expr(s[3])} else null;"]
        elif tag == "if_opt":
            capture = s[2] if self._uses(s[2], refs) else "_"
            lines = [f"{pad}if ({s[1]}) |{capture}| {{"] + self.block(s[3], indent + 1, refs)
            if s[4]:
                lines += [f"{pad}}} else {{"] + self.block(s[4], indent + 1, refs)
            return lines + [f"{pad}}}"]
        elif tag == "let_struct":
            return self.decl(pad, s[1], "P", f".{{ .x = {self.expr(s[2])}, .y = {self.expr(s[3])} }}", refs)
        elif tag == "set_field":
            return [f"{pad}{s[1]}.{s[2]} {s[3]} {self.expr(s[4])};"]
        elif tag == "copy_struct":
            return self.decl(pad, s[1], "P", s[2], refs)
        elif tag == "bump_struct":
            return [f"{pad}bumpP(&{s[1]}, {self.expr(s[2])});"]
        else:
            raise ValueError(tag)
        if not self._uses(s[1], refs):
            lines.append(f"{pad}_ = {s[1]};")
        return lines

    def function(self, f):
        refs = []
        _refs(f["body"], refs)
        _refs(f["ret"], refs)
        params = ", ".join(f"{n}: {t}" for n, t in f["params"])
        result = "FuzzError!u32" if f["err"] else "u32"
        lines = [f"fn {f['name']}({params}) {result} {{"]
        for name, _ in f["params"]:
            if not self._uses(name, refs):
                lines.append(f"    _ = {name};")
        lines += self.block(f["body"], 1, refs)
        lines += [f"    return {self.expr(f['ret'])};", "}", ""]
        return lines

    def source(self, module, expected):
        program = self.program
        profile = program.get("profile", "core")
        wide, ext, fields = profile != "core", is_ext(program), self.shape["fields"]
        lines = [f"// Generated by tests/roadmap/fuzz/zig_gen.py from seed {program['seed']}"
                 + ("" if not wide else f" ({profile} profile)") + "; do not edit.",
                 'const std = @import("std");', "",
                 "const U = union(enum) { a: u32, b: i32 };",
                 f"const FuzzError = {self.error_set()};", ""]
        if wide:
            lines += [f"const P = struct {{ x: {fields['x']}, y: {fields['y']} }};", ""]
        for g in program["globals"]:
            lines.append(f"var {g['name']}: {g['ty']} = {g['init']};")
        if self.heap:
            # A buffer aligned for every type, so allocation offsets do not depend on its address. The
            # alignment must be the type's own: the AIR export does not record a declared `align(N)`,
            # so the model places `[N]u8 align(16)` at any address (`collectGlobals`, Air2Lean/Emit.lean),
            # and a pointer constant of a less aligned type (`&fuzz_buf` as bytes) caps it. `entry`
            # therefore casts the pointer at run time.
            lines += [f"var fuzz_buf: [{FBA_BYTES // 16}]u128 = undefined;",
                      "var fuzz_fba: std.heap.FixedBufferAllocator = .{ .end_index = 0, .buffer = &.{} };"]
        lines += ["", "fn bump(p: *u32, d: u32) void {", "    p.* +%= d;", "}", "",
                  "fn swap(a: *u32, b: *u32) void {", "    const t = a.*;", "    a.* = b.*;",
                  "    b.* = t;", "}", ""]
        if wide:
            lines += ["fn bumpP(p: *P, d: u32) void {"] + [f"    p.{f} +%= {self.delta(fields[f])};" for f in "xy"] \
                + ["}", ""]
        if ext:
            lines += GENERIC_SOURCE
        lines += self.lang_source()
        for f in program["funcs"]:
            lines += self.function(f)
        if ext:
            return "\n".join(lines + self.entry() + ["}", "", "comptime {", "    _ = &entry;", "}", ""])
        lines += self.entry()
        lines += ["}", "", "comptime {", "    _ = &entry;", "}", "",
                  f'test "{module}" {{']
        for (a, b), value in zip(INPUTS, expected):
            lines.append(f"    try std.testing.expectEqual(@as(u32, {value}), entry({a}, {b}));")
        lines += ["}", ""]
        return "\n".join(lines)

    def error_set(self):
        return "error{Fuzz}"

    def lang_source(self):
        return []

    @staticmethod
    def as_u32(ty, value):
        """`value` of the integer type `ty` as the u32 of its low 32 bits (two's complement)."""
        if ty == "u32":
            return value
        unsigned = f"@as(u{bits(ty)}, @bitCast({value}))" if ty[0] == "i" else value
        if bits(ty) == 32:
            return unsigned
        return f"@as(u32, @truncate({unsigned}))" if bits(ty) > 32 else f"@as(u32, {unsigned})"

    @staticmethod
    def delta(ty):
        """`bumpP`'s u32 step as a field's type: truncated or zero-extended, then reinterpreted."""
        if ty == "u32":
            return "d"
        if bits(ty) > 32:
            return f"@as({ty}, d)"
        low = "d" if bits(ty) == 32 else f"@as(u{bits(ty)}, @truncate(d))"
        return f"@as({ty}, @bitCast({low}))" if ty[0] == "i" else low

    def entry(self):
        """`entry` up to its closing brace: reset the program's state, run `work`, fold in the globals."""
        program = self.program
        lines = ["pub fn entry(a: u32, b: u32) u32 {"]
        if self.heap:
            lines += [f"    var fuzz_base: *[{FBA_BYTES // 16}]u128 = &fuzz_buf;", "    _ = &fuzz_base;",
                      "    fuzz_fba = .{ .end_index = 0, .buffer = @as([*]u8, @ptrCast(fuzz_base))"
                      f"[0..{FBA_BYTES}] }};"]
        for g in program["globals"]:
            lines.append(f"    {g['name']} = {g['init']};")
        if program["globals"]:
            lines.append("    var r = work(a, b);")
            for g in program["globals"]:
                lines.append(f"    r ^= {self.as_u32(g['ty'], g['name'])};")
            lines.append("    return r;")
        else:
            lines.append("    return work(a, b);")
        return lines

    def std_filters(self):
        """The std code the translation includes beside the module's own functions, as name prefixes: the
        translated allocator (docs/allocator-model.md) when the program allocates."""
        if not self.heap:
            return []
        arena = ARENA_FILTERS.get(self.zig, "heap.ArenaAllocator").split(",") if self.arena else []
        return ["heap.FixedBufferAllocator", *arena, "mem.", "math.", "debug.assert"]

    def translate_args(self, module):
        """The `scripts/translate.sh` options of the program."""
        filters = self.std_filters()
        return (["--filter", ",".join([f"{module}.", *filters]), "--closure", f"{module}.*"] if filters else []) \
            + (["--allocator-model", "translated"] if self.heap else [])

    def driver_run(self):
        """`driver`'s `report(kind)`, which prints a panic, and `run()`, which runs the inputs from `next`."""
        return ["fn report(kind: []const u8) noreturn {",
                '    std.debug.print("FUZZ {d} panic {s}\\n", .{ next - 1, kind });', "    run();", "}", "",
                "fn run() noreturn {", "    while (next < rows.len) {", "        const row = rows[next];",
                "        next += 1;", "        const value = fuzz.entry(row[0], row[1]);",
                '        std.debug.print("FUZZ {d} ok {d}\\n", .{ next - 1, value });', "    }",
                "    std.process.exit(0);", "}"]

    def driver(self, module):
        """The native harness of an ext program: a root file that runs every input and prints one
        outcome line each. Its panic handler prints the safety check's name and goes on with the
        next input (the abandoned frames stay on the stack; `entry` resets all state). It starts at
        the input its first argument names (default 0) and prints `FUZZSTART <input>` first, so a
        crash restarts it after the input that crashed (`harness`) and a harness that died before
        it ran an input is told apart from one that crashed at that input. Zig 0.16 and later pass
        the arguments to `main` (`std.process.Init.Minimal`); older versions keep them in
        `std.os.argv`."""
        rows = ", ".join(f".{{ {a}, {b} }}" for a, b in inputs_of(self.program))
        lines = ["// Generated by tests/roadmap/fuzz/zig_gen.py; do not edit.", 'const std = @import("std");',
                 f'const fuzz = @import("{module}.zig");', "", f"const rows = [_][2]u32{{ {rows} }};",
                 "var next: usize = 0;", "", *self.driver_run(), "",
                 "fn begin(argv: anytype) noreturn {",
                 "    if (argv.len > 1) next = std.fmt.parseInt(usize, std.mem.span(argv[1]), 10) catch std.process.exit(2);",
                 '    std.debug.print("FUZZSTART {d}\\n", .{next});', "    run();", "}", "",
                 'pub const main = if (@hasDecl(std.process, "Init")) mainArgs else mainArgv;',
                 "fn mainArgs(init: std.process.Init.Minimal) void {", "    begin(init.args.vector);", "}",
                 "fn mainArgv() void {", "    begin(std.os.argv);", "}", "",
                 "pub const panic = struct {"]
        for name, params in PANIC_MEMBERS:
            lines += [f"    pub fn {name}({params}) noreturn {{", f'        report("{name}");', "    }"]
        return "\n".join(lines + ["};", ""])


# Every member of `std.builtin.panic` of Zig 0.14.1 to 0.17.1 (as tests/diff/common.zig): a version
# looks up only its own. `call` is `@panic`.
PANIC_MEMBERS = (
    ("call", "_: []const u8, _: ?usize"), ("sentinelMismatch", "_: anytype, _: anytype"),
    ("unwrapError", "_: anyerror"), ("outOfBounds", "_: usize, _: usize"),
    ("startGreaterThanEnd", "_: usize, _: usize"), ("inactiveUnionField", "_: anytype, _: anytype"),
    ("sliceCastLenRemainder", "_: usize"), ("unexpectedErrorCode", "_: anyerror")) + tuple(
    (name, "") for name in (
        "reachedUnreachable", "unwrapNull", "castToNull", "incorrectAlignment", "invalidErrorCode",
        "integerOutOfBounds", "integerOverflow", "shlOverflow", "shrOverflow", "divideByZero",
        "exactDivisionRemainder", "integerPartOutOfBounds", "corruptSwitch", "shiftRhsTooBig", "invalidEnumValue",
        "forLenMismatch", "copyLenMismatch", "memcpyAlias", "noreturnReturned", "castTruncatedData",
        "negativeToUnsigned", "memcpyLenMismatch", "loadUninstantiableType"))

GENERIC_SOURCE = """\
fn gsel(comptime T: type, t: bool, a: T, b: T) T {
    return if (t) a else b;
}

fn gmix(comptime T: type, a: T, b: T) T {
    return (a *% b) +% a;
}

fn gany(a: anytype) @TypeOf(a) {
    return a *% a;
}

fn grep(comptime T: type, comptime d: u8, a: T) T {
    var r = a;
    inline for (0..d) |_| {
        r = (r *% a) +% a;
    }
    return r;
}

fn gscale(comptime T: type, comptime d: comptime_int, a: T) T {
    return a *% d;
}

fn GPair(comptime T: type) type {
    return struct {
        a: T,
        b: T,

        fn sum(p: @This()) T {
            return p.a +% p.b;
        }

        fn flip(p: @This()) @This() {
            return .{ .a = p.b, .b = p.a };
        }
    };
}
""".splitlines()


# --- lang profile ------------------------------------------------------------------------
#
# Every lang construct is a statement or expression node of its own, checked, evaluated and
# rendered by the subclasses below; the base classes call them through `lang_*` hooks. Operands
# of an operation with a safety check are run-time values (`Renderer.runtime`), as in ext.

REC_SOURCE = """\
fn rec(comptime T: type, n: u32, x: T) T {
    if (n == 0) return x;
    return rec(T, n - 1, (x *% x) -% x);
}

fn even(n: u32) bool {
    if (n == 0) return true;
    return odd(n - 1);
}

fn odd(n: u32) bool {
    if (n == 0) return false;
    return even(n - 1);
}

fn rdown(n: u32, k: u32) FuzzError!u32 {
    if (n == k) return error.Fuzz;
    if (n == 0) return 1;
    return (try rdown(n - 1, k)) +% n;
}
""".splitlines()


def lang_shape_ok(shape):
    """The lang profile's own types (`types` of the program, beside the ext ones)."""
    packed, vec, tup, mat, bun = (shape[k] for k in ("packed", "vec", "tuple", "mat", "bunion"))
    return (sorted(packed) == ["a", "c"] and all(is_int(t) and t not in SCALARS for t in packed.values())
            and bits(packed["a"]) + bits(packed["c"]) + 1 <= 63
            and sorted(vec) == ["elem", "len"] and is_int(vec["elem"]) and isinstance(vec["len"], int)
            and not isinstance(vec["len"], bool) and 2 <= vec["len"] <= 6
            and isinstance(tup, list) and len(tup) == 2 and all(is_int(t) for t in tup)
            and sorted(mat) == ["cols", "rows"] and all(isinstance(mat[k], int) and not isinstance(mat[k], bool)
                                                        and 1 <= mat[k] <= 3 for k in mat)
            and sorted(bun) == ["a", "b"] and all(is_int(t) for t in bun.values()) and bun["a"] != bun["b"]
            and isinstance(shape["sarr"], int) and not isinstance(shape["sarr"], bool) and 1 <= shape["sarr"] <= 4)


def packed_bits(shape):
    return bits(shape["packed"]["a"]) + 1 + bits(shape["packed"]["c"])


def lang_infer(e, name_type, shape):
    tag = e[0]
    if tag == "pfield":
        return "bool" if e[2] == "b" else shape["packed"][e[2]]
    if tag in ("pbits", "catch_sw", "eu_val", "rdown", "fpcall", "sslice", "iabs"):
        return "u32"
    if tag in ("vreduce", "vlane"):
        return shape["vec"]["elem"]
    if tag in ("vall", "reven"):
        return "bool"
    if tag in VEC_TAGS:
        return "@V"
    if tag in ENUM_TAGS:
        return "@E"
    if tag == "titem":
        return shape["tuple"][e[2]]
    if tag == "ovf":
        return e[2] if e[5] == 0 else "u32"
    if tag == "eint":
        return "u8"
    if tag == "rcall":
        return e[1]
    if tag in ("mindex", "rindex"):
        return shape["elem"]
    if tag == "lblk":
        return infer_type(e[2], name_type, shape)
    if tag == "bitop":
        return "u32" if e[1] in ("popCount", "clz", "ctz") else e[2]
    if tag in ("sat", "minmax"):
        return e[2]
    if tag in ("optp_deref", "aload"):
        return name_type(e[1])
    if tag == "bfield":
        return shape["bunion"][e[2]]
    if tag == "sindex0":
        return "u8"
    if tag in MEM_EXPR_TAGS and "mu" in shape:
        if tag == "ufield":
            return shape["mu"][e[2]]
        if tag == "xread":
            return XU_MEMBERS[e[2]][0]
        if tag == "pread":
            return pu_type(shape, e[2])
        return "bool" if tag == "uis" else "u8"  # msk
    if tag == "tl":
        return "u32"
    raise TypeError_("infer")


def pu_type(shape, field):
    """The type of a field of `const PU = packed union { x: uN, y: iN };`."""
    return f"{'u' if field == 'x' else 'i'}{shape['pu']}"


def lang_var_types(node, types, shape):
    tag = node[0]
    if tag == "ptr_pfield" and len(node) == 4:
        types[node[1]] = shape["packed"].get(node[3])
    elif tag == "ptr_titem" and len(node) == 4 and node[3] in (0, 1):
        types[node[1]] = shape["tuple"][node[3]]
    elif tag == "atomic_rmw" and len(node) == 6:
        types[node[1]] = types.get(node[4])
    elif tag == "cmpxchg" and len(node) == 6:
        types[node[1]] = types.get(node[2])
    elif tag == "let_optp" and len(node) == 4:
        types[node[1]] = types.get(node[3])
    elif tag == "if_optp" and len(node) == 5:
        types[node[2]] = types.get(node[1])
    elif tag == "for_mat" and len(node) == 4:
        types[node[2]] = shape["elem"]
    elif tag == "fptr_u" and len(node) == 4:
        types[node[1]] = shape["mu"].get(node[3])
    elif tag == "xptr" and len(node) == 5 and node[3] in XU_MEMBERS:
        types[node[1]] = XU_MEMBERS[node[3]][0]
    elif tag == "sw_u" and len(node) == 3 and len(node[2]) == 3:
        for field, arm in zip("ab", node[2]):
            types[arm[0]] = shape["mu"][field]
    elif tag == "par" and len(node) == 5:
        types[node[1]] = "u32"
        for task in node[4]:
            types.update({name: ty for name, ty, _ in task["args"]})
    elif tag in CONC_LOCALS or tag == "c_ptr":
        types[node[1]] = node[2]


def _breaks_to(node, label):
    if isinstance(node, list):
        return node == ["break_blk", label] or any(_breaks_to(child, label) for child in node)
    if isinstance(node, dict):  # the arms of a `switch_union`
        return any(_breaks_to(child, label) for child in node.values())
    return False


def lang_exits(stmt):
    tag = stmt[0]
    if tag == "switch_enum":
        return all(_block_exits(body) for _, body in stmt[2])
    if tag == "switch2":
        return all(_block_exits(body) for _, body in stmt[2]) and _block_exits(stmt[3])
    if tag == "if_optp":
        return bool(stmt[3]) and bool(stmt[4]) and _block_exits(stmt[3]) and _block_exits(stmt[4])
    if tag == "with_arena":
        return _block_exits(stmt[5])
    if tag == "lblock":  # noreturn unless something breaks out of it
        return _block_exits(stmt[2]) and not _breaks_to(stmt[2], stmt[1])
    if tag == "sw_u":
        return all(_block_exits(body) for body in lang_bodies(stmt))
    return False


def lang_bodies(s):
    tag = s[0]
    if tag in ("switch_enum", "switch2"):
        return [body for _, body in s[2]] + ([s[3]] if tag == "switch2" else [])
    if tag == "for_mat":
        return [s[3]]
    if tag == "lblock":
        return [s[2]]
    if tag == "if_optp":
        return [s[3], s[4]]
    if tag == "sw_u":  # the `a` and `b` arms (capture, body), then the `n` arm's body
        return [s[2][0][1], s[2][1][1], s[2][2]]
    if tag == "with_arena":
        return [s[5]]
    raise ValueError(f"lang_bodies: {tag} is not a compound statement")


def lang_features(program):
    body = json.dumps(program["funcs"])
    found = set()
    for feature, tags in (("packed", ("let_packed",)), ("vector", ("let_vec", "vsplat")), ("tuple", ("let_tuple",)),
                          ("enum", ("let_enum", "efrom")), ("errset", ("fail2", "catch_sw", "eu_val")),
                          ("recursion", ("rcall", "reven", "rdown")), ("multidim", ("let_mat",)),
                          ("labels", ("continue", "break_to", "continue_to", "break_blk", "lblk")),
                          ("bitops", ("bitop", "sat", "minmax", "iabs")), ("optptr", ("let_optp",)),
                          ("bare_union", ("let_bunion",)), ("memcpy", ("memcpy", "memset")), ("fnptr", ("fpcall",)),
                          ("sentinel", ("let_sarr",)), ("arena", ("with_arena",)),
                          ("atomic", ("atomic_rmw", "atomic_store", "cmpxchg", "aload")),
                          ("switch_items", ("switch2", "switch_enum")), ("overflow", ("ovf",))):
        if any(f'["{tag}"' in body for tag in tags):
            found.add(feature)
    return found


class LangGen(Gen):
    rmw_orders, load_orders = RMW_ORDERS, LOAD_ORDERS  # the orderings a program draws from

    def draw_shape(self):
        shape = super().draw_shape()
        rng = self.rng
        narrow = []
        while len(narrow) < 2:
            ty = f"{rng.choice('ui')}{rng.randint(1, 31)}"
            if ty not in SCALARS:
                narrow.append(ty)
        ints = shape["ints"]
        a, b = rng.sample(ints + ["u32", "i32", "u8"], 2)
        shape.update({"packed": {"a": narrow[0], "c": narrow[1]},
                      "vec": {"len": rng.randint(2, 6), "elem": rng.choice(ints + ["u32", "u8"])},
                      "tuple": [rng.choice(ints + ["u32"]), rng.choice(ints + ["i32"])],
                      "mat": {"rows": rng.randint(1, 3), "cols": rng.randint(1, 3)},
                      "bunion": {"a": a, "b": b}, "sarr": rng.randint(1, 4)})
        return shape

    def global_decl(self, k):
        ty = self.rng.choice(("u32", "i32") + LANG_GLOBAL_TYPES)
        return {"name": f"g{k}", "ty": ty, "init": self.int_lit(ty)[2]}

    def extra_scope(self):
        return {"packeds": [], "vecs": [], "tuples": [], "enums": [], "eus": [], "mats": [], "rows": [], "optps": {},
                "bunions": [], "sarrs": []}

    def function(self, name, params, err):
        self.loops, self.lblocks = [], []
        return super().function(name, params, err)

    def lang_kinds(self, depth):
        kinds = ["let_packed", "let_vec", "let_tuple", "let_enum", "let_mat", "let_optp", "let_bunion", "let_sarr",
                 "let_eu", "set_pfield", "ptr_pfield", "set_pbits", "set_vec", "set_lane", "set_titem", "ptr_titem",
                 "set_enum", "mat_set", "ptr_row", "row_set", "set_bunion", "memcpy", "memset", "sarr_set",
                 "atomic_rmw", "atomic_store", "cmpxchg",
                 # arrays and slices again: they are diluted among the lang kinds, and @memcpy needs arrays
                 "let_array", "memcpy", "let_slice"]
        if depth < 3:
            kinds += ["switch_enum", "for_mat", "lblock", "if_optp", "with_arena", "switch2", "for_slice"]
        return kinds

    def block(self, depth, loop, allow_exit, in_defer=False, keep_scope=False):
        rng = self.rng
        saved = None if keep_scope else copy.deepcopy(self.scope)
        stmts = [self.stmt(depth, loop, in_defer) for _ in range(rng.randint(1, 3 if depth else 5))]
        if allow_exit and not in_defer and rng.random() < 0.35:
            choices = [["return", self.expr("u32", 2)]]
            if loop:
                choices += [["break"], ["continue"]]
            choices += [["break_to", n] for n in self.loops] + [["continue_to", n] for n in self.loops]
            choices += [["break_blk", n] for n in self.lblocks] * 2
            if self.err:
                choices += [["fail"], ["fail"], ["fail2"]]
            stmts.append(rng.choice(choices))
        if saved is not None:
            self.scope = saved
        return stmts

    def s_while(self, depth, loop, in_defer):
        name = self.fresh("lp")
        self.scope["vals"][name] = "u32"
        self.loops.append(name)
        body = self.block(depth + 1, True, True)
        self.loops.pop()
        del self.scope["vals"][name]
        return ["while", name, self.rng.randint(0, MAX_LOOP), body]

    def s_defer(self, depth, loop, in_defer, tag="defer"):
        saved, (self.loops, self.lblocks) = (self.loops, self.lblocks), ([], [])
        built = super().s_defer(depth, loop, in_defer, tag)
        self.loops, self.lblocks = saved
        return built

    # statements -----------------------------------------------------------------------------
    def _pick(self, key):
        names = self.scope[key]
        return self.rng.choice(sorted(names)) if names else None

    def s_let_packed(self, depth, loop, in_defer):
        name, p = self.fresh("pk"), self.shape["packed"]
        built = ["let_packed", name, self.expr(p["a"], 2), self.expr("bool", 2), self.expr(p["c"], 2)]
        self.scope["packeds"].append(name)
        return built

    def s_set_pfield(self, depth, loop, in_defer):
        name = self._pick("packeds")
        if name is None:
            return None
        field = self.rng.choice("abc")
        ty = "bool" if field == "b" else self.shape["packed"][field]
        return ["set_pfield", name, field, "=" if field == "b" else self.rng.choice(["=", "+%="]), self.expr(ty, 2)]

    def s_ptr_pfield(self, depth, loop, in_defer):
        source = self._pick("packeds")
        if source is None:
            return None
        field, name = self.rng.choice("ac"), self.fresh("q")
        self.scope["ptrs"][name] = self.shape["packed"][field]
        return ["ptr_pfield", name, source, field]

    def s_set_pbits(self, depth, loop, in_defer):
        name = self._pick("packeds")
        return None if name is None else ["set_pbits", name, self.expr("u32", 2)]

    def vexpr(self, depth):
        rng = self.rng
        options = ["vsplat"] + ["vvar", "vvar"] * bool(self.scope["vecs"]) + ["vbin", "vbin"] * (depth > 0)
        kind = rng.choice(options)
        elem = self.shape["vec"]["elem"]
        if kind == "vvar":
            return ["vvar", self._pick("vecs")]
        if kind == "vsplat":
            return ["vsplat", self.expr(elem, depth - 1)]
        ops = ["+%", "-%", "*%"] + (["^", "&", "|"] if elem[0] == "u" else [])
        return ["vbin", rng.choice(ops), self.vexpr(depth - 1), self.vexpr(depth - 1)]

    def s_let_vec(self, depth, loop, in_defer):
        name, vec = self.fresh("vc"), self.shape["vec"]
        built = ["let_vec", name, [self.expr(vec["elem"], 1) for _ in range(vec["len"])]]
        self.scope["vecs"].append(name)
        return built

    def s_set_vec(self, depth, loop, in_defer):
        name = self._pick("vecs")
        return None if name is None else ["set_vec", name, self.vexpr(2)]

    def s_set_lane(self, depth, loop, in_defer):
        name, vec = self._pick("vecs"), self.shape["vec"]
        return None if name is None else ["set_lane", name, self.rng.randrange(vec["len"]), self.expr(vec["elem"], 2)]

    def s_let_tuple(self, depth, loop, in_defer):
        name, tup = self.fresh("tu"), self.shape["tuple"]
        built = ["let_tuple", name, self.expr(tup[0], 2), self.expr(tup[1], 2)]
        self.scope["tuples"].append(name)
        return built

    def s_set_titem(self, depth, loop, in_defer):
        name = self._pick("tuples")
        if name is None:
            return None
        k = self.rng.randrange(2)
        return ["set_titem", name, k, self.rng.choice(["=", "+%="]), self.expr(self.shape["tuple"][k], 2)]

    def s_ptr_titem(self, depth, loop, in_defer):
        source = self._pick("tuples")
        if source is None:
            return None
        k, name = self.rng.randrange(2), self.fresh("q")
        self.scope["ptrs"][name] = self.shape["tuple"][k]
        return ["ptr_titem", name, source, k]

    def eexpr(self, depth):
        rng = self.rng
        options = ["elit"] + ["evar", "evar"] * bool(self.scope["enums"]) + ["efrom", "efrom"] * (depth > 0)
        kind = rng.choice(options)
        if kind == "elit":
            return ["elit", rng.choice(sorted(ENUM_VALUES))]
        if kind == "evar":
            return ["evar", self._pick("enums")]
        return ["efrom", self.expr("u8", depth - 1), rng.random() < 0.6]

    def s_let_enum(self, depth, loop, in_defer):
        name = self.fresh("en")
        built = ["let_enum", name, self.eexpr(2)]
        self.scope["enums"].append(name)
        return built

    def s_set_enum(self, depth, loop, in_defer):
        name = self._pick("enums")
        return None if name is None else ["set_enum", name, self.eexpr(2)]

    def s_switch_enum(self, depth, loop, in_defer):
        name = self._pick("enums")
        if name is None:
            return None
        tags = sorted(ENUM_VALUES)
        self.rng.shuffle(tags)
        cuts = sorted(self.rng.sample(range(1, 4), self.rng.randint(0, 3)))
        groups = [tags[i:j] for i, j in zip([0] + cuts, cuts + [4])]
        prongs = [[sorted(g), self.block(depth + 1, loop, k < len(groups) - 1)] for k, g in enumerate(groups)]
        return ["switch_enum", name, prongs]

    def s_let_eu(self, depth, loop, in_defer):
        if not self.callable(True):
            return None
        f, name = self.rng.choice(self.callable(True)), self.fresh("eu")
        built = ["let_eu", name, f["name"], [self.expr(t, 1) for _, t in f["params"]]]
        self.scope["eus"].append(name)
        return built

    def s_let_mat(self, depth, loop, in_defer):
        name, mat = self.fresh("mt"), self.shape["mat"]
        rows = [[self.expr(self.elem, 1) for _ in range(mat["cols"])] for _ in range(mat["rows"])]
        self.scope["mats"].append(name)
        return ["let_mat", name, rows]

    def s_mat_set(self, depth, loop, in_defer):
        name = self._pick("mats")
        return None if name is None else ["mat_set", name, self.index(), self.index(), self.rng.choice(["=", "+%="]),
                                          self.expr(self.elem, 2)]

    def s_ptr_row(self, depth, loop, in_defer):
        source = self._pick("mats")
        if source is None:
            return None
        name = self.fresh("rw")
        self.scope["rows"].append(name)
        return ["ptr_row", name, source, self.index()]

    def s_row_set(self, depth, loop, in_defer):
        name = self._pick("rows")
        return None if name is None else ["row_set", name, self.index(), self.rng.choice(["=", "+%="]),
                                          self.expr(self.elem, 2)]

    def s_for_mat(self, depth, loop, in_defer):
        source = self._pick("mats")
        if source is None:
            return None
        cap = self.fresh("e")
        self.scope["vals"][cap] = self.elem
        body = self.block(depth + 1, True, True)
        del self.scope["vals"][cap]
        return ["for_mat", source, cap, body]

    def s_lblock(self, depth, loop, in_defer):
        label = self.fresh("lb")
        self.lblocks.append(label)
        body = self.block(depth + 1, loop, True)
        self.lblocks.pop()
        if _block_exits(body) and not _breaks_to(body, label):
            body[-1] = ["break_blk", label]  # a block that never completes would make the code after it unreachable
        return ["lblock", label, body]

    def atomic_targets(self, ty=None):
        return sorted(n for n, t in self.scope["muts"].items() if t in ATOMIC_TYPES and (ty is None or t == ty))

    def s_let_optp(self, depth, loop, in_defer):
        targets = sorted(n for n, t in self.scope["muts"].items() if is_int(t))
        if not targets:
            return None
        name, target = self.fresh("op"), self.rng.choice(targets)
        built = ["let_optp", name, self.expr("bool", 2), target]
        self.scope["optps"][name] = self.scope["muts"][target]
        return built

    def s_if_optp(self, depth, loop, in_defer):
        name = self._pick("optps")
        if name is None:
            return None
        cap = self.fresh("q")
        self.scope["ptrs"][cap] = self.scope["optps"][name]
        then = self.block(depth + 1, loop, True)
        del self.scope["ptrs"][cap]
        other = self.block(depth + 1, loop, False) if self.rng.random() < 0.6 else []
        return ["if_optp", name, cap, then, other]

    def s_let_bunion(self, depth, loop, in_defer):
        name, tag = self.fresh("bu"), self.rng.choice("ab")
        built = ["let_bunion", name, tag, self.expr(self.shape["bunion"][tag], 2)]
        self.scope["bunions"].append(name)
        return built

    def s_set_bunion(self, depth, loop, in_defer):
        name, tag = self._pick("bunions"), self.rng.choice("ab")
        return None if name is None else ["set_bunion", name, tag, self.expr(self.shape["bunion"][tag], 2)]

    def s_memcpy(self, depth, loop, in_defer):
        if not self.scope["arrays"]:
            return None
        rng, length = self.rng, self.alen
        n = rng.randint(0, length)
        return ["memcpy", rng.choice(self.scope["arrays"]), rng.randint(0, length - n), rng.choice(self.scope["arrays"]),
                rng.randint(0, length - n), n]

    def s_memset(self, depth, loop, in_defer):
        if not self.scope["arrays"]:
            return None
        lo = self.rng.randint(0, self.alen)
        return ["memset", self.rng.choice(self.scope["arrays"]), lo, self.rng.randint(lo, self.alen),
                self.expr(self.elem, 2)]

    def s_let_sarr(self, depth, loop, in_defer):
        name = self.fresh("sa")
        built = ["let_sarr", name, [self.expr("u8", 1) for _ in range(self.shape["sarr"])]]
        self.scope["sarrs"].append(name)
        return built

    def s_sarr_set(self, depth, loop, in_defer):
        name = self._pick("sarrs")
        return None if name is None else ["sarr_set", name, self.index(), self.rng.choice(["=", "+%="]),
                                          self.expr("u8", 2)]

    def s_with_arena(self, depth, loop, in_defer):
        name, count = self.fresh("ha"), self.rng.randint(1, 5)
        built = ["with_arena", name, count, self.expr(self.elem, 1), self.rng.choice([0, 77])]
        self.scope["slices"][name] = count
        built.append(self.block(depth + 1, loop, False))
        del self.scope["slices"][name]
        return built

    def s_atomic_rmw(self, depth, loop, in_defer):
        targets = self.atomic_targets()
        if not targets:
            return None
        rng = self.rng
        target, name = rng.choice(targets), self.fresh("ar")
        ty = self.scope["muts"][target]
        built = ["atomic_rmw", name, rng.choice(RMW_OPS), rng.choice(self.rmw_orders), target, self.expr(ty, 2)]
        self.scope["vals"][name] = ty
        return built

    def s_atomic_store(self, depth, loop, in_defer):
        targets = self.atomic_targets()
        if not targets:
            return None
        target = self.rng.choice(targets)
        return ["atomic_store", target, self.rng.choice(STORE_ORDERS),
                self.expr(self.scope["muts"][target], 2)]

    def s_cmpxchg(self, depth, loop, in_defer):
        targets = self.atomic_targets()
        if not targets:
            return None
        target, name = self.rng.choice(targets), self.fresh("cx")
        ty = self.scope["muts"][target]
        expected = ["var", target] if self.rng.random() < 0.5 else self.expr(ty, 1)
        built = ["cmpxchg", name, target, expected, self.expr(ty, 2), self.expr(ty, 1)]
        self.scope["vals"][name] = ty
        return built

    def s_switch2(self, depth, loop, in_defer):
        rng, covered, prongs = self.rng, set(), []
        pool = [0, 1, 2, 3, 7, 8, 100, 127, 128, 200, 254, 255]
        for _ in range(rng.randint(1, 3)):
            items = []
            for _ in range(rng.randint(1, 2)):
                for _ in range(5):
                    lo = rng.choice(pool)
                    hi = lo if rng.random() < 0.5 else min(255, lo + rng.randint(1, 8))
                    if hi > lo and not covered.intersection(range(lo, hi + 1)):
                        items.append(["range", lo, hi])
                    elif hi == lo and lo not in covered:
                        items.append(lo)
                    else:
                        continue
                    covered.update(range(lo, hi + 1))
                    break
            if items:
                prongs.append([items, self.block(depth + 1, loop, True)])
        if not prongs:
            return None
        return ["switch2", self.expr("u8", 2), prongs, self.block(depth + 1, loop, False)]

    # expressions ----------------------------------------------------------------------------
    def lang_expr(self, ty, depth):
        rng, sc, shape = self.rng, self.scope, self.shape
        sub = depth - 1
        kinds = []
        if sc["packeds"] and (ty == "bool" or ty in shape["packed"].values()):
            kinds.append("pfield")
        if ty == shape["vec"]["elem"]:
            kinds += ["vlane"] * bool(sc["vecs"]) + ["vreduce"] * (depth > 0)
        if sc["tuples"] and ty in shape["tuple"]:
            kinds.append("titem")
        if ty == self.elem:
            kinds += ["mindex"] * bool(sc["mats"]) + ["rindex"] * bool(sc["rows"])
        if any(t == ty for t in sc["optps"].values()):
            kinds.append("optp_deref")
        if sc["bunions"] and ty in shape["bunion"].values():
            kinds.append("bfield")
        if ty == "u8":
            kinds += ["sindex0"] * bool(sc["sarrs"]) + ["eint"] * (depth > 0)
        if ty in ATOMIC_TYPES and self.atomic_targets(ty):
            kinds.append("aload")
        if depth > 0:
            if ty == "bool":
                kinds += ["vall", "reven", "lblk"]
            elif is_int(ty):
                kinds += ["ovf", "rcall", "bitop", "sat", "minmax", "lblk"]
                if ty == "u32":
                    kinds += ["ovf", "bitop", "rdown"] + ["pbits"] * bool(sc["packeds"]) \
                        + ["sslice"] * 3 * bool(sc["sarrs"]) + ["eu_val"] * bool(sc["eus"]) \
                        + ["iabs"] * any(t[0] == "i" for t in self.scalars) \
                        + ["catch_sw"] * bool(self.callable(True)) + ["fpcall"] * bool(self.callable(False))
        if not kinds:
            return None
        kind = rng.choice(kinds)
        if kind == "pfield":
            fields = ["b"] if ty == "bool" else [f for f in "ac" if shape["packed"][f] == ty]
            return ["pfield", self._pick("packeds"), rng.choice(fields)]
        if kind == "vlane":
            return ["vlane", self._pick("vecs"), rng.randrange(shape["vec"]["len"])]
        if kind == "vreduce":
            ops = ["Add", "Mul", "Min", "Max"] + (["And", "Or", "Xor"] if ty[0] == "u" else [])
            return ["vreduce", rng.choice(ops), self.vexpr(sub)]
        if kind == "titem":
            return ["titem", self._pick("tuples"), rng.choice([k for k in (0, 1) if shape["tuple"][k] == ty])]
        if kind == "mindex":
            return ["mindex", self._pick("mats"), self.index(), self.index()]
        if kind == "rindex":
            return ["rindex", self._pick("rows"), self.index()]
        if kind == "optp_deref":
            return ["optp_deref", rng.choice(sorted(n for n, t in sc["optps"].items() if t == ty))]
        if kind == "bfield":
            return ["bfield", self._pick("bunions"), rng.choice([f for f in "ab" if shape["bunion"][f] == ty])]
        if kind == "sindex0":
            return ["sindex0", self._pick("sarrs"), self.index()]
        if kind == "eint":
            return ["eint", self.eexpr(sub)]
        if kind == "aload":
            return ["aload", rng.choice(self.atomic_targets(ty)), rng.choice(self.load_orders)]
        if kind == "vall":
            return ["vall", rng.choice(["And", "Or"]), rng.choice(["<", "==", "!=", ">="]), self.vexpr(sub),
                    self.vexpr(sub)]
        if kind == "reven":
            return ["reven", self.expr("u32", sub)]
        if kind == "lblk":
            return ["lblk", self.expr("bool", sub), self.expr(ty, sub), self.expr(ty, sub)]
        if kind == "ovf":  # the wrapped result, or (as a u32) the overflow bit of any type's operation
            which = 1 if ty == "u32" and rng.random() < 0.5 else 0
            source = rng.choice(self.scalars) if which else ty
            return ["ovf", rng.choice(["add", "sub", "mul"]), source, self.expr(source, sub), self.expr(source, sub),
                    which]
        if kind == "rcall":
            return ["rcall", ty, self.expr("u32", sub), self.expr(ty, sub)]
        if kind == "bitop":
            if ty == "u32" and rng.random() < 0.5:
                source = rng.choice(self.scalars)
                return ["bitop", rng.choice(BIT_OPS[:3]), source, self.expr(source, sub)]
            ops = ["bitReverse"] + ["byteSwap"] * (bits(ty) % 8 == 0)
            return ["bitop", rng.choice(ops), ty, self.expr(ty, sub)]
        if kind == "sat":
            ops = ["+|", "-|", "*|"] + ["<<|"] * (ty[0] == "u")
            return ["sat", rng.choice(ops), ty, self.expr(ty, sub), self.expr(ty, sub)]
        if kind == "minmax":
            return ["minmax", rng.choice(["min", "max"]), ty, self.expr(ty, sub), self.expr(ty, sub)]
        if kind == "pbits":
            return ["pbits", self._pick("packeds")]
        if kind == "sslice":
            return ["sslice", self._pick("sarrs"), self.expr("u32", sub)]
        if kind == "eu_val":
            return ["eu_val", self._pick("eus"), self.expr("u32", sub), self.expr("u32", sub)]
        if kind == "iabs":
            source = rng.choice([t for t in self.scalars if t[0] == "i"])
            return ["iabs", source, self.expr(source, sub)]
        if kind == "catch_sw":
            f = rng.choice(self.callable(True))
            return ["catch_sw", f["name"], [self.expr(t, sub) for _, t in f["params"]], self.expr("u32", sub),
                    self.expr("u32", sub)]
        if kind == "fpcall":
            f = rng.choice(self.callable(False))
            g = rng.choice([h for h in self.callable(False) if h["params"] == f["params"]])
            return ["fpcall", self.expr("bool", sub), f["name"], g["name"], [self.expr(t, sub) for _, t in f["params"]]]
        if kind == "rdown":
            return ["rdown", self.expr("u32", sub), self.expr("u32", sub), self.expr("u32", sub)]
        raise ValueError(kind)


class LangChecker(Checker):
    def check_shape(self):
        super().check_shape()
        if not lang_shape_ok(self.shape):
            raise TypeError_("types: lang")

    def function(self, f):
        self.loops, self.lblocks = [], []
        super().function(f)

    def stmt(self, s, loop, in_defer):
        tag = s[0]
        if tag in ("defer", "errdefer"):
            saved, (self.loops, self.lblocks) = (self.loops, self.lblocks), ([], [])
            super().stmt(s, loop, in_defer)
            self.loops, self.lblocks = saved
        elif tag == "while" and not in_defer:
            _, name, bound, body = s
            if not isinstance(bound, int) or isinstance(bound, bool) or not 0 <= bound <= MAX_LOOP:
                raise TypeError_("loop bound")
            self.scopes.append({})
            self._declare(name, ("val", "u32"))
            self.loops.append(name)
            self.block(body, True, False)
            self.loops.pop()
            self.scopes.pop()
        elif tag in LANG_STMT_TAGS:
            if in_defer:
                raise TypeError_(f"{tag} inside defer")
            self.in_defer = False
            self.lang_stmt(s, loop)
        else:
            super().stmt(s, loop, in_defer)

    def _index(self, e):
        self.pure(e)
        self.expr(e, "u32")

    def _op(self, op, ty):
        if op not in ("=", "+%=") or (op != "=" and not is_int(ty)):
            raise TypeError_("assignment op")

    def _count(self, v, lo, hi):
        if isinstance(v, bool) or not isinstance(v, int) or not lo <= v <= hi:
            raise TypeError_("count")

    def atomic_target(self, name):
        kind, ty = self.lookup(name)
        if kind != "mut" or ty not in ATOMIC_TYPES:
            raise TypeError_("atomic target")
        return ty

    def lang_stmt(self, s, loop):
        tag, shape = s[0], self.shape
        packed, vec, tup, mat = shape["packed"], shape["vec"], shape["tuple"], shape["mat"]
        if tag == "continue":
            if not loop:
                raise TypeError_("continue outside a loop")
        elif tag in ("break_to", "continue_to"):
            if s[1] not in self.loops:
                raise TypeError_("label")
        elif tag == "break_blk":
            if s[1] not in self.lblocks:
                raise TypeError_("block label")
        elif tag == "fail2":
            if not self.err:
                raise TypeError_("fail outside an error function")
        elif tag == "let_packed":
            _, name, a, b, c = s
            self.expr(a, packed["a"])
            self.expr(b, "bool")
            self.expr(c, packed["c"])
            self._declare(name, ("packed", "K"))
        elif tag == "set_pfield":
            _, name, field, op, e = s
            self.need(name, "packed")
            ty = "bool" if field == "b" else packed[field]
            self._op(op, ty)
            self.expr(e, ty)
        elif tag == "ptr_pfield":
            _, name, source, field = s
            self.need(source, "packed")
            if field not in ("a", "c"):
                raise TypeError_("ptr_pfield")
            self._declare(name, ("ptr", packed[field]))
        elif tag == "set_pbits":
            self.need(s[1], "packed")
            self.expr(s[2], "u32")
        elif tag == "let_vec":
            _, name, elems = s
            if not isinstance(elems, list) or len(elems) != vec["len"]:
                raise TypeError_("vector length")
            for e in elems:
                self.expr(e, vec["elem"])
            self._declare(name, ("vec", "V"))
        elif tag == "set_vec":
            self.need(s[1], "vec")
            self.expr(s[2], "@V")
        elif tag == "set_lane":
            _, name, k, e = s
            self.need(name, "vec")
            self._count(k, 0, vec["len"] - 1)
            self.expr(e, vec["elem"])
        elif tag == "let_tuple":
            _, name, a, b = s
            self.expr(a, tup[0])
            self.expr(b, tup[1])
            self._declare(name, ("tuple", "Tu"))
        elif tag == "set_titem":
            _, name, k, op, e = s
            self.need(name, "tuple")
            self._count(k, 0, 1)
            self._op(op, tup[k])
            self.expr(e, tup[k])
        elif tag == "ptr_titem":
            _, name, source, k = s
            self.need(source, "tuple")
            self._count(k, 0, 1)
            self._declare(name, ("ptr", tup[k]))
        elif tag == "let_enum":
            self.expr(s[2], "@E")
            self._declare(s[1], ("enum", "E"))
        elif tag == "set_enum":
            self.need(s[1], "enum")
            self.expr(s[2], "@E")
        elif tag == "switch_enum":
            _, name, prongs = s
            self.need(name, "enum")
            seen = [t for tags, _ in prongs for t in tags]
            if sorted(seen) != sorted(ENUM_VALUES) or any(not tags for tags, _ in prongs):
                raise TypeError_("switch_enum prongs")
            for _, body in prongs:
                self.block(body, loop, False)
        elif tag == "let_eu":
            _, name, fname, args = s
            f = self.funcs.get(fname)
            if f is None or not f["err"] or len(args) != len(f["params"]):
                raise TypeError_("let_eu")
            for arg, (_, t) in zip(args, f["params"]):
                self.expr(arg, t)
            self._declare(name, ("eu", "u32"))
        elif tag == "let_mat":
            _, name, rows = s
            if not isinstance(rows, list) or len(rows) != mat["rows"] or \
                    any(not isinstance(r, list) or len(r) != mat["cols"] for r in rows):
                raise TypeError_("matrix shape")
            for row in rows:
                for e in row:
                    self.expr(e, self.shape["elem"])
            self._declare(name, ("mat", "M"))
        elif tag == "mat_set":
            _, name, i, j, op, e = s
            self.need(name, "mat")
            self._index(i)
            self._index(j)
            self._op(op, self.shape["elem"])
            self.expr(e, self.shape["elem"])
        elif tag == "ptr_row":
            _, name, source, i = s
            self.need(source, "mat")
            self._index(i)
            self._declare(name, ("row", "R"))
        elif tag == "row_set":
            _, name, j, op, e = s
            self.need(name, "row")
            self._index(j)
            self._op(op, self.shape["elem"])
            self.expr(e, self.shape["elem"])
        elif tag == "for_mat":
            _, name, cap, body = s
            self.need(name, "mat")
            self.scopes.append({})
            self._declare(cap, ("val", self.shape["elem"]))
            self.block(body, True, False)
            self.scopes.pop()
        elif tag == "lblock":
            _, label, body = s
            self._unique(self.locals, label)
            self.lblocks.append(label)
            self.block(body, loop, False)
            self.lblocks.pop()
        elif tag == "let_optp":
            _, name, cond, target = s
            self.expr(cond, "bool")
            ty = self.scalar_target(target)
            if not is_int(ty):
                raise TypeError_("optional pointer target")
            self._declare(name, ("optp", ty))
        elif tag == "if_optp":
            _, name, cap, then, other = s
            ty = self.need(name, "optp")
            self.scopes.append({})
            self._declare(cap, ("ptr", ty))
            self.block(then, loop, False)
            self.scopes.pop()
            self.block(other, loop, False)
        elif tag in ("let_bunion", "set_bunion"):
            _, name, field, e = s
            if field not in ("a", "b"):
                raise TypeError_("bare union field")
            self.expr(e, shape["bunion"][field])
            if tag == "let_bunion":
                self._declare(name, ("bunion", "B"))
            else:
                self.need(name, "bunion")
        elif tag == "memcpy":
            _, dst, dlo, src, slo, n = s
            length = self.need(dst, "array")
            self.need(src, "array")
            self._count(n, 0, length)
            self._count(dlo, 0, length - n)
            self._count(slo, 0, length - n)
        elif tag == "memset":
            _, name, lo, hi, e = s
            length = self.need(name, "array")
            self._count(lo, 0, length)
            self._count(hi, lo, length)
            self.expr(e, self.shape["elem"])
        elif tag == "let_sarr":
            _, name, elems = s
            if not isinstance(elems, list) or len(elems) != shape["sarr"]:
                raise TypeError_("sentinel array length")
            for e in elems:
                self.expr(e, "u8")
            self._declare(name, ("sarr", shape["sarr"]))
        elif tag == "sarr_set":
            _, name, i, op, e = s
            self.need(name, "sarr")
            self._index(i)
            self._op(op, "u8")
            self.expr(e, "u8")
        elif tag == "with_arena":
            _, name, count, init, fail, body = s
            self._count(count, 1, 8)
            self._count(fail, 0, (1 << 32) - 1)
            self.expr(init, self.shape["elem"])
            self.scopes.append({})
            self._declare(name, ("slice", count))
            self.block(body, loop, False)
            self.scopes.pop()
        elif tag == "atomic_rmw":
            _, name, op, order, target, e = s
            ty = self.atomic_target(target)
            if op not in RMW_OPS or order not in RMW_ORDERS:
                raise TypeError_("atomic_rmw")
            self.expr(e, ty)
            self._declare(name, ("val", ty))
        elif tag == "atomic_store":
            _, target, order, e = s
            ty = self.atomic_target(target)
            if order not in STORE_ORDERS:
                raise TypeError_("atomic_store order")
            self.expr(e, ty)
        elif tag == "cmpxchg":
            _, name, target, expected, new, fallback = s
            ty = self.atomic_target(target)
            for e in (expected, new, fallback):
                self.expr(e, ty)
            self._declare(name, ("val", ty))
        elif tag == "switch2":
            _, subject, prongs, other = s
            self.expr(subject, "u8")
            covered = set()
            for items, body in prongs:
                if not items:
                    raise TypeError_("switch prong")
                for item in items:
                    if isinstance(item, list):
                        if len(item) != 3 or item[0] != "range":
                            raise TypeError_("switch range")
                        lo, hi = item[1], item[2]
                        self._count(lo, 0, 254)
                        self._count(hi, lo + 1, 255)
                    else:
                        self._count(item, 0, 255)
                        lo = hi = item
                    if covered.intersection(range(lo, hi + 1)):
                        raise TypeError_("overlapping switch items")
                    covered.update(range(lo, hi + 1))
                self.block(body, loop, False)
            if not prongs:
                raise TypeError_("switch without prongs")
            if len(covered) == 256:  # the rendered `else` would be an unreachable prong
                raise TypeError_("switch covers every value")
            self.block(other, loop, False)
        else:
            raise TypeError_(f"statement {tag}")

    def expr(self, e, ty):
        if isinstance(e, list) and e and e[0] in LANG_EXPR_TAGS:
            self.lang_expr(e, ty)
        else:
            super().expr(e, ty)

    def lang_expr(self, e, ty):
        tag, shape = e[0], self.shape
        if tag in VEC_TAGS:
            if ty != "@V":
                raise TypeError_("vector type")
            if tag == "vvar":
                self.need(e[1], "vec")
            elif tag == "vsplat":
                self.expr(e[1], shape["vec"]["elem"])
            else:
                elem = shape["vec"]["elem"]
                if e[1] not in ("+%", "-%", "*%") + (("^", "&", "|") if elem[0] == "u" else ()):
                    raise TypeError_("vector op")
                self.expr(e[2], "@V")
                self.expr(e[3], "@V")
            return
        if tag in ENUM_TAGS:
            if ty != "@E":
                raise TypeError_("enum type")
            if tag == "evar":
                self.need(e[1], "enum")
            elif tag == "elit":
                if e[1] not in ENUM_VALUES:
                    raise TypeError_("enum tag")
            else:
                self.expr(e[1], "u8")
                if not isinstance(e[2], bool):
                    raise TypeError_("efrom")
            return
        if ty != self.infer(e):
            raise TypeError_(f"{tag} type")
        if tag == "pfield":
            self.need(e[1], "packed")
            if e[2] not in ("a", "b", "c"):
                raise TypeError_("packed field")
        elif tag == "pbits":
            self.need(e[1], "packed")
        elif tag == "vreduce":
            if e[1] not in ("Add", "Mul", "Min", "Max") + (("And", "Or", "Xor") if ty[0] == "u" else ()):
                raise TypeError_("reduce op")
            self.expr(e[2], "@V")
        elif tag == "vlane":
            self.need(e[1], "vec")
            self._count(e[2], 0, shape["vec"]["len"] - 1)
        elif tag == "vall":
            if e[1] not in ("And", "Or") or e[2] not in ("<", "==", "!=", ">="):
                raise TypeError_("vall")
            self.expr(e[3], "@V")
            self.expr(e[4], "@V")
        elif tag == "titem":
            self.need(e[1], "tuple")
            self._count(e[2], 0, 1)
        elif tag == "ovf":
            _, op, source, a, b, which = e
            if op not in ("add", "sub", "mul") or not self.int_ok(source) or which not in (0, 1) or \
                    isinstance(which, bool):
                raise TypeError_("ovf")
            self.expr(a, source)
            self.expr(b, source)
        elif tag == "eint":
            self.expr(e[1], "@E")
        elif tag == "catch_sw":
            _, fname, args, a, b = e
            f = self.funcs.get(fname)
            if f is None or not f["err"] or len(args) != len(f["params"]):
                raise TypeError_("catch_sw")
            for arg, (_, t) in zip(args, f["params"]):
                self.expr(arg, t)
            self.expr(a, "u32")
            self.expr(b, "u32")
        elif tag == "eu_val":
            self.need(e[1], "eu")
            self.expr(e[2], "u32")
            self.expr(e[3], "u32")
        elif tag == "rcall":
            if not self.int_ok(ty):
                raise TypeError_("rcall")
            self.expr(e[2], "u32")
            self.expr(e[3], ty)
        elif tag == "reven":
            self.expr(e[1], "u32")
        elif tag == "rdown":
            for sub in e[1:]:
                self.expr(sub, "u32")
        elif tag == "mindex":
            self.need(e[1], "mat")
            self._index(e[2])
            self._index(e[3])
        elif tag == "rindex":
            self.need(e[1], "row")
            self._index(e[2])
        elif tag == "lblk":
            self.expr(e[1], "bool")
            self.expr(e[2], ty)
            self.expr(e[3], ty)
        elif tag == "bitop":
            _, op, source, a = e
            if op not in BIT_OPS or not self.int_ok(source) or (op == "byteSwap" and bits(source) % 8):
                raise TypeError_("bitop")
            self.expr(a, source)
        elif tag in ("sat", "minmax"):
            _, op, _, a, b = e
            if not self.int_ok(ty) or op not in (("+|", "-|", "*|") + ("<<|",) * (ty[0] == "u")
                                                 if tag == "sat" else ("min", "max")):
                raise TypeError_(tag)
            self.expr(a, ty)
            self.expr(b, ty)
        elif tag == "iabs":
            if not self.int_ok(e[1]) or e[1][0] != "i":
                raise TypeError_("iabs")
            self.expr(e[2], e[1])
        elif tag == "optp_deref":
            self.need(e[1], "optp")
        elif tag == "bfield":
            self.need(e[1], "bunion")
        elif tag == "fpcall":
            _, cond, f1, f2, args = e
            a, b = self.funcs.get(f1), self.funcs.get(f2)
            if a is None or b is None or a["err"] or b["err"] or a["params"] != b["params"] or \
                    len(args) != len(a["params"]):
                raise TypeError_("fpcall")
            self.expr(cond, "bool")
            for arg, (_, t) in zip(args, a["params"]):
                self.expr(arg, t)
        elif tag == "sindex0":
            self.need(e[1], "sarr")
            self._index(e[2])
        elif tag == "sslice":
            self.need(e[1], "sarr")
            self.expr(e[2], "u32")
        elif tag == "aload":
            if self.atomic_target(e[1]) != ty or e[2] not in LOAD_ORDERS:
                raise TypeError_("aload")
        else:
            raise TypeError_(f"expression {tag}")


def _clamp(ty, v):
    lo, hi = int_range(ty)
    return max(lo, min(hi, v))


class LangMachine(Machine):
    def loop_body(self, body, env, label=None):
        """One iteration: None to go on, "break" to leave this loop; other exits propagate."""
        try:
            self.block(body, env)
        except _BlockBreak:
            raise
        except _Continue as c:
            if c.target not in (None, label):
                raise
        except _Break as b:
            if b.target not in (None, label):
                raise
            return "break"
        return None

    def stmt(self, s, env, defers):
        tag = s[0]
        if tag == "while":
            self.tick()
            env.append({s[1]: [0]})
            try:
                while env[-1][s[1]][0] < s[2]:
                    self.tick()
                    if self.loop_body(s[3], env, s[1]) == "break":
                        break
                    env[-1][s[1]][0] += 1
            finally:
                env.pop()
        elif tag == "for_slice":
            self.tick()
            self.each(self.cell(env, s[1])[0], s[2], s[3], env)
        elif tag in LANG_STMT_TAGS:
            self.tick()
            self.lang_stmt(s, env)
        else:
            super().stmt(s, env, defers)

    def each(self, cells, cap, body, env):
        """`for (cells) |cap|`: the capture is the element when its iteration starts."""
        for cell in list(cells):
            self.tick()
            env.append({cap: [cell[0]]})
            try:
                if self.loop_body(body, env) == "break":
                    break
            finally:
                env.pop()

    def lang_stmt(self, s, env):
        tag, shape = s[0], self.shape
        elem = shape["elem"]
        if tag == "continue":
            raise _Continue()
        if tag == "break_to":
            raise _Break(s[1])
        if tag == "continue_to":
            raise _Continue(s[1])
        if tag == "break_blk":
            raise _BlockBreak(s[1])
        if tag == "fail2":
            raise _Fail("Other")
        if tag == "let_packed":
            a, b, c = (self.expr(x, env) for x in s[2:5])
            env[-1][s[1]] = [{"a": [a], "b": [b], "c": [c]}]
        elif tag == "set_pfield":
            ty = "bool" if s[2] == "b" else shape["packed"][s[2]]
            self.assign(self.cell(env, s[1])[0][s[2]], s[3], ty, lambda: self.expr(s[4], env))
        elif tag in ("ptr_pfield", "ptr_titem"):
            env[-1][s[1]] = [self.cell(env, s[2])[0][s[3]]]
        elif tag == "set_pbits":
            value = self.expr(s[2], env) & ((1 << packed_bits(shape)) - 1)
            fields = self.cell(env, s[1])[0]
            a, c = shape["packed"]["a"], shape["packed"]["c"]
            fields["a"][0] = wrap(a, value)
            fields["b"][0] = bool(value >> bits(a) & 1)
            fields["c"][0] = wrap(c, value >> (bits(a) + 1))
        elif tag == "let_vec":
            env[-1][s[1]] = [[self.expr(x, env) for x in s[2]]]
        elif tag == "set_vec":
            self.cell(env, s[1])[0] = self.vec(s[2], env)
        elif tag == "set_lane":
            value = self.expr(s[3], env)
            self.cell(env, s[1])[0][s[2]] = value
        elif tag == "let_tuple":
            a = self.expr(s[2], env)
            env[-1][s[1]] = [[[a], [self.expr(s[3], env)]]]
        elif tag == "set_titem":
            self.assign(self.cell(env, s[1])[0][s[2]], s[3], shape["tuple"][s[2]], lambda: self.expr(s[4], env))
        elif tag == "let_enum":
            env[-1][s[1]] = [self.enum(s[2], env)]
        elif tag == "set_enum":
            self.cell(env, s[1])[0] = self.enum(s[2], env)
        elif tag == "switch_enum":
            value = self.cell(env, s[1])[0]
            self.block(next(body for tags, body in s[2] if value in tags), env)
        elif tag == "let_eu":
            env[-1][s[1]] = [self.call(s[2], [self.expr(a, env) for a in s[3]])]
        elif tag == "let_mat":
            env[-1][s[1]] = [[[[self.expr(x, env)] for x in row] for row in s[2]]]
        elif tag == "mat_set":
            mat = shape["mat"]
            i = self.expr(s[2], env) % mat["rows"]
            j = self.expr(s[3], env) % mat["cols"]
            self.assign(self.cell(env, s[1])[0][i][j], s[4], elem, lambda: self.expr(s[5], env))
        elif tag == "ptr_row":
            env[-1][s[1]] = [self.cell(env, s[2])[0][self.expr(s[3], env) % shape["mat"]["rows"]]]
        elif tag == "row_set":
            row = self.cell(env, s[1])[0]
            cell = row[self.expr(s[2], env) % len(row)]
            self.assign(cell, s[3], elem, lambda: self.expr(s[4], env))
        elif tag == "for_mat":
            # Rendered over a copy (`const snapshot = m;`): the iteration sees the values at its start.
            snapshot = [[[c[0]] for c in row] for row in self.cell(env, s[1])[0]]
            for row in snapshot:
                self.each(row, s[2], s[3], env)
        elif tag == "lblock":
            try:
                self.block(s[2], env)
            except _BlockBreak as b:
                if b.target != s[1]:
                    raise
        elif tag == "let_optp":
            cond = self.expr(s[2], env)
            env[-1][s[1]] = [self.cell(env, s[3]) if cond else None]
        elif tag == "if_optp":
            pointer = self.cell(env, s[1])[0]
            if pointer is None:
                self.block(s[4], env)
            else:
                env.append({s[2]: [pointer]})
                try:
                    self.block(s[3], env)
                finally:
                    env.pop()
        elif tag in ("let_bunion", "set_bunion"):
            value = (s[2], self.expr(s[3], env))
            if tag == "let_bunion":
                env[-1][s[1]] = [value]
            else:
                self.cell(env, s[1])[0] = value
        elif tag == "memcpy":
            _, dst, dlo, src, slo, n = s
            target, source = self.cell(env, dst)[0], self.cell(env, src)[0]
            if target is source and n and dlo < slo + n and slo < dlo + n:
                raise _Panic("memcpyAlias")
            values = [c[0] for c in source[slo:slo + n]]
            for cell, value in zip(target[dlo:dlo + n], values):
                cell[0] = value
        elif tag == "memset":
            value = self.expr(s[4], env)
            for cell in self.cell(env, s[1])[0][s[2]:s[3]]:
                cell[0] = value
        elif tag == "let_sarr":
            env[-1][s[1]] = [[[self.expr(x, env)] for x in s[2]]]
        elif tag == "sarr_set":
            cells = self.cell(env, s[1])[0]
            self.assign(cells[self.expr(s[2], env) % len(cells)], s[3], "u8", lambda: self.expr(s[4], env))
        elif tag == "with_arena":
            # Its own buffer, large enough: the allocation never fails and nothing else shares it.
            _, name, count, init, _, body = s
            value = self.expr(init, env)
            env.append({name: [[[value] for _ in range(count)]]})
            try:
                self.block(body, env)
            finally:
                env.pop()
        elif tag == "atomic_rmw":
            _, name, op, _, target, e = s
            value = self.expr(e, env)
            cell = self.cell(env, target)
            ty, old = self.var_types[target], cell[0]
            cell[0] = wrap(ty, {"Xchg": value, "Add": old + value, "Sub": old - value, "And": old & value,
                                "Nand": ~(old & value), "Or": old | value, "Xor": old ^ value,
                                "Max": max(old, value), "Min": min(old, value)}[op])
            env[-1][name] = [old]
        elif tag == "atomic_store":
            self.cell(env, s[1])[0] = self.expr(s[3], env)
        elif tag == "cmpxchg":
            _, name, target, expected, new, fallback = s
            want, value = self.expr(expected, env), self.expr(new, env)
            cell = self.cell(env, target)
            old = cell[0]
            if old == want:
                cell[0] = value
                result = self.expr(fallback, env)
            else:
                result = old
            env[-1][name] = [result]
        elif tag == "switch2":
            key = self.expr(s[1], env)

            def hit(item):
                return item[1] <= key <= item[2] if isinstance(item, list) else key == item
            body = next((b for items, b in s[2] if any(hit(item) for item in items)), s[3])
            self.block(body, env)
        else:
            raise ValueError(tag)

    def vec(self, e, env):
        tag = e[0]
        if tag == "vvar":
            return list(self.cell(env, e[1])[0])
        if tag == "vsplat":
            return [self.expr(e[1], env)] * self.shape["vec"]["len"]
        ty = self.shape["vec"]["elem"]
        a, b = self.vec(e[2], env), self.vec(e[3], env)
        op = {"+%": lambda x, y: x + y, "-%": lambda x, y: x - y, "*%": lambda x, y: x * y,
              "^": lambda x, y: x ^ y, "&": lambda x, y: x & y, "|": lambda x, y: x | y}[e[1]]
        return [wrap(ty, op(x, y)) for x, y in zip(a, b)]

    def enum(self, e, env):
        tag = e[0]
        if tag == "elit":
            return e[1]
        if tag == "evar":
            return self.cell(env, e[1])[0]
        value = self.expr(e[1], env)
        if value in ENUM_NAMES:
            return ENUM_NAMES[value]
        if e[2]:
            return "a"
        raise _Panic("invalidEnumValue")

    def expr(self, e, env):
        if e[0] in LANG_EXPR_TAGS:
            self.tick()
            return self.lang_expr(e, env)
        return super().expr(e, env)

    def lang_expr(self, e, env):
        tag, shape = e[0], self.shape
        if tag == "pfield":
            return self.cell(env, e[1])[0][e[2]][0]
        if tag == "pbits":
            fields, a = self.cell(env, e[1])[0], shape["packed"]["a"]
            c = shape["packed"]["c"]
            value = (fields["a"][0] & ((1 << bits(a)) - 1)) | (int(fields["b"][0]) << bits(a)) \
                | ((fields["c"][0] & ((1 << bits(c)) - 1)) << (bits(a) + 1))
            return value & 0xFFFFFFFF
        if tag == "vreduce":
            ty, values = shape["vec"]["elem"], self.vec(e[2], env)
            result = values[0]
            for v in values[1:]:
                result = {"Add": result + v, "Mul": result * v, "Min": min(result, v), "Max": max(result, v),
                          "And": result & v, "Or": result | v, "Xor": result ^ v}[e[1]]
            return wrap(ty, result)
        if tag == "vlane":
            return self.cell(env, e[1])[0][e[2]]
        if tag == "vall":
            a, b = self.vec(e[3], env), self.vec(e[4], env)
            lanes = [{"<": x < y, "==": x == y, "!=": x != y, ">=": x >= y}[e[2]] for x, y in zip(a, b)]
            return all(lanes) if e[1] == "And" else any(lanes)
        if tag == "titem":
            return self.cell(env, e[1])[0][e[2]][0]
        if tag == "ovf":
            _, op, ty, a, b, which = e
            x, y = self.expr(a, env), self.expr(b, env)
            exact = {"add": x + y, "sub": x - y, "mul": x * y}[op]
            return wrap(ty, exact) if which == 0 else int(not fits(ty, exact))
        if tag == "eint":
            return ENUM_VALUES[self.enum(e[1], env)]
        if tag == "catch_sw":
            status, value = self.call(e[1], [self.expr(a, env) for a in e[2]])
            if status == "ok":
                return value
            return self.expr(e[3] if value == "Fuzz" else e[4], env)
        if tag == "eu_val":
            status, value = self.cell(env, e[1])[0]
            if status == "ok":
                return value
            return self.expr(e[2] if value == "Fuzz" else e[3], env)
        if tag == "rcall":
            ty, n, x = e[1], self.expr(e[2], env) % 6, self.expr(e[3], env)
            for _ in range(n):
                self.tick()
                x = wrap(ty, x * x - x)
            return x
        if tag == "reven":
            return self.expr(e[1], env) % 16 % 2 == 0
        if tag == "rdown":
            n, k = self.expr(e[1], env) % 6, self.expr(e[2], env) % 8
            if k <= n:  # rdown(n, k) reaches n == k before 0
                return self.expr(e[3], env)
            return wrap("u32", 1 + n * (n + 1) // 2)
        if tag == "mindex":
            mat = shape["mat"]
            i = self.expr(e[2], env) % mat["rows"]
            return self.cell(env, e[1])[0][i][self.expr(e[3], env) % mat["cols"]][0]
        if tag == "rindex":
            row = self.cell(env, e[1])[0]
            return row[self.expr(e[2], env) % len(row)][0]
        if tag == "lblk":
            return self.expr(e[2] if self.expr(e[1], env) else e[3], env)
        if tag == "bitop":
            _, op, ty, a = e
            width, x = bits(ty), self.expr(a, env) & ((1 << bits(ty)) - 1)
            if op == "popCount":
                return bin(x).count("1")
            if op == "clz":
                return width - x.bit_length()
            if op == "ctz":
                return width if x == 0 else (x & -x).bit_length() - 1
            if op == "bitReverse":
                return wrap(ty, int(format(x, f"0{width}b")[::-1], 2))
            return wrap(ty, int.from_bytes(x.to_bytes(width // 8, "little"), "big"))
        if tag == "sat":
            _, op, ty, a, b = e
            x, y = self.expr(a, env), self.expr(b, env)
            if op == "<<|":
                width = bits(ty)
                if self.legacy and y >= width and width & (width - 1):
                    raise _Panic("shiftRhsTooBig")
                return 0 if x == 0 else (int_range(ty)[1] if y >= width else _clamp(ty, x << y))
            return _clamp(ty, {"+|": x + y, "-|": x - y, "*|": x * y}[op])
        if tag == "minmax":
            x, y = self.expr(e[3], env), self.expr(e[4], env)
            return min(x, y) if e[1] == "min" else max(x, y)
        if tag == "iabs":
            return abs(self.expr(e[2], env)) & 0xFFFFFFFF
        if tag == "optp_deref":
            pointer = self.cell(env, e[1])[0]
            if pointer is None:
                raise _Panic("unwrapNull")
            return pointer[0]
        if tag == "bfield":
            active, value = self.cell(env, e[1])[0]
            if active != e[2]:
                raise _Panic("inactiveUnionField")
            return value
        if tag == "fpcall":
            cond = self.expr(e[1], env)
            args = [self.expr(a, env) for a in e[4]]
            return self.call(e[2] if cond else e[3], args)[1]
        if tag == "sindex0":
            cells = self.cell(env, e[1])[0]
            index = self.expr(e[2], env) % (len(cells) + 1)
            return 0 if index == len(cells) else cells[index][0]
        if tag == "sslice":
            cells = self.cell(env, e[1])[0]
            hi = self.expr(e[2], env) % (len(cells) + 1)
            if hi < len(cells) and cells[hi][0] != 0:
                raise _Panic("sentinelMismatch")
            return hi
        if tag == "aload":
            return self.cell(env, e[1])[0]
        raise ValueError(tag)


class LangRenderer(Renderer):
    def __init__(self, program, zig=None):
        super().__init__(program, zig)
        self.arenas = []

        def walk(node):
            if isinstance(node, list):
                if len(node) == 6 and node[0] == "with_arena":
                    self.arenas.append(node[1])
                    self.slice_len[node[1]] = node[2]
                for child in node:
                    walk(child)
            elif isinstance(node, dict):
                for child in node.values():
                    walk(child)
        walk([f["body"] for f in program["funcs"]])
        self.arena = bool(self.arenas)
        self.heap = self.heap or self.arena
        self.labels = set()  # loop and block labels that some break/continue names
        for _, node in _nodes(program):
            if _tagged(node, ("break_to", "continue_to", "break_blk")) and len(node) == 2:
                self.labels.add(node[1])

    def error_set(self):
        return "error{ Fuzz, Other }"

    def lang_source(self):
        shape = self.shape
        packed, vec, tup, bun = shape["packed"], shape["vec"], shape["tuple"], shape["bunion"]
        mat = shape["mat"]
        lines = [f"const K = packed struct {{ a: {packed['a']}, b: bool, c: {packed['c']} }};",
                 f"const V = @Vector({vec['len']}, {vec['elem']});", f"const Tu = struct {{ {tup[0]}, {tup[1]} }};",
                 f"const M = [{mat['rows']}][{mat['cols']}]{shape['elem']};",
                 "const E = enum(u8) { a, b, c, d = 9 };", f"const B = union {{ a: {bun['a']}, b: {bun['b']} }};", ""]
        lines += [f"var fuzz_abuf_{name}: [64]u128 = undefined;" for name in self.arenas]
        return lines + [""] + REC_SOURCE + [""]

    def stmt(self, s, indent, refs):
        tag = s[0]
        if tag == "while":
            pad = "    " * indent
            label = f"wl_{s[1]}: " if s[1] in self.labels else ""
            return ([f"{pad}{{", f"{pad}    var {s[1]}: u32 = 0;",
                     f"{pad}    {label}while ({s[1]} < {s[2]}) : ({s[1]} += 1) {{"]
                    + self.block(s[3], indent + 2, refs) + [f"{pad}    }}", f"{pad}}}"])
        if tag in LANG_STMT_TAGS:
            return self.lang_stmt(s, indent, refs)
        return super().stmt(s, indent, refs)

    def addr_decl(self, pad, name, init, refs):
        lines = [f"{pad}const {name} = {init};"]
        if not self._uses(name, refs):
            lines.append(f"{pad}_ = {name};")
        return lines

    def lang_stmt(self, s, indent, refs):
        pad, tag, shape = "    " * indent, s[0], self.shape
        mat = shape["mat"]
        if tag == "continue":
            return [f"{pad}continue;"]
        if tag == "break_to":
            return [f"{pad}break :wl_{s[1]};"]
        if tag == "continue_to":
            return [f"{pad}continue :wl_{s[1]};"]
        if tag == "break_blk":
            return [f"{pad}break :{s[1]};"]
        if tag == "fail2":
            return [f"{pad}return error.Other;"]
        if tag == "let_packed":
            init = f".{{ .a = {self.expr(s[2])}, .b = {self.expr(s[3])}, .c = {self.expr(s[4])} }}"
            return self.decl(pad, s[1], "K", init, refs)
        if tag in ("set_pfield", "set_titem"):
            item = f".{s[2]}" if tag == "set_pfield" else f"[{s[2]}]"
            return [f"{pad}{s[1]}{item} {s[3]} {self.expr(s[4])};"]
        if tag == "ptr_pfield":
            return self.addr_decl(pad, s[1], f"&{s[2]}.{s[3]}", refs)
        if tag == "set_pbits":
            return [f"{pad}{s[1]} = @bitCast(@as(u{packed_bits(shape)}, @truncate(@as(u64, {self.expr(s[2])}))));"]
        if tag == "let_vec":
            return self.decl(pad, s[1], "V", ".{ " + ", ".join(self.expr(x) for x in s[2]) + " }", refs)
        if tag == "set_vec":
            return [f"{pad}{s[1]} = {self.expr(s[2])};"]
        if tag == "set_lane":
            return [f"{pad}{s[1]}[{s[2]}] = {self.expr(s[3])};"]
        if tag == "let_tuple":
            return self.decl(pad, s[1], "Tu", f".{{ {self.expr(s[2])}, {self.expr(s[3])} }}", refs)
        if tag == "ptr_titem":
            return self.addr_decl(pad, s[1], f"&{s[2]}[{s[3]}]", refs)
        if tag == "let_enum":
            return self.decl(pad, s[1], "E", self.expr(s[2]), refs)
        if tag == "set_enum":
            return [f"{pad}{s[1]} = {self.expr(s[2])};"]
        if tag == "switch_enum":
            lines = [f"{pad}switch ({s[1]}) {{"]
            for tags, body in s[2]:
                lines += [f"{pad}    {', '.join('.' + t for t in tags)} => {{"] + self.block(body, indent + 2, refs) \
                    + [f"{pad}    }},"]
            return lines + [f"{pad}}}"]
        if tag == "let_eu":
            call = f"{s[2]}({', '.join(self.expr(a) for a in s[3])})"
            if not self._uses(s[1], refs):  # Zig forbids discarding an error union with `_ =`
                return [f"{pad}_ = {call} catch 0;"]
            return [f"{pad}const {s[1]} = {call};"]
        if tag == "let_mat":
            rows = ", ".join(".{ " + ", ".join(self.expr(x) for x in row) + " }" for row in s[2])
            return self.decl(pad, s[1], "M", f".{{ {rows} }}", refs)
        if tag == "mat_set":
            return [f"{pad}{s[1]}[({self.expr(s[2])} % {mat['rows']})][({self.expr(s[3])} % {mat['cols']})] "
                    f"{s[4]} {self.expr(s[5])};"]
        if tag == "ptr_row":
            return self.addr_decl(pad, s[1], f"&{s[2]}[({self.expr(s[3])} % {mat['rows']})]", refs)
        if tag == "row_set":
            return [f"{pad}{s[1]}[({self.expr(s[2])} % {mat['cols']})] {s[3]} {self.expr(s[4])};"]
        if tag == "for_mat":
            self.blocks += 1
            snap, row = f"ms{self.blocks}", f"mr{self.blocks}"
            capture = s[2] if self._uses(s[2], refs) else "_"
            return ([f"{pad}{{", f"{pad}    const {snap} = {s[1]};", f"{pad}    for ({snap}) |{row}| {{",
                     f"{pad}        for ({row}) |{capture}| {{"] + self.block(s[3], indent + 3, refs)
                    + [f"{pad}        }}", f"{pad}    }}", f"{pad}}}"])
        if tag == "lblock":
            label = f"{s[1]}: " if s[1] in self.labels else ""
            return [f"{pad}{label}{{"] + self.block(s[2], indent + 1, refs) + [f"{pad}}}"]
        if tag == "let_optp":
            ty = self.var_types[s[3]]
            return self.decl(pad, s[1], f"?*{ty}", f"if ({self.expr(s[2])}) &{s[3]} else null", refs)
        if tag == "if_optp":
            capture = s[2] if self._uses(s[2], refs) else "_"
            lines = [f"{pad}if ({s[1]}) |{capture}| {{"] + self.block(s[3], indent + 1, refs)
            if s[4]:
                lines += [f"{pad}}} else {{"] + self.block(s[4], indent + 1, refs)
            return lines + [f"{pad}}}"]
        if tag == "let_bunion":
            # Always a run-time `var`: Sema would reject reading an inactive field of a comptime-known value.
            return [f"{pad}var {s[1]}: B = .{{ .{s[2]} = {self.expr(s[3])} }};", f"{pad}_ = &{s[1]};"]
        if tag == "set_bunion":
            return [f"{pad}{s[1]} = .{{ .{s[2]} = {self.expr(s[3])} }};"]
        if tag == "memcpy":
            _, dst, dlo, src, slo, n = s
            return [f"{pad}@memcpy({dst}[{dlo}..{dlo + n}], {src}[{slo}..{slo + n}]);"]
        if tag == "memset":
            return [f"{pad}@memset({s[1]}[{s[2]}..{s[3]}], {self.expr(s[4])});"]
        if tag == "let_sarr":
            init = ".{ " + ", ".join(self.expr(x) for x in s[2]) + " }"
            return self.decl(pad, s[1], f"[{shape['sarr']}:0]u8", init, refs)
        if tag == "sarr_set":
            return [f"{pad}{s[1]}[({self.expr(s[2])} % {shape['sarr']})] {s[3]} {self.expr(s[4])};"]
        if tag == "with_arena":
            _, name, count, init, fail, body = s
            base, fba, arena = f"ab_{name}", f"af_{name}", f"aa_{name}"
            return [f"{pad}{{", f"{pad}    var {base}: *[64]u128 = &fuzz_abuf_{name};", f"{pad}    _ = &{base};",
                    f"{pad}    var {fba} = std.heap.FixedBufferAllocator.init(@as([*]u8, @ptrCast({base}))[0..1024]);",
                    f"{pad}    var {arena} = std.heap.ArenaAllocator.init({fba}.allocator());",
                    f"{pad}    defer {arena}.deinit();",
                    f"{pad}    const {name} = {arena}.allocator().alloc({shape['elem']}, {count}) "
                    f"catch return @as(u32, {fail});",
                    f"{pad}    @memset({name}, {self.expr(init)});", f"{pad}    {{"] \
                + self.block(body, indent + 2, refs) + [f"{pad}    }}", f"{pad}}}"]
        if tag == "atomic_rmw":
            _, name, op, order, target, e = s
            ty = self.var_types[target]
            return self.addr_decl(pad, name, f"@atomicRmw({ty}, &{target}, .{op}, {self.expr(e)}, .{order})", refs)
        if tag == "atomic_store":
            ty = self.var_types[s[1]]
            return [f"{pad}@atomicStore({ty}, &{s[1]}, {self.expr(s[3])}, .{s[2]});"]
        if tag == "cmpxchg":
            _, name, target, expected, new, fallback = s
            ty = self.var_types[target]
            call = f"@cmpxchgStrong({ty}, &{target}, {self.expr(expected)}, {self.expr(new)}, .seq_cst, .seq_cst)"
            return self.addr_decl(pad, name, f"{call} orelse {self.expr(fallback)}", refs)
        if tag == "switch2":
            lines = [f"{pad}switch ({self.expr(s[1])}) {{"]
            for items, body in s[2]:
                keys = ", ".join(f"{i[1]}...{i[2]}" if isinstance(i, list) else str(i) for i in items)
                lines += [f"{pad}    {keys} => {{"] + self.block(body, indent + 2, refs) + [f"{pad}    }},"]
            lines += [f"{pad}    else => {{"] + self.block(s[3], indent + 2, refs) + [f"{pad}    }},"]
            return lines + [f"{pad}}}"]
        raise ValueError(tag)

    def expr(self, e):
        if e[0] in LANG_EXPR_TAGS:
            return self.lang_expr(e)
        return super().expr(e)

    def lang_expr(self, e):
        tag, shape = e[0], self.shape
        mat = shape["mat"]
        if tag == "vvar":
            return e[1]
        if tag == "vsplat":
            return f"@as(V, @splat({self.expr(e[1])}))"
        if tag == "vbin":
            return f"({self.expr(e[2])} {e[1]} {self.expr(e[3])})"
        if tag == "elit":
            return f"E.{e[1]}"
        if tag == "evar":
            return e[1]
        if tag == "efrom":
            if e[2]:
                return self.runtime([("u8", self.expr(e[1]))],
                                    lambda x: f"if ({x} == 0 or {x} == 1 or {x} == 2 or {x} == 9) "
                                              f"@as(E, @enumFromInt({x})) else E.a")
            return self.runtime([("u8", self.expr(e[1]))], lambda x: f"@as(E, @enumFromInt({x}))")
        if tag == "pfield":
            return f"{e[1]}.{e[2]}"
        if tag == "pbits":
            return f"@as(u32, @truncate(@as(u64, @as(u{packed_bits(shape)}, @bitCast({e[1]})))))"
        if tag == "vreduce":
            return f"@reduce(.{e[1]}, {self.expr(e[2])})"
        if tag == "vlane":
            return f"{e[1]}[{e[2]}]"
        if tag == "vall":
            return f"@reduce(.{e[1]}, {self.expr(e[3])} {e[2]} {self.expr(e[4])})"
        if tag == "titem":
            return f"{e[1]}[{e[2]}]"
        if tag == "ovf":
            _, op, ty, a, b, which = e
            return self.runtime([(ty, self.expr(a)), (ty, self.expr(b))],
                                lambda x, y: f"@{op}WithOverflow({x}, {y})[0]" if which == 0
                                else f"@as(u32, @{op}WithOverflow({x}, {y})[1])")
        if tag == "eint":
            return f"@intFromEnum({self.expr(e[1])})"
        # An error capture is named per use: a branch may hold another `catch_sw`/`eu_val`, and Zig
        # rejects a capture that shadows the outer one.
        if tag == "catch_sw":
            call = f"{e[1]}({', '.join(self.expr(a) for a in e[2])})"
            self.errs += 1
            err = f"err{self.errs}"
            return (f"({call} catch |{err}| switch ({err}) {{ error.Fuzz => {self.expr(e[3])}, "
                    f"error.Other => {self.expr(e[4])} }})")
        if tag == "eu_val":
            self.blocks += 1
            self.errs += 1
            v, err = f"ev{self.blocks}", f"err{self.errs}"
            return (f"(if ({e[1]}) |{v}| {v} else |{err}| switch ({err}) {{ error.Fuzz => {self.expr(e[2])}, "
                    f"error.Other => {self.expr(e[3])} }})")
        if tag == "rcall":
            return f"rec({e[1]}, ({self.expr(e[2])} % 6), {self.expr(e[3])})"
        if tag == "reven":
            return f"even(({self.expr(e[1])} % 16))"
        if tag == "rdown":
            return f"(rdown(({self.expr(e[1])} % 6), ({self.expr(e[2])} % 8)) catch {self.expr(e[3])})"
        if tag == "mindex":
            return f"{e[1]}[({self.expr(e[2])} % {mat['rows']})][({self.expr(e[3])} % {mat['cols']})]"
        if tag == "rindex":
            return f"{e[1]}[({self.expr(e[2])} % {mat['cols']})]"
        if tag == "lblk":
            self.blocks += 1
            n = self.blocks
            return f"(blk{n}: {{ if ({self.expr(e[1])}) break :blk{n} {self.expr(e[2])}; break :blk{n} {self.expr(e[3])}; }})"
        if tag == "bitop":
            _, op, ty, a = e
            if op in ("popCount", "clz", "ctz"):
                return self.runtime([(ty, self.expr(a))], lambda x: f"@as(u32, @{op}({x}))")
            return self.runtime([(ty, self.expr(a))], lambda x: f"@{op}({x})")
        if tag == "sat":
            return self.runtime([(e[2], self.expr(e[3])), (e[2], self.expr(e[4]))], lambda x, y: f"({x} {e[1]} {y})")
        if tag == "minmax":
            return self.runtime([(e[2], self.expr(e[3])), (e[2], self.expr(e[4]))], lambda x, y: f"@{e[1]}({x}, {y})")
        if tag == "iabs":
            return self.runtime([(e[1], self.expr(e[2]))],
                                lambda x: f"@as(u32, @truncate(@as(u128, @abs({x}))))")
        if tag == "optp_deref":
            return self.runtime([(f"?*{self.var_types[e[1]]}", e[1])], lambda p: f"{p}.?.*")
        if tag == "bfield":
            return self.runtime([("B", e[1])], lambda u: f"{u}.{e[2]}")
        if tag == "fpcall":
            return f"(if ({self.expr(e[1])}) &{e[2]} else &{e[3]})({', '.join(self.expr(a) for a in e[4])})"
        if tag == "sindex0":
            return f"{e[1]}[({self.expr(e[2])} % {shape['sarr'] + 1})]"
        if tag == "sslice":
            return self.runtime([("usize", f"{self.expr(e[2])} % {shape['sarr'] + 1}")],
                                lambda h: f"@as(u32, @intCast({e[1]}[0..{h} :0].len))")
        if tag == "aload":
            return f"@atomicLoad({self.var_types[e[1]]}, &{e[1]}, .{e[2]})"
        raise ValueError(tag)


# --- mem profile: unions in memory -------------------------------------------------------
#
# `const MU = union(enum) { a: A, b: B, n };` as a local, the `u` field of `const MS = struct { k: u8,
# u: MU };` and the items of a `[2]MU`, reached directly or through a `*MU` (a place, see
# MEM_STMT_TAGS): written whole (`place = .{ .a = t }`, the payload computed first) and by field
# (`place.a op= e`, the tag checked first), switched on by value and by payload pointer (`|*p|`),
# a field pointer `&place.a` (tag checked) used as any `*A`, and `place == .a`. A union with a live
# field pointer is not written whole (the pointer would then reach another member's bytes; the
# checker's pins). `const XU = extern union { w: u32, h: [2]u16, b: [4]u8 };` and `const PU = packed
# union { x: uN, y: iN };` are written and read through every member, also through member pointers
# (little-endian: both targets are).

class MemGen(LangGen):
    def draw_shape(self):
        shape = super().draw_shape()
        a, b = self.rng.sample(shape["ints"] + ["u32", "i32", "u8"], 2)
        shape.update({"mu": {"a": a, "b": b}, "pu": self.rng.randint(2, 32)})
        return shape

    def extra_scope(self):
        return {**super().extra_scope(), "mus": [], "mss": [], "muas": [], "mups": {}, "pins": [], "xus": [],
                "pus": []}

    def lang_kinds(self, depth):
        mem = ["let_mu", "let_ms", "let_mua", "set_u", "set_u", "fset_u", "fset_u", "ptr_u", "ptr_u", "fptr_u",
               "fptr_u", "swp_u", "set_msk", "let_xu", "set_xu", "set_xu", "xptr", "let_pu", "set_pu"]
        if depth < 3:
            mem += ["sw_u", "sw_u"]
        return super().lang_kinds(depth) + mem * 2

    def root(self, place):
        return self.scope["mups"][place[1]] if place[0] == "up" else place[1]

    def places(self, whole=False):
        """The union places in scope; `whole`: those that may be written whole (no live field pointer)."""
        sc = self.scope
        found = [["uv", n] for n in sc["mus"]] + [["us", n] for n in sc["mss"]] \
            + [["ua", n, k] for n in sc["muas"] for k in (0, 1)] + [["up", q] for q in sorted(sc["mups"])]
        return [p for p in found if self.root(p) not in sc["pins"]] if whole else found

    def mu_value(self):
        tag = self.rng.choice("aabbn")
        return [tag, None if tag == "n" else self.expr(self.shape["mu"][tag], 2)]

    def _place(self, whole=False):
        places = self.places(whole)
        return self.rng.choice(places) if places else None

    def s_let_mu(self, depth, loop, in_defer):
        name, value = self.fresh("mu"), self.mu_value()
        self.scope["mus"].append(name)
        return ["let_mu", name, *value]

    def s_let_ms(self, depth, loop, in_defer):
        name, k, value = self.fresh("ms"), self.expr("u8", 2), self.mu_value()
        self.scope["mss"].append(name)
        return ["let_ms", name, k, *value]

    def s_let_mua(self, depth, loop, in_defer):
        name, items = self.fresh("ma"), [self.mu_value(), self.mu_value()]
        self.scope["muas"].append(name)
        return ["let_mua", name, items]

    def s_set_u(self, depth, loop, in_defer):
        place = self._place(whole=True)
        return None if place is None else ["set_u", place, *self.mu_value()]

    def s_fset_u(self, depth, loop, in_defer):
        place, tag = self._place(), self.rng.choice("ab")
        if place is None:
            return None
        return ["fset_u", place, tag, self.rng.choice(["=", "+%="]), self.expr(self.shape["mu"][tag], 2)]

    def s_ptr_u(self, depth, loop, in_defer):
        place = self._place()
        if place is None or place[0] == "up":
            return None
        name = self.fresh("uq")
        self.scope["mups"][name] = self.root(place)
        return ["ptr_u", name, place]

    def s_fptr_u(self, depth, loop, in_defer):
        place, tag = self._place(), self.rng.choice("ab")
        if place is None:
            return None
        name = self.fresh("q")
        self.scope["ptrs"][name] = self.shape["mu"][tag]
        self.scope["pins"].append(self.root(place))
        return ["fptr_u", name, place, tag]

    def s_sw_u(self, depth, loop, in_defer):
        place = self._place()
        if place is None:
            return None
        arms = []
        for tag in "ab":
            cap = self.fresh("c")
            self.scope["vals"][cap] = self.shape["mu"][tag]
            arms.append([cap, self.block(depth + 1, loop, True)])
            del self.scope["vals"][cap]
        return ["sw_u", place, arms + [self.block(depth + 1, loop, False)]]

    def s_swp_u(self, depth, loop, in_defer):
        place = self._place()
        if place is None:
            return None
        arms = [[self.fresh("pp"), self.rng.choice(["=", "+%="]), self.expr(self.shape["mu"][tag], 2)] for tag in "ab"]
        return ["swp_u", place, *arms]

    def s_set_msk(self, depth, loop, in_defer):
        name = self._pick("mss")
        return None if name is None else ["set_msk", name, self.rng.choice(["=", "+%="]), self.expr("u8", 2)]

    def s_let_xu(self, depth, loop, in_defer):
        name, init = self.fresh("xu"), self.expr("u32", 2)
        self.scope["xus"].append(name)
        return ["let_xu", name, init]

    def xu_item(self):
        member = self.rng.choice(sorted(XU_MEMBERS))
        return member, self.rng.randrange(XU_MEMBERS[member][1])

    def s_set_xu(self, depth, loop, in_defer):
        name = self._pick("xus")
        if name is None:
            return None
        member, k = self.xu_item()
        return ["set_xu", name, member, k, self.rng.choice(["=", "+%="]), self.expr(XU_MEMBERS[member][0], 2)]

    def s_xptr(self, depth, loop, in_defer):
        source = self._pick("xus")
        if source is None:
            return None
        (member, k), name = self.xu_item(), self.fresh("q")
        self.scope["ptrs"][name] = XU_MEMBERS[member][0]
        return ["xptr", name, source, member, k]

    def s_let_pu(self, depth, loop, in_defer):
        name, field = self.fresh("pn"), self.rng.choice("xy")
        built = ["let_pu", name, field, self.expr(pu_type(self.shape, field), 2)]
        self.scope["pus"].append(name)
        return built

    def s_set_pu(self, depth, loop, in_defer):
        name, field = self._pick("pus"), self.rng.choice("xy")
        return None if name is None else ["set_pu", name, field, self.expr(pu_type(self.shape, field), 2)]

    def lang_expr(self, ty, depth):
        rng, sc, shape = self.rng, self.scope, self.shape
        places, kinds = self.places(), []
        if places and ty in shape["mu"].values():
            kinds += ["ufield", "ufield"]
        if places and ty == "bool":
            kinds.append("uis")
        if sc["mss"] and ty == "u8":
            kinds.append("msk")
        if sc["xus"] and ty in ("u32", "u16", "u8"):
            kinds += ["xread", "xread"]
        if sc["pus"] and ty in (pu_type(shape, "x"), pu_type(shape, "y")):
            kinds.append("pread")
        if not kinds or rng.random() < 0.4:
            return super().lang_expr(ty, depth)
        kind = rng.choice(kinds)
        if kind == "ufield":
            return ["ufield", rng.choice(places), rng.choice([f for f in "ab" if shape["mu"][f] == ty])]
        if kind == "uis":
            return ["uis", rng.choice(places), rng.choice("abn")]
        if kind == "msk":
            return ["msk", self._pick("mss")]
        if kind == "xread":
            member = next(m for m, (t, _) in XU_MEMBERS.items() if t == ty)
            return ["xread", self._pick("xus"), member, rng.randrange(XU_MEMBERS[member][1])]
        return ["pread", self._pick("pus"), "x" if ty[0] == "u" else "y"]


class MemChecker(LangChecker):
    def check_shape(self):
        super().check_shape()
        mu, pu = self.shape["mu"], self.shape["pu"]
        if sorted(mu) != ["a", "b"] or not all(is_int(t) for t in mu.values()) \
                or isinstance(pu, bool) or not isinstance(pu, int) or not 2 <= pu <= 32:
            raise TypeError_("types: mem")

    def pinned(self, root):
        return any(f"pin {root}" in scope for scope in self.scopes)

    def place(self, p):
        """Check a union place; its root variable."""
        if not isinstance(p, list) or not p:
            raise TypeError_("union place")
        if p[0] in ("uv", "us") and len(p) == 2:
            self.need(p[1], "mu" if p[0] == "uv" else "ms")
            return p[1]
        if p[0] == "ua" and len(p) == 3:
            self.need(p[1], "mua")
            self._count(p[2], 0, 1)
            return p[1]
        if p[0] == "up" and len(p) == 2:
            return self.need(p[1], "mup")
        raise TypeError_("union place")

    def mu_value(self, tag, e):
        if tag == "n":
            if e is not None:
                raise TypeError_("void member")
        elif tag in ("a", "b"):
            self.expr(e, self.shape["mu"][tag])
        else:
            raise TypeError_("union member")

    def member(self, tag):
        if tag not in ("a", "b"):
            raise TypeError_("union member")
        return self.shape["mu"][tag]

    def xu_item(self, member, k):
        if member not in XU_MEMBERS:
            raise TypeError_("extern union member")
        self._count(k, 0, XU_MEMBERS[member][1] - 1)
        return XU_MEMBERS[member][0]

    def pu_field(self, field):
        if field not in ("x", "y"):
            raise TypeError_("packed union field")
        return pu_type(self.shape, field)

    def lang_stmt(self, s, loop):
        tag = s[0]
        if tag not in MEM_STMT_TAGS:
            return super().lang_stmt(s, loop)
        if tag == "let_mu":
            _, name, t, e = s
            self.mu_value(t, e)
            self._declare(name, ("mu", None))
        elif tag == "let_ms":
            _, name, k, t, e = s
            self.expr(k, "u8")
            self.mu_value(t, e)
            self._declare(name, ("ms", None))
        elif tag == "let_mua":
            _, name, items = s
            if not isinstance(items, list) or len(items) != 2 or not all(isinstance(i, list) and len(i) == 2
                                                                          for i in items):
                raise TypeError_("union array")
            for t, e in items:
                self.mu_value(t, e)
            self._declare(name, ("mua", None))
        elif tag == "set_u":
            _, place, t, e = s
            self.mu_value(t, e)
            if self.pinned(self.place(place)):
                raise TypeError_("a union with a live field pointer written whole")
        elif tag == "fset_u":
            _, place, t, op, e = s
            self.place(place)
            ty = self.member(t)
            self._op(op, ty)
            self.expr(e, ty)
        elif tag == "ptr_u":
            _, name, place = s
            if place[0] == "up":
                raise TypeError_("pointer to a union pointer's target")
            self._declare(name, ("mup", self.place(place)))
        elif tag == "fptr_u":
            _, name, place, t = s
            root = self.place(place)
            self._declare(name, ("ptr", self.member(t)))
            self.scopes[-1][f"pin {root}"] = ("pin", None)
        elif tag == "sw_u":
            _, place, arms = s
            self.place(place)
            if not isinstance(arms, list) or len(arms) != 3:
                raise TypeError_("union switch")
            for t, (cap, body) in zip("ab", arms):
                self.scopes.append({})
                self._declare(cap, ("val", self.member(t)))
                self.block(body, loop, False)
                self.scopes.pop()
            self.block(arms[2], loop, False)
        elif tag == "swp_u":
            _, place, *arms = s
            self.place(place)
            if len(arms) != 2:
                raise TypeError_("union payload switch")
            for t, (cap, op, e) in zip("ab", arms):
                ty = self.member(t)
                self._op(op, ty)
                self.expr(e, ty)  # before the capture exists: the operand cannot name it
                self.scopes.append({})
                self._declare(cap, ("payload", ty))  # only checks that the capture's name is fresh
                self.scopes.pop()
        elif tag == "set_msk":
            _, name, op, e = s
            self.need(name, "ms")
            self._op(op, "u8")
            self.expr(e, "u8")
        elif tag == "let_xu":
            self.expr(s[2], "u32")
            self._declare(s[1], ("xu", None))
        elif tag == "set_xu":
            _, name, member, k, op, e = s
            self.need(name, "xu")
            ty = self.xu_item(member, k)
            self._op(op, ty)
            self.expr(e, ty)
        elif tag == "xptr":
            _, name, source, member, k = s
            self.need(source, "xu")
            self._declare(name, ("ptr", self.xu_item(member, k)))
        else:  # let_pu, set_pu
            _, name, field, e = s
            self.expr(e, self.pu_field(field))
            if tag == "let_pu":
                self._declare(name, ("pu", None))
            else:
                self.need(name, "pu")

    def lang_expr(self, e, ty):
        tag = e[0]
        if tag not in MEM_EXPR_TAGS:
            return super().lang_expr(e, ty)
        if ty != self.infer(e):
            raise TypeError_(f"{tag} type")
        if tag in ("ufield", "uis"):
            self.place(e[1])
            if tag == "ufield":
                self.member(e[2])
            elif e[2] not in ("a", "b", "n"):
                raise TypeError_("union tag")
        elif tag == "msk":
            self.need(e[1], "ms")
        elif tag == "xread":
            self.need(e[1], "xu")
            self.xu_item(e[2], e[3])
        else:
            self.need(e[1], "pu")
            self.pu_field(e[2])


class _BitsView:
    """A pointer into the storage of an `extern` or `packed` union (`cell[0]`, an unsigned integer):
    the `ty` bits from bit `offset`, little-endian. `view[0]` reads and writes like a variable cell."""

    def __init__(self, cell, offset, ty):
        self.cell, self.offset, self.ty = cell, offset, ty
        self.mask = (1 << bits(ty)) - 1

    def __getitem__(self, k):
        return wrap(self.ty, self.cell[0] >> self.offset)

    def __setitem__(self, k, value):
        self.cell[0] = (self.cell[0] & ~(self.mask << self.offset)) | ((value & self.mask) << self.offset)


class MemMachine(LangMachine):
    """A union value is `[tag, payload cell]` (`[None]` for `n`), so a payload or field pointer is
    the payload cell; an `extern` or `packed` union is its storage bits (`_BitsView`), a `packed`
    one with the member written last, whose type gave the padding bits."""

    def place_cell(self, p, env):
        cell = self.cell(env, p[1])
        if p[0] == "us":
            return cell[0]["u"]
        if p[0] == "ua":
            return cell[0][p[2]]
        return cell[0] if p[0] == "up" else cell

    def mu_new(self, tag, e, env):
        return [tag, [None if tag == "n" else self.expr(e, env)]]

    @staticmethod
    def active(cell, tag):
        if cell[0][0] != tag:
            raise _Panic("inactiveUnionField")
        return cell[0][1]

    def xu_view(self, env, name, member, k):
        ty = XU_MEMBERS[member][0]
        return _BitsView(self.cell(env, name), bits(ty) * k, ty)

    def pu_read(self, env, name, field):  # both fields cover every bit
        value, written = self.cell(env, name)
        n = self.shape["pu"]
        if self.extended_padding and field != written and n not in (8, 16, 32) and value >> (n - 1):
            raise _Illegal("packedUnionPadding", "unspecified")
        return wrap(pu_type(self.shape, field), value)

    def pu_written(self, field, e, env):
        return [self.expr(e, env) & ((1 << self.shape["pu"]) - 1), field]

    def stmt(self, s, env, defers):
        tag = s[0]
        if tag not in MEM_STMT_TAGS:
            return super().stmt(s, env, defers)
        self.tick()
        mu = self.shape["mu"]
        if tag == "let_mu":
            env[-1][s[1]] = [self.mu_new(s[2], s[3], env)]
        elif tag == "let_ms":
            k = self.expr(s[2], env)
            env[-1][s[1]] = [{"k": [k], "u": [self.mu_new(s[3], s[4], env)]}]
        elif tag == "let_mua":
            env[-1][s[1]] = [[[self.mu_new(t, e, env)] for t, e in s[2]]]
        elif tag == "set_u":
            value = self.mu_new(s[2], s[3], env)  # rendered through a temporary: the payload first
            self.place_cell(s[1], env)[0] = value
        elif tag == "fset_u":
            _, place, t, op, e = s
            self.assign(self.active(self.place_cell(place, env), t), op, mu[t], lambda: self.expr(e, env))
        elif tag == "ptr_u":
            env[-1][s[1]] = [self.place_cell(s[2], env)]
        elif tag == "fptr_u":
            env[-1][s[1]] = [self.active(self.place_cell(s[2], env), s[3])]
        elif tag == "sw_u":
            active, payload = self.place_cell(s[1], env)[0]
            if active == "n":
                self.block(s[2][2], env)
            else:
                cap, body = s[2][0 if active == "a" else 1]
                env.append({cap: [payload[0]]})
                try:
                    self.block(body, env)
                finally:
                    env.pop()
        elif tag == "swp_u":
            active, payload = self.place_cell(s[1], env)[0]
            if active != "n":
                _, op, e = s[2 if active == "a" else 3]
                self.assign(payload, op, mu[active], lambda: self.expr(e, env))
        elif tag == "set_msk":
            self.assign(self.cell(env, s[1])[0]["k"], s[2], "u8", lambda: self.expr(s[3], env))
        elif tag == "let_xu":
            env[-1][s[1]] = [self.expr(s[2], env)]
        elif tag == "set_xu":
            _, name, member, k, op, e = s
            self.assign(self.xu_view(env, name, member, k), op, XU_MEMBERS[member][0], lambda: self.expr(e, env))
        elif tag == "xptr":
            env[-1][s[1]] = [self.xu_view(env, *s[2:])]
        elif tag == "let_pu":
            env[-1][s[1]] = self.pu_written(s[2], s[3], env)
        else:  # set_pu
            self.cell(env, s[1])[:] = self.pu_written(s[2], s[3], env)

    def lang_expr(self, e, env):
        tag = e[0]
        if tag == "ufield":
            return self.active(self.place_cell(e[1], env), e[2])[0]
        if tag == "uis":
            return self.place_cell(e[1], env)[0][0] == e[2]
        if tag == "msk":
            return self.cell(env, e[1])[0]["k"][0]
        if tag == "xread":
            return self.xu_view(env, *e[1:])[0]
        if tag == "pread":
            return self.pu_read(env, e[1], e[2])
        return super().lang_expr(e, env)


class MemRenderer(LangRenderer):
    def lang_source(self):
        shape = self.shape
        mu, n = shape["mu"], shape["pu"]
        return super().lang_source() + [
            f"const MU = union(enum) {{ a: {mu['a']}, b: {mu['b']}, n }};", "const MS = struct { k: u8, u: MU };",
            "const XU = extern union { w: u32, h: [2]u16, b: [4]u8 };",
            f"const PU = packed union {{ x: u{n}, y: i{n} }};", ""]

    @staticmethod
    def place(p):
        return {"uv": p[1], "us": f"{p[1]}.u", "up": f"{p[1]}.*", "ua": f"{p[1]}[{p[-1]}]"}[p[0]]

    def mu_init(self, tag, e):
        return ".n" if tag == "n" else f".{{ .{tag} = {self.expr(e)} }}"

    @staticmethod
    def xu_item(name, member, k):
        return f"{name}.w" if member == "w" else f"{name}.{member}[{k}]"

    @staticmethod
    def var(pad, name, ty, init):
        # Always a run-time `var`: Sema would fold a comptime-known union's field reads and checks.
        return [f"{pad}var {name}: {ty} = {init};", f"{pad}_ = &{name};"]

    def lang_stmt(self, s, indent, refs):
        tag = s[0]
        if tag not in MEM_STMT_TAGS:
            return super().lang_stmt(s, indent, refs)
        pad = "    " * indent
        if tag == "let_mu":
            return self.var(pad, s[1], "MU", self.mu_init(s[2], s[3]))
        if tag == "let_ms":
            return self.var(pad, s[1], "MS", f".{{ .k = {self.expr(s[2])}, .u = {self.mu_init(s[3], s[4])} }}")
        if tag == "let_mua":
            return self.var(pad, s[1], "[2]MU", ".{ " + ", ".join(self.mu_init(t, e) for t, e in s[2]) + " }")
        if tag == "set_u":
            place, t, e = self.place(s[1]), s[2], s[3]
            if t == "n":
                return [f"{pad}{place} = .n;"]
            self.blocks += 1
            temp = f"ut{self.blocks}"  # no generated name starts with `ut`
            return [f"{pad}{{", f"{pad}    const {temp}: {self.shape['mu'][t]} = {self.expr(e)};",
                    f"{pad}    {place} = .{{ .{t} = {temp} }};", f"{pad}}}"]
        if tag == "fset_u":
            return [f"{pad}{self.place(s[1])}.{s[2]} {s[3]} {self.expr(s[4])};"]
        if tag == "ptr_u":
            return self.addr_decl(pad, s[1], f"&{self.place(s[2])}", refs)
        if tag == "fptr_u":
            return self.addr_decl(pad, s[1], f"&{self.place(s[2])}.{s[3]}", refs)
        if tag == "sw_u":
            lines = [f"{pad}switch ({self.place(s[1])}) {{"]
            for t, (cap, body) in zip("ab", s[2]):
                capture = f" |{cap}|" if self._uses(cap, refs) else ""
                lines += [f"{pad}    .{t} =>{capture} {{"] + self.block(body, indent + 2, refs) + [f"{pad}    }},"]
            return lines + [f"{pad}    .n => {{"] + self.block(s[2][2], indent + 2, refs) + [f"{pad}    }},", f"{pad}}}"]
        if tag == "swp_u":
            lines = [f"{pad}switch ({self.place(s[1])}) {{"]
            for t, (cap, op, e) in zip("ab", s[2:]):
                lines += [f"{pad}    .{t} => |*{cap}| {{", f"{pad}        {cap}.* {op} {self.expr(e)};", f"{pad}    }},"]
            return lines + [f"{pad}    .n => {{}},", f"{pad}}}"]
        if tag == "set_msk":
            return [f"{pad}{s[1]}.k {s[2]} {self.expr(s[3])};"]
        if tag == "let_xu":
            return self.var(pad, s[1], "XU", f".{{ .w = {self.expr(s[2])} }}")
        if tag == "set_xu":
            return [f"{pad}{self.xu_item(*s[1:4])} {s[4]} {self.expr(s[5])};"]
        if tag == "xptr":
            return self.addr_decl(pad, s[1], f"&{self.xu_item(*s[2:5])}", refs)
        if tag == "let_pu":
            return self.var(pad, s[1], "PU", f".{{ .{s[2]} = {self.expr(s[3])} }}")
        return [f"{pad}{s[1]}.{s[2]} = {self.expr(s[3])};"]  # set_pu

    def lang_expr(self, e):
        tag = e[0]
        if tag == "ufield":
            return f"{self.place(e[1])}.{e[2]}"
        if tag == "uis":
            return f"({self.place(e[1])} == .{e[2]})"
        if tag == "msk":
            return f"{e[1]}.k"
        if tag == "xread":
            return self.xu_item(*e[1:])
        if tag == "pread":
            return f"{e[1]}.{e[2]}"
        return super().lang_expr(e)


# --- conc profile: threads ----------------------------------------------------------------
#
# `["par", x, [global, reverse, inline], cells, tasks]` declares the u32 `x`: `work` (or a task, one
# level deep) fills a shared struct, spawns one thread per task, joins them all and folds the struct
# into `x`. `global`: the struct is a global, not a local; `reverse`: the joins run in reverse order;
# `inline`: the spawning thread runs the last task itself, beside the others.
# A task is `{"args": [[name, type, expression]...], "body": [...], "ret": u32 expression}`: its
# arguments are evaluated before the first spawn, and it sees only them, its locals and the cells. Its
# value goes to its own item of the struct's `out`.
#
# No result depends on the schedule, by the form of every cell and its operations:
# - `["rmw", c, type, group, wrapped, init]`: atomic updates of one commuting group (`RMW_GROUPS`),
#   by `c_rmw` (`@atomicRmw`) or `c_cas` (a compare-exchange loop); no task sees an old value.
# - `["lock", l, kind, [[g, type, group, init]...], pair]`: `c_lock` updates of the `g` under the lock,
#   again of one commuting group each; `pair` is `[p, type, i, j]`, two variables that `g_pair` moves in
#   opposite directions, so `c_obs` reads their constant sum under the lock (a torn read differs).
# - `["pub", d, type, value, event]`: one task writes `d` once and publishes it by a release store of a
#   flag; `c_sub` reads the flag and, if set, the difference of `d` and its known value (always 0). With
#   `event`, `c_wait` of a later task waits for an event that is set after the write and reads `d`.
#   A task waits only for tasks before it, so there is no deadlock.
# - `["claim", k]`: the tasks that try `c_claim` compare-exchange `k`; exactly one of them wins.
# - `["own", o, type, init]`: an array with one item per task; `c_ptr` is a task's pointer to its item.
# Several tasks may panic on one input: the outcome is then any of their panics (`_Panic.also`).
# `threadlocal var fuzz_tl` (`tl`, `tl_set`) is one variable per thread.


def group_ops(ty, group):
    """The compound assignments of a lock-guarded variable's group (`max`/`min` have none)."""
    return {"add": ("+%=", "-%="), "xor": ("^=",), "or": ("|=",), "and": ("&=",)}.get(group, (group,))


def rmw_value(ty, op, old, value):
    """The new value of an `@atomicRmw` operation or a guarded update."""
    return wrap(ty, {"Add": old + value, "Sub": old - value, "And": old & value, "Or": old | value,
                     "Xor": old ^ value, "Max": max(old, value), "Min": min(old, value)}[op])


GUARD_OPS = {"+%=": "Add", "-%=": "Sub", "^=": "Xor", "|=": "Or", "&=": "And", "max": "Max", "min": "Min"}


def _contains(node, tags):
    return any(_tagged(n, tags) for _, n in _nodes(node))


def publications(tasks):
    """The `pub` cells of a block that one of its tasks publishes (a top-level `c_pub`)."""
    return {s[1] for task in tasks for s in task["body"] if s[0] == "c_pub"}


def low_u32(ty, e):
    """The expression `e` of type `ty` as the u32 of its low 32 bits (`Renderer.as_u32` as an AST)."""
    if ty[0] == "i":
        e, ty = ["conv", "bitcast", ty, f"u{bits(ty)}", e], f"u{bits(ty)}"
    return e if ty == "u32" else ["conv", "trunc" if bits(ty) > 32 else "widen", ty, "u32", e]


class ConcGen(LangGen):
    def __init__(self, seed, profile):
        super().__init__(seed, profile)
        self.par = None  # the cells of the enclosing block while a task is generated
        self.nest = 0
        self.main = False  # generating `work` outside a task: globals and allocation are allowed
        self.tame = self.rng.random() < 0.75
        # Relaxed atomics in load-buffering shape are outside the model unless premise ORD-02 admits
        # them (`--assume-no-lb`): half the programs use every ordering with it, half no relaxed read.
        self.relaxed = self.rng.randrange(2)
        if not self.relaxed:
            self.rmw_orders, self.load_orders = ("acquire", "acq_rel", "seq_cst"), ("acquire", "seq_cst")
        # Zig 0.14.1's AIR does not mark the address of a `threadlocal`, so the translator rejects one
        # (docs/air-json.md, `runtime_nav_ptr`): half the programs have none.
        self.tls = self.rng.randrange(2)

    def program(self):
        rng = self.rng
        self.globals = [self.global_decl(k) for k in range(rng.randint(0, 2))]
        shared, self.globals = self.globals, []  # only `work` sees the globals: another function may run in a thread
        for k in range(rng.randint(0, 2)):
            params = [[f"p{j}", rng.choice(["u32", "i32"])] for j in range(rng.randint(0, 2))]
            self.funcs.append(self.function(f"f{k}", params, rng.random() < 0.4))
        self.globals, self.main = shared, True
        self.funcs.append(self.function("work", [["p0", "u32"], ["p1", "u32"]], False))
        return {"seed": self.seed, "globals": self.globals, "funcs": self.funcs, "profile": self.profile,
                "types": self.shape, "relaxed": self.relaxed}

    def function(self, name, params, err):
        if name != "work":
            return super().function(name, params, err)
        self.scope = {"vals": dict(params), "muts": {g["name"]: g["ty"] for g in self.globals}, "ptrs": {}, "unions": [],
                      "arrays": [], "slices": {}, "opts": [], "structs": [], **self.extra_scope()}
        self.err, self.loops, self.lblocks = False, [], []
        rng, acc = self.rng, self.fresh("x")
        body = [["let", acc, "u32", self.expr("u32", 2)]]
        self.scope["muts"][acc] = "u32"
        for k in range(rng.choice((1, 1, 2))):
            body += [self.stmt(2, False, False) for _ in range(rng.randint(0, 2))]
            body += self.nested(self.s_par(0, False, False), acc)
        return {"name": name, "params": params, "err": err, "body": body,
                "ret": ["bin", "^", self.expr("u32", 1), ["var", acc]]}

    def nested(self, par, acc):
        """The block and the statement that folds its value into `acc`, plain or in nested control flow."""
        rng = self.rng
        block, shape = [par, ["set", acc, rng.choice(["^=", "+%="]), ["var", par[1]]]], rng.random()
        if shape > 0.45:
            return block
        del self.scope["vals"][par[1]]  # visible in its own block only
        if shape < 0.15:
            return [["while", self.fresh("lp"), 2, block]]
        if shape < 0.3:
            return [["if", self.expr("bool", 1), block, [["set", acc, "+%=", ["lit", "u32", 1]]]]]
        return [["lblock", self.fresh("lb"), [["defer", [["set", acc, "+%=", ["lit", "u32", 3]]]], *block]]]

    # A tame program's operations are guarded, so that most outcomes are values of a joined block; the
    # other quarter of the programs also panics in its threads.
    TAME_NONE = {"unwrap", "cunreach", "try", "optp_deref", "bfield", "sslice"}

    def tamed(self, e):
        """`e`, guarded, or None (the caller draws another form)."""
        if not self.tame or e is None:
            return e
        tag = e[0]
        if tag in self.TAME_NONE or tag == "conv" and e[1] == "intcast":
            return None
        if tag in ("div", "shift", "f2i"):
            return e[:-1] + [True]
        if tag == "arith":
            return ["bin", e[1] + "%", e[3], e[4]]
        if tag == "neg":
            return ["bin", "-%", ["lit", e[1], 0], e[2]]
        return [{"uindex": "index", "usindex": "sindex"}.get(tag, tag), *e[1:]]

    def ext_expr(self, ty, depth):
        return self.tamed(super().ext_expr(ty, depth))

    def eexpr(self, depth):
        built = super().eexpr(depth)
        return built[:-1] + [True] if self.tame and built[0] == "efrom" else built

    def s_unreach_if(self, depth, loop, in_defer):
        return None if self.tame else super().s_unreach_if(depth, loop, in_defer)

    def s_memcpy(self, depth, loop, in_defer):
        return None if self.tame else super().s_memcpy(depth, loop, in_defer)

    # Allocation goes through one global allocator, which is not thread-safe: `work` only.
    def s_with_alloc(self, depth, loop, in_defer):
        return super().s_with_alloc(depth, loop, in_defer) if self.main else None

    def s_with_create(self, depth, loop, in_defer):
        return super().s_with_create(depth, loop, in_defer) if self.main else None

    def s_with_arena(self, depth, loop, in_defer):
        return super().s_with_arena(depth, loop, in_defer) if self.main else None

    def lang_kinds(self, depth):
        kinds = super().lang_kinds(depth)
        if self.par is not None:
            kinds += ["conc"] * 30
        return kinds + ["tl_set"] * self.sees_tl()

    def sees_tl(self):
        return self.tls and (self.main or self.par is not None)

    def stmt(self, depth, loop, in_defer):
        if in_defer and self.par is not None and self.rng.random() < 0.4:  # cleanup that other threads see
            built = self.s_conc(depth, loop, True)
            if built is not None:
                return built
        return super().stmt(depth, loop, in_defer)

    def lang_expr(self, ty, depth):
        if ty == "u32" and self.sees_tl() and self.rng.random() < 0.1:
            return ["tl"]
        return self.tamed(super().lang_expr(ty, depth))

    def s_tl_set(self, depth, loop, in_defer):
        return ["tl_set", self.rng.choice(["=", "+%="]), self.expr("u32", 2)]

    def cells(self, *kinds):
        return [c for c in self.par if c[0] in kinds]

    def s_conc(self, depth, loop, in_defer):
        cells = self.cells("rmw", "lock", "claim") if in_defer else self.par
        if not cells:
            return None
        rng, cell = self.rng, self.rng.choice(cells)
        kind, name = cell[:2]
        if kind == "rmw":
            op, order, e = rng.choice(RMW_GROUPS[cell[3]]), rng.choice(self.rmw_orders), self.expr(cell[2], 2)
            if rng.random() < 0.7:
                return ["c_rmw", name, op, order, e]
            return ["c_cas", name, op, order, rng.randrange(2), e]
        if kind == "lock":
            return self.lock_stmt(cell, in_defer)
        if kind == "claim":
            return ["c_claim", name, rng.choice(["acq_rel", "seq_cst"])]
        local = self.fresh("cl")
        if kind == "own":
            self.scope["ptrs"][local] = cell[2]
            return ["c_ptr", local, cell[2], name]
        # `c_wait` needs an event that an earlier task sets (`task`).
        self.scope["vals"][local] = cell[2]
        return ["c_wait" if name in self.waits and rng.random() < 0.7 else "c_sub", local, cell[2], name]

    def lock_stmt(self, cell, in_defer, floor=0):
        rng, (_, name, _, guarded, pair) = self.rng, cell
        if pair and not in_defer and rng.random() < 0.4:
            local = self.fresh("cl")
            self.scope["vals"][local] = pair[1]
            return ["c_obs", local, pair[1], name, rng.randrange(2)]
        updates = []
        for _ in range(rng.randint(1, 3)):
            if pair and rng.random() < 0.4:
                updates.append(["g_pair", pair[0], self.expr(pair[1], 1)])
            elif guarded:
                g, ty, group, _ = rng.choice(guarded)
                updates.append(["g_set", g, rng.choice(group_ops(ty, group)), self.expr(ty, 1)])
        # A second lock inside, always a later one of the block: one order for every thread.
        later = self.cells("lock")
        later = later[later.index(cell) + 1:]
        if later and rng.random() < 0.3:
            built = self.lock_stmt(rng.choice(later), True)
            updates.insert(rng.randint(0, len(updates)), built)
        return ["c_lock", name, rng.choice(["defer", "end"]), updates]

    def new_cells(self):
        rng, cells = self.rng, []
        ints = self.shape["ints"] + ["u32", "i32", "u8", "u64"]
        for _ in range(rng.randint(1, 4)):
            kind = rng.choice(["rmw", "rmw", "lock", "lock", "pub", "claim", "own"])
            name = self.fresh({"rmw": "ca", "lock": "cm", "pub": "cd", "claim": "ck", "own": "co"}[kind])
            if kind == "rmw":
                ty = rng.choice(ATOMIC_TYPES)
                cells.append([kind, name, ty, rng.choice(sorted(RMW_GROUPS)), rng.randrange(2), self.expr(ty, 1)])
            elif kind == "lock":
                guarded = []
                for _ in range(rng.randint(0, 2)):
                    ty = rng.choice(ints)
                    guarded.append([self.fresh("cg"), ty, rng.choice(sorted(RMW_GROUPS)), self.expr(ty, 1)])
                ty = rng.choice(ints)
                pair = [self.fresh("cp"), ty, self.expr(ty, 1), self.expr(ty, 1)] \
                    if not guarded or rng.random() < 0.6 else None
                cells.append([kind, name, rng.choice(LOCK_KINDS), guarded, pair])
            elif kind == "pub":
                ty = rng.choice(ints)
                cells.append([kind, name, ty, self.expr(ty, 1), rng.randrange(2)])
            elif kind == "own":
                ty = rng.choice(ints)
                cells.append([kind, name, ty, self.expr(ty, 1)])
            else:
                cells.append([kind, name])
        return cells

    def s_par(self, depth, loop, in_defer):
        rng, name = self.rng, self.fresh("pr")
        cells = self.new_cells()
        count = rng.choice((1, 2, 2, 3)) if self.nest == 0 else rng.choice((1, 1, 2))
        inline = int(count > 1 and rng.random() < 0.4 or rng.random() < 0.1)
        args = [[[self.fresh("v"), ty, self.expr(ty, 2)] for ty in
                 (rng.choice(["u32", "i32", *self.shape["ints"]]) for _ in range(rng.randint(0, 2)))]
                for _ in range(count)]
        published = {c[1]: rng.randrange(count) for c in cells if c[0] == "pub"}
        saved = (self.scope, self.par, self.main, self.loops, self.lblocks, self.globals)
        self.main, self.globals = False, []
        self.nest += 1
        tasks = []
        for k in range(count):
            self.par = cells
            self.loops, self.lblocks = [], []
            self.scope = {"vals": {n: ty for n, ty, _ in args[k]}, "muts": {}, "ptrs": {}, "unions": [], "arrays": [],
                          "slices": {}, "opts": [], "structs": [], **self.extra_scope()}
            self.waits = {c[1] for c in cells if c[0] == "pub" and c[4] and published[c[1]] < k}
            tasks.append(self.task(args[k], [c for c in cells if c[0] == "pub" and published[c[1]] == k]))
        self.nest -= 1
        self.scope, self.par, self.main, self.loops, self.lblocks, self.globals = saved
        self.scope["vals"][name] = "u32"
        return ["par", name, [rng.randrange(2), rng.randrange(2), inline], cells, tasks]

    def task(self, args, publishes):
        rng, body = self.rng, []
        for _ in range(rng.randint(1, 3)):
            body.append(self.stmt(2 if rng.random() < 0.5 else 3, False, False))
        observed = []  # what the task saw of the others goes into its value
        for _ in range(rng.randint(1, 4)):
            built = self.s_conc(2, False, False)
            if built is None:
                continue
            body.append(built)
            if built[0] in CONC_LOCALS:
                observed.append(low_u32(built[2], ["var", built[1]]))
            elif built[0] == "c_ptr":
                body.append(["store", built[1], rng.choice(["=", "+%=", "+%="]), self.expr(built[2], 2)])
        if self.nest == 1 and rng.random() < 0.12:
            cells, waits = self.par, self.waits
            built = self.s_par(3, False, False)
            self.par, self.waits = cells, waits
            body.append(built)
            observed.append(["var", built[1]])
        # An event must be set on every path: publish before the first statement that may return.
        stop = next((k for k, s in enumerate(body) if _contains(s, ("return",))), len(body))
        for cell in publishes:
            body.insert(rng.randint(0, stop), ["c_pub", cell[1]])
            stop += 1
        ret = self.expr("u32", 2)
        for e in observed + [["tl"]] * (self.tls and rng.randrange(2)):
            ret = ["bin", "+%", ["bin", "*%", ret, ["lit", "u32", 31]], e]
        return {"args": args, "body": body, "ret": ret}


class ConcChecker(LangChecker):
    def __init__(self, program):
        super().__init__(program)
        self.shared = self.globals
        self.main, self.par, self.nest = False, None, 0
        self._count(program["relaxed"], 0, 1)

    def function(self, f):
        self.main = f["name"] == "work"
        self.globals = self.shared if self.main else {}  # another function may run in a thread
        super().function(f)

    def stmt(self, s, loop, in_defer):
        tag = s[0]
        if tag in EXT_STMT_TAGS and tag != "unreach_if" or tag == "with_arena":
            if not self.main:
                raise TypeError_("allocation outside work")
        if in_defer and tag in ("c_rmw", "c_cas", "c_lock", "c_claim"):
            self.in_defer = True
            self.conc_stmt(s, -1)
        else:
            super().stmt(s, loop, in_defer)

    def lang_stmt(self, s, loop):
        if s[0] in CONC_STMT_TAGS:
            self.conc_stmt(s, -1)
        else:
            super().lang_stmt(s, loop)

    def thread_state(self):
        if not self.main and self.par is None:
            raise TypeError_("thread-local variable outside work and tasks")

    def lang_expr(self, e, ty):
        if e[0] != "tl":
            super().lang_expr(e, ty)
        elif len(e) != 1 or ty != "u32":
            raise TypeError_("tl")
        else:
            self.thread_state()

    def cell(self, name, kind):
        if self.par is None or name not in self.par["cells"] or self.par["cells"][name][0] != kind:
            raise TypeError_(f"{name} is not a {kind} cell")
        return self.par["cells"][name]

    def conc_stmt(self, s, held):
        """A conc statement; `held`: the index of the innermost lock held (-1: none)."""
        tag = s[0]
        if tag == "par":
            self.par_stmt(s)
        elif tag == "tl_set":
            self.thread_state()
            self._op(s[1], "u32")
            self.expr(s[2], "u32")
        elif tag in ("c_rmw", "c_cas"):
            cell = self.cell(s[1], "rmw")
            if s[2] not in RMW_GROUPS[cell[3]] or s[3] not in RMW_ORDERS:
                raise TypeError_("atomic update")
            if tag == "c_cas":
                self._count(s[4], 0, 1)
            self.expr(s[-1], cell[2])
        elif tag == "c_lock":
            _, name, style, updates = s
            _, _, _, guarded, pair = self.cell(name, "lock")
            index = list(self.par["cells"]).index(name)
            if index <= held:
                raise TypeError_("lock order")
            if style not in ("defer", "end"):
                raise TypeError_("lock style")
            for u in updates:
                if u[0] == "c_lock":
                    self.conc_stmt(u, index)
                elif u[0] == "g_pair" and pair and u[1] == pair[0]:
                    self.expr(u[2], pair[1])
                elif u[0] == "g_set":
                    _, ty, group, _ = next(g for g in guarded + [[u[1], None, None, None]] if g[0] == u[1])
                    if ty is None or u[2] not in group_ops(ty, group):
                        raise TypeError_("guarded update")
                    self.expr(u[3], ty)
                else:
                    raise TypeError_("statement under a lock")
        elif tag == "c_claim":
            self.cell(s[1], "claim")
            if s[2] not in ("acq_rel", "seq_cst"):
                raise TypeError_("claim order")
        elif tag == "c_pub":
            self.cell(s[1], "pub")
            if not any(s is top for top in self.par["body"]):
                raise TypeError_("a nested publication")
        elif tag == "c_obs":
            _, name, ty, lock, shared = s
            pair = self.cell(lock, "lock")[4]
            self._count(shared, 0, 1)
            if not pair or pair[1] != ty:
                raise TypeError_("c_obs")
            self._declare(name, ("val", ty))
        elif tag in ("c_sub", "c_wait"):
            _, name, ty, data = s
            cell = self.cell(data, "pub")
            if cell[2] != ty or data not in self.par["published"]:
                raise TypeError_(tag)
            if tag == "c_wait" and (not cell[4] or self.par["published"][data] >= self.par["index"]):
                raise TypeError_("c_wait: no earlier task sets the event")
            self._declare(name, ("val", ty))
        elif tag == "c_ptr":
            _, name, ty, own = s
            if self.cell(own, "own")[2] != ty:
                raise TypeError_("c_ptr")
            self._declare(name, ("ptr", ty))
        else:
            raise TypeError_(f"{tag} outside a lock")

    def par_cells(self, cells):
        found = {}
        for cell in cells:
            kind, name = cell[:2]
            self._unique(self.locals, name)
            found[name] = cell
            if kind == "rmw":
                _, _, ty, group, wrapped, init = cell
                if ty not in ATOMIC_TYPES or group not in RMW_GROUPS:
                    raise TypeError_("rmw cell")
                self._count(wrapped, 0, 1)
                self.expr(init, ty)
            elif kind == "lock":
                _, _, how, guarded, pair = cell
                if how not in LOCK_KINDS:
                    raise TypeError_("lock kind")
                for g, ty, group, init in guarded:
                    self._unique(self.locals, g)
                    if not self.int_ok(ty) or group not in RMW_GROUPS:
                        raise TypeError_("guarded variable")
                    self.expr(init, ty)
                if pair is not None:
                    self._unique(self.locals, pair[0])
                    if not self.int_ok(pair[1]):
                        raise TypeError_("guarded pair")
                    self.expr(pair[2], pair[1])
                    self.expr(pair[3], pair[1])
            elif kind in ("pub", "own"):
                if not self.int_ok(cell[2]):
                    raise TypeError_(kind)
                self.expr(cell[3], cell[2])
                if kind == "pub":
                    self._count(cell[4], 0, 1)
            elif kind != "claim" or len(cell) != 2:
                raise TypeError_("cell")
        return found

    def par_stmt(self, s):
        _, name, opts, cells, tasks = s
        if not self.main and self.nest != 1:
            raise TypeError_("par outside work and its tasks")
        if len(opts) != 3 or not 1 <= len(tasks) <= 4:
            raise TypeError_("par")
        for opt in opts:
            self._count(opt, 0, 1)
        found, published = self.par_cells(cells), {}
        for k, task in enumerate(tasks):
            for arg, ty, e in task["args"]:
                if not self.int_ok(ty):
                    raise TypeError_("task argument")
                self.expr(e, ty)
            for j, t in enumerate(task["body"]):
                if t[0] == "c_pub":
                    if t[1] in published or found[t[1]][4] and _contains(task["body"][:j], ("return",)):
                        raise TypeError_("publication")
                    published[t[1]] = k
        if any(c[0] == "pub" and c[4] and c[1] not in published for c in cells):
            raise TypeError_("an event that is never set")
        keys = ("scopes", "globals", "loops", "lblocks", "par", "main", "nest", "in_defer")
        saved = {key: getattr(self, key) for key in keys}
        for k, task in enumerate(tasks):
            self.scopes, self.globals, self.loops, self.lblocks = [{}], {}, [], []
            self.main, self.nest, self.in_defer = False, saved["nest"] + 1, False
            self.par = {"cells": found, "published": published, "index": k, "body": task["body"]}
            for arg, ty, _ in task["args"]:
                self._declare(arg, ("val", ty))
            if _block_exits(task["body"]):
                raise TypeError_("unreachable final return")
            self.block(task["body"] + [["return", task["ret"]]], loop=False, in_defer=False)
        for key, value in saved.items():
            setattr(self, key, value)
        self._declare(name, ("val", "u32"))


class _Blocked(Exception):
    """A task waits for an event that a panicking task did not set: the other panic is the outcome."""


class ConcMachine(LangMachine):
    """The reference runs the tasks one after the other. That is one schedule; every other one has the
    same value (see the head of this section), or panics in one of the tasks that panic here."""

    def __init__(self, program, fuel=200000, zig=None):
        super().__init__(program, fuel, zig)
        self.tl, self.cells, self.index = [TL_INIT], None, 0

    def lang_expr(self, e, env):
        return self.tl[0] if e[0] == "tl" else super().lang_expr(e, env)

    def lang_stmt(self, s, env):
        tag = s[0]
        if tag not in CONC_STMT_TAGS:
            super().lang_stmt(s, env)
        elif tag == "par":
            env[-1][s[1]] = [self.par_stmt(s, env)]
        elif tag == "tl_set":
            self.assign(self.tl, s[1], "u32", lambda: self.expr(s[2], env))
        elif tag in ("c_rmw", "c_cas"):
            cell = self.cells[s[1]]
            cell["v"] = rmw_value(cell["ty"], s[2], cell["v"], self.expr(s[-1], env))
        elif tag == "c_lock":
            for u in s[3]:
                if u[0] == "c_lock":
                    self.lang_stmt(u, env)
                    continue
                cell, value = self.cells[u[1]], self.expr(u[-1], env)
                if u[0] == "g_set":
                    cell["v"] = rmw_value(cell["ty"], GUARD_OPS[u[2]], cell["v"], value)
                else:
                    cell["v"] = [wrap(cell["ty"], cell["v"][0] + value), wrap(cell["ty"], cell["v"][1] - value)]
        elif tag == "c_claim":
            self.cells[s[1]]["v"] = 1
        elif tag == "c_pub":
            self.cells[s[1]]["set"] = True
        elif tag == "c_obs":
            cell = self.cells[self.cells[s[3]]["pair"]]
            env[-1][s[1]] = [wrap(s[2], sum(cell["v"]))]
        elif tag == "c_sub":
            env[-1][s[1]] = [0]
        elif tag == "c_wait":
            if not self.cells[s[3]]["set"]:
                raise _Blocked()
            env[-1][s[1]] = [self.cells[s[3]]["v"]]
        elif tag == "c_ptr":
            env[-1][s[1]] = [self.cells[s[3]]["v"][self.index]]

    def par_stmt(self, s, env):
        _, _, opts, declared, tasks = s
        cells = {}
        for cell in declared:
            kind, name = cell[:2]
            if kind == "rmw":
                cells[name] = {"ty": cell[2], "v": self.expr(cell[5], env)}
            elif kind == "lock":
                for g, ty, _, init in cell[3]:
                    cells[g] = {"ty": ty, "v": self.expr(init, env)}
                pair = cell[4]
                cells[name] = {"pair": pair and pair[0]}
                if pair:
                    cells[pair[0]] = {"ty": pair[1], "v": [self.expr(pair[2], env), self.expr(pair[3], env)]}
            elif kind == "pub":
                cells[name] = {"ty": cell[2], "v": self.expr(cell[3], env), "set": False}
            elif kind == "own":
                value = self.expr(cell[3], env)
                cells[name] = {"ty": cell[2], "v": [[value] for _ in tasks]}
            else:
                cells[name] = {"v": 0}
        args = [{n: [self.expr(e, env)] for n, _, e in task["args"]} for task in tasks]
        saved, panics, out = (self.cells, self.index, self.tl), [], []
        for k, task in enumerate(tasks):
            # The spawning thread runs an inline task: its thread-local variable is that thread's.
            self.cells, self.index = cells, k
            self.tl = saved[2] if opts[2] and k == len(tasks) - 1 else [TL_INIT]
            try:
                self.block(task["body"] + [["return", task["ret"]]], [args[k]])
            except _Return as r:
                out.append(r.value)
            except _Panic as panic:
                panics.append(panic)
            except _Blocked:
                pass
        self.cells, self.index, self.tl = saved
        if panics:
            first = next((p for p in panics if isinstance(p, _Illegal)), panics[0])
            first.also = sorted({k for p in panics for k in [p.kind, *p.also]} - {first.kind})
            raise first
        mix = 0
        for ty, value in [("u32", v) for v in out] + self.fold(declared, cells, publications(tasks)):
            mix = wrap("u32", mix * 31 + value % (1 << bits(ty)))
        return mix

    @staticmethod
    def fold(declared, cells, published):
        """The final `(type, value)`s of the cells in the order `ConcRenderer.fold` reads them."""
        found = []
        for cell in declared:
            kind, name = cell[:2]
            if kind == "lock":
                found += [(ty, cells[g]["v"]) for g, ty, _, _ in cell[3]]
                if cell[4]:
                    found += [(cell[4][1], v) for v in cells[cell[4][0]]["v"]]
            elif kind == "claim":  # the claimed word and the number of winners
                found += [("u32", cells[name]["v"])] * 2
            elif kind == "own":
                found += [(cell[2], item[0]) for item in cells[name]["v"]]
            elif kind == "rmw":
                found.append((cell[2], cells[name]["v"]))
            elif name in published:  # its task may have returned before the write
                found.append((cell[2], cells[name]["v"] if cells[name]["set"] else 0))
        return found


class ConcRenderer(LangRenderer):
    """A `par` becomes a struct type, one function per task (`th_<x>_<k>_body` computes the task's value,
    `th_<x>_<k>`, the thread's function, stores it) and a block expression. Tasks reach the struct
    through a pointer only (Zig 0.15 loads a whole local struct to read one of its fields)."""

    def __init__(self, program, zig=None):
        super().__init__(program, zig)
        # Zig 0.16 moved the blocking primitives of `std.Thread` to `std.Io`.
        self.io = zig is None or tuple(int(k) for k in zig.split(".")) >= (0, 16)
        self.decls, self.owner = [], []  # declarations of the functions' blocks; the enclosing blocks
        pars = [node for _, node in _nodes(program) if _tagged(node, ("par",)) and len(node) == 5]
        kinds = {cell[0] if cell[0] != "lock" else cell[2] for par in pars for cell in par[3]
                 if cell[0] != "pub" or cell[4]}
        self.needs_io = self.io and bool(kinds & {"mutex", "rw", "sem", "pub"})
        self.spins = "spin" in kinds
        self.tl = _contains(program["funcs"], ("tl", "tl_set"))

    def lang_source(self):
        return super().lang_source() + ([f"threadlocal var fuzz_tl: u32 = {TL_INIT};", ""] if self.tl else [])

    def io_arg(self):
        """The `std.Io` in scope: `work`'s parameter, or the enclosing block's field."""
        return f"s_{self.owner[-1]}.io" if self.owner else "io"

    def function(self, f):
        self.decls = []
        lines = super().function(f)
        if f["name"] == "work" and self.needs_io:
            lines[0] = lines[0].replace("fn work(", "fn work(io: std.Io, ")
        return lines + self.decls

    def entry(self):
        lines = super().entry()
        if self.needs_io:
            lines = [line.replace("work(a, b)", "work(io, a, b)") for line in lines]
            lines[0] = "pub fn entry(io: std.Io, a: u32, b: u32) u32 {"
        return lines[:1] + [f"    fuzz_tl = {TL_INIT};"] * self.tl + lines[1:]

    def std_filters(self):
        locks = CONC_FILTERS if self.io else LEGACY_CONC_FILTERS
        return list(dict.fromkeys(super().std_filters() + locks))

    def translate_args(self, module):
        return super().translate_args(module) + ["--assume-no-lb"] * self.program["relaxed"]

    def driver_run(self):
        """Every input runs `NATIVE_REPEATS` times, each time under the OS scheduler's own interleaving,
        and must give one value (`varies` is no outcome of any reference). A panic ends the process
        (`FUZZSTOP`; `harness` goes on with the next input in a new one): the other threads are still
        running or blocked, and the first panic of several is the outcome."""
        call = f"fuzz.entry({'threaded.io(), ' * self.needs_io}row[0], row[1])"
        return ["var reported: bool = false;", *["var threaded: std.Io.Threaded = undefined;"] * self.needs_io, "",
                "fn report(kind: []const u8) noreturn {",
                "    if (@atomicRmw(bool, &reported, .Xchg, true, .seq_cst)) while (true) std.atomic.spinLoopHint();",
                '    std.debug.print("FUZZ {d} panic {s}\\nFUZZSTOP\\n", .{ next - 1, kind });',
                "    std.process.exit(0);", "}", "",
                "fn run() noreturn {",
                *["    threaded = .init(std.heap.page_allocator, .{});"] * self.needs_io,
                "    while (next < rows.len) {", "        const row = rows[next];", "        next += 1;",
                f"        const value = {call};",
                f"        const same = for (1..{NATIVE_REPEATS}) |_| {{",
                f"            if ({call} != value) break false;", "        } else true;",
                '        std.debug.print("FUZZ {d} {s} {d}\\n", .{ next - 1, if (same) "ok" else "varies", value });',
                "    }", "    std.process.exit(0);", "}"]

    def lang_expr(self, e):
        return "fuzz_tl" if e[0] == "tl" else super().lang_expr(e)

    # Locks and events: the field's type and initial value, and the calls on `place`.
    def lock_field(self, kind):
        if kind == "spin":
            return "u32 = 0"
        if self.io:
            return {"mutex": "std.Io.Mutex = .init", "rw": "std.Io.RwLock = .init",
                    "sem": "std.Io.Semaphore = .{ .permits = 1 }", "event": "std.Io.Event = .unset"}[kind]
        return {"mutex": "std.Thread.Mutex = .{}", "rw": "std.Thread.RwLock = .{}",
                "sem": "std.Thread.Semaphore = .{ .permits = 1 }", "event": "std.Thread.ResetEvent = .{}"}[kind]

    def lock_call(self, kind, place, take, shared=False):
        if kind == "spin":
            return f"while (@atomicRmw(u32, &{place}, .Xchg, 1, .acquire) != 0) std.atomic.spinLoopHint();" if take \
                else f"@atomicStore(u32, &{place}, 0, .release);"
        read = "Shared" if kind == "rw" and shared else ""
        name = {"mutex": ("lock", "unlock"), "rw": (f"lock{read}", f"unlock{read}"), "sem": ("wait", "post"),
                "event": ("wait", "set")}[kind][0 if take else 1]
        return f"{place}.{name}{'Uncancelable' if self.io and take else ''}({self.io_arg() if self.io else ''});"

    def apply(self, op, place, value):
        """The value after an `@atomicRmw` operation of the group on `place`."""
        if op in ("Max", "Min"):
            return f"@{op.lower()}({place}, {value})"
        return f"{place} {dict(Add='+%', Sub='-%', And='&', Or='|', Xor='^')[op]} {value}"

    def locked(self, s, pad):
        """The lines of a `c_lock` (a block of its own)."""
        _, name, style, updates = s
        kind, place = self.cells[name][2], f"s_{self.owner[-1]}"
        release = self.lock_call(kind, f"{place}.{name}", False)
        lines = [f"{pad}{{", f"{pad}    {self.lock_call(kind, f'{place}.{name}', True)}"]
        lines += [f"{pad}    defer {release}"] if style == "defer" else []
        for u in updates:
            if u[0] == "c_lock":
                lines += self.locked(u, pad + "    ")
            elif u[0] == "g_pair":
                self.blocks += 1
                step = f"gp{self.blocks}_"
                pair = f"{place}.{u[1]}"
                lines += [f"{pad}    const {step}: {self.cells[name][4][1]} = {self.expr(u[2])};",
                          f"{pad}    {pair}[0] +%= {step};", f"{pad}    {pair}[1] -%= {step};"]
            else:
                _, g, op, e = u
                target = f"{place}.{g}"
                lines.append(f"{pad}    {target} = {self.apply(GUARD_OPS[op], target, self.expr(e))};"
                             if op in ("max", "min") else f"{pad}    {target} {op} {self.expr(e)};")
        return lines + ([] if style == "defer" else [f"{pad}    {release}"]) + [f"{pad}}}"]

    def lang_stmt(self, s, indent, refs):
        tag = s[0]
        if tag not in CONC_STMT_TAGS:
            return super().lang_stmt(s, indent, refs)
        pad = "    " * indent
        if tag == "par":
            return self.par_stmt(s, indent, refs)
        if tag == "tl_set":
            return [f"{pad}fuzz_tl {s[1]} {self.expr(s[2])};"]
        if tag == "c_lock":
            return self.locked(s, pad)
        shared = f"s_{self.owner[-1]}"
        cell = self.cells[s[3] if tag in CONC_LOCALS or tag == "c_ptr" else s[1]]
        place = f"{shared}.{cell[1]}"
        if tag == "c_rmw":
            _, _, op, order, e = s
            if cell[4]:
                return [f"{pad}_ = {place}.fetch{op}({self.expr(e)}, .{order});"]
            return [f"{pad}_ = @atomicRmw({cell[2]}, &{place}, .{op}, {self.expr(e)}, .{order});"]
        if tag == "c_cas":
            _, _, op, order, weak, e = s
            ty, load = cell[2], "monotonic" if self.program["relaxed"] else "acquire"
            self.blocks += 1
            old, step, strength = f"co{self.blocks}_", f"cs{self.blocks}_", "Weak" if weak else "Strong"
            new = self.apply(op, old, step)
            exchange = f"{place}.cmpxchg{strength}({old}, {new}, .{order}, .{load})" if cell[4] else \
                f"@cmpxchg{strength}({ty}, &{place}, {old}, {new}, .{order}, .{load})"
            read = f"{place}.load(.{load})" if cell[4] else f"@atomicLoad({ty}, &{place}, .{load})"
            return [f"{pad}{{", f"{pad}    const {step}: {ty} = {self.expr(e)};", f"{pad}    var {old}: {ty} = {read};",
                    f"{pad}    while ({exchange}) |now_| {old} = now_;", f"{pad}}}"]
        if tag == "c_claim":
            return [f"{pad}if (@cmpxchgStrong(u32, &{place}, 0, 1, .{s[2]}, .acquire) == null) "
                    f"_ = @atomicRmw(u32, &{place}_w, .Add, 1, .{'monotonic' if self.program['relaxed'] else 'acq_rel'});"]
        if tag == "c_pub":
            lines = [f"{pad}{place} = {place}_v;", f"{pad}@atomicStore(u32, &{place}_f, 1, .release);"]
            return lines + ([f"{pad}{self.lock_call('event', place + '_e', False)}"] if cell[4] else [])
        if tag == "c_ptr":
            return self.addr_decl(pad, s[1], f"&{place}[{self.index[-1]}]", refs)
        if tag == "c_sub":
            init = f"if (@atomicLoad(u32, &{place}_f, .acquire) == 1) {place} -% {place}_v else 0"
        else:
            self.blocks += 1
            label = f"blk{self.blocks}"
            kind, target = ("event", place + "_e") if tag == "c_wait" else (cell[2], place)
            shared_read = tag == "c_obs" and bool(s[4])
            value = place if tag == "c_wait" else f"{shared}.{cell[4][0]}[0] +% {shared}.{cell[4][0]}[1]"
            release = "" if tag == "c_wait" else f"defer {self.lock_call(kind, target, False, shared_read)} "
            init = f"{label}: {{ {self.lock_call(kind, target, True, shared_read)} {release}break :{label} {value}; }}"
        return self.decl(pad, s[1], s[2], init, refs)

    def par_fields(self, cells, tasks):
        """The struct's fields: `(name, type and default, initial value or None for the default)`."""
        fields = [("io", "std.Io", self.io_arg())] if self.needs_io else []
        for cell in cells:
            kind, name = cell[:2]
            if kind == "rmw":
                _, _, ty, _, wrapped, init = cell
                fields.append((name, f"std.atomic.Value({ty})", f".init({self.expr(init)})") if wrapped
                              else (name, ty, self.expr(init)))
            elif kind == "lock":
                fields.append((name, self.lock_field(cell[2]), None))
                fields += [(g, ty, self.expr(init)) for g, ty, _, init in cell[3]]
                if cell[4]:
                    pair, ty, i, j = cell[4]
                    fields.append((pair, f"[2]{ty}", f".{{ {self.expr(i)}, {self.expr(j)} }}"))
            elif kind == "pub":
                fields += [(name, f"{cell[2]} = 0", None), (f"{name}_v", cell[2], self.expr(cell[3])),
                           (f"{name}_f", "u32 = 0", None)]
                fields += [(f"{name}_e", self.lock_field("event"), None)] if cell[4] else []
            elif kind == "own":
                fields.append((name, f"[{len(tasks)}]{cell[2]}", f"@splat({self.expr(cell[3])})"))
            else:
                fields += [(name, "u32 = 0", None), (f"{name}_w", "u32 = 0", None)]
        return fields + [("out", f"[{len(tasks)}]u32", "undefined")]

    def fold(self, par, cells, tasks):
        """Reads of everything the tasks left in the struct, `ConcMachine.fold`'s values in its order."""
        place = f"s_{par}"
        published = publications(tasks)
        reads = [("u32", f"{place}.out[{k}]") for k in range(len(tasks))]
        for cell in cells:
            kind, name = cell[:2]
            if kind == "lock":
                reads += [(ty, f"{place}.{g}") for g, ty, _, _ in cell[3]]
                if cell[4]:
                    reads += [(cell[4][1], f"{place}.{cell[4][0]}[{k}]") for k in (0, 1)]
            elif kind == "claim":
                reads += [("u32", f"{place}.{name}"), ("u32", f"{place}.{name}_w")]
            elif kind == "own":
                reads += [(cell[2], f"{place}.{name}[{k}]") for k in range(len(tasks))]
            elif kind == "rmw":
                reads.append((cell[2], f"{place}.{name}.load(.acquire)" if cell[4] else f"{place}.{name}"))
            elif name in published:
                reads.append((cell[2], f"{place}.{name}"))
        return reads

    def par_stmt(self, s, indent, refs):
        _, name, (shared, reverse, inline), cells, tasks = s
        pad, place = "    " * (indent + 1), f"s_{name}"
        fields = self.par_fields(cells, tasks)
        self.decls += [f"const Sh_{name} = struct {{"] + [f"    {f}: {ty}," for f, ty, _ in fields] + ["};"]
        init = ", ".join(f".{f} = {value}" for f, _, value in fields if value is not None)
        self.blocks += 1
        label = f"blk{self.blocks}"
        body = [f"{pad}var sh_{name}: Sh_{name} = .{{ {init} }};", f"{pad}const {place} = &sh_{name};"]
        if shared:
            self.decls.append(f"var fuzz_{name}: Sh_{name} = undefined;")
            body = [f"{pad}var {place}: *Sh_{name} = &fuzz_{name};", f"{pad}_ = &{place};", f"{pad}{place}.* = .{{ {init} }};"]
        # Run-time locals: a comptime-known item of the argument tuple is a `comptime` field, which has no
        # storage and which the translator rejects (docs/aggregate-casts.md).
        calls = []
        for k, task in enumerate(tasks):
            for arg, ty, e in task["args"]:
                body += [f"{pad}var {arg}_: {ty} = {self.expr(e)};", f"{pad}_ = &{arg}_;"]
            calls.append(", ".join([place] + [f"{arg}_" for arg, _, _ in task["args"]]))
        spawned = range(len(tasks) - inline)
        for k in spawned:
            body.append(f"{pad}const h{k}_{name} = std.Thread.spawn(.{{}}, th_{name}_{k}, .{{ {calls[k]} }}) catch unreachable;")
        if inline:
            body.append(f"{pad}th_{name}_{len(tasks) - 1}({calls[-1]});")
        body += [f"{pad}h{k}_{name}.join();" for k in (reversed(spawned) if reverse else spawned)]
        body.append(f"{pad}var mix_{name}: u32 = 0;")
        body += [f"{pad}mix_{name} = mix_{name} *% 31 +% {self.as_u32(ty, read)};" for ty, read in self.fold(name, cells, tasks)]
        self.task_decls(name, cells, tasks, refs)
        lines = [f"{'    ' * indent}const {name}: u32 = {label}: {{", *body, f"{pad}break :{label} mix_{name};",
                 f"{'    ' * indent}}};"]
        return lines + ([] if self._uses(name, refs) else [f"{'    ' * indent}_ = {name};"])

    def task_decls(self, name, cells, tasks, refs):
        saved = getattr(self, "cells", None), getattr(self, "index", [])
        self.owner.append(name)
        self.cells = {cell[1]: cell for cell in cells}
        for k, task in enumerate(tasks):
            self.index = saved[1] + [k]
            params = "".join(f", {arg}: {ty}" for arg, ty, _ in task["args"])
            names = "".join(f", {arg}" for arg, _, _ in task["args"])
            body = [f"    _ = {arg};" for arg, _, _ in task["args"] if not self._uses(arg, refs)]
            body += self.block(task["body"], 1, refs) + [f"    return {self.expr(task['ret'])};"]
            if not any(re.search(rf"\bs_{name}\b", line) for line in body):
                body.insert(0, f"    _ = s_{name};")
            self.decls += [f"fn th_{name}_{k}_body(s_{name}: *Sh_{name}{params}) u32 {{", *body, "}",
                           f"fn th_{name}_{k}(s_{name}: *Sh_{name}{params}) void {{",
                           f"    s_{name}.out[{k}] = th_{name}_{k}_body(s_{name}{names});", "}"]
        self.owner.pop()
        self.cells, self.index = saved


def module_name(program):
    letter = {"wide": "w", "ext": "e", "lang": "l", "mem": "m", "conc": "c"}.get(program.get("profile", "core"), "s")
    return f"fuzz_{letter}{program['seed']}"


class ProfileClasses(NamedTuple):
    gen: type
    checker: type
    machine: type
    renderer: type


# The classes of a profile; every other profile uses the base ones.
PROFILE_CLASSES = {"lang": ProfileClasses(LangGen, LangChecker, LangMachine, LangRenderer),
                   "mem": ProfileClasses(MemGen, MemChecker, MemMachine, MemRenderer),
                   "conc": ProfileClasses(ConcGen, ConcChecker, ConcMachine, ConcRenderer)}


def profile_classes(profile):
    return PROFILE_CLASSES.get(profile, ProfileClasses(Gen, Checker, Machine, Renderer))


def _renderer(program, zig=None):
    return profile_classes(program.get("profile")).renderer(program, zig)


def render(program, module=None):
    module = module or module_name(program)
    return _renderer(program).source(module, evaluate(program))


def conc_features(program):
    found = set()
    for _, node in _nodes(program["funcs"]):
        if _tagged(node, ("par",)) and len(node) == 5:
            _, _, (shared, _, inline), cells, tasks = node
            if len(tasks) > inline:
                found.add("spawn")
            found |= {feature for feature, on in (("inline_task", inline), ("shared_global", shared),
                                                  ("nested_spawn", _contains([t["body"] for t in tasks], ("par",)))) if on}
            locks = [cell for cell in cells if cell[0] == "lock"]
            found |= {{"mutex": "mutex", "rw": "rwlock", "sem": "semaphore", "spin": "spinlock"}[cell[2]] for cell in locks}
            if any(cell[4] for cell in locks):
                found.add("lock_pair")
        for feature, tags in (("atomic_cell", ("c_rmw",)), ("cas_loop", ("c_cas",)), ("publish", ("c_pub",)),
                              ("event", ("c_wait",)), ("claim", ("c_claim",)), ("own_slot", ("c_ptr",)),
                              ("threadlocal", ("tl", "tl_set"))):
            if _tagged(node, tags):
                found.add(feature)
    return found


def features(program):
    found = set()
    text = json.dumps(program)
    if program["globals"]:
        found.add("global")
    if '["ptr"' in text or '["addr"' in text or '["pvar"' in text:
        found.add("alias")
    if '["defer"' in text:
        found.add("defer")
    if '["errdefer"' in text:
        found.add("errdefer")
    if '["let_union"' in text:
        found.add("union")
    if '["cast"' in text:
        found.add("cast")
    if any(f'"{ty}"' in text for ty in ("u16", "u64", "i64")):
        found.add("wide_int")
    for feature, tag in (("array", "let_array"), ("slice", "let_slice"), ("optional", "let_opt"),
                         ("struct", "let_struct")):
        if f'["{tag}"' in text:
            found.add(feature)
    if is_ext(program):
        body = json.dumps(program["funcs"])
        if any(f'"{ty}"' in body for ty in program["types"]["ints"]):
            found.add("int_width")
        for feature, tags in (("divmod", ("div",)), ("shift", ("shift",)), ("checked", ("arith", "neg")),
                              ("conv", ("conv",)), ("bounds", ("uindex", "usindex")),
                              ("unwrap", ("unwrap", "cunreach")), ("try", ("try",)),
                              ("float", ("fbin", "fun", "i2f", "fconv", "f2i", "fbits")),
                              ("alloc", ("with_alloc", "with_create")),
                              ("generic", ("gcall", "gpair", "grep", "gscale"))):
            if any(f'["{tag}"' in body for tag in tags):
                found.add(feature)
    if program.get("profile") in LANG_PROFILES:
        found |= lang_features(program)
    if program.get("profile") == "mem":
        body = json.dumps(program["funcs"])
        for feature, tags in (("union_mem", ("let_mu", "let_ms", "let_mua")), ("union_ptr", ("ptr_u", "fptr_u", "swp_u")),
                              ("extern_union", ("let_xu",)), ("packed_union", ("let_pu",))):
            if any(f'["{tag}"' in body for tag in tags):
                found.add(feature)

    def nested(node, depth):
        if isinstance(node, list) and node and node[0] in ("while", "switch", "switch_union", "if", "for_slice",
                                                              "if_opt") + LANG_COMPOUND:
            depth += 1
            if depth >= 2:
                return True
        if isinstance(node, list):
            return any(nested(c, depth) for c in node)
        if isinstance(node, dict):
            return any(nested(c, depth) for c in node.values())
        return False

    if any(nested(f["body"], 0) for f in program["funcs"]):
        found.add("nested_control")
    if program.get("profile") == "conc":  # its inherited lang families are optional: the conc list only
        return (found | conc_features(program)) & set(CONC_FEATURES)
    return found


# --- AST shrinker ------------------------------------------------------------------------

def _blocks(node, path=()):
    """Yield paths of every statement list in a program (function bodies and nested blocks)."""
    if isinstance(node, dict):
        for key, child in node.items():
            yield from _blocks(child, path + (key,))
        return
    if not isinstance(node, list):
        return
    if path and path[-1] == "body" or _is_block(node):
        yield path
    for k, child in enumerate(node):
        yield from _blocks(child, path + (k,))


def _tagged(node, tags):
    return isinstance(node, list) and bool(node) and isinstance(node[0], str) and node[0] in tags


def _is_block(node):
    return isinstance(node, list) and bool(node) and all(_tagged(s, STMT_TAGS) for s in node)


STMT_TAGS = {"let", "set", "store", "helper", "ptr", "let_union", "set_union", "if", "while",
             "switch", "switch_union", "defer", "errdefer", "return", "fail", "break"} | WIDE_STMT_TAGS | EXT_STMT_TAGS \
    | LANG_STMT_TAGS
EXPR_TAGS = {"lit", "var", "deref", "cmp", "not", "bin", "shr", "mod", "cast", "call", "catch", "index", "sindex",
             "orelse", "field"} | EXT_EXPR_TAGS | LANG_EXPR_TAGS


def _expr_type(program, path, var_types):
    try:
        return _infer_static(_get(program, path), var_types, shape_of(program))
    except (KeyError, IndexError, TypeError, TypeError_):
        return None


def _substitute(node, replace):
    """Copy of `node` with each subtree for which `replace` returns a value replaced by it."""
    new = replace(node)
    if new is not None:
        return new
    if isinstance(node, list):
        return [_substitute(child, replace) for child in node]
    if isinstance(node, dict):
        return {key: _substitute(child, replace) for key, child in node.items()}
    return node


def _without_cells(node, names):
    """Copy of a `par`'s tasks without the statements on the cells `names`; a local that read one is 0."""
    if isinstance(node, dict):
        return {key: _without_cells(child, names) for key, child in node.items()}
    if not isinstance(node, list):
        return node
    kept = []
    for child in node:
        if _tagged(child, CONC_LOCALS | {"c_ptr"}) and child[3] in names:
            if child[0] != "c_ptr":
                kept.append(["let", child[1], child[2], ["lit", child[2], 0]])
        elif not (_tagged(child, CONC_STMT_TAGS - {"par", "tl_set"} - CONC_LOCALS) and child[1] in names):
            kept.append(_without_cells(child, names))
    return kept


def conc_candidates(program):
    """Reductions of the threads of a conc program: a block, nesting level, task, cell, guarded variable or
    task argument less, and the simplest options."""
    if program["relaxed"]:
        yield {**program, "relaxed": 0}
    for path, node in list(_nodes(program)):
        if not (_tagged(node, ("par",)) and len(node) == 5):
            continue
        _, name, opts, cells, tasks = node
        yield _set(program, path, ["let", name, "u32", ["lit", "u32", 0]])
        for task in tasks:  # a nested block in the place of this one
            for _, inner in _nodes(task["body"]):
                if _tagged(inner, ("par",)) and len(inner) == 5:
                    yield _set(program, path, ["par", name, *inner[2:]])
        for k in range(len(tasks)):
            rest = tasks[:k] + tasks[k + 1:]
            yield _set(program, path, ["par", name, opts, cells, rest])
            # Without the task's publications, nobody can read or wait for them.
            gone = publications([tasks[k]])
            yield _set(program, path, ["par", name, opts, [c for c in cells if c[1] not in gone],
                                       _without_cells(rest, gone)])
        for k, cell in enumerate(cells):
            yield _set(program, path, ["par", name, opts, cells[:k] + cells[k + 1:], _without_cells(tasks, {cell[1]})])
            if cell[0] != "lock":
                continue
            for j, guarded in enumerate(cell[3]):
                less = [*cell[:3], cell[3][:j] + cell[3][j + 1:], cell[4]]
                yield _set(program, path, ["par", name, opts, cells[:k] + [less] + cells[k + 1:],
                                           _without_cells(tasks, {guarded[0]})])
            if cell[4]:
                yield _set(program, path + (3, k, 4), None)
        for k, opt in enumerate(opts):
            if opt:
                yield _set(program, path + (2, k), 0)
        for k, task in enumerate(tasks):
            for j, (arg, ty, _) in enumerate(task["args"]):
                less = _substitute(task, lambda n: ["lit", ty, 0] if n == ["var", arg] else None)
                less["args"] = task["args"][:j] + task["args"][j + 1:]
                yield _set(program, path + (4, k), less)
    for path, node in list(_nodes(program)):
        if _tagged(node, ("c_lock",)) and len(node) == 4 and node[2] == "defer":
            yield _set(program, path + (2,), "end")
        if _tagged(node, CONC_LOCALS):
            yield _set(program, path, ["let", node[1], node[2], ["lit", node[2], 0]])
        if _tagged(node, ("rmw", "c_cas", "pub")) and len(node) > 4 and node[4] == 1:
            yield _set(program, path + (4,), 0)


def candidates(program):
    """Single-step reductions, largest first. Each is checked by the caller."""
    funcs = program["funcs"]
    for k in range(len(funcs) - 1):
        name = funcs[k]["name"]
        rest = funcs[:k] + funcs[k + 1:]
        yield {**program, "funcs": rest}
        # Also replace its calls by a literal, so removal is one step.
        yield {**program, "funcs": _substitute(rest, lambda n: ["lit", "u32", 0]
                                                if _tagged(n, ("call", "catch", "cunreach", "try")) and n[1] == name
                                                else None)}
    for k, g in enumerate(program["globals"]):
        rest = {**program, "globals": program["globals"][:k] + program["globals"][k + 1:]}
        yield rest
        yield {**rest, "funcs": _substitute(program["funcs"], lambda n: ["lit", g["ty"], 0]
                                            if n == ["var", g["name"]] else None)}
    for path in list(_blocks(program)):
        block = _get(program, path)
        if not isinstance(block, list):
            continue
        for k, s in enumerate(block):
            yield _set(program, path, block[:k] + block[k + 1:])
            if s[0] == "let":  # with its reads, whose replacement alone may be longer
                literal = ["lit", s[2], False if s[2] == "bool" else 0]
                yield _set(program, path, block[:k] + _substitute(block[k + 1:],
                                                                  lambda n: literal if n == ["var", s[1]] else None))
            # Splice a nested block in place of its compound statement.
            inner = []
            if s[0] == "if":
                inner = [s[2], s[3]]
            elif s[0] in ("while", "for_slice"):
                inner = [s[3]]
            elif s[0] == "if_opt":
                inner = [s[3], s[4]]
            elif s[0] == "switch":
                inner = [b for _, b in s[2]] + [s[3]]
            elif s[0] == "switch_union":
                inner = [arm[1] for arm in s[2].values()]
            elif s[0] in ("defer", "errdefer"):
                inner = [s[1]]
            elif s[0] in ("with_alloc", "with_create"):
                inner = [s[6]]
            elif s[0] in LANG_COMPOUND:
                inner = lang_bodies(s)
            for body in inner:
                yield _set(program, path, block[:k] + body + block[k + 1:])
            if s[0] == "switch":
                for j in range(len(s[2])):
                    yield _set(program, path + (k, 2), s[2][:j] + s[2][j + 1:])
            if s[0] == "if" and s[3]:
                yield _set(program, path + (k, 3), [])
            if s[0] == "if_opt" and s[4]:
                yield _set(program, path + (k, 4), [])
    if program.get("profile") == "conc":
        yield from conc_candidates(program)
    var_types = _var_types(program)
    for path, node in list(_nodes(program)):
        if not (path and _tagged(node, EXPR_TAGS)):
            continue
        ty = _expr_type(program, path, var_types)
        if ty is None:
            continue
        simple = ["lit", ty, False if ty == "bool" else 0]
        if node != simple:
            yield _set(program, path, simple)
        # Hoist a direct subexpression or call argument; the typechecker rejects mismatches.
        for child in node[1:]:
            if _tagged(child, EXPR_TAGS):
                yield _set(program, path, child)
            elif isinstance(child, list):
                for arg in child:
                    if _tagged(arg, EXPR_TAGS):
                        yield _set(program, path, arg)
    for path, node in list(_nodes(program)):
        if _tagged(node, ("while",)) and node[2] > 1:
            yield _set(program, path + (2,), 1)
        # Guard an unguarded operation (`false` -> `true` is shorter), and allocate less.
        if _tagged(node, ("div", "shift", "f2i", "efrom")) and node[-1] is False:
            yield _set(program, path + (len(node) - 1,), True)
        if _tagged(node, ("with_alloc",)) and node[2] > 1:
            yield _set(program, path + (2,), 1)


def size(program):
    """Well-founded order for strict shrinking: serialized length, then text."""
    text = json.dumps(program, sort_keys=True)
    return (len(text), text)


def shrink(program, still_fails, budget=5000, seconds=None):
    """Greedy fixpoint over `candidates`: keep a strictly smaller, well-typed failing program.

    The result is 1-minimal with respect to `candidates`: no single reduction both typechecks
    and still fails. With fewer than the needed probes (`budget`) or `seconds`, it is the smallest
    failing program found so far.
    """
    assert typecheck(program), "shrink needs a well-typed program"
    deadline = None if seconds is None else time.monotonic() + seconds
    calls = 0
    current = program
    progress = True
    while progress and calls < budget:
        progress = False
        current_size = size(current)
        for candidate in candidates(current):
            if size(candidate) >= current_size or not typecheck(candidate):
                continue
            if deadline is not None and time.monotonic() >= deadline:
                return current
            calls += 1
            if still_fails(candidate):
                current = candidate
                progress = True
                break
            if calls >= budget:
                break
    return current


# --- commands ----------------------------------------------------------------------------

def cmd_light(args):
    counts = dict.fromkeys(PROFILES[args.profile], 0)
    outcomes = {}
    for seed in range(args.start, args.start + args.seeds):
        program = generate(seed, args.profile)
        error = typecheck_error(program)
        if error:
            print(f"seed {seed}: generator produced an ill-typed program: {error}")
            return 1
        if generate(seed, args.profile) != program:
            print(f"seed {seed}: generator is not deterministic")
            return 1
        source = render(program)
        if render(json.loads(json.dumps(program))) != source:
            print(f"seed {seed}: rendering is not deterministic")
            return 1
        for feature in features(program):
            counts[feature] += 1
        if args.profile in EXT_PROFILES:
            for outcome in evaluate(program):
                kind = outcome.get("panic", "ok")
                outcomes[kind] = outcomes.get(kind, 0) + 1
    missing = [f for f, n in counts.items() if n == 0]
    report = {"profile": args.profile, "seeds": args.seeds, "start": args.start, "features": counts}
    if outcomes:
        report["outcomes"] = dict(sorted(outcomes.items()))
    print(json.dumps(report))
    if missing:
        print(f"features never generated: {missing}")
        return 1
    print(f"{args.seeds} {args.profile} programs typecheck, evaluate and render deterministically")
    return 0


def prune_source(source):
    """The rendered Zig source without the top-level declarations that `entry` does not reach (the
    renderer writes every profile helper): a shrunk program's source is the reproducer to read."""
    chunks = []  # (declared name or None, lines); a declaration ends at `}`/`};` or on its own line
    open_ = False
    for line in source.split("\n"):
        if open_:
            chunks[-1][1].append(line)
            open_ = line not in ("}", "};")
        elif line:
            name = re.match(r"(?:threadlocal )?(?:const|var|fn) (\w+)", line)
            chunks.append((name and name[1], [line]))
            open_ = line.endswith("{")
    declared = {name: "\n".join(lines) for name, lines in chunks if name}
    used, pending = set(), [line for name, lines in chunks if not name for line in lines]
    while pending:
        for name in set(re.findall(r"\w+", pending.pop())) & declared.keys() - used:
            used.add(name)
            pending.append(declared[name])
    return "\n".join("\n".join(lines) for name, lines in chunks if not name or name in used) + "\n"


def write_case(program, out, zig=None, prune=False):
    """The case files of `program`; its reference outcomes follow Zig `zig`'s safety checks.
    `prune`: the source without unused declarations (`prune_source`)."""
    out = Path(out)
    out.mkdir(parents=True, exist_ok=True)
    module = module_name(program)
    expected = evaluate(program, zig)
    renderer = _renderer(program, zig)
    source = renderer.source(module, expected)
    (out / f"{module}.zig").write_text(prune_source(source) if prune else source)
    (out / "program.json").write_text(json.dumps(program, indent=1) + "\n")
    case = {"module": module, "inputs": inputs_of(program), "expected": expected}
    if is_ext(program):
        # The native harness, and what the translation needs beyond the module's own functions.
        (out / "driver.zig").write_text(renderer.driver(module))
        case["translate_args"] = renderer.translate_args(module)
    (out / "expected.json").write_text(json.dumps(case) + "\n")
    return out / f"{module}.zig"


def cmd_emit(args):
    print(write_case(generate(args.seed, args.profile), args.out, args.zig_version))
    return 0


def cmd_case(args):
    print(write_case(json.loads(Path(args.program).read_text()), args.out, args.zig_version))
    return 0


def recorded(case):
    """What a committed reproducer (regressions/zig-*/case.json) must do in `check.sh --regressions`:
    `pass` once fixed, else the failing stage and its normalized first error."""
    failure = case["expected_failure"]
    return f"{failure['stage']} [{failure['signature']}]" if failure else "pass"


def cmd_recorded(args):
    print(recorded(json.loads(Path(args.case).read_text())))
    return 0


def lean_checks(gen_text, namespace, expected):
    """#guard lines comparing the translated `entry` with the reference results."""
    # The locks of a conc program take a `std.Io` argument, or before 0.16 reach the OS environment.
    entry = re.search(r"^def entry (\[Zig\.Os\.HasEnv\] )?(\(p0 : Zig\.Io\) )?(?:\(p\d : BitVec 32\) ){2}"
                      r": Zig\.(MemM|Result|ConcM Tgt) ", gen_text, re.M)
    if not entry:
        raise ValueError("translated file has no entry (BitVec 32) (BitVec 32) definition")
    environment, io, monad = entry.groups()
    memory = monad == "MemM"
    # An atomic op makes a function concurrent (`Zig.ConcM`, run by the scheduler). A program with one
    # thread has the same outcome under every schedule oracle: it runs under two. One that spawns
    # (it has a `dispatch`) runs under `MODEL_SCHEDULES`, and `verify` sees every distinct outcome.
    conc = monad == "ConcM Tgt"
    start = start_memory(gen_text)
    if (memory or conc) and not start:
        raise ValueError("translated file has no start memory (mem0)")
    threads = re.search(r"^def dispatch (?:\[Zig\.Os\.HasEnv\] )?: Tgt(?! → Zig\.ConcM Tgt Unit :=\n  fun t => nomatch t$)",
                        gen_text, re.M)
    lines = ["", f"namespace {namespace}.FuzzCheck"]
    if environment:
        lines.append("private instance : Zig.Os.HasEnv := ⟨Zig.Os.Env.example⟩")
    ext = any(isinstance(outcome, dict) for outcome in expected)
    if ext:
        # One outcome line per input, compared by `lean-verify` (a `#guard` would not show the value).
        lines += ["private def outcome (r : Zig.Result (BitVec 32)) : String :=", "  match r.run with",
                  '  | some (.ok v) => s!"ok {v.toNat}"', '  | some (.error e) => s!"fail {repr e}"',
                  '  | none => "diverge"']
    else:
        lines.append("private def successful {α : Type} (r : Zig.Result α) : Option α := "
                     "Option.bind r Except.toOption")
    if conc:
        if threads and not ext:
            raise ValueError("an entry that spawns is compared by outcome lines (ext and lang profiles only)")
        lines += [f"private def sched (o : Nat → Nat) (m : Zig.ConcM {namespace}.Tgt (BitVec 32)) : "
                  "Zig.Result (BitVec 32) :=",
                  f"  (Zig.Sched.run ⟨.any, .available⟩ {f'{namespace}.dispatch' if threads else '(fun t => nomatch t)'}"
                  f" 100000 o m ({namespace}.{start})).map (·.1)"]
        if threads:
            # Schedule `k` holds each pseudo-random choice for 1, 2, 5 or 16 steps: long runs of one
            # thread as well as fine interleavings. A constant oracle could spin for ever.
            lines += ["private def oracle (k n : Nat) : Nat :=",
                      "  (mixHash (hash k) (hash (n / [1, 2, 5, 16][k % 4]!))).toNat >>> 7"]
    for k, ((a, b), value) in enumerate(zip(EXT_INPUTS if ext else INPUTS, expected)):
        call = f"({namespace}.entry {'{} ' if io else ''}{a}#32 {b}#32)"
        if threads:
            lines += [f"#eval match ((List.range {MODEL_SCHEDULES}).map fun s => outcome (sched (oracle s) {call})).eraseDups with",
                      "  | [] => pure ()",
                      f'  | first :: others => do IO.println s!"FUZZ {k} {{first}}"; '
                      f'for other in others do IO.println s!"FUZZALT {k} {{other}}"']
            continue
        if conc and not ext:
            lines += [f"#guard successful (sched (fun {o}) {call}) == some {value}#32" for o in ("_ => 0", "n => n * 7 + 3")]
            continue
        if conc:
            lines += [f'#eval IO.println s!"FUZZ {k} {{outcome (sched (fun _ => 0) {call})}}"',
                      f'#eval IO.println s!"FUZZALT {k} {{outcome (sched (fun n => n * 7 + 3) {call})}}"']
            continue
        run = f"({call}.run' ({namespace}.{start}))" if memory else call
        lines.append(f'#eval IO.println s!"FUZZ {k} {{outcome {run}}}"' if ext
                     else f"#guard successful {run} == some {value}#32")
    lines.append(f"end {namespace}.FuzzCheck")
    return "\n".join(lines) + "\n"


def cmd_lean_checks(args):
    case = json.loads(Path(args.expected).read_text())
    text = Path(args.gen).read_text()
    if args.seed_bug:
        text = seed_bug(text, args.seed_bug)
    Path(args.out).write_text(text + lean_checks(text, args.namespace, case["expected"]))
    return 0


# --- negative control of the ext comparison ----------------------------------------------

# Seeded model bugs: each rewrites, in a translated file, every use of one operation of the model
# (ZigLean) into a wrong one of the same type.
# name -> (pattern, replacement, what goes wrong, the profile of its control program in `CONTROL_PROGRAMS`).
CONTROL_BUGS = {
    "add-is-sub": (r"\bZig\.add\b", "Zig.sub", "checked addition subtracts", "ext"),
    "divtrunc-is-divfloor": (r"\bZig\.divTrunc\b", "Zig.divFloor", "@divTrunc rounds down", "ext"),
    "lt-is-le": (r"\bZig\.lt\b", "Zig.le", "< also holds for equal operands", "ext"),
    "intcast-unchecked": (r"(\bZig\.intCast (?:true|false) (?:true|false) \d+ \w+\b)(?! \(safe)", r"\1 (safe := false)",
                          "@intCast has no safety check", "ext"),
    # Not `Zig.checkIndex`: Sema's own bounds check precedes it in the AIR, so dropping it changes nothing.
    "elem-off-by-one": (r"\.elem (\d+) (\w+)\b", r".elem \1 (\2 + 1)", "a run-time element address is the next element's",
                        "ext"),
    "float-add-is-sub": (r"\bZig\.Float\.add\b", "Zig.Float.sub", "float addition subtracts", "ext"),
    # Sema checks a union's tag with `MU.tag x == MUTag.f` before a field access.
    "union-tag-unchecked": (r"\bpure \((\w+) == (\w+)Tag\.\w+\)", "pure true",
                            "a tagged union's field access does not check the active tag", "mem"),
    "union-tag-at-payload": (r"(Zig\.store \(α := \w+Tag\) \d+ \(\w+\.add) \d+\)", r"\1 0)",
                             "a union's tag is stored over its payload", "mem"),
    "extern-byte-off-by-one": (r"\(·\.elem 1 \((\d+) : BitVec 64\)\)", lambda m: f"(·.elem 1 ({int(m[1]) + 1} : BitVec 64))",
                               "a constant byte index of an extern union member is the next byte", "mem"),
    # The synchronization of the threads: dropped, it is a data race under some schedule (`.illegal`).
    "atomic-add-is-sub": (r"\bZig\.atomicRmwC Zig\.RmwOp\.add\b", "Zig.atomicRmwC Zig.RmwOp.sub",
                          "an atomic addition subtracts", "conc"),
    "publish-relaxed": (r"\bZig\.atomicStoreC Zig\.AtomicOrder\.release\b", "Zig.atomicStoreC Zig.AtomicOrder.relaxed",
                        "a release store does not publish the writes before it", "conc"),
    # `std.Io.Mutex` takes a free lock with `cmpxchg`, `std.Thread.Mutex` (before 0.16) with `fetchOr`.
    "lock-relaxed": (r"\b(Zig\.(?:cmpxchgAsC|atomicRmwC Zig\.RmwOp\.or false)) Zig\.AtomicOrder\.acquire\b",
                     r"\1 Zig.AtomicOrder.relaxed", "taking a free mutex does not acquire what its last owner wrote", "conc"),
    "join-dropped": (r"\bZig\.joinC \w+", "pure ()", "a join does not wait for the thread", "conc"),
    "threadlocal-shared": (r"\bZig\.tlsPtr (\d+)", r"pure (⟨some \1, 0⟩ : Zig.Ptr)",
                           "every thread uses the main thread's instance of a threadlocal variable", "conc"),
}


def control_bugs(profile):
    """The seeded bugs of one control program, in `CONTROL_BUGS` order."""
    return [name for name, bug in CONTROL_BUGS.items() if bug[3] == profile]


def control_program():
    """A fixed ext program in which every operation of `CONTROL_BUGS` decides the outcome of some
    input before any other check fires, so each seeded bug changes an outcome line."""
    lit, var = (lambda ty, v: ["lit", ty, v]), (lambda name: ["var", name])
    as_u32 = lambda name: ["conv", "bitcast", "i32", "u32", var(name)]  # noqa: E731
    body = [
        ["let", "x1", "u32", ["gcall", "gsel", "u32", [["cmp", "<", var("p0"), var("p1")], lit("u32", 1), lit("u32", 2)]]],
        ["let", "x2", "i32", ["div", "divTrunc", "i32",
                              ["bin", "-%", ["conv", "bitcast", "u32", "i32", var("p1")], lit("i32", 4)],
                              lit("i32", 3), False]],
        ["let", "x3", "u32", ["arith", "+", "u32", var("p0"), lit("u32", 1)]],
        ["let", "x4", "i32", ["conv", "intcast", "u32", "i32", var("p0")]],
        ["let_array", "ar5", [lit("u32", 10), lit("u32", 0), lit("u32", 30)]],
        ["arr_set", "ar5", lit("u32", 1), "=", lit("u32", 20)],   # a stored-to array lives in memory
        ["let", "x6", "u32", ["uindex", "ar5", var("p0")]],
        ["let", "x7", "u32", ["f2i", "f32", "u32",
                              ["fbin", "+", ["i2f", "u32", "f32", var("p1")], lit("f32", 0x3F000000)], True]],
    ]
    ret = var("x1")
    for term in (as_u32("x2"), var("x3"), as_u32("x4"), var("x6"), var("x7")):
        ret = ["bin", "^", ret, term]
    program = {"seed": 0, "globals": [], "profile": "ext",
               "funcs": [{"name": "work", "params": [["p0", "u32"], ["p1", "u32"]], "err": False, "body": body, "ret": ret}],
               "types": {"ints": ["i7", "u9", "i33"], "floats": ["f32"], "elem": "u32", "len": 3,
                         "fields": {"x": "i7", "y": "u9"}, "opt": "u9"}}
    error = typecheck_error(program)
    assert error is None, error
    return program


def mem_control_program():
    """A fixed mem program whose outcomes depend on every union access the mem bugs of
    `CONTROL_BUGS` change: a tagged union's payload and tag in a struct field and in an array item,
    reached through a `*MU` and a field pointer, and an `extern` and a `packed` union's members."""
    lit, var = (lambda ty, v: ["lit", ty, v]), (lambda name: ["var", name])
    body = [
        ["let_ms", "ms1", lit("u8", 1), "a", var("p0")],
        ["ptr_u", "uq2", ["us", "ms1"]],
        ["fset_u", ["up", "uq2"], "a", "+%=", var("p1")],
        ["let_mua", "ma3", [["b", lit("i7", -1)], ["a", lit("u32", 7)]]],
        ["fptr_u", "q4", ["ua", "ma3", 1], "a"],
        ["store", "q4", "+%=", var("p0")],
        # Input (0, 5) writes the inactive `a` of `ma3[0]`: `inactiveUnionField`.
        ["if", ["cmp", "==", var("p0"), lit("u32", 0)], [["fset_u", ["ua", "ma3", 0], "a", "=", var("p1")]], []],
        ["let_xu", "xu5", var("p1")],
        ["set_xu", "xu5", "b", 1, "=", ["conv", "trunc", "u32", "u8", var("p0")]],
        # A width without padding bits, so that every version gives the read a value.
        ["let_pu", "pn6", "y", lit("i8", -2)],
    ]
    ret = ["ufield", ["us", "ms1"], "a"]
    for term in (["ufield", ["ua", "ma3", 1], "a"], ["xread", "xu5", "w", 0],
                 ["conv", "widen", "u8", "u32", ["pread", "pn6", "x"]]):
        ret = ["bin", "^", ret, term]
    types = {"ints": ["i7", "u9"], "floats": ["f32"], "elem": "u32", "len": 3, "fields": {"x": "i7", "y": "u9"},
             "opt": "u9", "packed": {"a": "u5", "c": "i9"}, "vec": {"len": 2, "elem": "u32"}, "tuple": ["u32", "i7"],
             "mat": {"rows": 1, "cols": 1}, "bunion": {"a": "u32", "b": "i7"}, "sarr": 1,
             "mu": {"a": "u32", "b": "i7"}, "pu": 8}
    program = {"seed": 0, "globals": [], "profile": "mem", "types": types,
               "funcs": [{"name": "work", "params": [["p0", "u32"], ["p1", "u32"]], "err": False, "body": body, "ret": ret}]}
    error = typecheck_error(program)
    assert error is None, error
    return program


def conc_control_program():
    """A fixed conc program: two threads that share an atomic sum, a mutex with a variable and a pair, a
    published variable and a thread-local one, each of which decides the value."""
    lit, var = (lambda v: ["lit", "u32", v]), (lambda name: ["var", name])
    cells = [["rmw", "ca1", "u32", "add", 0, lit(5)],
             ["lock", "cm2", "mutex", [["cg3", "u32", "add", lit(1)]], ["cp4", "u32", lit(100), lit(11)]],
             ["pub", "cd5", "u32", lit(77), 0]]
    first = {"args": [["v6", "u32", var("p0")]], "ret": ["tl"],
             "body": [["c_rmw", "ca1", "Add", "acq_rel", var("v6")],
                      ["c_lock", "cm2", "defer", [["g_set", "cg3", "+%=", var("v6")], ["g_pair", "cp4", lit(3)]]],
                      ["c_pub", "cd5"], ["tl_set", "+%=", var("v6")]]}
    second = {"args": [["v7", "u32", var("p1")]],
              "body": [["c_rmw", "ca1", "Add", "seq_cst", lit(7)], ["c_sub", "cl8", "u32", "cd5"],
                       ["c_lock", "cm2", "end", [["g_set", "cg3", "+%=", var("v7")]]],
                       ["c_obs", "cl9", "u32", "cm2", 0], ["tl_set", "+%=", lit(9)]],
              "ret": ["bin", "+%", ["tl"], ["bin", "+%", var("cl8"), var("cl9")]]}
    types = {key: ty for key, ty in mem_control_program()["types"].items() if key not in MEM_SHAPE_KEYS}
    program = {"seed": 0, "globals": [], "profile": "conc", "relaxed": 0, "types": types,
               "funcs": [{"name": "work", "params": [["p0", "u32"], ["p1", "u32"]], "err": False,
                          "body": [["par", "pr10", [0, 0, 0], cells, [first, second]]], "ret": var("pr10")}]}
    error = typecheck_error(program)
    assert error is None, error
    return program


def seed_bug(gen_text, name):
    """The translated file with the seeded model bug `name`; it must change the file."""
    pattern, replacement = CONTROL_BUGS[name][:2]
    mutated, count = re.subn(pattern, replacement, gen_text)
    if not count:
        raise ValueError(f"seeded bug {name}: the translated file does not use the operation")
    return mutated


CONTROL_PROGRAMS = {"ext": control_program, "mem": mem_control_program, "conc": conc_control_program}


def cmd_control(args):
    if args.out:
        print(write_case(CONTROL_PROGRAMS[args.profile](), args.out))
    else:
        print("\n".join(control_bugs(args.profile)))
    return 0


def panic_policy():
    """`std.builtin.panic` member -> the `Zig.Error` constructor of its check (scripts/panic-policy.tsv)."""
    import importlib.util
    script = Path(__file__).resolve().parents[3] / "scripts" / "diff-report.py"
    spec = importlib.util.spec_from_file_location("air2lean_diff_report", script)
    report = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(report)  # validates the table (identifiers, duplicates, known constructors)
    return dict(report.PANICS)


def harness_line(line):
    """`(kind, value, rest)` of one harness output line: `FUZZ`/`FUZZALT <input> <outcome>`,
    `FUZZSTART <input>`, `FUZZEXIT <status>` (the status stays text: a signal is negative) and
    `FUZZSTOP` (the process ended itself after the panic it just printed);
    `(None, None, None)` for any other line."""
    parts = line.split(" ", 2)
    if parts == ["FUZZSTOP"]:
        return "FUZZSTOP", None, ""
    if len(parts) == 3 and parts[0] in ("FUZZ", "FUZZALT") and parts[1].isdigit():
        return parts[0], int(parts[1]), parts[2].strip()
    if len(parts) == 2 and parts[0] == "FUZZSTART" and parts[1].isdigit():
        return parts[0], int(parts[1]), ""
    if len(parts) == 2 and parts[0] == "FUZZEXIT":
        return parts[0], parts[1], ""
    return None, None, None


def verify(expected, text, side):
    """Compare the `FUZZ <k> ...` lines of one side with the reference outcomes; the mismatches.

    native: `ok <value>` or `panic <member>`, exactly. lean: `ok <value>` or `fail Zig.Error.<ctor>`
    with the constructor the policy table gives the member. An input whose evaluation made a NaN may
    also be `.unspecified` in the model (a stored NaN's bits are undefined there, docs/floats.md).
    Unchecked illegal behaviour (`{"illegal": ..., "model": error}`): any native outcome, that error
    in the model.

    The native side is one or more runs of the harness (`harness`): each begins with `FUZZSTART
    <input>`, and one that ended early gets a `FUZZEXIT <status>` line. Such a run crashed at the
    first input from its start without an outcome line, which must be unchecked illegal behaviour;
    the next run starts after it, so every other input still has its own native outcome. A run
    that ended before its start marker is a mismatch: it ran no input. A conc program's harness ends
    itself after a panic (`FUZZSTOP`), whose thread cannot go on with the next input.

    With `"also"` (several threads of a conc program panic) each of those checks is an outcome too."""
    policy = panic_policy()
    got, alternative, crashed = {}, {}, set()
    cursor, running, started = 0, False, False
    errors = []
    for kind, value, rest in map(harness_line, text.splitlines()):
        if side != "native" and kind in ("FUZZSTART", "FUZZEXIT", "FUZZSTOP"):
            errors.append(f"error: unexpected {kind} in {side} output")
            continue
        if kind == "FUZZALT" and side != "native" and value < len(expected):
            alternative.setdefault(value, []).append(rest)
        elif kind in ("FUZZ", "FUZZALT"):
            if value in got or value >= len(expected):
                errors.append(f"error: {side} unexpected {kind} input {value}")
                continue
            if side == "native":
                if not running or value != cursor or kind != "FUZZ":
                    errors.append(f"error: native outcome {value} outside the expected run at {cursor}")
                    continue
                cursor += 1
            got[value] = rest
        elif kind == "FUZZSTOP":
            if not running or not got.get(cursor - 1, "").startswith("panic "):
                errors.append("error: the native harness stopped without a panic")
            running = False
        elif kind == "FUZZSTART":
            if running or value != cursor or value >= len(expected):
                errors.append(f"error: unexpected native harness start at {value}, expected {cursor}")
            running = started = True
        elif kind == "FUZZEXIT":
            if not value.removeprefix("-").isdecimal() or int(value) == 0:
                errors.append(f"error: invalid harness exit status {value}")
                continue
            if not running:
                errors.append(f"error: {side} harness ended with status {value} before its start marker")
                continue
            if cursor >= len(expected) or "illegal" not in expected[cursor]:
                errors.append(f"error: {side} harness ended at input {cursor} with status {value}")
            crashed.add(cursor)
            cursor += 1
            running = False
    if side == "native" and not started:
        errors.append("error: native harness printed no start marker (FUZZSTART)")
    for k, outcome in enumerate(expected):
        if k in crashed:
            continue
        if "illegal" in outcome:
            if side == "native":
                if k not in got:
                    errors.append(f"error: native input {k}: no outcome line or crash")
                continue
            want = [f"fail Zig.Error.{outcome['model']}"]
        elif "ok" in outcome:
            want = [f"ok {outcome['ok']}"]
        else:
            want = []
        panics = ([outcome["panic"]] if "panic" in outcome else []) + outcome.get("also", [])
        want += [f"panic {p}" if side == "native" else f"fail Zig.Error.{policy[p]}" for p in panics]
        if side == "lean" and outcome.get("nan"):
            want.append("fail Zig.Error.unspecified")
        # Another schedule must not change an outcome, except for which of several threads panics first.
        errors += [f"error: {side} input {k}: the schedule changed the outcome: {got.get(k)} and {v}"
                   for v in alternative.get(k, []) if got.get(k) != v and ("ok" in outcome or v not in want)]
        if got.get(k) not in want:
            errors.append(f"error: {side} input {k}: expected {want[0]}, got {got.get(k, 'no outcome line')}")
    return errors


def run_harness(command, count, not_started=(126, 127)):
    """Run a native harness (`Renderer.driver`) over all `count` inputs; its stderr, the text
    `verify` reads, or None if the harness did not run (an exit status in `not_started`).

    A run that ends early (a crash at unchecked illegal behaviour, Zig 0.14.1's `@intFromFloat`)
    loses a last line the crash cut short and gets a `FUZZEXIT <status>` line, and the
    harness is started again after the input it crashed at, so every later input is still run.
    `command` gets the first input as its last argument. A harness that ended itself after a panic
    (`FUZZSTOP`) is started again after that input. All runs together may take `HARNESS_TIMEOUT`
    seconds; then the harness is killed (a deadlock) and counts as ended with status 124."""
    text, first, deadline = "", 0, time.monotonic() + HARNESS_TIMEOUT
    while first < count:
        try:
            proc = subprocess.run([*command, str(first)], stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, check=False,
                                  timeout=max(deadline - time.monotonic(), 1))
        except subprocess.TimeoutExpired as late:
            run = (late.stderr or b"").decode(errors="replace")
            return text + run[:run.rfind("\n") + 1] + "FUZZEXIT 124\n"
        run = proc.stderr.decode(errors="replace")
        if proc.returncode == 0:
            text += run
            if not run.endswith("FUZZSTOP\n"):
                break
            first = max((k for kind, k, _ in map(harness_line, run.splitlines()) if kind == "FUZZ"), default=count) + 1
            continue
        if proc.returncode in not_started:
            return None
        # A crash may cut the last line short (`FUZZ 1 o`): only whole lines are outcomes.
        run = run[:run.rfind("\n") + 1]
        text += run + f"FUZZEXIT {proc.returncode}\n"
        if "FUZZSTART" not in run:
            break   # it ran no input; `verify` reports it
        seen = {k for kind, k, _ in map(harness_line, run.splitlines()) if kind == "FUZZ"}
        first = next((k for k in range(first, count) if k not in seen), count) + 1
    return text


def cmd_harness(args):
    command = args.command
    count = len(json.loads(Path(args.expected).read_text())["expected"])
    text = run_harness(command, count, tuple(int(s) for s in args.not_started.split(",")))
    if text is None:
        print(f"error: the harness did not run: {shlex.join(command)}")
        return 1
    Path(args.output).write_text(text)
    return 0


def cmd_verify(args):
    case = json.loads(Path(args.expected).read_text())
    errors = verify(case["expected"], Path(args.output).read_text(), args.side)
    print("\n".join(errors) if errors else f"{args.side}: {len(case['expected'])} outcomes agree")
    return 1 if errors else 0


def cmd_shrink(args):
    program = json.loads(Path(args.program).read_text())

    def fails(candidate):
        with tempfile.TemporaryDirectory(prefix="air2lean-q01-zig-") as tmp:
            write_case(candidate, tmp, args.zig_version, prune=True)
            command = args.command.replace("{dir}", shlex.quote(tmp))
            # Exit 1 means "reproduces" (check.sh --reproduces); a kill, a usage error or a signal is not.
            return subprocess.run(command, shell=True, check=False).returncode == 1

    if not fails(program):
        print("the program does not fail; nothing to shrink")
        return 1
    reduced = shrink(program, fails, args.budget, args.seconds)
    write_case(reduced, args.out, args.zig_version, prune=True)
    print(f"shrunk {size(program)[0]} -> {size(reduced)[0]} bytes of AST: {args.out}")
    return 0


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = parser.add_subparsers(dest="command_name", required=True)
    light = sub.add_parser("light")
    light.add_argument("--seeds", type=int, default=300)
    light.add_argument("--start", type=int, default=0)
    light.add_argument("--profile", choices=sorted(PROFILES), default="core")
    # The reference outcomes follow this Zig version's safety checks (`LEGACY_CHECKS`).
    zig_version = argparse.ArgumentParser(add_help=False)
    zig_version.add_argument("--zig-version", default=os.environ.get("AIR2LEAN_ZIG_VERSION") or None,
                             help="Zig version of the native and AIR compilers (default: AIR2LEAN_ZIG_VERSION, else the newest)")
    emit = sub.add_parser("emit", parents=[zig_version])
    emit.add_argument("seed", type=int)
    emit.add_argument("out")
    emit.add_argument("--profile", choices=sorted(PROFILES), default="core")
    checks = sub.add_parser("lean-checks")
    checks.add_argument("expected")
    checks.add_argument("gen")
    checks.add_argument("namespace")
    checks.add_argument("out")
    checks.add_argument("--seed-bug", choices=sorted(CONTROL_BUGS), help="rewrite the translation first (control)")
    case = sub.add_parser("case", parents=[zig_version],
                          help="write the case files of a program AST (a committed or shrunk program.json)")
    case.add_argument("program")
    case.add_argument("out")
    recorded_ = sub.add_parser("recorded", help="the recorded result of a committed reproducer's case.json")
    recorded_.add_argument("case")
    control = sub.add_parser("control", help="list the seeded model bugs, or write the control case to OUT_DIR")
    control.add_argument("out", nargs="?")
    control.add_argument("--profile", choices=sorted(CONTROL_PROGRAMS), default="ext",
                         help="the control program: ext (every profile's operations), mem (unions in memory) or "
                              "conc (threads)")
    shrink_ = sub.add_parser("shrink", parents=[zig_version])
    shrink_.add_argument("program")
    shrink_.add_argument("--command", required=True, help="shell command; {dir} is the case directory")
    shrink_.add_argument("--budget", type=int, default=2000, help="probes at most (default 2000)")
    shrink_.add_argument("--seconds", type=float, help="start no probe after this time (default: no limit)")
    shrink_.add_argument("out")
    verify_ = sub.add_parser("verify", help="compare an ext case's FUZZ outcome lines with expected.json")
    verify_.add_argument("side", choices=("native", "lean"))
    verify_.add_argument("expected")
    verify_.add_argument("output")
    harness = sub.add_parser("harness", help="run an ext case's native harness over every input, restarting it "
                             "after a crash; write its outcome lines to OUTPUT")
    harness.add_argument("expected")
    harness.add_argument("output")
    harness.add_argument("--not-started", default="126,127",
                         help="exit statuses that mean the harness did not run (default 126,127)")
    harness.add_argument("command", nargs="+", help="-- the harness command")
    args = parser.parse_args(argv)
    return {"light": cmd_light, "emit": cmd_emit, "lean-checks": cmd_lean_checks, "control": cmd_control,
            "case": cmd_case, "recorded": cmd_recorded, "shrink": cmd_shrink, "verify": cmd_verify,
            "harness": cmd_harness}[args.command_name](args)


if __name__ == "__main__":
    sys.exit(main())
