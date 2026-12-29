//! `undefined` pointers in operands: each reads one word of the model's oracle (`Zig.undefPtr`), in operand
//! order, where the generated code writes the operand. A result holds the pointers, so EvalWords.lean and the
//! interpreter (tests/roadmap/air-semantics/conformance.py) see which word each one is, and how many were read.
//! Every constant struct has a defined field: from Zig 0.15 on one without any is a single `undefined`.
const Two = struct { a: *u32, b: *u32 };
const Three = struct { a: *u32, n: u32, b: *u32 };
const Part = struct { p: *u32, n: u32, k: u32 };
const Nest = struct { x: Three, n: u32, y: [2]Three };
const Choice = union(enum) { p: *u32, n: u32 };
const three: Three = .{ .a = undefined, .n = 5, .b = undefined };

noinline fn both(a: *u32, b: *u32) Two {
    return .{ .a = a, .b = b };
}
noinline fn swapped(a: *u32, b: *u32) Two {
    return .{ .a = b, .b = a };
}
noinline fn after(t: Three, p: *u32) Three {
    return .{ .a = t.b, .n = t.n, .b = p };
}
noinline fn before(p: *u32, t: Three) Three {
    return .{ .a = p, .n = t.n, .b = t.b };
}
noinline fn inner(n: Nest) Two {
    return .{ .a = n.x.b, .b = n.y[1].a };
}
noinline fn held(c: Choice) *u32 {
    return switch (c) {
        .p => |p| p,
        .n => unreachable,
    };
}
// No function reads the first argument (`Zig.undefArg`).
noinline fn unread(_: Part, p: *u32) *u32 {
    return p;
}
// The first argument is carried as bytes.
noinline fn number(x: Part, p: *u32) Three {
    return .{ .a = p, .n = x.n, .b = p };
}
noinline fn fill(p: *Three) void {
    p.* = three;
}
const Op = *const fn (*u32, *u32) Two;
var ops = [2]Op{ &both, &swapped };

pub fn args() Two {
    return both(undefined, undefined);
}
pub fn argsSwapped() Two {
    return swapped(undefined, undefined);
}
pub fn argAfter() Three {
    return after(three, undefined);
}
pub fn argBefore() Three {
    return before(undefined, three);
}
pub fn argNested() Two {
    return inner(.{ .x = three, .n = 6, .y = .{ three, three } });
}
pub fn argMade(n: u32) Three {
    return after(.{ .a = undefined, .n = n, .b = undefined }, undefined);
}
pub fn argUnion() *u32 {
    return held(.{ .p = undefined });
}
pub fn argUnread() *u32 {
    return unread(.{ .p = undefined, .n = undefined, .k = 1 }, undefined);
}
pub fn argCarried(n: u32) Three {
    const x: Part = if (n == 0) .{ .p = undefined, .n = undefined, .k = 1 } else .{ .p = undefined, .n = 7, .k = 2 };
    return number(x, undefined);
}
pub fn argIndirect(k: usize) Two {
    return ops[k % 2](undefined, undefined);
}
pub fn result() *u32 {
    return undefined;
}
pub fn resultStruct() Three {
    return three;
}
pub fn blockValue(n: u32) *u32 {
    const p: *u32 = if (n == 0) undefined else both(undefined, undefined).b;
    return p;
}
pub fn blockStruct(n: u32) Three {
    const t: Three = if (n == 0) three else after(three, undefined);
    return t;
}
pub fn item(k: usize) Three {
    const items: [2]Three = .{ three, .{ .a = undefined, .n = 8, .b = undefined } };
    return items[k];
}
// The stored pointers are undefined bytes and read no word.
pub fn stored() *u32 {
    var t: Three = undefined;
    fill(&t);
    return both(undefined, undefined).a;
}

comptime {
    _ = &args;
    _ = &argsSwapped;
    _ = &argAfter;
    _ = &argBefore;
    _ = &argNested;
    _ = &argMade;
    _ = &argUnion;
    _ = &argUnread;
    _ = &argCarried;
    _ = &argIndirect;
    _ = &result;
    _ = &resultStruct;
    _ = &blockValue;
    _ = &blockStruct;
    _ = &item;
    _ = &stored;
}
