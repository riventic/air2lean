//! `undefined` pointers in operands: each reads one word of the model's oracle (`Zig.undefPtr`), in operand
//! order, where the generated code writes the operand. A result holds the pointers, so EvalWords.lean and the
//! interpreter (tests/roadmap/air-semantics/conformance.py) see which word each one is, and how many were read.
const Two = struct { a: *u32, b: *u32 };
const Three = struct { a: *u32, n: u32, b: [*]u32 };
const Part = struct { p: *u32, n: u32 };
const Nest = struct { two: Two, n: u32, items: [2]*u32 };
const Choice = union(enum) { p: *u32, n: u32 };

noinline fn both(a: *u32, b: *u32) Two {
    return .{ .a = a, .b = b };
}
noinline fn swapped(a: *u32, b: *u32) Two {
    return .{ .a = b, .b = a };
}
noinline fn after(t: Two, p: *u32) Two {
    return .{ .a = t.b, .b = p };
}
noinline fn before(p: *u32, t: Two) Two {
    return .{ .a = p, .b = t.a };
}
noinline fn inner(n: Nest) Two {
    return .{ .a = n.two.b, .b = n.items[1] };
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
    return .{ .a = p, .n = x.n, .b = @ptrCast(p) };
}
noinline fn fill(p: *Two) void {
    p.* = .{ .a = undefined, .b = undefined };
}
const Op = *const fn (*u32, *u32) Two;
var ops = [2]Op{ &both, &swapped };

pub fn args() Two {
    return both(undefined, undefined);
}
pub fn argsSwapped() Two {
    return swapped(undefined, undefined);
}
pub fn argAfter() Two {
    return after(.{ .a = undefined, .b = undefined }, undefined);
}
pub fn argBefore() Two {
    return before(undefined, .{ .a = undefined, .b = undefined });
}
pub fn argNested() Two {
    return inner(.{ .two = .{ .a = undefined, .b = undefined }, .n = 5, .items = .{ undefined, undefined } });
}
pub fn argUnion() *u32 {
    return held(.{ .p = undefined });
}
pub fn argUnread() *u32 {
    return unread(.{ .p = undefined, .n = undefined }, undefined);
}
pub fn argCarried(n: u32) Three {
    return number(if (n == 0) .{ .p = undefined, .n = undefined } else .{ .p = undefined, .n = 7 }, undefined);
}
pub fn argIndirect(k: usize) Two {
    return ops[k % 2](undefined, undefined);
}
pub fn result() *u32 {
    return undefined;
}
pub fn resultStruct() Three {
    return .{ .a = undefined, .n = 5, .b = undefined };
}
pub fn resultMade(n: u32) Three {
    return .{ .a = undefined, .n = n, .b = undefined };
}
pub fn blockValue(n: u32) *u32 {
    const p: *u32 = if (n == 0) undefined else both(undefined, undefined).b;
    return p;
}
pub fn item(k: usize) *u32 {
    const items: [2]*u32 = .{ undefined, undefined };
    return items[k];
}
// The stored pointers are undefined bytes and read no word.
pub fn stored() *u32 {
    var t: Two = undefined;
    fill(&t);
    return both(undefined, undefined).a;
}

comptime {
    _ = &args;
    _ = &argsSwapped;
    _ = &argAfter;
    _ = &argBefore;
    _ = &argNested;
    _ = &argUnion;
    _ = &argUnread;
    _ = &argCarried;
    _ = &argIndirect;
    _ = &result;
    _ = &resultStruct;
    _ = &resultMade;
    _ = &blockValue;
    _ = &item;
    _ = &stored;
}
