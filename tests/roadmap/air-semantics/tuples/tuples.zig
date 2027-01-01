//! Tuples as values and in memory (`Air2Lean/SemTuple.lean`, `Air2Lean/SemTupleStored.lean`): parameters, results,
//! items, constants, locals, loads and stores, on their own and in other types. `type_certificates.py` elaborates
//! the certificates.

const E = error{ Bad, Other };
const Color = enum(u8) { red, green, blue };
const Pair = struct { u16, u64 };
const Three = struct { u8, u32, u8 };
const Nested = struct { u8, Pair };
const One = struct { u32 };
const Mixed = struct { Color, bool, ?u32, [3]u8 };
const Failed = struct { E, u32 };
const Real = struct { f32, u8 };
const Text = struct { u8, []const u8 };
const Holder = struct { tag: u8, pair: Pair };
const Choice = union(enum) { none, some: u32 };
const Chosen = struct { u32, Choice };
const Lanes = struct { u32, @Vector(4, u32) };

pub fn param(t: Three) u32 {
    return t[1] +% t[0] +% t[2];
}

pub fn result(a: u16, b: u64) Pair {
    return .{ a, b };
}

/// Swaps the items of its parameter.
pub fn swap(t: Pair) struct { u64, u16 } {
    return .{ t[1], t[0] };
}

noinline fn halves(x: u32) struct { u16, u16 } {
    return .{ @truncate(x), @truncate(x >> 16) };
}

/// The result of a call.
pub fn called(x: u32) u16 {
    const t = halves(x);
    return t[0] ^ t[1];
}

pub fn nested(t: Nested) u64 {
    return t[1][1] +% t[0];
}

pub fn one(t: One) u32 {
    return t[0] +% 1;
}

/// The pair of an overflow builtin.
pub fn sum(a: u32, b: u32) struct { u32, u1 } {
    return @addWithOverflow(a, b);
}

/// A constant.
pub fn constant() Pair {
    return .{ 7, 9 };
}

noinline fn second(t: Pair) u64 {
    return t[1];
}

/// A constant operand.
pub fn passed() u64 {
    return second(.{ 7, 9 });
}

/// A variable that a loop changes.
pub fn looped(n: u8) u32 {
    var t: struct { u32, u8 } = .{ 0, 0 };
    while (t[1] < n) t = .{ t[0] +% t[1], t[1] + 1 };
    return t[0];
}

pub fn holder(h: Holder) u64 {
    return h.pair[1] +% h.tag;
}

pub fn optional(t: ?Pair) u64 {
    return if (t) |p| p[1] else 0;
}

pub fn store(p: *Three, a: u8, b: u32, c: u8) void {
    p.* = .{ a, b, c };
}

pub fn storeParam(p: *Nested, t: Nested) void {
    p.* = t;
}

pub fn load(p: *const Pair) u64 {
    const t = p.*;
    return t[1] +% t[0];
}

/// A load that is the result.
pub fn whole(p: *const Three) Three {
    return p.*;
}

pub fn storeOne(p: *One, x: u32) void {
    p.* = .{x};
}

pub fn mixed(p: *Mixed, t: Mixed) void {
    p.* = t;
}

/// An error of a declared set in a tuple.
pub fn failed(p: *const Failed) E {
    const t = p.*;
    return t[0];
}

pub fn real(p: *Real, t: Real) void {
    p.* = t;
}

pub fn text(p: *Text, t: Text) void {
    p.* = t;
}

pub fn inHolder(p: *Holder, h: Holder) void {
    p.* = h;
}

pub fn inItems(p: *[2]Pair, ts: [2]Pair) void {
    p.* = ts;
}

/// No certificate: the generated union in the tuple also has values without a payload.
pub fn chosenValue(t: Chosen) u32 {
    return t[0];
}

/// No certificate: the size of a vector's bytes has no rule.
pub fn lanes(p: *Lanes, t: Lanes) void {
    p.* = t;
}

comptime {
    _ = &param;
    _ = &result;
    _ = &swap;
    _ = &called;
    _ = &nested;
    _ = &one;
    _ = &sum;
    _ = &constant;
    _ = &passed;
    _ = &looped;
    _ = &holder;
    _ = &optional;
    _ = &store;
    _ = &storeParam;
    _ = &load;
    _ = &whole;
    _ = &storeOne;
    _ = &mixed;
    _ = &failed;
    _ = &real;
    _ = &text;
    _ = &inHolder;
    _ = &inItems;
    _ = &chosenValue;
    _ = &lanes;
}
