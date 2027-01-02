//! Tagged unions in every place that holds a value: arrays, tuples, structs, optionals and error unions of them, in
//! parameters, results, memory and constants, unions in unions, and errors of a declared set in a union
//! (`Air2Lean/SemUndo.lean`, `Air2Lean/SemErrStore.lean`). `place_certificates.py` elaborates the certificates.
const std = @import("std");

const E = error{ Bad, Other };
const Side = union(enum) { left: u32, right: u32, none };
const Held = struct { id: u32, side: Side };
const Outer = union(enum) { side: Side, held: Held, id: u16 };
const Pair = struct { Side, u16 };
const Result = union(enum) { read: E!u32, maybe: ?E, code: E, count: u64, none };
const Nested = union(enum) { result: Result, sides: [2]Side, pair: Pair };
const Row = struct { sides: [3]Side, last: ?Side };

fn value(s: Side) u32 {
    return switch (s) {
        .left => |v| v,
        .right => |v| v +% 1,
        .none => 0,
    };
}

// Parameters: each wraps a union.
pub noinline fn orSide(s: ?Side, d: Side) Side {
    return s orelse d;
}
pub noinline fn orField(r: Row, h: Held) u32 {
    return value(orSide(r.last, h.side));
}
pub noinline fn orValue(s: ?Side) u32 {
    return if (s) |x| value(x) else 7;
}
pub noinline fn tryValue(s: E!Side) E!u32 {
    return value(try s);
}
pub noinline fn bothValue(s: E!?Side) u32 {
    const o = s catch return 1;
    return value(o orelse return 2);
}
pub noinline fn itemValue(s: [3]Side, i: usize) u32 {
    return value(s[i]);
}
pub noinline fn firstTwo(s: [2]?Side) u32 {
    const a = s[0] orelse return 0;
    return value(a) +% if (s[1]) |b| value(b) else 3;
}
pub noinline fn pairValue(p: Pair) u32 {
    return value(p[0]) +% p[1];
}
pub noinline fn rowValue(r: Row, i: usize) u32 {
    return value(r.sides[i]) +% orValue(r.last);
}
pub noinline fn outerValue(o: Outer) u32 {
    return switch (o) {
        .side => |s| value(s),
        .held => |h| h.id +% value(h.side),
        .id => |i| i,
    };
}

// Loads of them.
pub fn loadMaybe(p: *const ?Side) u32 {
    return orValue(p.*);
}
pub fn loadTried(p: *const E!Side) E!u32 {
    return value(try p.*);
}
pub fn loadHeld(p: *const Held) u32 {
    const h = p.*;
    return value(h.side) +% h.id;
}
pub fn loadOuter(p: *const Outer) Outer {
    return p.*;
}
pub fn loadArray(p: *const [3]Side, i: usize) u32 {
    return itemValue(p.*, i);
}
pub fn loadPair(p: *const Pair) u32 {
    return pairValue(p.*);
}
pub fn loadRow(p: *const Row) Row {
    return p.*;
}
pub fn heldItem(s: []const Held, p: *u32) u32 {
    p.* = 1;
    const h = s[0];
    return value(h.side);
}
pub fn maybeItem(s: []const ?Side, i: usize) u32 {
    return if (s[i]) |x| value(x) else 9;
}

// Values that a function makes and passes on, and stores.
pub fn storeHeld(p: *Held, s: Side) void {
    const h = Held{ .id = 4, .side = s };
    p.* = h;
}
pub fn storePair(p: *Pair, s: Side) void {
    const t: Pair = .{ s, 9 };
    p.* = t;
}
pub fn passArray(a: Side, b: Side) u32 {
    const s = [3]Side{ a, b, .none };
    return itemValue(s, 1);
}
pub fn passMaybe(a: Side, n: u32) u32 {
    return if (n == 0) orValue(null) else orValue(a);
}
pub fn constants(i: usize) u32 {
    const s = [3]Side{ .{ .left = 1 }, .none, .{ .right = 2 } };
    return itemValue(s, i) +% pairValue(.{ .{ .left = 5 }, 1 });
}

// Errors of a declared set in a union.
pub fn putError(p: *Result, e: E) void {
    const r = Result{ .code = e };
    p.* = r;
}
pub fn putConstant(p: *Result) void {
    p.* = .{ .read = error.Bad };
}
pub fn putParam(p: *Result, r: Result) void {
    p.* = r;
}
pub fn copyResult(p: *Result, q: *const Result) void {
    p.* = q.*;
}
pub fn undefinedResult(p: *Result) void {
    p.* = undefined;
}
pub noinline fn failing(n: u32) Result {
    const a = Result{ .read = error.Other };
    const b = Result{ .read = n };
    return if (n == 0) a else b;
}
pub fn putCall(p: *Result, n: u32) void {
    p.* = failing(n);
}
pub fn putPayload(p: *E!u32, r: Result) void {
    p.* = switch (r) {
        .read => |x| x,
        .code => |e| e,
        else => 0,
    };
}
pub fn putNested(p: *Result, n: Nested) void {
    switch (n) {
        .result => |r| p.* = r,
        .sides => |s| p.* = .{ .count = value(s[0]) },
        .pair => |t| p.* = .{ .count = t[1] },
    }
}
pub fn sharedLoad(p: *std.atomic.Value(u32), q: *const ?Side) u32 {
    const s = q.*;
    p.store(1, .release);
    return orValue(s);
}

// Loops over unions that do not change, and a union in the state of a loop.
pub fn toggled(s: Side, n: u32) u32 {
    var sum: u32 = 0;
    var i: u32 = 0;
    while (i < n) : (i += 1) sum +%= value(s);
    return sum;
}
pub fn untilSide(s: ?Side, n: u32) u32 {
    var i: u32 = n;
    while (true) : (i +%= 1) {
        const x = s orelse return i;
        if (value(x) < i) return value(x);
    }
}
pub fn summedRow(r: Row) u32 {
    var sum: u32 = 0;
    for (r.sides) |x| sum +%= value(x);
    return sum;
}
pub fn putEach(p: [*]Result, r: Result, n: usize) void {
    var i: usize = 0;
    while (i < n) : (i += 1) p[i] = r;
}
pub fn nestedLoops(s: Side, n: u32) u32 {
    var sum: u32 = 0;
    var i: u32 = 0;
    while (i < n) : (i += 1) {
        var j: u32 = 0;
        while (j < i) : (j += 1) sum +%= value(s);
    }
    return sum;
}
/// A call of a function with a loop in a loop, of a parameter.
pub fn loopCalls(s: Side, n: u32) u32 {
    var sum: u32 = 0;
    var i: u32 = 0;
    while (i < n) : (i += 1) sum +%= toggled(s, i);
    return sum;
}
pub fn sharedLoop(p: *std.atomic.Value(u32), s: Side) u32 {
    while (p.load(.acquire) != 3) {
        if (s == .none) return 1;
    }
    return value(s);
}
pub fn turned(s: Side, n: u32) u32 {
    var t = s;
    var i: u32 = 0;
    while (i < n) : (i += 1) t = if (i == 2) .{ .left = i } else orSide(t, s);
    return value(t);
}
pub noinline fn found(s: []const Side, d: Side) Side {
    var r = d;
    for (s) |x| {
        if (x == .left) r = x;
    }
    return r;
}

comptime {
    for (.{
        &orSide,     &orValue,   &tryValue,  &bothValue,  &itemValue,       &firstTwo,   &pairValue,   &rowValue,  &outerValue,
        &loadMaybe,  &loadTried, &loadHeld,  &loadOuter,  &loadArray,       &loadPair,   &loadRow,     &heldItem,  &maybeItem,
        &storeHeld,  &storePair, &passArray, &passMaybe,  &constants,       &putError,   &putConstant, &putParam,  &copyResult,
        &failing,    &putCall,   &putPayload, &putNested, &undefinedResult, &sharedLoad, &toggled,     &untilSide, &summedRow,
        &putEach,    &nestedLoops, &loopCalls, &sharedLoop, &turned,        &found,
        &orField,
    }) |f| _ = f;
}
