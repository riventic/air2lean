//! Stores in memory of values with an error of a declared set (`Air2Lean/CertErrStore.lean`): a constant, a
//! parameter, the result of a call, a copy from memory, payloads and aggregates of these, on each path of the function. `test_lean.py`'s `check_errstores`
//! elaborates the certificates.

const E = error{ Bad, Other };
const One = error{Only};
const Row = struct { id: u32, result: E!u32, last: ?E };

pub fn constant(p: *E) void {
    p.* = error.Bad;
}

pub fn param(p: *E, e: E) void {
    p.* = e;
}

/// A set with one name.
pub fn only(p: *One, e: One) void {
    p.* = e;
}

pub fn optional(p: *?E, e: E) void {
    p.* = e;
}

pub fn cleared(p: *?E) void {
    p.* = null;
}

pub fn failed(p: *E!u32, e: E) void {
    p.* = e;
}

pub fn payload(p: *E!u32, x: u32) void {
    p.* = x;
}

pub fn done(p: *E!void) void {
    p.* = {};
}

/// The payload of an open set holds a declared error.
pub fn nested(p: *anyerror!?E, e: E) void {
    p.* = e;
}

/// The value of a block.
pub fn choose(p: *E!u32, n: u32, e: E) void {
    p.* = blk: {
        if (n == 0) break :blk error.Other;
        if (n == 1) break :blk e;
        break :blk n;
    };
}

pub fn row(p: *Row, e: E, x: u32) void {
    p.* = .{ .id = x, .result = e, .last = error.Other };
}

pub fn rowConstant(p: *Row) void {
    p.* = .{ .id = 1, .result = error.Bad, .last = null };
}

/// The compiler stores a struct field by field (`row`); as a payload it is one value, as an array is.
pub fn rowPayload(p: *anyerror!Row, e: E, x: u32) void {
    p.* = Row{ .id = x, .result = e, .last = error.Other };
}

pub fn rowPayloadConstant(p: *anyerror!Row) void {
    p.* = Row{ .id = 1, .result = error.Bad, .last = error.Other };
}

pub fn items(p: *anyerror![2]E!u32, e: E, x: u32) void {
    p.* = [2]E!u32{ e, x };
}

pub fn itemsConstant(p: *anyerror![2]E!u32) void {
    p.* = [2]E!u32{ error.Other, 7 };
}

pub fn reset(p: *E) void {
    p.* = undefined;
}

/// The round of a loop, and a store after it.
pub fn repeated(p: *E!u32, n: u32) void {
    var i: u32 = 0;
    while (i < n) : (i += 1) {
        p.* = error.Bad;
    }
    p.* = n;
}

/// A concurrent function.
pub fn publish(p: *E!u32, flag: *u32, e: E) void {
    p.* = e;
    @atomicStore(u32, flag, 1, .release);
}

/// Not certified: the round of a loop has no hypothesis about a parameter.
pub fn inLoop(p: *E!u32, n: u32, e: E) void {
    var i: u32 = 0;
    while (i < n) : (i += 1) {
        p.* = e;
    }
}

/// The called function has a theorem about its results.
pub fn called(p: *E!u32, n: u32) void {
    p.* = source(n);
}

noinline fn source(n: u32) E!u32 {
    if (n == 0) return error.Bad;
    return n;
}

/// A global: its address is a constant.
var slot: E!u32 = 0;
pub fn setGlobal(e: E) void {
    slot = e;
}
pub fn calledGlobal(n: u32) void {
    slot = source(n);
}

/// A load gives only errors of the set.
pub fn copied(p: *E, q: *const E) void {
    p.* = q.*;
}

const Wide = error{ Bad, Extra, Other };
const Pair = struct { first: E!u32, second: ?E };

/// An error of a set is one of a larger set.
pub fn widened(p: *Wide, e: E) void {
    p.* = e;
}
pub fn widenedCall(p: *Wide!u32, n: u32) void {
    p.* = source(n);
}

/// Parameters with an error inside.
pub fn unionParam(p: *E!u32, r: E!u32) void {
    p.* = r;
}
pub fn optionalParam(p: *?E, e: ?E) void {
    p.* = e;
}
pub fn rowParam(p: *Row, r: *const Row) void {
    p.* = r.*;
}
pub fn itemsCopied(p: *[2]E!u32, q: *const [2]E!u32) void {
    p.* = q.*;
}

/// A called function takes an error and gives it back: its theorem has a hypothesis about the argument.
pub fn calledWith(p: *E, n: u32, e: E) void {
    p.* = pick(n, e);
}
noinline fn pick(n: u32, e: E) E {
    return if (n == 0) e else error.Other;
}

/// The results of a chain of calls: `try`, a load, an aggregate.
pub fn calledPair(p: *Pair, q: *const E, n: u32) void {
    p.* = pair(q, n);
}
noinline fn pair(q: *const E, n: u32) Pair {
    return .{ .first = twice(n), .second = if (n == 1) q.* else null };
}
noinline fn twice(n: u32) E!u32 {
    const x = try source(n);
    return x +% x;
}

/// Concurrent functions whose last step is the call that gives the error, of a sequential and of a concurrent function.
pub fn calledConcurrent(p: *E!u32, n: u32, last: *u32) void {
    p.* = passedOn(n, last);
}
noinline fn passedOn(n: u32, last: *u32) E!u32 {
    return recorded(n, last);
}
noinline fn recorded(n: u32, last: *u32) E!u32 {
    @atomicStore(u32, last, n, .release);
    return source(n);
}

/// The result has an error and a tagged union: a theorem for each.
const Shape = union(enum) { side: u32, filled: bool };
pub fn calledShape(p: *E!Shape, n: u32) void {
    p.* = shape(n);
}
noinline fn shape(n: u32) E!Shape {
    const side = Shape{ .side = n };
    if (n == 0) return error.Bad;
    return side;
}

/// A recursive function, whose certificate also says that it has every run of the semantics.
pub fn repeatedCopy(p: *E, q: *const E, r: *E!u32, n: u32) void {
    p.* = q.*;
    r.* = source(n);
    if (n > 0) repeatedCopy(p, q, r, n - 1);
}

/// Not certified: the error of the larger set is one of the smaller set in the prongs of its errors only.
pub fn narrowed(p: *E, e: Wide) void {
    switch (e) {
        error.Bad, error.Other => |small| p.* = small,
        error.Extra => {},
    }
}

/// Not certified: the called function has a loop.
pub fn calledLoop(p: *E!u32, n: u32) void {
    p.* = search(n);
}
noinline fn search(n: u32) E!u32 {
    var i: u32 = 0;
    while (i < n) : (i += 1) {
        if (i *% i == 49) return i;
    }
    return error.Bad;
}

const Choice = union(enum) { number: u32, failure: E };
const bad: Choice = .{ .failure = error.Bad };

/// Not certified: a tagged union has no test of its errors.
pub fn unionConstant(p: *Choice) void {
    p.* = bad;
}

/// Not certified, as `unionConstant`.
pub fn unionUndefined(p: *Choice) void {
    p.* = undefined;
}

comptime {
    _ = &constant;
    _ = &param;
    _ = &only;
    _ = &optional;
    _ = &cleared;
    _ = &failed;
    _ = &payload;
    _ = &done;
    _ = &nested;
    _ = &choose;
    _ = &row;
    _ = &rowConstant;
    _ = &rowPayload;
    _ = &rowPayloadConstant;
    _ = &items;
    _ = &itemsConstant;
    _ = &reset;
    _ = &repeated;
    _ = &publish;
    _ = &inLoop;
    _ = &called;
    _ = &setGlobal;
    _ = &calledGlobal;
    _ = &copied;
    _ = &widened;
    _ = &widenedCall;
    _ = &unionParam;
    _ = &optionalParam;
    _ = &rowParam;
    _ = &itemsCopied;
    _ = &calledWith;
    _ = &calledPair;
    _ = &calledShape;
    _ = &calledConcurrent;
    _ = &repeatedCopy;
    _ = &narrowed;
    _ = &calledLoop;
    _ = &unionConstant;
    _ = &unionUndefined;
}
