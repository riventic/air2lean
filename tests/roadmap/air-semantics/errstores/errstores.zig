//! Stores in memory of values with an error of a declared set (`Air2Lean/CertErrStore.lean`): a constant, a
//! parameter, payloads and aggregates of these, on each path of the function. `test_lean.py`'s `check_errstores`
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

/// Not certified: nothing says which error a call returns.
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
/// Not certified, as `called`.
pub fn calledGlobal(n: u32) void {
    slot = source(n);
}

/// Not certified: nor which error a load gives.
pub fn copied(p: *E, q: *const E) void {
    p.* = q.*;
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
    _ = &unionConstant;
    _ = &unionUndefined;
}
